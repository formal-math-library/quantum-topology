import Canon.Other.Proofs.Knot.Framed.FramingNumber
import Canon.Other.Proofs.KnotPolynomial.Conway
import Canon.Other.Proofs.Lemmas.Braid.Labelled.Alexander
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.NumberedDiagram
import Canon.Other.Proofs.Lemmas.KnotPolynomial.SymmetrisedPotential
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Alexander.FramingChange
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Alexander.NumberedClosure

/-!
# The Alexander–Conway function from closed braids and diagrams

Where no variable is a square root of one, the renormalised value at `r = 2` makes the quotient of
the numerator of a closed braid by the last variable less its inverse the same for all braids
whose closures are the link with some framing. By continuity they give one function, the
Alexander–Conway function, and this is the function of the renormalised invariant.

## Main result

* `Canon.exists_isAlexanderConwayFunction_renormalizedValue`
-/

noncomputable section

open Complex Filter Topology

namespace Canon

open SlicedTangle UnrolledWeightModule

/-- The points at which no variable equals its inverse are dense. -/
theorem dense_exp_ne_exp_neg (m : ℕ) :
    Dense {u : Fin m → ℂ | ∀ j, exp (u j) ≠ exp (-u j)} := by
  have hiff : ∀ z : ℂ, exp z = exp (-z) ↔ exp (2 * z) = 1 := fun z => by
    rw [two_mul, exp_add, exp_neg, ← mul_eq_one_iff_eq_inv₀ (exp_ne_zero z)]
  intro u
  refine mem_closure_of_tendsto (f := fun t : ℝ => fun j => u j + t) (b := 𝓝[≠] (0 : ℝ)) ?_ ?_
  · refine ((Continuous.tendsto' (by fun_prop) 0 u (by simp)).mono_left nhdsWithin_le_nhds)
  refine (eventually_all.2 fun j => ?_ : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ j,
    exp (u j + t) ≠ exp (-(u j + t)))
  by_cases h : exp (2 * u j) = 1
  · refine eventually_nhdsWithin_of_forall fun t ht e => ht ?_
    rw [hiff, mul_add, exp_add, h, one_mul, ← ofReal_ofNat, ← ofReal_mul, ← ofReal_exp,
      ofReal_eq_one, Real.exp_eq_one_iff] at e
    simpa using e
  · have hc : ContinuousAt (fun t : ℝ => exp (2 * (u j + t))) 0 := by fun_prop
    refine ((hc.eventually_ne (by simpa using h)).filter_mono nhdsWithin_le_nhds).mono
      fun t ht => ?_
    rwa [Ne, hiff]

/-- Two values of symmetrised polynomials that agree where no variable equals its inverse agree
everywhere. -/
theorem alexanderConwayValue_eq_of_forall {m : ℕ} {p q : AddMonoidAlgebra ℤ (Fin m → ℚ)}
    (h : ∀ u : Fin m → ℂ, (∀ j, exp (u j) ≠ exp (-u j)) →
      alexanderConwayValue p u = alexanderConwayValue q u) :
    alexanderConwayValue p = alexanderConwayValue q := by
  let S : AddMonoidAlgebra ℤ (Fin m → ℚ) → (Fin m → ℂ) → ℂ := fun p u =>
    p.coeff.sum fun v c => (c : ℂ) * exp (2 * ∑ j, (v j : ℂ) * u j)
  have hS : ∀ p, Continuous (S p) := fun p => by
    simp only [S, Finsupp.sum]
    fun_prop
  have key : S p = S q := Continuous.ext_on (dense_exp_ne_exp_neg m) (hS p) (hS q) fun u hu => by
    have hden : (if m = 1 then ∏ j, (exp (u j) - exp (-u j)) else 1 : ℂ) ≠ 0 := by
      split
      · exact Finset.prod_ne_zero_iff.2 fun j _ => sub_ne_zero.2 (hu j)
      · exact one_ne_zero
    exact (div_left_inj' hden).1 (h u hu)
  funext u
  exact congrArg (fun S => S u / _) key

/-- The logarithm of a variable is that of a colour that is no odd integer exactly where the
variable is not its own inverse. -/
theorem exp_alexanderLog_ne_iff (a : ℂ) :
    exp (ADO.alexanderLog a) ≠ exp (-ADO.alexanderLog a) ↔ ∀ n : ℤ, a ≠ 2 * n + 1 := by
  rw [Ne, exp_eq_exp_iff_exists_int, not_exists]
  have hpi : (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero
  refine ⟨fun h n e => h (-n) ?_, fun h n e => h (-n) ?_⟩
  · rw [ADO.alexanderLog, e]
    push_cast
    ring
  · rw [ADO.alexanderLog] at e
    push_cast
    refine mul_left_cancel₀ hpi ?_
    linear_combination -e

variable {L : Link}

/-- A diagram numbered by the components of a non-empty link has a renormalised value. -/
theorem exists_isTypicalRenormalizedValue_two
    {φ : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hφ : ∀ i, IsFraming (L.curve i) (φ i)} (hL : L.numComponents ≠ 0)
    {d : SlicedTangle (Fin L.numComponents) (NoCoupon (Fin L.numComponents)) [] []}
    (hd : IsNumberedDiagram (F := ⟨L, φ, hφ⟩) d) {α : Fin L.numComponents → ℂ}
    (hα : ∀ j, ∀ n : ℤ, α j ≠ 2 * n + 1) :
    ∃ x, IsTypicalRenormalizedValue 2 (d.colourStrands fun j => highestWeightModule 2 (α j)) x := by
  obtain ⟨_, _, _, _, -, -, -, hocc⟩ := hd
  obtain ⟨x, hx, a, ha, -⟩ := hocc (⟨0, Nat.pos_of_ne_zero hL⟩ : Fin L.numComponents)
  obtain ⟨y, hy, -⟩ := existsUnique_typicalValue (r := 2)
    (d.colourStrands fun j => highestWeightModule 2 (α j))
    ⟨_, List.mem_map_of_mem hx, Prod.map (fun j => highestWeightModule 2 (α j)) id a, by
      rw [Slice.src_colourStrands, Slice.tgt_colourStrands, ← List.map_append]
      exact List.mem_map_of_mem ha,
      α a.1, BraidGroup.mem_typicalParameters_two (hα _), ⟨CategoryTheory.Iso.refl _⟩⟩
  exact ⟨y, hy⟩

/-- **The renormalised invariant at `r = 2` and the Alexander–Conway function.** -/
theorem exists_isAlexanderConwayFunction_renormalizedValue (F : SpatialFramedLink)
    (hF : F.numComponents ≠ 0) :
    ∃ f : (Fin F.numComponents → ℂ) → ℂ, F.toLink.IsAlexanderConwayFunction f ∧
      (∀ C : NonemptyLinkType → Polynomial ℤ, IsConwayInvariant C →
        ∀ w : ℂ, exp w ≠ exp (-w) → f (fun _ => w) * (exp w - exp (-w)) =
          Polynomial.aeval (exp w - exp (-w)) (C (.of F.toLink hF))) ∧
      ∀ d : SlicedTangle (Fin F.numComponents) (NoCoupon (Fin F.numComponents))
          ([] : List (Fin F.numComponents × Bool)) ([] : List (Fin F.numComponents × Bool)),
        d.IsNumberedDiagram →
      ∀ α : Fin F.numComponents → ℂ, (∀ j, ∀ n : ℤ, α j ≠ 2 * n + 1) → ∀ x : ℂ,
        IsTypicalRenormalizedValue 2
            (d.colourStrands fun j => highestWeightModule 2 (α j)) x ↔
          x = -2 * I * f (fun j => Real.pi * I / 2 * (1 - α j)) *
            exp (Real.pi * I / 2 *
              ∑ j, ∑ k, (α j * α k - 1) / 2 * (F.linkingMatrix j k : ℂ)) := by
  obtain ⟨L, φ₀, hφ₀⟩ := F
  -- a first closed braid
  obtain ⟨n₀, β, c₀, h₀⟩ := BraidGroup.exists_isLabelledClosure ⟨L, φ₀, hφ₀⟩
  obtain ⟨w₀, rfl⟩ := BraidGroup.ofWord_surjective β
  obtain ⟨n₀, rfl⟩ : ∃ m, n₀ = m + 1 := by
    refine ⟨n₀ - 1, ?_⟩
    obtain ⟨p, -⟩ := h₀.surjective ⟨0, Nat.pos_of_ne_zero hF⟩
    have := p.isLt
    omega
  obtain ⟨p₀, hp₀, hsum, hval₀⟩ := exists_alexanderConwayValue_eq_potentialNumerator h₀
  obtain ⟨d₀, hd₀, hx₀⟩ := h₀.exists_isTypicalRenormalizedValue_two
  let phase : (φ : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)) →
      (∀ i, IsFraming (L.curve i) (φ i)) → (Fin L.numComponents → ℂ) → ℂ := fun φ hφ α =>
    exp (Real.pi * I / 2 * ∑ j, ∑ k, (α j * α k - 1) / 2 *
      ((⟨L, φ, hφ⟩ : SpatialFramedLink).linkingMatrix j k : ℂ))
  -- every value is given by the first closed braid
  have key : ∀ (φ : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3))
      (hφ : ∀ i, IsFraming (L.curve i) (φ i))
      (d : SlicedTangle (Fin L.numComponents) (NoCoupon (Fin L.numComponents)) [] []),
      IsNumberedDiagram (F := ⟨L, φ, hφ⟩) d →
      ∀ α : Fin L.numComponents → ℂ, (∀ j, ∀ n : ℤ, α j ≠ 2 * n + 1) → ∀ Q : ℂ,
        IsTypicalRenormalizedValue 2 (d.colourStrands fun j => highestWeightModule 2 (α j))
          (phase φ hφ α * Q) →
        Q = -2 * I * alexanderConwayValue p₀ fun j => ADO.alexanderLog (α j) := by
    intro φ hφ d hd α hα Q hQ
    have hne := (exp_alexanderLog_ne_iff _).2 (hα (c₀ (Fin.last n₀)))
    refine alexanderQuotient_eq_of_plainIsotopic hd hd₀
      (plainIsotopic_of_isNumberedDiagram hd hd₀) hQ ?_
    have h := hx₀ α hα
    have hv := hval₀ (fun j => ADO.alexanderLog (α j)) hne
    rw [← Function.comp_def (fun j => ADO.alexanderLog (α j)) c₀, ← hv] at h
    convert h using 1
    field_simp [sub_ne_zero.2 hne]
  refine ⟨alexanderConwayValue p₀, ⟨⟨hF, p₀, hp₀, hsum, rfl⟩, fun φ hφ n w c h u hu => ?_⟩,
    fun C hC a ha => ?_, fun d hd α hα x => ?_⟩
  · obtain ⟨p, -, -, hval⟩ := exists_alexanderConwayValue_eq_potentialNumerator h
    obtain ⟨d, hd, hx⟩ := h.exists_isTypicalRenormalizedValue_two
    suffices he : alexanderConwayValue p = alexanderConwayValue p₀ from
      (congrFun he u ▸ hval u hu :)
    refine alexanderConwayValue_eq_of_forall fun v hv => ?_
    let α : Fin L.numComponents → ℂ := fun j => 1 - 2 * v j / (Real.pi * I)
    have hlog : ∀ j, ADO.alexanderLog (α j) = v j := fun j => by
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp only [α, ADO.alexanderLog]
      field_simp
      ring
    have hα : ∀ j, ∀ k : ℤ, α j ≠ 2 * k + 1 := fun j =>
      (exp_alexanderLog_ne_iff _).1 (by rw [hlog]; exact hv j)
    have hne := sub_ne_zero.2 (hv (c (Fin.last n)))
    have hQ := key φ hφ d hd α hα (-2 * I * alexanderConwayValue p v) (by
      convert hx α hα using 1
      simp only [phase, hlog]
      rw [← Function.comp_def v c, ← hval v (hv _)]
      field_simp)
    simp only [hlog] at hQ
    exact mul_left_cancel₀ (by simp [I_ne_zero]) hQ
  · refine (hval₀ (fun _ => a) ha).trans ?_
    exact BraidWord.potentialNumerator_const_of_isLabelledClosure hC hF h₀ ha
  · obtain ⟨y, hy⟩ := exists_isTypicalRenormalizedValue_two hF hd hα
    have hphase : phase φ₀ hφ₀ α ≠ 0 := exp_ne_zero _
    have h := key φ₀ hφ₀ d hd α hα (y / phase φ₀ hφ₀ α) (by rwa [mul_div_cancel₀ _ hphase])
    have hy' : y = -2 * I * alexanderConwayValue p₀ (fun j => ADO.alexanderLog (α j)) *
        phase φ₀ hφ₀ α := (div_eq_iff hphase).1 h
    exact ⟨fun hx => (isTypicalRenormalizedValue_unique hx hy).trans hy', fun hx =>
      (hx.trans hy'.symm) ▸ hy⟩

end Canon
