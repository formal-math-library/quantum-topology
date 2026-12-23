import Canon.Other.Proofs.KnotPolynomial.ConwayPotential
import Canon.Other.Proofs.Lemmas.KnotPolynomial.AlexanderConwayIdentity
import Canon.Other.Proofs.Lemmas.Knot.FramedIsotopy
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ClosureValues
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Alexander.Closure

/-!
# Inverting the variables of the Alexander–Conway function

Inverting all the colours of a closed braid multiplies the numerator by the parity of the strands
but one and the crossings, and a closed braid has as many strands as components and crossings
together, up to parity.

## Main results

* `Canon.BraidWord.potentialNumerator_neg`
* `Canon.Link.IsAlexanderConwayFunction.apply_neg`: `∇ (t⁻¹) = (-1) ^ m ∇ (t)`.
-/

noncomputable section

open Complex

namespace Canon

namespace BraidWord

open BraidGroup

variable {m : ℕ}

/-- When the colours come back and none is a square root of one, inverting them multiplies the
numerator by `-1` to the strands but one and the crossings. -/
theorem potentialNumerator_neg {w : BraidWord (m + 1)} {u : Fin (m + 1) → ℂ}
    (h : labelThrough w u = u) (hne : ∀ p, exp (u p) ≠ exp (-u p)) :
    potentialNumerator w (-u) = (-1) ^ (m + w.length) * potentialNumerator w u := by
  set sq : ℂ → ℂˣ := fun z => Units.mk0 (exp (2 * z)) (exp_ne_zero _) with hsq
  have hneg : labelThrough w (-u) = -u := by
    have e := map_labelThrough (fun z : ℂ => -z) w u
    rw [h] at e
    exact e.symm
  have hT : labelThrough w (sq ∘ u) = sq ∘ u := by
    have e := map_labelThrough sq w u
    rw [h] at e
    exact e.symm
  have hinv := burauMinor_inv hT fun p e => hne p <| by
    rw [exp_neg, ← mul_eq_one_iff_eq_inv₀ (exp_ne_zero _), ← exp_add, ← two_mul]
    exact e
  have hX : ((crossingProduct w (sq ∘ u) : ℂˣ) : ℂ) =
      ((crossingProduct w (expUnits u) : ℂˣ) : ℂ) ^ 2 := by
    rw [show sq ∘ u = (powMonoidHom 2 : ℂˣ →* ℂˣ) ∘ expUnits u from funext fun p => Units.ext (by
      simp [sq, expUnits, ← exp_nat_mul]), ← map_crossingProduct]
    simp
  have hXneg : crossingProduct w (expUnits (-u)) = (crossingProduct w (expUnits u))⁻¹ := by
    rw [show expUnits (-u) = (invMonoidHom : ℂˣ →* ℂˣ) ∘ expUnits u from funext fun p =>
        Units.ext (by
      simp [expUnits, exp_neg]), ← map_crossingProduct]
    rfl
  have hP : ∏ s ∈ Finset.univ.erase (Fin.last m), ((sq ∘ u) s : ℂ) =
      exp (∑ p : Fin m, u p.castSucc) ^ 2 := by
    simp only [sq, Function.comp_apply, Units.val_mk0, ← exp_nat_mul, ← exp_sum, Finset.mul_sum]
    congr 1
    have e := Fin.sum_univ_castSucc fun p => (2 : ℂ) * u p
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (Fin.last m))] at e
    simpa using add_right_cancel e
  rw [hX, hP] at hinv
  rw [potentialNumerator_eq w hneg, potentialNumerator_eq w h, hXneg,
    show (fun p => Units.mk0 (exp (2 * (-u) p)) (exp_ne_zero _)) = fun p => ((sq ∘ u) p)⁻¹ from
      funext fun p => Units.ext (by simp [sq, exp_neg])]
  simp only [Pi.neg_apply, Finset.sum_neg_distrib, exp_neg, inv_inv, Units.val_inv_eq_inv_val]
  have hc : ((crossingProduct w (expUnits u) : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  have he : exp (∑ p : Fin m, u p.castSucc) ≠ 0 := exp_ne_zero _
  field_simp
  simp only [Function.comp_def, sq] at hinv ⊢
  linear_combination hinv

end BraidWord

/-- The coefficient sum at inverted variables is that of the polynomial with inverted exponents. -/
theorem squaresHom_neg {k : ℕ} (w : Fin k → ℂ) (p : AddMonoidAlgebra ℤ (Fin k → ℚ)) :
    squaresHom (-w) p = squaresHom w (negExponents p) := by
  suffices squaresHom (-w) = (squaresHom w).comp negExponents from DFunLike.congr_fun this p
  refine AddMonoidAlgebra.ringHom_ext (fun a => ?_) fun v => ?_
  · simp [negExponents, squaresHom]
  · simp [negExponents_single]

/-- The value at inverted variables is that of the polynomial with inverted exponents, the sign
changed for a knot. -/
theorem alexanderConwayValue_apply_neg {k : ℕ} (p : AddMonoidAlgebra ℤ (Fin k → ℚ))
    (w : Fin k → ℂ) :
    alexanderConwayValue p (-w) =
      (if k = 1 then -1 else 1) * alexanderConwayValue (negExponents p) w := by
  rw [alexanderConwayValue, alexanderConwayValue, ← squaresHom_apply, ← squaresHom_apply,
    squaresHom_neg]
  split_ifs with hk
  · subst hk
    simp only [Fin.prod_univ_one, Pi.neg_apply, neg_neg]
    rw [← neg_sub (exp (w 0)), div_neg, neg_one_mul]
  · simp

/-- The closure of a word on `n + 1` strands labelled by `m` components has `n + 1` of the parity
of `m` and the crossings. -/
theorem BraidGroup.IsLabelledClosure.neg_one_pow_strands {n : ℕ} {w : BraidWord (n + 1)}
    {F : SpatialFramedLink} {c : Fin (n + 1) → Fin F.numComponents}
    (h : IsLabelledClosure (ofWord w) F c) :
    (-1 : ℂ) ^ (n + 1 + w.length) = (-1) ^ F.numComponents := by
  obtain ⟨v, hvw, L, hL, strand, e, hP, -, -⟩ := h
  have hrep : v.closureDiagram.Represents L :=
    ⟨L, Link.isIsotopic_refl L, hL, strand, hP⟩
  have hlen : (-1 : ℂ) ^ w.length = (-1) ^ v.length := by
    rw [BraidWord.neg_one_pow_length, BraidWord.neg_one_pow_length, hvw]
  rw [pow_add, hlen, Canon.neg_one_pow_strands, hrep.numComponents_eq,
    Fin.equiv_iff_eq.1 ⟨e⟩, show v.closureDiagram.numCrossings = v.length from rfl, pow_add,
    mul_assoc, ← mul_pow]
  simp

/-- Inverting every variable multiplies the Alexander–Conway function of a link of `m` components
by `(-1) ^ m`. -/
theorem Link.IsAlexanderConwayFunction.apply_neg {L : Link} {f : (Fin L.numComponents → ℂ) → ℂ}
    (hf : L.IsAlexanderConwayFunction f) (u : Fin L.numComponents → ℂ) :
    f (-u) = (-1) ^ L.numComponents * f u := by
  classical
  obtain ⟨L₁, hiso, hg⟩ := L.exists_isIsotopic_isGeneric
  obtain ⟨⟨L', φ, hφ⟩, rfl, -⟩ :=
    (L₁.blackboard hg.immersed).exists_isIsotopic_toLink_eq hiso.symm
  obtain ⟨N, β, c, hc⟩ := BraidGroup.exists_isLabelledClosure ⟨L', φ, hφ⟩
  obtain ⟨w, rfl⟩ := BraidGroup.ofWord_surjective β
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := by
    obtain ⟨p, -⟩ := hc.surjective ⟨0, Nat.pos_of_ne_zero hf.1.1⟩
    exact ⟨N - 1, by have := p.isLt; omega⟩
  obtain ⟨⟨-, p, hp, -, rfl⟩, hw⟩ := hf
  -- inverting the variables keeps the polynomial up to sign
  obtain ⟨-, -, -, -, hs⟩ := hp
  obtain ⟨σ, hσ⟩ : ∃ σ : ℂ, ∀ v, alexanderConwayValue p (-v) = σ * alexanderConwayValue p v := by
    replace hs : negExponents p = p ∨ negExponents p = -p := hs
    have hv := fun v => alexanderConwayValue_apply_neg p v
    rcases hs with e | e
    · exact ⟨_, fun v => by rw [hv, e]⟩
    · exact ⟨-(if L'.numComponents = 1 then -1 else 1), fun v => by
        rw [hv, e, alexanderConwayValue, alexanderConwayValue, ← squaresHom_apply,
          ← squaresHom_apply, map_neg]; ring⟩
  by_cases h0 : ∀ v, (∀ j, exp (v j) ≠ exp (-v j)) → alexanderConwayValue p v = 0
  · have hz : alexanderConwayValue p = alexanderConwayValue (0 : AddMonoidAlgebra ℤ _) :=
      alexanderConwayValue_eq_of_forall fun v hv => by
        rw [h0 v hv, alexanderConwayValue]; simp
    rw [hz]; simp [alexanderConwayValue]
  push Not at h0
  obtain ⟨v, hv, hv0⟩ := h0
  suffices σ = (-1) ^ L'.numComponents by rw [hσ, this]
  have hd := sub_ne_zero.2 (hv (c (Fin.last n)))
  have hfix : BraidWord.labelThrough w (v ∘ c) = v ∘ c := by
    rw [BraidWord.labelThrough_eq_comp_toPerm]
    funext q
    exact congrArg v ((hc.apply_eq_iff _ q).2 ⟨-1, by simp⟩)
  have h1 := hw φ hφ n w c hc v (hv _)
  have h2 := hw φ hφ n w c hc (-v) (by
    simp only [Pi.neg_apply, neg_neg]
    exact (hv _).symm)
  rw [show (-v) ∘ c = -(v ∘ c) from rfl, BraidWord.potentialNumerator_neg hfix fun q => hv _,
    ← h1, hσ] at h2
  simp only [Pi.neg_apply, neg_neg] at h2
  have hpar := hc.neg_one_pow_strands
  rw [show n + 1 + w.length = n + w.length + 1 by ring, pow_succ] at hpar
  refine mul_right_cancel₀ (mul_ne_zero hv0 hd) ?_
  rw [← hpar]
  linear_combination -h2

end Canon
