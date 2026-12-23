import Canon.Lemmas.Subfactor.ExpectationVector
import Canon.Lemmas.Subfactor.PimsnerPopaSum
import Canon.Lemmas.Subfactor.TraceExpectation
import Canon.Lemmas.VonNeumann.Bicommutant

/-!
# A Jones projection on the Hilbert space of the factors

Let `N ≤ M` be factors on a Hilbert space `H`, `N` of type II₁, `τ` a trace of `M`, `E` the
trace-preserving conditional expectation of `M` onto `N`, and `b` a finite Pimsner–Popa basis of
`M` over `N`. The Jones projection of the inclusion is usually constructed on the space `L²(M)`.
This file constructs one on `H` itself: a projection `e` in the commutant of `N` with
`e * x * e = E x * e` for `x` in `M` and `∑ i, b i * e * star (b i) = 1`
(`Subfactor.exists_jonesProjection`).

The subspaces `S` of `H` that are invariant under `N` and on which `⟪ξ, x η⟫ = ⟪ξ, E x η⟫` for
all `x` in `M` are ordered by inclusion. For the projection `e` onto the closure of a maximal
one, `∑ i, b i * e * star (b i)` is a projection of the commutant of `M`; were it not `1`, the
range of its complement would hold a vector whose vector functional is `x ↦ τ (q * x)` with `q`
in `N` (`VonNeumannAlgebra.IsTrace.exists_vector_inner_apply_eq_trace_mul`), and the orbit of
that vector under `N` could be added to `S`.
-/

open scoped InnerProductSpace ComplexOrder
open VonNeumannAlgebra

namespace Subfactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {N M : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)}
variable {ι : Type*} [Fintype ι] {b : ι → H →L[ℂ] H}

/-! ### The sum `∑ i, b i * e * star (b i)` -/

namespace IsQuasiBasis

/-- If `e * x * e = E x * e` for all `x` in `M`, then `(∑ i, b i * e * star (b i)) * e = e`. -/
theorem sum_mul_mul_star_mul_self (hb : IsQuasiBasis M E b) {e : H →L[ℂ] H}
    (hexe : ∀ x ∈ M, e * x * e = E x * e) : (∑ i, b i * e * star (b i)) * e = e := by
  calc (∑ i, b i * e * star (b i)) * e = ∑ i, b i * (e * star (b i) * e) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [mul_assoc]
    _ = (∑ i, b i * E (star (b i) * 1)) * e := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hexe _ (star_mem (hb.mem i)), mul_one, mul_assoc]
    _ = e := by rw [hb.expansion (one_mem M), one_mul]

/-- If a projection `e` satisfies `e * x * e = E x * e` for all `x` in `M`, then
`∑ i, b i * e * star (b i)` is a projection. -/
theorem isStarProjection_sum_mul_mul_star (hb : IsQuasiBasis M E b) {e : H →L[ℂ] H}
    (he : IsStarProjection e) (hexe : ∀ x ∈ M, e * x * e = E x * e) :
    IsStarProjection (∑ i, b i * e * star (b i)) := by
  refine ⟨?_, ?_⟩
  · show (∑ i, b i * e * star (b i)) * (∑ j, b j * e * star (b j)) = ∑ j, b j * e * star (b j)
    calc (∑ i, b i * e * star (b i)) * (∑ j, b j * e * star (b j))
        = ∑ j, ∑ i, b i * e * star (b i) * (b j * e * star (b j)) := by
          rw [Finset.sum_mul_sum, Finset.sum_comm]
      _ = ∑ j, (∑ i, b i * E (star (b i) * b j)) * e * star (b j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          calc b i * e * star (b i) * (b j * e * star (b j))
              = b i * (e * (star (b i) * b j) * e) * star (b j) := by simp only [mul_assoc]
            _ = b i * E (star (b i) * b j) * e * star (b j) := by
                rw [hexe _ (mul_mem (star_mem (hb.mem i)) (hb.mem j))]
                simp only [mul_assoc]
      _ = ∑ j, b j * e * star (b j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hb.expansion (hb.mem j)]
  · rw [IsSelfAdjoint, star_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_mul, star_mul, star_star, he.isSelfAdjoint.star_eq, mul_assoc]

end IsQuasiBasis

/-! ### Subspaces on which the expectation is implemented -/

omit [CompleteSpace H] in
/-- An identity `⟪ξ, A η⟫ = ⟪ξ, B η⟫` on a subspace extends to its closure. -/
theorem inner_apply_eq_of_mem_topologicalClosure (S : Submodule ℂ H) (A B : H →L[ℂ] H)
    (h : ∀ ξ ∈ S, ∀ η ∈ S, ⟪ξ, A η⟫_ℂ = ⟪ξ, B η⟫_ℂ) :
    ∀ ξ ∈ S.topologicalClosure, ∀ η ∈ S.topologicalClosure, ⟪ξ, A η⟫_ℂ = ⟪ξ, B η⟫_ℂ := by
  have step : ∀ ξ ∈ S, ∀ η ∈ S.topologicalClosure, ⟪ξ, A η⟫_ℂ = ⟪ξ, B η⟫_ℂ := by
    intro ξ hξ η hη
    have hcl : IsClosed {η : H | ⟪ξ, A η⟫_ℂ = ⟪ξ, B η⟫_ℂ} :=
      isClosed_eq (continuous_const.inner A.continuous) (continuous_const.inner B.continuous)
    have hη' : η ∈ closure (S : Set H) := by
      rw [← Submodule.topologicalClosure_coe]; exact hη
    exact closure_minimal (fun η hη => h ξ hξ η hη) hcl hη'
  intro ξ hξ η hη
  have hcl : IsClosed {ξ : H | ⟪ξ, A η⟫_ℂ = ⟪ξ, B η⟫_ℂ} :=
    isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
  have hξ' : ξ ∈ closure (S : Set H) := by
    rw [← Submodule.topologicalClosure_coe]; exact hξ
  exact closure_minimal (fun ξ hξ => step ξ hξ η hη) hcl hξ'

/-- Let `S` be a subspace of `H` that is invariant under `N` and on which
`⟪ξ, x η⟫ = ⟪ξ, E x η⟫` for all `x` in `M`. The projection `e` onto the closure of `S` lies in
the commutant of `N` and satisfies `e * x * e = E x * e` for `x` in `M`. -/
theorem closureProj_mul_mul_closureProj (hE : IsExpectation N M E) (S : Submodule ℂ H)
    (hS : ∀ a ∈ N, ∀ ξ ∈ S, a ξ ∈ S)
    (hinner : ∀ ξ ∈ S, ∀ η ∈ S, ∀ x ∈ M, ⟪ξ, x η⟫_ℂ = ⟪ξ, E x η⟫_ℂ) :
    S.topologicalClosure.starProjection ∈ N.commutant ∧ ∀ x ∈ M,
      S.topologicalClosure.starProjection * x * S.topologicalClosure.starProjection =
        E x * S.topologicalClosure.starProjection := by
  set e := S.topologicalClosure.starProjection with he
  have heN : e ∈ N.commutant :=
    closureProj_mem S N.commutant
      (fun y hy ξ hξ => hS y (by rwa [N.commutant_commutant] at hy) ξ hξ)
  refine ⟨heN, fun x hx => ?_⟩
  have hcomm : E x * e = e * E x := mem_commutant_iff.1 heN _ (hE.map_mem hx)
  have hzero : e * (x * e - E x * e) = 0 := by
    ext u
    rw [mul_apply_eq_comp, zero_apply,
      Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
    intro ξ hξ
    have hη : e u ∈ S.topologicalClosure := Submodule.starProjection_apply_mem _ u
    have h1 := inner_apply_eq_of_mem_topologicalClosure S x (E x)
      (fun ξ hξ η hη => hinner ξ hξ η hη x hx) ξ hξ (e u) hη
    rw [sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, inner_sub_right, h1,
      sub_self]
  have hee : e * e = e := (isStarProjection_closureProj S).isIdempotentElem.eq
  calc e * x * e = e * (x * e - E x * e) + e * (E x * e) := by rw [mul_sub]; noncomm_ring
    _ = E x * e := by rw [hzero, zero_add, ← mul_assoc, ← hcomm, mul_assoc, hee]

/-! ### Existence of the Jones projection -/

variable {τ : (H →L[ℂ] H) → ℂ}

/-- **A Jones projection on the Hilbert space of the factors.** Let `N ≤ M` be factors on `H`,
`N` of type II₁, `τ` a trace of `M` and `b` a finite Pimsner–Popa basis of `M` for the
trace-preserving conditional expectation `E` onto `N`. There is a projection `e` of the
commutant of `N` with `e * x * e = E x * e` for `x` in `M` and `∑ i, b i * e * star (b i) = 1`. -/
theorem exists_jonesProjection (hτ : M.IsTrace τ) (hM : M.IsFactorB) (hN : N.IsIIOneFactor)
    (hNM : N ≤ M) (hb : IsQuasiBasis M (traceExpectation N τ) b) :
    ∃ e : H →L[ℂ] H, IsStarProjection e ∧ e ∈ N.commutant ∧
      (∀ x ∈ M, e * x * e = traceExpectation N τ x * e) ∧ ∑ i, b i * e * star (b i) = 1 := by
  have hE := hτ.isExpectation_traceExpectation hNM
  set E := traceExpectation N τ with hEdef
  -- the subspaces on which the expectation is implemented
  set 𝒮 : Set (Submodule ℂ H) := {S | (∀ a ∈ N, ∀ ξ ∈ S, a ξ ∈ S) ∧
    ∀ ξ ∈ S, ∀ η ∈ S, ∀ x ∈ M, ⟪ξ, x η⟫_ℂ = ⟪ξ, E x η⟫_ℂ} with h𝒮
  obtain ⟨S, hSmax⟩ : ∃ S, Maximal (· ∈ 𝒮) S := by
    refine zorn_le₀ 𝒮 fun c hc hchain => ?_
    rcases c.eq_empty_or_nonempty with rfl | hne
    · refine ⟨⊥, ⟨fun a _ ξ hξ => ?_, fun ξ hξ η _ x _ => ?_⟩, by simp⟩
      · rw [Submodule.mem_bot] at hξ ⊢
        rw [hξ, map_zero]
      · rw [Submodule.mem_bot] at hξ
        rw [hξ, inner_zero_left, inner_zero_left]
    · have hdir : DirectedOn (· ≤ ·) c := hchain.directedOn
      refine ⟨sSup c, ⟨fun a ha ξ hξ => ?_, fun ξ hξ η hη x hx => ?_⟩, fun z hz => le_sSup hz⟩
      · obtain ⟨S₁, hS₁, hξ₁⟩ := (Submodule.mem_sSup_of_directed hne hdir).1 hξ
        exact (Submodule.mem_sSup_of_directed hne hdir).2 ⟨S₁, hS₁, (hc hS₁).1 a ha ξ hξ₁⟩
      · obtain ⟨S₁, hS₁, hξ₁⟩ := (Submodule.mem_sSup_of_directed hne hdir).1 hξ
        obtain ⟨S₂, hS₂, hη₂⟩ := (Submodule.mem_sSup_of_directed hne hdir).1 hη
        rcases hchain.total hS₁ hS₂ with h12 | h21
        · exact (hc hS₂).2 ξ (h12 hξ₁) η hη₂ x hx
        · exact (hc hS₁).2 ξ hξ₁ η (h21 hη₂) x hx
  obtain ⟨hSN, hSinner⟩ := hSmax.prop
  set e := S.topologicalClosure.starProjection with he
  obtain ⟨heN, hexe⟩ := closureProj_mul_mul_closureProj hE S hSN hSinner
  have hep : IsStarProjection e := isStarProjection_closureProj S
  refine ⟨e, hep, heN, hexe, ?_⟩
  -- the projection `t = ∑ i, b i * e * star (b i)` of the commutant of `M`
  set t := ∑ i, b i * e * star (b i) with ht
  have htp : IsStarProjection t := hb.isStarProjection_sum_mul_mul_star hep hexe
  have hte : t * e = e := hb.sum_mul_mul_star_mul_self hexe
  have htM : t ∈ M.commutant := hb.sum_mul_mul_star_mem_commutant hE heN
  by_contra hne
  set f := 1 - t with hf
  have hfp : IsStarProjection f := htp.one_sub
  have hfM : f ∈ M.commutant := sub_mem (one_mem _) htM
  have hf0 : f ≠ 0 := fun h0 => hne (sub_eq_zero.1 h0).symm
  have hfe : f * e = 0 := by rw [hf, sub_mul, one_mul, hte, sub_self]
  obtain ⟨ξ, q, hξ0, hfξ, hqN, hqp, hξ⟩ :=
    hτ.exists_vector_inner_apply_eq_trace_mul hM hN hNM hfM hfp hf0
  -- vectors of `S` are fixed by `e`, hence killed by `f`
  have hSe : ∀ s ∈ S, e s = s := fun s hs => closureProj_apply_of_mem S hs
  have hfs : ∀ s ∈ S, f s = 0 := fun s hs => by
    rw [← hSe s hs, ← mul_apply_eq_comp, hfe, zero_apply]
  have hfsa : star f = f := hfp.isSelfAdjoint.star_eq
  -- vectors `y (a ξ)` with `y` in `M` are orthogonal to `S`
  have horth : ∀ s ∈ S, ∀ y ∈ M, ∀ a ∈ N, ⟪s, y (a ξ)⟫_ℂ = 0 := by
    intro s hs y hy a ha
    have h1 : y (a ξ) = f (y (a ξ)) := by
      rw [apply_apply_comm_of_mem_commutant hfM hy, apply_apply_comm_of_mem_commutant hfM (hNM ha),
        hfξ]
    rw [h1, ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      hfsa, hfs s hs, inner_zero_left]
  have horth' : ∀ s ∈ S, ∀ y ∈ M, ∀ a ∈ N, ⟪a ξ, y s⟫_ℂ = 0 := by
    intro s hs y hy a ha
    have h1 : a ξ = f (a ξ) := by
      rw [apply_apply_comm_of_mem_commutant hfM (hNM ha), hfξ]
    rw [h1, ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      hfsa, apply_apply_comm_of_mem_commutant hfM hy, hfs s hs, map_zero, inner_zero_right]
  -- the orbit of `ξ` under `N`
  have horbit : ∀ a₁ ∈ N, ∀ a₂ ∈ N, ∀ x ∈ M, ⟪a₁ ξ, x (a₂ ξ)⟫_ℂ = ⟪a₁ ξ, E x (a₂ ξ)⟫_ℂ := by
    intro a₁ ha₁ a₂ ha₂ x hx
    have h1 : ∀ y ∈ M, ⟪a₁ ξ, y (a₂ ξ)⟫_ℂ = τ (q * (star a₁ * y * a₂)) := by
      intro y hy
      rw [← hξ _ (mul_mem (mul_mem (star_mem (hNM ha₁)) hy) (hNM ha₂)), mul_apply_eq_comp,
        mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
    rw [h1 x hx, h1 (E x) (hE.map_mem' hx)]
    have h2 : q * (star a₁ * E x * a₂) = E (q * star a₁ * x * a₂) := by
      rw [hE.map_mul_mul (mul_mem hqN (star_mem ha₁)) hx ha₂]
      simp only [mul_assoc]
    rw [h2, hτ.traceExpectation_trace hNM
      (mul_mem (mul_mem (mul_mem (hNM hqN) (star_mem (hNM ha₁))) hx) (hNM ha₂))]
    simp only [mul_assoc]
  -- the larger subspace
  set O : Submodule ℂ H := Bicommutant.orbit N.toStarSubalgebra ξ with hO
  have hOmem : ∀ z, z ∈ O ↔ ∃ a ∈ N, a ξ = z := fun z => Submodule.mem_map
  have hmem : S ⊔ O ∈ 𝒮 := by
    refine ⟨fun a ha z hz => ?_, fun z₁ hz₁ z₂ hz₂ x hx => ?_⟩
    · obtain ⟨s, hs, o, ho, rfl⟩ := Submodule.mem_sup.1 hz
      obtain ⟨a', ha', rfl⟩ := (hOmem o).1 ho
      rw [map_add]
      exact Submodule.add_mem_sup (hSN a ha s hs) ((hOmem _).2 ⟨a * a', mul_mem ha ha', rfl⟩)
    · obtain ⟨s₁, hs₁, o₁, ho₁, rfl⟩ := Submodule.mem_sup.1 hz₁
      obtain ⟨s₂, hs₂, o₂, ho₂, rfl⟩ := Submodule.mem_sup.1 hz₂
      obtain ⟨a₁, ha₁, rfl⟩ := (hOmem o₁).1 ho₁
      obtain ⟨a₂, ha₂, rfl⟩ := (hOmem o₂).1 ho₂
      have hExM : E x ∈ M := hE.map_mem' hx
      rw [map_add, map_add, inner_add_left, inner_add_left, inner_add_right, inner_add_right,
        inner_add_right, inner_add_right, hSinner s₁ hs₁ s₂ hs₂ x hx, horth s₁ hs₁ x hx a₂ ha₂,
        horth s₁ hs₁ (E x) hExM a₂ ha₂, horth' s₂ hs₂ x hx a₁ ha₁,
        horth' s₂ hs₂ (E x) hExM a₁ ha₁, horbit a₁ ha₁ a₂ ha₂ x hx]
  have hle : S ⊔ O ≤ S := hSmax.le_of_ge hmem le_sup_left
  have hξS : ξ ∈ S := hle (Submodule.mem_sup_right ((hOmem ξ).2 ⟨1, one_mem _, rfl⟩))
  exact hξ0 (by rw [← hfξ, hfs ξ hξS])

end Subfactor
