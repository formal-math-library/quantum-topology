/-
Lifts to `SL(2, ℝ)` of a Fuchsian group that agree on simple closed curves.
-/
import Canon.Lemmas.Links5.Proofs.SpinLift.Deck
import Canon.Lemmas.Links5.Proofs.SpinLift.SimpleCurves
import Canon.Lemmas.Skein.RogerYang.Independence.DeckLoops

/-!
# Lifts of a Fuchsian group and simple closed curves

Two subgroups of `SL(2, ℝ)` without `-1` that uniformise a surface through the same map `p` are
lifts of the same Fuchsian group.  They differ by a homomorphism of the fundamental group to
`{1, -1}`.  So they are equal as soon as they have an element in common over every simple closed
curve.

## Main statement

* `Links5.SpinLift.le_of_forall_simple`: a lift lies in another one when they have common elements
  over the simple closed curves.
-/

open UpperHalfPlane Teichmuller
open scoped Manifold ContDiff MatrixGroups

namespace Links5.SpinLift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {p : ℍ → S} {Γ Γ' : Subgroup SL(2, ℝ)}

/-- **Lifts of a Fuchsian group are determined by the simple closed curves.**  Let `Γ` and `Γ'` be
subgroups of `SL(2, ℝ)` without `-1` that uniformise an oriented surface through the same map `p`.
If over every simple closed curve there is an element of both groups, then `Γ ≤ Γ'`. -/
theorem le_of_forall_simple [BoundarylessManifold I S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) (h : IsUniformization Γ p) (hneg : -1 ∉ Γ)
    (h' : IsUniformization Γ' p) (hneg' : -1 ∉ Γ')
    (hs : ∀ γ : C(Circle, S), Function.Injective γ →
      ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)) →
      (∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) →
      ∃ (l : C(ℝ, ℍ)) (M : SL(2, ℝ)), (∀ s, p (l s) = γ (Circle.exp (2 * Real.pi * s))) ∧
        M • l 0 = l 1 ∧ M ∈ Γ ∧ M ∈ Γ') : Γ ≤ Γ' := by
  classical
  have hq := isQuotientCoveringMap h hneg
  have hex : ∀ M : SL(2, ℝ), -M ∈ Γ' → M ∉ Γ' := fun M hM' hM => hneg' <| by
    have := Γ'.mul_mem hM' (Γ'.inv_mem hM)
    rwa [neg_mul, mul_inv_cancel] at this
  have hor : ∀ M ∈ Γ, M ∈ Γ' ∨ -M ∈ Γ' := fun M hM =>
    mem_or_neg_mem h' (h.apply_smul hM)
  have : PathConnectedSpace S := h.2.1.surjective.pathConnectedSpace h.2.1.continuous
  -- the difference of the two lifts
  let sgn : Γ →* ℤˣ :=
    { toFun := fun M => if (M : SL(2, ℝ)) ∈ Γ' then 1 else -1
      map_one' := if_pos Γ'.one_mem
      map_mul' := fun ⟨A, hA⟩ ⟨B, hB⟩ => by
        rcases hor A hA with h1 | h1 <;> rcases hor B hB with h2 | h2
        · simp [h1, h2, Γ'.mul_mem h1 h2]
        · simp [h1, hex B h2, hex (A * B) (mul_neg A B ▸ Γ'.mul_mem h1 h2)]
        · simp [h2, hex A h1, hex (A * B) (neg_mul A B ▸ Γ'.mul_mem h1 h2)]
        · simp [hex A h1, hex B h2, neg_mul_neg A B ▸ Γ'.mul_mem h1 h2] }
  let e : p ⁻¹' {p UpperHalfPlane.I} := ⟨UpperHalfPlane.I, rfl⟩
  have hχ := character_eq_one hE o (χ := sgn.comp (hq.deckEquiv e).toMonoidHom)
    fun γ hinj hsm hreg g hg => by
      obtain ⟨l, M, hl, hMl, hM, hM'⟩ := hs γ hinj hsm hreg
      have hc := hq.isConj_deckEquiv e hg hl (a := ⟨M, hM⟩) hMl
      have h1 := isConj_iff_eq.1 (sgn.map_isConj hc)
      refine h1.trans ?_
      rw [map_inv, show sgn ⟨M, hM⟩ = 1 from if_pos hM', inv_one]
  intro M hM
  have h1 := DFunLike.congr_fun hχ ((hq.deckEquiv e).symm ⟨M, hM⟩)
  have h2 : sgn ⟨M, hM⟩ = 1 := by simpa using h1
  by_contra h3
  exact absurd ((if_neg h3).symm.trans h2) (by decide)

end Links5.SpinLift
