/-
Tangent data constant in a family of coframes.
-/
import Canon.Lemmas.Manifold.Pontryagin.CoframeOn

/-!
# Tangent data constant in a family of coframes

Smooth coframes on open sets that agree on the overlaps give, near a closed subset of the union,
tangent data whose injection is the coframe followed by the first inclusion and whose left inverse
is the first projection followed by its inverse.

## Main definitions

* `Manifold.IsCoframeOn I Φ U`.

## Main results

* `Manifold.exists_tangentData_of_coframes`: the data.
* `Manifold.coframe_eq_of_comp_eq`: coframes carried by two maps agree where one map factors through
  the other and carries coframe to coframe.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The coframe `Φ` is smooth and invertible on `U`. -/
def IsCoframeOn (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] (Φ : M → E →L[ℝ] P) (U : Set M) :
    Prop :=
  ∀ x ∈ U, IsSmoothCoframeAt I Φ x ∧ IsSmoothFrameAt I (fun y => (Φ y).inverse) x ∧
    (Φ x).IsInvertible

/-- **Data constant in a family of coframes** near a closed subset of the union of their domains. -/
theorem exists_tangentData_of_coframes [T2Space M] [CompactSpace M] {ι : Type*} {U : ι → Set M}
    (hU : ∀ i, IsOpen (U i)) {Φ : ι → M → E →L[ℝ] P}
    (hΦ : ∀ i, IsCoframeOn I (Φ i) (U i))
    (hag : ∀ i j x, x ∈ U i → x ∈ U j → Φ i x = Φ j x) {C : Set M} (hC : IsClosed C)
    (hCU : C ⊆ ⋃ i, U i) :
    ∃ (n : ℕ) (D : TangentData I M (P × (Fin n → E))), ∀ᶠ x in 𝓝ˢ C, ∀ i, x ∈ U i →
      D.incl x = (ContinuousLinearMap.inl ℝ P (Fin n → E)).comp (Φ i x) ∧
      D.proj x = (Φ i x).inverse.comp (ContinuousLinearMap.fst ℝ P (Fin n → E)) := by
  classical
  let Ψ (x : M) : E →L[ℝ] P := if h : ∃ i, x ∈ U i then Φ h.choose x else 0
  have hΨ (i : ι) (x : M) (hx : x ∈ U i) : Ψ x = Φ i x := by
    have h : ∃ i, x ∈ U i := ⟨i, hx⟩
    exact (dif_pos h).trans (hag _ _ x h.choose_spec hx)
  have hev (i : ι) (x : M) (hx : x ∈ U i) : Ψ =ᶠ[𝓝 x] Φ i :=
    eventuallyEq_of_mem ((hU i).mem_nhds hx) (hΨ i)
  obtain ⟨n, D, hD⟩ := exists_tangentData_eq_of_isClosed (I := I) (isOpen_iUnion hU) hC hCU
    (Φ := Ψ) (Ψ := fun x => (Ψ x).inverse) (fun x hx => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact (hΦ i x hi).1.congr_of_eventuallyEq ((hev i x hi).mono fun y hy => by
        simp only [hy])) (fun x hx => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact (hΦ i x hi).2.1.congr_of_eventuallyEq ((hev i x hi).mono fun y hy => by
        simp only [hy])) fun x hx v => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      show (Ψ x).inverse (Ψ x v) = v
      rw [hΨ i x hi]
      exact (hΦ i x hi).2.2.inverse_apply_self v
  exact ⟨n, D, hD.mono fun x hx i hi => by rw [← hΨ i x hi]; exact hx⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Coframes carried by two maps agree at a point where the second map factors through the first by
a map that carries one coframe to the other. -/
theorem coframe_eq_of_comp_eq {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {N₁ : Type*} [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    {N₂ : Type*} [TopologicalSpace N₂] [ChartedSpace H₂ N₂]
    {g₁ : N₁ → M} {g₂ : N₂ → M} {j : N₂ → N₁} {p : N₂}
    {Θ₁ : E₁ →L[ℝ] P} {Θ₂ : E₂ →L[ℝ] P} {Φ₁ Φ₂ : E →L[ℝ] P}
    (h₁ : MDifferentiableAt I₁ I g₁ (j p)) (hj : MDifferentiableAt I₂ I₁ j p)
    (hg : g₂ =ᶠ[𝓝 p] g₁ ∘ j)
    (hi : Function.Surjective (show E₂ →L[ℝ] E from mfderiv I₂ I g₂ p))
    (hΦ₁ : Φ₁.comp (show E₁ →L[ℝ] E from mfderiv I₁ I g₁ (j p)) = Θ₁)
    (hΦ₂ : Φ₂.comp (show E₂ →L[ℝ] E from mfderiv I₂ I g₂ p) = Θ₂)
    (hΘ : Θ₁.comp (show E₂ →L[ℝ] E₁ from mfderiv I₂ I₁ j p) = Θ₂) : Φ₁ = Φ₂ := by
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨u, rfl⟩ := hi v
  have hd : (show E₂ →L[ℝ] E from mfderiv I₂ I g₂ p) u =
      (show E₁ →L[ℝ] E from mfderiv I₁ I g₁ (j p))
        ((show E₂ →L[ℝ] E₁ from mfderiv I₂ I₁ j p) u) :=
    DFunLike.congr_fun (hg.mfderiv_eq.trans (mfderiv_comp p h₁ hj)) u
  refine Eq.trans ?_ (DFunLike.congr_fun (hΘ.trans hΦ₂.symm) u)
  exact (congrArg Φ₁ hd).trans (DFunLike.congr_fun hΦ₁ _)

end Manifold

end
