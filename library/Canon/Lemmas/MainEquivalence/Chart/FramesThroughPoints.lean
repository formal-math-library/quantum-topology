import Canon.Lemmas.ClassicalLanglands.CurveBridge.GenericFibre
import Canon.Lemmas.MainEquivalence.Chart.FrameExists

/-!
# Frames of a torus bundle with given points on the second chart

A torus bundle on a curve has a section over an affine open subset through any finitely many closed
points.  So the second chart of a frame can be chosen to contain them.

## Main results

* `LanglandsStatement.exists_torusFrame_le`: frames inside two affine open subsets with sections.
* `LanglandsStatement.exists_torusFrame_subset`: frames with given points on the second chart.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.SplitTorus AlgebraicSet HopfAlgebra
open ClassicalLanglands ClassicalLanglands.CurveBridge

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **Frames inside two affine open subsets with sections**, the first of which may be shrunk. -/
theorem exists_torusFrame_le {P : BorelTorus k H Λ} (F : SchemeTorsor P.torusGroup X)
    {V₀ V₁ W : X.left.Opens} [Nonempty W] [Nonempty V₁] (h₀ : IsAffineOpen V₀)
    (h₁ : IsAffineOpen V₁) {s₀ : chartSpec V₀ ⟶ F.tot} {s₁ : chartSpec V₁ ⟶ F.tot}
    (hs₀ : s₀ ≫ F.proj = chartι h₀) (hs₁ : s₁ ≫ F.proj = chartι h₁) (hW : W ≤ V₀)
    (hcov : W ⊔ V₁ = ⊤) : ∃ w : TorusFrame F, w.cover.U₀ ≤ W ∧ w.cover.U₁ ≤ V₁ := by
  obtain ⟨C, hC₀, hC₁⟩ := Picard.exists_twoChartCover_le X.hom hcov
  have e₀ : (chartRes (hC₀.trans hW) ≫ s₀) ≫ F.proj = C.ι₀ := by
    rw [Category.assoc, hs₀]
    exact chartRes_chartι h₀ C.isAffineOpen₀ (hC₀.trans hW)
  have e₁ : (chartRes hC₁ ≫ s₁) ≫ F.proj = C.ι₁ := by
    rw [Category.assoc, hs₁]
    exact chartRes_chartι h₁ C.isAffineOpen₁ hC₁
  obtain ⟨τ, hτ, -⟩ := F.existsUnique_translation
    (algHomEquivSpec C.toTwoChartCurve.i₀ ≫ chartRes (hC₀.trans hW) ≫ s₀)
    (algHomEquivSpec C.toTwoChartCurve.i₁ ≫ chartRes hC₁ ≫ s₁)
    ((Category.assoc _ _ _).trans ((congrArg (algHomEquivSpec C.toTwoChartCurve.i₀ ≫ ·) e₀).trans
      (C.isPullback_ι.w.trans ((congrArg (algHomEquivSpec C.toTwoChartCurve.i₁ ≫ ·) e₁).symm.trans
        (Category.assoc _ _ _).symm))))
  exact ⟨{
    cover := C
    sect₀ := chartRes (hC₀.trans hW) ≫ s₀
    sect₁ := chartRes hC₁ ≫ s₁
    point := (AddMonoidAlgebra.lift k C.toTwoChartCurve.A Λ).symm (algHomEquivSpec.symm τ)
    sect₀_proj := e₀
    sect₁_proj := e₁
    transition := by
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hτ.symm }, hC₀, hC₁⟩

/-- **Frames of a torus bundle with given points on the second chart.** -/
theorem exists_torusFrame_subset {P : BorelTorus k H Λ} (F : SchemeTorsor P.torusGroup X)
    {Z : Set X.left} (hZ : Z.Finite) (hZ' : ∀ z ∈ Z, IsClosed {z}) :
    ∃ w : TorusFrame F, Z ⊆ w.cover.U₁ := by
  have := CurveBridge.isIntegral X.hom
  let _ : RightActObj (scheme k Λ) F.tot :=
    { act := F.act, act_one := F.action.act_one_point, act_mul := F.action.act_mul }
  have := F.flat
  have := F.surjective
  have := F.locallyOfFinitePresentation
  obtain ⟨V₀, h₀, s₀, hs₀, hne₀, -⟩ :=
    exists_isAffineOpen_section (C := X) (M := Λ) (π := F.proj) F.isPullback ∅
  -- an open subset without the points
  obtain ⟨t, -, ht⟩ := exists_ord_eq X.hom
    (hZ.preimage (Subtype.val_injective (p := fun z => IsClosed {z})).injOn).toFinset fun _ => 1
  obtain ⟨A, hgA, hA⟩ := exists_opens_ord_eq_zero X.hom fun _ : Unit => t
  have hne : Nonempty ↑(V₀ ⊓ A) := ⟨⟨_, genericPoint_mem V₀, hgA⟩⟩
  have hfin : {y : closedPoints X.left | y.1 ∉ V₀ ⊓ A}.Finite :=
    ((finite_compl_of_nonempty X.hom (V₀ ⊓ A) (hne.elim fun w => ⟨w.1, w.2⟩)).preimage
      Subtype.val_injective.injOn).subset fun y hy => ⟨trivial, hy⟩
  obtain ⟨V₁, h₁, s₁, hs₁, hne₁, hS⟩ :=
    exists_isAffineOpen_section (C := X) (M := Λ) (π := F.proj) F.isPullback hfin.toFinset
  obtain ⟨w, hw, -⟩ := exists_torusFrame_le F h₀ h₁ hs₀ hs₁ inf_le_left
    (top_le_iff.1 fun y _ => or_iff_not_imp_left.2 fun hy =>
      (eq_genericPoint_or_isClosed X.hom y).elim (fun h => h ▸ genericPoint_mem V₁)
        fun h => hS ⟨y, h⟩ (hfin.mem_toFinset.2 hy))
  refine ⟨w, fun z hz => (w.cover.sup_eq_top.ge (Opens.mem_top z)).resolve_left fun h => ?_⟩
  exact one_ne_zero ((ht ⟨z, hZ' z hz⟩ ((Set.Finite.mem_toFinset _).2 hz)).symm.trans
    ((hA ⟨z, hZ' z hz⟩).1 (hw h).2 ()))

end LanglandsStatement

end
