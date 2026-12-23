import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.EquivalentCones
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.ValueCones
import Canon.Lemmas.Checks.Proofs.HigherCat.Operadic.Extension
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.CutBaseChange
import Canon.Lemmas.InfinityCat.EquivalentOverPullback
import Canon.Lemmas.InfinityCat.Monadicity.FamilyCalculus
import Canon.Lemmas.InfinityCat.Proofs.TerminalColimit
import Canon.Lemmas.LanglandsSpectral.TORI.EquivalentOverCalculus
import Canon.Lemmas.FurtherNotions.GluedExcision.LocalizationColimits
import Canon.Lemmas.SSet.CofilteredNerve

/-!
# Composite algebras, tested on cofinal shapes

An algebra `M` of shape `I` in the monoidal infinity-category of a symmetric monoidal one is
composite if its value at every morphism `ξ` from the corolla to `I` is the colimit of its values at
the cellular morphisms through which `ξ` factors.  It suffices to test this, up to equivalence and
in the symmetric monoidal infinity-category, on a diagram that is cofinal in these factorisations.

## Main results

* `Checks.PointedMorita.exists_isColimitCocone_of_restrict`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open Checks.OperadicExtension ComparisonTheorems.CompositeAlgebra

namespace Checks.PointedMorita

variable {n : ℕ} {C K V : SSet.{u}}

/-- A family of triangles in a nerve whose sides opposite to the vertex `0` are one identity is
degenerate. -/
theorem eq_σ_one_of_const {D : Type u} [Category.{0} D] {w : K ⊗ Δ[2] ⟶ nerve D}
    {d : (nerve D) _⦋0⦌} (h : K ◁ stdSimplex.δ 0 ≫ w = const d) :
    w = K ◁ stdSimplex.σ 1 ≫ K ◁ stdSimplex.δ 1 ≫ w := by
  have e : w = K ◁ stdSimplex.σ 1 ≫ K ◁ stdSimplex.δ 2 ≫ w := by
    refine Monadicity.nerve_prism_hom_ext ?_ ?_
    · rw [reassoc_of% whiskerLeft_δ_two_σ_one]
    · rw [reassoc_of% whiskerLeft_δ_zero_σ_one, reassoc_of% ι₁_whiskerLeft_δ_two, h, comp_const,
        comp_const]
  have e' : K ◁ stdSimplex.δ 1 ≫ w = K ◁ stdSimplex.δ 2 ≫ w := by
    conv_lhs => rw [e]
    rw [reassoc_of% whiskerLeft_δ_one_σ_one]
  rw [e', ← e]

variable {p : C ⟶ NDelta.{u} n} {q : V ⟶ NFin.{u}} {t : C ⟶ V} {I : Fin n → SimplexCategory}
  {M : NDelta.over.{u} I ⟶ C} {ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I}

/-- The values of an algebra at the cellular morphisms through which `ξ` factors map to its value at
`ξ` by morphisms over active ones. -/
theorem isActiveEdge_component (hM : M ≫ p = NDelta.overProj I)
    (k : (nerve (DeltaN.ActCell ξ)ᵒᵖ) _⦋0⦌) : NDelta.IsActiveEdge (SSet.yonedaEquiv
      (lift (const k) (𝟙 Δ[1]) ≫ nerveCocone (DeltaN.ActCell.cocone ξ) ≫ M ≫ p)) := by
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective k
  rw [hM, ← Category.assoc, SSet.yonedaEquiv_comp]
  exact (congrArg (fun e => NDelta.IsActiveEdge ((NDelta.overProj I).app _ e))
    (component_nerveHomotopy (DeltaN.ActCell.cocone ξ).ι a)).mpr a.unop.2.1

/-- **The values of an algebra as colimits, tested on a cofinal shape.**  Let `p` be the pullback of
a symmetric monoidal infinity-category along the cut functor.  The value at `ξ` of a map `M` from
the objects over `I` is the colimit of its values at the factorisations of `ξ` if this holds for
those selected by a cofinal map `L`.  The family `W` of triangles consists of the tensor products of
these values and the maps from these to their colimit, with the maps of `M` as composites. -/
theorem exists_isColimitCocone_of_restrict (hq : IsCoCartesianFibration q)
    (sq : IsPullback t p q (NDelta.cut.{u} n)) (hM : M ≫ p = NDelta.overProj I)
    {L : K ⟶ nerve (DeltaN.ActCell ξ)ᵒᵖ} (hL : InfinityCat.IsCofinal L)
    {W : K ⊗ Δ[2] ⟶ V} {h : K ⊗ Δ[1] ⟶ (underlying q : SSet.{u})}
    {x : (underlying q : SSet.{u}) _⦋0⦌}
    (h₁ : AreNaturallyEquivalentOver q (K ◁ stdSimplex.δ 1 ≫ W)
      (L ▷ Δ[1] ≫ nerveCocone (DeltaN.ActCell.cocone ξ) ≫ M ≫ t))
    (h₂ : ∀ k : K _⦋0⦌, IsCoCartesianEdge q
      (SSet.yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ K ◁ stdSimplex.δ 2 ≫ W)))
    (h₀ : K ◁ stdSimplex.δ 0 ≫ W = h ≫ (underlying q).ι) (hx : IsColimitCocone h x) :
    ∃ k y, FactorsThrough p (nerveCocone (DeltaN.ActCell.cocone ξ) ≫ M) k ∧
      IsColimitCocone k y := by
  have hp : IsCoCartesianFibration p := hq.of_isPullback sq
  have := hq.1
  have := hp.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory V := quasicategory_of_innerFibration q
  have : Quasicategory (NDelta.{u} n) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory C := quasicategory_of_innerFibration p
  have : Quasicategory (deltaUnderlying n p : SSet.{u}) := quasicategory_fibre p _
  let v : (NDelta.over.{u} I) _⦋0⦌ := nerveEquiv.symm (op (Over.mk ξ))
  let y : (deltaUnderlying n p : SSet.{u}) _⦋0⦌ := ⟨M.app _ v,
    (vertex_mem_fibre_iff p _ _).2 (congrArg (fun φ => φ.app _ v) hM)⟩
  obtain ⟨G, k, G₁, G₂, G₀, hk⟩ := exists_activeFactorisation hp (x := y)
    (g := nerveCocone (DeltaN.ActCell.cocone ξ) ≫ M)
    ((ι₁_nerveCocone_assoc _ _).trans (const_comp _ _)) fun k => by
      rw [← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc]
      exact isActiveEdge_component hM k
  have H : FactorsThrough p _ k := ⟨G, G₁, G₂, G₀⟩
  refine ⟨k, y, H, (hL.isColimitCocone_precomp_iff hk).1 ?_⟩
  have hK (y : (deltaUnderlying n p : SSet.{u}) _⦋0⦌) :
      IsColimitCocone (const y : K ⊗ Δ[1] ⟶ (deltaUnderlying n p : SSet.{u})) y := by
    obtain ⟨s, ⟨hs⟩⟩ := exists_isTerminal_actCell ξ
    have : IsCofiltered (DeltaN.ActCell ξ)ᵒᵖ := .of_isInitial _ (Limits.initialOpOfTerminal hs)
    have := (hL.isColimitCocone_precomp_iff (comp_const _ y)).2
      (FurtherNotions.GluedExcision.isColimitCocone_const_of_isContractible
        isContractible_nerve_of_isCofiltered (nerveEquiv.symm (op s)) y)
    rwa [comp_const] at this
  let b : K ⊗ Δ[1] ⟶ NDelta.{u} n := L ▷ Δ[1] ≫ nerveCocone (DeltaN.ActCell.cocone ξ) ≫ M ≫ p
  have hb : ι₁ ≫ b = const (NDelta.corolla n) := by
    have hv : (const v : nerve (DeltaN.ActCell ξ)ᵒᵖ ⟶ _) ≫ M ≫ p = const (NDelta.corolla n) := by
      rw [hM, const_comp]
      rfl
    rw [ι₁_comp_assoc, ι₁_nerveCocone_assoc]
    exact (congrArg (L ≫ ·) hv).trans (comp_const _ _)
  have hW₀ : K ◁ stdSimplex.δ 0 ≫ W ≫ q = const (NFin.pt 1) := by
    rw [reassoc_of% h₀, fibre_ι_comp, comp_const]
  have hW : W ≫ q = (K ◁ stdSimplex.σ 1 ≫ b) ≫ NDelta.cut n := by
    have e : K ◁ stdSimplex.δ 1 ≫ W ≫ q = b ≫ NDelta.cut n :=
      (Category.assoc _ _ _).symm.trans
        ((CatTransfer.comp_eq_of_areNaturallyEquivalentOver h₁).symm.trans
          (by simp only [b, Category.assoc, sq.w]))
    exact (eq_σ_one_of_const hW₀).trans
      ((congrArg (K ◁ stdSimplex.σ 1 ≫ ·) e).trans (Category.assoc _ _ _).symm)
  have hp₀ : (K ◁ stdSimplex.δ 0 ≫ sq.lift _ _ hW) ≫ p = const (NDelta.corolla n) := by
    rw [Category.assoc, sq.lift_snd, reassoc_of% whiskerLeft_δ_zero_σ_one, hb, comp_const]
  obtain ⟨e, he⟩ := exists_deltaUnderlying_iso_of_isPullback_cut sq
  let h' : K ⊗ Δ[1] ⟶ (deltaUnderlying n p : SSet.{u}) :=
    Subcomplex.lift _ (range_le_fibre p _ _ hp₀)
  have hh' : h' ≫ e.hom = h := by
    rw [← cancel_mono (underlying q).ι, Category.assoc, he, Subcomplex.lift_ι_assoc, Category.assoc,
      sq.lift_fst, h₀]
  have H' : FactorsThrough p (K ◁ stdSimplex.δ 1 ≫ sq.lift _ _ hW) h' :=
    ⟨sq.lift _ _ hW, rfl, fun k => ⟨?_, ?_⟩, (Subcomplex.lift_ι _ _).symm⟩
  · refine (H.whiskerRight L).isColimitCocone_of_areNaturallyEquivalentOver hp hK H' ?_ ?_
      (x' := e.inv.app _ x) ?_
    · refine .of_isPullback sq ?_ ?_
      · rw [Category.assoc (K ◁ stdSimplex.δ 1), sq.lift_snd, reassoc_of% whiskerLeft_δ_one_σ_one]
        simp only [b, Category.assoc]
      · rw [Category.assoc (K ◁ stdSimplex.δ 1), sq.lift_fst]
        simpa only [Category.assoc] using LanglandsSpectral.areNaturallyEquivalentOver_symm h₁
    · rw [ι₁_comp_assoc, hk, comp_const]
    · refine (isColimitCocone_comp_iso_iff e.hom h' _).1 ?_
      rwa [hh', ← NatTrans.comp_app_apply, e.inv_hom_id]
  · refine (Straightening.isCoCartesianEdge_app_iff_of_isPullback hq sq _).1 ?_
    rw [← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc, sq.lift_fst]
    exact h₂ k
  · rw [← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc, sq.lift_snd,
      reassoc_of% whiskerLeft_δ_two_σ_one, lift_whiskerRight_assoc, const_comp]
    exact isActiveEdge_component hM _

end Checks.PointedMorita
