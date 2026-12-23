import Canon.AlgebraicTopology.Quasicategory.GeometricRealization
import Canon.InfinityCat.AltSlice
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.ComparisonMap
import Canon.Lemmas.InfinityCat.LocalObjects.UnderObjects
import Canon.Lemmas.InfinityCat.SpacesPoint

/-!
# Pointed spaces over the point

Over a base that maps to the point of spaces by the constant map, pointed spaces pull back to the
base: the point has one point.

See more: Lurie, *Higher topos theory*, Corollary 3.3.2.5.

## Main results

* `StatementNotions.Yoneda.isIso_fst_const_point`
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite SSet
  InfinityCat

noncomputable section

namespace StatementNotions.Yoneda

/-- Over a base that maps to the point of spaces by the constant map, the base change of pointed
spaces is the base. -/
theorem isIso_fst_const_point (B : SSet.{w + 1}) :
    IsIso (pullback.fst (SSet.const kanComplexNerve.point : B ⟶ kanComplexNerve.{w})
      (altSlice.forget (SSet.const kanComplexNerve.point : (Δ[0] : SSet.{w + 1}) ⟶
        kanComplexNerve.{w}))) := by
  let P := kanComplexNerve.point.{w}
  let π := altSlice.forget (SSet.const P : (Δ[0] : SSet.{w + 1}) ⟶ kanComplexNerve.{w})
  have := SSet.kanComplexNerve_isQuasicategory.{w}
  obtain ⟨G, hG₀, hG⟩ := altSliceUnder.exists_mk_eq (x := P) (fibre π P).ι
  have hG₁ : ι₁ ≫ G = SSet.const P := by
    rw [← altSliceUnder.mk_forget G hG₀, hG]
    exact fibre_ι_comp _ _
  obtain ⟨θ, hθ⟩ := MapSpace.exists_family_eq G hG₀ hG₁
  let ψ : SSet.mapSpace kanComplexNerve.{w} P P ⟶ fibre π P :=
    Subcomplex.lift (altSliceUnder.mk (mapSpaceEval _ _ _) MapSpace.ι₀_eval)
      (range_le_fibre _ P _ ((altSliceUnder.mk_forget _ _).trans MapSpace.ι₁_eval))
  have hψ : ψ ≫ (fibre π P).ι = altSliceUnder.mk (mapSpaceEval _ _ _) MapSpace.ι₀_eval :=
    Subcomplex.lift_ι _ _
  have hθψ : θ ≫ ψ = 𝟙 _ := by
    refine (cancel_mono (fibre π P).ι).1 ?_
    rw [Category.assoc, hψ, altSliceUnder.comp_mk, Category.id_comp]
    refine Eq.trans ?_ hG
    congr 1
  have hsub : ∀ m, Subsingleton
      ((fibre π P : SSet.{w + 1}).obj m) := fun m => by
    have h : Subsingleton ((SSet.mapSpace kanComplexNerve.{w} P P).obj m) :=
      SSet.homSpacePointSubsingleton P m.unop.len
    refine ⟨fun a b => ?_⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hθψ m) a).symm.trans
      ((congrArg (ψ.app m) (h.elim _ _)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hθψ m) b))
  obtain ⟨φ, -⟩ := MapSpace.exists_family_eq (M := (Δ[0] : SSet.{w + 1})) (a := P) (b := P)
    (SSet.const P) (SSet.comp_const _ _) (SSet.comp_const _ _)
  let s : (Δ[0] : SSet.{w + 1}) ⟶
      InfinityCat.altSlice (SSet.const P : (Δ[0] : SSet.{w + 1}) ⟶ kanComplexNerve.{w}) :=
    φ ≫ ψ ≫ (fibre π P).ι
  have hs : s ≫ π = SSet.const P := by
    rw [Category.assoc, Category.assoc]
    erw [fibre_ι_comp]
    rw [SSet.comp_const, SSet.comp_const]
  let g : B ⟶ pullback (SSet.const P : B ⟶ kanComplexNerve.{w}) π :=
    pullback.lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B ≫ s)
      (by rw [Category.assoc, hs, SSet.comp_const, SSet.comp_const])
  refine ⟨g, pullback.hom_ext ?_ ?_, pullback.lift_fst _ _ _⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm))
  · refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_)
    let snd' := pullback.snd (SSet.const P : B ⟶ kanComplexNerve.{w}) π
    have key : ∀ k : pullback (SSet.const P : B ⟶ kanComplexNerve.{w}) π ⟶
        InfinityCat.altSlice (SSet.const P : (Δ[0] : SSet.{w + 1}) ⟶ kanComplexNerve.{w}),
        k ≫ π = SSet.const P →
          k.app m x ∈ (fibre π P).obj m := fun k hk =>
      range_le_fibre _ P k hk m ⟨x, rfl⟩
    have h₁ := key snd' ((pullback.condition
      (f := (SSet.const P : B ⟶ kanComplexNerve.{w})) (g := π)).symm.trans
        (SSet.comp_const _ _))
    have hg : g ≫ snd' = stdSimplex.isTerminalObj₀.from B ≫ s := pullback.lift_snd _ _ _
    let q := pullback.fst (SSet.const P : B ⟶ kanComplexNerve.{w}) π
    have e : (q ≫ g) ≫ snd' = (q ≫ stdSimplex.isTerminalObj₀.from B) ≫ s :=
      (Category.assoc _ _ _).trans ((congrArg (q ≫ ·) hg).trans (Category.assoc _ _ _).symm)
    have h₂ := key ((q ≫ g) ≫ snd') ((congrArg (· ≫ π) e).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hs).trans (SSet.comp_const _ _))))
    exact congrArg Subtype.val ((hsub m).elim ⟨_, h₂⟩ ⟨_, h₁⟩)

end StatementNotions.Yoneda
