import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.CoefficientOver
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PairsAsChains
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ValuePairs
import Canon.Lemmas.MainEquivalence.Quotients.PairsOverAffine

/-!
# Maps to bundles with a root over an affine scheme

A map to bundles with a square root over an affine scheme is a map to bundles with a square root and
a map to the affine scheme.

## Main definitions and results

* `SatakeTheory.MainEquivalence.rootBase`: the point of the affine scheme under a bundle.
* `SatakeTheory.MainEquivalence.rootLift`: the map to bundles over the affine scheme.
* `SatakeTheory.MainEquivalence.nonempty_rootLift_pointsTo`: restrictions of such a bundle.
-/

noncomputable section

universe u

open CategoryTheory ClassicalLanglands LanglandsSpectral LanglandsStatement MainEquivalence
open AlgebraicGeometry
open DerivedGeometry (ClassicalPrestack)
open DerivedGeometry.ClassicalPrestack (fiberProductFst fiberProductSnd)
open SatakeTheory.OneLabel (based_ext)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {H : Type u} [CommRing H]
  [HopfAlgebra k H] {L : StackLine (bunStack X (hopfGroup k H))} {S : CommAlgCat.{u} k}
  {Y : ClassicalPrestack k}

variable (L S) in
/-- The point of the base under a bundle over an affine scheme. -/
abbrev rootBase :
    (squareRootGerbe (lineOver L S)).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory :=
  (squareRootGerbeProj _).comp (fiberProductSnd _ _)

variable (u : Y.toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory)
  (s : Y.toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory)

/-- The functions on `S` at the root of a point. -/
def rootLiftMap (y : Y.obj) : S ⟶ (squareRootGerbe L).p.obj (u.obj y) :=
  fromBase s y ≫ eqToHom (u.w_obj y).symm

/-- They are natural. -/
theorem rootLiftMap_comp {y y' : Y.obj} (m : y ⟶ y') :
    rootLiftMap u s y ≫ (squareRootGerbe L).p.map (u.map m) = rootLiftMap u s y' := by
  have h : (squareRootGerbe L).p.map (u.map m) = _ := Functor.congr_hom u.w m
  rw [h, rootLiftMap, rootLiftMap, Category.assoc]
  simp [← fromBase_comp_map s m]

/-- **Maps to bundles with a root over an affine scheme.** -/
def rootLift : Y.toBasedCategory ⥤ᵇ (squareRootGerbe (lineOver L S)).toBasedCategory where
  obj y := rootPoint (u.obj y) (rootLiftMap u s y)
  map m := rootPointMap (u.map m) (rootLiftMap_comp u s m)
  map_id y := rootOver_map_injective L (u.map_id y)
  map_comp f g := rootOver_map_injective L (u.map_comp f g)
  w := u.w

/-- The bundle without the base. -/
theorem rootLift_comp_rootOver : (rootLift u s).comp (rootOver L) = u :=
  rfl

/-- The functions on the base at a bundle. -/
theorem fromBase_rootPoint (Q : (squareRootGerbe L).obj) (f : S ⟶ (squareRootGerbe L).p.obj Q) :
    fromBase (rootBase L S) (rootPoint Q f) = f :=
  Category.comp_id f

/-- The base of the bundle. -/
theorem rootLift_comp_rootBase : (rootLift u s).comp (rootBase L S) = s :=
  ext_of_fromBase fun y => (fromBase_comp _ _ y).trans
    ((congrArg (· ≫ _) (fromBase_rootPoint _ _)).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (Category.comp_id _))))

/-- **Restrictions of a bundle over an affine scheme** are given by those of the bundle. -/
theorem nonempty_rootLift_pointsTo {c₀ : (squareRootGerbe L).obj}
    {c : (squareRootGerbe (lineOver L S)).obj} (m : c₀ ⟶ (rootOver L).obj c)
    {α : (affineBase ((squareRootGerbe (lineOver L S)).p.obj c)).toBasedCategory ⥤ᵇ
      (affineBase ((squareRootGerbe L).p.obj c₀)).toBasedCategory}
    (hα : affineMap α = (squareRootGerbe L).p.map m)
    {β : (affineBase ((squareRootGerbe (lineOver L S)).p.obj c)).toBasedCategory ⥤ᵇ
      (affineBase S).toBasedCategory} (hβ : affineMap β = fromBase (rootBase L S) c) :
    Nonempty (rootLift (α.comp (pointsTo (Z := squareRootGerbe L) c₀)) β ⟶
      pointsTo (Z := squareRootGerbe (lineOver L S)) c) := by
  let W := squareRootGerbe (lineOver L S)
  let e : (affineBase (W.p.obj c)).obj := basePoint _
  obtain ⟨θ, hθ⟩ := exists_pointsTo_iso (Q := squareRootGerbe L) m (R := W.p.obj c) rfl
  have hα' : α.obj e = ⟨W.p.obj c, (squareRootGerbe L).p.map m ≫ eqToHom rfl⟩ :=
    (obj_eq_fromBase α e).trans (congrArg (Sigma.mk _) (hα.trans (Category.comp_id _).symm))
  let P := (rootLift (α.comp (pointsTo (Z := squareRootGerbe L) c₀)) β).obj e
  let γ : (rootOver L).obj P ⟶ (rootOver L).obj c :=
    eqToHom (congrArg (pointsTo (Z := squareRootGerbe L) c₀).obj hα') ≫ θ.hom
  have hγ : (squareRootGerbe L).p.IsHomLift (𝟙 (W.p.obj c)) γ :=
    (IsHomLift.comp_eqToHom_lift_iff _ _ _ _).2 hθ
  have key {a b b' d : CommAlgCat.{u} k} (x : a ⟶ b) (h₁ : b = b') (h₂ : b' = d) (h₃ : d = b) :
      (x ≫ eqToHom h₁) ≫ eqToHom h₂ ≫ 𝟙 d ≫ eqToHom h₃ = x := by simp
  obtain ⟨μ, hμ⟩ := exists_rootOver_map_eq L (P := P) (Q := c) γ (by
    have h₁ : BunPoint.Hom.map γ.point = _ :=
      IsHomLift.fac' (squareRootGerbe L).p (𝟙 (W.p.obj c)) γ
    have h₂ : c.point.iso.hom = _ := @IsHomLift.fac' _ _ _ _ _ _ _ _ _ _ _ c.point.isHomLift
    have h₃ : c.point.snd.2 ≫ c.point.iso.inv = fromBase (rootBase L S) c := by
      refine (Iso.comp_inv_eq _).2 ?_
      rw [h₂]
      exact (key _ _ _ _).symm
    rw [h₃, h₁, ← hβ]
    exact (congrArg (· ≫ _) (Category.comp_id _)).trans (key (fromBase β e) _ _ _))
  have hμ' : W.p.IsHomLift (𝟙 (W.p.obj c)) μ :=
    ((rootOver L).isHomLift_iff (𝟙 (W.p.obj c)) μ).1 (hμ ▸ hγ)
  have h' : W.p.IsHomLift (𝟙 (W.p.obj c)) (pointLiftHom c e) :=
    (W.exists_lift c (𝟙 _)).choose_spec.choose_spec
  exact @ClassicalPrestack.nonempty_natTrans_of_isInitial _ _ _ _ e
    (Functor.Elements.isInitialOfCorepresentableBy (.coyoneda _)) _ _ (μ ≫ pointLiftHom c e)
      (IsHomLift.comp_lift_id_left' W.p (W.p.obj c) μ (𝟙 (W.p.obj c)) (pointLiftHom c e))

end SatakeTheory.MainEquivalence

end
