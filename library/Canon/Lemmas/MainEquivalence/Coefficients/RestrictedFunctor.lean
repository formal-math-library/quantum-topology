import Canon.Lemmas.ClassicalLanglands.Koszul.RegularTermwise
import Canon.Lemmas.MainEquivalence.Coefficients.RestrictedImage

/-!
# Koszul complexes of restricted modules, naturally

A closed subscheme of a smooth affine scheme is cut out by a regular sequence. The Koszul complex of
this sequence and of further operators on flat modules is that of operators on the subscheme that
extend the further ones, naturally in the modules.

## Main result

* `SatakeTheory.CoarseFunctor.Joint.exists_operatorConeFunctor_inverseImage`
-/

noncomputable section

universe u

open CategoryTheory CochainComplex DerivedGeometry DerivedGeometry.SmoothCrystals
open SatakeTheory.CoarseFunctor.Spencer

namespace SatakeTheory.CoarseFunctor.Joint

/-- Iterated cones of endomorphisms that are restricted along a functor: quasi-isomorphisms between
them are ones between the restricted iterated cones. -/
private theorem exists_comp_iteratedConeFunctor {B B₁ B₂ C : Type*} [Category* B] [Category* B₁]
    [Category* B₂] [Category* C] [Abelian C] {m n : ℕ} (F : B ⥤ B₁) (F' : B ⥤ B₂)
    {H : B₁ ⥤ CochainComplex C ℤ} {H' : B₂ ⥤ CochainComplex C ℤ} {u : Fin n → (H ⟶ H)}
    (hu : ∀ i j, u i ≫ u j = u j ≫ u i) {v : Fin m → (H' ⟶ H')}
    (hv : ∀ i j, v i ≫ v j = v j ≫ v i) {hu' hv'}
    (φ : iteratedConeFunctor (fun i => Functor.whiskerLeft F (u i)) hu' ⟶
      iteratedConeFunctor (fun j => Functor.whiskerLeft F' (v j)) hv')
    (hφ : ∀ X, QuasiIso (φ.app X)) :
    ∃ ψ : F ⋙ iteratedConeFunctor u hu ⟶ F' ⋙ iteratedConeFunctor v hv,
      ∀ X, QuasiIso (ψ.app X) :=
  ⟨{ app := φ.app, naturality := φ.naturality }, hφ⟩

attribute [local instance] functionsModule

variable {k R A : Type u} [Field k] [CommRing R] [CommRing A] [Algebra k R] [Algebra k A]
  [Algebra R A] [IsScalarTower k R A] [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)]

/-- **The Koszul complexes of operators on restrictions**, naturally. -/
theorem exists_operatorConeFunctor_inverseImage (hs : Function.Surjective (algebraMap R A)) {p : ℕ}
    {x : Fin p → R} (hker : RingHom.ker (algebraMap R A) = Ideal.span (Set.range x))
    (hx : ∀ j, IsSMulRegular (R ⧸ Ideal.span (x '' Set.Iio j)) (x j)) {B : Type*} [Category* B]
    {F : B ⥤ CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ}
    (hF : ∀ X q, Module.Flat R ((F.obj X).X q)) {m : ℕ}
    {w : Fin (m + p) → differentialOperators k R} (hw : ∀ i j, Commute (w i) (w j))
    (hwx : ∀ i : Fin p, w (i.castLE (Nat.le_add_left p m)) = mulOperator (x i))
    {v : Fin m → differentialOperators k A} (hv : ∀ i j, Commute (v i) (v j))
    (hwv : ∀ i r, (v i).1 (algebraMap R A r) = algebraMap R A ((w (i.addNat p)).1 r)) :
    ∃ φ : F ⋙ ModuleCat.operatorConeFunctor k hw ⟶
      (F ⋙ (inverseImage k R A).mapHomologicalComplex _) ⋙ ModuleCat.operatorConeFunctor k hv,
        ∀ X, QuasiIso (φ.app X) := by
  have hr (X q) := isRegularFamily_toImageOverConstants hs hker hx ((F.obj X).X q)
  have hwx' (i : Fin p) (M : ModuleCat.{u} (differentialOperators k R)) (y : M) :
      w (i.castLE (Nat.le_add_left p m)) • y = (mulOperator (k := k) (x i)) • y :=
    congrArg (· • y) (hwx i)
  let F' := F ⋙ (inverseImage k R A).mapHomologicalComplex (.up ℤ)
  obtain ⟨φ, hφ⟩ := exists_iteratedConeFunctor_map
    (F := F ⋙ (ModuleCat.overConstants k _).mapHomologicalComplex _)
    (N := F' ⋙ (ModuleCat.overConstants k _).mapHomologicalComplex _)
    (u := fun i => Functor.whiskerLeft F
      (NatTrans.mapHomologicalComplex (ModuleCat.operatorHom k (w i)) _))
    (fun i j => NatTrans.ext (funext fun X => NatTrans.congr_app
      (ModuleCat.mapHomologicalComplex_operatorHom_comm k hw i j) (F.obj X)))
    (v := fun j => Functor.whiskerLeft F'
      (NatTrans.mapHomologicalComplex (ModuleCat.operatorHom k (v j)) _))
    (fun i j => NatTrans.ext (funext fun X => NatTrans.congr_app
      (ModuleCat.mapHomologicalComplex_operatorHom_comm k hv i j) (F'.obj X)))
    (Functor.whiskerLeft F (NatTrans.mapHomologicalComplex (toImageOverConstants k R A) _))
    (fun i => NatTrans.ext (funext fun X => HomologicalComplex.hom_ext _ _ fun q =>
      ModuleCat.hom_ext (LinearMap.ext fun y => (congrArg (toInverseImage A ((F.obj X).X q))
        (hwx' i ((F.obj X).X q) y)).trans
          ((hr X q).2.1.ge (Submodule.mem_iSup_of_mem i (LinearMap.mem_range_self _ y))))))
    (fun j => NatTrans.ext (funext fun X => HomologicalComplex.hom_ext _ _ fun q =>
      ModuleCat.hom_ext (LinearMap.ext fun (y : (F.obj X).X q) =>
        (smul_toInverseImage ((F.obj X).X q) (hwv j) y).symm)))
    (fun X => quasiIso_iteratedConeAug_of_regular_termwise p _ _ _ _ fun q =>
      (congrArg (IsRegularFamily · ((toImageOverConstants k R A).app ((F.obj X).X q)).hom)
        (funext fun i => LinearMap.ext fun y => hwx' i ((F.obj X).X q) y)).mpr (hr X q))
  exact exists_comp_iteratedConeFunctor F F' _ _ φ hφ

end SatakeTheory.CoarseFunctor.Joint

end
