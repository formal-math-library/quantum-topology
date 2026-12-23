import Canon.Lemmas.Homology.ExtInterchange
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.OpenPiece
import Canon.Lemmas.LanglandsStatement.Semipurity.PartVanishing
import Canon.Lemmas.SatakeTheory.ClosedCohomology.PairedClasses

/-!
# Cup product depends on the restriction of the class

Let `Z' ⊆ Z` be closed and let a module be zero off `Z'`. Its extensions by zero from `Z` and from
`Z'` agree, so cup product on it with classes of `Z` depends only on their restrictions to `Z'`.

## Main results

* `SatakeTheory.isIso_app_of_isCanonical`
* `SatakeTheory.closedCup_eq_of_restriction_eq`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement SheafOfModules

namespace SatakeTheory

/-- On a module zero off `Z'` the map to the extension by zero from `Z' ⊆ Z` is an isomorphism. -/
theorem isIso_app_of_isCanonical {T : TopCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} {Z Z' : Set T}
    {hZ : IsLocallyClosed Z} {hZ' : IsLocallyClosed Z'} (hsub : Z' ⊆ Z)
    {M : SheafOfModules.{u} R} (hM : ∀ x, x ∉ Z' → IsZero ((stalkAb R x).obj M))
    {f : (extendByZero hZ).obj M ⟶ (extendByZero hZ').obj M} (hf : IsCanonical f) : IsIso f := by
  refine isIso_of_stalkAb f fun x => ?_
  by_cases h' : x ∈ Z'
  · have : IsIso ((stalkAb R x).map f ≫ (stalkExtendByZeroIso hZ' M h').hom) := by
      rw [hf x (hsub h') h']
      infer_instance
    exact IsIso.of_isIso_comp_right _ (stalkExtendByZeroIso hZ' M h').hom
  · refine isIso_of_source_target_iso_zero _ ?_ (isZero_stalkAb_extendByZero hZ' M h').isoZero
    by_cases h : x ∈ Z
    · exact ((hM x h').of_iso (stalkExtendByZeroIso hZ M h)).isoZero
    · exact (isZero_stalkAb_extendByZero hZ M h).isoZero

section Algebra

universe t w v

variable {k : Type t} [CommRing k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [HasExt.{w} C] [EnoughInjectives C] {D : Type u} [Category.{v} D] [Abelian D] [Linear k D]
  [HasExt.{w} D] {F G : C ⥤ D} [F.Additive] [F.Linear k] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] [G.Additive] [G.Linear k] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G]

/-- Composition with images of an extension commutes with a natural map of the functors. -/
theorem intComp_intMap_precomp (η : F ⟶ G) (A B : C) (E : D) (p q r : ℤ) (h : p + q = r)
    (a : IntExt A B p) (b : IntExt (G.obj B) E q) :
    intComp (k := k) (F.obj A) (F.obj B) E p q r h (intMap (k := k) F A B p a)
        (IntExt.precomp (k := k) (η.app B) E q b) =
      IntExt.precomp (k := k) (η.app A) E r
        (intComp (k := k) (G.obj A) (G.obj B) E p q r h (intMap (k := k) G A B p a) b) := by
  rw [← intComp_postcomp]
  funext m
  simp only [intComp, intMap, IntExt.precomp, IntExt.postcomp, LinearMap.mk₂_apply,
    LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, Functor.mapExtLinearMap_apply,
    LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with hm
  · rw [ExtExternal.mapExactFunctor_naturality η]
    exact Ext.comp_assoc _ _ _ _ _ (by omega)
  · simp

end Algebra

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [IsProper X.hom] {Z Z' : Set X.left} {hZ : IsClosed Z} (hZ' : IsClosed Z')

set_option maxHeartbeats 800000 in
-- compositions of extensions in integer degrees are compared by unfolding
/-- **Where a module is zero off `Z'`, cup product by a class of `Z` depends only on the
restriction of the class to `Z'`.** -/
theorem closedCup_eq_of_restriction_eq
    (η : extendByZero (R := differentialOperatorSheaf X) hZ.isLocallyClosed ⟶
      extendByZero hZ'.isLocallyClosed)
    {a : ℕ} (x x' : Paired.closedCohomology X hZ a)
    (hxx' : ∀ n c, (x n).1 (IntExt.precomp (k := k) (η.app (structureModuleOfDim X n))
        (structureModuleOfDim X n) _ c) =
      (x' n).1 (IntExt.precomp (k := k) (η.app (structureModuleOfDim X n))
        (structureModuleOfDim X n) _ c))
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} [IsIso (η.app M)] {e : ℤ}
    (h : (pointPushforward X e).obj M) :
    ((Paired.closedCup x e).app M).hom h = ((Paired.closedCup x' e).app M).hom h := by
  obtain ⟨_, _⟩ := exact_extendByZero X hZ
  obtain ⟨_, _⟩ := exact_extendByZero X hZ'
  refine funext fun n => Subtype.ext (LinearMap.ext fun b => ?_)
  let O := structureModuleOfDim X n
  let F := extendByZero (R := differentialOperatorSheaf X) hZ.isLocallyClosed
  let F' := extendByZero (R := differentialOperatorSheaf X) hZ'.isLocallyClosed
  obtain ⟨b', rfl⟩ : ∃ b', IntExt.precomp (k := k) (η.app M) O _ b' = b :=
    ⟨IntExt.precomp (k := k) (inv (η.app M)) O _ b, by
      rw [← IntExt.precomp_comp, IsIso.hom_inv_id, IntExt.precomp_id]⟩
  have hr : ((n : ℤ) + e) + ((n : ℤ) - (e + a)) = (n : ℤ) - ((a : ℤ) - n) := by omega
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf X)
  have key := intComp_intMap_precomp (k := k) η O M O _ _ _ hr (h n) b'
  exact (congrArg (x n).1 key).trans ((hxx' n _).trans (congrArg (x' n).1 key).symm)

end SatakeTheory

end
