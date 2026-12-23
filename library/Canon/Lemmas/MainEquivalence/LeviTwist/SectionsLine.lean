import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundleOperations
import Canon.Lemmas.ClassicalLanglands.SquareRoot.StackClass
import Canon.Lemmas.LanglandsStatement.DetLine.GlobalSections
import Canon.Lemmas.MainEquivalence.LeviTwist.LineIsos

/-!
# Lines of sections

A line bundle on the families of bundles gives, by global sections over affine test schemes, a line
on the stack of bundles on algebras.  This respects isomorphisms and tensor products, and it gives
the determinant line for the determinant bundle.

## Main definitions

* `MainEquivalence.LeviTwist.sectionsIso`: lines of sections of isomorphic line bundles.
* `MainEquivalence.LeviTwist.sectionsTensorIso`: the line of sections of a tensor product.

## Main results

* `MainEquivalence.LeviTwist.nonempty_iso_sectionsLine`: the determinant line.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement Opposite
open scoped TensorProduct

namespace MainEquivalence.LeviTwist

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C : Over (Spec (CommRingCat.of k))} {M M' : StackModule
    (Bun.toBase (C := C) (G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))}

/-- Isomorphic line bundles have isomorphic lines of sections. -/
def sectionsIso (hM : M.IsLineBundle) (hM' : M'.IsLineBundle) (e : M ≅ M') :
    StackLine.Iso (sectionsLine hM) (sectionsLine hM') where
  app a :=
    { toFun := fun x => (e.hom.app (bunFamily a)).app ⊤ x
      invFun := fun x => (e.inv.app (bunFamily a)).app ⊤ x
      map_add' := fun x y => map_add ((e.hom.app (bunFamily a)).app ⊤).hom x y
      map_smul' := fun _ x => Scheme.Modules.Hom.app_smul (e.hom.app (bunFamily a)) _ x
      left_inv := fun x => by
        have h := congrArg (fun φ => StackModule.Hom.app φ (bunFamily a)) e.hom_inv_id
        exact congr(($h).app ⊤ x)
      right_inv := fun x => by
        have h := congrArg (fun φ => StackModule.Hom.app φ (bunFamily a)) e.inv_hom_id
        exact congr(($h).app ⊤ x) }
  naturality φ x := by
    have h := e.hom.naturality (bunFamilyMap φ)
    exact (congr(($h).app ⊤ (Scheme.Modules.pullbackSec _ _ ⊤ x))).symm.trans
      (Scheme.Modules.pullback_map_comp_pullbackSec _ _ _ x)

/-- The product of sections at a point, linearly over the algebra of the point. -/
def pointProduct (hM : M.IsLineBundle) (hM' : M'.IsLineBundle)
    (a : (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))).obj) :
    ((sectionsLine hM).tensor (sectionsLine hM')).module a →ₗ[(bunStack C
      ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))).p.obj a]
      (sectionsLine (hM.tensor hM')).module a :=
  TensorProduct.lift (LinearMap.mk₂ _
    (fun (x : (sectionsLine hM).module a) (y : (sectionsLine hM').module a) =>
      (show (sectionsLine (hM.tensor hM')).module a from
        Scheme.Modules.tmul (M := M.obj (bunFamily a)) (N := M'.obj (bunFamily a)) (U := ⊤) x y))
    (fun x x' y => Scheme.Modules.add_tmul_left (M := M.obj (bunFamily a))
      (N := M'.obj (bunFamily a)) (U := ⊤) x x' y)
    (fun r x y => Scheme.Modules.smul_tmul_left (M := M.obj (bunFamily a))
      (N := M'.obj (bunFamily a)) (U := ⊤) (pointFunctions a r) x y)
    (fun x y y' => Scheme.Modules.tmul_add_right (M := M.obj (bunFamily a))
      (N := M'.obj (bunFamily a)) (U := ⊤) x y y')
    (fun r x y => Scheme.Modules.tmul_smul_right (M := M.obj (bunFamily a))
      (N := M'.obj (bunFamily a)) (U := ⊤) (pointFunctions a r) x y))

/-- The products of sections are all the sections of the tensor product. -/
theorem surjective_pointProduct (hM : M.IsLineBundle) (hM' : M'.IsLineBundle)
    (a : (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))).obj) :
    Function.Surjective (pointProduct hM hM' a) := by
  have := (hM.isLocallyFree (bunFamily a)).isVectorBundle.isQuasicoherent
  have := (hM'.isLocallyFree (bunFamily a)).isVectorBundle.isQuasicoherent
  have := isAffine_bunFamily a
  intro z
  obtain ⟨w, rfl⟩ := (Scheme.Modules.bijective_tmulLinear (M := M.obj (bunFamily a))
    (N := M'.obj (bunFamily a)) (isAffineOpen_top _)).2 z
  induction w using TensorProduct.induction_on with
  | zero => exact ⟨0, (map_zero _).trans (map_zero _).symm⟩
  | tmul x y => exact ⟨(show (sectionsLine hM).module a from x) ⊗ₜ
      (show (sectionsLine hM').module a from y), rfl⟩
  | add w w' hw hw' =>
    obtain ⟨v, hv⟩ := hw
    obtain ⟨v', hv'⟩ := hw'
    exact ⟨v + v', (map_add _ _ _).trans ((congrArg₂ (· + ·) hv hv').trans (map_add _ _ _).symm)⟩

/-- The line of sections of a tensor product is the tensor product of the lines of sections. -/
def sectionsTensorIso (hM : M.IsLineBundle) (hM' : M'.IsLineBundle) :
    StackLine.Iso ((sectionsLine hM).tensor (sectionsLine hM')) (sectionsLine (hM.tensor hM')) where
  app a := LinearEquiv.ofBijective (pointProduct hM hM' a)
    (Module.Invertible.bijective_of_surjective (surjective_pointProduct hM hM' a))
  naturality {a b} φ x := by
    induction x using TensorProduct.induction_on with
    | zero => exact (congrArg _ (map_zero _)).trans ((map_zero _).trans
        ((congrArg _ (map_zero _)).trans (map_zero _)).symm)
    | tmul x y => exact (Scheme.Modules.tensorPullback_tensorMap_pullbackSec
        (Bun.toBase.map (bunFamilyMap φ)).left (M.map (bunFamilyMap φ)) (M'.map (bunFamilyMap φ))
        (U := ⊤) x y).symm
    | add x y hx hy => exact (congrArg _ (map_add _ _ _)).trans ((map_add _ _ _).trans
        ((congrArg₂ (· + ·) hx hy).trans
          ((congrArg _ (map_add _ _ _)).trans (map_add _ _ _)).symm))

/-- The determinant line is the line of sections of the determinant bundle. -/
theorem nonempty_iso_sectionsLine [Algebra.FiniteType k H]
    {L : StackLine (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))}
    (hL : IsDetLine L) (h : (Bun.detAdjoint H C).IsLineBundle) :
    Nonempty (StackLine.Iso L (sectionsLine h)) := by
  obtain ⟨τ, hτ, hsmul, hmap⟩ := hL
  let f (a) : L.module a →ₗ[_] (sectionsLine h).module a :=
    { toFun := τ a, map_add' := (τ a).map_add, map_smul' := hsmul a }
  exact ⟨⟨fun a => LinearEquiv.ofBijective (f a) (hτ a), fun φ x => hmap φ x⟩⟩

end MainEquivalence.LeviTwist
