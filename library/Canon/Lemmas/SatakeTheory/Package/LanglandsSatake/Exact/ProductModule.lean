import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageProjectionHolonomic
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExteriorProduct.TensorHolonomic
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExteriorProduct.TensorSupport

/-!
# The module of two modules on pairs

Let `p : Z ⟶ X` and `q : Z ⟶ Y` be maps of smooth schemes, as the two projections of a product.
The tensor product over the functions of the inverse images of holonomic modules `M` and `N` is
holonomic when `p` and `q` are smooth, and it is zero off the intersection of the preimages of
closed sets carrying `M` and `N`.

## Main results

* `LanglandsSatake.isHolonomicDModule_pairModule`
* `LanglandsSatake.isZeroOn_pairModule`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands

namespace SatakePackage.LanglandsSatake

variable {k : Type u} [Field k] [CharZero k] {X Y Z : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom] (p : Z ⟶ X) (q : Z ⟶ Y)
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}

/-- **The exterior product of two holonomic modules is holonomic.** -/
theorem isHolonomicDModule_pairModule [Smooth p.left] [Smooth q.left] (hM : IsHolonomicDModule M)
    (hN : IsHolonomicDModule N) :
    IsHolonomicDModule ((bidifferentialBimodule Z).sheafTensorOnSheaves.obj
      (externalModuleOfPair (transferPullback p M) (transferPullback q N))) :=
  isHolonomicDModule_tensor _ _ (isHolonomicDModule_transferPullback p hM)
    (isHolonomicDModule_transferPullback q hN)

/-- **The exterior product vanishes off the product of the supports.** -/
theorem isZeroOn_pairModule {S : Set X.left} {T : Set Y.left} (hS : IsClosed S) (hT : IsClosed T)
    (hM : ∀ V : X.left.Opens, Disjoint (V : Set X.left) S → IsZeroOn M V)
    (hN : ∀ V : Y.left.Opens, Disjoint (V : Set Y.left) T → IsZeroOn N V) (V : Z.left.Opens)
    (hV : Disjoint (V : Set Z.left) (p.left ⁻¹' S ∩ q.left ⁻¹' T)) :
    IsZeroOn ((bidifferentialBimodule Z).sheafTensorOnSheaves.obj
      (externalModuleOfPair (transferPullback p M) (transferPullback q N))) V := by
  refine isZeroOn_tensor _ _ fun z hz => ?_
  by_cases h : p.left z ∈ S
  · have h' : q.left z ∉ T := fun h' => Set.disjoint_left.1 hV hz ⟨h, h'⟩
    exact .inr (subsingleton_stalk_transferPullback q N (subsingleton_stalk_of_isZeroOn N
      (hN ⟨Tᶜ, hT.isOpen_compl⟩ disjoint_compl_left) h'))
  · exact .inl (subsingleton_stalk_transferPullback p M (subsingleton_stalk_of_isZeroOn M
      (hM ⟨Sᶜ, hS.isOpen_compl⟩ disjoint_compl_left) h))

end SatakePackage.LanglandsSatake

end
