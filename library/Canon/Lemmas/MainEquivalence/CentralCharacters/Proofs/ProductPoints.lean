import Canon.Lemmas.MainEquivalence.CentralCharacters.Proofs.ClosedPointMaps
import Canon.Lemmas.MainEquivalence.CentralCharacters.Proofs.ProductSystems
import Canon.Lemmas.MainEquivalence.CentralCharacters.Proofs.ReductionImages
import Canon.Lemmas.MainEquivalence.Doubled.Proofs.ImageSheaves

/-!
# Sheaves at the components of a local system

Two local systems over the ground field, for two groups, are the components of one for the product
of the groups.  The images of its point are the points of the two local systems, so they have the
same sheaves.

## Main results

* `SatakeTheory.MainEquivalence.IsPointSheaf.of_reduction`: the sheaf of a local system is that of the
  image of each of its reductions.
* `SatakeTheory.MainEquivalence.exists_reduction_pointSheaves`: two local systems as components.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsSpectral HopfAlgebra TensorProduct DerivedGeometry.Prestack
open InfinityCat (IsStronglyInitial TwoCells.exists_homMk_eq)

namespace SatakeTheory.MainEquivalence

section Maps

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {A B : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))} {Y : Prestack k}
  {f : Over.mk (nerveMap (localSystemAlgebras X H) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ Y.obj}

/-- Isomorphic local systems have the same sheaf. -/
theorem IsPointSheaf.of_isIso (m : A ⟶ B) [IsIso m] {N : StableHomotopy (isStableCategory_qcoh Y)}
    (hN : IsPointSheaf Y (f.left.app (op ⦋0⦌) (nerveEquiv.symm ⟨A, trivial⟩)) N) :
    IsPointSheaf Y (f.left.app (op ⦋0⦌) (nerveEquiv.symm ⟨B, trivial⟩)) N := by
  let i : (⟨A, trivial⟩ : (⊤ : ObjectProperty (LocalSystemPoint X
      ((Spec (.of H)).asOver (Spec (.of k))))).FullSubcategory) ≅ ⟨B, trivial⟩ :=
    ObjectProperty.isoMk _ (asIso m)
  obtain ⟨I⟩ := SSet.isInvertibleEdge_nerve_mk₁ i.hom
  let I' : (nerve.edgeMk i.hom).InvStruct := SSet.Edge.InvStruct.ofEq I rfl
  exact hN.of_edge ((nerve.edgeMk i.hom).map f.left) ⟨(I'.map f.left).ofEq rfl⟩

end Maps

section Reductions

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H H' : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing H']
  [HopfAlgebra k H'] [Algebra.FiniteType k H'] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) {π : H →ₐc[k] H'} {BG Z : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η)
  {η' : classifyingPoints k H' ⟶ Z.obj} {p : Z ⟶ BG} (hp : IsInducedClassifyingMap π η' η p)
  {f : Over.mk (nerveMap (localSystemAlgebras X H) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    (localSystems X BG).obj} (hf : IsLocalSystemDictionary η f)
  {f' : Over.mk (nerveMap (localSystemAlgebras X H') ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    (localSystems X Z).obj} (hf' : IsLocalSystemDictionary η' f')

include hH hη hp hf hf'

/-- **The sheaf of a local system** over the ground field is that of the image of each of its
reductions. -/
theorem IsPointSheaf.of_reduction {a : Reduction π X}
    {A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))} (hA : IsClosedPoint A)
    (ha : IsClosedPoint a.bundle) (m : A ⟶ a.bundle)
    {N : StableHomotopy (isStableCategory_qcoh (localSystems X BG))}
    (hN : IsPointSheaf _ (localSystemPoint f A).pt N) : IsPointSheaf _
      ((Hom.points (localSystemsMap X p)).app _ (localSystemPoint f' a.small).pt) N := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory (localSystems X BG).points := Prestack.quasicategory_points _
  have := isIso_of_isClosedPoint hA ha m
  obtain ⟨i⟩ := nonempty_iso_small hH hη hp hf hf' a
    ((RingEquiv.ofBijective _ ha).toMulEquiv.symm.isField (Field.toIsField k))
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq i.inv
  obtain ⟨I⟩ := nonempty_invStruct_of_isIso_homMk e (he ▸ i.isIso_inv)
  exact (hN.of_isIso m).of_edge e ⟨I.ofEq rfl⟩

end Reductions

section Product

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [Algebra.FiniteType k (H₁ ⊗[k] H₂)]
  {Λ₁ Λ₂ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂]
  [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂] {Hd₁ Hd₂ : Type u} [CommRing Hd₁] [HopfAlgebra k Hd₁]
  [Algebra.FiniteType k Hd₁] [CommRing Hd₂] [HopfAlgebra k Hd₂] [Algebra.FiniteType k Hd₂]
  [ConnectedSpace (PrimeSpectrum Hd₁)] [ConnectedSpace (PrimeSpectrum Hd₂)]
  {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂} {Pd₁ : Pinning k Hd₁ (Module.Dual ℤ Λ₁)}
  {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)} {Q : Pinning k (H₁ ⊗[k] H₂) (Λ₁ × Λ₂)}
  {Qd : Pinning k (Hd₁ ⊗[k] Hd₂) (Module.Dual ℤ (Λ₁ × Λ₂))}

/-- **Two local systems are the components of one**, and their sheaves are those of its
components. -/
theorem exists_reduction_pointSheaves [Algebra.FiniteType k (Hd₁ ⊗[k] Hd₂)]
    (hGd₁ : IsReductive k Hd₁) (hGd₂ : IsReductive k Hd₂) {D₁ : LanglandsDatum X P₁ Pd₁}
    {D₂ : LanglandsDatum X P₂ Pd₂} {D : LanglandsDatum X Q Qd} {q₁ : D.BG ⟶ D₁.BG}
    {q₂ : D.BG ⟶ D₂.BG}
    (hq₁ : IsInducedClassifyingMap (FDComod.includeLeftBialgHom k Hd₁ Hd₂) D.η D₁.η q₁)
    (hq₂ : IsInducedClassifyingMap (FDComod.includeRightBialgHom k Hd₁ Hd₂) D.η D₂.η q₂)
    {f₁ : Over.mk (nerveMap (localSystemAlgebras X Hd₁) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      D₁.LS.obj} (hf₁ : IsLocalSystemDictionary D₁.η f₁)
    {f₂ : Over.mk (nerveMap (localSystemAlgebras X Hd₂) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      D₂.LS.obj} (hf₂ : IsLocalSystemDictionary D₂.η f₂)
    {f : Over.mk (nerveMap (localSystemAlgebras X (Hd₁ ⊗[k] Hd₂)) ≫
      animatedAlgebras.ofAlgebraFunctor k) ⟶ D.LS.obj} (hf : IsLocalSystemDictionary D.η f)
    {A : LocalSystemPoint X ((Spec (.of Hd₁)).asOver (Spec (.of k)))} (hA : IsClosedPoint A)
    {B : LocalSystemPoint X ((Spec (.of Hd₂)).asOver (Spec (.of k)))} (hB : IsClosedPoint B) :
    ∃ (a : Reduction (FDComod.includeLeftBialgHom k Hd₁ Hd₂) X)
      (b : Reduction (FDComod.includeRightBialgHom k Hd₁ Hd₂) X), IsClosedPoint a.small ∧
        Nonempty (A ⟶ a.bundle) ∧ Nonempty (B ⟶ b.bundle) ∧ a.small = b.small ∧
        IsStronglyInitial (D.LS.proj.app _ (localSystemPoint f a.small).pt) ∧
        (∀ N, IsPointSheaf D₁.LS (localSystemPoint f₁ A).pt N → IsPointSheaf D₁.LS
          ((Hom.points (localSystemsMap X q₁)).app _ (localSystemPoint f a.small).pt) N) ∧
        ∀ N, IsPointSheaf D₂.LS (localSystemPoint f₂ B).pt N → IsPointSheaf D₂.LS
          ((Hom.points (localSystemsMap X q₂)).app _ (localSystemPoint f a.small).pt) N := by
  obtain ⟨a, b, ha, ⟨m₁⟩, ⟨m₂⟩, hab⟩ := exists_reduction_product hA hB
  have hb : IsClosedPoint b.bundle := (hab ▸ ha : IsClosedPoint b.small)
  refine ⟨a, b, ha, ⟨m₁⟩, ⟨m₂⟩, hab, ?_, fun N hN =>
    hN.of_reduction hGd₁ D₁.isClassifyingStack hq₁ hf₁ hf hA ha m₁, fun N hN => hab ▸
      hN.of_reduction hGd₂ D₂.isClassifyingStack hq₂ hf₂ hf hB hb m₂⟩
  exact (localSystemPoint f a.small).over ▸ isStronglyInitial_ofAlgebraFunctor ha

end Product

end SatakeTheory.MainEquivalence
