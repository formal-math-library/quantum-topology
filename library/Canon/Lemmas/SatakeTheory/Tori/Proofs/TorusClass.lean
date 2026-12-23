import Canon.Lemmas.SatakeTheory.Tori.Proofs.BundleClasses
import Canon.Lemmas.SatakeTheory.Tori.Proofs.Coordinates
import Canon.Lemmas.SatakeTheory.Tori.Proofs.InducedClasses
import Canon.Lemmas.SatakeTheory.Tori.Proofs.PairClass

/-!
# The class of the kernel of a torus

A class on the local systems of the multiplicative group times the line bundles gives, for a torus
with coordinates, the product of its pullbacks, one for each coordinate of the local system and of
the bundle. It is the class of the kernel of the transform of the torus.

## Main definitions

* `SatakeTheory.Tori.torusClass`: the class.

## Main results

* `SatakeTheory.Tori.torusClass_succ`: the first coordinate splits off.
* `SatakeTheory.Tori.pullbackClass_torusClass_trivialBundle`: triviality at the trivial bundle.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  ClassicalLanglands HopfAlgebra LanglandsTheory LanglandsStatement

namespace SatakeTheory.Tori

attribute [local instance] flat_hopfGroup locallyOfFinitePresentation_hopfGroup

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))
  {BG Z : Prestack k} {r : ℕ} {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The product of a class over the coordinates of local systems and of bundles. -/
def torusClass (f : Fin r → (BG ⟶ Z)) (χ : Fin r → (AddMonoidAlgebra k ℤ →ₐc[k] H))
    (c : SheafClasses (prod (localSystems X Z) (picardPrestack X).deRham)) :
    SheafClasses (prod (localSystems X BG) (bunStack X (hopfGroup k H)).deRham) :=
  pairClass (fun i => localSystemsMap X (f i))
    (fun i => ClassicalPrestack.deRhamMap (bunCharacter X (χ i))) c

/-- The class of the kernel of a torus of rank zero. -/
theorem torusClass_zero (f : Fin 0 → (BG ⟶ Z)) (χ : Fin 0 → (AddMonoidAlgebra k ℤ →ₐc[k] H))
    (c : SheafClasses (prod (localSystems X Z) (picardPrestack X).deRham)) :
    torusClass X f χ c = 1 :=
  pairClass_zero _ _ c

/-- **The kernel of a torus is trivial at the trivial bundle** when that of rank one is. -/
theorem pullbackClass_torusClass_trivialBundle [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
    [Algebra.FiniteType k H]
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hm : HasTensorValues m) {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    {P : (QCoh (prod (localSystems X Z) (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌}
    (hP : HasPoincareLaws L a m P) (f : Fin r → (BG ⟶ Z))
    (χ : Fin r → (AddMonoidAlgebra k ℤ →ₐc[k] H))
    (s : point k ⟶ (ClassicalPrestack.base k).deRham) :
    pullbackClass (prod.lift (𝟙 (localSystems X BG)) (toPoint (localSystems X BG) ≫
      s ≫ ClassicalPrestack.deRhamMap (trivialBundle X (hopfGroup k H))))
        (torusClass X f χ (sheafClass P)) = 1 :=
  pullbackClass_lift_pairClass _ _ fun i =>
    pullbackClass_bunCharacter_trivialBundle X hm hP (χ i) s

variable {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {η : classifyingPoints k Hd ⟶ BG.obj}
  {ζ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj} {Y : Prestack k}
  {θ : classifyingPoints k (AddMonoidAlgebra k (Fin r → ℤ)) ⟶ Y.obj}

/-- **The first coordinate splits off the kernel of a torus**: it is the product of the kernel of
rank one and of that of the remaining torus, along the pair of maps of local systems and of
bundles. -/
theorem torusClass_succ (hη : IsClassifyingStack k Hd η)
    (hζ : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ)
    (ed : Hd ≃ₐc[k] AddMonoidAlgebra k (Fin (r + 1) → ℤ))
    (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin (r + 1) → ℤ)) {f : Fin (r + 1) → (BG ⟶ Z)}
    (hf : ∀ i, IsInducedClassifyingMap (coordinate ed i) η ζ (f i)) {f' : BG ⟶ Y}
    (hf' : IsInducedClassifyingMap (remaining ed) η θ f') {g : Fin r → (Y ⟶ Z)}
    (hg : ∀ i, IsInducedClassifyingMap (coordinate (BialgEquiv.refl k _) i) θ ζ (g i))
    (c : SheafClasses (prod (localSystems X Z) (picardPrestack X).deRham)) :
    torusClass X f (coordinate e) c = pullbackClass
      (prod.map (prod.lift (localSystemsMap X (f 0)) (localSystemsMap X f'))
        (prod.lift (ClassicalPrestack.deRhamMap (bunCharacter X (coordinate e 0)))
          (ClassicalPrestack.deRhamMap (bunHopfMap X (remaining e)))))
      (ProductKernel.kernelClass c
        (torusClass X g (coordinate (BialgEquiv.refl k (AddMonoidAlgebra k (Fin r → ℤ)))) c)) := by
  refine ((pairClass_succ _ _ _).trans (congrArg _ ?_)).trans
    (pullbackClass_prodMap_kernelClass _ _ _ _ _ _).symm
  refine (pairClass_congr (fun i => ?_) fun i => ?_).trans
    (pullbackClass_prodMap_pairClass _ _ _ _ _).symm
  · have h := isInducedClassifyingMap_comp hf' (hg i)
    rw [← coordinate_succ] at h
    exact (pullbackClass_localSystemsMap_eq X hη hζ (hf i.succ) h _).trans
      (congrArg (fun t => pullbackClass (prod.map t (𝟙 _))) (localSystemsMap_comp X f' (g i)))
  · rw [coordinate_succ]
    exact (pullbackClass_bunCharacter_comp X _ _ _ _).symm

end SatakeTheory.Tori

end
