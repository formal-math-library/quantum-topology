import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ConstantExteriors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.PartColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.RepresentedMaps

/-!
# Universal arrows from exterior products

Let `p : Y₁ ⟶ Y₀` be the projection of a product with the tuples of points of a smooth proper curve,
and consider parts of the sheaves on both that are stable categories.  For fixed `M` on `Y₀` the
exterior product of `M` with a crystal `V` on the tuples has a universal arrow to pullback along
`p`: its target is the tensor product of `M` with the homology of `V`.  A functor that commutes with
exterior products and with tensor products with complexes of vector spaces keeps these arrows.

## Main results

* `SatakeTheory.CoarseFunctor.exists_isUniversalArrowTo_exteriorProduct`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry AlgebraicGeometry
  DerivedGeometry.Prestack MonoidalCategory CartesianMonoidalCategory InfinityCat.Operators
  LanglandsSpectral LanglandsStatement

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [IsProper X.hom] {J : Type u} [Finite J] {Y₀ Y₁ Y₂ Y₃ : Prestack k}
  -- the projections
  {q : Y₁ ⟶ tuplesDeRham X J} {p : Y₁ ⟶ Y₀} {q' : Y₃ ⟶ tuplesDeRham X J} {s : Y₃ ⟶ Y₂}
  (sq : IsPullback q.hom.left p.hom.left (toPoint (tuplesDeRham X J)).hom.left
    (toPoint Y₀).hom.left)
  (sq' : IsPullback q'.hom.left s.hom.left (toPoint (tuplesDeRham X J)).hom.left
    (toPoint Y₂).hom.left)
  [LocallySmall.{u} (sheafColours Y₀)] [LocallySmall.{u} (sheafColours Y₂)]
  -- parts of the sheaves
  {R₀ : (QCoh Y₀ : SSet.{u + 1}).Subcomplex} {R₁ : (QCoh Y₁ : SSet.{u + 1}).Subcomplex}
  {R₂ : (QCoh Y₂ : SSet.{u + 1}).Subcomplex} {R₃ : (QCoh Y₃ : SSet.{u + 1}).Subcomplex}
  {h₀ : IsStableCategory (R₀ : SSet.{u + 1})} {h₁ : IsStableCategory (R₁ : SSet.{u + 1})}
  {h₂ : IsStableCategory (R₂ : SSet.{u + 1})} {h₃ : IsStableCategory (R₃ : SSet.{u + 1})}
  [(partColours h₀).Full] [(partColours h₀).Faithful] [(partColours h₁).Full]
  [(partColours h₁).Faithful] [(partColours h₂).Full] [(partColours h₂).Faithful]
  [(partColours h₃).Full] [(partColours h₃).Faithful]
  {P : (R₀ : SSet.{u + 1}) ⟶ R₁} (hP : P ≫ R₁.ι = R₀.ι ≫ underlyingPullback p)
  {Q : (R₂ : SSet.{u + 1}) ⟶ R₃} (hQ : Q ≫ R₃.ι = R₂.ι ≫ underlyingPullback s)
  {a : (R₁ : SSet.{u + 1}) ⟶ R₃} {b : (R₀ : SSet.{u + 1}) ⟶ R₂}
  (α : StableHomotopy.map h₀ h₁ P ⋙ StableHomotopy.map h₁ h₃ a ≅
    StableHomotopy.map h₀ h₂ b ⋙ StableHomotopy.map h₂ h₃ Q)
  -- exterior products with one object
  {M : (R₀ : SSet.{u + 1}) _⦋0⦌}
  {T₀} (hT₀ : (sheafTensor Y₀).IsTensorProduct T₀) {T₁} (hT₁ : (sheafTensor Y₁).IsTensorProduct T₁)
  {T₂} (hT₂ : (sheafTensor Y₂).IsTensorProduct T₂) {T₃} (hT₃ : (sheafTensor Y₃).IsTensorProduct T₃)
  {E : (QCoh (tuplesDeRham X J) : SSet.{u + 1}) ⟶ R₁}
  (hE : E ≫ R₁.ι = lift (underlyingPullback q) (SSet.const (P.app _ M).1) ≫ T₁)
  {y : (QCoh (point k) : SSet.{u + 1}) ⟶ R₀}
  (hy : y ≫ R₀.ι = lift (underlyingPullback (toPoint _)) (SSet.const M.1) ≫ T₀)
  {E' : (QCoh (tuplesDeRham X J) : SSet.{u + 1}) ⟶ R₃}
  (hE' : E' ≫ R₃.ι = lift (underlyingPullback q') (SSet.const (Q.app _ (b.app _ M)).1) ≫ T₃)
  {y' : (QCoh (point k) : SSet.{u + 1}) ⟶ R₂}
  (hy' : y' ≫ R₂.ι = lift (underlyingPullback (toPoint _)) (SSet.const (b.app _ M).1) ≫ T₂)
  (e : AreNaturallyEquivalent (E ≫ a) E') (e' : AreNaturallyEquivalent (y ≫ b) y')

include sq sq' hP hQ hT₀ hT₁ hT₂ hT₃ hE hy hE' hy' e e'

/-- **Universal arrows from exterior products** are kept by functors that commute with exterior
products. -/
theorem exists_isUniversalArrowTo_exteriorProduct
    (V : (QCoh (tuplesDeRham X J) : SSet.{u + 1}) _⦋0⦌) {W : StableHomotopy h₁}
    (t : W ≅ hoObj (E.app _ V)) :
    ∃ (N : StableHomotopy h₀) (η : W ⟶ (StableHomotopy.map h₀ h₁ P).obj N),
      (StableHomotopy.map h₀ h₁ P).IsUniversalArrowTo η ∧
        (StableHomotopy.map h₂ h₃ Q).IsUniversalArrowTo
          ((StableHomotopy.map h₁ h₃ a).map η ≫ α.hom.app N) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have := h₁.quasicategory
  have := h₂.quasicategory
  have := h₃.quasicategory
  let I := toSheafColours (tuplesDeRham X J)
  let I₀ := toSheafColours (point k)
  have : I.IsEquivalence := isEquivalence_underlyingToColours (sheafTensor _)
  have : I₀.IsEquivalence := isEquivalence_underlyingToColours (sheafTensor _)
  let F : sheafColours (tuplesDeRham X J) ⥤ StableHomotopy h₁ := I.inv ⋙ (hoFunctor.map E).toFunctor
  let L : sheafColours (point k) ⥤ StableHomotopy h₀ := I₀.inv ⋙ (hoFunctor.map y).toFunctor
  let x₀ := (toSheafColours Y₀).obj (hoObj M.1)
  let x := (toSheafColours Y₂).obj (hoObj (b.app _ M).1)
  obtain ⟨u₁⟩ := nonempty_partColours_tensor_iso (hS := h₁) I.asEquivalence.counitIso hT₁ hE
  obtain ⟨g₁⟩ := nonempty_partColours_tensor_iso (hS := h₀) I₀.asEquivalence.counitIso hT₀ hy
  obtain ⟨u₃⟩ := nonempty_partColours_tensor_iso (hS := h₃) I.asEquivalence.counitIso hT₃ hE'
  obtain ⟨g₂⟩ := nonempty_partColours_tensor_iso (hS := h₂) I₀.asEquivalence.counitIso hT₂ hy'
  have e₁ : (toSheafColours Y₁).obj (hoObj (P.app _ M).1) = (colourPullback p).obj x₀ :=
    congrArg (fun f : (R₀ : SSet.{u + 1}) ⟶ _ => (toSheafColours Y₁).obj (hoObj (f.app _ M))) hP
  have e₂ : (toSheafColours Y₃).obj (hoObj (Q.app _ (b.app _ M)).1) = (colourPullback s).obj x :=
    congrArg (fun f : (R₂ : SSet.{u + 1}) ⟶ _ =>
      (toSheafColours Y₃).obj (hoObj (f.app _ (b.app _ M)))) hQ
  rw [e₁] at u₁
  rw [e₂] at u₃
  obtain ⟨π₁⟩ := nonempty_partColours_iso (hS := h₁) (hR := h₀) hP
  obtain ⟨π₃⟩ := nonempty_partColours_iso (hS := h₃) (hR := h₂) hQ
  obtain ⟨κ⟩ := nonempty_constant_tensor_iso q p x₀
  let ν : colourPullback (toPoint _) ⋙ F ≅ L ⋙ StableHomotopy.map h₀ h₁ P :=
    Functor.fullyFaithfulCancelRight (partColours h₁)
      (Functor.isoWhiskerLeft (colourPullback (toPoint _)) u₁ ≪≫ κ ≪≫
        Functor.isoWhiskerRight g₁.symm (colourPullback p) ≪≫ Functor.isoWhiskerLeft L π₁.symm)
  obtain ⟨i⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_qcoh (tuplesDeRham X J))
    (hD := h₃) e
  obtain ⟨i'⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_qcoh (point k)) (hD := h₂) e'
  let u : F ⋙ StableHomotopy.map h₁ h₃ a ⋙ partColours h₃ ≅
      colourPullback q' ⋙ tensorRight ((colourPullback s).obj x) :=
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft I.inv
      (eqToIso (StableHomotopy.map_comp (hD := h₁) E a).symm ≪≫ i)) (partColours h₃) ≪≫ u₃
  let g : L ⋙ StableHomotopy.map h₀ h₂ b ⋙ partColours h₂ ≅
      colourPullback (toPoint Y₂) ⋙ tensorRight x :=
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft I₀.inv
      (eqToIso (StableHomotopy.map_comp (hD := h₀) y b).symm ≪≫ i')) (partColours h₂) ≪≫ g₂
  have : (colourPullback (toPoint (tuplesDeRham X J))).IsRightAdjoint :=
    isRightAdjoint_colourPullback hm (isUniversallyLeftAdjointable_toPoint_tuplesDeRham X
      isUniversallyLeftAdjointable_projectiveLine J)
  let adj := Adjunction.ofIsRightAdjoint (colourPullback (toPoint (tuplesDeRham X J)))
  let N := I.obj (hoObj V)
  have hh := adj.isUniversalArrowTo_unit N
  let H := (colourPullback (toPoint (tuplesDeRham X J))).leftAdjoint.obj N
  let η := F.map (adj.unit.app N) ≫ ν.hom.app H
  let t' : W ≅ F.obj N := t ≪≫
    (hoFunctor.map E).toFunctor.mapIso (I.asEquivalence.unitIso.app (hoObj V))
  have h₄ := isUniversalArrowTo_constant_comp sq x₀ π₁ ν u₁ g₁ hh
  have h₅ := isUniversalArrowTo_constant_comp sq' x
    (A := StableHomotopy.map h₁ h₃ a ⋙ partColours h₃)
    (a := StableHomotopy.map h₀ h₂ b ⋙ partColours h₂)
    (Functor.isoWhiskerRight α (partColours h₃) ≪≫
      Functor.isoWhiskerLeft (StableHomotopy.map h₀ h₂ b) π₃) ν u g hh
  refine ⟨L.obj H, t'.hom ≫ η, (Functor.IsUniversalArrowTo.precomp_iff _ _).2 ?_, ?_⟩
  · exact isUniversalArrowTo_of_fullyFaithful (.ofFullyFaithful (partColours h₀))
      (.ofFullyFaithful (partColours h₁)) π₁ h₄
  · rw [Functor.map_comp, Category.assoc]
    refine (Functor.IsUniversalArrowTo.precomp_iff _ _).2 ?_
    refine isUniversalArrowTo_of_fullyFaithful (.ofFullyFaithful (partColours h₂))
      (.ofFullyFaithful (partColours h₃)) π₃ ?_
    exact (congrArg (colourPullback s).IsUniversalArrowTo ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ π₃.hom.app _) ((partColours h₃).map_comp _ _).symm))).mp h₅

end SatakeTheory.CoarseFunctor

end
