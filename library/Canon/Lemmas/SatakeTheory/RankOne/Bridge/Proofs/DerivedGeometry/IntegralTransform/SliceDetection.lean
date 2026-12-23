import Canon.Lemmas.CategoryTheory.Monoidal.ExteriorDetection
import Canon.Lemmas.InfinityCat.Operators.ZeroColours
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.FibreProductPerfect
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.IntegralTransform.Balanced
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.IntegralTransform.SlicePushforward
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.SupportedCoherentStable

/-!
# Exterior products detect zero objects over a left fibration

Let `π : Z ⟶ Y` be a left fibration on points and `f : X ⟶ Y` a map of perfect stacks.  Pushforward
to `Z` commutes with restriction to the slices under the points of `Z`; over such a slice
pushforward to the path replacement of `f` is conservative, the slice being affine over `Y`; and
sheaves on the fibre product are detected over the slices.  So tensor products of pullbacks of
dualisable generators from the two factors detect zero objects on the fibre product, which is
therefore perfect when the two factors are.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms*, proof of Proposition 3.24.

## Main results

* `DerivedGeometry.Prestack.fibreProduct.isZero_of_exterior_products_leftFibration`
* `DerivedGeometry.Prestack.fibreProduct.isPerfectArtinStack`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k]

/-- The monoidal pullback carries a sheaf to its pullback. -/
theorem colourPullback_obj_objColour [Quasicategory (DGAlgebra k)]
    (hq : IsCoCartesianFamily (moduleFamilyProj k)) {X Y : Prestack k} (f : X ⟶ Y)
    (v : (underlying (qcohProj Y) : SSet.{u + 1}) _⦋0⦌) :
    (colourPullback hq f).obj (objColour (C := qcohMonoidal hq Y) v) =
      objColour (C := qcohMonoidal hq X) ((underlyingPullback f).app _ v) :=
  Subtype.ext rfl

/-- A sheaf with zero values is zero. -/
theorem isZeroVertex_of_evaluations {Y : Prestack k} {x : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hx : ∀ y, IsZeroVertex _ ((underlyingEvaluation Y y).app _ x)) :
    IsZeroVertex (QCoh Y : SSet.{u + 1}) x := by
  have := quasicategory_dgAlgebra k
  obtain ⟨hS, -, hdet⟩ := qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
    exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
    exists_adjunction_baseChange Y
  have := hS.quasicategory
  let K : SSet.{u + 1} := ((⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex) : SSet.{u + 1})
  have hK : ∀ n, IsEmpty (K.obj n) := fun n => ⟨fun s => s.2⟩
  have : IsEmpty (K _⦋0⦌) := hK _
  have : IsEmpty ((K ⊗ Δ[1]) _⦋0⦌) :=
    inferInstanceAs (IsEmpty (K _⦋0⦌ × (Δ[1] : SSet.{u + 1}) _⦋0⦌))
  obtain ⟨d⟩ := nonempty_hom_of_isEmpty (X := K ⊗ Δ[1]) (QCoh Y : SSet.{u + 1})
  refine isZeroVertex_of_isStronglyInitial hS.exists_zero
    ((isColimitCocone_iff_isStronglyInitial_of_isEmpty d x).1
      ((hdet K (fun _ => inferInstance) d x (hom_ext_of_isEmpty_vertex _ _)).2 fun y => ?_))
  have : Quasicategory (underlying (modProj ((dgPoints.algebra Y).app _ y)) : SSet.{u + 1}) :=
    (isStableCategory_underlying_modProj (k := k)).quasicategory
  exact (isColimitCocone_iff_isStronglyInitial_of_isEmpty _ _).2
    (isStronglyInitial_of_isHomInitial (hx y).1)

/-- A zero value of a pullback is a zero value. -/
theorem isZeroVertex_evaluation_of_pullback {X Y : Prestack k} (f : X ⟶ Y)
    (w : (dgPoints X : SSet.{u + 1}) _⦋0⦌) (v : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    (h : IsZeroVertex _ ((underlyingPullback f ≫ underlyingEvaluation X w).app _ v)) :
    IsZeroVertex _ ((underlyingEvaluation Y ((dgPointsMap f).app _ w)).app _ v) := by
  have key : ∀ (R R' : (DGAlgebra k) _⦋0⦌)
      (a : (QCoh Y : SSet.{u + 1}) ⟶ underlying (modProj R))
      (b : (QCoh Y : SSet.{u + 1}) ⟶ underlying (modProj R')), R = R' →
      a ≫ (underlying _).ι ≫ (DerivedGeometry.Mod R).ι = b ≫ (underlying _).ι ≫
        (DerivedGeometry.Mod R').ι →
      IsZeroVertex _ (a.app _ v) → IsZeroVertex _ (b.app _ v) := by
    rintro R _ a b rfl hab h
    rwa [← (cancel_mono ((underlying _).ι ≫ (DerivedGeometry.Mod R).ι)).1 hab]
  refine key _ _ (underlyingPullback f ≫ underlyingEvaluation X w) _
    (ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_algebra f) _) w).symm ?_ h
  simp only [underlyingPullback, underlyingEvaluation, Category.assoc, Subcomplex.lift_ι_assoc]
  rw [pullback_evaluation_ι]

namespace fibreProduct

variable [Quasicategory (DGAlgebra k)] (hq : IsCoCartesianFamily (moduleFamilyProj k))
  {X Y Z : Prestack k} (f : X ⟶ Y) (hX : IsPerfectArtinStack X) (hY : IsPerfectArtinStack Y)
  (π : Z ⟶ Y) (hπl : leftFibrations (dgPointsMap π))

include hq hX hY hπl in
/-- **Exterior products of dualisable generators detect zero objects** on the fibre product over
a left fibration. -/
theorem isZero_of_exterior_products_leftFibration {ι : Type*} {κ : Type*}
    (m : ι → Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq Z)))
    (n : κ → Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq X)))
    (hn : ∀ j, ∃ d, Nonempty (ExactPairing (n j) d))
    (hmdet : ∀ W, (∀ i, Subsingleton (m i ⟶ W)) → Limits.IsZero W)
    (hndet : ∀ W, (∀ j, Subsingleton (n j ⟶ W)) → Limits.IsZero W)
    (W : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq (Prestack.fibreProduct π f))))
    (hW : ∀ i j, Subsingleton ((colourPullback hq (fibreProduct.fst π f)).obj (m i) ⊗
      (colourPullback hq (fibreProduct.snd π f)).obj (n j) ⟶ W)) : Limits.IsZero W := by
  have := hq.1.1
  have := quasicategory_moduleFamily k
  have hQ := fun V : Prestack k => (isStableCategory_qcoh V).quasicategory
  have hQ' : ∀ V : Prestack k, Quasicategory (underlyingSSet (qcohMonoidal hq V)) := hQ
  have h₀ : ∀ V : Prestack k, ∃ z, IsZeroVertex (underlyingSSet (qcohMonoidal hq V)) z :=
    fun V => (isStableCategory_qcoh V).exists_zero
  let P := colourPullback hq (fibreProduct.fst π f)
  let Q := colourPullback hq (fibreProduct.snd π f)
  let S := colourPullback hq (fibreProduct.snd (𝟙 Y) f)
  have : S.IsEquivalence :=
    isEquivalence_colourMap (isSymmetricMonoidalFunctor_pullback hq (fibreProduct.snd (𝟙 Y) f))
      (pathReplacement.isEquivalence_underlyingPullback_snd f)
  obtain ⟨G, adj, -⟩ := exists_cocontinuous_pushforward_fst hq f hX hY π hπl
  obtain ⟨r, ⟨a⟩, ⟨er⟩⟩ := exists_adjunction_homotopyColours
    (isSymMonFunctor_pullback hq (fibreProduct.fst π f)) adj
  -- over the slice under a point, the two pushforwards
  choose hu Gv adjv hGv using exists_pushforward_slice hq f hX hY π hπl
  choose G' adj' _ using hu
  choose r' ha' he' using fun z => exists_adjunction_homotopyColours
    (isSymMonFunctor_pullback hq (fibreProduct.fst (pointSlice.toBase Z z.1.1 ≫ π) f)) (adj' z)
  let t := fun z : (dgPoints Z : SSet.{u + 1}) _⦋0⦌ => pointSlice.toBase Z z.1.1
  let j' := fun z => fibreProduct.mapLeft (g := f) (t z) (rfl : t z ≫ π = t z ≫ π)
  let g := fun z => colourPullback hq (j' z)
  let V := fun z => colourPullback hq (fibreProduct.toPathReplacement (t z ≫ π) f)
  have := fun z : (dgPoints Z : SSet.{u + 1}) _⦋0⦌ =>
    (isLeftAdjoint_colourFunctor (isSymmetricMonoidalFunctor_pullback hq _) (adjv z) :
      (V z).IsLeftAdjoint)
  let e : ∀ z, Q ⋙ g z ≅ S ⋙ V z := fun z => colourStrictSquare _ _ _ _
    (((pullback_comp _ _).symm.trans (congrArg pullback
      ((fibreProduct.toPathReplacement_snd _ f).trans
        (fibreProduct.mapLeft_snd (t z) rfl).symm).symm)).trans (pullback_comp _ _))
  let adjV := fun z => Adjunction.ofIsLeftAdjoint (V z)
  refine isZero_of_tensor_map_detection Q a g (fun z => (ha' z).some)
    (fun z => (S.asEquivalence.toAdjunction.comp (adjV z)).ofNatIsoLeft (e z).symm)
    (fun z c hc => ?_) (fun z c hc => ?_) (fun c hc => ?_) m n hn hmdet hndet W hW
  · -- pushforward commutes with restriction to the slice
    refine isZero_obj_colourMap_of_zero_baseChange (isSymmetricMonoidalFunctor_pullback hq (j' z))
      (h₀ Z) (fun s hG => ?_) er (he' z).some c hc
    have ht : IsZeroVertex (QCoh (pointSlice Z z.1.1) : SSet.{u + 1})
        ((underlyingPullback (t z)).app _ (G.hom.app _ s)) :=
      isZeroVertex_app_of_preservesSmallColimits
        (preservesSmallColimits_underlyingPullback_field (t z)) (h₀ _) hG
    obtain ⟨i⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent
      (areNaturallyEquivalent_pullback_slice hq f hX hY π hπl (t z)
        (pointSlice.leftFibrations_dgPointsMap Z _) adj (adj' z)) s
    exact isZeroVertex_of_iso i ht
  · -- pushforward to the path replacement is conservative
    exact isZero_of_isZero_rightAdjoint_of_isConservative
      (isSymmetricMonoidalFunctor_pullback hq (fibreProduct.toPathReplacement (t z ≫ π) f))
      (adjv z) (hGv z) (h₀ _) (adjV z) c (Limits.IsZero.of_full_of_faithful_of_isZero S.inv _ hc)
  · -- sheaves on the fibre product are detected over the slices
    obtain ⟨v, hv⟩ := exists_fibreObj_eq (qcohMonoidal hq (Prestack.fibreProduct π f)) c.1 c.2
    obtain rfl : c = objColour v := Subtype.ext hv.symm
    refine isZero_objColour (isZeroVertex_of_evaluations fun w => ?_)
    let z := (dgPointsMap (fibreProduct.fst π f)).app _ w
    obtain ⟨-, hpb⟩ := exists_fibreProduct_slice (t z) π f
    obtain ⟨w', hw', -⟩ := Limits.Types.exists_of_isPullback
      (hpb.map ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌))) w (pointSlice.identityDGPoint Z z)
      (pointSlice.dgPointsMap_identityDGPoint Z z).symm
    refine Eq.subst (motive := fun y => IsZeroVertex
        (underlying (modProj ((dgPoints.algebra (Prestack.fibreProduct π f)).app _ y)) :
          SSet.{u + 1})
        ((underlyingEvaluation (Prestack.fibreProduct π f) y).app _ v))
      hw' (isZeroVertex_evaluation_of_pullback (j' z) w' v ?_)
    refine isZeroVertex_underlyingEvaluation (isStableCategory_qcoh _)
      (qcoh_stable_cocomplete hq.1 exists_isPresentable_moduleCategory
        (fun R => isStableCategory_moduleCategory R) exists_adjunction_baseChange _).2.2 ?_ w'
    refine isZeroVertex_of_isZero_objColour (h₀ _) ?_
    exact (congrArg Limits.IsZero (colourPullback_obj_objColour hq (j' z) v)).mp (hc z)

include hq in
/-- Exterior products of dualisable generators detect zero objects on the fibre product of the
path replacement of a map and another map of perfect stacks. -/
theorem isZero_of_exterior_products_pathReplacement {X₁ X₂ : Prestack k} (f : X₁ ⟶ Y) (g : X₂ ⟶ Y)
    (hX₁ : IsPerfectArtinStack X₁) (hY : IsPerfectArtinStack Y) {ι κ : Type u}
    (m : ι → Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq (pathReplacement g))))
    (n : κ → Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq X₁)))
    (_ : ∀ i, ∃ d, Nonempty (ExactPairing (m i) d)) (hn : ∀ j, ∃ d, Nonempty (ExactPairing (n j) d))
    (hmdet : ∀ W, (∀ i, Subsingleton (m i ⟶ W)) → Limits.IsZero W)
    (hndet : ∀ W, (∀ j, Subsingleton (n j ⟶ W)) → Limits.IsZero W)
    (W : Colours (isOperatorCategory_homotopyIndex
      (qcohMonoidal hq (Prestack.fibreProduct (pathReplacement.proj g) f))))
    (hW : ∀ i j, Subsingleton
      ((colourPullback hq (fibreProduct.fst (pathReplacement.proj g) f)).obj (m i) ⊗
        (colourPullback hq (fibreProduct.snd (pathReplacement.proj g) f)).obj (n j) ⟶ W)) :
    Limits.IsZero W :=
  isZero_of_exterior_products_leftFibration hq f hX₁ hY _
    (pathReplacement.leftFibrations_dgPoints g) m n hn hmdet hndet W hW

include hq in
/-- **The fibre product of perfect stacks over a perfect stack is perfect.** -/
theorem isPerfectArtinStack {X₁ X₂ : Prestack k} (f : X₁ ⟶ Y) (g : X₂ ⟶ Y)
    (hX₁ : IsPerfectArtinStack X₁) (hX₂ : IsPerfectArtinStack X₂) (hY : IsPerfectArtinStack Y) :
    IsPerfectArtinStack (Prestack.fibreProduct f g) := by
  obtain ⟨G, adj, hG⟩ := exists_cocontinuous_pushforward_fst hq f hX₁ hY (pathReplacement.proj g)
    (pathReplacement.leftFibrations_dgPoints g)
  exact isPerfectArtinStack_fibreProduct_of_detection hq f g hX₁ hX₂ hY adj hG
    (isZero_of_exterior_products_pathReplacement hq f g hX₁ hY)

end fibreProduct

end SatakeTheory.RankOne.DerivedGeometry.Prestack
