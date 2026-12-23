import Canon.Lemmas.DerivedGeometry.MappingPrestack.SliceElements
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.Diagonals

/-!
# Restriction to a diagonal

The prestack over the tuples indexed by the classes of an equivalence relation is the part, over the
tuples that are constant on the classes, of the prestack over all tuples.  So restriction of sheaves
to the diagonal is restriction to a cut-out locus.

## Main results

* `SatakeTheory.exists_iso_subprestack`: maps of prestacks that are inclusions of parts.
* `SatakeTheory.Tori.exists_sheafPullback_tuplesDiagonal_eq`, with
  `SatakeTheory.Tori.exists_sheafPullback_spreadDiagonal_eq`: restriction to a diagonal.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet AlgebraicGeometry
  AlgebraicGeometry.BeilinsonDrinfeld DerivedGeometry InfinityCat LanglandsStatement

noncomputable section

namespace SatakeTheory

/-- The part spanned by vertices closed under targets of edges is a discrete left fibration. -/
theorem isDiscreteLeftFibration_fullSubcomplex_ι {X : SSet.{u}} {P : Set (X _⦋0⦌)}
    (hP : ∀ a b, SSet.Edge a b → a ∈ P → b ∈ P) :
    IsDiscreteLeftFibration (InfinityCat.fullSubcomplex X P).ι := fun n t x hx => by
  refine ⟨⟨t, fun v => ?_⟩, ⟨rfl, Subtype.ext hx.symm⟩, fun y hy => Subtype.ext hy.1⟩
  obtain ⟨i, rfl⟩ : ∃ i, SimplexCategory.const ⦋0⦌ ⦋n⦌ i = v :=
    ⟨v.toOrderHom 0, SimplexCategory.Hom.ext_zero_left _ _⟩
  exact hP _ _ (edgeOf t 0 i (Fin.zero_le i)) (hx ▸ (vertex_mem_fullSubcomplex_iff _).1 x.2)

variable {k : Type u} [CommRing k] {U V : Prestack k}

/-- **A discrete left fibration with a retraction** is the inclusion of a part. -/
theorem exists_iso_subprestack {a : V ⟶ U} (ha : IsDiscreteLeftFibration (Prestack.Hom.points a))
    {b : U ⟶ V} (hb : a ≫ b = 𝟙 V) {S : Set (U.points _⦋0⦌)}
    (hS : ∀ a b, SSet.Edge a b → a ∈ S → b ∈ S)
    (h : Set.range ((Prestack.Hom.points a).app (op ⦋0⦌)) = S) :
    ∃ e : V ≅ Prestack.subprestack U hS, e.hom ≫ Prestack.subprestackMap U hS = a := by
  have hr := range_le_fullSubcomplex (P := S) (Prestack.Hom.points a) fun y => h ▸ ⟨y, rfl⟩
  let f := Subcomplex.lift (Prestack.Hom.points a) hr
  have hf : f ≫ (InfinityCat.fullSubcomplex U.points S).ι = Prestack.Hom.points a :=
    Subcomplex.lift_ι _ hr
  have hinj : Function.Injective ((Prestack.Hom.points a).app (op ⦋0⦌)) :=
    Function.LeftInverse.injective fun v =>
      ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg Prestack.Hom.points hb) _) v
  have : IsIso f := ha.isIso_of_bijective (isDiscreteLeftFibration_fullSubcomplex_ι hS) f hf
    ⟨fun x y e => hinj (congrArg Subtype.val e), fun y => by
      obtain ⟨x, hx⟩ := h.superset ((vertex_mem_fullSubcomplex_iff _).1 y.2)
      exact ⟨x, Subtype.ext hx⟩⟩
  let s : V ⟶ Prestack.subprestack U hS := ObjectProperty.homMk (Over.homMk f
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ U.proj) hf).trans
      (Prestack.Hom.points_proj a))))
  have : IsIso s := by
    have : IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map s) := ‹IsIso f›
    exact isIso_of_reflects_iso s (ObjectProperty.ι _ ⋙ Over.forget _)
  exact ⟨asIso s, ObjectProperty.hom_ext _ (Over.OverMorphism.ext hf)⟩

namespace Tori

open DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack LanglandsTheory.Kashiwara

/-- A tuple is constant on the classes exactly when it comes from a tuple indexed by them. -/
theorem range_tuplesDiagonal {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
    {ι : Type u} [Finite ι] (r : Setoid ι) :
    Set.range ((Hom.points (tuplesDiagonal X (Quotient.mk r : ι → Quotient r))).app (op ⦋0⦌)) =
      (Hom.points (tuplesToPower X ι)).app _ ⁻¹' deRhamSet _ (constantOn X r) := by
  let p := animatedAlgebras.reducedPiZero k
  refine Set.eq_of_subset_of_subset ?_ fun v hv => ?_
  · rintro _ ⟨v, rfl⟩
    obtain ⟨s, x, rfl⟩ : ∃ s x, v = elementsOverVertex p (tupleFunctor X (Quotient r)) s x :=
      ⟨_, exists_eq_elementsOverVertex p (tupleFunctor X (Quotient r)) v rfl⟩
    let y := (tupleDiagonal X (Quotient.mk r)).app _ x
    refine Set.mem_of_eq_of_mem (elementsOverMap_mk p (tupleDiagonal X (Quotient.mk r)) s x)
      ((congrArg (· ∈ constantOn X r) (nerveEquiv_tuplesToPower s y)).mpr fun i j hij => ?_)
    exact (coord_tuple y.down i).trans ((congrArg x.down (Quotient.sound hij)).trans
      (coord_tuple y.down j).symm)
  · obtain ⟨s, x, rfl⟩ : ∃ s x, v = elementsOverVertex p (tupleFunctor X ι) s x :=
      ⟨_, exists_eq_elementsOverVertex p (tupleFunctor X ι) v rfl⟩
    have h := (congrArg (· ∈ constantOn X r) (nerveEquiv_tuplesToPower _ x)).mp hv
    have hx : r ≤ Setoid.ker x.down := (funext (coord_tuple x.down) :
      coord (tuple x.down) = x.down) ▸ (h : r ≤ Setoid.ker (coord (tuple x.down)))
    exact ⟨elementsOverVertex p (tupleFunctor X (Quotient r)) s
      ⟨Quotient.lift x.down fun _ _ h => hx h⟩, elementsOverMap_mk p (tupleDiagonal X _) s _⟩

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {ι : Type u} [Finite ι]

/-- A point over a tuple is constant on the classes exactly when it comes from the prestack of the
classes. -/
theorem range_spreadDiagonal (B : Prestack k) (r : Setoid ι) :
    Set.range ((Hom.points (spreadDiagonal X B (Quotient.mk r : ι → Quotient r))).app (op ⦋0⦌)) =
      (Hom.points (spreadProj X B ι ≫ tuplesToPower X ι)).app _ ⁻¹'
        deRhamSet _ (constantOn X r) := by
  have sq := (isPullback_spreadDiagonal X B (Quotient.mk_surjective (s := r))).map
    ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌))
  refine Eq.trans ?_ (congrArg ((Hom.points (spreadProj X B ι)).app _ ⁻¹' ·)
    (range_tuplesDiagonal X r))
  refine Set.eq_of_subset_of_subset ?_ fun x ⟨v, hv⟩ => ?_
  · rintro _ ⟨w, rfl⟩
    exact ⟨_, (ConcreteCategory.congr_hom sq.w w).symm⟩
  · obtain ⟨w, hw, -⟩ := Types.exists_of_isPullback sq x v hv.symm
    exact ⟨w, hw⟩

/-- **Restriction to a diagonal of the tuples** is restriction to a locus. -/
theorem exists_sheafPullback_tuplesDiagonal_eq [IsProper X.hom] [CharZero k] (r : Setoid ι) :
    ∃ E : _ ⥤ qcohHo.obj (op (tuplesDeRham X (Quotient r))), E.IsEquivalence ∧
      sheafPullback (tuplesDiagonal X (Quotient.mk r : ι → Quotient r)) =
        restrictTo (tuplesToPower X ι) (cutOut_constantOn r) ⋙ E := by
  obtain ⟨e, he⟩ := exists_iso_subprestack
    (isDiscreteLeftFibration_tuplesDiagonal X (Quotient.mk r : ι → Quotient r))
    (b := tuplesDiagonal X Quotient.out) (by
      rw [← tuplesDiagonal_comp, show Quotient.mk r ∘ Quotient.out = id from funext Quotient.out_eq,
        tuplesDiagonal_id])
    (subprestack.preimage_closed (cutOut_constantOn r).deRhamSet_closed (tuplesToPower X ι))
    (range_tuplesDiagonal X r)
  exact ⟨sheafPullback e.hom, isEquivalence_sheafPullback_of_isIso e.hom,
    (congrArg sheafPullback he.symm).trans (sheafPullback_comp _ _)⟩

/-- **Restriction to a diagonal** is restriction to a locus. -/
theorem exists_sheafPullback_spreadDiagonal_eq [IsProper X.hom] [CharZero k] (B : Prestack k)
    (r : Setoid ι) :
    ∃ E : _ ⥤ qcohHo.obj (op (spreadPrestack X B (Quotient r))), E.IsEquivalence ∧
      sheafPullback (spreadDiagonal X B (Quotient.mk r : ι → Quotient r)) =
        restrictTo (spreadProj X B ι ≫ tuplesToPower X ι) (cutOut_constantOn r) ⋙ E := by
  have sq := isPullback_spreadDiagonal X B (Quotient.mk_surjective (s := r))
  obtain ⟨e, he⟩ := exists_iso_subprestack
    ((isDiscreteLeftFibration_tuplesDiagonal X (Quotient.mk r)).of_isPullback sq.flip)
    (b := spreadDiagonal X B Quotient.out) (by
      rw [← spreadDiagonal_comp, show Quotient.mk r ∘ Quotient.out = id from funext Quotient.out_eq,
        spreadDiagonal_id])
    (subprestack.preimage_closed (cutOut_constantOn r).deRhamSet_closed _)
    (range_spreadDiagonal B r)
  exact ⟨sheafPullback e.hom, isEquivalence_sheafPullback_of_isIso e.hom,
    (congrArg sheafPullback he.symm).trans (sheafPullback_comp _ _)⟩

end Tori

end SatakeTheory

end
