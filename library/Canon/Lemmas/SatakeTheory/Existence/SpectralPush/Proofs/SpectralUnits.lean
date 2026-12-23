import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.LinkedPush
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.MeetingLocus
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.PerfectStack

/-!
# The spectral spaces have compact units

Let `Y` be a prestack with compact units over every algebra, as the classifying stack of a reductive
group.  Over dg points of the tuples with one operation the space of tuples with a point of `Y` for
each class of linked labels has compact units.  So push-forward from it exists, is computed on
affine points, preserves small colimits and satisfies the projection formula.

## Main results

* `SatakeTheory.hasCompactUnits_spectralSpace`
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement ClassicalLanglands CartesianMonoidalCategory SSet

noncomputable section

namespace SatakeTheory

/-- Linked families of a base change of the family. -/
theorem exists_isIso_linkedFamilies_baseChange {B B' S A K : SSet.{u}} {h : B' ⟶ B} {b : B' ⟶ S}
    {q : B ⟶ A} {r : S ⟶ A} (sq : IsPullback h b q r) (v : K ⟶ S) {J : Type}
    (Λ : J → J → Set (K _⦋0⦌)) :
    ∃ e : (linkedFamilies b v Λ : SSet.{u}) ⟶ (linkedFamilies q (v ≫ r) Λ : SSet.{u}),
      IsIso e ∧ e ≫ linkedFamilies.proj q (v ≫ r) Λ = linkedFamilies.proj b v Λ ∧
        ∀ j, e ≫ linkedFamilies.member q (v ≫ r) Λ j = linkedFamilies.member b v Λ j ≫ h := by
  let μ := linkedFamilies.member q (v ≫ r) Λ
  have hμ : ∀ j, μ j ≫ q = (linkedFamilies.proj q (v ≫ r) Λ ≫ v) ≫ r := fun j =>
    (linkedFamilies.member_comp q (v ≫ r) Λ j).trans (Category.assoc _ _ _).symm
  let e := linkedFamilies.lift (b := q) (v := v ≫ r) (linkedFamilies.proj b v Λ)
    (fun j => linkedFamilies.member b v Λ j ≫ h) (fun j => by
      rw [Category.assoc, sq.w, ← Category.assoc, linkedFamilies.member_comp, Category.assoc])
    fun i j n x hx => congrArg (h.app n) (linkedFamilies.member_app_eq x hx)
  let e' := linkedFamilies.lift (b := b) (v := v) (linkedFamilies.proj q (v ≫ r) Λ)
    (fun j => sq.lift (μ j) _ (hμ j)) (fun j => sq.lift_snd _ _ _)
    fun i j n x hx => by
      have h₁ : ∀ j, h.app n ((sq.lift (μ j) _ (hμ j)).app n x) = (μ j).app n x := fun j =>
        ConcreteCategory.congr_hom (NatTrans.congr_app (sq.lift_fst (μ j) _ (hμ j)) n) x
      have h₂ : ∀ j, b.app n ((sq.lift (μ j) _ (hμ j)).app n x) = _ := fun j =>
        ConcreteCategory.congr_hom (NatTrans.congr_app (sq.lift_snd (μ j) _ (hμ j)) n) x
      exact Types.ext_of_isPullback (sq.map ((evaluation _ _).obj n))
        ((h₁ i).trans ((linkedFamilies.member_app_eq x hx).trans (h₁ j).symm))
        ((h₂ i).trans (h₂ j).symm)
  refine ⟨e, ⟨e', ?_, ?_⟩, linkedFamilies.lift_proj _ _ _ _, fun j => rfl⟩
  · refine linkedFamilies.hom_ext rfl fun j => sq.hom_ext ?_ ?_
    · exact congrArg (e ≫ ·) (sq.lift_fst (μ j) _ (hμ j))
    · exact (congrArg (e ≫ ·) (sq.lift_snd (μ j) _ (hμ j))).trans
        (linkedFamilies.member_comp b v Λ j).symm
  · exact linkedFamilies.hom_ext rfl fun j => sq.lift_fst _ _ _

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]

variable (k) in
/-- The unit generates the modules over affine parameters. -/
theorem unitGenerates_moduleFamily : UnitGenerates (isModuleFamily_moduleFamilyProj k) :=
  fun _ _ v _ hc _ he => isCompactGenerator_unit_moduleFamily k v hc he

variable {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
  [QuasiCompact X.hom] {K L : SSet.{u + 1}} {t : K ⟶ (operationTuples X).left} {J : Type} [Finite J]
  {l : ∀ x : K _⦋0⦌, J → TupleLabel X (tupleAt t x)}

/-- **The spectral spaces have compact units** over labelled dg points of the tuples. -/
theorem IsLabelling.hasCompactUnits_spectralSpace (hl : IsLabelling t l) {Y : Prestack k}
    (hY : HasCompactUnits (isModuleFamily_moduleFamilyProj k) (𝟙 (DGAlgebra k))
      (Prestack.dgPoints.algebra Y)) {v : K ⟶ DGAlgebra k} (hv : leftFibrations v)
    (h : v ≫ toAnimated k = t ≫ operationTuples.toAlgebras X) {a : L ⟶ (spectralSpace X Y).left}
    {f : L ⟶ K} (sq : IsPullback a f (spectralSpace X Y).hom t) :
    HasCompactUnits (isModuleFamily_moduleFamilyProj k) v f := by
  have key : ∀ w : K ⟶ animatedAlgebras k, v ≫ toAnimated k = w →
      ∀ e : (linkedFamilies Y.proj w (meetingLocus t l) : SSet.{u + 1}) ⟶ (spectralSpace X Y).left,
        IsPullback e (linkedFamilies.proj Y.proj w (meetingLocus t l)) (spectralSpace X Y).hom t →
          HasCompactUnits (isModuleFamily_moduleFamilyProj k) v f := by
    rintro _ rfl e he
    obtain ⟨i, hi, hie, -⟩ := exists_isIso_linkedFamilies_baseChange
      (Prestack.isPullback_dgPoints Y) v (meetingLocus t l)
    have hu := hasCompactUnits_linkedFamilies (unitGenerates_moduleFamily k)
      (hasPushouts_dgAlgebra k) (Prestack.leftFibrations_dgPointsAlgebra Y) hY hv
      (fun i j _ _ a => hl.mem_meetingLocus a)
      fun i j => (hl.isFunctionLocus_meetingLocus h i j).isLocallyCutOut hv
    have sq' : IsPullback ((sq.isoIsPullback _ _ he).hom ≫ inv i) f
        (linkedFamilies.proj (Prestack.dgPoints.algebra Y) v (meetingLocus t l)) (𝟙 K) :=
      .of_horiz_isIso ⟨by
        rw [Category.assoc, ← hie, IsIso.inv_hom_id_assoc, sq.isoIsPullback_hom_snd,
          Category.comp_id]⟩
    have := hu.of_isPullback sq' (SSet.leftHornInclusions.{u + 1}.rlp.id_mem K)
    rwa [Category.id_comp] at this
  obtain ⟨e, he⟩ := hl.exists_isPullback_spectralSpace Y
  exact key _ h e he

end SatakeTheory
