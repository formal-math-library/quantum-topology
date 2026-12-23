import Canon.LanglandsStatement.SatakeFunctor.GrassmannianValue
import Canon.Lemmas.DerivedGeometry.ClosedSupport.Torsion
import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.SheafEdges
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.CrystalWindow

/-!
# Retracts of crystals

Supports of crystals and the heart of the perverse t-structure are closed under retracts, and
crystals isomorphic to simple perverse ones or to delta crystals are such.  So the values that a
Satake functor must have are found up to isomorphism on the Grassmannian, and perversity there up to
retracts.

## Main results

* `SatakeTheory.isPerverse_of_retract`, `SatakeTheory.isSimplePerverse_of_iso`,
  `SatakeTheory.isDeltaCrystal_of_iso`: crystals.
* `SatakeTheory.isShiftedPerverse_of_retract`, `SatakeTheory.isSimpleOfWeightAt_of_iso`,
  `SatakeTheory.isDeltaAtUnit_of_iso`: values.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet InfinityCat DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsTheory

noncomputable section

namespace SatakeTheory

section Homology

variable {k : Type u} [CommRing k] {A : DGAlgCat.{u} k} {M N : DGModule A}

/-- One class generates the homology of degree zero. -/
def IsCyclicOnHomology (M : DGModule A) : Prop :=
  ∃ x ∈ M.cycles 0, M.cycles 0 ≤
    AddSubgroup.closure {z | ∃ r ∈ A.deg 0, A.d r = 0 ∧ r • x = z} ⊔ M.boundaries 0

/-- This passes to retracts on homology. -/
theorem IsCyclicOnHomology.of_maps (g : M ⟶ N) (h : N ⟶ M)
    (hgh : ∀ n, ∀ z ∈ M.cycles n, h.toLinearMap (g.toLinearMap z) - z ∈ M.boundaries n)
    (hN : IsCyclicOnHomology N) : IsCyclicOnHomology M := by
  obtain ⟨x, hx, hgen⟩ := hN
  refine ⟨h.toLinearMap x, DGModule.map_mem_cycles h hx, fun z hz => ?_⟩
  obtain ⟨c, hc, b, hb, e⟩ := AddSubgroup.mem_sup.1 (hgen (DGModule.map_mem_cycles g hz))
  have hc' : h.toLinearMap c ∈
      AddSubgroup.closure {z | ∃ r ∈ A.deg 0, A.d r = 0 ∧ r • h.toLinearMap x = z} := by
    refine AddSubgroup.closure_induction (fun y hy => ?_) ?_ (fun _ _ _ _ hp hq => ?_)
      (fun _ _ hp => ?_) hc
    · obtain ⟨r, hr, hdr, rfl⟩ := hy
      exact AddSubgroup.subset_closure ⟨r, hr, hdr, (map_smul _ _ _).symm⟩
    · rw [map_zero]; exact zero_mem _
    · rw [map_add]; exact add_mem hp hq
    · rw [map_neg]; exact neg_mem hp
  refine AddSubgroup.mem_sup.2 ⟨_, hc', _,
    sub_mem (DGModule.map_mem_boundaries h hb) (hgh 0 z hz), ?_⟩
  rw [← e, map_add]
  abel

/-- A generator of homology that is not zero is no boundary. -/
theorem notMem_boundaries_of_not_homologyVanishes {x : M.carrier}
    (hx : M.cycles 0 ≤
      AddSubgroup.closure {z | ∃ r ∈ A.deg 0, A.d r = 0 ∧ r • x = z} ⊔ M.boundaries 0)
    (hM : ¬ M.HomologyVanishes 0) : x ∉ M.boundaries 0 := fun hb => hM fun z hz => by
  refine (sup_le ((AddSubgroup.closure_le _).2 ?_) le_rfl) (hx hz)
  rintro _ ⟨r, hr, hdr, rfl⟩
  exact DGModule.smul_mem_boundaries hr hdr hb

/-- In a tuple of one module a class that is not zero generates the homology of degree zero exactly
when this homology is not zero and has one generator. -/
theorem forall_generator_iff {t : SemifreeTuple k} (ht : t.index.card = 1) :
    (∀ a, ∃ x ∈ (t.obj a).toDGModule.cycles 0, x ∉ (t.obj a).toDGModule.boundaries 0 ∧
      (t.obj a).toDGModule.cycles 0 ≤
        AddSubgroup.closure {z | ∃ r ∈ t.alg.1.obj.deg 0, t.alg.1.obj.d r = 0 ∧ r • x = z} ⊔
          (t.obj a).toDGModule.boundaries 0) ↔
      (¬ ∀ a, (t.obj a).toDGModule.HomologyVanishes 0) ∧
        ∀ a, IsCyclicOnHomology (t.obj a).toDGModule := by
  refine ⟨fun h => ⟨fun h0 => ?_, fun a => ?_⟩, fun ⟨h0, h⟩ a => ?_⟩
  · obtain ⟨x, hx, hx', -⟩ := h ⟨0, ht.symm ▸ Nat.one_pos⟩
    exact hx' (h0 _ hx)
  · obtain ⟨x, hx, -, hgen⟩ := h a
    exact ⟨x, hx, hgen⟩
  · obtain ⟨x, hx, hgen⟩ := h a
    refine ⟨x, hx, notMem_boundaries_of_not_homologyVanishes hgen fun h' => h0 fun b => ?_, hgen⟩
    exact (Fin.subsingleton_iff_le_one.2 ht.le).elim a b ▸ h'

end Homology

section Crystals

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}
  {F G : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌}

/-- **A retract of a perverse crystal is perverse.** -/
theorem isPerverse_of_retract [IsAlgClosed k] (r : Retract (hoObj F) (hoObj G))
    (h : IsPerverse X G) :
    IsPerverse X F :=
  ⟨fun y hy y' hy' => ⟨fun f g => by
    have := h.1 y hy y' hy'
    rw [← Category.id_comp f, ← Category.id_comp g, ← r.retract, Category.assoc, Category.assoc]
    exact congrArg _ (Subsingleton.elim _ _)⟩,
    fun d y hy n hn => valueVanishes_of_retract r (h.2 d y hy n hn)⟩

/-- A retract is supported where the crystal is. -/
theorem isSupportedIn_of_retract [IsAlgClosed k] (r : Retract (hoObj F) (hoObj G)) {Z : Set X.obj}
    (h : IsSupportedIn X G Z) : IsSupportedIn X F Z :=
  fun d y hy hZ n => valueVanishes_of_retract r (h d y hy hZ n)

/-- A crystal isomorphic to a simple perverse one is simple perverse. -/
theorem isSimplePerverse_of_iso [IsAlgClosed k] (e : hoObj F ≅ hoObj G) (h : IsSimplePerverse X G) :
    IsSimplePerverse X F :=
  ⟨isPerverse_of_retract (Retract.ofIso e) h.1, fun m hm f hf =>
    (isIso_comp_right_iff f e.hom).symm.trans (h.2 m hm (f ≫ e.hom) fun w hw g g' hg =>
      hf w hw ((cancel_mono e.hom).1 (by simpa using hg)))⟩

/-- A value at a point is one module. -/
theorem card_index_value (F : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌)
    (y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌) :
    (Prestack.valueTuple X.deRham F y).index.card = 1 := by
  obtain ⟨R, hR⟩ : ∃ R, (Prestack.dgPoints.algebra X.deRham).app _ y = algebraVertex R :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  obtain ⟨M, hM⟩ := Prestack.exists_valueTuple_eq F hR
  exact congrArg (fun t : SemifreeTuple k => t.index.card) hM

/-- The value at a point is a line in degree zero if its only homology is there, is not zero and has
one generator. -/
theorem valueIsLine_iff {y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌} :
    ValueIsLine X F y ↔ (∀ n : ℤ, n ≠ 0 → ValueVanishes X F y n) ∧ ¬ ValueVanishes X F y 0 ∧
      ∀ a, IsCyclicOnHomology ((Prestack.valueTuple X.deRham F y).obj a).toDGModule := by
  rw [valueVanishes_iff_evaluation, ValueIsLine, Prestack.sectionValue_eq_underlyingEvaluation]
  exact and_congr_right fun _ => forall_generator_iff (card_index_value F y)

/-- A crystal isomorphic to one whose value at a point is a line has such a value. -/
theorem valueIsLine_of_iso (e : hoObj F ≅ hoObj G)
    {y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌} (h : ValueIsLine X G y) :
    ValueIsLine X F y := by
  rw [valueIsLine_iff] at h ⊢
  exact ⟨fun n hn => valueVanishes_of_retract (Retract.ofIso e) (h.1 n hn),
    fun h0 => h.2.1 (valueVanishes_of_retract (Retract.ofIso e.symm) h0),
    Prestack.forall_valueTuple_of_retract (Retract.ofIso e) y IsCyclicOnHomology .of_maps h.2.2⟩

/-- **A crystal isomorphic to a delta crystal is one.** -/
theorem isDeltaCrystal_of_iso [IsAlgClosed k] (e : hoObj F ≅ hoObj G) {b : X.obj}
    (h : IsDeltaCrystal X b G) :
    IsDeltaCrystal X b F :=
  ⟨h.1, isSupportedIn_of_retract (Retract.ofIso e) h.2.1,
    fun y hy hb => valueIsLine_of_iso e (h.2.2 y hy hb)⟩

end Crystals

section Grassmannian

variable {k : Type u} [Field k] [CharZero k]

/-- A shift of a retract is a retract of the shift. -/
theorem exists_isShift_retract {Y : Prestack k} {F G N : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (r : Retract (hoObj F) (hoObj G)) {n : ℤ} (h : IsShift _ n G N) :
    ∃ M, IsShift _ n F M ∧ Nonempty (Retract (hoObj M) (hoObj N)) := by
  have hC := Prestack.isStableCategory_qcoh Y
  have := hC.quasicategory
  let := suspensionHasShift hC
  obtain ⟨i⟩ := (isShift_iff (suspensionShiftIso hC) hC n G N).1 h
  exact ⟨((hoObj F)⟦n⟧).as.as, (isShift_iff (suspensionShiftIso hC) hC n F _).2 ⟨Iso.refl _⟩,
    ⟨(r.map (shiftFunctor _ n)).trans (Retract.ofIso i)⟩⟩

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {M M' : (localHeckeSheaves k H X) _⦋0⦌}

/-- **Perversity on the Grassmannian** passes to retracts of the crystal there. -/
theorem isShiftedPerverse_of_retract [SmoothOfRelativeDimension 1 X.hom] [IsAlgClosed k]
    {n : ℕ}
    {hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour n))}
    {hM' : M'.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour n))}
    (r : Retract (hoObj (grassmannianRestriction M hM)) (hoObj (grassmannianRestriction M' hM')))
    (h : IsShiftedPerverse M' hM') : IsShiftedPerverse M hM := by
  obtain ⟨N', hN', hP⟩ := h
  obtain ⟨N, hN, ⟨r'⟩⟩ := exists_isShift_retract r hN'
  exact ⟨N, hN, isPerverse_of_retract r' hP⟩

variable {hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))}
  {hM' : M'.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))}
  (e : hoObj (grassmannianRestriction M hM) ≅ hoObj (grassmannianRestriction M' hM'))
  (x : testScheme (CommAlgCat.of k k) ⟶ X)

include e in
/-- Isomorphic crystals on the Grassmannian of one point have isomorphic restrictions to the affine
Grassmannian at a point. -/
theorem nonempty_fibreRestriction_iso :
    Nonempty (hoObj (fibreRestriction M hM x) ≅ hoObj (fibreRestriction M' hM' x)) := by
  have key : ∀ {A B : SSet.{u + 1}} (f : A ⟶ B) {a a' : A _⦋0⦌} (_ : hoObj a ≅ hoObj a'),
      Nonempty (hoObj (f.app _ a) ≅ hoObj (f.app _ a')) :=
    fun f _ _ i => ⟨(hoFunctor.map f).toFunctor.mapIso i⟩
  exact key _ e

variable [IsAlgClosed k] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ}

include e in
/-- **The simple crystal of a weight** is found up to isomorphism on the Grassmannian, among
half-twisted sheaves. -/
theorem isSimpleOfWeightAt_of_iso (hT : IsHalfTwisted M) {l : Λ →+ ℤ}
    (h : IsSimpleOfWeightAt P M' hM' x l) : IsSimpleOfWeightAt P M hM x l :=
  have ⟨i⟩ := nonempty_fibreRestriction_iso e x
  ⟨h.1, isSimplePerverse_of_iso i h.2.1, isSupportedIn_of_retract (Retract.ofIso i) h.2.2.1,
    fun h' => h.2.2.2.1 (isSupportedIn_of_retract (Retract.ofIso i.symm) h'), hT⟩

include e in
/-- **The delta crystal at the unit** is found up to isomorphism on the Grassmannian. -/
theorem isDeltaAtUnit_of_iso (h : IsDeltaAtUnit P M' hM' x) : IsDeltaAtUnit P M hM x :=
  have ⟨i⟩ := nonempty_fibreRestriction_iso e x
  h.imp fun _ h => ⟨h.1, isDeltaCrystal_of_iso i h.2⟩

end Grassmannian

end SatakeTheory

end
