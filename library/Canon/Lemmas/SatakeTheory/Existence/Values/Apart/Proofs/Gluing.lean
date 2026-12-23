import Canon.Lemmas.LanglandsTheory.UnitSupport.Proofs.ConnectiveSupport
import Canon.Lemmas.SatakeTheory.Existence.Gluing.Proofs.LabelEquivalence
import Canon.Lemmas.SatakeTheory.Existence.Strata.LocusEquivalence
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.LocusBounds
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.OpenLifts

/-!
# Perverse degrees are seen on open covers

Let finitely many affine open parts of a prestack in groupoids contain all its points over fields.
A crystal satisfies a bound at charts, or has no maps to the crystals with such a bound, as soon as
this holds for its restrictions to these parts.  For a crystal with the bound is an extension of one
that vanishes on the first part by one that is determined there, and so on, until nothing is left.

## Main results

* `SatakeTheory.mem_leftOrthogonal_iff`: connective crystals by bounds at charts.
* `SatakeTheory.HasChartBound.of_cutOut`: bounds are seen on a locus and on its complement.
* `SatakeTheory.hasChartBound_of_openCover`: bounds are seen on open covers.
* `SatakeTheory.subsingleton_hom_of_openCover`: maps to crystals with a bound.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite SSet
  DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement LanglandsTheory
open DerivedGeometry.ClassicalPrestack (restrictPoints restrictPointsι dmodPullback classicalPointAt
  deRhamMap)
open LanglandsTheory.Kashiwara (CutOut isReduced_obj_classicalPointAt)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {P : ClassicalPrestack k}

/-- **Connective crystals** have no maps to crystals in strictly positive degrees. -/
theorem mem_leftOrthogonal_iff [IsAlgClosed k] {J : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌} :
    J ∈ leftOrthogonal _ (perverseCoconnective P) ↔
      ∀ N, HasChartBound P (-1) N → Subsingleton (hoObj J ⟶ hoObj N) := by
  refine ⟨fun h N hN => ?_, fun h y hy y' hyy => h y' ((hasChartBound_iff_of_isSuspension hyy).1
    ((mem_perverseCoconnective_iff_hasChartBound P y).1 hy))⟩
  obtain ⟨y, hy⟩ := exists_isSuspension (isStableCategory_qcoh P.deRham) N
  exact h y ((mem_perverseCoconnective_iff_hasChartBound P y).2
    ((hasChartBound_iff_of_isSuspension (s := -1) hy).2 hN)) N hy

/-- **Bounds at charts** are seen on a locus and on its complement. -/
theorem HasChartBound.of_cutOut [IsAlgClosed k] {S O : Set P.obj} (h : CutOut P S O)
    {M N : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌} {s : ℤ} (hM : HasChartBound P s M)
    (hN : ∀ y : (dgPoints P.deRham : SSet.{u + 1}) _⦋0⦌, classicalPointAt y ∈ S ∨
      classicalPointAt y ∈ O → ∀ n,
        (∀ i, ((valueTuple P.deRham M y).obj i).toDGModule.HomologyVanishes n) →
          ∀ i, ((valueTuple P.deRham N y).obj i).toDGModule.HomologyVanishes n) :
    HasChartBound P s N := fun _ _ hz _ hn =>
  valueVanishes_of_models N s (fun _ _ _ hfin _ he _ hR y hy φ hφ j hj =>
    hN y (h.mem_or_mem_of_isField_obj (isField_classicalPointAt hR hy)) j
      (forall_homologyVanishes_of_model M s hM hfin he hR hy φ hφ hj)) hz hn

/-- **Maps determined on an open part**: a crystal without maps to crystals with a bound at charts
on an affine open part has none to those that vanish on the complement. -/
theorem subsingleton_hom_of_acyclicOver [IsAlgClosed k] {S O : Set P.obj} (h : CutOut P S O)
    (haff : IsAffineMorphism (dgPointsMap (subprestackMap P.deRham
      (subprestack.preimage_closed h.deRhamSet_open_closed (𝟙 P.deRham)))))
    (hO : ∀ {a b : P.obj}, (a ⟶ b) → a ∈ O → b ∈ O) {J C : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌}
    {s : ℤ} (hJ : ∀ N, HasChartBound (restrictPoints P (· ∈ O) hO) s N →
      Subsingleton (hoObj ((dmodPullback (restrictPointsι P (· ∈ O) hO)).app _ J) ⟶ hoObj N))
    (hC : HasChartBound P s C) (hCS : Tori.AcyclicOver (𝟙 P.deRham) S (hoObj C)) :
    Subsingleton (hoObj J ⟶ hoObj C) := by
  obtain ⟨_, _, _, _, _, _, -, _, -⟩ := exists_triangulated_qcohHo (k := k)
  let ι := restrictPointsι P (· ∈ O) hO
  have hs := hJ _ (hC.pullback ι fun b b' _ ⟨i⟩ => ⟨(ObjectProperty.ι (· ∈ O)).preimageIso i⟩)
  obtain ⟨e, he⟩ := exists_iso_deRham_restrictPoints hO h.deRhamSet_open_closed
  have key : ∀ F : qcohHo.obj (op P.deRham) ⥤ _,
      F = sheafPullback (deRhamMap ι) ⋙ sheafPullback e.inv →
        ∀ f g : hoObj J ⟶ hoObj C, F.map f = F.map g := by
    rintro _ rfl f g
    exact congrArg (sheafPullback e.inv).map (hs.elim _ _)
  exact ⟨fun f g => (bijective_map_open h haff hCS (hoObj J)).1 (key _
    ((congrArg sheafPullback ((Iso.eq_inv_comp e).2 he)).trans (sheafPullback_comp _ _)) f g)⟩

variable {κ : Type*} [Finite κ] {S O : κ → Set P.obj} (h : ∀ i, CutOut P (S i) (O i))
  (hcov : ∀ a : P.obj, IsField (P.p.obj a) → ∃ i, a ∈ O i)

include h hcov

omit [CharZero k] [Finite κ] in
/-- The complements of parts that contain all points over fields have no points in common. -/
theorem subsingleton_of_forall_mem {a : P.obj} (ha : _root_.IsReduced (P.p.obj a))
    (haS : ∀ i, a ∈ S i) : Subsingleton (P.p.obj a) := by
  by_contra hne
  rw [not_subsingleton_iff_nontrivial] at hne
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (P.p.obj a)
  obtain ⟨b, φ, e, -⟩ := exists_pushforward a (A := CommAlgCat.of k (P.p.obj a ⧸ m))
    (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k m))
  have hb : IsField (P.p.obj b) := (CommAlgCat.algEquivOfIso e).toMulEquiv.isField
    ((Ideal.Quotient.maximal_ideal_iff_isField_quotient m).1 hm)
  obtain ⟨i, hi⟩ := hcov b hb
  let _ := hb.toField
  obtain ⟨t, ht⟩ := h i b inferInstance
  obtain ⟨h₁, h₂⟩ := ht b (𝟙 b) inferInstance
  have h₃ : Ideal.span ((P.p.map (𝟙 b)).hom '' (t : Set (P.p.obj b))) ≤ ⊥ := Ideal.span_le.2 (by
    rintro _ ⟨x, hx, rfl⟩
    exact h₁.1 ((h i).mem_of_hom φ ha inferInstance (haS i)) x hx)
  rw [h₂.1 hi, top_le_iff] at h₃
  exact bot_ne_top h₃

/-- **Crystals vanish when they do on a cover.** -/
theorem isZero_of_forall_acyclicOver {N : qcohHo.obj (op P.deRham)}
    (hN : ∀ i, Tori.AcyclicOver (𝟙 P.deRham) (O i) N) : IsZero N := by
  classical
  have := Fintype.ofFinite κ
  have h₀ : CutOut P {a | Subsingleton (P.p.obj a)} Set.univ := fun a _ => ⟨{1}, fun b φ _ =>
    ⟨by simp [← subsingleton_iff_zero_eq_one, eq_comm], by simp⟩⟩
  refine (Tori.isZero_iff_forall_homologyVanishes N).2 (homologyVanishes_of_forall_decided (𝟙 _)
    Finset.univ (fun i _ => h i) N.as.as fun y hy n => ?_)
  by_cases hyO : ∃ i, classicalPointAt y ∈ O i
  · obtain ⟨i, hi⟩ := hyO
    exact hN i y hi n
  · exact homologyVanishes_of_mem_of_mem (t := 𝟙 P.deRham) h₀ N (subsingleton_of_forall_mem h hcov
      (isReduced_obj_classicalPointAt y) fun i => (hy i (Finset.mem_univ i)).resolve_right
        fun hi => hyO ⟨i, hi⟩) trivial n

variable (hO : ∀ i {a b : P.obj}, (a ⟶ b) → a ∈ O i → b ∈ O i)
  {J : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌} {s : ℤ}

omit [Finite κ] in
/-- **Bounds at charts are seen on open covers.** -/
theorem hasChartBound_of_openCover [IsAlgClosed k]
    (hJ : ∀ i, HasChartBound (restrictPoints P (· ∈ O i) (hO i)) s
      ((dmodPullback (restrictPointsι P (· ∈ O i) (hO i))).app _ J)) : HasChartBound P s J := by
  refine fun _ _ hz _ hn => valueVanishes_of_lifts J s (fun a hdom hft hfin => Or.inr ?_) hz hn
  obtain ⟨i, hi⟩ : ∃ i, a ∉ S i := by
    by_contra! hS
    exact not_subsingleton (P.p.obj a) (subsingleton_of_forall_mem h hcov inferInstance hS)
  obtain ⟨a', m, h₁, h₂, h₃, h₄, h₅⟩ :=
    exists_lift_restrictPoints hdom (h i) (hO i) hft hfin hi
  exact ⟨_, _, a', m, h₁, h₂, h₃, h₄, h₅, hJ i⟩

/-- **Maps to crystals with a bound at charts are seen on open covers.** -/
theorem subsingleton_hom_of_openCover [IsAlgClosed k]
    (haff : ∀ i, IsAffineMorphism (dgPointsMap (subprestackMap P.deRham
      (subprestack.preimage_closed (h i).deRhamSet_open_closed (𝟙 P.deRham)))))
    (hJ : ∀ i N, HasChartBound (restrictPoints P (· ∈ O i) (hO i)) s N →
      Subsingleton (hoObj ((dmodPullback (restrictPointsι P (· ∈ O i) (hO i))).app _ J) ⟶ hoObj N))
    {N : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌} (hN : HasChartBound P s N) :
    Subsingleton (hoObj J ⟶ hoObj N) := by
  classical
  have := Fintype.ofFinite κ
  have hC := isStableCategory_qcoh P.deRham
  have := hC.quasicategory
  let := hoPreadditive hC
  let := suspensionHasShift hC
  have := hasZeroObject_hoFunctor hC.exists_zero
  have := fun m => additive_shiftFunctor_hoFunctor hC m
  let φ := suspensionShiftIso hC
  let := cofiberPretriangulated hC φ
  suffices key : ∀ (I : Finset κ) (N : hoFunctor.obj (QCoh P.deRham : SSet.{u + 1})),
      HasChartBound P s N.as.as → (∀ i ∉ I, Tori.AcyclicOver (𝟙 P.deRham) (O i) N) →
        ∀ f : hoObj J ⟶ N, f = 0 from ⟨fun f g =>
      (key Finset.univ (hoObj N) hN (fun i hi => absurd (Finset.mem_univ i) hi) f).trans
        (key Finset.univ (hoObj N) hN (fun i hi => absurd (Finset.mem_univ i) hi) g).symm⟩
  intro I
  induction I using Finset.induction with
  | empty =>
    exact fun N _ hN f => (isZero_of_forall_acyclicOver h hcov fun i =>
      hN i (Finset.notMem_empty i)).eq_of_tgt _ _
  | insert i I _ ih =>
    intro N hN hNI f
    obtain ⟨T, hT, rfl, h₁O, h₃S, h₁S, h₃O⟩ :=
      (h i).exists_triangle (𝟙 P.deRham) φ (fun _ => Iff.rfl) N
    have hb₁ : HasChartBound P s T.obj₁.as.as := hN.of_cutOut (h i) fun y hy n hv => by
      rcases hy with hy | hy
      · exact (h₁S y hy n).2 hv
      · exact h₁O y hy n
    have hb₃ : HasChartBound P s T.obj₃.as.as := hN.of_cutOut (h i) fun y hy n hv => by
      rcases hy with hy | hy
      · exact h₃S y hy n
      · exact (h₃O y hy n).2 hv
    have hf : f ≫ T.mor₂ = 0 :=
      (subsingleton_hom_of_acyclicOver (h i) (haff i) (hO i) (hJ i) hb₃ h₃S).elim _ _
    obtain ⟨g, rfl⟩ := Triangle.coyoneda_exact₂ T hT f hf
    rw [ih T.obj₁ hb₁ (fun j hj => ?_) g, zero_comp]
    by_cases e : j = i
    · exact e ▸ h₁O
    · exact fun y hy n => (h i).homologyVanishes_of_subset (𝟙 _) T.obj₁.as.as
        (fun a b g => (h j).deRhamSet_open_closed _ _ (g.map (Hom.points (𝟙 _))))
        (fun z hz hzS m => (h₁S z hzS m).2 (hNI j (by simp [e, hj]) z hz m))
        (fun z _ hzO => h₁O z hzO) hy n

end SatakeTheory

end
