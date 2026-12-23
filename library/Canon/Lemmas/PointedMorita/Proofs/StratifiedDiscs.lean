import Canon.Bridge.Proofs.FactorizationHomology.BoxesIn.DiscLevels
import Canon.Lemmas.Checks.Proofs.PointedMorita.SheetFamilies
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.Monadicity.Transfer
import Canon.Lemmas.PointedMorita.Proofs.BoxAlgebras
import Canon.Lemmas.PointedMorita.Proofs.FactorizationCategories
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Constructible factorization algebras and stratified discs

A stratified disc in `ℝⁿ` is an open subset that is diffeomorphic, with its stratification, to the
open cube with a flag of subspaces through its centre.  A factorization algebra inverts the
inclusions of open boxes that meet the same flags of hyperplanes if and only if it inverts the
inclusions of stratified discs of the same index.

See more: Gwilliam and Scheimbauer, *Duals and adjoints in higher Morita categories*, Section 3.2.

## Main definitions

* `FactorizationHomology.Stratification.IsStratifiedDisc`: stratified discs.

## Main results

* `FactorizationHomology.isInvertibleEdge_of_isWeakEquivalence_level`: what a factorization algebra
  inverts if it inverts the inclusions of the boxes of a basis.
* `FactorizationHomology.Stratification.isConstructible_iff_isStratifiedDisc`: constructible
  factorization algebras in terms of stratified discs.
-/

universe u

open CategoryTheory SSet Simplicial Opposite TopologicalSpace InfinityCat HigherCat
open Checks.FactorizationUnions
open scoped ContDiff

noncomputable section

namespace FactorizationHomology

variable {n m : ℕ}

/-- A factorization algebra that inverts the inclusions of boxes of a basis which meet flats in the
same directions inverts all inclusions that are weak equivalences of levels. -/
theorem isInvertibleEdge_of_isWeakEquivalence_level {S : Fin n → Finset ℝ} {𝒯 : Set (Set (Fin n))}
    {L : Set (RnBox n)} {C : SymmetricMonoidalInfinityCategory.{u + 1}} (hC : IsGood C.proj)
    (hL : IsBoxBasis L) (honce : ∀ b ∈ L, b.MeetsOnce S 𝒯)
    {A : nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) ⟶ C.total} (hA : IsFactorizationAlgebra C A)
    (hbox : ∀ b ∈ L, ∀ c ∈ L, ∀ h : b.openSet ≤ c.openSet, (∀ T ∈ 𝒯, c.Meets S T → b.Meets S T) →
      IsInvertibleEdge (Edge.mk' (A.app (op ⦋1⦌)
        (ComposableArrows.mk₁ (OpenFam.single.map (homOfLE h))))))
    {U V : Opens (Fin n → ℝ)} (h : U ≤ V)
    (hlev : ∀ k, Canon.IsWeakEquivalence (BoxesInOne.levelMap S 𝒯 L h k)) :
    IsInvertibleEdge (Edge.mk' (A.app _ (ComposableArrows.mk₁ (OpenFam.single.map (homOfLE
      ((BoxesIn.liftOpens.{u + 1} n).monotone h)))))) := by
  have : InnerFibration (show C.total ⟶ nerve FinPtd.{u + 1} from C.proj) :=
    C.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory C.total :=
    quasicategory_of_innerFibration (show C.total ⟶ nerve FinPtd.{u + 1} from C.proj)
  have hre (U V : (BoxTuple.allIn L).FullSubcategory) (f : U ⟶ V)
      (hf : BoxTuple.keepsFlats S 𝒯 f.hom) :
      IsCoCartesianEdge C.proj (A.app _ (selectionEdge f).1) :=
    isCoCartesianEdge_selectionEdge_of_reindexing hA.1 f hf.1 fun a b hab =>
      hbox _ (U.property a) _ (V.property b) _ (hf.2 a b hab)
  obtain ⟨F, hF, hFl, e⟩ := exists_factorizationAlgebra_of_boxBasis (Iso.refl _) hC hL honce
    (boxPartι L ≫ A) (by rw [Category.assoc, hA.1.1]; rfl)
    (fun U V f hf => (hA.1.2 _ (isInertEdgeOver_selectionEdge f hf)).2) hre
  have key := isInvertibleEdge_map_iff_of_areNaturallyEquivalent
    (AreNaturallyEquivalentOver.areNaturallyEquivalent (areNaturallyEquivalentOver_of_boxPartι
      (Iso.refl _) hC hL honce hA hF hre e.symm_of_nerve)).symm
    (Edge.mk' (ComposableArrows.mk₁
      (OpenFam.single.map (homOfLE ((BoxesIn.liftOpens.{u + 1} n).monotone h)))))
  refine isInvertibleEdge_of_edge_eq ?_ (key.1 (isInvertibleEdge_of_edge_eq ?_ (hFl h hlev)))
  all_goals rfl

namespace Stratification

/-! ### Copies of Euclidean space -/

section Copies

variable {r : SegalGamma} {C : SymmetricMonoidalInfinityCategory.{u}}
  {A : nerve (OpenFam (Copies.{u} n r)) ⟶ C.total}

/-- Some copies of an open subset are its preimage under a partial map. -/
theorem isPreimageMap_copies (a : Set (Fin r)) : IsPreimageMap (copies.{u} (n := n) a) :=
  .of_rel (R := fun p x => p.1 ∈ a ∧ p.2 = x) (fun _ _ _ h h' => h.2.symm.trans h'.2)
    fun _ p => ⟨fun h => ⟨p.2, h.2, h.1, rfl⟩, fun ⟨_, h, h', e⟩ => ⟨h', e ▸ h⟩⟩

/-- The restriction of a factorization algebra to some copies inverts an inclusion if the algebra
inverts the inclusion of the copies. -/
theorem isInvertibleEdge_restrict_iff (a : Set (Fin r)) {U W : Opens (ULift.{u} (Fin n → ℝ))}
    (h : U ≤ W) :
    IsInvertibleEdge (Edge.mk' ((nerveMap (OpenFam.mapOpens (copies a)
      (isPreimageMap_copies a).disjoint) ≫ A).app (op ⦋1⦌) (ComposableArrows.mk₁
        (OpenFam.single.map (homOfLE h))))) ↔
      IsInvertibleEdge (Edge.mk' (A.app (op ⦋1⦌) (ComposableArrows.mk₁
        (OpenFam.single.map (homOfLE ((copies a).monotone h)))))) := by
  have e := congrArg (A.app (op ⦋1⦌)) (CategoryTheory.nerveMap_app_mk₁
    (OpenFam.mapOpens (copies a) (isPreimageMap_copies a).disjoint)
    (OpenFam.single.map (homOfLE h)))
  exact ⟨isInvertibleEdge_of_edge_eq e, isInvertibleEdge_of_edge_eq e.symm⟩

/-- A factorization algebra that inverts an inclusion in each of some copies of `ℝⁿ` inverts it in
all of them together. -/
theorem isInvertibleEdge_copies (hA : IsFactorizationAlgebra C A)
    {U W : Opens (ULift.{u} (Fin n → ℝ))} (h : U ≤ W) (a : Set (Fin r))
    (H : ∀ i ∈ a, IsInvertibleEdge (Edge.mk' (A.app (op ⦋1⦌)
      (ComposableArrows.mk₁ (OpenFam.single.map (homOfLE ((copies {i}).monotone h))))))) :
    IsInvertibleEdge (Edge.mk' (A.app (op ⦋1⦌)
      (ComposableArrows.mk₁ (OpenFam.single.map (homOfLE ((copies a).monotone h)))))) := by
  classical
  have hi : InnerFibration (show C.total ⟶ nerve FinPtd.{u} from C.proj) :=
    C.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory C.total :=
    quasicategory_of_innerFibration (show C.total ⟶ nerve FinPtd.{u} from C.proj)
  let e : a ≃ Fin (Fintype.card a) := Fintype.equivFin a
  let F (V : Opens (ULift.{u} (Fin n → ℝ))) : OpenFam (Copies.{u} n r) :=
    ⟨Fintype.card a, fun i => copies {(e.symm i).1} V⟩
  have hd (V V' : Opens (ULift.{u} (Fin n → ℝ))) : ∀ i j, i ≠ j →
      Disjoint ((F V).mem i : Set (Copies.{u} n r)) ((F V').mem j) := fun i j hij =>
    Set.disjoint_left.2 fun p hp hp' => hij (e.symm.injective (Subtype.ext (hp.1.symm.trans hp'.1)))
  let f : F U ⟶ F W := ⟨some, fun i j hj => by
      obtain rfl := Option.some_injective _ hj
      exact (copies _).monotone h,
    fun i j _ _ _ hij => hd _ _ i j hij⟩
  let u (V : Opens (ULift.{u} (Fin n → ℝ))) : F V ⟶ OpenFam.single.obj (copies a V) :=
    ⟨fun _ => some (0 : Fin 1), fun i _ _ p hp => ⟨hp.1.symm ▸ (e.symm i).2, hp.2⟩,
      fun i j _ _ _ hij => hd _ _ i j hij⟩
  have hu (V) : IsCoCartesianEdge C.proj (A.app _ (ComposableArrows.mk₁ (u V))) :=
    isCoCartesianEdge_app_of_unions hA (u V) fun b p hp => ⟨e ⟨p.1, hp.1⟩,
      congrArg some (Subsingleton.elim (α := Fin 1) _ _), by
        show p.1 = (e.symm (e ⟨p.1, hp.1⟩)).1 ∧ _
        rw [e.symm_apply_apply]
        exact ⟨rfl, hp.2⟩⟩
  refine (isInvertibleEdge_iff_edge _).2 (isInvertibleEdge_app_of_square (I := FinPtd.{u}) hi A
    (f := f) (u := u U) (v := u W) (Subtype.ext rfl) ?_ (hu U) (hu W) ?_)
  · exact (isInvertibleEdge_iff_edge _).1 (isInvertibleEdge_app_of_members hA.1 f (Equiv.refl _)
      (fun _ => rfl) fun i => H _ (e.symm i).2)
  · have hb : C.proj.app _ (A.app (op ⦋1⦌)
        (ComposableArrows.mk₁ (OpenFam.single.map (homOfLE ((copies a).monotone h))))) =
        (nerve FinPtd.{u}).σ 0 (ComposableArrows.mk₀ (FinPtd.of 1)) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hA.1.1 (op ⦋1⦌)) _).trans
        (ComposableArrows.ext₁ rfl rfl rfl)
    exact hb ▸ ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩

end Copies

/-! ### Stratified discs -/

/-- An open subset `D` of `ℝⁿ` is a *stratified disc of index `k`* for the stratification `X` if
there is a diffeomorphism of `D` with the open cube `(0, 1)ⁿ` that takes the flags of hyperplanes to
the standard flag of the subspaces `{½}ʲ × (0, 1)ⁿ⁻ʲ`, `j ≤ k`: a point of `D` lies on hyperplanes
of `X` in the first `j` directions if and only if `j ≤ k` and the first `j` coordinates of its image
are `½`. -/
def IsStratifiedDisc (X : Stratification n m) (k : Fin (n + 1))
    (D : Opens (ULift.{u} (Fin n → ℝ))) : Prop :=
  ∃ e : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ),
    (D : Set (ULift.{u} (Fin n → ℝ))) = ULift.down ⁻¹' e.source ∧
    e.target = Set.univ.pi (fun _ => Set.Ioo 0 1) ∧
    ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
    ∀ x ∈ e.source, ∀ j : Fin (n + 1),
      (∀ d : Fin n, d.castSucc < j → x d ∈ Set.range (X.cut d)) ↔
        j ≤ k ∧ ∀ d : Fin n, d.castSucc < j → e x d = 1 / 2

variable {X : Stratification n m}

theorem mem_marks {d : Fin n} {t : ℝ} : t ∈ X.marks d ↔ t ∈ Set.range (X.cut d) := by
  simp [marks]

/-- A lower set of directions consists of the first `j` directions, for some `j`. -/
theorem exists_eq_of_isLowerSet {T : Set (Fin n)} (hT : IsLowerSet T) :
    ∃ j : Fin (n + 1), ∀ d : Fin n, d ∈ T ↔ d.castSucc < j := by
  by_cases h : ∃ d, d ∉ T
  · obtain ⟨d, hd, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin n)) {d | d ∉ T} h
    refine ⟨d.castSucc, fun e => ?_⟩
    rw [Fin.castSucc_lt_castSucc_iff]
    exact ⟨fun he => not_le.1 fun h => hd (hT h he), fun he => not_not.1 fun h => hmin e h he⟩
  · push Not at h
    exact ⟨Fin.last n, fun d => ⟨fun _ => Fin.castSucc_lt_last d, fun _ => h d⟩⟩

/-- A stratified disc can be scaled towards any point of its smallest stratum. -/
def discScaling {e : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)} {k : Fin (n + 1)}
    (ht : e.target = Set.univ.pi fun _ => Set.Ioo 0 1)
    (he : ∀ x ∈ e.source, ∀ j : Fin (n + 1),
      (∀ d : Fin n, d.castSucc < j → x d ∈ Set.range (X.cut d)) ↔
        j ≤ k ∧ ∀ d : Fin n, d.castSucc < j → e x d = 1 / 2)
    {p : Fin n → ℝ} (hp : p ∈ e.source)
    (hpk : ∀ d : Fin n, d.castSucc < k → p d ∈ Set.range (X.cut d)) :
    ConicalScaling X.marks {T | IsLowerSet T} e.source p :=
  .ofConvex e.toHomeomorphSourceTarget (ht ▸ convex_pi fun _ _ => convex_Ioo 0 1) hp
    fun t ht x y hy T hT => by
      replace hy : e y = e p + t • (e x - e p) := hy
      obtain ⟨j, hj⟩ := exists_eq_of_isLowerSet hT
      simp only [mem_marks, hj]
      rw [he y y.2 j, he x x.2 j, hy]
      refine and_congr_right fun hjk => forall₂_congr fun d hd => ?_
      rw [Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
        ((he p hp k).1 hpk).2 d (hd.trans_le hjk), add_eq_left, smul_eq_zero, sub_eq_zero]
      exact or_iff_right ht.ne'

/-! ### Boxes as stratified discs -/

/-- An interval is diffeomorphic to `(0, 1)`, with any given point in the middle. -/
theorem exists_diffeomorph_Ioo {a b s : ℝ} (hs : s ∈ Set.Ioo a b) :
    ∃ f : OpenPartialHomeomorph ℝ ℝ, f.source = Set.Ioo a b ∧ f.target = Set.Ioo 0 1 ∧ f s = 1 / 2 ∧
      ContDiffOn ℝ ∞ f f.source ∧ ContDiffOn ℝ ∞ f.symm f.target := by
  have hr : 0 < (b - a) / 2 := half_pos (sub_pos.2 (hs.1.trans hs.2))
  let g := OpenPartialHomeomorph.univBall (E := ℝ) ((a + b) / 2) ((b - a) / 2)
  let h := OpenPartialHomeomorph.univBall (E := ℝ) (1 / 2 : ℝ) (1 / 2)
  have hg : g.target = Set.Ioo a b := by
    rw [OpenPartialHomeomorph.univBall_target _ hr, Real.ball_eq_Ioo]
    congr 1 <;> ring
  have hh : h.target = Set.Ioo 0 1 := by
    rw [OpenPartialHomeomorph.univBall_target _ one_half_pos, Real.ball_eq_Ioo]
    congr 1 <;> norm_num
  have hg' : ContDiffOn ℝ ∞ g.symm (Set.Ioo a b) := by
    have := OpenPartialHomeomorph.contDiffOn_univBall_symm (n := ⊤) (c := (a + b) / 2)
      (r := (b - a) / 2)
    rwa [← OpenPartialHomeomorph.univBall_target _ hr, hg] at this
  have hh' : ContDiffOn ℝ ∞ h.symm (Set.Ioo 0 1) := by
    have := OpenPartialHomeomorph.contDiffOn_univBall_symm (n := ⊤) (c := (1 / 2 : ℝ)) (r := 1 / 2)
    rwa [← OpenPartialHomeomorph.univBall_target _ one_half_pos, hh] at this
  let f := (g.symm.trans (Homeomorph.addRight (-g.symm s)).toOpenPartialHomeomorph).trans h
  have hf₁ : f.source = Set.Ioo a b := by
    simp [f, hg, h]
  have hf₂ : f.target = Set.Ioo 0 1 := by
    simp [f, hh, g]
  refine ⟨f, hf₁, hf₂, by simp [f, h], ?_, ?_⟩
  · rw [hf₁]
    exact (OpenPartialHomeomorph.contDiff_univBall (n := ⊤)).comp_contDiffOn
      (hg'.add contDiffOn_const)
  · rw [hf₂]
    exact (OpenPartialHomeomorph.contDiff_univBall (n := ⊤)).comp_contDiffOn
      (hh'.add contDiffOn_const)

/-- A box meets hyperplanes in the first `j` directions exactly when `j` is at most its index. -/
theorem exists_meets_iff_le (X : Stratification n m) (b : RnBox n) :
    ∃ k : Fin (n + 1), ∀ j : Fin (n + 1), b.Meets X.marks {d | d.castSucc < j} ↔ j ≤ k := by
  classical
  let J : Finset (Fin (n + 1)) := Finset.univ.filter fun j => b.Meets X.marks {d | d.castSucc < j}
  have hJ : J.Nonempty := ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun d hd =>
    absurd hd (Fin.not_lt_zero _)⟩⟩
  exact ⟨J.max' hJ, fun j => ⟨fun h => J.le_max' j (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩),
    fun h d hd => (Finset.mem_filter.1 (J.max'_mem hJ)).2 d (lt_of_lt_of_le hd h)⟩⟩

/-- Basic boxes are stratified discs. -/
theorem isStratifiedDisc_openSet {b : RnBox n} (hb : b ∈ X.basicBoxes) {k : Fin (n + 1)}
    (hk : ∀ j : Fin (n + 1), b.Meets X.marks {d | d.castSucc < j} ↔ j ≤ k) :
    X.IsStratifiedDisc k b.openSet := by
  have hs (d : Fin n) : ∃ s ∈ Set.Ioo (b.lo d) (b.hi d), d.castSucc < k → s ∈ X.marks d := by
    by_cases hd : d.castSucc < k
    · obtain ⟨s, hs, h⟩ := (hk k).2 le_rfl d hd
      exact ⟨s, h, fun _ => hs⟩
    · obtain ⟨s, hs⟩ := exists_between (b.lo_lt_hi d)
      exact ⟨s, hs, fun h => absurd h hd⟩
  choose s hs hsk using hs
  choose f hf₁ hf₂ hf₃ hf₄ hf₅ using fun d => exists_diffeomorph_Ioo (hs d)
  have h₁ : (OpenPartialHomeomorph.pi f).source = b.set := by
    ext x
    rw [RnBox.mem_set]
    show x ∈ Set.univ.pi (fun d => (f d).source) ↔ _
    simp [hf₁]
  have h₂ : (OpenPartialHomeomorph.pi f).target = Set.univ.pi fun _ => Set.Ioo 0 1 :=
    Set.pi_congr rfl fun d _ => hf₂ d
  have hx {x : Fin n → ℝ} (hx : x ∈ (OpenPartialHomeomorph.pi f).source) (d : Fin n) :
      x d ∈ Set.Ioo (b.lo d) (b.hi d) := RnBox.mem_set.1 (h₁ ▸ hx) d
  have hu {d : Fin n} {t t' : ℝ} (ht : t ∈ Set.Ioo (b.lo d) (b.hi d)) (ht' : t ∈ X.marks d)
      (hs : t' ∈ Set.Ioo (b.lo d) (b.hi d)) (hs' : t' ∈ X.marks d) : t = t' := by
    obtain ⟨i, rfl⟩ := mem_marks.1 ht'
    obtain ⟨i', rfl⟩ := mem_marks.1 hs'
    rw [RnBox.isBasic_iff.1 hb d i i' ht hs]
  refine ⟨.pi f, by rw [h₁]; rfl, h₂, ?_, ?_, fun x hxf j => ?_⟩
  · exact contDiffOn_pi.2 fun d => (hf₄ d).comp (contDiff_apply ℝ ℝ d).contDiffOn
      fun x hx => hx d trivial
  · exact contDiffOn_pi.2 fun d => (hf₅ d).comp (contDiff_apply ℝ ℝ d).contDiffOn
      fun x hx => hx d trivial
  · simp only [← mem_marks]
    constructor
    · intro h
      have hjk : j ≤ k := (hk j).1 fun d hd => ⟨x d, h d hd, hx hxf d⟩
      exact ⟨hjk, fun d hd => (congrArg (f d) (hu (hx hxf d) (h d hd) (hs d)
        (hsk d (hd.trans_le hjk)))).trans (hf₃ d)⟩
    · rintro ⟨hjk, h⟩ d hd
      rw [(f d).injOn (hxf d trivial) (hf₁ d ▸ hs d) ((h d hd).trans (hf₃ d).symm)]
      exact hsk d (hd.trans_le hjk)

theorem isOpenBox_openSet (b : RnBox n) : IsOpenBox.{u} b.openSet :=
  ⟨b.lo, b.hi, b.lo_lt_hi, Set.ext fun x => (RnBox.mem_set (a := b)).trans (by simp)⟩

theorem le_of_openSet_le {b c : RnBox n} (h : b.openSet.{u} ≤ c.openSet) : b ≤ c :=
  RnBox.set_subset_iff.1 fun x hx => h (show ULift.up x ∈ b.openSet from hx)

/-- Nested basic boxes that meet flats in the same directions meet the same flats. -/
theorem meetSameFlats_openSet {𝒯 : Set (Set (Fin n))} {b c : RnBox n} (hc : c ∈ X.basicBoxes)
    (h : b.openSet.{u} ≤ c.openSet) (hbc : ∀ T ∈ 𝒯, c.Meets X.marks T → b.Meets X.marks T) :
    X.MeetSameFlats 𝒯 (b.openSet.{u} : Set (ULift.{u} (Fin n → ℝ))) c.openSet := by
  classical
  refine fun T hT x hx => ⟨fun ⟨y, hy, e⟩ => ⟨y, h hy, e⟩, fun ⟨y, hy, e⟩ => ?_⟩
  have hy' (d : Fin n) := RnBox.mem_set.1 (RnBox.mem_openSet.1 hy) d
  have hb := hbc T hT fun d hd => ⟨x.down d, mem_marks.2 (hx d hd), e d hd ▸ hy' d⟩
  refine ⟨⟨fun d => if d ∈ T then x.down d else b.center d⟩, RnBox.mem_set.2 fun d => ?_,
    fun d hd => if_pos hd⟩
  by_cases hd : d ∈ T
  · obtain ⟨s, hs, hs'⟩ := hb d hd
    obtain ⟨i, rfl⟩ := mem_marks.1 hs
    obtain ⟨j, hj⟩ := hx d hd
    have hle := le_of_openSet_le h d
    simp only [if_pos hd, ← hj]
    rwa [RnBox.isBasic_iff.1 hc d j i (hj ▸ e d hd ▸ hy' d)
      ⟨hle.1.trans_lt hs'.1, hs'.2.trans_le hle.2⟩]
  · simpa only [if_neg hd] using RnBox.mem_set.1 b.center_mem d

/-- A constructible factorization algebra inverts the inclusion of an open subset in another one, in
one of the copies of `ℝⁿ`, if both can be scaled towards the same point so that the flags of
hyperplanes are preserved. -/
theorem IsConstructible.isInvertibleEdge_of_conicalScaling {r : SegalGamma}
    {C : SymmetricMonoidalInfinityCategory.{u + 1}} (hC : IsGood C.proj)
    {A : nerve (OpenFam (Copies.{u + 1} n r)) ⟶ C.total}
    (hA : X.IsConstructible {T | IsLowerSet T} C A) (i : Fin r)
    {D D' : Opens (ULift.{u + 1} (Fin n → ℝ))} (h : D ≤ D') {p : Fin n → ℝ}
    (c : ConicalScaling X.marks {T | IsLowerSet T} (ULift.up ⁻¹' D) p)
    (c' : ConicalScaling X.marks {T | IsLowerSet T} (ULift.up ⁻¹' D') p) :
    IsInvertibleEdge (Edge.mk' (A.app (op ⦋1⦌)
      (ComposableArrows.mk₁ (OpenFam.single.map (homOfLE ((copies {i}).monotone h)))))) := by
  have honce := X.meetsOnce_of_mem_basicBoxes {T | IsLowerSet T}
  have hD := D.isOpen.preimage continuous_uliftUp
  have hD' := D'.isOpen.preimage continuous_uliftUp
  have h' : ULift.up ⁻¹' (D : Set (ULift.{u + 1} (Fin n → ℝ))) ⊆ ULift.up ⁻¹' D' := fun _ hx => h hx
  exact (isInvertibleEdge_restrict_iff {i} h).1 (isInvertibleEdge_of_isWeakEquivalence_level hC
    X.isBoxBasis_basicBoxes honce (hA.1.comp_mapOpens (isPreimageMap_copies {i}))
    (fun b _ c hc hbc hm => (isInvertibleEdge_restrict_iff {i} hbc).2 (hA.2 {i} _ _ hbc
      (isOpenBox_openSet b) (isOpenBox_openSet c) (meetSameFlats_openSet hc hbc hm)))
        (U := ⟨_, hD⟩) (V := ⟨_, hD'⟩) h'
          (c.isWeakEquivalence_level X.isBoxBasis_basicBoxes honce c' h' hD hD'))

/-- **Constructible factorization algebras in terms of stratified discs.**  A factorization algebra
on some copies of `ℝⁿ` is constructible for the flags of hyperplanes of a stratification if and only
if it sends every inclusion of a stratified disc in one of the same index, in each of the copies, to
an equivalence. -/
theorem isConstructible_iff_isStratifiedDisc {r : SegalGamma}
    {C : SymmetricMonoidalInfinityCategory.{u + 1}} (hC : IsGood C.proj)
    {A : nerve (OpenFam (Copies.{u + 1} n r)) ⟶ C.total} :
    X.IsConstructible {T | IsLowerSet T} C A ↔
      IsFactorizationAlgebra C A ∧ ∀ (i : Fin r) (k : Fin (n + 1))
        (D D' : Opens (ULift.{u + 1} (Fin n → ℝ))) (h : D ≤ D'), X.IsStratifiedDisc k D →
          X.IsStratifiedDisc k D' → IsInvertibleEdge (Edge.mk' (A.app (op ⦋1⦌)
            (ComposableArrows.mk₁ (OpenFam.single.map (homOfLE ((copies {i}).monotone h)))))) := by
  have honce := X.meetsOnce_of_mem_basicBoxes {T | IsLowerSet T}
  constructor
  · refine fun hA => ⟨hA.1, fun i k D D' h hD hD' => ?_⟩
    obtain ⟨e, hD, ht, -, -, he⟩ := hD
    obtain ⟨e', hD', ht', -, -, he'⟩ := hD'
    obtain rfl : D = BoxesIn.liftOpens n ⟨e.source, e.open_source⟩ := Opens.ext hD
    obtain rfl : D' = BoxesIn.liftOpens n ⟨e'.source, e'.open_source⟩ := Opens.ext hD'
    have hm : (fun _ => 1 / 2) ∈ e.target := ht ▸ fun _ _ => by constructor <;> norm_num
    have hp := e.map_target hm
    have hpk := (he _ hp k).2 ⟨le_rfl, fun d _ => by rw [e.right_inv hm]⟩
    exact hA.isInvertibleEdge_of_conicalScaling hC i h (discScaling ht he hp hpk)
      (discScaling ht' he' ((BoxesIn.liftOpens n).le_iff_le.1 h hp) hpk)
  · refine fun ⟨hA, H⟩ => ⟨hA, fun a U W h hU hW hUW => ?_⟩
    obtain ⟨b, rfl⟩ := hU.exists_eq
    obtain ⟨c, rfl⟩ := hW.exists_eq
    have h' : (⟨b.set, b.isOpen_set⟩ : Opens (Fin n → ℝ)) ≤ ⟨c.set, c.isOpen_set⟩ :=
      (BoxesIn.liftOpens n).le_iff_le.1 h
    refine isInvertibleEdge_copies hA h a fun i _ => (isInvertibleEdge_restrict_iff {i} h).1
      (isInvertibleEdge_of_isWeakEquivalence_level hC X.isBoxBasis_basicBoxes honce
        (hA.comp_mapOpens (isPreimageMap_copies {i}))
        (fun b hb c hc hbc hm => (isInvertibleEdge_restrict_iff {i} hbc).2 ?_) h'
        (BoxesInOne.isWeakEquivalence_level_of_le X.isBoxBasis_basicBoxes honce
          (le_of_openSet_le h) fun T hT x hx hxT => ?_))
    · obtain ⟨k, hk⟩ := X.exists_meets_iff_le c
      refine H i k _ _ hbc (isStratifiedDisc_openSet hb fun j => Iff.trans ?_ (hk j))
        (isStratifiedDisc_openSet hc hk)
      exact ⟨fun hj d hd => (hj d hd).imp fun s hs => ⟨hs.1,
        (le_of_openSet_le hbc d).1.trans_lt hs.2.1, hs.2.2.trans_le (le_of_openSet_le hbc d).2⟩,
        hm _ fun d d' hd hd' => lt_of_le_of_lt (Fin.castSucc_le_castSucc_iff.2 hd) hd'⟩
    · obtain ⟨y, hy, e⟩ := (hUW T hT ⟨x⟩ fun d hd => mem_marks.1 (hxT d hd)).2
        ⟨⟨x⟩, hx, fun _ _ => rfl⟩
      exact ⟨y.down, hy, e⟩

end Stratification

end FactorizationHomology
