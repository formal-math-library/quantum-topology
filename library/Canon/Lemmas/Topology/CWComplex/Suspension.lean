/-
The reduced suspension of a CW complex is a CW complex.
-/
import Canon.Lemmas.RelativeCohomology.Suspension
import Canon.Lemmas.Topology.CWComplex.WellPointed
import Canon.Topology.CWComplex.Classical.Basic

/-!
# The cell structure of a reduced suspension

Let `X` be a CW complex whose base point is a vertex.  The reduced suspension of `X` is a CW complex
whose base point is a vertex: besides this vertex it has, for every `n`-cell of `X` other than the
base point, an `(n + 1)`-cell, whose characteristic map is the product with the interval followed by
the quotient map.

## Main results

* `PointedTopCat.t2Space_suspension`: the reduced suspension of a Hausdorff space is Hausdorff.
* `Topology.CWComplex.isClosed_of_isClosed_inter_closedCell_prod`: the product of a CW complex and
  a locally compact space has the weak topology of the products of the closed cells with the space.
* `PointedTopCat.exists_cwSpace_suspension`: **suspensions of CW complexes are CW complexes.**
* `PointedTopCat.exists_cwSpace_suspension_of_skeleton_eq`: a suspension begins with its cells one
  dimension later.
-/

open Filter Metric Set unitInterval Topology

universe u

namespace PointedTopCat

/-- The reduced suspension of a Hausdorff space is a Hausdorff space. -/
theorem t2Space_suspension (X : PointedTopCat.{u}) [T2Space X.right] :
    T2Space (suspension.obj X).right := by
  have hopen : ∀ O : Set (X.right × I), IsOpen O →
      (∀ p ∈ O, ∀ q, SuspensionCollapsed X.pt p → SuspensionCollapsed X.pt q → q ∈ O) →
      IsOpen ((fun p => Quot.mk _ p : X.right × I → (suspension.obj X).right) '' O) := by
    intro O hO h
    refine isQuotientMap_quot_mk.isOpen_preimage.1 ?_
    convert hO using 1
    refine subset_antisymm ?_ (subset_preimage_image _ _)
    rintro q ⟨p, hp, hpq⟩
    rcases (suspension_mk_eq_mk_iff X p q).1 hpq with rfl | h'
    exacts [hp, h p hp q h'.1 h'.2]
  have key : ∀ z : (suspension.obj X).right, z ≠ (suspension.obj X).pt →
      Disjoint (𝓝 z) (𝓝 (suspension.obj X).pt) := by
    intro z hz
    obtain ⟨⟨x, t⟩, rfl⟩ := Quot.exists_rep z
    have hxt := mt (suspension_mk_eq_pt_iff X _).2 hz
    simp only [SuspensionCollapsed, not_or] at hxt
    obtain ⟨U, V, hU, hV, hxU, hxV, hUV⟩ := t2_separation hxt.1
    obtain ⟨J, K, hJ, hK, htJ, hK01, hJK⟩ := SeparatedNhds.of_singleton_finset
      (s := {0, 1}) (x := t) (by simpa using hxt.2)
    have hc : ∀ p, SuspensionCollapsed X.pt p → p ∈ V ×ˢ (univ : Set I) ∪ univ ×ˢ K := by
      rintro p (h | h | h)
      exacts [Or.inl ⟨h ▸ hxV, trivial⟩, Or.inr ⟨trivial, hK01 (by simp [h])⟩,
        Or.inr ⟨trivial, hK01 (by simp [h])⟩]
    have hd : ∀ p ∈ U ×ˢ J, p ∉ V ×ˢ (univ : Set I) ∪ univ ×ˢ K := fun p hp => by
      rintro (h | h)
      exacts [disjoint_left.1 hUV hp.1 h.1, disjoint_left.1 hJK hp.2 h.2]
    refine disjoint_of_disjoint_of_mem (disjoint_left.2 ?_)
      ((hopen (U ×ˢ J) (hU.prod hJ) fun p hp q hpc _ => absurd (hc p hpc) (hd p hp)).mem_nhds
        ⟨(x, t), ⟨hxU, htJ rfl⟩, rfl⟩)
      ((hopen _ ((hV.prod isOpen_univ).union (isOpen_univ.prod hK)) fun _ _ q _ => hc q).mem_nhds
        ⟨(X.pt, 0), Or.inl ⟨hxV, trivial⟩, rfl⟩)
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
    rcases (suspension_mk_eq_mk_iff X q p).1 hqp with rfl | h
    exacts [hd _ hp hq, hd _ hp (hc _ h.2)]
  refine t2Space_iff_disjoint_nhds.2 fun z w hzw => ?_
  by_cases hz : z = (suspension.obj X).pt
  · exact hz ▸ (key w (hz ▸ hzw.symm)).symm
  by_cases hw : w = (suspension.obj X).pt
  · exact hw ▸ key z hz
  have e := (AlgebraicTopology.isHomeomorph_restrictPreimage_suspension X
    isClosed_singleton).homeomorph
  have := e.t2Space
  have ho := (isClosed_singleton_suspension_pt X isClosed_singleton).isOpen_compl
  have h1 : Disjoint (𝓝 (⟨z, hz⟩ : ({(suspension.obj X).pt}ᶜ : Set _))) (𝓝 ⟨w, hw⟩) :=
    disjoint_nhds_nhds.2 fun h => hzw (congrArg Subtype.val h)
  rw [← disjoint_map Subtype.val_injective] at h1
  rwa [ho.isOpenEmbedding_subtypeVal.map_nhds_eq, ho.isOpenEmbedding_subtypeVal.map_nhds_eq] at h1

end PointedTopCat

/-- **The weak topology of a product.**  The product of a CW complex with a locally compact space
has the weak topology of the products of the closed cells with this space. -/
theorem Topology.CWComplex.isClosed_of_isClosed_inter_closedCell_prod {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [LocallyCompactSpace Y]
    [CWComplex (univ : Set X)] {B : Set (X × Y)}
    (hB : ∀ n (i : RelCWComplex.cell (univ : Set X) n),
      IsClosed (B ∩ RelCWComplex.closedCell n i ×ˢ univ)) : IsClosed B := by
  let q : (Σ c : Σ n, RelCWComplex.cell (univ : Set X) n, RelCWComplex.closedCell c.1 c.2) → X :=
    fun z => z.2
  have hqc : Continuous q := continuous_sigma fun c => continuous_subtype_val
  have hq : IsQuotientMap q := by
    refine isQuotientMap_iff_isClosed.2 ⟨fun x => ?_, fun s => ⟨fun hs => hs.preimage hqc,
      fun hs => (CWComplex.closed (univ : Set X) s (subset_univ s)).2 fun n i => ?_⟩⟩
    · obtain ⟨n, i, hx⟩ := CWComplex.exists_mem_openCell x
      exact ⟨⟨⟨n, i⟩, x, RelCWComplex.openCell_subset_closedCell n i hx⟩, rfl⟩
    · have h := (RelCWComplex.isClosed_closedCell (i := i)).isClosedMap_subtype_val _
        (isClosed_sigma_iff.1 hs ⟨n, i⟩)
      rw [inter_comm, ← Subtype.image_preimage_coe]
      exact h
  rw [← isOpen_compl_iff, isOpen_iff_continuous_mem]
  refine hq.continuous_lift_prod_left
    ((isOpen_iff_continuous_mem (s := Prod.map q id ⁻¹' Bᶜ)).1 ?_)
  rw [← Homeomorph.sigmaProdDistrib.symm.isOpen_preimage, isOpen_sigma_iff]
  rintro ⟨n, i⟩
  have h : Continuous fun p : RelCWComplex.closedCell n i × Y => ((p.1 : X), p.2) := by fun_prop
  convert ((hB n i).preimage h).isOpen_compl using 1
  ext p
  exact not_congr (and_iff_left ⟨p.1.2, trivial⟩).symm

namespace PointedTopCat

variable (X : PointedTopCat.{u})

/-- A representative in the cylinder of a point of the suspension. -/
private noncomputable def rep (z : (suspension.obj X).right) : X.right × I :=
  (Quot.exists_rep z).choose

private theorem mk_rep (z : (suspension.obj X).right) : Quot.mk _ (rep X z) = z :=
  (Quot.exists_rep z).choose_spec

private theorem rep_mk {p : X.right × I} (hp : ¬ SuspensionCollapsed X.pt p) :
    rep X (Quot.mk _ p) = p :=
  ((suspension_mk_eq_mk_iff X _ _).1 (mk_rep X (Quot.mk _ p))).resolve_right fun h => hp h.2

private theorem continuousOn_rep (hX : IsClosed {X.pt}) :
    ContinuousOn (rep X) {(suspension.obj X).pt}ᶜ := by
  let e := (AlgebraicTopology.isHomeomorph_restrictPreimage_suspension X hX).homeomorph
  refine continuousOn_iff_continuous_domRestrict.2 ?_
  convert continuous_subtype_val.comp e.symm.continuous using 1
  ext1 z
  obtain ⟨p, rfl⟩ := e.surjective z
  rw [Function.comp_apply, e.symm_apply_apply]
  exact rep_mk X fun h => p.2 ((suspension_mk_eq_pt_iff X p).2 h)

/-- The height in the cylinder of a coordinate in `[-1, 1]`. -/
private noncomputable def height (s : ℝ) : I :=
  projIcc 0 1 zero_le_one ((s + 1) / 2)

private theorem coe_height {s : ℝ} (hs : |s| ≤ 1) : (height s : ℝ) = (s + 1) / 2 := by
  rw [height, projIcc_of_mem _ ⟨by linarith [(abs_le.1 hs).1], by linarith [(abs_le.1 hs).2]⟩]

private theorem height_two_mul_sub_one (t : I) : height (2 * t - 1) = t := by
  rw [height, show (2 * (t : ℝ) - 1 + 1) / 2 = t by ring, projIcc_val]

private theorem mem_ball_iff {n : ℕ} {v : Fin (n + 1) → ℝ} :
    v ∈ ball (0 : Fin (n + 1) → ℝ) 1 ↔ |v 0| < 1 ∧ Fin.tail v ∈ ball (0 : Fin n → ℝ) 1 := by
  simp only [mem_ball_zero_iff, pi_norm_lt_iff one_pos, Fin.forall_fin_succ, Fin.tail,
    Real.norm_eq_abs]

private theorem mem_closedBall_iff {n : ℕ} {v : Fin (n + 1) → ℝ} :
    v ∈ closedBall (0 : Fin (n + 1) → ℝ) 1 ↔
      |v 0| ≤ 1 ∧ Fin.tail v ∈ closedBall (0 : Fin n → ℝ) 1 := by
  simp only [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one, Fin.forall_fin_succ,
    Fin.tail, Real.norm_eq_abs]

variable [CWComplex (univ : Set X.right)]

open RelCWComplex

private theorem not_collapsed {n : ℕ} {i : cell (univ : Set X.right) n} (hi : X.pt ∉ openCell n i)
    {v : Fin (n + 1) → ℝ} (hv : v ∈ ball (0 : Fin (n + 1) → ℝ) 1) :
    ¬ SuspensionCollapsed X.pt (map n i (Fin.tail v), height (v 0)) := by
  obtain ⟨h0, h1⟩ := mem_ball_iff.1 hv
  have h2 := coe_height h0.le
  rw [abs_lt] at h0
  rintro (h | h | h)
  · exact hi (h ▸ mem_image_of_mem _ h1)
  · rw [show height (v 0) = 0 from h] at h2
    norm_num at h2
    linarith
  · rw [show height (v 0) = 1 from h] at h2
    norm_num at h2
    linarith

/-- The characteristic map of the suspension of a cell off the base point. -/
private noncomputable def cellSuspension {n : ℕ} (i : cell (univ : Set X.right) n)
    (hi : X.pt ∉ openCell n i) : PartialEquiv (Fin (n + 1) → ℝ) (suspension.obj X).right where
  toFun v := Quot.mk _ (map n i (Fin.tail v), height (v 0))
  invFun z := Fin.cons (2 * ((rep X z).2 : ℝ) - 1) ((map n i).symm (rep X z).1)
  source := ball 0 1
  target := {z | z ≠ (suspension.obj X).pt ∧ (rep X z).1 ∈ openCell n i}
  map_source' v hv := by
    have h := not_collapsed X hi hv
    refine ⟨fun h' => h ((suspension_mk_eq_pt_iff X _).1 h'), ?_⟩
    rw [rep_mk X h]
    exact mem_image_of_mem _ (mem_ball_iff.1 hv).2
  map_target' z hz := by
    have h := mt (suspension_mk_eq_pt_iff X (rep X z)).2 ((mk_rep X z).symm ▸ hz.1)
    simp only [SuspensionCollapsed, not_or] at h
    have h0 : (0 : ℝ) < (rep X z).2 := unitInterval.pos_iff_ne_zero.2 h.2.1
    have h1 : ((rep X z).2 : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.2 h.2.2
    refine mem_ball_iff.2 ⟨?_, ?_⟩
    · rw [Fin.cons_zero, abs_lt]
      constructor <;> linarith
    · rw [Fin.tail_cons]
      exact (CWComplex.symm_mem_ball hz.2).1
  left_inv' v hv := by
    have hv' := mem_ball_iff.1 hv
    rw [rep_mk X (not_collapsed X hi hv), coe_height hv'.1.le,
      CWComplex.symm_map i hv'.2, mul_div_cancel₀ _ two_ne_zero, add_sub_cancel_right,
      Fin.cons_self_tail]
  right_inv' z hz := by
    rw [Fin.cons_zero, Fin.tail_cons, height_two_mul_sub_one,
      (CWComplex.symm_mem_ball hz.2).2]
    exact mk_rep X z

private theorem of_mem_image_ball {n : ℕ} {i : cell (univ : Set X.right) n}
    {hi : X.pt ∉ openCell n i} {z : (suspension.obj X).right}
    (hz : z ∈ cellSuspension X i hi '' ball 0 1) :
    z ≠ (suspension.obj X).pt ∧ (rep X z).1 ∈ openCell n i :=
  (cellSuspension X i hi).image_source_eq_target.le hz

/-- The closed cells of the suspension contain the points over the closed cells. -/
private theorem mk_mem_image_closedBall {n : ℕ} (i : cell (univ : Set X.right) n)
    (hi : X.pt ∉ openCell n i) {x : X.right} (hx : x ∈ closedCell n i) (t : I) :
    Quot.mk _ (x, t) ∈ cellSuspension X i hi '' closedBall 0 1 := by
  obtain ⟨v, hv, rfl⟩ := hx
  refine ⟨Fin.cons (2 * (t : ℝ) - 1) v, mem_closedBall_iff.2 ⟨?_, by rwa [Fin.tail_cons]⟩, ?_⟩
  · rw [Fin.cons_zero, abs_le]
    constructor <;> linarith [t.2.1, t.2.2]
  · exact congrArg (Quot.mk _) (Prod.ext (congrArg (map n i) (Fin.tail_cons _ _))
      (height_two_mul_sub_one t))

/-- The cell structure of the suspension. -/
@[instance_reducible]
private noncomputable def cwSuspension [T2Space X.right]
    (hX : ∀ n (i : cell (univ : Set X.right) n), X.pt ∈ openCell n i → closedCell n i = {X.pt}) :
    CWComplex (univ : Set (suspension.obj X).right) where
  cell
    | 0 => PUnit
    | n + 1 => {i : cell (univ : Set X.right) n // X.pt ∉ openCell n i}
  map
    | 0, _ => PartialEquiv.single ![] (suspension.obj X).pt
    | _ + 1, i => cellSuspension X i.1 i.2
  source_eq
    | 0, _ => by simp [ball, Matrix.empty_eq, eq_univ_iff_forall]
    | _ + 1, _ => rfl
  continuousOn
    | 0, _ => continuousOn_const
    | n + 1, i => by
      refine continuous_quot_mk.comp_continuousOn (ContinuousOn.prodMk
        ((RelCWComplex.continuousOn n i.1).comp (Continuous.continuousOn ?_) fun v hv =>
          (mem_closedBall_iff.1 hv).2) (Continuous.continuousOn ?_))
      · exact continuous_pi fun j => continuous_apply j.succ
      · exact continuous_projIcc.comp (by fun_prop)
  continuousOn_symm
    | 0, _ => continuousOn_const
    | n + 1, i => by
      have h := (continuousOn_rep X isClosed_singleton).mono
        (show (cellSuspension X i.1 i.2).target ⊆ _ from fun z hz => hz.1)
      refine ContinuousOn.finCons (by fun_prop) ?_
      refine (RelCWComplex.continuousOn_symm n i.1).comp h.fst fun z hz => ?_
      rw [← (map n i.1).image_source_eq_target, source_eq]
      exact hz.2
  pairwiseDisjoint' := by
    rintro ⟨_ | n, i⟩ - ⟨_ | m, j⟩ - hij
    · exact absurd rfl hij
    · refine disjoint_left.2 ?_
      rintro _ ⟨v, -, rfl⟩ h
      exact (of_mem_image_ball X h).1 rfl
    · refine disjoint_left.2 ?_
      rintro _ h ⟨v, -, rfl⟩
      exact (of_mem_image_ball X h).1 rfl
    · refine disjoint_left.2 fun z h h' => hij ?_
      have h1 := (of_mem_image_ball X h).2
      have h2 := (of_mem_image_ball X h').2
      obtain ⟨i, hi⟩ := i
      obtain ⟨j, hj⟩ := j
      obtain rfl := CWComplex.dim_eq_of_mem h1 h2
      obtain rfl := CWComplex.cell_eq_of_mem h1 h2
      rfl
  mapsTo' n i := by
    classical
    obtain _ | n := n
    · exact ⟨fun _ => ∅, by simp [Matrix.zero_empty, sphere_eq_empty_of_subsingleton]⟩
    obtain ⟨J, hJ⟩ := CWComplex.mapsTo n i.1
    refine ⟨fun m => match m with
      | 0 => {PUnit.unit}
      | m + 1 => (J m).subtype _, fun v hv => ?_⟩
    simp only [mem_iUnion]
    by_cases hc : SuspensionCollapsed X.pt (map n i.1 (Fin.tail v), height (v 0))
    · exact ⟨0, n.succ_pos, PUnit.unit, Finset.mem_singleton_self _, ![],
        by simp [Matrix.zero_empty], ((suspension_mk_eq_pt_iff X _).2 hc).symm⟩
    have h1 := mem_closedBall_iff.1 (sphere_subset_closedBall hv)
    have h2 : Fin.tail v ∈ sphere (0 : Fin n → ℝ) 1 := by
      refine (mem_closedBall.1 h1.2).eq_of_not_lt fun h2 => hc (Or.inr ?_)
      have h3 : |v 0| = 1 := h1.1.eq_of_not_lt fun h3 =>
        (mem_sphere.1 hv).not_lt (mem_ball_iff.2 ⟨h3, h2⟩)
      rcases eq_or_eq_neg_of_abs_eq h3 with h | h
      · exact Or.inr (Subtype.ext (by rw [coe_height h1.1, h]; norm_num))
      · exact Or.inl (Subtype.ext (by rw [coe_height h1.1, h]; norm_num))
    obtain ⟨m, hm, j, hj, hx⟩ := by simpa only [mem_iUnion] using hJ h2
    have hpt : X.pt ∉ openCell m j := fun h => hc (Or.inl ((hX m j h).le hx))
    exact ⟨m + 1, Nat.succ_lt_succ hm, ⟨j, hpt⟩, Finset.mem_subtype.2 hj,
      mk_mem_image_closedBall X j hpt hx _⟩
  closed' A _ hA := by
    refine isQuotientMap_quot_mk.isClosed_preimage.1
      (CWComplex.isClosed_of_isClosed_inter_closedCell_prod fun n i => ?_)
    by_cases hi : X.pt ∈ openCell n i
    · rw [hX n i hi]
      by_cases hpt : (suspension.obj X).pt ∈ A
      · convert (isClosed_singleton (x := X.pt)).prod (isClosed_univ (X := I)) using 1
        refine inter_eq_right.2 fun p hp => ?_
        exact mem_preimage.2 (mem_of_eq_of_mem ((suspension_mk_eq_pt_iff X p).2 (Or.inl hp.1)) hpt)
      · convert isClosed_empty
        refine disjoint_iff_inter_eq_empty.1 (disjoint_left.2 fun p hp hp' => hpt ?_)
        exact mem_of_eq_of_mem ((suspension_mk_eq_pt_iff X p).2 (Or.inl hp'.1)).symm hp
    · have h1 := ((hA (n + 1) ⟨i, hi⟩).preimage continuous_quot_mk).inter
        ((isClosed_closedCell (i := i)).prod (isClosed_univ (X := I)))
      convert h1 using 1
      ext p
      exact ⟨fun h => ⟨⟨h.1, mk_mem_image_closedBall X i hi h.2.1 p.2⟩, h.2⟩,
        fun h => ⟨h.1.1, h.2⟩⟩
  union' := by
    refine eq_univ_of_forall fun z => ?_
    obtain ⟨⟨x, t⟩, rfl⟩ := Quot.exists_rep z
    obtain ⟨n, i, hx⟩ := CWComplex.exists_mem_openCell x
    by_cases hi : X.pt ∈ openCell n i
    · exact mem_iUnion₂.2 ⟨0, PUnit.unit, ![], by simp [Matrix.zero_empty],
        ((suspension_mk_eq_pt_iff X _).2
          (Or.inl ((hX n i hi).le (openCell_subset_closedCell n i hx)))).symm⟩
    · exact mem_iUnion₂.2 ⟨n + 1, ⟨i, hi⟩,
        mk_mem_image_closedBall X i hi (openCell_subset_closedCell n i hx) t⟩

/-- **Suspensions of CW complexes are CW complexes.**  If the base point of a CW complex is a
vertex, then the reduced suspension is a CW complex whose base point is a vertex. -/
theorem exists_cwSpace_suspension {X : PointedTopCat.{u}} [CWSpace X.right]
    (hX : X.pt ∈ (skeleton (univ : Set X.right) 0 : Set X.right)) :
    ∃ _ : CWSpace (suspension.obj X).right, (suspension.obj X).pt ∈
      (skeleton (univ : Set (suspension.obj X).right) 0 : Set (suspension.obj X).right) := by
  rw [← CWComplex.iUnion_openCell_eq_skeleton] at hX
  obtain ⟨m, hm, j, hj⟩ := by simpa only [mem_iUnion] using hX
  obtain rfl : m = 0 := by simpa using hm
  let := cwSuspension X fun n i hi => by
    obtain rfl := CWComplex.dim_eq_of_mem hi hj
    rw [openCell_zero_eq_singleton] at hi
    rw [closedCell_zero_eq_singleton, hi]
  have := t2Space_suspension X
  refine ⟨{}, ?_⟩
  exact closedCell_subset_skeleton (C := (univ : Set (suspension.obj X).right)) 0 PUnit.unit
    ⟨![], by simp [Matrix.zero_empty], rfl⟩

/-- If the `k`-skeleton of a CW complex is the base point alone, then the reduced suspension is a CW
complex whose `(k + 1)`-skeleton is the base point alone. -/
theorem exists_cwSpace_suspension_of_skeleton_eq {X : PointedTopCat.{u}} [CWSpace X.right] {k : ℕ}
    (hX : (skeleton (univ : Set X.right) (k : ℕ∞) : Set X.right) = {X.pt}) :
    ∃ _ : CWSpace (suspension.obj X).right,
      (skeleton (univ : Set (suspension.obj X).right) ((k + 1 : ℕ) : ℕ∞) :
        Set (suspension.obj X).right) = {(suspension.obj X).pt} := by
  have hcell : ∀ n (i : cell (univ : Set X.right) n), n ≤ k → closedCell n i = {X.pt} :=
    fun n i hn => (Set.Nonempty.subset_singleton_iff
      ⟨_, openCell_subset_closedCell n i (mem_image_of_mem _ (mem_ball_self one_pos))⟩).1
      (hX ▸ (closedCell_subset_skeleton n i).trans (skeleton_mono (by exact_mod_cast hn)))
  have hpt : X.pt ∈ (skeleton (univ : Set X.right) (k : ℕ∞) : Set X.right) := hX ▸ rfl
  rw [← CWComplex.iUnion_openCell_eq_skeleton] at hpt
  obtain ⟨m, hm, j, hj⟩ := by simpa only [mem_iUnion] using hpt
  let := cwSuspension X fun n i hi => by
    obtain rfl := CWComplex.dim_eq_of_mem hi hj
    exact hcell n i (by exact_mod_cast Order.le_of_lt_add_one hm)
  have := t2Space_suspension X
  refine ⟨{}, subset_antisymm ?_ ?_⟩
  · rw [← CWComplex.iUnion_openCell_eq_skeleton]
    simp only [iUnion_subset_iff]
    rintro (_ | n) hn ⟨i, hi⟩
    · rw [openCell_zero_eq_singleton]
      rfl
    · have hn' : n ≤ k := by
        have h : n + 1 < k + 1 + 1 := by exact_mod_cast hn
        omega
      have hx : map n i 0 ∈ openCell n i := mem_image_of_mem _ (mem_ball_self one_pos)
      exact absurd (mem_of_eq_of_mem
        ((hcell n i hn').le (openCell_subset_closedCell n i hx)).symm hx) hi
  · rintro _ rfl
    exact skeleton_mono zero_le (closedCell_subset_skeleton
      (C := (univ : Set (suspension.obj X).right)) 0 PUnit.unit
      ⟨![], by simp [Matrix.zero_empty], rfl⟩)

end PointedTopCat
