import Canon.Other.Proofs.Lemmas.Topology.FiniteComplementSimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# A ball without finitely many smaller balls

Space without the centres of the small balls retracts radially onto the closed region, and for a
small positive time into its interior, fixing any given compact set there. So the open region
without finitely many points is simply connected, compact sets of the closed region move into the
open one off any closed set that they miss, and the lower half of the region is simply connected
if all centres have height zero.

## Main definitions

* `Canon.RoundRegion`: the data of the balls.
* `Canon.RoundRegion.closed`, `Canon.RoundRegion.inner`, `Canon.RoundRegion.retract`.

## Main results

* `Canon.RoundRegion.isSimplyConnected_inner_diff`
* `Canon.RoundRegion.exists_push`
* `Canon.RoundRegion.isSimplyConnected_lowerHalf`, `Canon.RoundRegion.isPathConnected_lowerOpenHalf`,
  `Canon.RoundRegion.isPathConnected_lowerHalf`
-/

noncomputable section

open Set Filter Function Metric Topology

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A ball and finitely many smaller balls inside it with disjoint closures. -/
structure RoundRegion where
  /-- The number of small balls. -/
  numHoles : ℕ
  /-- The centre of the large ball. -/
  centre : E3
  /-- The radius of the large ball. -/
  radius : ℝ
  /-- The centres of the small balls. -/
  holeCentre : Fin numHoles → E3
  /-- The radii of the small balls. -/
  holeRadius : Fin numHoles → ℝ
  radius_pos : 0 < radius
  holeRadius_pos : ∀ i, 0 < holeRadius i
  inside : ∀ i, holeRadius i + dist (holeCentre i) centre < radius
  apart : ∀ i j, i ≠ j → holeRadius i + holeRadius j < dist (holeCentre i) (holeCentre j)

namespace RoundRegion

variable (R : RoundRegion)

/-- The closed region. -/
def closed : Set E3 := closedBall R.centre R.radius \ ⋃ i, ball (R.holeCentre i) (R.holeRadius i)

/-- The open region. -/
def inner : Set E3 := ball R.centre R.radius \ ⋃ i, closedBall (R.holeCentre i) (R.holeRadius i)

/-- The points at distance at least `t` from the spheres, inside. -/
private def shrunk (t : ℝ) : Set E3 :=
  {x | dist x R.centre ≤ R.radius - t ∧ ∀ i, R.holeRadius i + t ≤ dist x (R.holeCentre i)}

/-- Space without the centres of the small balls moved radially to the points at distance at
least `t` inside the region, which stay fixed. -/
def retract (t : ℝ) (x : E3) : E3 :=
  x + ((R.radius - t) / max (R.radius - t) ‖x - R.centre‖ - 1) • (x - R.centre) +
    ∑ i, (max 1 ((R.holeRadius i + t) / ‖x - R.holeCentre i‖) - 1) • (x - R.holeCentre i)

lemma isOpen_inner : IsOpen R.inner :=
  isOpen_ball.sdiff (isClosed_iUnion_of_finite fun _ => isClosed_closedBall)

lemma mem_closed {x : E3} : x ∈ R.closed ↔
    dist x R.centre ≤ R.radius ∧ ∀ i, R.holeRadius i ≤ dist x (R.holeCentre i) := by
  simp [closed, mem_closedBall]

lemma mem_inner {x : E3} : x ∈ R.inner ↔
    dist x R.centre < R.radius ∧ ∀ i, R.holeRadius i < dist x (R.holeCentre i) := by
  simp [inner, mem_ball]

lemma inner_subset_closed : R.inner ⊆ R.closed := fun _ h =>
  R.mem_closed.2 ⟨(R.mem_inner.1 h).1.le, fun i => ((R.mem_inner.1 h).2 i).le⟩

lemma isCompact_closed : IsCompact R.closed :=
  (isCompact_closedBall _ _).diff (isOpen_iUnion fun _ => isOpen_ball)

lemma ne_holeCentre {x : E3} (hx : x ∈ R.closed) (i : Fin R.numHoles) : x ≠ R.holeCentre i := by
  rintro rfl
  have := (R.mem_closed.1 hx).2 i
  rw [dist_self] at this
  linarith [R.holeRadius_pos i]

/-- The open region is the interior of the closed one. -/
lemma interior_closed : interior R.closed = R.inner := by
  refine Subset.antisymm (fun x hx => R.mem_inner.2 ⟨?_, fun i => ?_⟩)
    (interior_maximal R.inner_subset_closed R.isOpen_inner)
  · have := interior_mono (sdiff_subset : R.closed ⊆ closedBall R.centre R.radius) hx
    rwa [interior_closedBall _ R.radius_pos.ne'] at this
  · have h : R.closed ⊆ (ball (R.holeCentre i) (R.holeRadius i))ᶜ := fun y hy hb =>
      hy.2 (mem_iUnion.2 ⟨i, hb⟩)
    have := interior_mono h hx
    rw [interior_compl, closure_ball _ (R.holeRadius_pos i).ne'] at this
    exact not_le.1 this

private lemma shrunk_zero : R.shrunk 0 = R.closed := by
  ext x
  simp [shrunk, mem_closed]

private lemma shrunk_subset_inner {t : ℝ} (ht : 0 < t) : R.shrunk t ⊆ R.inner := fun _ h =>
  R.mem_inner.2 ⟨by linarith [h.1], fun i => by linarith [h.2 i]⟩

/-- The margins allow a small positive time. -/
lemma exists_margin : ∃ δ > 0, δ < R.radius ∧
    (∀ i, R.holeRadius i + dist (R.holeCentre i) R.centre + 2 * δ < R.radius) ∧
    ∀ i j, i ≠ j → R.holeRadius i + R.holeRadius j + 2 * δ <
      dist (R.holeCentre i) (R.holeCentre j) := by
  have h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < R.radius ∧
      (∀ i, R.holeRadius i + dist (R.holeCentre i) R.centre + 2 * δ < R.radius) ∧
      ∀ i j, i ≠ j → R.holeRadius i + R.holeRadius j + 2 * δ <
        dist (R.holeCentre i) (R.holeCentre j) := by
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds (Eventually.and
      (Iio_mem_nhds R.radius_pos) (Eventually.and (eventually_all.2 fun i => ?_)
        (eventually_all.2 fun i => eventually_all.2 fun j => ?_)))
    · have hc : Continuous fun δ : ℝ =>
          R.holeRadius i + dist (R.holeCentre i) R.centre + 2 * δ := by fun_prop
      exact (hc.continuousAt (x := 0)).eventually_lt_const (by simpa using R.inside i)
    · by_cases hij : i = j
      · exact .of_forall fun _ h => absurd hij h
      have hc : Continuous fun δ : ℝ => R.holeRadius i + R.holeRadius j + 2 * δ := by fun_prop
      exact ((hc.continuousAt (x := 0)).eventually_lt_const
        (by simpa using R.apart i j hij)).mono fun _ h _ => h
  obtain ⟨δ, ⟨h1, h2, h3⟩, hδ⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨δ, hδ, h1, h2, h3⟩

/-- A margin of the region. -/
def margin : ℝ := R.exists_margin.choose

lemma margin_pos : 0 < R.margin := R.exists_margin.choose_spec.1

private lemma margin_lt : R.margin < R.radius := R.exists_margin.choose_spec.2.1

private lemma inside_margin (i : Fin R.numHoles) :
    R.holeRadius i + dist (R.holeCentre i) R.centre + 2 * R.margin < R.radius :=
  R.exists_margin.choose_spec.2.2.1 i

private lemma apart_margin {i j : Fin R.numHoles} (h : i ≠ j) :
    R.holeRadius i + R.holeRadius j + 2 * R.margin < dist (R.holeCentre i) (R.holeCentre j) :=
  R.exists_margin.choose_spec.2.2.2 i j h

variable {t : ℝ} {x : E3}

private lemma holeTerm_eq_zero {i : Fin R.numHoles} (ht : 0 ≤ t)
    (h : R.holeRadius i + t ≤ dist x (R.holeCentre i)) :
    (max 1 ((R.holeRadius i + t) / ‖x - R.holeCentre i‖) - 1) • (x - R.holeCentre i) = 0 := by
  rw [dist_eq_norm] at h
  rw [max_eq_left ((div_le_one (by linarith [R.holeRadius_pos i])).2 h), sub_self, zero_smul]

private lemma centreTerm_eq_zero (ht : t < R.radius) (h : dist x R.centre ≤ R.radius - t) :
    ((R.radius - t) / max (R.radius - t) ‖x - R.centre‖ - 1) • (x - R.centre) = 0 := by
  rw [dist_eq_norm] at h
  rw [max_eq_left h, div_self (by linarith : R.radius - t ≠ 0), sub_self, zero_smul]

private lemma retract_of_mem (h0 : 0 ≤ t) (ht : t ≤ R.margin) (h : x ∈ R.shrunk t) :
    R.retract t x = x := by
  rw [retract, R.centreTerm_eq_zero (ht.trans_lt R.margin_lt) h.1,
    Finset.sum_eq_zero fun i _ => R.holeTerm_eq_zero h0 (h.2 i)]
  simp

/-- A moved point lies on one of the shrunk spheres. -/
private lemma retract_spec (h0 : 0 ≤ t) (ht : t ≤ R.margin) (hx : ∀ i, x ≠ R.holeCentre i) :
    R.retract t x ∈ R.shrunk t ∧ (R.retract t x = x ∨
      dist (R.retract t x) R.centre = R.radius - t ∨
      ∃ i, dist (R.retract t x) (R.holeCentre i) = R.holeRadius i + t) ∧
      ∃ k : ℝ, 0 < k ∧ ∃ a, (a = R.centre ∨ ∃ i, a = R.holeCentre i) ∧
        R.retract t x = a + k • (x - a) := by
  have htR : 0 < R.radius - t := by linarith [R.margin_lt]
  rcases lt_or_ge (R.radius - t) (dist x R.centre) with hbig | hsmall
  · have hout : ∀ i, R.holeRadius i + t ≤ dist x (R.holeCentre i) := fun i => by
      linarith [dist_triangle x (R.holeCentre i) R.centre, R.inside_margin i]
    set k := (R.radius - t) / ‖x - R.centre‖
    have hv : 0 < ‖x - R.centre‖ := by rw [← dist_eq_norm]; linarith
    have he : R.retract t x = R.centre + k • (x - R.centre) := by
      rw [retract, Finset.sum_eq_zero fun i _ => R.holeTerm_eq_zero h0 (hout i),
        max_eq_right (by rw [← dist_eq_norm]; exact hbig.le), add_zero, sub_smul, one_smul]
      abel
    have hd : dist (R.retract t x) R.centre = R.radius - t := by
      rw [he, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos htR hv), div_mul_cancel₀ _ hv.ne']
    refine ⟨⟨hd.le, fun i => ?_⟩, .inr (.inl hd), k, div_pos htR hv, _, .inl rfl, he⟩
    linarith [dist_triangle (R.retract t x) (R.holeCentre i) R.centre, R.inside_margin i]
  · by_cases hnear : ∃ i, dist x (R.holeCentre i) < R.holeRadius i + t
    · obtain ⟨i, hi⟩ := hnear
      have hout : ∀ j, j ≠ i → R.holeRadius j + t ≤ dist x (R.holeCentre j) := fun j hj => by
        linarith [dist_triangle_left (R.holeCentre i) (R.holeCentre j) x,
          R.apart_margin hj.symm]
      set k := (R.holeRadius i + t) / ‖x - R.holeCentre i‖
      have hv : 0 < ‖x - R.holeCentre i‖ := norm_pos_iff.2 (sub_ne_zero.2 (hx i))
      have hk : 1 ≤ k := (one_le_div hv).2 (by rw [← dist_eq_norm]; exact hi.le)
      have he : R.retract t x = R.holeCentre i + k • (x - R.holeCentre i) := by
        rw [retract, R.centreTerm_eq_zero (ht.trans_lt R.margin_lt) hsmall,
          Finset.sum_eq_single i (fun j _ hj => R.holeTerm_eq_zero h0 (hout j hj)) (by simp),
          max_eq_right hk, add_zero, sub_smul, one_smul]
        abel
      have hd : dist (R.retract t x) (R.holeCentre i) = R.holeRadius i + t := by
        rw [he, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (by linarith), div_mul_cancel₀ _ hv.ne']
      refine ⟨⟨?_, fun j => ?_⟩, .inr (.inr ⟨i, hd⟩), k, by linarith, _, .inr ⟨i, rfl⟩, he⟩
      · linarith [dist_triangle (R.retract t x) (R.holeCentre i) R.centre, R.inside_margin i]
      · rcases eq_or_ne j i with rfl | hj
        · exact hd.ge
        · linarith [dist_triangle_left (R.holeCentre i) (R.holeCentre j) (R.retract t x),
            R.apart_margin hj.symm]
    · simp only [not_exists, not_lt] at hnear
      have h : x ∈ R.shrunk t := ⟨hsmall, hnear⟩
      have he := R.retract_of_mem h0 ht h
      exact ⟨he.symm ▸ h, .inl he, 1, one_pos, R.centre, .inl rfl, by rw [he]; simp⟩

/-- At time zero the retraction is onto the closed region, later into the open one. -/
lemma retract_mem_inner (h0 : 0 < t) (ht : t ≤ R.margin) (hx : ∀ i, x ≠ R.holeCentre i) :
    R.retract t x ∈ R.inner :=
  R.shrunk_subset_inner h0 (R.retract_spec h0.le ht hx).1

lemma retract_zero (hx : x ∈ R.closed) : R.retract 0 x = x :=
  R.retract_of_mem le_rfl R.margin_pos.le (R.shrunk_zero.symm ▸ hx)

lemma continuousOn_retract :
    ContinuousOn (fun p : ℝ × E3 => R.retract p.1 p.2)
      (Icc 0 R.margin ×ˢ {x | ∀ i, x ≠ R.holeCentre i}) := by
  have hn : ∀ p ∈ Icc 0 R.margin ×ˢ {x : E3 | ∀ i, x ≠ R.holeCentre i}, ∀ i,
      ‖(p : ℝ × E3).2 - R.holeCentre i‖ ≠ 0 := fun p hp i =>
    norm_ne_zero_iff.2 (sub_ne_zero.2 (hp.2 i))
  have hpos : ∀ p ∈ Icc 0 R.margin ×ˢ {x : E3 | ∀ i, x ≠ R.holeCentre i},
      max (R.radius - (p : ℝ × E3).1) ‖p.2 - R.centre‖ ≠ 0 := fun p hp =>
    (lt_max_of_lt_left (by linarith [hp.1.2, R.margin_lt])).ne'
  unfold retract
  refine (continuousOn_snd.add (ContinuousOn.smul (ContinuousOn.sub
    (ContinuousOn.div (by fun_prop) (by fun_prop) hpos) continuousOn_const) (by fun_prop))).add
    (continuousOn_finsetSum _ fun i _ => ContinuousOn.smul (ContinuousOn.sub
      ((continuous_const (y := (1 : ℝ))).max continuous_id |>.comp_continuousOn
        (ContinuousOn.div (by fun_prop) (by fun_prop) (fun p hp => hn p hp i)))
      continuousOn_const) (by fun_prop))

private lemma continuousOn_retract_time (h0 : 0 ≤ t) (ht : t ≤ R.margin) :
    ContinuousOn (R.retract t) {x | ∀ i, x ≠ R.holeCentre i} :=
  R.continuousOn_retract.comp (continuousOn_const.prodMk continuousOn_id)
    fun _ hx => ⟨⟨h0, ht⟩, hx⟩

/-- A point fixed at a time is fixed before it. -/
lemma retract_eq_self {u : ℝ} (h0 : 0 ≤ u) (hut : u ≤ t) (ht : t ≤ R.margin)
    (hx : ∀ i, x ≠ R.holeCentre i) (h : R.retract t x = x) : R.retract u x = x := by
  obtain ⟨h1, h2⟩ := (R.retract_spec (h0.trans hut) ht hx).1
  rw [h] at h1 h2
  exact R.retract_of_mem h0 (hut.trans ht) ⟨by linarith, fun i => by linarith [h2 i]⟩

/-- A compact set of the open region is fixed at small times, and nothing else goes to it. -/
lemma exists_fix {A : Set E3} (hA : IsCompact A) (hAi : A ⊆ R.inner) :
    ∃ t, 0 < t ∧ t ≤ R.margin ∧ (∀ x ∈ A, R.retract t x = x) ∧
      ∀ x, (∀ i, x ≠ R.holeCentre i) → R.retract t x ∈ A → R.retract t x = x := by
  have h : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ A,
      dist x R.centre < R.radius - t ∧ ∀ i, R.holeRadius i + t < dist x (R.holeCentre i) := by
    refine hA.eventually_forall_of_forall_eventually fun x hx => ?_
    obtain ⟨h1, h2⟩ := R.mem_inner.1 (hAi hx)
    refine Eventually.and ?_ (eventually_all.2 fun i => ?_)
    · exact (Continuous.continuousAt
        (f := fun p : ℝ × E3 => dist p.2 R.centre) (by fun_prop)).eventually_lt
          (by fun_prop) (by simpa using h1)
    · exact (Continuous.continuousAt
        (f := fun p : ℝ × E3 => R.holeRadius i + p.1) (by fun_prop)).eventually_lt
          (by fun_prop) (by simpa using h2 i)
  obtain ⟨t, hAt, ht, ht'⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (Ioc_mem_nhdsGT R.margin_pos)).exists
  refine ⟨t, ht, ht', fun x hx => R.retract_of_mem ht.le ht'
    ⟨(hAt x hx).1.le, fun i => ((hAt x hx).2 i).le⟩, fun x hx hrA => ?_⟩
  rcases (R.retract_spec ht.le ht' hx).2.1 with h | h | ⟨i, h⟩
  · exact h
  · exact absurd h (hAt _ hrA).1.ne
  · exact absurd h ((hAt _ hrA).2 i).ne'

/-- The open region without finitely many points is simply connected. -/
theorem isSimplyConnected_inner_diff {Z : Set E3} (hZ : Z.Finite) (hZi : Z ⊆ R.inner) :
    IsSimplyConnected (R.inner \ Z) := by
  set C : Set E3 := (Z ∪ range R.holeCentre)ᶜ with hC
  have hCs : IsSimplyConnected C :=
    isSimplyConnected_compl_finite (by simp) (hZ.union (finite_range _))
  have hCc : C ⊆ {x | ∀ i, x ≠ R.holeCentre i} := fun x hx i e =>
    hx (.inr ⟨i, e.symm⟩)
  have hsub : R.inner \ Z ⊆ C := fun x hx h => by
    rcases h with h | ⟨i, rfl⟩
    · exact hx.2 h
    · exact R.ne_holeCentre (R.inner_subset_closed hx.1) i rfl
  have key : ∀ {A : Set E3}, IsCompact A → A ⊆ R.inner \ Z → ∃ g : E3 → E3,
      ContinuousOn g C ∧ (∀ x ∈ A, g x = x) ∧ MapsTo g C (R.inner \ Z) := fun {A} hA hAi => by
    obtain ⟨t, h0, ht, hfix, hback⟩ := R.exists_fix (hA.union hZ.isCompact)
      (union_subset (fun x hx => (hAi hx).1) hZi)
    refine ⟨R.retract t, (R.continuousOn_retract_time h0.le ht).mono hCc,
      fun x hx => hfix x (.inl hx), fun x hx => ⟨R.retract_mem_inner h0 ht (hCc hx), fun h => ?_⟩⟩
    rw [hback x (hCc hx) (.inr h)] at h
    exact hx (.inl h)
  obtain ⟨z, hz⟩ := hCs.nonempty
  obtain ⟨g, -, -, hg⟩ := key isCompact_empty (empty_subset _)
  have hpc : IsPathConnected (R.inner \ Z) := by
    refine isPathConnected_iff.2 ⟨⟨g z, hg hz⟩, fun a ha b hb => ?_⟩
    obtain ⟨P, hP⟩ := hCs.isPathConnected.joinedIn a (hsub ha) b (hsub hb)
    obtain ⟨g, hgc, hgA, hgm⟩ := key (A := {a, b}) (toFinite _).isCompact
      (by rintro x (rfl | rfl) <;> assumption)
    refine ⟨(P.map' (f := g) (hgc.mono (range_subset_iff.2 hP))).cast (hgA a (by simp)).symm
      (hgA b (by simp)).symm, fun s => hgm (hP s)⟩
  refine simply_connected_iff_loops_nullhomotopic.2
    ⟨isPathConnected_iff_pathConnectedSpace.1 hpc, fun x₀ γ => ?_⟩
  let ι : C(↥(R.inner \ Z), ↥C) := ⟨fun x => ⟨x.1, hsub x.2⟩, continuous_subtype_val.subtype_mk _⟩
  have : SimplyConnectedSpace ↥C := hCs.simplyConnectedSpace
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic (γ.map ι.continuous) (Path.refl (ι x₀))
  obtain ⟨g, hgc, hgA, hgm⟩ := key (A := range fun s => (γ s).1)
    (isCompact_range (continuous_subtype_val.comp γ.continuous))
    (range_subset_iff.2 fun s => (γ s).2)
  refine ⟨{ toFun := fun q => ⟨g (H q).1, hgm (H q).2⟩
            continuous_toFun := (hgc.comp_continuous
              (continuous_subtype_val.comp H.continuous) fun q => (H q).2).subtype_mk _
            map_zero_left := fun s => Subtype.ext ?_
            map_one_left := fun s => Subtype.ext ?_
            prop' := fun s x hx => Subtype.ext ?_ }⟩
  · show g (H (0, s)).1 = (γ s).1
    rw [H.apply_zero]
    exact hgA _ ⟨s, rfl⟩
  · show g (H (1, s)).1 = x₀.1
    rw [H.apply_one]
    exact hgA _ ⟨0, by simp; rfl⟩
  · show g (H (s, x)).1 = (γ x).1
    rw [H.eq_fst s hx]
    exact hgA _ ⟨x, rfl⟩

/-- A compact set of the closed region moves into the open region off a closed set it misses. -/
theorem exists_push {A K : Set E3} (hA : IsCompact A) (hAc : A ⊆ R.closed) (hK : IsClosed K)
    (hAK : Disjoint A K) :
    ∃ t, 0 < t ∧ t ≤ R.margin ∧ (∀ s ∈ Icc 0 t, ∀ x ∈ A, R.retract s x ∈ R.closed \ K) ∧
      ∀ x ∈ A, R.retract t x ∈ R.inner := by
  set S : Set (ℝ × E3) := Icc 0 R.margin ×ˢ {x | ∀ i, x ≠ R.holeCentre i}
  have hoff : ∀ x ∈ A, ∀ i, x ≠ R.holeCentre i := fun x hx => R.ne_holeCentre (hAc hx)
  have h : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ A, s ∈ Icc 0 R.margin → R.retract s x ∉ K := by
    refine hA.eventually_forall_of_forall_eventually fun x hx => ?_
    have hc := R.continuousOn_retract ((0 : ℝ), x) ⟨left_mem_Icc.2 R.margin_pos.le, hoff x hx⟩
    have hopen : {y : E3 | ∀ i, y ≠ R.holeCentre i} ∈ 𝓝 x :=
      Filter.eventually_all.2 fun i => isOpen_ne.mem_nhds (hoff x hx i)
    have hne : R.retract 0 x ∉ K := by
      rw [R.retract_zero (hAc hx)]
      exact disjoint_left.1 hAK hx
    filter_upwards [eventually_nhdsWithin_iff.1 (hc.eventually_mem (hK.isOpen_compl.mem_nhds hne)),
      (continuous_snd.continuousAt (x := ((0 : ℝ), x))).preimage_mem_nhds hopen] with p hp hpo hps
    exact hp ⟨hps, hpo⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h
  have hε' : 0 < min (ε / 2) R.margin := lt_min (half_pos hε) R.margin_pos
  refine ⟨min (ε / 2) R.margin, hε', min_le_right _ _, fun s hs x hx => ⟨?_, ?_⟩, fun x hx => ?_⟩
  · have hm : s ≤ R.margin := hs.2.trans (min_le_right _ _)
    obtain ⟨h1, h2⟩ := (R.retract_spec hs.1 hm (hoff x hx)).1
    exact R.mem_closed.2 ⟨by linarith [hs.1], fun i => by linarith [h2 i, hs.1]⟩
  · refine hball ?_ x hx ⟨hs.1, hs.2.trans (min_le_right _ _)⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    linarith [hs.2.trans (min_le_left _ _)]
  · exact R.retract_mem_inner hε' (min_le_right _ _) (hoff x hx)

/-- The lower half of the region is simply connected if all centres have height zero: it is a
retract of the lower half space without the centres, which is star shaped. -/
theorem isSimplyConnected_lowerHalf (h0 : R.centre 2 = 0) (hh : ∀ i, R.holeCentre i 2 = 0) :
    IsSimplyConnected (R.closed ∩ {x | x 2 ≤ 0}) := by
  set L : Set E3 := {x | x 2 ≤ 0 ∧ ∀ i, x ≠ R.holeCentre i}
  set d : E3 := -EuclideanSpace.single (2 : Fin 3) (1 : ℝ) with hd
  have hd2 : d 2 = -1 := by simp [hd]
  have hstar : StarConvex ℝ d L := fun x hx a b ha hb hab ↦ by
    rcases ha.eq_or_lt with rfl | ha
    · rw [zero_add] at hab
      simpa [hab] using hx
    · have hlt : (a • d + b • x) 2 < 0 := by
        show a * d 2 + b * x 2 < 0
        rw [hd2]
        nlinarith [hx.1]
      exact ⟨hlt.le, fun i e ↦ hlt.ne (by rw [e, hh])⟩
  have hdL : d ∈ L := ⟨by rw [hd2]; norm_num, fun i e ↦ by
    have := hh i
    rw [← e, hd2] at this
    norm_num at this⟩
  have := hstar.contractibleSpace ⟨d, hdL⟩
  have hmem : MapsTo (R.retract 0) L (R.closed ∩ {x | x 2 ≤ 0}) := fun x hx ↦ by
    obtain ⟨hm, -, k, hk, a, ha, he⟩ := R.retract_spec le_rfl R.margin_pos.le hx.2
    refine ⟨R.shrunk_zero ▸ hm, ?_⟩
    have ha2 : a 2 = 0 := by rcases ha with rfl | ⟨i, rfl⟩ <;> simp [h0, hh]
    show R.retract 0 x 2 ≤ 0
    rw [he]
    simp [ha2]
    exact mul_nonpos_of_nonneg_of_nonpos hk.le hx.1
  let back : C(↥(R.closed ∩ {x | x 2 ≤ 0}), L) :=
    ⟨fun y ↦ ⟨y, y.2.2, R.ne_holeCentre y.2.1⟩, continuous_subtype_val.subtype_mk _⟩
  let ret : C(L, ↥(R.closed ∩ {x | x 2 ≤ 0})) :=
    ⟨hmem.restrict (R.retract 0) L _, ((R.continuousOn_retract_time le_rfl
      R.margin_pos.le).mono fun x hx ↦ hx.2).mapsToRestrict hmem⟩
  have hid : ContinuousMap.id _ = ret.comp back := ContinuousMap.ext fun y ↦
    Subtype.ext (R.retract_zero y.2.1).symm
  have : ContractibleSpace ↥(R.closed ∩ {x | x 2 ≤ 0}) := by
    rw [contractible_iff_id_nullhomotopic, hid]
    obtain ⟨z, hz⟩ := id_nullhomotopic L
    exact ⟨ret z, ((ContinuousMap.Homotopic.refl ret).comp hz).comp (.refl back)⟩
  show SimplyConnectedSpace ↥(R.closed ∩ {x | x 2 ≤ 0})
  infer_instance

/-- The lower half of the region is path connected if all centres have height zero. -/
theorem isPathConnected_lowerHalf (h0 : R.centre 2 = 0) (hh : ∀ i, R.holeCentre i 2 = 0) :
    IsPathConnected (R.closed ∩ {x | x 2 ≤ 0}) :=
  (R.isSimplyConnected_lowerHalf h0 hh).isPathConnected

/-- The points of the region strictly below height zero are path connected if all centres have
height zero: they are the retraction of an open half space. -/
theorem isPathConnected_lowerOpenHalf (h0 : R.centre 2 = 0) (hh : ∀ i, R.holeCentre i 2 = 0) :
    IsPathConnected (R.closed ∩ {x | x 2 < 0}) := by
  have hne : ∀ x : E3, x 2 < 0 → ∀ i, x ≠ R.holeCentre i := fun x hx i e ↦
    hx.ne (by rw [e, hh])
  have hH : IsPathConnected {x : E3 | x 2 < 0} :=
    (convex_halfSpace_lt (𝕜 := ℝ)
      ((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).toLinearMap.isLinear) 0).isPathConnected
        ⟨-EuclideanSpace.single (2 : Fin 3) (1 : ℝ), by simp⟩
  have he : R.retract 0 '' {x : E3 | x 2 < 0} = R.closed ∩ {x | x 2 < 0} := by
    refine Subset.antisymm (image_subset_iff.2 fun x hx ↦ ?_)
      fun x hx ↦ ⟨x, hx.2, R.retract_zero hx.1⟩
    obtain ⟨hm, -, k, hk, a, ha, he⟩ := R.retract_spec le_rfl R.margin_pos.le (hne x hx)
    refine ⟨R.shrunk_zero ▸ hm, ?_⟩
    have ha2 : a 2 = 0 := by rcases ha with rfl | ⟨i, rfl⟩ <;> simp [h0, hh]
    show R.retract 0 x 2 < 0
    rw [he]
    simp [ha2]
    exact mul_neg_of_pos_of_neg hk hx
  exact he ▸ hH.image' ((R.continuousOn_retract_time le_rfl R.margin_pos.le).mono fun x hx ↦ hne x hx)

end RoundRegion

end Canon

end
