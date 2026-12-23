/-
The core, the bands and the discs of the band model of a non-orientable surface.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.CrosscapCover
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Contractible

/-!
# The core, the bands and the discs

The core is pushed outwards to the rim and then along the rim to the vertex, so it is
contractible.  The bands are continuous and the discs are open embeddings with disjoint closed
unit discs.

## Main statements

* `NormalSurfaces.SeifertClass.Crosscap.isSimplyConnected_core`.
* `NormalSurfaces.SeifertClass.Crosscap.continuous_bandFun`.
* `NormalSurfaces.SeifertClass.Crosscap.isOpenEmbedding_holeDisc`.
* `NormalSurfaces.SeifertClass.Crosscap.disjoint_holeDisc`.

This file contains lemmas and auxiliary definitions only.
-/

open Real Set Metric Function Topology unitInterval

noncomputable section

namespace NormalSurfaces.SeifertClass.Crosscap

variable {g m : ℕ}

/-- A continuous function that is the nearest integer near every vertex. -/
def nearestVertex (g : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (2 * g), max 0 (min 1 (2 * (t - (i : ℝ) - 1 / 4)))

/-- The function is continuous. -/
theorem continuous_nearestVertex (g : ℕ) : Continuous (nearestVertex g) := by
  unfold nearestVertex
  fun_prop

/-- Near a vertex the function takes its number. -/
theorem nearestVertex_eq {t : ℝ} {v : ℕ} (hv : v ≤ 2 * g) (h : |t - (v : ℝ)| ≤ 1 / 4) :
    nearestVertex g t = v := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have key : ∀ i ∈ Finset.range (2 * g),
      max (0 : ℝ) (min 1 (2 * (t - (i : ℝ) - 1 / 4))) = if i < v then 1 else 0 := fun i _ => by
    split_ifs with hi
    · have : (i : ℝ) + 1 ≤ v := by exact_mod_cast hi
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    · have : (v : ℝ) ≤ i := by exact_mod_cast not_lt.1 hi
      exact max_eq_left ((min_le_right _ _).trans (by linarith))
  rw [nearestVertex, Finset.sum_congr rfl key, Finset.sum_boole]
  congr 1
  rw [show (Finset.range (2 * g)).filter (fun i => i < v) = Finset.range v by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega, Finset.card_range]

/-- The push of the core to the vertex, in coordinates. -/
def corePush (g : ℕ) (s : I) (p : ℝ × ℝ) : ℝ × ℝ :=
  (min 1 (p.1 + 2 * (s : ℝ)),
    nearestVertex g p.2 + (p.2 - nearestVertex g p.2) * min 1 (2 - 2 * (s : ℝ)))

/-- The push is continuous. -/
theorem continuous_corePush (g : ℕ) : Continuous fun z : I × (ℝ × ℝ) => corePush g z.1 z.2 := by
  have := continuous_nearestVertex g
  unfold corePush
  fun_prop

/-- The push keeps the core. -/
theorem corePush_mem (s : I) {p : ℝ × ℝ} (hp : p ∈ coreParams g m) :
    corePush g s p ∈ coreParams g m := by
  obtain ⟨r, t⟩ := p
  obtain ⟨⟨hr, ht⟩, ⟨v, hv⟩, hk⟩ := hp
  simp only at hr ht hv hk
  have h0 := s.2.1
  have h1 := s.2.2
  have hvle : (v : ℕ) ≤ 2 * g := Nat.le_of_lt_succ v.isLt
  have hv2 : ((v : ℕ) : ℝ) ≤ 2 * g := by exact_mod_cast hvle
  have hv0 : (0 : ℝ) ≤ (v : ℕ) := Nat.cast_nonneg _
  have hμ : 0 ≤ min (1 : ℝ) (2 - 2 * (s : ℝ)) := le_min zero_le_one (by linarith)
  have hμ1 : min (1 : ℝ) (2 - 2 * (s : ℝ)) ≤ 1 := min_le_left _ _
  have hN := nearestVertex_eq hvle hv
  simp only [corePush, hN]
  set μ := min (1 : ℝ) (2 - 2 * (s : ℝ)) with hμdef
  refine ⟨⟨⟨le_min (by norm_num) (by linarith [hr.1]), min_le_left _ _⟩, ?_, ?_⟩,
    ⟨v, ?_⟩, fun k => ?_⟩
  · rw [show ((v : ℕ) : ℝ) + (t - (v : ℕ)) * μ = μ * t + (1 - μ) * (v : ℕ) by ring]
    exact add_nonneg (mul_nonneg hμ ht.1) (mul_nonneg (by linarith) hv0)
  · rw [show ((v : ℕ) : ℝ) + (t - (v : ℕ)) * μ = μ * t + (1 - μ) * (v : ℕ) by ring]
    nlinarith [ht.2]
  · simp only [add_sub_cancel_left, abs_mul, abs_of_nonneg hμ]
    exact (mul_le_of_le_one_right (abs_nonneg _) hμ1).trans hv
  · by_cases hr1 : r + 2 * (s : ℝ) < 1
    · have hμeq : μ = 1 := min_eq_left (by linarith [hr.1])
      simp only [hμeq, mul_one, add_sub_cancel]
      rw [min_eq_right hr1.le]
      exact (hk k).imp_right fun h => h.trans (by linarith)
    · refine Or.inr ?_
      rw [min_eq_left (not_lt.1 hr1)]
      obtain ⟨hρ, hρ'⟩ := holeRadius_bounds m
      linarith [(chordHalf_bounds hρ.le ((v : ℕ) + (t - (v : ℕ)) * μ - holeCentre m k)).2]

/-- At the start the push does nothing. -/
theorem corePush_zero {p : ℝ × ℝ} (hp : p.1 ≤ 1) : corePush g 0 p = p := by
  simp [corePush, hp]

variable {B : Type*} {f : closedBall (0 : ℂ) 1 → B} (hg : 0 < g)
  (hfib : ∀ z w, f z = f w ↔ Relation.EqvGen (Surface.CrosscapRel g) z w)

include hg hfib

/-- At the end the push gives the vertex. -/
theorem apply_corePush_one {p : ℝ × ℝ} (hp : p ∈ coreParams g m) :
    f (point g (corePush g 1 p).1 (corePush g 1 p).2) = f (point g 1 0) := by
  obtain ⟨⟨hr, -⟩, ⟨v, hv⟩, -⟩ := hp
  have hN := nearestVertex_eq (Nat.le_of_lt_succ v.isLt) hv
  simp only [corePush, hN, Icc.coe_one]
  rw [min_eq_left (by linarith [hr.1]), show min (1 : ℝ) (2 - 2 * 1) = 0 by norm_num, mul_zero,
    add_zero, hfib, eqvGen_crosscapRel_iff hg]
  exact Or.inr (Or.inl ⟨(isVertex_point hg ⟨one_pos, le_rfl⟩).2 ⟨rfl, (v : ℕ), by simp⟩,
    (isVertex_point hg ⟨one_pos, le_rfl⟩).2 ⟨rfl, 0, by simp⟩⟩)

omit hg hfib in
/-- An integral parameter near a vertex is that vertex. -/
theorem eq_vertex_of_int {t : ℝ} {v : ℕ} {n : ℤ} (e : t = n) (hv : |t - (v : ℝ)| ≤ 1 / 4) :
    t = v := by
  have h2 : |((n - (v : ℕ) : ℤ) : ℝ)| < 1 := by
    push_cast
    rw [← e]
    linarith
  have h3 : n - (v : ℕ) = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
  rw [e, show n = ((v : ℕ) : ℤ) by omega]
  simp

omit hg hfib in
/-- A parameter on a side near a vertex is near an end of that side. -/
theorem vertex_of_side {j : Fin g} {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) {a : Fin 2} {v : ℕ}
    (hv : |2 * ((j : ℕ) : ℝ) + (a : ℕ) + u - (v : ℝ)| ≤ 1 / 4) :
    (u ≤ 1 / 4 ∧ (v : ℝ) = 2 * (j : ℕ) + (a : ℕ)) ∨
      (3 / 4 ≤ u ∧ (v : ℝ) = 2 * (j : ℕ) + (a : ℕ) + 1) := by
  obtain ⟨h2, h3⟩ := abs_le.1 hv
  rcases le_or_gt v (2 * (j : ℕ) + (a : ℕ)) with hle | hlt
  · have h4 : (v : ℝ) ≤ 2 * (j : ℕ) + (a : ℕ) := by exact_mod_cast hle
    have hge : 2 * (j : ℕ) + (a : ℕ) < v + 1 := by
      have : 2 * ((j : ℕ) : ℝ) + (a : ℕ) < (v : ℝ) + 1 := by linarith [hu.1]
      exact_mod_cast this
    exact Or.inl ⟨by linarith, by rw [show v = 2 * (j : ℕ) + (a : ℕ) by omega]; simp⟩
  · have h4 : 2 * ((j : ℕ) : ℝ) + (a : ℕ) + 1 ≤ v := by exact_mod_cast hlt
    have hge : v < 2 * (j : ℕ) + (a : ℕ) + 2 := by
      have : (v : ℝ) < 2 * ((j : ℕ) : ℝ) + (a : ℕ) + 2 := by linarith [hu.2]
      exact_mod_cast this
    exact Or.inr ⟨by linarith, by rw [show v = 2 * (j : ℕ) + (a : ℕ) + 1 by omega]; simp⟩

/-- The push respects the gluing. -/
theorem apply_corePush_congr (s : I) {p q : ℝ × ℝ} (hp : p ∈ coreParams g m)
    (hq : q ∈ coreParams g m) (h : f (point g p.1 p.2) = f (point g q.1 q.2)) :
    f (point g (corePush g s p).1 (corePush g s p).2) =
      f (point g (corePush g s q).1 (corePush g s q).2) := by
  obtain ⟨r, t⟩ := p
  obtain ⟨r', t'⟩ := q
  obtain ⟨⟨hr, ht⟩, ⟨v, hv⟩, -⟩ := hp
  obtain ⟨⟨hr', ht'⟩, ⟨v', hv'⟩, -⟩ := hq
  simp only at hr hr' ht ht' hv hv' h ⊢
  have hr0 : r ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  have hr0' : r' ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hr'.1], hr'.2⟩
  obtain rfl := radius_eq_of_apply_point_eq hg hfib hr0 hr0' h
  have h0 := s.2.1
  have h1 := s.2.2
  have hN := nearestVertex_eq (Nat.le_of_lt_succ v.isLt) hv
  have hN' := nearestVertex_eq (Nat.le_of_lt_succ v'.isLt) hv'
  simp only [corePush, hN, hN']
  set μ := min (1 : ℝ) (2 - 2 * (s : ℝ)) with hμ
  have hμ0 : 0 ≤ μ := le_min zero_le_one (by linarith)
  have hμ1 : μ ≤ 1 := min_le_left _ _
  set R := min (1 : ℝ) (r + 2 * (s : ℝ)) with hRdef
  have hR : R ∈ Ioc (0 : ℝ) 1 := ⟨lt_min one_pos (by linarith [hr0.1]), min_le_left _ _⟩
  have hRr : r = 1 → R = 1 := fun e => min_eq_left (by linarith)
  rcases exists_int_or_side ht with ⟨n, hn⟩ | ⟨j, a, u, hu, rfl⟩
  · obtain ⟨n', hn'⟩ := exists_int_of_apply_point_eq hg hfib hr0' hr0 hn h.symm
    have e := eq_vertex_of_int hn hv
    have e' := eq_vertex_of_int hn' hv'
    rw [e, e', sub_self, sub_self, zero_mul, add_zero, add_zero]
    rcases eq_or_ne r 1 with hr1 | hr1
    · rw [hRr hr1, hfib, eqvGen_crosscapRel_iff hg]
      exact Or.inr (Or.inl ⟨(isVertex_point hg ⟨one_pos, le_rfl⟩).2 ⟨rfl, (v : ℕ), by simp⟩,
        (isVertex_point hg ⟨one_pos, le_rfl⟩).2 ⟨rfl, (v' : ℕ), by simp⟩⟩)
    · have hz : ‖(point g r t : ℂ)‖ < 1 := by
        rw [norm_point (Ioc_subset_Icc_self hr0)]
        exact lt_of_le_of_ne hr0.2 hr1
      obtain ⟨-, k, hk⟩ := point_eq_point hg hr0 hr0' (eq_of_apply_eq_of_norm_lt hg hfib hz h)
      refine congrArg f (Subtype.ext ?_)
      rw [coe_point (Ioc_subset_Icc_self hR), coe_point (Ioc_subset_Icc_self hR),
        (exp_param_eq_iff hg (t := ((v : ℕ) : ℝ)) (t' := ((v' : ℕ) : ℝ))).2
          ⟨k, by rw [← e, ← e']; exact hk⟩]
  · obtain ⟨-, b, rfl, hb⟩ := exists_side_of_apply_point_eq hg hfib hr0' hr0 ht' hu h.symm
    rcases eq_or_ne b a with rfl | hab
    · have e : v = v' := by
        have h2 : |((v : ℕ) : ℝ) - (v' : ℕ)| < 1 := by
          have := abs_le.1 hv
          have := abs_le.1 hv'
          rw [abs_lt]
          constructor <;> linarith
        have h3 : |(((v : ℕ) : ℤ) - (v' : ℕ) : ℤ)| < 1 := by exact_mod_cast h2
        have h4 := Int.abs_lt_one_iff.1 h3
        exact Fin.ext (by omega)
      rw [e]
    have hr1 : r = 1 := hb.resolve_left hab
    rw [hRr hr1]
    -- both vertices are the same end of their sides
    obtain ⟨x, hx, ea, eb⟩ : ∃ x ∈ Icc (0 : ℝ) 1,
        ((v : ℕ) : ℝ) + (2 * ((j : ℕ) : ℝ) + (a : ℕ) + u - (v : ℕ)) * μ =
          2 * (j : ℕ) + (a : ℕ) + x ∧
        ((v' : ℕ) : ℝ) + (2 * ((j : ℕ) : ℝ) + (b : ℕ) + u - (v' : ℕ)) * μ =
          2 * (j : ℕ) + (b : ℕ) + x := by
      rcases vertex_of_side hu hv with ⟨hu1, e⟩ | ⟨hu1, e⟩ <;>
        rcases vertex_of_side hu hv' with ⟨hu2, e'⟩ | ⟨hu2, e'⟩
      · exact ⟨u * μ, ⟨mul_nonneg hu.1.le hμ0, mul_le_one₀ hu.2.le hμ0 hμ1⟩,
          by rw [e]; ring, by rw [e']; ring⟩
      · linarith
      · linarith
      · refine ⟨1 - (1 - u) * μ, ⟨?_, ?_⟩, by rw [e]; ring, by rw [e']; ring⟩
        · nlinarith [hu.1, hu.2]
        · nlinarith [hu.2]
    rw [ea, eb]
    rcases hx.1.eq_or_lt with rfl | hx0
    · rw [hfib, eqvGen_crosscapRel_iff hg]
      exact Or.inr (Or.inl ⟨(isVertex_point hg ⟨one_pos, le_rfl⟩).2
          ⟨rfl, 2 * (j : ℕ) + (a : ℕ), by push_cast; ring⟩,
        (isVertex_point hg ⟨one_pos, le_rfl⟩).2
          ⟨rfl, 2 * (j : ℕ) + (b : ℕ), by push_cast; ring⟩⟩)
    rcases hx.2.eq_or_lt with rfl | hx1
    · rw [hfib, eqvGen_crosscapRel_iff hg]
      exact Or.inr (Or.inl ⟨(isVertex_point hg ⟨one_pos, le_rfl⟩).2
          ⟨rfl, 2 * (j : ℕ) + (a : ℕ) + 1, by push_cast; ring⟩,
        (isVertex_point hg ⟨one_pos, le_rfl⟩).2
          ⟨rfl, 2 * (j : ℕ) + (b : ℕ) + 1, by push_cast; ring⟩⟩)
    exact (apply_point_side_eq_iff hg hfib ⟨one_pos, le_rfl⟩ ⟨one_pos, le_rfl⟩ ⟨hx0, hx1⟩
      ⟨hx0, hx1⟩).2 ⟨rfl, rfl, rfl, Or.inr rfl⟩

variable [TopologicalSpace B]

omit hg hfib in
/-- The map of the coordinates onto the surface is continuous. -/
theorem continuous_apply_point (hf : Continuous f) :
    Continuous fun p : ℝ × ℝ => f (point g p.1 p.2) :=
  hf.comp (continuous_point g)

omit hg hfib in
/-- The core is compact. -/
theorem isCompact_core (hf : Continuous f) : IsCompact (core f g m) :=
  (isCompact_coreParams g m).image (continuous_apply_point hf)

/-- **The core is simply connected.** -/
theorem isSimplyConnected_core [T2Space B] (hf : Continuous f) :
    IsSimplyConnected (core f g m) := by
  let P := coreParams g m
  have : CompactSpace P := isCompact_iff_compactSpace.1 (isCompact_coreParams g m)
  let prj : P → core f g m := fun p => ⟨f (point g p.1.1 p.1.2), p.1, p.2, rfl⟩
  have hprjc : Continuous prj :=
    ((continuous_apply_point hf).comp continuous_subtype_val).subtype_mk _
  have hprjs : Surjective prj := by
    rintro ⟨_, p, hp, rfl⟩
    exact ⟨⟨p, hp⟩, rfl⟩
  let G : I × P → I × core f g m := Prod.map id prj
  have hGc : Continuous G := continuous_id.prodMap hprjc
  have hGq : IsQuotientMap G :=
    hGc.isClosedMap.isQuotientMap hGc (surjective_id.prodMap hprjs)
  choose sec hsec using hprjs
  let push : I × P → core f g m := fun z => prj ⟨corePush g z.1 z.2, corePush_mem z.1 z.2.2⟩
  have hpush : Continuous push := hprjc.comp (((continuous_corePush g).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _)
  let H : I × core f g m → core f g m := fun z => push (z.1, sec z.2)
  have hH : ∀ (s : I) (p : P), H (s, prj p) = push (s, p) := fun s p => Subtype.ext
    (apply_corePush_congr hg hfib s (sec _).2 p.2 (congrArg Subtype.val (hsec (prj p))))
  have hHc : Continuous H :=
    hGq.continuous_iff.2 ((funext fun z => hH z.1 z.2 : H ∘ G = push) ▸ hpush)
  have hzero : (1, 0) ∈ P := by
    refine ⟨⟨⟨by norm_num, le_rfl⟩, ⟨le_rfl, by positivity⟩⟩, ⟨0, by simp⟩,
      fun k => Or.inr ?_⟩
    obtain ⟨hρ, hρ'⟩ := holeRadius_bounds m
    simp only
    linarith [(chordHalf_bounds hρ.le ((0 : ℝ) - holeCentre m k)).2]
  let v₀ : core f g m := prj ⟨(1, 0), hzero⟩
  have : ContractibleSpace (core f g m) := by
    rw [contractible_iff_id_nullhomotopic]
    refine ⟨v₀, ⟨{ toFun := H
                   continuous_toFun := hHc
                   map_zero_left := ?_
                   map_one_left := ?_ }⟩⟩
    · intro x
      refine Subtype.ext ?_
      show f (point g (corePush g 0 (sec x)).1 (corePush g 0 (sec x)).2) = x
      rw [corePush_zero (sec x).2.1.1.2]
      exact congrArg Subtype.val (hsec x)
    · intro x
      exact Subtype.ext (apply_corePush_one hg hfib (sec x).2)
  exact (inferInstance : SimplyConnectedSpace (core f g m))

/-- The bands are continuous. -/
theorem continuous_bandFun (hf : Continuous f) (i : Fin g ⊕ Fin m) :
    Continuous (bandFun f g m i) := by
  have hc := continuous_apply_point (g := g) hf
  rcases i with j | k
  · have hr : Continuous fun p : I × I => bandRadius p := by unfold bandRadius; fun_prop
    have hp : Continuous fun p : I × I => bandProportion p := by unfold bandProportion; fun_prop
    refine (Continuous.if_le
      (hc.comp (hr.prodMk ((continuous_const (y := 2 * ((j.rev : ℕ) : ℝ) +
        ((0 : Fin 2) : ℕ))).add hp)))
      (hc.comp (hr.prodMk ((continuous_const (y := 2 * ((j.rev : ℕ) : ℝ) +
        ((1 : Fin 2) : ℕ))).add hp)))
      (continuous_subtype_val.comp continuous_fst) (continuous_const (y := (1 / 2 : ℝ)))
      fun p hp' => ?_).congr
        fun p => ?_
    · simp only [comp_apply, Pi.add_apply] at hp' ⊢
      have hb : bandRadius p = 1 := by simp [bandRadius, hp']
      have hprop := bandProportion_bounds p
      rw [hb, apply_point_side_eq_iff hg hfib ⟨one_pos, le_rfl⟩ ⟨one_pos, le_rfl⟩
        ⟨by linarith [hprop.1], by linarith [hprop.2]⟩
        ⟨by linarith [hprop.1], by linarith [hprop.2]⟩]
      exact ⟨rfl, rfl, rfl, Or.inr rfl⟩
    · simp only [bandFun, bandCoord, sideOf, comp_apply, Pi.add_apply]
      split_ifs <;> rfl
  · have hp : Continuous fun p : I × I => columnParam m k p := by unfold columnParam; fun_prop
    have hr : Continuous fun p : I × I => columnRadius m k p := by
      unfold columnRadius chordHalf
      fun_prop
    exact hc.comp (hr.prodMk hp)

omit hg hfib [TopologicalSpace B] in
/-- The norms of the points of the discs of the holes and of the centre. -/
theorem norm_holeDisc_lt_one (k : Fin (m + 1)) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖(holeDisc g m k v : ℂ)‖ < 1 := by
  induction k using Fin.lastCases with
  | last =>
    rw [norm_holeDisc_last]
    linarith [Surface.norm_radialShrinkTo_lt (R := 2) (by norm_num) v]
  | cast k =>
    obtain ⟨-, -, h, -⟩ := holeCoord_bounds k v
    rw [holeDisc, Fin.lastCases_castSucc, norm_point ⟨by linarith [h.1], h.2.le⟩]
    exact h.2

omit [TopologicalSpace B] in
/-- The disc of a hole is injective in the surface. -/
theorem injective_apply_holeDisc (k : Fin (m + 1)) :
    Injective fun v => f (holeDisc g m k v) := by
  intro v w h
  have hinj : Injective (Surface.radialShrinkTo (V := EuclideanSpace ℝ (Fin 2)) 2) :=
    LeftInverse.injective (Surface.radialStretchFrom_radialShrinkTo (by norm_num))
  refine hinj ?_
  have h1 := eq_of_apply_eq_of_norm_lt hg hfib (norm_holeDisc_lt_one k v) h
  induction k using Fin.lastCases with
  | last =>
    simp only [holeDisc, Fin.lastCases_last, Subtype.mk.injEq] at h1
    exact Complex.orthonormalBasisOneI.repr.symm.injective
      (mul_left_cancel₀ (by norm_num) h1)
  | cast k =>
    simp only [apply_holeDisc_castSucc] at h
    obtain ⟨-, -, hr, ht⟩ := holeCoord_bounds k v
    obtain ⟨-, -, hr', ht'⟩ := holeCoord_bounds k w
    have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
    obtain ⟨e1, e2⟩ := eq_of_apply_point_eq_small hg hfib ⟨by linarith [hr.1], hr.2.le⟩
      ⟨by linarith [hr'.1], hr'.2⟩ ⟨ht.1.le, by linarith [ht.2]⟩ ht' h
    have hρ := (holeRadius_bounds m).1.ne'
    ext i
    fin_cases i
    · exact mul_left_cancel₀ hρ (add_left_cancel e1)
    · exact mul_left_cancel₀ hρ (add_left_cancel e2)

omit hg hfib in
/-- The disc of a hole is continuous. -/
theorem continuous_apply_holeDisc (hf : Continuous f) (k : Fin (m + 1)) :
    Continuous fun v => f (holeDisc g m k v) := by
  have hs := Surface.continuous_radialShrinkTo (V := EuclideanSpace ℝ (Fin 2)) (R := 2)
    (by norm_num)
  induction k using Fin.lastCases with
  | last =>
    simp only [holeDisc, Fin.lastCases_last]
    exact hf.comp ((continuous_const.mul
      (Complex.orthonormalBasisOneI.repr.symm.continuous.comp hs)).subtype_mk _)
  | cast k =>
    simp only [holeDisc, Fin.lastCases_castSucc]
    exact (continuous_apply_point hf).comp
      ((continuous_const.add (continuous_const.mul ((PiLp.continuous_apply 2 _ 0).comp hs))).prodMk
        (continuous_const.add (continuous_const.mul ((PiLp.continuous_apply 2 _ 1).comp hs))))

/-- **The discs are open embeddings**, the surface being planar everywhere. -/
theorem isOpenEmbedding_holeDisc (hB : ∀ x : B, Surface.IsPlanarAt x) (hf : Continuous f)
    (k : Fin (m + 1)) : IsOpenEmbedding fun v => f (holeDisc g m k v) := by
  let e := Complex.orthonormalBasisOneI.repr
  have h := (Surface.isOpenEmbedding_of_injective_of_isPlanarAt hB
    (E := fun z : ℂ => f (holeDisc g m k (e z)))
    ((continuous_apply_holeDisc hf k).comp e.continuous)
    ((injective_apply_holeDisc hg hfib k).comp e.injective)).comp
      e.symm.toHomeomorph.isOpenEmbedding
  exact (funext fun v => congrArg (fun u => f (holeDisc g m k u)) (e.apply_symm_apply v)) ▸ h

omit [TopologicalSpace B] in
/-- **The closed discs are disjoint.** -/
theorem disjoint_holeDisc : Pairwise fun k l : Fin (m + 1) =>
    Disjoint ((fun v => f (holeDisc g m k v)) '' closedBall 0 1)
      ((fun v => f (holeDisc g m l v)) '' closedBall 0 1) := by
  obtain ⟨hρ, hρ'⟩ := holeRadius_bounds m
  have hw : ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ‖Surface.radialShrinkTo 2 v‖ ≤ 1 := fun v hv => by
    have h := mem_closedBall_zero_iff.1 hv
    rw [Surface.norm_radialShrinkTo (by norm_num), div_le_one (by linarith [norm_nonneg v])]
    linarith
  intro k l hkl
  rw [disjoint_left]
  rintro _ ⟨v, hv, rfl⟩ ⟨w, hw', e⟩
  have h1 := eq_of_apply_eq_of_norm_lt hg hfib (norm_holeDisc_lt_one l w) e
  have hsplit : ∀ (i : Fin m) (v w : EuclideanSpace ℝ (Fin 2)), v ∈ closedBall 0 1 →
      w ∈ closedBall 0 1 → holeDisc g m (Fin.last m) v ≠ holeDisc g m i.castSucc w := by
    intro i v w hv hw'' h
    obtain ⟨-, -, h3, -⟩ := holeCoord_bounds i w
    have h4 := congrArg (fun z : closedBall (0 : ℂ) 1 => ‖(z : ℂ)‖) h
    simp only [norm_holeDisc_last] at h4
    rw [holeDisc, Fin.lastCases_castSucc, norm_point ⟨by linarith [h3.1], h3.2.le⟩] at h4
    linarith [hw v hv, h3.1]
  induction k using Fin.lastCases with
  | last =>
    induction l using Fin.lastCases with
    | last => exact hkl rfl
    | cast l => exact hsplit l v w hv hw' h1.symm
  | cast k =>
    induction l using Fin.lastCases with
    | last => exact hsplit k w v hw' hv h1
    | cast l =>
      simp only [apply_holeDisc_castSucc] at e
      obtain ⟨-, -, hr, ht⟩ := holeCoord_bounds l w
      obtain ⟨-, -, hr', ht'⟩ := holeCoord_bounds k v
      have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
      obtain ⟨-, e2⟩ := eq_of_apply_point_eq_small hg hfib ⟨by linarith [hr.1], hr.2.le⟩
        ⟨by linarith [hr'.1], hr'.2⟩ ⟨ht.1.le, by linarith [ht.2]⟩ ht' e
      have h2 := holeCentre_separated fun e : k = l => hkl (by rw [e])
      have h3 := abs_le.1 ((abs_apply_le_norm _ 1).trans (hw v hv))
      have h4 := abs_le.1 ((abs_apply_le_norm _ 1).trans (hw w hw'))
      rcases abs_cases (holeCentre m k - holeCentre m l) with ⟨ee, -⟩ | ⟨ee, -⟩ <;> nlinarith

end NormalSurfaces.SeifertClass.Crosscap
