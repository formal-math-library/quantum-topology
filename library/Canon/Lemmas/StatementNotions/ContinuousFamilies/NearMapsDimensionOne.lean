/-
Piecewise-linear contractions of the maps of a one-dimensional manifold near the identity.
-/
import Canon.Lemmas.StatementNotions.ContinuousFamilies.NearMoves
import Canon.Lemmas.StatementNotions.PLManifold.Push
import Canon.Lemmas.StatementNotions.PLPolytope.Cone

/-!
# Contractions of the maps near the identity in dimension one

In the interval the point `v` is moved towards the point `u` until it has a given distance from `u`,
a function of `u` that increases more slowly than `u`; so an increasing map stays increasing.  If
this distance is large near the ends of a chart of a one-dimensional manifold, the move extends by
the identity to the manifold.

## Main results

* `PLBlob.exists_nearContraction`: compact one-dimensional manifolds have a contraction.
-/

open Function Set Filter Topology

noncomputable section

namespace PLBlob

/-! ### Moving points of the line -/

section Line

variable (q d s u v : ℝ)

/-- The distance from `u` within which no point is moved at the time `s`.  At the time `1` it is `0`
for `u` near `q`. -/
def slack : ℝ := 1 - s + max 0 ((|u - q| - d / 2) / 2)

/-- The point `v`, moved towards `u` until its distance from `u` is at most `slack q d s u`. -/
def pull : ℝ := max (u - slack q d s u) (min v (u + slack q d s u))

variable {q d s u v} {u' v' : ℝ}

theorem slack_nonneg (hs : s ≤ 1) : 0 ≤ slack q d s u :=
  add_nonneg (sub_nonneg.2 hs) (le_max_left _ _)

theorem abs_slack_sub_lt (h : u < u') : |slack q d s u' - slack q d s u| < u' - u := by
  have h1 := abs_abs_sub_abs_le_abs_sub (u' - q) (u - q)
  rw [sub_sub_sub_cancel_right, abs_of_pos (sub_pos.2 h)] at h1
  rw [slack, slack, add_sub_add_left_eq_sub]
  refine (abs_max_sub_max_le_max _ _ _ _).trans_lt (max_lt (by simpa using h) ?_)
  rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_two]
  linarith

theorem pull_lt_pull (hu : u < u') (hv : v < v') : pull q d s u v < pull q d s u' v' := by
  have h := abs_lt.1 (abs_slack_sub_lt (q := q) (d := d) (s := s) hu)
  exact max_lt_max (by linarith) (min_lt_min hv (by linarith))

theorem pull_mem_uIcc (hs : s ≤ 1) : pull q d s u v ∈ uIcc u v := by
  have h := slack_nonneg (q := q) (d := d) (u := u) hs
  rcases le_total u v with huv | huv
  · rw [uIcc_of_le huv]
    exact ⟨le_max_of_le_right (le_min huv (by linarith)),
      max_le (by linarith) (min_le_left _ _)⟩
  · rw [uIcc_of_ge huv]
    exact ⟨le_max_of_le_right (le_min le_rfl (by linarith)),
      max_le (by linarith) ((min_le_left _ _).trans huv)⟩

theorem pull_eq_right (h : |v - u| ≤ slack q d s u) : pull q d s u v = v := by
  have h := abs_le.1 h
  rw [pull, min_eq_left (by linarith), max_eq_right (by linarith)]

theorem pull_eq_left (h : |u - q| ≤ d / 2) : pull q d 1 u v = u := by
  have h : slack q d 1 u = 0 := by rw [slack, max_eq_left (by linarith), sub_self, zero_add]
  rw [pull, h, sub_zero, add_zero, max_eq_left (min_le_right _ _)]

open DefectTQFT in
theorem isPiecewiseAffine_pull :
    IsPiecewiseAffine fun z : ℝ × ℝ × ℝ => pull q d z.1 z.2.1 z.2.2 := by
  have hu : IsPiecewiseAffine fun z : ℝ × ℝ × ℝ => z.2.1 := .comp .fst .snd
  have habs : IsPiecewiseAffine fun z : ℝ × ℝ × ℝ => |z.2.1 - q| :=
    (hu.sub (.const q)).max (hu.sub (.const q)).neg
  have hw : IsPiecewiseAffine fun z : ℝ × ℝ × ℝ => slack q d z.1 z.2.1 :=
    ((IsPiecewiseAffine.const 1).sub .fst).add
      (.max (.const 0) ((habs.sub (.const (d / 2))).mul_const 2⁻¹))
  exact (hu.sub hw).max (.min (.comp .snd .snd) (hu.add hw))

/-- An injective continuous function on an interval stays injective and keeps its image when its
values are moved, provided that those at the ends are not. -/
theorem injOn_pull {a b : ℝ} {F : ℝ → ℝ} (hab : a ≤ b) (hF : ContinuousOn F (Icc a b))
    (hi : InjOn F (Icc a b)) (hle : F a ≤ F b) (ha : pull q d s a (F a) = F a)
    (hb : pull q d s b (F b) = F b) :
    InjOn (fun t => pull q d s t (F t)) (Icc a b) ∧
      (fun t => pull q d s t (F t)) '' Icc a b = F '' Icc a b := by
  have hm := hF.strictMonoOn_of_injOn_Icc hab hle hi
  have hm' : StrictMonoOn (fun t => pull q d s t (F t)) (Icc a b) :=
    fun t ht t' ht' h => pull_lt_pull h (hm ht ht' h)
  have hc : ContinuousOn (fun t => pull q d s t (F t)) (Icc a b) :=
    isPiecewiseAffine_pull.continuous.comp_continuousOn
      (continuousOn_const.prodMk (continuousOn_id.prodMk hF))
  refine ⟨hm'.injOn, ?_⟩
  rw [hc.image_Icc_of_monotoneOn hab hm'.monotoneOn, hF.image_Icc_of_monotoneOn hab hm.monotoneOn,
    ha, hb]

end Line

/-! ### Moving points in a chart -/

/-- A map is bijective if it agrees outside a set with a bijective map and is injective on the set,
with the same image as that map. -/
theorem bijective_of_forall_notMem {α β : Type*} {f g : α → β} (hf : Bijective f) {D : Set α}
    (h : ∀ x ∉ D, g x = f x) (hi : InjOn g D) (hD : g '' D = f '' D) : Bijective g := by
  have key {x y : α} (hx : x ∈ D) (hy : y ∉ D) : g x ≠ g y := fun hxy =>
    hy ((hf.1.mem_set_image).1 (hD ▸ ⟨x, hx, hxy.trans (h y hy)⟩))
  refine ⟨fun x y hxy => ?_, fun z => ?_⟩
  · by_cases hx : x ∈ D <;> by_cases hy : y ∈ D
    · exact hi hx hy hxy
    · exact (key hx hy hxy).elim
    · exact (key hy hx hxy.symm).elim
    · exact hf.1 ((h x hx).symm.trans (hxy.trans (h y hy)))
  · obtain ⟨x, rfl⟩ := hf.2 z
    by_cases hx : x ∈ D
    · obtain ⟨y, -, hy⟩ := hD.superset (mem_image_of_mem f hx)
      exact ⟨y, hy⟩
    · exact ⟨x, h x hx⟩

section Chart

variable {X : Manifold 1} {B : Set (Fin X.ambientDim → ℝ)} (hB : B ⊆ X.carrier)
  (φ : PLHomeo B (Icc (0 : ℝ) 1))

open Classical in
/-- The coordinate in a chart; outside the chart it is `2`. -/
def chartCoord (x : X) : ℝ := if h : x.1 ∈ B then φ ⟨x, h⟩ else 2

/-- The point with a given coordinate. -/
def chartPoint (t : ℝ) : X := ⟨φ.symm (projIcc 0 1 zero_le_one t), hB (Subtype.prop _)⟩

variable {φ}

theorem chartCoord_of_mem {x : X} (h : x.1 ∈ B) : chartCoord φ x = φ ⟨x, h⟩ := dif_pos h

theorem mem_of_chartCoord_lt {x : X} (h : chartCoord φ x < 2) : x.1 ∈ B :=
  by_contra fun h' => h.ne (dif_neg h')

theorem chartCoord_mem {x : X} (h : x.1 ∈ B) : chartCoord φ x ∈ Icc (0 : ℝ) 1 :=
  chartCoord_of_mem h ▸ (φ ⟨x, h⟩).2

theorem coe_chartPoint (u : Icc (0 : ℝ) 1) :
    (chartPoint hB φ u : Fin X.ambientDim → ℝ) = φ.symm u :=
  congrArg (fun u => (φ.symm u).1) (projIcc_val _ u)

theorem chartPoint_chartCoord {x : X} (h : x.1 ∈ B) : chartPoint hB φ (chartCoord φ x) = x := by
  rw [chartCoord_of_mem h]
  exact Subtype.ext ((coe_chartPoint hB _).trans (congrArg Subtype.val (φ.symm_apply_apply _)))

theorem chartCoord_chartPoint {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    chartCoord φ (chartPoint hB φ t) = t := by
  rw [chartCoord_of_mem (x := chartPoint hB φ t) (Subtype.prop (φ.symm _))]
  refine (congrArg Subtype.val (φ.apply_symm_apply _)).trans ?_
  rw [projIcc_of_mem _ ht]

theorem isPL_chartCoord {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {T : Set U} {x : T → X}
    (hx : IsPL x) (h : ∀ t, (x t).1 ∈ B) :
    IsPL fun t => (⟨chartCoord φ (x t), chartCoord_mem (h t)⟩ : Icc (0 : ℝ) 1) := by
  have h1 : IsPL fun t => (⟨x t, h t⟩ : B) := (isPL_iff_val fun _ => rfl).1 hx
  exact (isPL_iff_val fun t => (chartCoord_of_mem (h t)).symm).1 (φ.isPL.comp h1)

theorem isPL_chartPoint {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {T : Set U}
    {u : T → Icc (0 : ℝ) 1} (hu : IsPL u) : IsPL fun t => chartPoint hB φ (u t) :=
  (isPL_iff_val fun t => (coe_chartPoint hB (u t)).symm).1 (φ.symm.isPL.comp hu)

theorem continuousOn_chartCoord : ContinuousOn (chartCoord φ) {x : X | x.1 ∈ B} := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine (continuous_subtype_val.comp ((map_continuous φ).comp
    (f := fun x : {x : X | x.1 ∈ B} => (⟨x.1.1, x.2⟩ : B)) (by fun_prop))).congr fun x => ?_
  exact (chartCoord_of_mem x.2).symm

theorem continuous_chartPoint : Continuous (chartPoint hB φ) :=
  (continuous_subtype_val.comp ((map_continuous φ.symm).comp continuous_projIcc)).subtype_mk _

include hB in
theorem isCompact_setOf_chartCoord {q r : ℝ} (h : ∀ x : X, |chartCoord φ x - q| ≤ r → x.1 ∈ B) :
    IsCompact {x : X | |chartCoord φ x - q| ≤ r} := by
  convert (isCompact_Icc.inter_right Metric.isClosed_closedBall).image (continuous_chartPoint hB)
    using 1
  refine subset_antisymm (fun x hx => ⟨_, ⟨chartCoord_mem (h x hx), hx⟩,
    chartPoint_chartCoord hB (h x hx)⟩) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact (congrArg (fun t => |t - q|) (chartCoord_chartPoint hB ht.1)).trans_le ht.2

/-- The points whose coordinates have distance at most `d` from `q` are inside the chart, and the
points at distance less than `ε` from one of them have near coordinates. -/
structure IsWindow (φ : PLHomeo B (Icc (0 : ℝ) 1)) (q d ε : ℝ) : Prop where
  mem : q ∈ Icc (0 : ℝ) 1
  pos : 0 < d
  le_half : d ≤ 1 / 2
  nhds {x : X} (hx : |chartCoord φ x - q| ≤ d) : {x : X | x.1 ∈ B} ∈ 𝓝 x
  near {x y : X} (hx : |chartCoord φ x - q| ≤ d) (h : dist x y < ε) :
    |chartCoord φ y - chartCoord φ x| < d / 8
  boundary {x : X} (hx : |chartCoord φ x - q| ≤ d) (h : chartCoord φ x = 0 ∨ chartCoord φ x = 1) :
    x ∈ range X.incl

variable (φ) in
open Classical in
/-- Near `q` the point `y` is moved towards `x` in the chart. -/
def chartMove (q d s : ℝ) (x y : X) : X :=
  if |chartCoord φ x - q| ≤ d then
    chartPoint hB φ (pull q d s (chartCoord φ x) (chartCoord φ y)) else y

variable {q d ε s : ℝ} {x y : X}

theorem chartMove_of_le (hx : |chartCoord φ x - q| ≤ d) : chartMove hB φ q d s x y =
    chartPoint hB φ (pull q d s (chartCoord φ x) (chartCoord φ y)) := if_pos hx

theorem chartMove_of_not_le (hx : ¬ |chartCoord φ x - q| ≤ d) : chartMove hB φ q d s x y = y :=
  if_neg hx

namespace IsWindow

variable (h : IsWindow φ q d ε)

include h

theorem mem_of_le (hx : |chartCoord φ x - q| ≤ d) : x.1 ∈ B :=
  mem_of_mem_nhds (s := {x : X | x.1 ∈ B}) (h.nhds hx)

theorem mem_of_dist_lt (hx : |chartCoord φ x - q| ≤ d) (hxy : dist x y < ε) : y.1 ∈ B := by
  refine mem_of_chartCoord_lt (φ := φ) ?_
  linarith [(abs_lt.1 (h.near hx hxy)).2, (abs_le.1 hx).2, h.mem.2, h.le_half]

theorem continuousAt (hx : |chartCoord φ x - q| ≤ d) : ContinuousAt (chartCoord φ) x :=
  continuousOn_chartCoord.continuousAt (h.nhds hx)

theorem pull_eq (hs : s ≤ 1) (hx : |chartCoord φ x - q| ≤ d)
    (hx' : 3 * d / 4 ≤ |chartCoord φ x - q|) (hxy : dist x y < ε) :
    pull q d s (chartCoord φ x) (chartCoord φ y) = chartCoord φ y := by
  refine pull_eq_right ((h.near hx hxy).le.trans ?_)
  have := le_max_right 0 ((|chartCoord φ x - q| - d / 2) / 2)
  rw [slack]
  linarith

/-- Far from `q` no point is moved. -/
theorem chartMove_eq (hs : s ≤ 1) (hx : 3 * d / 4 ≤ |chartCoord φ x - q|) (hxy : dist x y < ε) :
    chartMove hB φ q d s x y = y := by
  by_cases hxd : |chartCoord φ x - q| ≤ d
  · rw [chartMove_of_le hB hxd, h.pull_eq hs hxd hx hxy,
      chartPoint_chartCoord hB (h.mem_of_dist_lt hxd hxy)]
  · exact chartMove_of_not_le hB hxd

theorem chartMove_mem {C : Set X} (hC : C ∈ smallSets X ε) (hs : s ≤ 1) (hx : x ∈ C) (hy : y ∈ C) :
    chartMove hB φ q d s x y ∈ C := by
  by_cases hxd : |chartCoord φ x - q| ≤ d
  · have hCB : C ⊆ {x : X | x.1 ∈ B} := fun z hz => h.mem_of_dist_lt hxd (hC.2 x hx z hz)
    have hc := (hC.1.image (chartCoord φ) (continuousOn_chartCoord.mono hCB)).ordConnected
    obtain ⟨z, hz, hzc⟩ := hc.uIcc_subset (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
      (pull_mem_uIcc (q := q) (d := d) hs)
    rwa [chartMove_of_le hB hxd, ← hzc, chartPoint_chartCoord hB (hCB hz)]
  · rwa [chartMove_of_not_le hB hxd]

theorem chartMove_zero (hxy : dist x y < ε) : chartMove hB φ q d 0 x y = y := by
  by_cases hxd : |chartCoord φ x - q| ≤ d
  · have hy := h.mem_of_dist_lt hxd hxy
    rw [chartMove_of_le hB hxd, pull_eq_right, chartPoint_chartCoord hB hy]
    have h1 := chartCoord_mem (φ := φ) (h.mem_of_le hxd)
    have h2 := chartCoord_mem (φ := φ) hy
    have h3 := le_max_left 0 ((|chartCoord φ x - q| - d / 2) / 2)
    rw [slack, sub_zero, abs_sub_le_iff]
    exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  · exact chartMove_of_not_le hB hxd

theorem chartMove_one (hx : |chartCoord φ x - q| ≤ d / 2) : chartMove hB φ q d 1 x y = x := by
  have hxd := hx.trans (half_le_self h.pos.le)
  rw [chartMove_of_le hB hxd, pull_eq_left hx, chartPoint_chartCoord hB (h.mem_of_le hxd)]

theorem isPL_chartMove {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {T : Set U}
    {s : T → Icc (0 : ℝ) 1} {x y : T → X} (hs : IsPL s) (hx : IsPL x) (hy : IsPL y)
    (hxy : ∀ t, dist (x t) (y t) < ε) : IsPL fun t => chartMove hB φ q d (s t) (x t) (y t) := by
  refine isPL_of_forall_nhdsWithin fun t => ?_
  by_cases ht : |chartCoord φ (x t) - q| < d
  · let V : Set T := {t | |chartCoord φ (x t) - q| ≤ d}
    have hV : V ∈ 𝓝 t := by
      filter_upwards [hx.continuous.continuousAt.eventually ((h.continuousAt ht.le).eventually
        ((isOpen_lt (f := fun u => |u - q|) (by fun_prop) continuous_const).mem_nhds ht))] with t ht
      exact ht.le
    have hVT : Subtype.val '' V ⊆ T := Subtype.coe_image_subset _ _
    refine ⟨Subtype.val '' V, hVT, mem_nhds_subtype_iff_nhdsWithin.1 hV, ?_⟩
    have hV' (t : Subtype.val '' V) : |chartCoord φ (x ⟨t, hVT t.2⟩) - q| ≤ d := by
      obtain ⟨_, t, ht, rfl⟩ := t
      exact ht
    have hi := isPL_inclusion hVT
    have hpull : MapsTo (fun z : ℝ × ℝ × ℝ => pull q d z.1 z.2.1 z.2.2)
        (Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc 0 1)) (Icc 0 1) := fun z hz =>
      uIcc_subset_Icc hz.2.1 hz.2.2 (pull_mem_uIcc hz.1.2)
    have h1 := isPL_chartPoint (φ := φ) hB ((isPL_of_isPiecewiseAffine isPiecewiseAffine_pull
      hpull).comp ((hs.comp hi).prodMk ((isPL_chartCoord (φ := φ) (hx.comp hi) fun t =>
        h.mem_of_le (hV' t)).prodMk (isPL_chartCoord (φ := φ) (hy.comp hi) fun t =>
          h.mem_of_dist_lt (hV' t) (hxy _)))))
    exact (isPL_iff_val fun t => congrArg Subtype.val (chartMove_of_le hB (hV' t)).symm).1 h1
  · let V : Set T := {t | ¬ |chartCoord φ (x t) - q| ≤ 3 * d / 4}
    have hV : V ∈ 𝓝 t := by
      have hd := h.pos
      refine hx.continuous.continuousAt ((isCompact_setOf_chartCoord hB fun x hx =>
        h.mem_of_le (hx.trans ?_)).isClosed.isOpen_compl.mem_nhds fun h => ht (h.trans_lt ?_)) <;>
        linarith
    have hVT : Subtype.val '' V ⊆ T := Subtype.coe_image_subset _ _
    refine ⟨Subtype.val '' V, hVT, mem_nhds_subtype_iff_nhdsWithin.1 hV, ?_⟩
    refine (isPL_iff_val fun t => ?_).1 (hy.comp (isPL_inclusion hVT))
    obtain ⟨_, t, ht, rfl⟩ := t
    exact congrArg Subtype.val (h.chartMove_eq hB (s t).2.2 (not_le.1 ht).le (hxy t)).symm

/-- Moving the values of a homeomorphism near the identity gives a bijection: it has the same values
far from `q`, and the values near `q` are those of an increasing function in the chart. -/
theorem bijective_chartMove {f : X → X} (hc : Continuous f) (hf : Bijective f)
    (hi : ∀ x, f (X.incl x) = X.incl x) (hfd : ∀ x, dist x (f x) < ε) (hs : s ≤ 1) :
    Bijective fun x => chartMove hB φ q d s x (f x) := by
  obtain ⟨a, ha⟩ : ∃ a, max 0 (q - d) = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, min 1 (q + d) = b := ⟨_, rfl⟩
  have hd := h.pos
  have hd' := h.le_half
  have hI {t : ℝ} : t ∈ Icc a b ↔ t ∈ Icc (0 : ℝ) 1 ∧ |t - q| ≤ d := by
    rw [← ha, ← hb, mem_Icc, mem_Icc, max_le_iff, le_min_iff, abs_le]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨h1, h3⟩, by linarith, by linarith⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨h1, by linarith⟩, h2, by linarith⟩
  have hce {t : ℝ} (ht : t ∈ Icc a b) : chartCoord φ (chartPoint hB φ t) = t :=
    chartCoord_chartPoint hB (hI.1 ht).1
  have hId {t : ℝ} (ht : t ∈ Icc a b) : |chartCoord φ (chartPoint hB φ t) - q| ≤ d := by
    rw [hce ht]
    exact (hI.1 ht).2
  let F (t : ℝ) : ℝ := chartCoord φ (f (chartPoint hB φ t))
  have hFB {t : ℝ} (ht : t ∈ Icc a b) : (f (chartPoint hB φ t)).1 ∈ B :=
    h.mem_of_dist_lt (hId ht) (hfd _)
  have hFt {t : ℝ} (ht : t ∈ Icc a b) : |F t - t| < d / 8 := by
    have := h.near (hId ht) (hfd _)
    rwa [hce ht] at this
  have hFi : InjOn F (Icc a b) := fun t ht t' ht' h => by
    have h1 := congrArg (chartPoint hB φ) h
    rw [chartPoint_chartCoord hB (hFB ht), chartPoint_chartCoord hB (hFB ht')] at h1
    rw [← hce ht, ← hce ht', hf.1 h1]
  have hab : a + d / 4 ≤ b := by
    have hq := h.mem
    rw [← ha, ← hb]
    rcases le_total q (1 / 2) with h | h
    · have := max_le hq.1 (sub_le_self q hd.le)
      exact le_min (by linarith) (by linarith)
    · rw [max_eq_right (by linarith)]
      exact le_min (by linarith [hq.2]) (by linarith)
  have haI : a ∈ Icc a b := left_mem_Icc.2 (by linarith)
  have hbI : b ∈ Icc a b := right_mem_Icc.2 (by linarith)
  -- the values at the ends are not moved
  have hend {t : ℝ} (ht : t ∈ Icc a b) (ht' : |t - q| = d ∨ t = 0 ∨ t = 1) :
      pull q d s t (F t) = F t := by
    rcases ht' with ht' | ht'
    · have := h.pull_eq hs (hId ht) (by rw [hce ht]; linarith) (hfd _)
      rwa [hce ht] at this
    · obtain ⟨z, hz⟩ := h.boundary (hId ht) (by rwa [hce ht])
      have h1 : F t = t := by
        change chartCoord φ (f (chartPoint hB φ t)) = t
        rw [← hz, hi, hz, hce ht]
      rw [h1, pull_eq_right]
      rw [sub_self, abs_zero]
      exact slack_nonneg hs
  have hF : ContinuousOn F (Icc a b) :=
    continuousOn_chartCoord.comp (hc.comp (continuous_chartPoint hB)).continuousOn fun t => hFB
  obtain ⟨hGi, hG⟩ := injOn_pull (q := q) (d := d) (s := s) (by linarith) hF hFi
    (by linarith [(abs_lt.1 (hFt haI)).2, (abs_lt.1 (hFt hbI)).1])
    (hend haI <| (max_choice 0 (q - d)).elim (fun h => .inr (.inl (ha.symm.trans h))) fun h =>
      .inl (by rw [← ha, h, sub_sub_cancel_left, abs_neg, abs_of_pos hd]))
    (hend hbI <| (min_choice 1 (q + d)).elim (fun h => .inr (.inr (hb.symm.trans h))) fun h =>
      .inl (by rw [← hb, h, add_sub_cancel_left, abs_of_pos hd]))
  have hm {t : ℝ} (ht : t ∈ Icc a b) : chartMove hB φ q d s (chartPoint hB φ t)
      (f (chartPoint hB φ t)) = chartPoint hB φ (pull q d s t (F t)) := by
    rw [chartMove_of_le hB (hId ht), hce ht]
  have hp {t : ℝ} (ht : t ∈ Icc a b) : pull q d s t (F t) ∈ Icc (0 : ℝ) 1 :=
    uIcc_subset_Icc (hI.1 ht).1 (chartCoord_mem (hFB ht)) (pull_mem_uIcc hs)
  refine bijective_of_forall_notMem hf (D := chartPoint hB φ '' Icc a b)
    (fun x hx => chartMove_of_not_le hB fun hxd => hx ?_) ?_ ?_
  · exact ⟨_, hI.2 ⟨chartCoord_mem (h.mem_of_le hxd), hxd⟩,
      chartPoint_chartCoord hB (h.mem_of_le hxd)⟩
  · rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ h
    have h1 := congrArg (chartCoord φ) ((hm ht).symm.trans (h.trans (hm ht')))
    rw [chartCoord_chartPoint hB (hp ht), chartCoord_chartPoint hB (hp ht')] at h1
    exact congrArg _ (hGi ht ht' h1)
  · rw [image_image, image_image, image_congr fun t ht => hm ht, ← image_image (chartPoint hB φ),
      hG, image_image]
    exact image_congr fun t ht => chartPoint_chartCoord hB (hFB ht)

theorem isNearMove :
    IsNearMove ε {x | |chartCoord φ x - q| ≤ d / 2} (chartMove hB φ q d) where
  mem hC _ hs _ _ := h.chartMove_mem hB hC hs.2
  zero hxy := h.chartMove_zero hB hxy.dist_lt
  one _ := h.chartMove_one hB
  isPL hs hx hy hxy := h.isPL_chartMove hB hs hx hy fun t => (hxy t).dist_lt
  bijective hc hf hi hxy _ hs := h.bijective_chartMove hB hc hf hi (fun x => (hxy x).dist_lt) hs.2

end IsWindow

end Chart

/-- Every point is the centre of a window. -/
theorem exists_isWindow {X : Manifold 1} (p : X) : ∃ (B : Set (Fin X.ambientDim → ℝ))
    (_ : B ⊆ X.carrier) (φ : PLHomeo B (Icc (0 : ℝ) 1)) (d ε : ℝ), 0 < ε ∧
      IsWindow φ (chartCoord φ p) d ε := by
  obtain ⟨B, hB, hBp, ⟨φ₀⟩⟩ := X.isLocallyCube p p.2
  let φ : PLHomeo B (Icc (0 : ℝ) 1) := φ₀.trans <|
    .ofAffine (AffineMap.proj 0) (AffineMap.pi fun _ => .id ℝ ℝ) (continuous_apply 0)
      (continuous_pi fun _ => continuous_id) (fun _ h => ⟨h.1 0, h.2 0⟩)
      (fun _ h => ⟨fun _ => h.1, fun _ => h.2⟩)
      (fun _ _ => funext fun i => by rw [Subsingleton.elim i 0]; rfl) fun _ _ => rfl
  have hp : p.1 ∈ B := mem_of_mem_nhdsWithin p.2 hBp
  obtain ⟨d, hd, hd2, hdB⟩ : ∃ d > 0, d ≤ 1 / 2 ∧
      ∀ x : X, |chartCoord φ x - chartCoord φ p| ≤ d → {x : X | x.1 ∈ B} ∈ 𝓝 x := by
    have h : Tendsto (chartPoint hB φ) (𝓝 (chartCoord φ p)) (𝓝 p) := by
      have := (continuous_chartPoint (φ := φ) hB).tendsto (chartCoord φ p)
      rwa [chartPoint_chartCoord hB hp] at this
    obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (h.eventually (eventually_eventually_nhds.2 (preimage_coe_mem_nhds_subtype.2 hBp)))
    refine ⟨min r (1 / 2), lt_min hr one_half_pos, min_le_right _ _, fun x hx => ?_⟩
    have hxB : x.1 ∈ B := mem_of_chartCoord_lt (φ := φ) <| by
      linarith [(abs_le.1 (hx.trans (min_le_right _ _))).2, (chartCoord_mem (φ := φ) hp).2]
    have := h (show chartCoord φ x ∈ Metric.closedBall _ r from hx.trans (min_le_left _ _))
    change ∀ᶠ y in 𝓝 (chartPoint hB φ (chartCoord φ x)), y.1 ∈ B at this
    rwa [chartPoint_chartCoord hB hxB] at this
  have hxB (x : X) (hx : |chartCoord φ x - chartCoord φ p| ≤ d) : x.1 ∈ B :=
    mem_of_mem_nhds (s := {x : X | x.1 ∈ B}) (hdB x hx)
  obtain ⟨ε, hε, h⟩ := Metric.mem_uniformity_dist.1 <|
    (isCompact_setOf_chartCoord hB hxB).uniformContinuousAt_of_continuousAt (chartCoord φ)
      (fun x hx => continuousOn_chartCoord.continuousAt (hdB x hx))
      (Metric.dist_mem_uniformity (show 0 < d / 8 by positivity))
  refine ⟨B, hB, φ, d, ε, hε, chartCoord_mem hp, hd, hd2, fun {x} => hdB x, fun {x y} hx hxy => ?_,
    fun {x} hx h => ?_⟩
  · rw [abs_sub_comm]
    exact h hxy hx
  · rw [Manifold.mem_range_incl_iff, ← mem_boundarySet_iff]
    refine (mem_boundarySet_iff_of_germ hB subset_rfl φ₀.toHomeomorph ⟨x, hxB x hx⟩
      (preimage_coe_mem_nhds_subtype.1 (hdB x hx)) self_mem_nhdsWithin).2 ?_
    refine (mem_boundarySet_Icc_iff (fun _ => zero_lt_one) (Subtype.prop _)).2 ⟨0, ?_⟩
    rwa [chartCoord_of_mem (hxB x hx)] at h

/-- A compact one-dimensional manifold has a contraction of the maps near the identity. -/
theorem exists_nearContraction (X : Manifold 1) : Nonempty (NearContraction X) := by
  refine exists_nearContraction_of_local fun p => ?_
  obtain ⟨B, hB, φ, d, ε, hε, h⟩ := exists_isWindow p
  refine ⟨_, ?_, ε, hε, _, h.isNearMove hB⟩
  have h0 : |chartCoord φ p - chartCoord φ p| ≤ d := by
    rw [sub_self, abs_zero]
    exact h.pos.le
  exact (h.continuousAt h0).eventually (Metric.closedBall_mem_nhds _ (half_pos h.pos))

end PLBlob
