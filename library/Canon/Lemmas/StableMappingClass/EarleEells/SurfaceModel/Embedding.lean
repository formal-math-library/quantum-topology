/-
The gate surface of a rose inside the disc with bands.
-/
import Canon.Lemmas.StableMappingClass.EarleEells.SurfaceModel.Disc
import Canon.Lemmas.StableMappingClass.EarleEells.SurfaceModel.Push

/-!
# The gate surface in the band model

The sheet is pushed down under its gates (`StableMappingClass.EarleEells.push`); what stays in
the half plane goes to the disc, and the half strip under a gate to the half of its band next to
the arc of the gate, so that paired gates meet in the middle of the band.  This is a continuous
injection of the gate surface into the band model.

## Main definitions and results

* `StableMappingClass.EarleEells.roseMap`.
* `StableMappingClass.EarleEells.continuous_roseMap`,
  `StableMappingClass.EarleEells.injective_roseMap`,
  `StableMappingClass.EarleEells.roseMap_mem`.
-/

open Set Filter Function Topology

noncomputable section

namespace StableMappingClass.EarleEells

open Surface.BandModel GateData

variable {g n : ℕ}

/-- The parameters in its band of a point of the half strip under a gate. -/
def bandArgs (q : (rose g n).Gate) (x v : ℝ) : unitInterval × unitInterval :=
  (projIcc 0 1 zero_le_one (if q.2 then x - (rose g n).lo q else 1 - (x - (rose g n).lo q)),
    projIcc 0 1 zero_le_one (if q.2 then 1 + v / 2 else -(v / 2)))

/-- The point of the band of a point of the half strip under a gate. -/
def bandPoint (q : (rose g n).Gate) (x v : ℝ) : ℂ × ℝ := loneBand g n q.1 (bandArgs q x v)

variable (g n) in
/-- The height to which a point of the sheet is pushed. -/
def pushedHeight (z : ℂ) : ℝ := push (depth g n z.re) (max 0 z.im)

variable (g n) in
/-- The point of the disc of a point of the sheet. -/
def onDisc (z : ℂ) : ℂ × ℝ := (discPoint g n z.re (max 0 (pushedHeight g n z)), 0)

/-- The image of a point above a gate. -/
def place (q : (rose g n).Gate) (z : ℂ) : ℂ × ℝ :=
  if 0 ≤ pushedHeight g n z then onDisc g n z else bandPoint q z.re (pushedHeight g n z)

variable (g n) in
open Classical in
/-- The image of a point of the sheet. -/
def sheetPlace (z : ℂ) : ℂ × ℝ :=
  if h : ∃ q, z.re ∈ (rose g n).interval q then place h.choose z else onDisc g n z

/-- The map of the gate surface into the band model. -/
def roseMap (p : (rose g n).Point) : ℂ × ℝ :=
  Sum.elim (fun q => sheetPlace g n q.2)
    (fun s => place s.2.choose (s.2.choose_spec.choose : ℝ)) p.val

/-- The parameters of a point under a gate, unclamped. -/
theorem coe_bandArgs {q : (rose g n).Gate} {x v : ℝ}
    (hx : x ∈ Icc ((rose g n).lo q) ((rose g n).hi q)) (hv : v ∈ Icc (-1 : ℝ) 0) :
    ((bandArgs q x v).1 : ℝ) =
        (if q.2 then x - (rose g n).lo q else 1 - (x - (rose g n).lo q)) ∧
      ((bandArgs q x v).2 : ℝ) = if q.2 then 1 + v / 2 else -(v / 2) := by
  have hhi : (rose g n).hi q = (rose g n).lo q + 1 := rfl
  rw [hhi] at hx
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hv
  constructor <;> simp only [bandArgs] <;> rw [projIcc_of_mem] <;>
    cases q.2 <;> simp <;> constructor <;> linarith

/-- Below the bottom of the half strips two paired gates meet. -/
theorem bandPoint_mate (q : (rose g n).Gate) (x : ℝ) :
    bandPoint ((rose g n).mate q) ((rose g n).shift q - x) (-1) = bandPoint q x (-1) := by
  obtain ⟨b, e⟩ := q
  rw [rose_shift]
  simp only [bandPoint, bandArgs]
  cases e <;> simp [gateStart] <;> ring_nf

/-- The top of the half strip under a gate is the gate on the circle. -/
theorem bandPoint_zero (hG : 0 < g + n) {q : (rose g n).Gate} {x : ℝ}
    (hx : x ∈ (rose g n).interval q) : bandPoint q x 0 = (discPoint g n x 0, (0 : ℝ)) := by
  rw [discPoint_ofReal hG (rose_mem_Icc g n hx)]
  have hx' : x ∈ Icc ((rose g n).lo q) ((rose g n).hi q) := Ioo_subset_Icc_self hx
  obtain ⟨h1, h2⟩ := coe_bandArgs hx' (show (0 : ℝ) ∈ Icc (-1) 0 by norm_num)
  obtain ⟨b, e⟩ := q
  cases e
  · have e2 : (bandArgs (g := g) (n := n) (b, false) x 0).2 = 0 := Subtype.ext (by simpa using h2)
    rw [bandPoint, ← Prod.mk.eta (p := bandArgs _ x 0), e2, loneBand_zero, h1]
    congr 1
    simp [gateStart]
  · have e2 : (bandArgs (g := g) (n := n) (b, true) x 0).2 = 1 := Subtype.ext (by simpa using h2)
    rw [bandPoint, ← Prod.mk.eta (p := bandArgs _ x 0), e2, loneBand_one, h1]
    congr 1
    simp [gateStart]

/-- Points under gates have one image only as they must. -/
theorem eq_or_mate_of_bandPoint_eq {q q' : (rose g n).Gate} {x x' v v' : ℝ}
    (hx : x ∈ (rose g n).interval q) (hx' : x' ∈ (rose g n).interval q')
    (hv : v ∈ Ico (-1 : ℝ) 0) (hv' : v' ∈ Ico (-1 : ℝ) 0)
    (h : bandPoint q x v = bandPoint q' x' v') :
    (q' = q ∧ x' = x ∧ v' = v) ∨
      (v = -1 ∧ v' = -1 ∧ q' = (rose g n).mate q ∧ x' = (rose g n).shift q - x) := by
  obtain ⟨b, e⟩ := q
  obtain ⟨b', e'⟩ := q'
  have hb : b = b' := by
    by_contra hne
    exact Set.disjoint_left.1 (disjoint_range_loneBand g n hne) (mem_range_self _) ⟨_, h.symm⟩
  subst hb
  have hp := injective_loneBand g n b h
  obtain ⟨a1, a2⟩ := coe_bandArgs (Ioo_subset_Icc_self hx) (Ico_subset_Icc_self hv)
  obtain ⟨a1', a2'⟩ := coe_bandArgs (Ioo_subset_Icc_self hx') (Ico_subset_Icc_self hv')
  rw [← hp, a1] at a1'
  rw [← hp, a2] at a2'
  obtain ⟨h3, h4⟩ := hv
  obtain ⟨h3', h4'⟩ := hv'
  cases e <;> cases e' <;> simp at a1' a2'
  · exact Or.inl ⟨rfl, by linarith, by linarith⟩
  · refine Or.inr ⟨by linarith, by linarith, rfl, ?_⟩
    rw [rose_shift]
    simp [gateStart] at a1' ⊢
    linarith
  · refine Or.inr ⟨by linarith, by linarith, rfl, ?_⟩
    rw [rose_shift]
    simp [gateStart] at a1' ⊢
    linarith
  · exact Or.inl ⟨rfl, by linarith, by linarith⟩

/-- A point under a gate is off the disc. -/
theorem bandPoint_notMem_range_disc {q : (rose g n).Gate} {x v : ℝ}
    (hx : x ∈ (rose g n).interval q) (hv : v ∈ Ico (-1 : ℝ) 0) :
    bandPoint q x v ∉ range disc := by
  intro h
  have h' : bandPoint q x v ∈ range (loneBand g n q.1) ∩ range disc := ⟨mem_range_self _, h⟩
  rw [range_loneBand_inter_range_disc] at h'
  obtain ⟨p, hp, he⟩ := h'
  obtain rfl := injective_loneBand g n q.1 he
  obtain ⟨-, a2⟩ := coe_bandArgs (Ioo_subset_Icc_self hx) (Ico_subset_Icc_self hv)
  obtain ⟨h3, h4⟩ := hv
  obtain ⟨b, e⟩ := q
  rcases hp with hp | hp <;> rw [hp] at a2 <;> cases e <;> simp at a2 <;> linarith

/-- The image of a point of the disc part lies in the disc. -/
theorem onDisc_mem (z : ℂ) : onDisc g n z ∈ range disc :=
  ⟨⟨_, mem_closedBall_zero_iff.2 (norm_discPoint_le (le_max_left _ _))⟩, rfl⟩

/-- The height pushed from a positive height is above the bottom. -/
theorem neg_one_lt_pushedHeight {z : ℂ} (hz : 0 < z.im) : -1 < pushedHeight g n z := by
  rw [pushedHeight, max_eq_right hz.le]
  exact neg_one_lt_push (depth_nonneg g n _) hz

/-- The edge goes to the bottom. -/
theorem pushedHeight_of_im_eq_zero {q : (rose g n).Gate} {z : ℂ}
    (hx : z.re ∈ (rose g n).interval q) (hz : z.im = 0) : pushedHeight g n z = -1 := by
  rw [pushedHeight, hz, max_self, push_zero ((depth_pos_iff g n).2 ⟨q, hx⟩)]

/-- The image of a point of a gate. -/
theorem place_of_im_eq_zero {q : (rose g n).Gate} {z : ℂ}
    (hx : z.re ∈ (rose g n).interval q) (hz : z.im = 0) : place q z = bandPoint q z.re (-1) := by
  rw [place, pushedHeight_of_im_eq_zero hx hz, if_neg (by norm_num)]

/-- Paired points of gates have one image. -/
theorem place_mate {q : (rose g n).Gate} {z : ℂ} (hx : z.re ∈ (rose g n).interval q)
    (hz : z.im = 0) :
    place ((rose g n).mate q) (((rose g n).shift q : ℂ) - z) = place q z := by
  rw [place_of_im_eq_zero (by simpa using (rose g n).shift_sub_mem hx) (by simpa using hz),
    place_of_im_eq_zero hx hz, ← bandPoint_mate q z.re]
  simp

/-- The map on the sheet. -/
theorem roseMap_sheetPoint (j : (rose g n).Sheet) {z : ℂ} (hz : 0 < z.im) :
    roseMap ((rose g n).sheetPoint j z) = sheetPlace g n z := by
  simp [roseMap, sheetPoint, hz]

/-- On the sheet over a gate the map is the image of the gate. -/
theorem sheetPlace_eq {q : (rose g n).Gate} {z : ℂ} (hx : z.re ∈ (rose g n).interval q) :
    sheetPlace g n z = place q z := by
  have h : ∃ q, z.re ∈ (rose g n).interval q := ⟨q, hx⟩
  rw [sheetPlace, dif_pos h, (rose g n).eq_of_mem (g := h.choose) (g' := q) rfl h.choose_spec hx]

/-- The map on a gate. -/
theorem roseMap_linePoint {q : (rose g n).Gate} {x : ℝ} (hx : x ∈ (rose g n).interval q) :
    roseMap ((rose g n).linePoint q x) = place q x := by
  have key : ∀ (s : Sym2 ((rose g n).Gate × ℝ)) (hs : (rose g n).IsLine s),
      s = s((q, x), ((rose g n).mate q, (rose g n).shift q - x)) →
      place hs.choose (hs.choose_spec.choose : ℝ) = place q x := by
    intro s hs e
    obtain ⟨hy, e'⟩ := hs.choose_spec.choose_spec
    set q' := hs.choose
    set y := hs.choose_spec.choose
    rcases Sym2.eq_iff.1 (e.symm.trans e') with ⟨h1, -⟩ | ⟨-, h2⟩
    · rw [Prod.mk.injEq] at h1
      rw [h1.1, h1.2]
    · rw [Prod.mk.injEq] at h2
      rw [← h2.1, ← h2.2]
      exact (congrArg (place _) (by push_cast; ring)).trans
        (place_mate (z := (x : ℂ)) (by simpa using hx) (by simp))
  unfold roseMap
  rw [linePoint, dif_pos hx]
  exact key _ _ rfl

/-- The map on the strip of a gate. -/
theorem roseMap_gateMap {q : (rose g n).Gate} {z : ℂ} (hx : z.re ∈ (rose g n).interval q) :
    roseMap ((rose g n).gateMap q z) =
      if 0 ≤ z.im then place q z
      else place ((rose g n).mate q) (((rose g n).shift q : ℂ) - z) := by
  rcases lt_trichotomy z.im 0 with h | h | h
  · rw [if_neg (not_le.2 h), gateMap_of_neg _ h, roseMap_sheetPoint _ (by simpa using h),
      sheetPlace_eq (q := (rose g n).mate q) (by simpa using (rose g n).shift_sub_mem hx)]
  · rw [if_pos h.ge, gateMap_of_zero _ h, roseMap_linePoint hx,
      show ((z.re : ℝ) : ℂ) = z from Complex.ext (by simp) (by simp [h])]
  · rw [if_pos h.le, gateMap_of_pos _ h, roseMap_sheetPoint _ h, sheetPlace_eq hx]

/-- The part on the disc is continuous where the pushed height is. -/
theorem continuousAt_onDisc (hG : 0 < g + n) {X : Type*} [TopologicalSpace X] {w : X → ℂ}
    (hw : Continuous w) {a : X} (h : ContinuousAt (fun b => pushedHeight g n (w b)) a) :
    ContinuousAt (fun b => onDisc g n (w b)) a := by
  have key : ∀ (k : ℝ → ℝ → ℂ), Continuous (fun p : ℝ × ℝ => (k p.1 (max 0 p.2), (0 : ℝ))) →
      ∀ (u v : X → ℝ), ContinuousAt u a → ContinuousAt v a →
        ContinuousAt (fun b => (k (u b) (max 0 (v b)), (0 : ℝ))) a :=
    fun k hk u v hu hv => hk.continuousAt.comp (hu.prodMk hv)
  have hk := (continuous_discPoint_comp (g := g) (n := n) hG continuous_fst continuous_snd).prodMk
    (continuous_const (y := (0 : ℝ)))
  simp only [onDisc]
  exact key (discPoint g n) hk (fun b => (w b).re) (fun b => pushedHeight g n (w b))
    (Complex.continuous_re.comp hw).continuousAt h

/-- The image above a gate is continuous on its strip. -/
theorem continuousOn_place (hG : 0 < g + n) (q : (rose g n).Gate) :
    ContinuousOn (place q) {z | z.re ∈ (rose g n).interval q} := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hh : Continuous fun z : {z : ℂ // z.re ∈ (rose g n).interval q} =>
      pushedHeight g n z := by
    refine continuous_iff_continuousAt.2 fun a => continuousAt_push
      ((continuous_depth g n).comp (Complex.continuous_re.comp continuous_subtype_val)).continuousAt
      (continuous_const.max (Complex.continuous_im.comp continuous_subtype_val)).continuousAt ?_
    exact Or.inl ((depth_pos_iff g n).2 ⟨q, a.2⟩)
  refine Continuous.if_le (continuous_iff_continuousAt.2 fun a =>
    continuousAt_onDisc hG continuous_subtype_val hh.continuousAt) ?_ continuous_const hh ?_
  · refine (loneBand g n q.1).continuous.comp
      ((continuous_projIcc.comp ?_).prodMk (continuous_projIcc.comp ?_))
    · cases q.2 <;>
        simp only [Bool.false_eq_true, ↓reduceIte, mem_ofPred_eq] <;> fun_prop
    · cases q.2 <;>
        simp only [Bool.false_eq_true, ↓reduceIte, mem_ofPred_eq] <;> fun_prop
  · intro a ha
    rw [← ha, bandPoint_zero hG a.2, onDisc, ← ha, max_self]

/-- The map is continuous. -/
theorem continuous_roseMap (hG : 0 < g + n) : Continuous (roseMap (g := g) (n := n)) := by
  set D := rose g n
  have hcomp : ∀ i (z : ℂ), z ∈ D.dom i → ContinuousAt (roseMap ∘ D.param i) z →
      ContinuousAt roseMap (D.param i z) := fun i z hz h => by
    have hmem : D.param i z ∈ (D.chart i).source := ⟨z, hz, rfl⟩
    rw [← D.chart_param hz] at h
    refine (h.comp ((D.chart i).continuousAt hmem)).congr ?_
    filter_upwards [(D.chart i).open_source.mem_nhds hmem] with p hp
    exact congrArg roseMap (D.param_chart hp)
  refine continuous_iff_continuousAt.2 fun p => ?_
  rcases D.exists_rep p with ⟨j, z, hz, rfl⟩ | ⟨q, x, hx, rfl⟩
  · refine hcomp (Sum.inl j) z hz ?_
    have hev : roseMap ∘ D.param (Sum.inl j) =ᶠ[𝓝 z] sheetPlace g n :=
      eventually_of_mem ((D.isOpen_dom (Sum.inl j)).mem_nhds hz) fun u hu =>
        roseMap_sheetPoint j hu
    refine ContinuousAt.congr ?_ hev.symm
    rcases (depth_nonneg g n z.re).eq_or_lt with hd | hd
    · have hh : ContinuousAt (pushedHeight g n) z := continuousAt_push
        ((continuous_depth g n).comp Complex.continuous_re).continuousAt
        (continuous_const.max Complex.continuous_im).continuousAt
        (Or.inr ⟨hd.symm, lt_max_of_lt_right hz⟩)
      have hpos : 0 < pushedHeight g n z := by
        rw [pushedHeight, ← hd, push_of_le (le_max_left _ _)]
        exact lt_max_of_lt_right hz
      refine (continuousAt_onDisc hG continuous_id hh).congr ?_
      filter_upwards [hh.eventually (lt_mem_nhds hpos)] with u hu
      unfold sheetPlace
      split_ifs
      · exact (if_pos hu.le).symm
      · rfl
    · obtain ⟨q, hq⟩ := (depth_pos_iff g n).1 hd
      have hU : {u : ℂ | u.re ∈ D.interval q} ∈ 𝓝 z :=
        (D.isOpen_dom (Sum.inr q)).mem_nhds hq
      refine ((continuousOn_place hG q).continuousAt hU).congr ?_
      filter_upwards [hU] with u hu
      exact (sheetPlace_eq hu).symm
  · have hzero : D.linePoint q x = D.param (Sum.inr q) (x : ℂ) :=
      (D.gateMap_of_zero (Complex.ofReal_im x)).symm
    rw [hzero]
    have hxdom : (x : ℂ) ∈ D.dom (Sum.inr q) := by simpa [GateData.dom] using hx
    refine hcomp _ _ hxdom (ContinuousOn.continuousAt (s := {z : ℂ | z.re ∈ D.interval q}) ?_
      ((D.isOpen_dom (Sum.inr q)).mem_nhds hxdom))
    refine ContinuousOn.congr ?_ fun z hz => roseMap_gateMap hz
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.if_le ((continuousOn_place hG q).domRestrict) ?_ continuous_const
      (Complex.continuous_im.comp continuous_subtype_val) fun a ha =>
        (place_mate a.2 ha.symm).symm
    exact (continuousOn_place hG (D.mate q)).comp_continuous
      (continuous_const.sub continuous_subtype_val) fun a => by
        change (((D.shift q : ℂ) - a).re) ∈ D.interval (D.mate q)
        simpa using D.shift_sub_mem a.2

/-- The image of a point of the sheet is in the disc or under a gate. -/
theorem sheetPlace_cases {z : ℂ} (hz : 0 < z.im) :
    (0 ≤ pushedHeight g n z ∧ sheetPlace g n z = onDisc g n z) ∨
      ∃ q, z.re ∈ (rose g n).interval q ∧ pushedHeight g n z ∈ Ioo (-1 : ℝ) 0 ∧
        sheetPlace g n z = bandPoint q z.re (pushedHeight g n z) := by
  rcases le_or_gt 0 (pushedHeight g n z) with h | h
  · refine Or.inl ⟨h, ?_⟩
    unfold sheetPlace
    split_ifs
    · exact if_pos h
    · rfl
  · have hd : 0 < depth g n z.re := by
      by_contra hd
      rw [pushedHeight, max_eq_right hz.le, push_of_le ((not_lt.1 hd).trans hz.le)] at h
      exact h.not_gt hz
    obtain ⟨q, hq⟩ := (depth_pos_iff g n).1 hd
    exact Or.inr ⟨q, hq, ⟨neg_one_lt_pushedHeight hz, h⟩,
      (sheetPlace_eq hq).trans (if_neg (not_le.2 h))⟩

/-- The map is injective. -/
theorem injective_roseMap (hG : 0 < g + n) : Injective (roseMap (g := g) (n := n)) := by
  have heq : ∀ z z' : ℂ, 0 < z.im → 0 < z'.im → z.re = z'.re →
      pushedHeight g n z = pushedHeight g n z' → z = z' := by
    intro z z' hz hz' hre h
    rw [pushedHeight, pushedHeight, max_eq_right hz.le, max_eq_right hz'.le, hre] at h
    exact Complex.ext hre ((strictMono_push (depth_nonneg g n _)).injective h)
  have hline : ∀ {q : (rose g n).Gate} {x : ℝ}, x ∈ (rose g n).interval q →
      roseMap ((rose g n).linePoint q x) = bandPoint q x (-1) := fun {q x} hx => by
    rw [roseMap_linePoint hx, place_of_im_eq_zero (by simpa using hx) (by simp),
      Complex.ofReal_re]
  have hm : (-1 : ℝ) ∈ Ico (-1 : ℝ) 0 := by norm_num
  intro p p' e
  rcases (rose g n).exists_rep p with ⟨j, z, hz, rfl⟩ | ⟨q, x, hx, rfl⟩ <;>
    rcases (rose g n).exists_rep p' with ⟨j', z', hz', rfl⟩ | ⟨q', x', hx', rfl⟩
  · rw [roseMap_sheetPoint _ hz, roseMap_sheetPoint _ hz'] at e
    obtain rfl : j = j' := Subsingleton.elim _ _
    congr 1
    rcases sheetPlace_cases (g := g) (n := n) hz with ⟨h, hp⟩ | ⟨q, hq, hv, hp⟩ <;>
      rcases sheetPlace_cases (g := g) (n := n) hz' with ⟨h', hp'⟩ | ⟨q', hq', hv', hp'⟩ <;>
      rw [hp, hp'] at e
    · obtain ⟨h1, h2⟩ := eq_of_discPoint_eq hG (le_max_left _ _) (le_max_left _ _)
        (congrArg Prod.fst e)
      rw [max_eq_right h, max_eq_right h'] at h2
      exact heq z z' hz hz' h1 h2
    · exact absurd (e ▸ onDisc_mem z)
        (bandPoint_notMem_range_disc hq' (Ioo_subset_Ico_self hv'))
    · exact absurd (e.symm ▸ onDisc_mem z')
        (bandPoint_notMem_range_disc hq (Ioo_subset_Ico_self hv))
    · rcases eq_or_mate_of_bandPoint_eq hq hq' (Ioo_subset_Ico_self hv)
        (Ioo_subset_Ico_self hv') e with ⟨-, h1, h2⟩ | ⟨h1, -⟩
      · exact (heq z' z hz' hz h1 h2).symm
      · exact absurd h1 hv.1.ne'
  · rw [roseMap_sheetPoint _ hz, hline hx'] at e
    rcases sheetPlace_cases (g := g) (n := n) hz with ⟨-, hp⟩ | ⟨q, hq, hv, hp⟩ <;> rw [hp] at e
    · exact absurd (e ▸ onDisc_mem z) (bandPoint_notMem_range_disc hx' hm)
    · rcases eq_or_mate_of_bandPoint_eq hq hx' (Ioo_subset_Ico_self hv) hm e with
        ⟨-, -, h⟩ | ⟨h, -⟩
      · exact absurd h.symm hv.1.ne'
      · exact absurd h hv.1.ne'
  · rw [roseMap_sheetPoint _ hz', hline hx] at e
    rcases sheetPlace_cases (g := g) (n := n) hz' with ⟨-, hp⟩ | ⟨q', hq', hv, hp⟩ <;>
      rw [hp] at e
    · exact absurd (e.symm ▸ onDisc_mem z') (bandPoint_notMem_range_disc hx hm)
    · rcases eq_or_mate_of_bandPoint_eq hx hq' hm (Ioo_subset_Ico_self hv) e with
        ⟨-, -, h⟩ | ⟨-, h, -⟩ <;> exact absurd h hv.1.ne'
  · rw [hline hx, hline hx'] at e
    rcases eq_or_mate_of_bandPoint_eq hx hx' hm hm e with ⟨h1, h2, -⟩ | ⟨-, -, h1, h2⟩
    · rw [h1, h2]
    · exact ((rose g n).linePoint_eq_iff hx hx').2 (Or.inr ⟨h1, h2⟩)

/-- The map goes into the band model. -/
theorem roseMap_mem (p : (rose g n).Point) : roseMap p ∈ loneCarrier g n := by
  have hband : ∀ q x v, bandPoint (g := g) (n := n) q x v ∈ loneCarrier g n := fun q x v =>
    Or.inr (mem_iUnion.2 ⟨_, mem_range_self _⟩)
  rcases (rose g n).exists_rep p with ⟨j, z, hz, rfl⟩ | ⟨q, x, hx, rfl⟩
  · rw [roseMap_sheetPoint _ hz]
    rcases sheetPlace_cases (g := g) (n := n) hz with ⟨-, hp⟩ | ⟨q, -, -, hp⟩ <;> rw [hp]
    · exact Or.inl (onDisc_mem z)
    · exact hband _ _ _
  · rw [roseMap_linePoint hx, place_of_im_eq_zero (by simpa using hx) (by simp)]
    exact hband _ _ _

end StableMappingClass.EarleEells
