import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.Topology.LocallyFinite
import Mathlib.Analysis.Normed.Module.Convex
import Canon.Topology.Homotopy.HomotopyExtension

open unitInterval Set Topology

namespace XTransport

section Glue

variable {Y Z ι : Type*}

open Classical in
/-- The map that is `f i` on `W i` (the index chosen among those whose set holds the point) and
`g` off all the `W i`. -/
noncomputable def glue (W : ι → Set Y) (f : ι → Y → Z) (g : Y → Z) (y : Y) : Z :=
  if h : ∃ i, y ∈ W i then f h.choose y else g y

/-- With pairwise disjoint `V i ⊇ W i` and `f i = g` on `V i \ W i`, the glued map is `f i` on
all of `V i`. -/
theorem glue_eq_of_mem {V W : ι → Set Y} (hWV : ∀ i, W i ⊆ V i)
    (hd : Pairwise fun i j => Disjoint (V i) (V j)) {f : ι → Y → Z} {g : Y → Z}
    (hfg : ∀ i, ∀ y ∈ V i, y ∉ W i → f i y = g y) {i : ι} {y : Y} (hy : y ∈ V i) :
    glue W f g y = f i y := by
  unfold glue
  split_ifs with h
  · have hj : y ∈ V h.choose := hWV _ h.choose_spec
    by_cases hji : h.choose = i
    · rw [hji]
    · exact absurd hy (Set.disjoint_left.mp (hd hji) hj)
  · exact (hfg i y hy (not_exists.mp h i)).symm

/-- Off all the `W i` the glued map is `g`. -/
theorem glue_eq_of_forall_notMem {W : ι → Set Y} {f : ι → Y → Z} {g : Y → Z} {y : Y}
    (hy : ∀ i, y ∉ W i) : glue W f g y = g y := by
  unfold glue
  rw [dif_neg]
  rintro ⟨i, hi⟩
  exact hy i hi

/-- Gluing finitely many maps `f i`, each continuous on a closed `V i`, the `V i` pairwise
disjoint, with a continuous `g`, along open `W i ⊆ V i` off which `f i` agrees with `g`: the
result is continuous. -/
theorem continuous_glue [TopologicalSpace Y] [TopologicalSpace Z] [Finite ι] {V W : ι → Set Y}
    (hV : ∀ i, IsClosed (V i))
    (hW : ∀ i, IsOpen (W i)) (hWV : ∀ i, W i ⊆ V i)
    (hd : Pairwise fun i j => Disjoint (V i) (V j)) {f : ι → Y → Z}
    (hf : ∀ i, ContinuousOn (f i) (V i)) {g : Y → Z} (hg : Continuous g)
    (hfg : ∀ i, ∀ y ∈ V i, y ∉ W i → f i y = g y) : Continuous (glue W f g) := by
  let C : Option ι → Set Y := fun o => o.elim (⋃ i, W i)ᶜ V
  refine LocallyFinite.continuous (f := C) (locallyFinite_of_finite C) ?_ ?_ ?_
  · refine Set.eq_univ_of_forall fun y => ?_
    by_cases h : ∃ i, y ∈ W i
    · obtain ⟨i, hi⟩ := h
      exact Set.mem_iUnion.mpr ⟨some i, hWV i hi⟩
    · exact Set.mem_iUnion.mpr ⟨none, by simpa [C] using h⟩
  · rintro (_ | i)
    · exact (isOpen_iUnion hW).isClosed_compl
    · exact hV i
  · rintro (_ | i)
    · refine hg.continuousOn.congr fun y hy => ?_
      have hy' : ∀ i, y ∉ W i := by simpa [C] using hy
      exact glue_eq_of_forall_notMem hy'
    · exact (hf i).congr fun y hy => glue_eq_of_mem hWV hd hfg hy

end Glue

section Line

/-- The point `(1 - s) t + s u` of the unit interval, on the segment from `t` to `u`. -/
def lineI (s t u : I) : I :=
  ⟨(1 - s) * t + s * u,
    ⟨by nlinarith [s.2.1, s.2.2, t.2.1, t.2.2, u.2.1, u.2.2],
      by nlinarith [s.2.1, s.2.2, t.2.1, t.2.2, u.2.1, u.2.2]⟩⟩

/-- The point on the segment depends continuously on the time and the two ends. -/
theorem continuous_lineI : Continuous fun q : I × I × I => lineI q.1 q.2.1 q.2.2 := by
  unfold lineI
  fun_prop

/-- At time `0` the segment is at its start. -/
theorem lineI_zero (t u : I) : lineI 0 t u = t := by
  ext
  simp [lineI]

/-- At time `1` the segment is at its end. -/
theorem lineI_one (t u : I) : lineI 1 t u = u := by
  ext
  simp [lineI]

/-- A segment with equal ends is constant. -/
theorem lineI_self (s t : I) : lineI s t t = t := by
  ext
  simp only [lineI]
  ring

/-- The segment from `t` to `0` at time `s` is `(1 - s) t`. -/
theorem lineI_zero_right (s t : I) : lineI s t 0 = σ s * t := by
  ext
  simp [lineI]

end Line

section Local

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The local model, as a statement about a set `S` of a real normed space: for every `c ∈ S`
and `r > 0`, with `K = S ∩ closedBall c r`, there is a continuous `ρ : K × I → K × I` with values
in `K × 0 ∪ {c} × I`, the identity there, and `ρ (v, t) = (v, 0)` when `‖v - c‖ = r`. -/
def BallCylinderRetraction (S : Set E) : Prop :=
  ∀ c ∈ S, ∀ r : ℝ, 0 < r →
    ∃ ρ : C(↥(S ∩ Metric.closedBall c r) × I, ↥(S ∩ Metric.closedBall c r) × I),
      (∀ p, (ρ p).2 = 0 ∨ ((ρ p).1 : E) = c) ∧
      (∀ p : ↥(S ∩ Metric.closedBall c r) × I, (p.2 = 0 ∨ (p.1 : E) = c) → ρ p = p) ∧
      (∀ p : ↥(S ∩ Metric.closedBall c r) × I, ‖(p.1 : E) - c‖ = r → ρ p = (p.1, 0))

omit [NormedSpace ℝ E] in
/-- The local retraction as a map of `E × I`, continuous on `K × I`, with its properties stated
at the points of `K × I`. -/
theorem BallCylinderRetraction.exists_fun {S : Set E} (h : BallCylinderRetraction S) {c : E}
    (hc : c ∈ S) {r : ℝ} (hr : 0 < r) :
    ∃ ρ : E × I → E × I, ContinuousOn ρ ((S ∩ Metric.closedBall c r) ×ˢ univ) ∧
      ∀ q : E × I, q.1 ∈ S ∩ Metric.closedBall c r →
        (ρ q).1 ∈ S ∩ Metric.closedBall c r ∧ ((ρ q).2 = 0 ∨ (ρ q).1 = c) ∧
        ((q.2 = 0 ∨ q.1 = c) → ρ q = q) ∧ (‖q.1 - c‖ = r → ρ q = (q.1, 0)) := by
  classical
  obtain ⟨ρ, h1, h2, h3⟩ := h c hc r hr
  let K := S ∩ Metric.closedBall c r
  let ρ' : E × I → E × I := fun q =>
    if hq : q.1 ∈ K then (((ρ (⟨q.1, hq⟩, q.2)).1 : E), (ρ (⟨q.1, hq⟩, q.2)).2) else q
  have hval : ∀ q : E × I, ∀ hq : q.1 ∈ K,
      ρ' q = (((ρ (⟨q.1, hq⟩, q.2)).1 : E), (ρ (⟨q.1, hq⟩, q.2)).2) := fun q hq => by
    simp only [ρ', dif_pos hq]
  refine ⟨ρ', ?_, fun q hq => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    let ψ : ↥(K ×ˢ (univ : Set I)) → ↥K × I := fun q => (⟨(q : E × I).1, q.2.1⟩, (q : E × I).2)
    have hψ : Continuous ψ :=
      (continuous_subtype_val.fst.subtype_mk _).prodMk continuous_subtype_val.snd
    have hc' : Continuous fun q => (((ρ (ψ q)).1 : E), (ρ (ψ q)).2) :=
      (continuous_subtype_val.comp (continuous_fst.comp (ρ.continuous.comp hψ))).prodMk
        (continuous_snd.comp (ρ.continuous.comp hψ))
    refine hc'.congr fun q => ?_
    rw [Set.domRestrict_apply, hval _ q.2.1]
  · rw [hval q hq]
    refine ⟨(ρ (⟨q.1, hq⟩, q.2)).1.2, h1 (⟨q.1, hq⟩, q.2), fun hA => ?_, fun hs => ?_⟩
    · rw [h2 _ hA]
    · rw [h3 _ hs]

end Local

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] {J : ModelWithCorners ℝ E H}

/-- Chart transfer and gluing: for a finite set `B` of a Hausdorff space charted on a model with
corners `J` whose range is convex and satisfies the local model, there is a deformation
`D : I × (M × I) → M × I` of the identity, fixing the free mapping cylinder
`A = M × 0 ∪ B × I` at all times, whose end takes values in `A`: a strong deformation retraction
of `M × I` onto `A`. -/
theorem freeMappingCylinder_sdr (hconv : Convex ℝ (range J))
    (hρ : BallCylinderRetraction (range J)) {B : Set M} (hB : B.Finite) :
    ∃ D : C(I × (M × I), M × I), (∀ p, D (0, p) = p) ∧
      (∀ s, ∀ p ∈ B.freeMappingCylinder, D (s, p) = p) ∧
      (∀ p, D (1, p) ∈ B.freeMappingCylinder) := by
  classical
  obtain ⟨U, hU, hUd⟩ := hB.t2_separation
  have hrad : ∀ b : M, ∃ r > 0, range J ∩ Metric.closedBall (extChartAt J b b) r ⊆
      (extChartAt J b).target ∩ (extChartAt J b).symm ⁻¹' U b := by
    intro b
    have h1 : (extChartAt J b).target ∈ 𝓝[range J] (extChartAt J b b) :=
      extChartAt_target_mem_nhdsWithin b
    have h2 : (extChartAt J b).symm ⁻¹' U b ∈ 𝓝[range J] (extChartAt J b b) := by
      have h2' : (extChartAt J b).symm ⁻¹' U b ∈
          𝓝[(extChartAt J b).symm ⁻¹' univ ∩ range J] (extChartAt J b b) :=
        extChartAt_preimage_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds ((hU b).2.mem_nhds (hU b).1))
      simpa using h2'
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp (Filter.inter_mem h1 h2)
    refine ⟨ε / 2, by positivity, fun v hv => hsub ⟨?_, hv.1⟩⟩
    exact Metric.closedBall_subset_ball (by linarith) hv.2
  choose r hr hrsub using hrad
  have hcmem : ∀ b : M, extChartAt J b b ∈ range J := fun b =>
    extChartAt_target_subset_range b ((extChartAt J b).map_source (mem_extChartAt_source b))
  choose ρ hρc hρp using fun b => hρ.exists_fun (hcmem b) (hr b)
  let K : M → Set E := fun b => range J ∩ Metric.closedBall (extChartAt J b b) (r b)
  let V : M → Set M := fun b => (extChartAt J b).source ∩ extChartAt J b ⁻¹' K b
  let W : M → Set M := fun b =>
    (extChartAt J b).source ∩ extChartAt J b ⁻¹' Metric.ball (extChartAt J b b) (r b)
  have hKconv : ∀ b, Convex ℝ (K b) := fun b => hconv.inter (convex_closedBall _ _)
  have hVeq : ∀ b, V b = (extChartAt J b).symm '' K b := by
    intro b
    ext m
    constructor
    · rintro ⟨hm, hmK⟩
      exact ⟨_, hmK, (extChartAt J b).left_inv hm⟩
    · rintro ⟨v, hv, rfl⟩
      have hvt := (hrsub b hv).1
      refine ⟨(extChartAt J b).map_target hvt, ?_⟩
      show extChartAt J b ((extChartAt J b).symm v) ∈ K b
      rw [(extChartAt J b).right_inv hvt]
      exact hv
  have hVclosed : ∀ b, IsClosed (V b) := by
    intro b
    rw [hVeq b]
    refine (((isCompact_closedBall _ _).inter_left J.isClosed_range).image_of_continuousOn
      ((continuousOn_extChartAt_symm b).mono fun v hv => (hrsub b hv).1)).isClosed
  have hWopen : ∀ b, IsOpen (W b) := fun b =>
    (continuousOn_extChartAt b).isOpen_inter_preimage (isOpen_extChartAt_source b)
      Metric.isOpen_ball
  have hWV : ∀ b, W b ⊆ V b := fun b m hm =>
    ⟨hm.1, extChartAt_target_subset_range b ((extChartAt J b).map_source hm.1),
      Metric.ball_subset_closedBall hm.2⟩
  have hVU : ∀ b, V b ⊆ U b := fun b m hm => by
    have h := (hrsub b hm.2).2
    rw [Set.mem_preimage, (extChartAt J b).left_inv hm.1] at h
    exact h
  have hbW : ∀ b, b ∈ W b := fun b => ⟨mem_extChartAt_source b, Metric.mem_ball_self (hr b)⟩
  have hsphere : ∀ b m, m ∈ V b → m ∉ W b →
      ‖extChartAt J b m - extChartAt J b b‖ = r b := by
    intro b m hm hmW
    have h1 : dist (extChartAt J b m) (extChartAt J b b) ≤ r b := hm.2.2
    have h2 : ¬ dist (extChartAt J b m) (extChartAt J b b) < r b := fun h => hmW ⟨hm.1, h⟩
    rw [← dist_eq_norm]
    exact le_antisymm h1 (not_lt.mp h2)
  let f : M → I × (M × I) → M × I := fun b q =>
    ((extChartAt J b).symm ((1 - (q.1 : ℝ)) • extChartAt J b q.2.1 +
        (q.1 : ℝ) • (ρ b (extChartAt J b q.2.1, q.2.2)).1),
      lineI q.1 q.2.2 (ρ b (extChartAt J b q.2.1, q.2.2)).2)
  let g : I × (M × I) → M × I := fun q => (q.2.1, σ q.1 * q.2.2)
  let V' : B → Set (I × (M × I)) := fun i => (fun q => q.2.1) ⁻¹' V i
  let W' : B → Set (I × (M × I)) := fun i => (fun q => q.2.1) ⁻¹' W i
  let f' : B → I × (M × I) → M × I := fun i => f i
  have hcombK : ∀ b, ∀ q : I × (M × I), q.2.1 ∈ V b →
      (1 - (q.1 : ℝ)) • extChartAt J b q.2.1 + (q.1 : ℝ) • (ρ b (extChartAt J b q.2.1, q.2.2)).1
        ∈ K b := fun b q hq =>
    hKconv b hq.2 (hρp b (extChartAt J b q.2.1, q.2.2) hq.2).1 (sub_nonneg.2 q.1.2.2) q.1.2.1
      (by ring)
  have hfc : ∀ b, ContinuousOn (f b) ((fun q : I × (M × I) => q.2.1) ⁻¹' V b) := by
    intro b
    have hv : ContinuousOn (fun q : I × (M × I) => extChartAt J b q.2.1)
        ((fun q : I × (M × I) => q.2.1) ⁻¹' V b) :=
      (continuousOn_extChartAt b).comp continuous_snd.fst.continuousOn (fun q hq => hq.1)
    have hvt : ContinuousOn (fun q : I × (M × I) => (extChartAt J b q.2.1, q.2.2))
        ((fun q : I × (M × I) => q.2.1) ⁻¹' V b) :=
      hv.prodMk continuous_snd.snd.continuousOn
    have hw : ContinuousOn (fun q : I × (M × I) => ρ b (extChartAt J b q.2.1, q.2.2))
        ((fun q : I × (M × I) => q.2.1) ⁻¹' V b) :=
      (hρc b).comp hvt (fun q hq => ⟨hq.2, trivial⟩)
    have hs : Continuous fun q : I × (M × I) => (q.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have hcomb : ContinuousOn (fun q : I × (M × I) => (1 - (q.1 : ℝ)) • extChartAt J b q.2.1 +
        (q.1 : ℝ) • (ρ b (extChartAt J b q.2.1, q.2.2)).1)
        ((fun q : I × (M × I) => q.2.1) ⁻¹' V b) :=
      ((continuous_const.sub hs).continuousOn.smul hv).add
        (hs.continuousOn.smul (continuous_fst.comp_continuousOn hw))
    refine ContinuousOn.prodMk ?_ ?_
    · exact (continuousOn_extChartAt_symm b).comp hcomb
        (fun q hq => (hrsub b (hcombK b q hq)).1)
    · exact continuous_lineI.comp_continuousOn (continuous_fst.continuousOn.prodMk
        (continuous_snd.snd.continuousOn.prodMk (continuous_snd.comp_continuousOn hw)))
  have hg : Continuous g := continuous_snd.fst.prodMk
    ((continuous_symm.comp continuous_fst).mul continuous_snd.snd)
  have hfg : ∀ i : B, ∀ q ∈ V' i, q ∉ W' i → f' i q = g q := by
    rintro i ⟨s, m, t⟩ hq hqW
    have hs := hsphere i m hq hqW
    have hρs := (hρp (i : M) (extChartAt J (i : M) m, t) hq.2).2.2.2 hs
    simp only [f', f, g, hρs, lineI_zero_right]
    rw [Convex.combo_self (by ring), (extChartAt J (i : M)).left_inv hq.1]
  have hd : Pairwise fun i j : B => Disjoint (V' i) (V' j) := by
    intro i j hij
    have hU' : Disjoint (U i) (U j) := hUd i.2 j.2 (Subtype.coe_ne_coe.mpr hij)
    exact Set.disjoint_left.mpr fun q hq hq' =>
      Set.disjoint_left.mp hU' (hVU i hq) (hVU j hq')
  have : Finite B := hB.to_subtype
  have hcont : Continuous (glue W' f' g) :=
    continuous_glue (V := V') (W := W') (f := f')
      (fun i => (hVclosed i).preimage continuous_snd.fst)
      (fun i => (hWopen i).preimage continuous_snd.fst) (fun i q hq => hWV i hq) hd
      (fun i => hfc i) hg hfg
  have hmemV : ∀ i : B, ∀ q, q ∈ V' i → glue W' f' g q = f i q := fun i q hq =>
    glue_eq_of_mem (V := V') (W := W') (f := f') (fun i q hq => hWV i hq) hd hfg hq
  have hout : ∀ q, (∀ i : B, q ∉ W' i) → glue W' f' g q = g q := fun q hq =>
    glue_eq_of_forall_notMem hq
  refine ⟨⟨glue W' f' g, hcont⟩, fun p => ?_, fun s p hp => ?_, fun p => ?_⟩
  · obtain ⟨m, t⟩ := p
    show glue W' f' g (0, (m, t)) = (m, t)
    by_cases h : ∃ i : B, ((0 : I), (m, t)) ∈ W' i
    · obtain ⟨i, hi⟩ := h
      have hmV : m ∈ V i := hWV i hi
      rw [hmemV i _ hmV]
      simp only [f, lineI_zero, Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
      rw [(extChartAt J (i : M)).left_inv hmV.1]
    · rw [hout _ (not_exists.mp h)]
      simp [g]
  · obtain ⟨m, t⟩ := p
    show glue W' f' g (s, (m, t)) = (m, t)
    rcases hp with ⟨-, ht0⟩ | ⟨hmB, -⟩
    · have ht : t = 0 := ht0
      subst ht
      by_cases h : ∃ i : B, (s, (m, (0 : I))) ∈ W' i
      · obtain ⟨i, hi⟩ := h
        have hmV : m ∈ V i := hWV i hi
        rw [hmemV i _ hmV]
        have hfix := (hρp (i : M) (extChartAt J (i : M) m, 0) hmV.2).2.2.1 (Or.inl rfl)
        simp only [f, hfix, lineI_self]
        rw [Convex.combo_self (by ring), (extChartAt J (i : M)).left_inv hmV.1]
      · rw [hout _ (not_exists.mp h)]
        simp [g]
    · have hmV : m ∈ V m := hWV m (hbW m)
      rw [hmemV ⟨m, hmB⟩ (s, (m, t)) hmV]
      have hfix := (hρp m (extChartAt J m m, t) hmV.2).2.2.1 (Or.inr rfl)
      simp only [f, hfix, lineI_self]
      rw [Convex.combo_self (by ring), extChartAt_to_inv]
  · obtain ⟨m, t⟩ := p
    show glue W' f' g (1, (m, t)) ∈ B.freeMappingCylinder
    by_cases h : ∃ i : B, ((1 : I), (m, t)) ∈ W' i
    · obtain ⟨i, hi⟩ := h
      have hmV : m ∈ V i := hWV i hi
      rw [hmemV i _ hmV]
      have hA := (hρp (i : M) (extChartAt J (i : M) m, t) hmV.2).2.1
      simp only [f, lineI_one, Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
      rcases hA with h0 | hc
      · exact Or.inl ⟨trivial, h0⟩
      · refine Or.inr ⟨?_, trivial⟩
        show (extChartAt J (i : M)).symm (ρ i (extChartAt J (i : M) m, t)).1 ∈ B
        rw [hc, extChartAt_to_inv]
        exact i.2
    · rw [hout _ (not_exists.mp h)]
      exact Or.inl ⟨trivial, by simp [g]⟩

end Chart

end XTransport
