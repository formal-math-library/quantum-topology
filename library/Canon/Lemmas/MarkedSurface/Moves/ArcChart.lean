/-
A chart which straightens an arc of a set that is locally a line.
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.Outermost
import Canon.Lemmas.MarkedSurface.TriangleSector

/-!
# Straightening an arc of a line-like set in a chart

Let `K` be a subset of a Hausdorff space which is a line in a planar chart at each point of an
arc `γ ⊆ K`, and let `γ` lie in an open set `V` inside the domain of one planar chart.  Then the
arc can be continued inside `K ∩ V` beyond both end points and, once arcs of the plane can be
straightened, there is a planar chart with domain inside `V` in which `K` is the real axis and
`γ` a segment of it.

## Main results

* `MarkedSurface.exists_extension_right`, `MarkedSurface.exists_extension`: a path on `K` is
  continued beyond an end point at which `K` is a line.
* `MarkedSurface.exists_chart_segment_of`: the straightening chart, from the straightening of
  arcs of the plane as a hypothesis.
-/

open Set Topology

namespace MarkedSurface

variable {X : Type*} [TopologicalSpace X]

/-- **Continuing a path on a line-like set.**  Let `g` be continuous and injective on `[a, b]`
with values in `K`, and let `K` be a line in a planar chart at `g b`.  Then `g` extends to a path
on `K`, continuous and injective on `[a, b + 1]`, whose new part lies in a given neighbourhood
`W` of `g b`. -/
theorem exists_extension_right [T2Space X] {K W : Set X} {g : ℝ → X} {a b : ℝ} (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) (hinj : InjOn g (Icc a b)) (hgK : ∀ t ∈ Icc a b, g t ∈ K)
    (hb : PlanarAt K (g b) {z | z.im = 0}) (hW : IsOpen W) (hbW : g b ∈ W) :
    ∃ G : ℝ → X, ContinuousOn G (Icc a (b + 1)) ∧ InjOn G (Icc a (b + 1)) ∧
      EqOn G g (Icc a b) ∧ (∀ t ∈ Icc a (b + 1), G t ∈ K) ∧ ∀ t ∈ Icc b (b + 1), G t ∈ W := by
  obtain ⟨ψ, hbψ, hψ0, hψK⟩ := hb
  rw [image_inter_source_eq_iff] at hψK
  have hbmem : b ∈ Icc a b := right_mem_Icc.2 hab.le
  -- a last piece of the path inside the chart and `W`
  have hU₁ : IsOpen (ψ.source ∩ W) := ψ.open_source.inter hW
  have hnhds : g ⁻¹' (ψ.source ∩ W) ∈ 𝓝[Icc a b] b :=
    (hg b hbmem).preimage_mem_nhdsWithin (hU₁.mem_nhds ⟨hbψ, hbW⟩)
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhdsWithin_iff.1 hnhds
  set t₀ : ℝ := max a (b - ε / 2) with ht₀
  have hat₀ : a ≤ t₀ := le_max_left _ _
  have ht₀b : t₀ < b := max_lt hab (by linarith)
  have hsub₀ : Icc t₀ b ⊆ Icc a b := Icc_subset_Icc hat₀ le_rfl
  have hlast : ∀ t ∈ Icc t₀ b, g t ∈ ψ.source ∩ W := fun t ht => hεsub ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2, le_max_right a (b - ε / 2)], hsub₀ ht⟩
  have him : ∀ t ∈ Icc t₀ b, (ψ (g t)).im = 0 := fun t ht =>
    (hψK _ (hlast t ht).1).1 (hgK t (hsub₀ ht))
  -- the real coordinate of the last piece
  set u : ℝ → ℝ := fun t => (ψ (g t)).re with hu
  have huc : ContinuousOn u (Icc t₀ b) :=
    Complex.continuous_re.comp_continuousOn
      (ψ.continuousOn.comp (hg.mono hsub₀) fun t ht => (hlast t ht).1)
  have hub : u b = 0 := by simp [hu, hψ0]
  have hune : ∀ t ∈ Ico t₀ b, u t ≠ 0 := by
    intro t ht h0
    have htI : t ∈ Icc t₀ b := ⟨ht.1, ht.2.le⟩
    have e1 : ψ (g t) = ψ (g b) := by
      rw [hψ0]
      exact Complex.ext h0 (him t htI)
    have e2 := hinj (hsub₀ htI) hbmem (ψ.injOn (hlast t htI).1 hbψ e1)
    exact absurd e2 ht.2.ne
  -- the sign of the side from which the path arrives
  obtain ⟨s, hs, hsu⟩ : ∃ s : ℝ, s ^ 2 = 1 ∧ ∀ t ∈ Ico t₀ b, s * u t < 0 := by
    have hsign : ∀ σ : ℝ, σ ^ 2 = 1 → σ * u t₀ < 0 → ∀ t ∈ Ico t₀ b, σ * u t < 0 := by
      intro σ hσ h0 t ht
      by_contra hpos
      have hc' : ContinuousOn (fun r => σ * u r) (Icc t₀ t) :=
        (continuousOn_const.mul huc).mono (Icc_subset_Icc le_rfl ht.2.le)
      obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc ht.1 hc'
        (show (0 : ℝ) ∈ Icc (σ * u t₀) (σ * u t) from ⟨h0.le, not_lt.1 hpos⟩)
      have hσ0 : σ ≠ 0 := by
        rintro rfl
        norm_num at hσ
      exact hune r ⟨hr.1, hr.2.trans_lt ht.2⟩ ((mul_eq_zero.1 hr0).resolve_left hσ0)
    rcases lt_or_gt_of_ne (hune t₀ ⟨le_rfl, ht₀b⟩) with h | h
    · exact ⟨1, by norm_num, hsign 1 (by norm_num) (by simpa using h)⟩
    · exact ⟨-1, by norm_num, hsign (-1) (by norm_num) (by simpa using h)⟩
  -- room for the new piece off the rest of the path
  have hcomp : IsCompact (g '' Icc a t₀) :=
    isCompact_Icc.image_of_continuousOn (hg.mono (Icc_subset_Icc le_rfl ht₀b.le))
  have hbrest : g b ∉ g '' Icc a t₀ := by
    rintro ⟨t, ht, hte⟩
    have := hinj (Icc_subset_Icc le_rfl ht₀b.le ht) hbmem hte
    linarith [ht.2]
  have hU₂ : IsOpen (ψ.source ∩ W ∩ (g '' Icc a t₀)ᶜ) := hU₁.inter hcomp.isClosed.isOpen_compl
  have hopen := ψ.isOpen_inter_preimage_symm hU₂
  have h0mem : (0 : ℂ) ∈ ψ.target ∩ ψ.symm ⁻¹' (ψ.source ∩ W ∩ (g '' Icc a t₀)ᶜ) := by
    rw [← hψ0]
    refine ⟨ψ.map_source hbψ, ?_⟩
    rw [mem_preimage, ψ.left_inv hbψ]
    exact ⟨⟨hbψ, hbW⟩, hbrest⟩
  obtain ⟨ρ', hρ', hρ'sub⟩ := Metric.isOpen_iff.1 hopen 0 h0mem
  set ρ : ℝ := ρ' / 2 with hρ
  have hρpos : 0 < ρ := by positivity
  have hsabs : |s| = 1 := by
    have : |s| ^ 2 = 1 := by rw [sq_abs]; exact hs
    nlinarith [abs_nonneg s]
  have hnew : ∀ t ∈ Icc b (b + 1), ((s * ρ * (t - b) : ℝ) : ℂ) ∈
      ψ.target ∩ ψ.symm ⁻¹' (ψ.source ∩ W ∩ (g '' Icc a t₀)ᶜ) := by
    intro t ht
    refine hρ'sub ?_
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      hsabs, one_mul, abs_of_pos hρpos, abs_of_nonneg (by linarith [ht.1])]
    have : ρ * (t - b) ≤ ρ * 1 := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hρpos.le
    linarith
  refine ⟨fun t => if t ≤ b then g t else ψ.symm ((s * ρ * (t - b) : ℝ) : ℂ), ?_, ?_, ?_, ?_, ?_⟩
  · -- continuity
    have h1 : ContinuousOn (fun t => if t ≤ b then g t else ψ.symm ((s * ρ * (t - b) : ℝ) : ℂ))
        (Icc a b) := hg.congr fun t ht => by simp [ht.2]
    have h2 : ContinuousOn (fun t => if t ≤ b then g t else ψ.symm ((s * ρ * (t - b) : ℝ) : ℂ))
        (Icc b (b + 1)) := by
      have hc : ContinuousOn (fun t : ℝ => ψ.symm ((s * ρ * (t - b) : ℝ) : ℂ)) (Icc b (b + 1)) :=
        ψ.symm.continuousOn.comp (by fun_prop) fun t ht => (hnew t ht).1
      refine hc.congr fun t ht => ?_
      rcases eq_or_lt_of_le ht.1 with h | h
      · subst h
        simp [← hψ0, ψ.left_inv hbψ]
      · simp [not_le.2 h]
    have := h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc hab.le (by linarith)] at this
  · -- injectivity
    have hcross : ∀ t ∈ Icc a b, ∀ t', b < t' → t' ≤ b + 1 →
        g t ≠ ψ.symm ((s * ρ * (t' - b) : ℝ) : ℂ) := by
      intro t ht t' ht' ht'' heq
      have hn := hnew t' ⟨ht'.le, ht''⟩
      have hg2 : g t ∈ ψ.source ∩ W ∩ (g '' Icc a t₀)ᶜ := heq ▸ hn.2
      have htt₀ : t₀ < t := by
        by_contra hle
        exact hg2.2 ⟨t, ⟨ht.1, not_lt.1 hle⟩, rfl⟩
      have hval : ψ (g t) = ((s * ρ * (t' - b) : ℝ) : ℂ) := by rw [heq, ψ.right_inv hn.1]
      have hre : u t = s * ρ * (t' - b) := by simp [hu, hval]
      have hle : s * u t ≤ 0 := by
        rcases eq_or_lt_of_le ht.2 with h | h
        · rw [h, hub, mul_zero]
        · exact (hsu t ⟨htt₀.le, h⟩).le
      have hpos : 0 < ρ * (t' - b) := mul_pos hρpos (by linarith)
      have : s * u t = ρ * (t' - b) := by
        rw [hre]
        linear_combination (ρ * (t' - b)) * hs
      linarith
    intro t ht t' ht' heq
    simp only at heq
    by_cases h : t ≤ b <;> by_cases h' : t' ≤ b
    · simp only [h, h', if_true] at heq
      exact hinj ⟨ht.1, h⟩ ⟨ht'.1, h'⟩ heq
    · simp only [h, h', if_true, if_false] at heq
      exact absurd heq (hcross t ⟨ht.1, h⟩ t' (not_le.1 h') ht'.2)
    · simp only [h, h', if_true, if_false] at heq
      exact absurd heq.symm (hcross t' ⟨ht'.1, h'⟩ t (not_le.1 h) ht.2)
    · simp only [h, h', if_false] at heq
      have e1 := ψ.symm.injOn (hnew t ⟨(not_le.1 h).le, ht.2⟩).1
        (hnew t' ⟨(not_le.1 h').le, ht'.2⟩).1 heq
      have e2 : s * ρ * (t - b) = s * ρ * (t' - b) := by exact_mod_cast e1
      have hsρ : s * ρ ≠ 0 := by
        refine mul_ne_zero ?_ hρpos.ne'
        rintro rfl
        norm_num at hs
      linarith [mul_left_cancel₀ hsρ e2]
  · intro t ht
    simp [ht.2]
  · intro t ht
    by_cases h : t ≤ b
    · simp only [h, if_true]
      exact hgK t ⟨ht.1, h⟩
    · simp only [h, if_false]
      have hn := hnew t ⟨(not_le.1 h).le, ht.2⟩
      refine (hψK _ hn.2.1.1).2 ?_
      rw [ψ.right_inv hn.1]
      simp
  · intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h
      simpa using hbW
    · simp only [not_le.2 h, if_false]
      exact (hnew t ht).2.1.2

/-- **Continuing a path on a line-like set at both ends.**  Let `g` be continuous and injective
on `[0, 1]` with values in `K`, and let `K` be a line in a planar chart at `g 0` and at `g 1`.
Then `g` extends to a path on `K`, continuous and injective on `[-1, 2]`, whose new parts lie in
a given open set `W` around the two end points. -/
theorem exists_extension [T2Space X] {K W : Set X} {g : ℝ → X}
    (hg : ContinuousOn g (Icc 0 1)) (hinj : InjOn g (Icc 0 1)) (hgK : ∀ t ∈ Icc (0 : ℝ) 1, g t ∈ K)
    (h0 : PlanarAt K (g 0) {z | z.im = 0}) (h1 : PlanarAt K (g 1) {z | z.im = 0})
    (hW : IsOpen W) (h0W : g 0 ∈ W) (h1W : g 1 ∈ W) :
    ∃ G : ℝ → X, ContinuousOn G (Icc (-1) 2) ∧ InjOn G (Icc (-1) 2) ∧ EqOn G g (Icc 0 1) ∧
      (∀ t ∈ Icc (-1 : ℝ) 2, G t ∈ K) ∧ (∀ t ∈ Icc (-1 : ℝ) 0, G t ∈ W) ∧
      ∀ t ∈ Icc (1 : ℝ) 2, G t ∈ W := by
  obtain ⟨G₁, hG₁c, hG₁i, hG₁g, hG₁K, hG₁W⟩ :=
    exists_extension_right zero_lt_one hg hinj hgK h1 hW h1W
  have e12 : (1 : ℝ) + 1 = 2 := by norm_num
  rw [e12] at hG₁c hG₁i hG₁K hG₁W
  have hneg : MapsTo (fun t : ℝ => -t) (Icc (-2) 0) (Icc 0 2) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h00 : G₁ 0 = g 0 := hG₁g ⟨le_rfl, zero_le_one⟩
  obtain ⟨G₂, hG₂c, hG₂i, hG₂g, hG₂K, hG₂W⟩ :=
    exists_extension_right (K := K) (W := W) (g := fun t => G₁ (-t)) (a := -2) (b := 0)
      (by norm_num) (hG₁c.comp (by fun_prop) hneg)
      (fun s hs t ht hst => neg_injective (hG₁i (hneg hs) (hneg ht) hst))
      (fun t ht => hG₁K _ (hneg ht)) (by simpa [h00] using h0) hW (by simpa [h00] using h0W)
  have e01 : (0 : ℝ) + 1 = 1 := by norm_num
  rw [e01] at hG₂c hG₂i hG₂K hG₂W
  have hneg' : MapsTo (fun t : ℝ => -t) (Icc (-1) 2) (Icc (-2) 1) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hG₂1 : ∀ t ∈ Icc (0 : ℝ) 2, G₂ (-t) = G₁ t := fun t ht => by
    have := hG₂g (show -t ∈ Icc (-2 : ℝ) 0 from ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    simpa using this
  refine ⟨fun t => G₂ (-t), hG₂c.comp (by fun_prop) hneg',
    fun s hs t ht hst => neg_injective (hG₂i (hneg' hs) (hneg' ht) hst), fun t ht => ?_,
    fun t ht => hG₂K _ (hneg' ht), fun t ht => hG₂W _ ⟨by linarith [ht.2], by linarith [ht.1]⟩,
    fun t ht => ?_⟩
  · show G₂ (-t) = g t
    rw [hG₂1 t ⟨ht.1, by linarith [ht.2]⟩]
    exact hG₁g ht
  · show G₂ (-t) ∈ W
    rw [hG₂1 t ⟨by linarith [ht.1], ht.2⟩]
    exact hG₁W t ht

/-- **The straightening chart of an arc of a line-like set**, from the straightening of arcs of
the plane (hypothesis `hSTR`).  Let the arc `γ` from `c` to `d` lie in `K` and in the open set
`V`, which lies in the domain of a planar chart, and let `K` be a line in a planar chart at each
point of `γ`.  Then there is a planar chart `φ` with domain inside `V` and containing `γ`, in
which `K` is the real axis and `γ` is the segment from `φ c = a` to `φ d = b`, `a < b`. -/
theorem exists_chart_segment_of [T2Space X]
    (hSTR : ∀ {γ γ' : Set ℂ} {c d c' d' : ℂ}, Jordan.IsArc γ c d → Jordan.IsArc γ' c' d' →
      γ ⊆ γ' \ {c', d'} → ∃ h : ℂ ≃ₜ ℂ, h c = -1 ∧ h d = 1 ∧ h '' γ = segment ℝ (-1 : ℂ) 1)
    {K V γ : Set X} {c d : X} (hV : IsOpen V)
    (hchart : ∃ e : OpenPartialHomeomorph X ℂ, V ⊆ e.source) (hγ : Jordan.IsArc γ c d)
    (hγK : γ ⊆ K) (hγV : γ ⊆ V) (hline : ∀ x ∈ γ, PlanarAt K x {z | z.im = 0}) :
    ∃ (φ : OpenPartialHomeomorph X ℂ) (a b : ℝ), a < b ∧ φ.source ⊆ V ∧ γ ⊆ φ.source ∧
      φ c = a ∧ φ d = b ∧ φ '' γ = segment ℝ (a : ℂ) b ∧
      φ '' (K ∩ φ.source) = {z | z.im = 0} ∩ φ.target := by
  obtain ⟨e, hVe⟩ := hchart
  obtain ⟨g, hg, hinj, rfl, rfl, rfl⟩ := hγ
  have hmem0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hmem1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the longer path
  obtain ⟨G, hGc, hGi, hGg, hGK, hGW0, hGW1⟩ := exists_extension (K := K) (W := V) hg hinj
    (fun t ht => hγK (mem_image_of_mem g ht)) (hline _ (mem_image_of_mem g hmem0))
    (hline _ (mem_image_of_mem g hmem1)) hV (hγV (mem_image_of_mem g hmem0))
    (hγV (mem_image_of_mem g hmem1))
  have hGV : ∀ t ∈ Icc (-1 : ℝ) 2, G t ∈ V := by
    intro t ht
    rcases le_or_gt t 0 with h | h
    · exact hGW0 t ⟨ht.1, h⟩
    · rcases le_or_gt t 1 with h' | h'
      · rw [hGg ⟨h.le, h'⟩]
        exact hγV (mem_image_of_mem g ⟨h.le, h'⟩)
      · exact hGW1 t ⟨h'.le, ht.2⟩
  -- the middle part of the longer path contains a neighbourhood of the arc in `K`
  have hI₁ : Icc (-1 / 2 : ℝ) (3 / 2) ⊆ Icc (-1) 2 := Icc_subset_Icc (by norm_num) (by norm_num)
  have hI₀ : Icc (0 : ℝ) 1 ⊆ Icc (-1 / 2) (3 / 2) := Icc_subset_Icc (by norm_num) (by norm_num)
  have harcmid : Jordan.IsArc (G '' Icc (-1 / 2) (3 / 2)) (G (-1 / 2)) (G (3 / 2)) :=
    Jordan.IsArc.of_Icc (by norm_num) (hGc.mono hI₁) (hGi.mono hI₁)
  have hopen : ∀ t ∈ Icc (0 : ℝ) 1, ∃ U : Set X, IsOpen U ∧ G t ∈ U ∧
      K ∩ U ⊆ G '' Icc (-1 / 2) (3 / 2) := fun t ht =>
    exists_isOpen_inter_subset_of_isArc harcmid
      (by
        rintro _ ⟨τ, hτ, rfl⟩
        exact hGK τ (hI₁ hτ))
      (mem_image_of_mem G (hI₀ ht))
      (fun h => by
        have := hGi (hI₁ (hI₀ ht)) (hI₁ ⟨le_rfl, by norm_num⟩) h
        linarith [ht.1])
      (fun h => by
        have := hGi (hI₁ (hI₀ ht)) (hI₁ ⟨by norm_num, le_rfl⟩) h
        linarith [ht.2])
      (by rw [hGg ht]; exact hline _ (mem_image_of_mem g ht))
  choose! U hUo hUmem hUK using hopen
  have hW₀o : IsOpen (⋃ t ∈ Icc (0 : ℝ) 1, U t) := isOpen_biUnion hUo
  have hγW₀ : g '' Icc 0 1 ⊆ ⋃ t ∈ Icc (0 : ℝ) 1, U t := by
    rintro _ ⟨t, ht, rfl⟩
    rw [← hGg ht]
    exact mem_biUnion ht (hUmem t ht)
  have hKW₀ : K ∩ (⋃ t ∈ Icc (0 : ℝ) 1, U t) ⊆ G '' Icc (-1 / 2) (3 / 2) := by
    rintro x ⟨hxK, hxW⟩
    obtain ⟨t, ht, hxU⟩ := mem_iUnion₂.1 hxW
    exact hUK t ht ⟨hxK, hxU⟩
  -- the two arcs in the plane
  have hfc : ContinuousOn (fun t => e (G t)) (Icc (-1) 2) :=
    e.continuousOn.comp hGc fun t ht => hVe (hGV t ht)
  have hfi : InjOn (fun t => e (G t)) (Icc (-1) 2) := fun s hs t ht hst =>
    hGi hs ht (e.injOn (hVe (hGV s hs)) (hVe (hGV t ht)) hst)
  have harc₁ := Jordan.IsArc.of_Icc (a := -1 / 2) (b := 3 / 2) (by norm_num) (hfc.mono hI₁)
    (hfi.mono hI₁)
  have harc₂ := Jordan.IsArc.of_Icc (a := -1) (b := 2) (by norm_num) hfc hfi
  have hsub : (fun t => e (G t)) '' Icc (-1 / 2) (3 / 2) ⊆
      (fun t => e (G t)) '' Icc (-1) 2 \ {e (G (-1)), e (G 2)} := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨⟨t, hI₁ ht, rfl⟩, ?_⟩
    rintro (h | h)
    · have := hfi (hI₁ ht) ⟨le_rfl, by norm_num⟩ h
      linarith [ht.1]
    · have := hfi (hI₁ ht) ⟨by norm_num, le_rfl⟩ h
      linarith [ht.2]
  obtain ⟨h, hh1, hh2, hhimg⟩ := hSTR harc₁ harc₂ hsub
  -- the real coordinate along the middle part
  have hsegeq : segment ℝ (-1 : ℂ) 1 = {z : ℂ | z.im = 0 ∧ (-1 : ℝ) ≤ z.re ∧ z.re ≤ 1} := by
    have := segment_ofReal_eq (s := -1) (t := 1) (by norm_num)
    simpa using this
  have hseg : ∀ t ∈ Icc (-1 / 2 : ℝ) (3 / 2),
      (h (e (G t))).im = 0 ∧ (-1 : ℝ) ≤ (h (e (G t))).re ∧ (h (e (G t))).re ≤ 1 := fun t ht => by
    have : h (e (G t)) ∈ segment ℝ (-1 : ℂ) 1 :=
      hhimg ▸ mem_image_of_mem h (mem_image_of_mem (fun t => e (G t)) ht)
    rwa [hsegeq] at this
  have huc : ContinuousOn (fun t => (h (e (G t))).re) (Icc (-1 / 2) (3 / 2)) :=
    Complex.continuous_re.comp_continuousOn (h.continuous.comp_continuousOn (hfc.mono hI₁))
  have hui : InjOn (fun t => (h (e (G t))).re) (Icc (-1 / 2) (3 / 2)) := fun s hs t ht hst =>
    hfi (hI₁ hs) (hI₁ ht) (h.injective (Complex.ext hst (by rw [(hseg s hs).1, (hseg t ht).1])))
  have hmono : StrictMonoOn (fun t => (h (e (G t))).re) (Icc (-1 / 2) (3 / 2)) := by
    refine ContinuousOn.strictMonoOn_of_injOn_Icc (by norm_num) ?_ huc hui
    simp only [hh1, hh2]
    norm_num
  have hm0 : (0 : ℝ) ∈ Icc (-1 / 2 : ℝ) (3 / 2) := hI₀ hmem0
  have hm1 : (1 : ℝ) ∈ Icc (-1 / 2 : ℝ) (3 / 2) := hI₀ hmem1
  have hab : (h (e (G 0))).re < (h (e (G 1))).re := hmono hm0 hm1 zero_lt_one
  have ha1 : -1 < (h (e (G 0))).re := by
    have := hmono (show (-1 / 2 : ℝ) ∈ Icc (-1 / 2 : ℝ) (3 / 2) from ⟨le_rfl, by norm_num⟩) hm0
      (by norm_num)
    simpa [hh1] using this
  have hb1 : (h (e (G 1))).re < 1 := by
    have := hmono hm1 (show (3 / 2 : ℝ) ∈ Icc (-1 / 2 : ℝ) (3 / 2) from ⟨by norm_num, le_rfl⟩)
      (by norm_num)
    simpa [hh2] using this
  have hrange : ∀ t ∈ Icc (0 : ℝ) 1,
      (h (e (G 0))).re ≤ (h (e (G t))).re ∧ (h (e (G t))).re ≤ (h (e (G 1))).re := fun t ht =>
    ⟨hmono.monotoneOn hm0 (hI₀ ht) ht.1, hmono.monotoneOn (hI₀ ht) hm1 ht.2⟩
  -- the chart
  have hD : IsClosed {z : ℂ | z.im = 0 ∧ 1 ≤ |z.re|} :=
    (isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le continuous_const (continuous_abs.comp Complex.continuous_re))
  have hs : IsOpen (V ∩ (⋃ t ∈ Icc (0 : ℝ) 1, U t) ∩
      ((e.transHomeomorph h).source ∩ e.transHomeomorph h ⁻¹' {z : ℂ | z.im = 0 ∧ 1 ≤ |z.re|}ᶜ)) :=
    (hV.inter hW₀o).inter ((e.transHomeomorph h).isOpen_inter_preimage hD.isOpen_compl)
  have hγs : ∀ t ∈ Icc (0 : ℝ) 1, G t ∈ (e.transHomeomorph h).source ∩
      (V ∩ (⋃ t ∈ Icc (0 : ℝ) 1, U t) ∩ ((e.transHomeomorph h).source ∩
        e.transHomeomorph h ⁻¹' {z : ℂ | z.im = 0 ∧ 1 ≤ |z.re|}ᶜ)) := by
    intro t ht
    have hV' : G t ∈ V := hGV t (hI₁ (hI₀ ht))
    have hsrc : G t ∈ (e.transHomeomorph h).source := hVe hV'
    refine ⟨hsrc, ⟨hV', mem_biUnion ht (hUmem t ht)⟩, hsrc, ?_⟩
    rintro ⟨-, habs⟩
    have hr := hrange t ht
    have : |(h (e (G t))).re| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
    exact absurd habs (not_le.2 this)
  refine ⟨(e.transHomeomorph h).restrOpen _ hs, (h (e (G 0))).re, (h (e (G 1))).re, hab,
    fun x hx => hx.2.1.1, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    rw [← hGg ht]
    exact hγs t ht
  · rw [← hGg hmem0]
    exact Complex.ext rfl (hseg 0 hm0).1
  · rw [← hGg hmem1]
    exact Complex.ext rfl (hseg 1 hm1).1
  · rw [segment_ofReal_eq hab.le]
    ext z
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      rw [← hGg ht]
      exact ⟨(hseg t (hI₀ ht)).1, hrange t ht⟩
    · rintro ⟨him, hza, hzb⟩
      obtain ⟨t, ht, hte⟩ := intermediate_value_Icc zero_le_one (huc.mono hI₀)
        (show z.re ∈ Icc (h (e (G 0))).re (h (e (G 1))).re from ⟨hza, hzb⟩)
      refine ⟨g t, mem_image_of_mem g ht, ?_⟩
      rw [← hGg ht]
      exact Complex.ext hte ((hseg t (hI₀ ht)).1.trans him.symm)
  · rw [image_inter_source_eq_iff]
    intro x hx
    constructor
    · intro hxK
      obtain ⟨t, ht, rfl⟩ := hKW₀ ⟨hxK, hx.2.1.2⟩
      exact (hseg t ht).1
    · intro him
      have hnD : ¬ ((h (e x)).im = 0 ∧ 1 ≤ |(h (e x)).re|) := hx.2.2.2
      have habs : |(h (e x)).re| < 1 := by
        by_contra hge
        exact hnD ⟨him, not_lt.1 hge⟩
      have hmemseg : h (e x) ∈ segment ℝ (-1 : ℂ) 1 := by
        rw [hsegeq]
        exact ⟨him, (abs_lt.1 habs).1.le, (abs_lt.1 habs).2.le⟩
      rw [← hhimg] at hmemseg
      obtain ⟨_, ⟨t, ht, rfl⟩, hte⟩ := hmemseg
      have hxe : G t = x := e.injOn (hVe (hGV t (hI₁ ht))) hx.1 (h.injective hte)
      rw [← hxe]
      exact hGK t (hI₁ ht)

end MarkedSurface
