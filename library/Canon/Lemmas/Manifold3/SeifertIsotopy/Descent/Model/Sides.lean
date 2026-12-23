/-
The two sides of the middle level of the height on Seifert blocks.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Model.Discs

/-!
# The sides of the middle level

The bottom side less the bottom disc is connected: from each of its points a path leads to the
outer end of the pants, along which the comparison with the middle value stays true. The top side
is parted by the top disc into the parts at the two upper cores.

## Main definitions

* `Manifold3.SeifertBlocks.leftEnd`, `Manifold3.SeifertBlocks.rightEnd`
* `Manifold3.SeifertBlocks.topPart`

## Main results

* `Manifold3.SeifertBlocks.isPreconnected_bottom_sdiff`
* `Manifold3.SeifertBlocks.disjoint_or_disjoint_of_isPreconnected`
* `Manifold3.SeifertBlocks.topPart_union`, `Manifold3.SeifertBlocks.topPart_inter`
-/

open Set Function Filter Topology Metric Real
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertBlocks

open SeifertIsotopy

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b) {ε : ℝ}

/-- A property of all points, checked on the pants and on the cores. -/
theorem forall_middlePoint_core {P : M → Prop}
    (hp : ∀ ψ s, InPants s → P (B.middlePoint ψ s)) (hc : ∀ i t, P (B.torus i (t, 0))) (x : M) :
    P x := by
  rcases B.cover x with ⟨φ, z, hz, rfl⟩ | ⟨i, t, rfl⟩
  · obtain ⟨ψ, s, he, hs, -⟩ := B.exists_middlePoint (φ := φ) z
    exact he ▸ hp ψ s (show Sweep.saddlePoint s ∈ domain from hs ▸ hz)
  · exact hc i t

theorem middlePoint_ne_core {ψ : ℝ} {s : ℂ} (hd : InPants s) (i : Fin 3) (t : ℝ) :
    B.middlePoint ψ s ≠ B.torus i (t, 0) := fun h => B.torus_zero_ne i t _ _ hd h.symm

/-- The pants are local homeomorphisms. -/
theorem isLocalHomeomorphOn_pants : IsLocalHomeomorphOn B.pants {p | p.2 ∈ domain} :=
  IsLocalDiffeomorphOn.isLocalHomeomorphOn (I := 𝓘(ℝ, ℝ × ℂ)) (J := 𝓡 3) (n := ∞)
    fun p => B.isLocalDiffeomorphAt_pants p.2

/-- The image of an open part of the pants is open. -/
theorem isOpen_image_pants {U : Set (ℝ × ℂ)} (hU : IsOpen U) (hd : ∀ p ∈ U, p.2 ∈ domain) :
    IsOpen (B.pants '' U) := by
  refine isOpen_iff_mem_nhds.2 fun x ⟨p, hp, hx⟩ => ?_
  rw [← hx, ← B.isLocalHomeomorphOn_pants.map_nhds_eq (hd p hp)]
  exact image_mem_map (hU.mem_nhds hp)

/-- The left end: the first upper core with the pants left of the saddle. -/
def leftEnd : Set M :=
  range (B.torus 1) ∪ B.pants '' {p | p.2 ∈ domain ∧ p.2.re < 3 / 8}

/-- The right end: the second upper core with the pants right of the saddle. -/
def rightEnd : Set M :=
  range (B.torus 2) ∪ B.pants '' {p | p.2 ∈ domain ∧ 3 / 8 < p.2.re}

theorem isOpen_leftEnd : IsOpen B.leftEnd :=
  (B.isLocalDiffeomorph_torus 1).isOpen_range.union (B.isOpen_image_pants
    ((isOpen_domain.preimage continuous_snd).inter
      (isOpen_lt (Complex.continuous_re.comp continuous_snd) continuous_const)) fun _ h => h.1)

theorem isOpen_rightEnd : IsOpen B.rightEnd :=
  (B.isLocalDiffeomorph_torus 2).isOpen_range.union (B.isOpen_image_pants
    ((isOpen_domain.preimage continuous_snd).inter
      (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd))) fun _ h => h.1)

/-- The solid tori about the upper cores lie on their sides of the saddle. -/
theorem ring_re (u χ : ℝ) : (ring 1 u χ).re < 3 / 8 ∧ 3 / 8 < (ring 2 u χ).re := by
  obtain ⟨hρ, hρ'⟩ := innerRadius_mem u
  have h := Complex.abs_re_le_norm ((innerRadius u : ℂ) * Complex.exp (-(χ : ℂ) * Complex.I))
  rw [show -(χ : ℂ) = ((-χ : ℝ) : ℂ) by simp, norm_mul_exp hρ.le] at h
  obtain ⟨h1, h2⟩ := abs_le.1 h
  constructor <;>
    simp only [ring, Matrix.cons_val, Complex.add_re, Complex.ofReal_re] <;>
    rw [show -(χ : ℂ) = ((-χ : ℝ) : ℂ) by simp] <;> linarith

/-- The solid tori meet the pants on their sides. -/
theorem re_of_middlePoint_eq_torus {ψ t : ℝ} {s : ℂ} (hd : InPants s) {i : Fin 3} {w : ℂ}
    (h : B.middlePoint ψ s = B.torus i (t, w)) : (i = 1 → s.re < 0) ∧ (i = 2 → 0 < s.re) := by
  rcases eq_or_ne w 0 with rfl | hw
  · exact absurd h (B.middlePoint_ne_core hd i t)
  rw [show w = Complex.exp (((Complex.log w).re : ℂ) + (Complex.log w).im * Complex.I) by
      rw [Complex.re_add_im, Complex.exp_log hw], B.torus_exp, middlePoint,
    B.pants_eq_iff _ _ _ _ hd (ring_mem_domain _ _ _)] at h
  have hre := congrArg Complex.re h.1
  rw [saddlePoint_re] at hre
  constructor <;> rintro rfl
  · linarith [(ring_re (Complex.log w).re ((β 1 : ℝ) * (Complex.log w).im + (b 1 : ℝ) * t)).1]
  · linarith [(ring_re (Complex.log w).re ((β 2 : ℝ) * (Complex.log w).im + (b 2 : ℝ) * t)).2]

theorem mem_end_iff {ψ : ℝ} {s : ℂ} (hd : InPants s) :
    (B.middlePoint ψ s ∈ B.leftEnd ↔ s.re < 0) ∧ (B.middlePoint ψ s ∈ B.rightEnd ↔ 0 < s.re) := by
  have hre := saddlePoint_re s
  constructor <;> constructor
  · rintro (⟨⟨t, w⟩, h⟩ | ⟨⟨φ, z⟩, ⟨hz, hlt⟩, h⟩)
    · exact (B.re_of_middlePoint_eq_torus hd h.symm).1 rfl
    · obtain ⟨rfl, -⟩ := (B.pants_eq_iff _ _ _ _ hz hd).1 h
      simp only at hlt
      linarith
  · exact fun h => Or.inr ⟨_, ⟨hd, by simp only; linarith⟩, rfl⟩
  · rintro (⟨⟨t, w⟩, h⟩ | ⟨⟨φ, z⟩, ⟨hz, hlt⟩, h⟩)
    · exact (B.re_of_middlePoint_eq_torus hd h.symm).2 rfl
    · obtain ⟨rfl, -⟩ := (B.pants_eq_iff _ _ _ _ hz hd).1 h
      simp only at hlt
      linarith
  · exact fun h => Or.inr ⟨_, ⟨hd, by simp only; linarith⟩, rfl⟩

theorem core_mem_end_iff (i : Fin 3) (t : ℝ) :
    (B.torus i (t, 0) ∈ B.leftEnd ↔ i = 1) ∧ (B.torus i (t, 0) ∈ B.rightEnd ↔ i = 2) := by
  constructor <;> constructor
  · rintro (⟨⟨t', w⟩, h⟩ | ⟨⟨φ, z⟩, ⟨hz, -⟩, h⟩)
    · exact ((B.torus_eq_iff _ _ _ _ _ _).1 h).1.symm
    · exact absurd h.symm (B.torus_zero_ne i t φ z hz)
  · rintro rfl
    exact Or.inl ⟨_, rfl⟩
  · rintro (⟨⟨t', w⟩, h⟩ | ⟨⟨φ, z⟩, ⟨hz, -⟩, h⟩)
    · exact ((B.torus_eq_iff _ _ _ _ _ _).1 h).1.symm
    · exact absurd h.symm (B.torus_zero_ne i t φ z hz)
  · rintro rfl
    exact Or.inl ⟨_, rfl⟩

theorem disjoint_ends : Disjoint B.leftEnd B.rightEnd := disjoint_left.2 fun x =>
  B.forall_middlePoint_core (P := fun x => x ∈ B.leftEnd → x ∉ B.rightEnd)
    (fun ψ s hd => by
      rw [(B.mem_end_iff hd).1, (B.mem_end_iff hd).2]
      exact fun h => h.not_gt)
    (fun i t => by
      rw [(B.core_mem_end_iff i t).1, (B.core_mem_end_iff i t).2]
      rintro rfl
      decide) x

/-- The parts of the top side at the two upper cores. -/
def topPart (ε : ℝ) : Fin 3 → Set M :=
  ![∅, (B.height ε ⁻¹' Ici midValue) \ B.rightEnd, (B.height ε ⁻¹' Ici midValue) \ B.leftEnd]

theorem isClosed_topPart (i : Fin 3) : IsClosed (B.topPart ε i) := by
  have h : IsClosed (B.height ε ⁻¹' Ici midValue) :=
    isClosed_Ici.preimage (B.contMDiff_height ε).continuous
  fin_cases i
  · exact isClosed_empty
  · exact h.inter B.isOpen_rightEnd.isClosed_compl
  · exact h.inter B.isOpen_leftEnd.isClosed_compl

theorem topPart_union : B.topPart ε 1 ∪ B.topPart ε 2 = B.height ε ⁻¹' Ici midValue := by
  show _ \ B.rightEnd ∪ _ \ B.leftEnd = _
  rw [← sdiff_inter, B.disjoint_ends.symm.inter_eq, sdiff_empty]

variable (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (hg : IsSaddleProfile (Sweep.profile ε))

include hε hε' in
/-- Off the top disc the top side lies in the two ends. -/
theorem mem_topDisc_iff_notMem_ends {x : M} (hx : x ∈ B.height ε ⁻¹' Ici midValue) :
    x ∈ B.topDisc hg ↔ x ∉ B.leftEnd ∧ x ∉ B.rightEnd := by
  revert hx
  refine B.forall_middlePoint_core (P := fun x => x ∈ B.height ε ⁻¹' Ici midValue →
    (x ∈ B.topDisc hg ↔ x ∉ B.leftEnd ∧ x ∉ B.rightEnd)) (fun ψ s hd hx => ?_) (fun i t hx => ?_) x
  · rw [B.mem_topDisc_iff hε hε' hg hd, (B.mem_end_iff hd).1, (B.mem_end_iff hd).2, not_lt, not_lt]
    exact ⟨fun h => ⟨h.1.ge, h.1.le⟩, fun h => ⟨le_antisymm h.2 h.1, hx⟩⟩
  · rw [(B.core_mem_end_iff i t).1, (B.core_mem_end_iff i t).2]
    refine iff_of_false (fun ⟨q, hq, he⟩ => B.middlePoint_ne_core
      (inPants_of_le_topWidth hε hε' hg hq.2) i t he) ?_
    have h0 : i ≠ 0 := by
      rintro rfl
      have := Sweep.potential_saddle_mem
      rw [mem_preimage, B.height_core, mem_Ici] at hx
      simp [coreValue] at hx
      linarith [this.1]
    revert h0
    fin_cases i <;> simp

include hε hε' in
theorem topPart_inter :
    B.topPart ε 1 ∩ B.topPart ε 2 = (B.height ε ⁻¹' Ici midValue) ∩ B.topDisc hg := by
  ext x
  show (x ∈ B.height ε ⁻¹' Ici midValue ∧ x ∉ B.rightEnd) ∧
    (x ∈ B.height ε ⁻¹' Ici midValue ∧ x ∉ B.leftEnd) ↔ _ ∧ _
  constructor
  · rintro ⟨⟨hx, h2⟩, -, h1⟩
    exact ⟨hx, (B.mem_topDisc_iff_notMem_ends hε hε' hg hx).2 ⟨h1, h2⟩⟩
  · rintro ⟨hx, h⟩
    obtain ⟨h1, h2⟩ := (B.mem_topDisc_iff_notMem_ends hε hε' hg hx).1 h
    exact ⟨⟨hx, h2⟩, hx, h1⟩

include hε hε' in
/-- **The top disc parts the two upper cores.** -/
theorem disjoint_or_disjoint_of_isPreconnected {C : Set M}
    (hC : C ⊆ (B.height ε ⁻¹' Ici midValue) \ B.topDisc hg) (hc : IsPreconnected C) :
    Disjoint C (range fun t => B.torus 1 (t, 0)) ∨
      Disjoint C (range fun t => B.torus 2 (t, 0)) := by
  have hsub : C ⊆ B.leftEnd ∪ B.rightEnd := fun x hx => by
    obtain ⟨hA, hD⟩ := hC hx
    rw [B.mem_topDisc_iff_notMem_ends hε hε' hg hA, not_and_or, not_not, not_not] at hD
    exact hD
  rcases hc.subset_or_subset B.isOpen_leftEnd B.isOpen_rightEnd B.disjoint_ends hsub with h | h
  · refine Or.inr (disjoint_left.2 ?_)
    rintro _ hx ⟨t, rfl⟩
    simpa using (B.core_mem_end_iff 2 t).1.1 (h hx)
  · refine Or.inl (disjoint_left.2 ?_)
    rintro _ hx ⟨t, rfl⟩
    simpa using (B.core_mem_end_iff 1 t).2.1 (h hx)

/-- The profile decreases with the distance from zero. -/
theorem profile_antitone (hε : 0 ≤ ε) {u v : ℂ} (h : ‖u‖ ≤ ‖v‖) :
    Sweep.profile ε v ≤ Sweep.profile ε u :=
  mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone (by nlinarith)) hε

theorem profile_eq_zero {u : ℂ} (h : 1 ≤ ‖u‖) : Sweep.profile ε u = 0 := by
  rw [Sweep.profile, Real.smoothTransition.zero_of_nonpos (by nlinarith), mul_zero]

theorem norm_sq_one_sub_sq (s : ℂ) :
    ‖1 - s ^ 2‖ ^ 2 = (1 - s.re ^ 2 + s.im ^ 2) ^ 2 + 4 * (s.re * s.im) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [sq]
  ring

theorem inPants_of_norm_le {s : ℂ} (hs : ‖s‖ ≤ 9) (h : 1 - s ^ 2 ≠ 0) : InPants s := by
  refine ⟨mem_ball_zero_iff.2 ?_, ?_⟩
  · have := norm_add_le Sweep.saddle (((3 / 8 : ℝ) : ℂ) * s)
    rw [norm_mul, Sweep.saddle, Complex.norm_real, Real.norm_of_nonneg (by norm_num)] at this
    change ‖Sweep.saddle + _‖ < 4
    rw [Sweep.saddle]
    linarith
  · rintro (h0 | h0)
    all_goals
      have := Sweep.norm_mul_saddlePoint s
      rw [h0] at this
    · rw [norm_zero, zero_mul, eq_comm] at this
      simp [h] at this
    · rw [← Sweep.hole, sub_self, norm_zero, mul_zero, eq_comm] at this
      simp [h] at this

include hε hε' in
/-- Points of the bottom side off the interval lie in the bottom side less the disc. -/
theorem mem_bottom_sdiff {ψ : ℝ} {s : ℂ} (hd : InPants s)
    (hh : Sweep.profile ε (s ^ 2) * cos (2 * π * ψ) ≤ Real.log ‖1 - s ^ 2‖)
    (hs : s.im ≠ 0 ∨ 1 ≤ |s.re|) :
    B.middlePoint ψ s ∈ (B.height ε ⁻¹' Iic midValue) \ B.bottomDisc hg := by
  refine ⟨(B.height_middlePoint_le_log_iff hε hε' hd).1.2 hh, fun h => ?_⟩
  obtain ⟨h1, h2, -⟩ := (B.mem_bottomDisc_iff hε hε' hg hd).1 h
  exact hs.elim (fun h => h h1) fun h => h.not_gt h2

/-- Deep in the outer solid torus the circles lie outside radius `3`. -/
theorem outer_ring_norm {u : ℝ} (hu : Real.exp u < 1 / 6) (χ : ℝ) :
    3 ≤ ‖ring 0 u χ‖ ∧ ‖ring 0 u χ‖ < 4 := by
  obtain ⟨h1, h2⟩ := outerRadius_mem u
  have he : ‖ring 0 u χ‖ = outerRadius u := by
    simp only [ring, Matrix.cons_val]
    exact norm_mul_exp (by linarith) χ
  rw [he, outerRadius]
  refine ⟨?_, h2⟩
  have hp := Real.exp_pos u
  have : 3 / 4 ≤ √((1 + Real.exp u ^ 2) / (1 + 7 * Real.exp u ^ 2)) := by
    rw [Real.le_sqrt (by norm_num) (by positivity), le_div_iff₀ (by positivity)]
    nlinarith
  linarith

/-- The outer end of the pants with the first core. -/
def outerEndRegion : Set M :=
  B.pants '' {p | 3 ≤ ‖p.2‖ ∧ ‖p.2‖ < 4} ∪ range fun t => B.torus 0 (t, 0)

theorem isPreconnected_outerEndRegion : IsPreconnected B.outerEndRegion := by
  set K := B.pants '' {p | 3 ≤ ‖p.2‖ ∧ ‖p.2‖ < 4}
  have hdom : ∀ p : ℝ × ℂ, 3 ≤ ‖p.2‖ → ‖p.2‖ < 4 → p.2 ∈ domain := fun p h3 h4 =>
    ⟨mem_ball_zero_iff.2 h4, fun h => by
      rcases h with h | h <;> rw [h] at h3 <;> norm_num at h3⟩
  have hK : IsPreconnected K := by
    have himg : (fun q : ℝ × ℝ × ℝ => (q.1, (q.2.1 : ℂ) * Complex.exp (q.2.2 * Complex.I))) ''
        (univ ×ˢ (Ico (3 : ℝ) 4 ×ˢ univ)) = {p : ℝ × ℂ | 3 ≤ ‖p.2‖ ∧ ‖p.2‖ < 4} := by
      ext ⟨φ, z⟩
      constructor
      · rintro ⟨⟨x, r, θ⟩, ⟨-, hr, -⟩, he⟩
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
        simp only [mem_ofPred_eq, norm_mul_exp (show 0 ≤ r by linarith [hr.1])]
        exact hr
      · intro h
        exact ⟨(φ, ‖z‖, Complex.arg z), ⟨mem_univ _, h, mem_univ _⟩,
          Prod.ext rfl (Complex.norm_mul_exp_arg_mul_I z)⟩
    refine (himg ▸ (isPreconnected_univ.prod ((isPreconnected_Ico).prod isPreconnected_univ)).image
      _ (by fun_prop)).image _ fun p hp => ?_
    exact (B.continuousAt_pants (hdom p hp.1 hp.2)).continuousWithinAt
  have hbase : B.pants (0, 3) ∈ K := ⟨_, ⟨by simp, by norm_num⟩, rfl⟩
  refine isPreconnected_of_forall (B.pants (0, 3)) ?_
  rintro _ (hx | ⟨t, rfl⟩)
  · exact ⟨K, subset_union_left, hbase, hx, hK⟩
  refine ⟨B.torus 0 '' ({t} ×ˢ ball 0 (1 / 6)) ∪ K, union_subset ?_ subset_union_left,
    Or.inr hbase, Or.inl ⟨(t, 0), ⟨rfl, by simp⟩, rfl⟩, ?_⟩
  · rintro _ ⟨⟨t', w⟩, ⟨ht, hw⟩, rfl⟩
    obtain rfl : t' = t := ht
    rcases eq_or_ne w 0 with rfl | hw0
    · exact Or.inr ⟨t', rfl⟩
    refine Or.inl ?_
    obtain ⟨u, θ, rfl⟩ : ∃ u θ : ℝ, w = Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I) :=
      ⟨(Complex.log w).re, (Complex.log w).im, by rw [Complex.re_add_im, Complex.exp_log hw0]⟩
    rw [B.torus_exp]
    exact ⟨_, outer_ring_norm (by simpa [Complex.norm_exp] using mem_ball_zero_iff.1 hw) _, rfl⟩
  · refine ((isPreconnected_singleton.prod (convex_ball _ _).isPreconnected).image _
      (B.contMDiff_torus 0).continuous.continuousOn).union' ?_ hK
    refine ⟨_, ⟨(t, ((1 / 8 : ℝ) : ℂ)), ⟨rfl, by norm_num⟩, rfl⟩, ?_⟩
    rw [show ((1 / 8 : ℝ) : ℂ) = Complex.exp ((Real.log (1 / 8) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) by
      rw [Complex.ofReal_zero, zero_mul, add_zero, ← Complex.ofReal_exp,
        Real.exp_log (by norm_num)], B.torus_exp]
    exact ⟨_, outer_ring_norm (by rw [Real.exp_log] <;> norm_num) _, rfl⟩

include hε hε' in
/-- **The bottom side less the bottom disc is connected.** -/
theorem isPreconnected_bottom_sdiff :
    IsPreconnected ((B.height ε ⁻¹' Iic midValue) \ B.bottomDisc hg) := by
  set E := (B.height ε ⁻¹' Iic midValue) \ B.bottomDisc hg with hE
  have hout : B.outerEndRegion ⊆ E := by
    rintro _ (⟨⟨φ, z⟩, ⟨h3, h4⟩, rfl⟩ | ⟨t, rfl⟩)
    · obtain ⟨ψ, s, he, hs, -⟩ := B.exists_middlePoint (φ := φ) z
      have hd : InPants s := show Sweep.saddlePoint s ∈ domain from hs ▸
        ⟨mem_ball_zero_iff.2 h4, fun h => by
          rcases h with h | h <;> rw [h] at h3 <;> norm_num at h3⟩
      rw [← he]
      refine ⟨?_, fun hD => ?_⟩
      · show B.height ε (B.pants (2 * π * ψ, Sweep.saddlePoint s)) ≤ midValue
        rw [B.height_pants ε _ hd]
        exact ((Sweep.height_off_middle hd).2 (hs ▸ h3)).le
      · obtain ⟨h1, h2, -⟩ := (B.mem_bottomDisc_iff hε hε' hg hd).1 hD
        rw [← hs] at h3
        have hn := norm_add_le Sweep.saddle (((3 / 8 : ℝ) : ℂ) * s)
        have hsn : ‖s‖ < 1 := by rwa [← Complex.abs_re_eq_norm.2 h1]
        rw [norm_mul, Sweep.saddle, Complex.norm_real, Real.norm_of_nonneg (by norm_num)] at hn
        change 3 ≤ ‖Sweep.saddle + _‖ at h3
        rw [Sweep.saddle] at h3
        linarith
    · refine ⟨?_, fun ⟨q, hq, he⟩ => B.middlePoint_ne_core
        (inPants_real (hq.2.trans_lt (bottomWidth_lt_one hg _))) 0 t he⟩
      rw [mem_preimage, B.height_core, mem_Iic]
      simp [coreValue]
      linarith [Sweep.potential_saddle_mem.1]
  suffices key : ∀ x ∈ E, ∃ T ⊆ E, x ∈ T ∧ IsPreconnected T ∧ B.outerEndRegion ⊆ T by
    refine isPreconnected_of_forall (B.torus 0 (0, 0)) fun x hx => ?_
    obtain ⟨T, hT, hxT, hTc, hTK⟩ := key x hx
    exact ⟨T, hT, hTK (Or.inr ⟨0, rfl⟩), hxT, hTc⟩
  -- a step along a segment
  have step : ∀ (γ : ℝ → ℝ × ℂ) (u v : ℝ), u ≤ v → Continuous γ →
      (∀ t ∈ Icc u v, InPants (γ t).2 ∧ Sweep.profile ε ((γ t).2 ^ 2) * cos (2 * π * (γ t).1) ≤
        Real.log ‖1 - (γ t).2 ^ 2‖ ∧ ((γ t).2.im ≠ 0 ∨ 1 ≤ |(γ t).2.re|)) →
      ∀ a ∈ Icc u v, ∀ b ∈ Icc u v,
      (∃ T ⊆ E, B.middlePoint (γ b).1 (γ b).2 ∈ T ∧ IsPreconnected T ∧ B.outerEndRegion ⊆ T) →
      ∃ T ⊆ E, B.middlePoint (γ a).1 (γ a).2 ∈ T ∧ IsPreconnected T ∧ B.outerEndRegion ⊆ T := by
    rintro γ u v huv hγ hP a ha b hb ⟨T, hT, hbT, hTc, hTK⟩
    refine ⟨(fun t => B.middlePoint (γ t).1 (γ t).2) '' Icc u v ∪ T, union_subset ?_ hT,
      Or.inl ⟨a, ha, rfl⟩, ?_, hTK.trans subset_union_right⟩
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨hd, hh, hs⟩ := hP t ht
      exact B.mem_bottom_sdiff hε hε' hg hd hh hs
    · refine (isPreconnected_Icc.image _ fun t ht => ?_).union' ⟨_, ⟨b, hb, rfl⟩, hbT⟩ hTc
      exact (ContinuousAt.comp (g := B.pants) (B.continuousAt_pants (hP t ht).1)
        (f := fun t => (2 * π * (γ t).1, Sweep.saddlePoint (γ t).2))
        (by unfold Sweep.saddlePoint; fun_prop)).continuousWithinAt
  -- out along a ray
  have far : ∀ ψ s, InPants s → 1 ≤ ‖s‖ → 0 ≤ Real.log ‖1 - s ^ 2‖ →
      ∃ T ⊆ E, B.middlePoint ψ s ∈ T ∧ IsPreconnected T ∧ B.outerEndRegion ⊆ T := by
    intro ψ s hd h1 hl
    have hz3 : ∀ r : ℝ, 9 ≤ r → ‖(r / ‖s‖ : ℝ) • s‖ = r → InPants ((r / ‖s‖ : ℝ) • s) →
        B.middlePoint ψ ((r / ‖s‖ : ℝ) • s) ∈ B.outerEndRegion := by
      intro r hr hn hd'
      refine Or.inl ⟨_, ⟨?_, mem_ball_zero_iff.1 hd'.1⟩, rfl⟩
      have := norm_sub_norm_le (((3 / 8 : ℝ) : ℂ) * ((r / ‖s‖ : ℝ) • s)) (-Sweep.saddle)
      rw [sub_neg_eq_add, norm_neg, norm_mul, hn, Sweep.saddle, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num), add_comm] at this
      show 3 ≤ ‖Sweep.saddle + _‖
      rw [Sweep.saddle]
      linarith
    have hs0 : ‖s‖ ≠ 0 := by linarith
    have hn : ∀ r : ℝ, 0 ≤ r → ‖(r / ‖s‖ : ℝ) • s‖ = r := fun r hr => by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hs0]
    have hself : (‖s‖ / ‖s‖ : ℝ) • s = s := by rw [div_self hs0, one_smul]
    rcases le_or_gt 9 ‖s‖ with h9 | h9
    · refine ⟨_, hout, ?_, B.isPreconnected_outerEndRegion, Subset.rfl⟩
      have := hz3 ‖s‖ h9 (hn _ (norm_nonneg _)) (by rwa [hself])
      rwa [hself] at this
    have hmono : ∀ r ∈ Icc ‖s‖ 9, ‖1 - s ^ 2‖ ≤ ‖1 - ((r / ‖s‖ : ℝ) • s) ^ 2‖ := fun r hr => by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_one_sub_sq, norm_sq_one_sub_sq]
      simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul]
      set k := r / ‖s‖ with hk
      have hk1 : 1 ≤ k := (one_le_div (by linarith)).2 hr.1
      have hS : 1 ≤ s.re ^ 2 + s.im ^ 2 := by
        have := Complex.sq_norm s
        rw [Complex.normSq_apply] at this
        nlinarith
      have hk2 : 1 ≤ k ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hS (sub_nonneg.2 hk2), sq_nonneg s.im,
        mul_nonneg (sub_nonneg.2 hk2) (sq_nonneg s.im),
        mul_nonneg (mul_nonneg (sub_nonneg.2 hk2) (sub_nonneg.2 hk2))
          (sq_nonneg (s.re ^ 2 + s.im ^ 2))]
    have hP : ∀ r ∈ Icc ‖s‖ 9, InPants ((r / ‖s‖ : ℝ) • s) ∧
        Sweep.profile ε (((r / ‖s‖ : ℝ) • s) ^ 2) * cos (2 * π * ψ) ≤
          Real.log ‖1 - ((r / ‖s‖ : ℝ) • s) ^ 2‖ ∧
        (((r / ‖s‖ : ℝ) • s).im ≠ 0 ∨ 1 ≤ |((r / ‖s‖ : ℝ) • s).re|) := fun r hr => by
      have hr1 : 1 ≤ r := h1.trans hr.1
      have hpos : 0 < ‖1 - s ^ 2‖ := norm_pos_iff.2 (one_sub_sq_ne_zero hd)
      have hlog := Real.log_le_log hpos (hmono r hr)
      refine ⟨inPants_of_norm_le (by rw [hn r (by linarith)]; exact hr.2)
        (norm_pos_iff.1 (hpos.trans_le (hmono r hr))), ?_, or_iff_not_imp_left.2 fun him => ?_⟩
      · rw [profile_eq_zero (by rw [norm_pow, hn r (by linarith)]; nlinarith), zero_mul]
        linarith
      · rw [Complex.abs_re_eq_norm.2 (not_not.1 him), hn r (by linarith)]
        exact hr1
    have := step (fun r => (ψ, (r / ‖s‖ : ℝ) • s)) ‖s‖ 9 h9.le (by fun_prop) hP ‖s‖
      ⟨le_rfl, h9.le⟩ 9 ⟨h9.le, le_rfl⟩ ⟨_, hout, hz3 9 le_rfl (hn _ (by norm_num))
        (hP 9 ⟨h9.le, le_rfl⟩).1, B.isPreconnected_outerEndRegion, Subset.rfl⟩
    rwa [hself] at this
  refine fun x => B.forall_middlePoint_core (P := fun x => x ∈ E →
    ∃ T ⊆ E, x ∈ T ∧ IsPreconnected T ∧ B.outerEndRegion ⊆ T) (fun ψ s hd hx => ?_)
    (fun i t hx => ?_) x
  · have hh := (B.height_middlePoint_le_log_iff hε hε' hd).1.1 hx.1
    rcases le_or_gt 1 ‖s‖ with h1 | h1
    · refine far ψ s hd h1 ?_
      rwa [profile_eq_zero (by rw [norm_pow]; nlinarith), zero_mul] at hh
    have him : s.im ≠ 0 := fun h0 => hx.2 ((B.mem_bottomDisc_iff hε hε' hg hd).2
      ⟨h0, by rwa [Complex.abs_re_eq_norm.2 h0], hx.1⟩)
    have hsq : s.re ^ 2 + s.im ^ 2 = ‖s‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    -- the axis over the saddle, at fibre coordinate `π`
    have axis : ∀ ψ', cos (2 * π * ψ') = -1 →
        ∃ T ⊆ E, B.middlePoint ψ' (s.im * Complex.I) ∈ T ∧ IsPreconnected T ∧
          B.outerEndRegion ⊆ T := by
      intro ψ' hψ'
      have hlog : ∀ y : ℝ, 0 ≤ Real.log ‖1 - ((y : ℂ) * Complex.I) ^ 2‖ := fun y => by
        rw [one_sub_sq_imag, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact Real.log_nonneg (by nlinarith)
      have hd' : ∀ y : ℝ, |y| ≤ 9 → InPants ((y : ℂ) * Complex.I) := fun y hy => by
        refine inPants_of_norm_le (by simpa using hy) ?_
        rw [one_sub_sq_imag]
        exact_mod_cast (by positivity : (0 : ℝ) < 1 + y ^ 2).ne'
      have him1 : |s.im| ≤ 1 := (Complex.abs_im_le_norm s).trans h1.le
      have := step (fun k => (ψ', ((k * s.im : ℝ) : ℂ) * Complex.I)) 1 (1 / |s.im|)
        ((one_le_div (abs_pos.2 him)).2 him1) (by fun_prop) (fun k hk => ?_) 1
        ⟨le_rfl, (one_le_div (abs_pos.2 him)).2 him1⟩ (1 / |s.im|)
        ⟨(one_le_div (abs_pos.2 him)).2 him1, le_rfl⟩
        (far ψ' _ (hd' _ (by simp [abs_abs, him])) (by
          simp [abs_abs, him]) (hlog _))
      · simpa using this
      · have hk0 : 0 < k := one_pos.trans_le hk.1
        refine ⟨hd' _ ?_, ?_, Or.inl (by simp [hk0.ne', him])⟩
        · rw [abs_mul, abs_of_pos hk0]
          calc k * |s.im| ≤ 1 / |s.im| * |s.im| :=
                mul_le_mul_of_nonneg_right hk.2 (abs_nonneg _)
            _ ≤ 9 := by rw [one_div_mul_cancel (abs_ne_zero.2 him)]; norm_num
        · rw [hψ', mul_neg_one]
          linarith [hg.nonneg (((((k * s.im : ℝ)) : ℂ) * Complex.I) ^ 2), hlog (k * s.im)]
    -- the shrinking of the real part, at fibre coordinate `π`
    have shrink : ∀ ψ', cos (2 * π * ψ') = -1 →
        -Sweep.profile ε (s ^ 2) ≤ Real.log ‖1 - s ^ 2‖ →
        ∃ T ⊆ E, B.middlePoint ψ' s ∈ T ∧ IsPreconnected T ∧ B.outerEndRegion ⊆ T := by
      intro ψ' hψ' hl
      have := step (fun k => (ψ', ((k * s.re : ℝ) : ℂ) + s.im * Complex.I)) 0 1 zero_le_one
        (by fun_prop)
        (fun k hk => ?_) 1 ⟨zero_le_one, le_rfl⟩ 0 ⟨le_rfl, zero_le_one⟩ (by
          have := axis ψ' hψ'
          simpa using this)
      · simpa using this
      · set u : ℂ := ((k * s.re : ℝ) : ℂ) + s.im * Complex.I with hu
        obtain ⟨hure, huim⟩ : u.re = k * s.re ∧ u.im = s.im := by simp [hu]
        have hk2 : k ^ 2 ≤ 1 := by nlinarith [hk.1, hk.2]
        have hun : ‖u‖ ≤ ‖s‖ := by
          rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply,
            ← hsq, hure, huim]
          nlinarith [mul_le_of_le_one_left (sq_nonneg s.re) hk2]
        have hmono : ‖1 - s ^ 2‖ ≤ ‖1 - u ^ 2‖ := by
          rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_one_sub_sq, norm_sq_one_sub_sq]
          rw [hure, huim]
          have hA : s.re ^ 2 + s.im ^ 2 ≤ 1 := by nlinarith [norm_nonneg s]
          nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hk2) (sq_nonneg s.re))
            (sub_nonneg.2 hA), mul_nonneg (mul_nonneg (sub_nonneg.2 hk2) (sq_nonneg s.re))
            (mul_nonneg (sub_nonneg.2 hk2) (sq_nonneg s.re))]
        have hpos : 0 < ‖1 - s ^ 2‖ := norm_pos_iff.2 (one_sub_sq_ne_zero hd)
        refine ⟨inPants_of_norm_le (hun.trans (by linarith))
          (norm_pos_iff.1 (hpos.trans_le hmono)), ?_, Or.inl (huim ▸ him)⟩
        have := profile_antitone hε.le (u := u ^ 2) (v := s ^ 2)
          (by rw [norm_pow, norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hun 2)
        rw [hψ', mul_neg_one]
        linarith [Real.log_le_log hpos hmono]
    have hneg : -Sweep.profile ε (s ^ 2) ≤ Real.log ‖1 - s ^ 2‖ := by
      nlinarith [hg.nonneg (s ^ 2), neg_one_le_cos (2 * π * ψ)]
    -- the turn of the fibre coordinate
    obtain ⟨ψ₀, hψ₀, n, rfl⟩ : ∃ ψ₀ ∈ Icc (0 : ℝ) 1, ∃ n : ℤ, ψ₀ + n = ψ :=
      ⟨_, ⟨Int.fract_nonneg ψ, (Int.fract_lt_one ψ).le⟩, ⌊ψ⌋, Int.fract_add_floor ψ⟩
    rw [B.middlePoint_add_int _ hd]
    rw [show 2 * π * (ψ₀ + n) = 2 * π * ψ₀ + n * (2 * π) by ring,
      cos_add_int_mul_two_pi] at hh
    have hle : ∀ y ∈ uIcc ψ₀ (1 / 2), cos (2 * π * y) ≤ cos (2 * π * ψ₀) := fun y hy => by
      rcases le_total ψ₀ (1 / 2) with h | h
      · rw [uIcc_of_le h] at hy
        exact cos_le_cos_of_nonneg_of_le_pi (by nlinarith [pi_pos, hψ₀.1])
          (by nlinarith [pi_pos, hy.2]) (by nlinarith [pi_pos, hy.1])
      · rw [uIcc_of_ge h] at hy
        rw [← cos_two_pi_sub, ← cos_two_pi_sub (2 * π * ψ₀)]
        exact cos_le_cos_of_nonneg_of_le_pi (by nlinarith [pi_pos, hψ₀.2])
          (by nlinarith [pi_pos, hy.1]) (by nlinarith [pi_pos, hy.2])
    exact step (fun y => (y, s)) _ _ inf_le_sup (by fun_prop) (fun y hy => ⟨hd,
      (mul_le_mul_of_nonneg_left (hle y hy) (hg.nonneg _)).trans hh, Or.inl him⟩) ψ₀
      left_mem_uIcc (1 / 2) right_mem_uIcc
      (shrink (1 / 2) (by rw [show 2 * π * (1 / 2) = π by ring, cos_pi]) hneg)
  · have h0 : i = 0 := by
      by_contra h0
      have := Sweep.potential_saddle_mem
      have hx' := hx.1
      rw [mem_preimage, B.height_core, mem_Iic] at hx'
      revert h0 hx'
      fin_cases i <;> simp [coreValue] <;> linarith [this.2]
    subst h0
    exact ⟨_, hout, Or.inr ⟨t, rfl⟩, B.isPreconnected_outerEndRegion, Subset.rfl⟩

end Manifold3.SeifertBlocks
