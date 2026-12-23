/-
The levels of the height on a manifold with Seifert blocks.
-/
import Canon.Lemmas.Manifold.RegularBand
import Canon.Lemmas.Manifold3.SeifertIsotopy.Height.Blocks
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.BandFlow

/-!
# The levels of the height

For a small parameter the height of Seifert blocks takes its values in `[-6, 6]` and has two
critical values between the extremes, those of the saddles. Below the lower saddle every sublevel
is isotopic to a round solid torus about the first core, above the higher one every superlevel to
two round solid tori about the other two cores; any two levels between the saddles are isotopic,
each regular level with its two sides.

## Main definitions

* `Manifold3.SeifertBlocks.Sweep.lowSaddle`, `Manifold3.SeifertBlocks.Sweep.highSaddle`
* `Manifold3.SeifertBlocks.IsSweep`: the properties of a parameter.

## Main results

* `Manifold3.SeifertBlocks.exists_isSweep`
* `Manifold3.SeifertBlocks.IsSweep.exists_sublevel_eq`
* `Manifold3.SeifertBlocks.IsSweep.exists_superlevel_eq`
* `Manifold3.SeifertBlocks.IsSweep.exists_middle_eq`
* `Manifold3.SeifertBlocks.IsSweep.exists_isBandFlow`
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertBlocks

namespace Sweep

/-- The value at the lower saddle. -/
def lowSaddle (ε : ℝ) : ℝ :=
  potential saddle - ε

/-- The value at the higher saddle. -/
def highSaddle (ε : ℝ) : ℝ :=
  potential saddle + ε

/-- The potential at the saddle is strictly between the extreme values. -/
theorem potential_saddle_mem : potential saddle ∈ Ioo (1 : ℝ) 5 := by
  have hs : ‖saddle‖ ^ 2 = 9 / 64 := by
    rw [saddle, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]; norm_num
  have hh : ‖saddle - hole‖ ^ 2 = 9 / 64 := by
    rw [saddle, hole, ← Complex.ofReal_sub, Complex.norm_real]; norm_num
  have hp : potential saddle = Real.log (64 / 9) := by
    rw [potential, hs, hh, show (64 : ℝ) / 9 = (9 / 64)⁻¹ by norm_num, Real.log_inv]
    ring
  rw [hp]
  constructor
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact (Real.exp_one_lt_d9).trans (by norm_num)
  · rw [Real.log_lt_iff_lt_exp (by norm_num), show (5 : ℝ) = (5 : ℕ) * 1 by norm_num,
      Real.exp_nat_mul]
    exact lt_of_lt_of_le (by norm_num : (64 : ℝ) / 9 < 2 ^ 5)
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 5)

end Sweep

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  {B : SeifertBlocks o α β a b} {ε : ℝ}

/-- The height at the two saddles. -/
theorem height_saddle (B : SeifertBlocks o α β a b) (ε : ℝ) :
    B.height ε (B.pants (Real.pi, Sweep.saddle)) = Sweep.lowSaddle ε ∧
      B.height ε (B.pants (0, Sweep.saddle)) = Sweep.highSaddle ε := by
  have hd := Sweep.mem_domain_of_near_saddle (z := Sweep.saddle) (by norm_num)
  rw [B.height_pants ε _ hd, B.height_pants ε _ hd,
    Sweep.pantsHeight_eq_of_near_saddle (by norm_num),
    Sweep.pantsHeight_eq_of_near_saddle (by norm_num), Sweep.lowSaddle, Sweep.highSaddle]
  simp [sub_eq_add_neg]

/-- A parameter for which the height is a sweep-out with two saddles. -/
structure IsSweep (B : SeifertBlocks o α β a b) (ε : ℝ) : Prop where
  pos : 0 < ε
  le_one : ε ≤ 1
  mfderiv_eq_zero_iff : ∀ x : M, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (B.height ε) x = 0 ↔
    (∃ i t, B.torus i (t, 0) = x) ∨
      x = B.pants (0, Sweep.saddle) ∨ x = B.pants (Real.pi, Sweep.saddle)

/-- A small parameter gives a sweep-out. -/
theorem exists_isSweep (B : SeifertBlocks o α β a b) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → B.IsSweep ε := by
  obtain ⟨ε₀, h0, h⟩ := B.exists_mfderiv_height_eq_zero_iff
  exact ⟨min ε₀ 1, lt_min h0 one_pos, fun ε hε hε' =>
    ⟨hε, hε'.trans (min_le_right _ _), h ε hε (hε'.trans (min_le_left _ _))⟩⟩

namespace IsSweep

variable (hB : B.IsSweep ε)
include hB

/-- The saddle values are in order strictly between the extreme values. -/
theorem values_ordered :
    (-6 : ℝ) < Sweep.lowSaddle ε ∧ Sweep.lowSaddle ε < Sweep.highSaddle ε ∧
      Sweep.highSaddle ε < 6 := by
  obtain ⟨h1, h2⟩ := Sweep.potential_saddle_mem
  have := hB.pos
  have := hB.le_one
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Sweep.lowSaddle, Sweep.highSaddle] <;> linarith

/-- The critical values. -/
theorem eq_of_mfderiv_eq_zero {x : M} (hx : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (B.height ε) x = 0) :
    ((∃ t, B.torus 0 (t, 0) = x) ∧ B.height ε x = -6) ∨
      ((∃ t, B.torus 1 (t, 0) = x ∨ B.torus 2 (t, 0) = x) ∧ B.height ε x = 6) ∨
      B.height ε x = Sweep.lowSaddle ε ∨ B.height ε x = Sweep.highSaddle ε := by
  rcases (hB.mfderiv_eq_zero_iff x).1 hx with ⟨i, t, rfl⟩ | rfl | rfl
  · rw [B.height_core]
    fin_cases i
    · exact Or.inl ⟨⟨t, rfl⟩, by simp [coreValue]⟩
    · exact Or.inr (Or.inl ⟨⟨t, Or.inl rfl⟩, by simp [coreValue]⟩)
    · exact Or.inr (Or.inl ⟨⟨t, Or.inr rfl⟩, by simp [coreValue]⟩)
  · exact Or.inr (Or.inr (Or.inr (B.height_saddle ε).2))
  · exact Or.inr (Or.inr (Or.inl (B.height_saddle ε).1))

/-- Every other value strictly between the extreme ones is regular. -/
theorem mfderiv_ne_zero {x : M} (hx : B.height ε x ∈ Ioo (-6 : ℝ) 6)
    (hl : B.height ε x ≠ Sweep.lowSaddle ε) (hh : B.height ε x ≠ Sweep.highSaddle ε) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (B.height ε) x ≠ 0 := fun h0 => by
  rcases hB.eq_of_mfderiv_eq_zero h0 with ⟨-, h⟩ | ⟨-, h⟩ | h | h
  · linarith [hx.1]
  · linarith [hx.2]
  · exact hl h
  · exact hh h

/-- A point where the height is extreme nearby is critical. -/
theorem mfderiv_eq_zero_of_isLocalExtr {x : M} (hx : IsLocalExtr (B.height ε) x) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (B.height ε) x = 0 := by
  rcases B.cover x with ⟨φ, z, hz, rfl⟩ | ⟨i, t, rfl⟩
  · rw [mfderiv_eq_zero_iff_fderiv_comp (B.isLocalDiffeomorphAt_pants (p := (φ, z)) hz)
      ((B.contMDiff_height ε _).mdifferentiableAt (by simp))]
    exact (hx.comp_continuous (B.continuousAt_pants (x := (φ, z)) hz)).fderiv_eq_zero
  · exact (hB.mfderiv_eq_zero_iff _).2 (Or.inl ⟨i, t, rfl⟩)

variable [CompactSpace M]

/-- The height runs between `-6` and `6`, and takes these values on the cores only. -/
theorem range_bounds (x : M) :
    B.height ε x ∈ Icc (-6 : ℝ) 6 ∧
      (B.height ε x = -6 → ∃ t, B.torus 0 (t, 0) = x) ∧
      (B.height ε x = 6 → ∃ t, B.torus 1 (t, 0) = x ∨ B.torus 2 (t, 0) = x) := by
  have : Nonempty M := ⟨x⟩
  obtain ⟨h1, h2, h3⟩ := hB.values_ordered
  have hc := (B.contMDiff_height ε).continuous
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  obtain ⟨q, -, hq⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  have hp' : ∀ y, B.height ε p ≤ B.height ε y := fun y => hp (mem_univ y)
  have hq' : ∀ y, B.height ε y ≤ B.height ε q := fun y => hq (mem_univ y)
  have hlo : -6 ≤ B.height ε p := by
    rcases hB.eq_of_mfderiv_eq_zero (hB.mfderiv_eq_zero_of_isLocalExtr
      (Or.inl (hp.isLocalMin (by simp)))) with ⟨-, h⟩ | ⟨-, h⟩ | h | h <;> linarith
  have hhi : B.height ε q ≤ 6 := by
    rcases hB.eq_of_mfderiv_eq_zero (hB.mfderiv_eq_zero_of_isLocalExtr
      (Or.inr (hq.isLocalMax (by simp)))) with ⟨-, h⟩ | ⟨-, h⟩ | h | h <;> linarith
  refine ⟨⟨hlo.trans (hp' x), (hq' x).trans hhi⟩, fun hx => ?_, fun hx => ?_⟩
  · have h0 := hB.mfderiv_eq_zero_of_isLocalExtr (x := x)
      (Or.inl (Filter.Eventually.of_forall fun y => by linarith [hp' y]))
    rcases hB.eq_of_mfderiv_eq_zero h0 with ⟨h, -⟩ | ⟨-, h⟩ | h | h
    · exact h
    all_goals linarith
  · have h0 := hB.mfderiv_eq_zero_of_isLocalExtr (x := x)
      (Or.inr (Filter.Eventually.of_forall fun y => by linarith [hq' y]))
    rcases hB.eq_of_mfderiv_eq_zero h0 with ⟨-, h⟩ | ⟨h, -⟩ | h | h
    · linarith
    · exact h
    all_goals linarith

variable [T2Space M]

/-- Around a regular level the height has a band with a flow of unit speed. -/
theorem exists_isBandFlow {t : ℝ} (ht : t ∈ Ioo (-6 : ℝ) 6) (hl : t ≠ Sweep.lowSaddle ε)
    (hh : t ≠ Sweep.highSaddle ε) :
    ∃ δ Θ, SeifertIsotopy.Thin.IsBandFlow (B.height ε) Θ t δ ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M => Θ p.1 p.2) ∧
      ∀ x, |B.height ε x - t| ≤ δ → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (B.height ε) x ≠ 0 := by
  obtain ⟨Θ, δ, h⟩ := SeifertIsotopy.Thin.exists_isBandFlow (B.contMDiff_height ε) (t := t)
    fun x hx => hB.mfderiv_ne_zero (hx ▸ ht) (hx ▸ hl) (hx ▸ hh)
  exact ⟨δ, Θ, h⟩

omit [T2Space M] in
/-- The sublevels slightly above the minimum are round solid tori about the first core. -/
theorem exists_sublevel_eq_tube :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 31 ∧ ∀ r : ℝ, 0 ≤ r → r ^ 2 ≤ c → ∀ x,
      (B.height ε x ≤ -6 + r ^ 2 ↔ ∃ t, ∃ w : ℂ, ‖w‖ ≤ r ∧ B.torus 0 (t, w) = x) ∧
      (B.height ε x = -6 + r ^ 2 ↔ ∃ t, ∃ w : ℂ, ‖w‖ = r ∧ B.torus 0 (t, w) = x) := by
  obtain ⟨c, hc, hcU⟩ : ∃ c, 0 < c ∧ ∀ x, B.height ε x ≤ -6 + c →
      ∃ t, ∃ w : ℂ, ‖w‖ ^ 2 < 1 / 31 ∧ B.torus 0 (t, w) = x := by
    set U : Set M := B.torus 0 '' {q | ‖q.2‖ ^ 2 < 1 / 31}
    have hUo : IsOpen U := (B.isLocalDiffeomorph_torus 0).isOpenMap _
      (isOpen_lt ((continuous_norm.comp continuous_snd).pow 2) continuous_const)
    rcases (Uᶜ).eq_empty_or_nonempty with hU | hU
    · refine ⟨1, one_pos, fun x _ => ?_⟩
      obtain ⟨⟨t, w⟩, hw, e⟩ := compl_empty_iff.1 hU ▸ mem_univ x
      exact ⟨t, w, hw, e⟩
    obtain ⟨p, hpU, hp⟩ := hUo.isClosed_compl.isCompact.exists_isMinOn hU
      (B.contMDiff_height ε).continuous.continuousOn
    have hlt : -6 < B.height ε p := lt_of_le_of_ne (hB.range_bounds p).1.1 fun e => by
      obtain ⟨t, ht⟩ := (hB.range_bounds p).2.1 e.symm
      exact hpU ⟨(t, 0), by simp, ht⟩
    refine ⟨(B.height ε p + 6) / 2, by linarith, fun x hx => ?_⟩
    by_contra hne
    have : B.height ε p ≤ B.height ε x := hp fun ⟨⟨t, w⟩, hw, e⟩ => hne ⟨t, w, hw, e⟩
    linarith
  refine ⟨min c (1 / 31), lt_min hc (by norm_num), min_le_right _ _, fun r hr hrc x => ?_⟩
  have hval : ∀ t (w : ℂ), ‖w‖ ^ 2 ≤ 1 / 31 → B.height ε (B.torus 0 (t, w)) = -6 + ‖w‖ ^ 2 :=
    fun t w hw => by simp [B.height_torus ε 0 t hw, coreValue, coreSign]
  have hrc' := hrc.trans (min_le_left _ _)
  have hr31 := hrc.trans (min_le_right _ _)
  refine ⟨⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨t, w, hw, rfl⟩ := hcU x (by linarith)
    rw [hval t w hw.le] at h
    exact ⟨t, w, (sq_le_sq₀ (norm_nonneg _) hr).1 (by linarith), rfl⟩
  · rintro ⟨t, w, hw, rfl⟩
    have := (sq_le_sq₀ (norm_nonneg w) hr).2 hw
    rw [hval t w (this.trans hr31)]
    linarith
  · obtain ⟨t, w, hw, rfl⟩ := hcU x (by linarith)
    rw [hval t w hw.le] at h
    exact ⟨t, w, (sq_eq_sq₀ (norm_nonneg _) hr).1 (by linarith), rfl⟩
  · rintro ⟨t, w, hw, rfl⟩
    rw [hval t w (by rw [hw]; exact hr31), hw]

omit [T2Space M] in
/-- The superlevels slightly below the maximum are two round solid tori about the other cores. -/
theorem exists_superlevel_eq_tubes :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 31 ∧ ∀ r : ℝ, 0 ≤ r → r ^ 2 ≤ c → ∀ x,
      (6 - r ^ 2 ≤ B.height ε x ↔
        ∃ i ∈ ({1, 2} : Set (Fin 3)), ∃ t, ∃ w : ℂ, ‖w‖ ≤ r ∧ B.torus i (t, w) = x) ∧
      (B.height ε x = 6 - r ^ 2 ↔
        ∃ i ∈ ({1, 2} : Set (Fin 3)), ∃ t, ∃ w : ℂ, ‖w‖ = r ∧ B.torus i (t, w) = x) := by
  obtain ⟨c, hc, hcU⟩ : ∃ c, 0 < c ∧ ∀ x, 6 - c ≤ B.height ε x →
      ∃ i ∈ ({1, 2} : Set (Fin 3)), ∃ t, ∃ w : ℂ, ‖w‖ ^ 2 < 1 / 31 ∧ B.torus i (t, w) = x := by
    set U : Set M := ⋃ i ∈ ({1, 2} : Set (Fin 3)), B.torus i '' {q | ‖q.2‖ ^ 2 < 1 / 31}
    have hUo : IsOpen U := isOpen_biUnion fun i _ => (B.isLocalDiffeomorph_torus i).isOpenMap _
      (isOpen_lt ((continuous_norm.comp continuous_snd).pow 2) continuous_const)
    have hU' : ∀ x ∈ U, ∃ i ∈ ({1, 2} : Set (Fin 3)), ∃ t, ∃ w : ℂ,
        ‖w‖ ^ 2 < 1 / 31 ∧ B.torus i (t, w) = x := fun x hx => by
      obtain ⟨i, hi, ⟨t, w⟩, hw, e⟩ := mem_iUnion₂.1 hx
      exact ⟨i, hi, t, w, hw, e⟩
    rcases (Uᶜ).eq_empty_or_nonempty with hU | hU
    · exact ⟨1, one_pos, fun x _ => hU' x (compl_empty_iff.1 hU ▸ mem_univ x)⟩
    obtain ⟨p, hpU, hp⟩ := hUo.isClosed_compl.isCompact.exists_isMaxOn hU
      (B.contMDiff_height ε).continuous.continuousOn
    have hlt : B.height ε p < 6 := lt_of_le_of_ne (hB.range_bounds p).1.2 fun e => by
      obtain ⟨t, ht | ht⟩ := (hB.range_bounds p).2.2 e
      · exact hpU (mem_iUnion₂.2 ⟨1, by simp, (t, 0), by simp, ht⟩)
      · exact hpU (mem_iUnion₂.2 ⟨2, by simp, (t, 0), by simp, ht⟩)
    refine ⟨(6 - B.height ε p) / 2, by linarith, fun x hx => ?_⟩
    by_contra hne
    have : B.height ε x ≤ B.height ε p := hp fun h => hne (hU' x h)
    linarith
  refine ⟨min c (1 / 31), lt_min hc (by norm_num), min_le_right _ _, fun r hr hrc x => ?_⟩
  have hval : ∀ i ∈ ({1, 2} : Set (Fin 3)), ∀ t (w : ℂ), ‖w‖ ^ 2 ≤ 1 / 31 →
      B.height ε (B.torus i (t, w)) = 6 - ‖w‖ ^ 2 := fun i hi t w hw => by
    rcases hi with rfl | rfl <;>
      simp [B.height_torus ε _ t hw, coreValue, coreSign, sub_eq_add_neg]
  have hrc' := hrc.trans (min_le_left _ _)
  have hr31 := hrc.trans (min_le_right _ _)
  refine ⟨⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨i, hi, t, w, hw, rfl⟩ := hcU x (by linarith)
    rw [hval i hi t w hw.le] at h
    exact ⟨i, hi, t, w, (sq_le_sq₀ (norm_nonneg _) hr).1 (by linarith), rfl⟩
  · rintro ⟨i, hi, t, w, hw, rfl⟩
    have := (sq_le_sq₀ (norm_nonneg w) hr).2 hw
    rw [hval i hi t w (this.trans hr31)]
    linarith
  · obtain ⟨i, hi, t, w, hw, rfl⟩ := hcU x (by linarith)
    rw [hval i hi t w hw.le] at h
    exact ⟨i, hi, t, w, (sq_eq_sq₀ (norm_nonneg _) hr).1 (by linarith), rfl⟩
  · rintro ⟨i, hi, t, w, hw, rfl⟩
    rw [hval i hi t w (by rw [hw]; exact hr31), hw]

/-- **A level below the saddles** bounds, up to isotopy, a round solid torus about the first
core. -/
theorem exists_sublevel_eq {t : ℝ} (ht : t ∈ Ioo (-6 : ℝ) (Sweep.lowSaddle ε)) :
    ∃ r : ℝ, 0 < r ∧ r ^ 2 ≤ 1 / 31 ∧ ∃ Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M,
      Homeomorph.IsotopicThrough ⊤ Φ.toHomeomorph 1 ∧
      ∀ x, (B.height ε (Φ x) ≤ t ↔ ∃ s, ∃ w : ℂ, ‖w‖ ≤ r ∧ B.torus 0 (s, w) = x) ∧
        (B.height ε (Φ x) = t ↔ ∃ s, ∃ w : ℂ, ‖w‖ = r ∧ B.torus 0 (s, w) = x) := by
  obtain ⟨c, hc, hc31, htube⟩ := hB.exists_sublevel_eq_tube
  obtain ⟨-, h2, h3⟩ := hB.values_ordered
  set r := √(min c (t + 6)) with hr
  have hm : 0 < min c (t + 6) := lt_min hc (by linarith [ht.1])
  have hr2 : r ^ 2 = min c (t + 6) := Real.sq_sqrt hm.le
  have hle : -6 + r ^ 2 ≤ t := by linarith [min_le_right c (t + 6)]
  obtain ⟨Φ, hΦ, heq, hsub, -⟩ := Manifold.exists_isotopicThrough_of_regular_band
    (B.contMDiff_height ε) hle (fun x hx => hB.mfderiv_ne_zero
      ⟨by linarith [hx.1], by linarith [hx.2, ht.2]⟩ (by linarith [hx.2, ht.2])
      (by linarith [hx.2, ht.2]))
  exact ⟨r, Real.sqrt_pos.2 hm, by linarith [min_le_left c (t + 6)], Φ, hΦ, fun x =>
    ⟨(hsub x).trans (htube r (Real.sqrt_nonneg _) (by linarith [min_le_left c (t + 6)]) x).1,
      (heq x).trans (htube r (Real.sqrt_nonneg _) (by linarith [min_le_left c (t + 6)]) x).2⟩⟩

/-- **A level above the saddles** bounds, up to isotopy, two round solid tori about the other
cores. -/
theorem exists_superlevel_eq {t : ℝ} (ht : t ∈ Ioo (Sweep.highSaddle ε) 6) :
    ∃ r : ℝ, 0 < r ∧ r ^ 2 ≤ 1 / 31 ∧ ∃ Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M,
      Homeomorph.IsotopicThrough ⊤ Φ.toHomeomorph 1 ∧
      ∀ x, (t ≤ B.height ε (Φ x) ↔
          ∃ i ∈ ({1, 2} : Set (Fin 3)), ∃ s, ∃ w : ℂ, ‖w‖ ≤ r ∧ B.torus i (s, w) = x) ∧
        (B.height ε (Φ x) = t ↔
          ∃ i ∈ ({1, 2} : Set (Fin 3)), ∃ s, ∃ w : ℂ, ‖w‖ = r ∧ B.torus i (s, w) = x) := by
  obtain ⟨c, hc, hc31, htube⟩ := hB.exists_superlevel_eq_tubes
  obtain ⟨h1, h2, -⟩ := hB.values_ordered
  set r := √(min c (6 - t)) with hr
  have hm : 0 < min c (6 - t) := lt_min hc (by linarith [ht.2])
  have hr2 : r ^ 2 = min c (6 - t) := Real.sq_sqrt hm.le
  have hle : t ≤ 6 - r ^ 2 := by linarith [min_le_right c (6 - t)]
  obtain ⟨Φ, hΦ, heq, hsub, -⟩ := Manifold.exists_isotopicThrough_of_regular_band
    (B.contMDiff_height ε) hle (fun x hx => hB.mfderiv_ne_zero
      ⟨by linarith [hx.1, ht.1], by linarith [hx.2]⟩ (by linarith [hx.1, ht.1])
      (by linarith [hx.1, ht.1]))
  have hΦ' : Homeomorph.IsotopicThrough ⊤ Φ.symm.toHomeomorph 1 := hΦ.inv_one
  refine ⟨r, Real.sqrt_pos.2 hm, by linarith [min_le_left c (6 - t)], Φ.symm, hΦ', fun x => ?_⟩
  have hx := htube r (Real.sqrt_nonneg _) (by linarith [min_le_left c (6 - t)]) x
  have e1 := heq (Φ.symm x)
  have e2 := hsub (Φ.symm x)
  rw [Φ.apply_symm_apply] at e1 e2
  refine ⟨Iff.trans ?_ hx.1, e1.symm.trans hx.2⟩
  constructor
  · intro h
    rcases h.eq_or_lt with h' | h'
    · exact (e1.2 h'.symm).ge
    · exact le_of_not_ge fun h'' => h'.not_ge (e2.1 h'')
  · intro h
    rcases h.eq_or_lt with h' | h'
    · exact (e1.1 h'.symm).ge
    · exact le_of_not_ge fun h'' => h'.not_ge (e2.2 h'')

/-- **Levels between the saddles** are isotopic, with their sides, to the one at the value of the
potential at the saddle, by diffeomorphisms that fix the cores. -/
theorem exists_middle_eq {t : ℝ} (ht : t ∈ Ioo (Sweep.lowSaddle ε) (Sweep.highSaddle ε)) :
    ∃ Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Homeomorph.IsotopicThrough ⊤ Φ.toHomeomorph 1 ∧
      (∀ x, (B.height ε (Φ x) ≤ t ↔ B.height ε x ≤ Sweep.potential Sweep.saddle) ∧
        (B.height ε (Φ x) = t ↔ B.height ε x = Sweep.potential Sweep.saddle)) ∧
      ∀ i s, Φ (B.torus i (s, 0)) = B.torus i (s, 0) := by
  obtain ⟨h1, h2, h3⟩ := hB.values_ordered
  have hreg : ∀ {u v : ℝ}, Sweep.lowSaddle ε < u → v < Sweep.highSaddle ε →
      ∀ x, B.height ε x ∈ Icc u v → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (B.height ε) x ≠ 0 :=
    fun hu hv x hx => hB.mfderiv_ne_zero ⟨by linarith [hx.1], by linarith [hx.2]⟩
      (by linarith [hx.1]) (by linarith [hx.2])
  have hlo : Sweep.lowSaddle ε < Sweep.potential Sweep.saddle := by
    rw [Sweep.lowSaddle]; linarith [hB.pos]
  have hhi : Sweep.potential Sweep.saddle < Sweep.highSaddle ε := by
    rw [Sweep.highSaddle]; linarith [hB.pos]
  have hcore : ∀ i s, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (B.height ε) (B.torus i (s, 0)) = 0 := fun i s =>
    (hB.mfderiv_eq_zero_iff _).2 (Or.inl ⟨i, s, rfl⟩)
  rcases le_total (Sweep.potential Sweep.saddle) t with h | h
  · obtain ⟨Φ, hΦ, heq, hsub, hfix⟩ := Manifold.exists_isotopicThrough_of_regular_band
      (B.contMDiff_height ε) h (hreg hlo ht.2)
    exact ⟨Φ, hΦ, fun x => ⟨hsub x, heq x⟩, fun i s => hfix _ (hcore i s)⟩
  · obtain ⟨Φ, hΦ, heq, hsub, hfix⟩ := Manifold.exists_isotopicThrough_of_regular_band
      (B.contMDiff_height ε) h (hreg ht.1 hhi)
    refine ⟨Φ.symm, hΦ.inv_one, fun x => ⟨?_, ?_⟩,
      fun i s => Φ.toEquiv.symm_apply_eq.2 (hfix _ (hcore i s)).symm⟩
    · have := hsub (Φ.symm x)
      rw [Φ.apply_symm_apply] at this
      exact this.symm
    · have := heq (Φ.symm x)
      rw [Φ.apply_symm_apply] at this
      exact this.symm

end IsSweep

end Manifold3.SeifertBlocks

end
