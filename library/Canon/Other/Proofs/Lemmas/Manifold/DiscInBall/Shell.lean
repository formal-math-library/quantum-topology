import Canon.Other.Proofs.Lemmas.Manifold.DiscInBall.Coordinates

/-!
# Giving a collared disc in the ball a standard outer shell

A collared disc in the unit ball whose collar is standard on the sphere is carried, by pushing
out along its collar and then along rays, to a disc in the ball of radius two that is flat in a
shell next to the boundary.
-/

noncomputable section

open Set Metric Function

namespace Canon.DiscInBall

/-- A continuous injection of a compact set has a continuous inverse on its image. -/
theorem exists_continuousOn_leftInvOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [Nonempty X] {A : Set X} {f : X → Y} (hA : IsCompact A) (hf : ContinuousOn f A)
    (hfi : InjOn f A) : ∃ g : Y → X, ContinuousOn g (f '' A) ∧ LeftInvOn g f A := by
  classical
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA
  let φ : A → f '' A := fun x => ⟨f x, mem_image_of_mem f x.2⟩
  have hφ : Bijective φ := ⟨fun x y h => Subtype.ext (hfi x.2 y.2 (congrArg Subtype.val h)),
    fun ⟨_, x, hx, hxy⟩ => ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  let e := ((hf.comp_continuous continuous_subtype_val fun x => x.2).subtype_mk
    fun x => mem_image_of_mem f x.2).homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hφ)
  refine ⟨fun y => if h : y ∈ f '' A then e.symm ⟨y, h⟩ else Classical.arbitrary X, ?_,
    fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp e.symm.continuous).congr fun y => by
      simp [Set.domRestrict]
  · simp only [dif_pos (mem_image_of_mem f hx)]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)

/-- The share of the outer shell given to the height `z`: all of it near the equator and none
beyond height one half. -/
def cutoff (z : ℝ) : ℝ := max 0 (min 1 (2 - 4 * |z|))

/-- The cut-off is nonnegative. -/
theorem cutoff_nonneg (z : ℝ) : 0 ≤ cutoff z := le_max_left _ _

/-- The cut-off is one near the equator. -/
theorem cutoff_of_le {z : ℝ} (h : |z| ≤ 1 / 4) : cutoff z = 1 := by
  rw [cutoff, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- The cut-off vanishes beyond height one half. -/
theorem cutoff_of_ge {z : ℝ} (h : 1 / 2 ≤ |z|) : cutoff z = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

/-- The height of the direction of a point outside the ball of radius one half. -/
def level (x : Space) : ℝ := height x / max ‖x‖ (1 / 2)

/-- The level is continuous. -/
theorem continuous_level : Continuous level :=
  continuous_height.div (continuous_norm.max continuous_const)
    fun _ => (lt_max_of_lt_right (by norm_num)).ne'

/-- On a ray the level is the height of the direction. -/
theorem level_smul {r : ℝ} {u : Space} (hu : ‖u‖ = 1) (hr : 1 / 2 ≤ r) :
    level (r • u) = height u := by
  have h : height (r • u) = r * height u := by
    rw [← pt_flat_height u, smul_pt, height_pt, height_pt]
  rw [level, h, norm_smul, hu, mul_one, Real.norm_of_nonneg (by linarith), max_eq_left hr]
  field_simp

/-- The level of a point of the band is its parameter. -/
theorem level_band {q : Plane} {s : ℝ} (hs : |s| ≤ 1) (hq : 1 / 2 ≤ ‖q‖) :
    level (band q s) = s := by
  rw [level, height_band, norm_band hs, max_eq_left hq]
  field_simp

/-- The length of the image of a point under the stretching along rays. -/
def rayLength (x : Space) : ℝ :=
  1 / 2 + max 0 (‖x‖ - 1 / 2) * (3 / 2) / (1 / 2 + cutoff (level x))

/-- Stretching along rays outside the ball of radius one half. -/
def stretchRay (x : Space) : Space := (rayLength x / max ‖x‖ (1 / 2)) • x

/-- The stretching along rays is continuous. -/
theorem continuous_stretchRay : Continuous stretchRay := by
  have h : Continuous fun x => cutoff (level x) :=
    continuous_const.max (continuous_const.min
      (continuous_const.sub (continuous_const.mul continuous_level.abs)))
  refine ((continuous_const.add ?_).div (continuous_norm.max continuous_const)
    fun x => (lt_max_of_lt_right (by norm_num)).ne').smul continuous_id
  exact ((continuous_const.max (continuous_norm.sub continuous_const)).mul continuous_const).div
    (continuous_const.add h) fun x => by linarith [cutoff_nonneg (level x)]

/-- The stretching fixes the inner ball and the band near the equator. -/
theorem stretchRay_eq_self {x : Space} (h : ‖x‖ ≤ 1 / 2 ∨ cutoff (level x) = 1) :
    stretchRay x = x := by
  rcases h with h | h
  · rw [stretchRay, rayLength, max_eq_left (by linarith), max_eq_right h]
    simp
  · rw [stretchRay, rayLength, h]
    have : max ‖x‖ (1 / 2) ≠ 0 := (lt_max_of_lt_right (by norm_num)).ne'
    rcases le_total ‖x‖ (1 / 2) with h' | h'
    · rw [max_eq_left (by linarith), max_eq_right h']
      simp
    · rw [max_eq_right (by linarith), max_eq_left h']
      rw [show (1 / 2 + (‖x‖ - 1 / 2) * (3 / 2) / (1 / 2 + 1)) = ‖x‖ by ring,
        div_self (by rwa [max_eq_left h'] at this), one_smul]

/-- The length of a stretched point outside the inner ball. -/
theorem norm_stretchRay {x : Space} (h : 1 / 2 ≤ ‖x‖) :
    ‖stretchRay x‖ = 1 / 2 + (‖x‖ - 1 / 2) * (3 / 2) / (1 / 2 + cutoff (level x)) := by
  have h0 : 0 < ‖x‖ := by linarith
  have hk : 0 ≤ 1 / 2 + (‖x‖ - 1 / 2) * (3 / 2) / (1 / 2 + cutoff (level x)) := by
    have := cutoff_nonneg (level x)
    have : 0 ≤ ‖x‖ - 1 / 2 := by linarith
    positivity
  rw [stretchRay, rayLength, max_eq_left h, max_eq_right (by linarith), norm_smul, Real.norm_eq_abs,
    abs_div, abs_of_pos h0, abs_of_nonneg hk, div_mul_cancel₀ _ h0.ne']

/-- A point outside the inner ball lies on the ray of a unit direction. -/
theorem exists_direction {x : Space} (h : 1 / 2 ≤ ‖x‖) :
    ∃ u : Space, ‖u‖ = 1 ∧ x = ‖x‖ • u ∧ level x = height u ∧
      stretchRay x = ‖stretchRay x‖ • u := by
  have h0 : 0 < ‖x‖ := by linarith
  set u := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := norm_smul_inv_norm (norm_pos_iff.1 h0)
  have hx : x = ‖x‖ • u := (smul_inv_smul₀ h0.ne' x).symm
  refine ⟨u, hu, hx, ?_, ?_⟩
  · conv_lhs => rw [hx]
    exact level_smul hu h
  · rw [norm_stretchRay h]
    simp only [stretchRay, rayLength, u, smul_smul]
    rw [max_eq_left h, max_eq_right (by linarith), div_eq_mul_inv _ ‖x‖]

/-- The stretching is a bijection between the balls it is defined for. -/
theorem bijOn_stretchRay :
    BijOn stretchRay {x | ‖x‖ ≤ 1 + cutoff (level x)} (closedBall 0 2) := by
  have hhalf : ∀ {x : Space}, 1 / 2 ≤ ‖x‖ → 1 / 2 ≤ ‖stretchRay x‖ := fun {x} h => by
    rw [norm_stretchRay h]
    have := cutoff_nonneg (level x)
    have : 0 ≤ ‖x‖ - 1 / 2 := by linarith
    linarith [show 0 ≤ (‖x‖ - 1 / 2) * (3 / 2) / (1 / 2 + cutoff (level x)) by positivity]
  refine ⟨fun x hx => ?_, fun x hx y hy h => ?_, fun y hy => ?_⟩
  · rw [mem_closedBall_zero_iff]
    rcases le_total ‖x‖ (1 / 2) with h | h
    · rw [stretchRay_eq_self (Or.inl h)]; linarith
    · rw [norm_stretchRay h, ← le_sub_iff_add_le',
        div_le_iff₀ (by linarith [cutoff_nonneg (level x)])]
      have : ‖x‖ ≤ 1 + cutoff (level x) := hx
      linarith
  · rcases le_total ‖x‖ (1 / 2) with hx' | hx' <;> rcases le_total ‖y‖ (1 / 2) with hy' | hy'
    · rwa [stretchRay_eq_self (Or.inl hx'), stretchRay_eq_self (Or.inl hy')] at h
    · rw [stretchRay_eq_self (Or.inl hx')] at h
      have h2 : ‖y‖ = 1 / 2 := by
        have := norm_stretchRay hy'
        rw [← h] at this
        have h0 := cutoff_nonneg (level y)
        by_contra hne
        have : 0 < (‖y‖ - 1 / 2) * (3 / 2) / (1 / 2 + cutoff (level y)) :=
          div_pos (by linarith [lt_of_le_of_ne hy' (Ne.symm hne)]) (by linarith)
        linarith
      rw [h, stretchRay_eq_self (Or.inl h2.le)]
    · rw [stretchRay_eq_self (Or.inl hy')] at h
      have h2 : ‖x‖ = 1 / 2 := by
        have := norm_stretchRay hx'
        rw [h] at this
        have h0 := cutoff_nonneg (level x)
        by_contra hne
        have : 0 < (‖x‖ - 1 / 2) * (3 / 2) / (1 / 2 + cutoff (level x)) :=
          div_pos (by linarith [lt_of_le_of_ne hx' (Ne.symm hne)]) (by linarith)
        linarith
      rw [← h, stretchRay_eq_self (Or.inl h2.le)]
    · obtain ⟨u, hu, hxu, hlx, hsx⟩ := exists_direction hx'
      obtain ⟨w, hw, hyw, hly, hsy⟩ := exists_direction hy'
      have hn : ‖stretchRay x‖ = ‖stretchRay y‖ := congrArg _ h
      have huw : u = w := by
        rw [hsx, hsy, ← hn] at h
        exact smul_right_injective Space (by linarith [hhalf hx'] : ‖stretchRay x‖ ≠ 0) h
      subst huw
      rw [norm_stretchRay hx', norm_stretchRay hy', hlx, hly, add_right_inj,
        div_left_inj' (by linarith [cutoff_nonneg (height u)])] at hn
      rw [hxu, hyw, show ‖x‖ = ‖y‖ by linarith]
  · rw [mem_closedBall_zero_iff] at hy
    rcases le_total ‖y‖ (1 / 2) with h | h
    · exact ⟨y, show ‖y‖ ≤ 1 + cutoff (level y) by linarith [cutoff_nonneg (level y)],
        stretchRay_eq_self (Or.inl h)⟩
    · obtain ⟨u, hu, hyu, hly, -⟩ := exists_direction h
      set φ := cutoff (height u) with hφ
      have h0 : 0 ≤ φ := cutoff_nonneg _
      set r := 1 / 2 + (‖y‖ - 1 / 2) * (1 / 2 + φ) / (3 / 2) with hr
      have hr0 : 1 / 2 ≤ r := by
        have : 0 ≤ ‖y‖ - 1 / 2 := by linarith
        linarith [show 0 ≤ (‖y‖ - 1 / 2) * (1 / 2 + φ) / (3 / 2) by positivity]
      have hn : ‖r • u‖ = r := by rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (by linarith)]
      refine ⟨r • u, ?_, ?_⟩
      · show ‖r • u‖ ≤ 1 + cutoff (level (r • u))
        rw [level_smul hu hr0, hn, ← hφ, hr]
        nlinarith
      · rw [stretchRay, rayLength, hn, max_eq_left hr0, max_eq_right (by linarith),
          level_smul hu hr0, ← hφ, smul_smul]
        conv_rhs => rw [hyu]
        congr 1
        have hk : 1 / 2 + (r - 1 / 2) * (3 / 2) / (1 / 2 + φ) = ‖y‖ := by
          rw [hr]
          field_simp
          ring
        rw [hk, div_mul_cancel₀ _ (by linarith)]

variable {c : Plane × ℝ → Space}

/-- A collared disc in the unit ball, standard on the sphere, becomes flat in a shell next to the
boundary after a homeomorphism onto the ball of radius two. -/
theorem exists_shell (hc : ContinuousOn c (closedBall (0 : Plane) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hci : InjOn c (closedBall (0 : Plane) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hcn : ∀ q ∈ closedBall (0 : Plane) 1 ×ˢ Icc (-1 : ℝ) 1,
      ‖c q‖ ≤ 1 ∧ (‖c q‖ = 1 ↔ ‖q.1‖ = 1))
    (hcb : ∀ u : Plane, ‖u‖ = 1 → ∀ s : ℝ, |s| ≤ 1 / 2 → c (u, s) = band u s)
    (hco : ∃ O : Set Space, IsOpen O ∧
      c '' (closedBall (0 : Plane) 1 ×ˢ Ioo (-1 : ℝ) 1) = O ∩ closedBall 0 1) :
    ∃ G : Space → Space, ContinuousOn G (closedBall 0 1) ∧
      BijOn G (closedBall 0 1) (closedBall 0 2) ∧
      (∀ x ∈ closedBall (0 : Space) 1, ‖G x‖ = 2 ↔ ‖x‖ = 1) ∧
      (∀ u : Plane, ‖u‖ = 1 → ∀ s : ℝ, |s| ≤ 1 / 4 → G (c (u, s)) = 2 • band u s) ∧
      ∃ R : ℝ, 1 ≤ R ∧ R < 2 ∧
        (∀ p ∈ closedBall (0 : Plane) 1, R ≤ ‖G (c (p, 0))‖ → height (G (c (p, 0))) = 0) ∧
        ∀ v : Plane, R ≤ ‖v‖ → ‖v‖ ≤ 2 →
          ∃ p ∈ closedBall (0 : Plane) 1, G (c (p, 0)) = pt v 0 := by
  classical
  set K := closedBall (0 : Plane) 1 ×ˢ Icc (-1 : ℝ) 1 with hKdef
  have hK : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  let A : Set (Plane × ℝ) := {q | 1 / 2 ≤ ‖q.1‖ ∧ ‖q.1‖ ≤ 1 ∧ |q.2| ≤ 1 / 2}
  have hAK : A ⊆ K := fun q hq => ⟨mem_closedBall_zero_iff.2 hq.2.1,
    by constructor <;> linarith [(abs_le.1 hq.2.2).1, (abs_le.1 hq.2.2).2]⟩
  have hnorm : Continuous fun q : Plane × ℝ => ‖q.1‖ := continuous_fst.norm
  have hA : IsCompact A := hK.of_isClosed_subset ((isClosed_le continuous_const hnorm).inter
    ((isClosed_le hnorm continuous_const).inter (isClosed_le continuous_snd.abs continuous_const)))
    hAK
  obtain ⟨back, hback, hbackA⟩ :=
    exists_continuousOn_leftInvOn hA (hc.mono hAK) (hci.mono hAK)
  -- the new distance from the axis and the extended collar
  let τ : Plane × ℝ → ℝ := fun q => 1 / 2 + (‖q.1‖ - 1 / 2) * (1 + 2 * cutoff q.2)
  let ext : Plane × ℝ → Space := fun q => if ‖q.1‖ ≤ 1 then c q else band q.1 q.2
  let out : Plane × ℝ → Plane × ℝ := fun q => ((τ q / max ‖q.1‖ (1 / 2)) • q.1, q.2)
  have hτ : ∀ q ∈ A, 1 / 2 ≤ τ q ∧ τ q ≤ 1 + cutoff q.2 ∧ ‖(out q).1‖ = τ q ∧
      (τ q = 1 + cutoff q.2 ↔ ‖q.1‖ = 1) := fun q hq => by
    have h0 := cutoff_nonneg q.2
    have h1 : 0 ≤ ‖q.1‖ - 1 / 2 := by linarith [hq.1]
    have hlo : 1 / 2 ≤ τ q := by
      simp only [τ]
      nlinarith
    refine ⟨hlo, ?_, ?_, ?_⟩
    · simp only [τ]
      nlinarith [hq.2.1]
    · have hp : 0 < max ‖q.1‖ (1 / 2) := lt_max_of_lt_right (by norm_num)
      simp only [out, norm_smul, Real.norm_eq_abs]
      rw [abs_div, abs_of_pos hp, abs_of_nonneg (by linarith), max_eq_left hq.1,
        div_mul_cancel₀ _ (by linarith [hq.1])]
    · simp only [τ]
      constructor <;> intro h
      · nlinarith [hq.2.1]
      · rw [h]; ring
  have hextn : ∀ q : Plane × ℝ, 1 ≤ ‖q.1‖ → |q.2| ≤ 1 / 2 → ext q = band q.1 q.2 := fun q h hs => by
    by_cases h' : ‖q.1‖ ≤ 1
    · simp only [ext, if_pos h']
      exact hcb _ (le_antisymm h' h) _ hs
    · simp only [ext, if_neg h']
  have hextle : ∀ q : Plane × ℝ, ‖q.1‖ ≤ 1 → |q.2| ≤ 1 / 2 → q ∈ K ∧ ext q = c q ∧ ‖ext q‖ ≤ 1 :=
    fun q h hs => by
      have hqK : q ∈ K := ⟨mem_closedBall_zero_iff.2 h,
        by constructor <;> linarith [(abs_le.1 hs).1, (abs_le.1 hs).2]⟩
      exact ⟨hqK, if_pos h, by rw [show ext q = c q from if_pos h]; exact (hcn q hqK).1⟩
  have houtA : ∀ q ∈ A, |(out q).2| ≤ 1 / 2 := fun q hq => hq.2.2
  let g : Space → Space := fun x => if x ∈ c '' A then ext (out (back x)) else x
  have hgA : ∀ q ∈ A, g (c q) = ext (out q) := fun q hq => by
    simp only [g, if_pos (mem_image_of_mem c hq), hbackA hq]
  -- the part of the collar that moves is relatively open
  obtain ⟨O, hO, hcO⟩ := hco
  let A' : Set (Plane × ℝ) := K ∩ {q | ‖q.1‖ ≤ 1 / 2 ∨ 1 / 2 ≤ |q.2|}
  have hA' : IsCompact (c '' A') := (hK.inter_right ((isClosed_le hnorm continuous_const).union
    (isClosed_le continuous_const continuous_snd.abs))).image_of_continuousOn
      (hc.mono inter_subset_left)
  let P : Set Space := O \ c '' A'
  have hP : IsOpen P := hO.sdiff hA'.isClosed
  have hPA : ∀ x ∈ closedBall (0 : Space) 1, x ∈ P → x ∈ c '' A := fun x hx hxP => by
    obtain ⟨q, hq, rfl⟩ : x ∈ c '' (closedBall (0 : Plane) 1 ×ˢ Ioo (-1 : ℝ) 1) :=
      hcO.symm.subset ⟨hxP.1, hx⟩
    have hqK : q ∈ K := ⟨hq.1, Ioo_subset_Icc_self hq.2⟩
    by_contra h
    refine hxP.2 ⟨q, ⟨hqK, ?_⟩, rfl⟩
    by_contra h'
    simp only [mem_ofPred_eq, not_or, not_le] at h'
    exact h ⟨q, ⟨h'.1.le, mem_closedBall_zero_iff.1 hq.1, h'.2.le⟩, rfl⟩
  have hedge : ∀ q ∈ A, c q ∉ P → g (c q) = c q := fun q hq hqP => by
    have hq' : ‖q.1‖ = 1 / 2 ∨ |q.2| = 1 / 2 := by
      by_contra h
      push Not at h
      refine hqP ⟨(hcO.subset ⟨q, ⟨(hAK hq).1, ?_⟩, rfl⟩).1, fun ⟨q', hq', he⟩ => ?_⟩
      · rw [mem_Ioo, ← abs_lt]
        linarith [hq.2.2]
      · rw [hci hq'.1 (hAK hq) he] at hq'
        rcases hq'.2 with h' | h'
        · exact h.1 (le_antisymm h' hq.1)
        · exact h.2 (le_antisymm hq.2.2 h')
    have hτq : τ q = ‖q.1‖ := by
      rcases hq' with h | h
      · simp [τ, h]
      · simp [τ, cutoff_of_ge h.ge]
    have hout : out q = q := by
      simp only [out, hτq, max_eq_left hq.1]
      rw [div_self (by linarith [hq.1]), one_smul]
    rw [hgA q hq, hout, (hextle q hq.2.1 hq.2.2).2.1]
  have hgfix : ∀ x ∈ closedBall (0 : Space) 1, x ∉ P → g x = x := fun x _ hxP => by
    by_cases h : x ∈ c '' A
    · obtain ⟨q, hq, rfl⟩ := h
      exact hedge q hq hxP
    · exact if_neg h
  have hgc : ContinuousOn g (closedBall 0 1) := by
    have hout : Continuous out := by
      refine (((continuous_const.add ((hnorm.sub continuous_const).mul (continuous_const.add
        (continuous_const.mul ?_)))).div (hnorm.max continuous_const)
        fun q => (lt_max_of_lt_right (by norm_num)).ne').smul continuous_fst).prodMk continuous_snd
      exact continuous_const.max (continuous_const.min
        (continuous_const.sub (continuous_const.mul continuous_snd.abs)))
    let L : Set (Plane × ℝ) := {q | ‖q.1‖ ≤ 1 ∧ |q.2| ≤ 1 / 2}
    let U : Set (Plane × ℝ) := {q | 1 ≤ ‖q.1‖ ∧ |q.2| ≤ 1 / 2}
    have hext : ContinuousOn ext (L ∪ U) := by
      refine ContinuousOn.union_of_isClosed ?_ ?_
        ((isClosed_le hnorm continuous_const).inter
          (isClosed_le continuous_snd.abs continuous_const))
        ((isClosed_le continuous_const hnorm).inter
          (isClosed_le continuous_snd.abs continuous_const))
      · exact (hc.mono fun q hq => (hextle q hq.1 hq.2).1).congr fun q hq => if_pos hq.1
      · exact continuous_band.continuousOn.congr fun q hq => hextn q hq.1 hq.2
    have h₁ : ContinuousOn g (c '' A) := by
      refine ContinuousOn.congr ?_ fun x hx => if_pos hx
      refine hext.comp (hout.comp_continuousOn hback) ?_
      rintro _ ⟨q, hq, rfl⟩
      show out (back (c q)) ∈ L ∪ U
      rw [hbackA hq]
      exact (le_total ‖(out q).1‖ 1).imp (⟨·, houtA q hq⟩) (⟨·, houtA q hq⟩)
    have h₂ : ContinuousOn g (closedBall 0 1 \ P) :=
      continuousOn_id.congr fun x hx => hgfix x hx.1 hx.2
    refine (h₁.union_of_isClosed h₂ (hA.image_of_continuousOn (hc.mono hAK)).isClosed
      (isClosed_closedBall.sdiff hP)).mono fun x hx => ?_
    exact (em (x ∈ P)).imp (hPA x hx) (⟨hx, ·⟩)
  have hgcase : ∀ x ∈ closedBall (0 : Space) 1,
      (∃ q ∈ A, c q = x ∧ g x = ext (out q)) ∨ x ∉ c '' A ∧ g x = x := fun x _ => by
    by_cases h : x ∈ c '' A
    · obtain ⟨q, hq, rfl⟩ := h
      exact Or.inl ⟨q, hq, rfl, hgA q hq⟩
    · exact Or.inr ⟨h, if_neg h⟩
  have hband : ∀ q ∈ A, 1 ≤ τ q → ext (out q) = band (out q).1 q.2 ∧
      ‖ext (out q)‖ = τ q ∧ level (ext (out q)) = q.2 := fun q hq h => by
    obtain ⟨-, -, hn, -⟩ := hτ q hq
    have he := hextn (out q) (hn.symm ▸ h) hq.2.2
    have hs : |q.2| ≤ 1 := by linarith [hq.2.2]
    refine ⟨he, ?_, ?_⟩
    · rw [he]; exact (norm_band hs).trans hn
    · rw [he]; exact level_band hs (by rw [hn]; linarith)
  have hlevel : ∀ x : Space, ‖x‖ = 1 → x ∉ c '' A → cutoff (level x) = 0 := fun x hx hxA => by
    refine cutoff_of_ge ?_
    rw [level, hx, max_eq_left (by norm_num), div_one]
    by_contra h
    push Not at h
    obtain ⟨hu, hb⟩ := band_equator hx (by linarith)
    exact hxA ⟨(equator x, height x), ⟨hu.ge.trans' (by norm_num), hu.le, h.le⟩,
      (hcb _ hu _ h.le).trans hb⟩
  have hgmaps : MapsTo g (closedBall 0 1) {x | ‖x‖ ≤ 1 + cutoff (level x)} := fun x hx => by
    show ‖g x‖ ≤ 1 + cutoff (level (g x))
    rcases hgcase x hx with ⟨q, hq, -, he⟩ | ⟨-, he⟩
    · rw [he]
      rcases le_total (τ q) 1 with h | h
      · have := (hextle (out q) ((hτ q hq).2.2.1.trans_le h) hq.2.2).2.2
        linarith [cutoff_nonneg (level (ext (out q)))]
      · obtain ⟨-, hn, hl⟩ := hband q hq h
        rw [hn, hl]
        exact (hτ q hq).2.1
    · rw [he]
      linarith [mem_closedBall_zero_iff.1 hx, cutoff_nonneg (level x)]
  have hgtop : ∀ x ∈ closedBall (0 : Space) 1,
      ‖g x‖ = 1 + cutoff (level (g x)) ↔ ‖x‖ = 1 := fun x hx => by
    rcases hgcase x hx with ⟨q, hq, rfl, he⟩ | ⟨hxA, he⟩
    · rw [he, (hcn q (hAK hq)).2, ← (hτ q hq).2.2.2]
      rcases lt_or_ge (τ q) 1 with h | h
      · obtain ⟨hK', hc', hn'⟩ := hextle (out q) ((hτ q hq).2.2.1.trans_le h.le) hq.2.2
        have hne : ‖c (out q)‖ ≠ 1 := fun hh => h.ne ((hτ q hq).2.2.1 ▸ (hcn _ hK').2.1 hh)
        rw [hc'] at hn' ⊢
        refine iff_of_false (fun hh => hne ?_) (fun hh => ?_)
        · linarith [cutoff_nonneg (level (c (out q)))]
        · linarith [cutoff_nonneg q.2]
      · obtain ⟨-, hn, hl⟩ := hband q hq h
        rw [hn, hl]
    · rw [he]
      refine ⟨fun h => ?_, fun h => by rw [h, hlevel x h hxA, add_zero]⟩
      linarith [mem_closedBall_zero_iff.1 hx, cutoff_nonneg (level x)]
  have hginj : InjOn g (closedBall 0 1) := by
    have key : ∀ q ∈ A, ∀ x ∈ closedBall (0 : Space) 1, x ∉ c '' A → ext (out q) ≠ x := by
      intro q hq x hx hxA he
      obtain ⟨hlo, -, hn, -⟩ := hτ q hq
      have hle : τ q ≤ 1 := by
        by_contra h
        have := (hband q hq (le_of_not_ge h)).2.1
        rw [he] at this
        linarith [mem_closedBall_zero_iff.1 hx, not_le.1 h]
      refine hxA ⟨out q, ⟨by rw [hn]; exact hlo, hn.trans_le hle, hq.2.2⟩, ?_⟩
      rw [← he, (hextle (out q) (hn.trans_le hle) hq.2.2).2.1]
    intro x hx y hy h
    rcases hgcase x hx with ⟨q, hq, rfl, he⟩ | ⟨hxA, he⟩ <;>
      rcases hgcase y hy with ⟨q', hq', rfl, he'⟩ | ⟨hyA, he'⟩ <;> rw [he, he'] at h
    · obtain ⟨hlo, -, hn, -⟩ := hτ q hq
      obtain ⟨hlo', -, hn', -⟩ := hτ q' hq'
      have hoo : out q = out q' := by
        rcases le_or_gt (τ q) 1 with h1 | h1 <;> rcases le_or_gt (τ q') 1 with h2 | h2
        · obtain ⟨k1, e1, -⟩ := hextle (out q) (hn.trans_le h1) hq.2.2
          obtain ⟨k2, e2, -⟩ := hextle (out q') (hn'.trans_le h2) hq'.2.2
          exact hci k1 k2 (by rw [← e1, ← e2, h])
        · have := (hextle (out q) (hn.trans_le h1) hq.2.2).2.2
          rw [h, (hband q' hq' h2.le).2.1] at this
          linarith
        · have := (hextle (out q') (hn'.trans_le h2) hq'.2.2).2.2
          rw [← h, (hband q hq h1.le).2.1] at this
          linarith
        · rw [(hband q hq h1.le).1, (hband q' hq' h2.le).1] at h
          obtain ⟨e1, e2⟩ := band_injOn (by linarith [hq.2.2]) (by linarith [hq'.2.2])
            (norm_ne_zero_iff.1 (by rw [hn]; linarith)) h
          exact Prod.ext e1 e2
      have hs : q.2 = q'.2 := (congrArg Prod.snd hoo : (out q).2 = (out q').2)
      have ht : τ q = τ q' := by rw [← hn, ← hn', hoo]
      have hr : ‖q.1‖ = ‖q'.1‖ := by
        simp only [τ, hs] at ht
        nlinarith [cutoff_nonneg q'.2]
      have hp := congrArg Prod.fst hoo
      simp only [out, ← ht, ← hr, max_eq_left hq.1] at hp
      have hne : τ q / ‖q.1‖ ≠ 0 := div_ne_zero (by linarith) (by linarith [hq.1])
      exact congrArg c (Prod.ext (smul_right_injective Plane hne hp) hs)
    · exact absurd h (key q hq y hy hyA)
    · exact absurd h.symm (key q' hq' x hx hxA)
    · exact h
  have hgsurj : SurjOn g (closedBall 0 1) {x | ‖x‖ ≤ 1 + cutoff (level x)} := fun x hx => by
    have hpre : ∀ q' : Plane × ℝ, 1 / 2 ≤ ‖q'.1‖ → ‖q'.1‖ ≤ 1 + cutoff q'.2 → |q'.2| ≤ 1 / 2 →
        ext q' ∈ g '' closedBall 0 1 := fun q' h1 h2 hs => by
      set t := 1 / 2 + (‖q'.1‖ - 1 / 2) / (1 + 2 * cutoff q'.2) with ht
      have hc0 := cutoff_nonneg q'.2
      have ht0 : 1 / 2 ≤ t := by
        have : 0 ≤ ‖q'.1‖ - 1 / 2 := by linarith
        linarith [show 0 ≤ (‖q'.1‖ - 1 / 2) / (1 + 2 * cutoff q'.2) by positivity]
      have ht1 : t ≤ 1 := by
        rw [ht, ← le_sub_iff_add_le', div_le_iff₀ (by linarith)]
        linarith
      set q : Plane × ℝ := ((t / ‖q'.1‖) • q'.1, q'.2) with hq
      have hnq : ‖q.1‖ = t := by
        rw [hq, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (by linarith)]
      have hqA : q ∈ A := ⟨hnq.symm ▸ ht0, hnq.symm ▸ ht1, hs⟩
      have hτq : τ q = ‖q'.1‖ := by
        show 1 / 2 + (‖q.1‖ - 1 / 2) * (1 + 2 * cutoff q.2) = ‖q'.1‖
        rw [hnq, ht]
        have : (1 + 2 * cutoff q'.2) ≠ 0 := by linarith
        show 1 / 2 + (1 / 2 + (‖q'.1‖ - 1 / 2) / (1 + 2 * cutoff q'.2) - 1 / 2) *
          (1 + 2 * cutoff q'.2) = ‖q'.1‖
        rw [add_sub_cancel_left, div_mul_cancel₀ _ this, add_sub_cancel]
      have hout : out q = q' := by
        simp only [out, hτq, hnq, max_eq_left ht0]
        refine Prod.ext ?_ rfl
        rw [hq]
        simp only [smul_smul]
        rw [div_mul_div_cancel₀ (by linarith), div_self (by linarith), one_smul]
      exact ⟨c q, mem_closedBall_zero_iff.2 (hcn q (hAK hqA)).1, (hgA q hqA).trans (by rw [hout])⟩
    rcases le_or_gt ‖x‖ 1 with h1 | h1
    · by_cases hxA : x ∈ c '' A
      · obtain ⟨q, hq, rfl⟩ := hxA
        rw [← (hextle q hq.2.1 hq.2.2).2.1]
        exact hpre q hq.1 (hq.2.1.trans (by linarith [cutoff_nonneg q.2])) hq.2.2
      · exact ⟨x, mem_closedBall_zero_iff.2 h1, if_neg hxA⟩
    · obtain ⟨u, hu, hxu, hlx, -⟩ := exists_direction (x := x) (by linarith)
      have hx' : ‖x‖ ≤ 1 + cutoff (height u) := hlx ▸ hx
      have hz : |height u| < 1 / 2 := by
        by_contra h
        rw [cutoff_of_ge (not_lt.1 h)] at hx'
        linarith
      obtain ⟨he, hb⟩ := band_equator hu (by linarith)
      have hn : ‖‖x‖ • equator u‖ = ‖x‖ := by rw [norm_smul, norm_norm, he, mul_one]
      have := hpre (‖x‖ • equator u, height u) (by rw [hn]; linarith) (by rw [hn]; exact hx') hz.le
      rwa [hextn (‖x‖ • equator u, height u) (by rw [hn]; linarith) hz.le,
        band_smul (norm_nonneg x), hb, ← hxu] at this
  have htop : ∀ y ∈ {x : Space | ‖x‖ ≤ 1 + cutoff (level x)},
      ‖stretchRay y‖ = 2 ↔ ‖y‖ = 1 + cutoff (level y) := fun y hy => by
    have h0 := cutoff_nonneg (level y)
    rcases le_total ‖y‖ (1 / 2) with h | h
    · rw [stretchRay_eq_self (Or.inl h)]
      exact iff_of_false (by linarith) (by linarith)
    · rw [norm_stretchRay h, ← eq_sub_iff_add_eq', div_eq_iff (by linarith)]
      constructor <;> intro <;> linarith
  -- away from the axis the middle of the collar goes to the equatorial plane
  have hflat : ∀ p : Plane, 2 / 3 ≤ ‖p‖ → ‖p‖ ≤ 1 → ∀ s : ℝ, |s| ≤ 1 / 4 →
      stretchRay (g (c (p, s))) = band (((3 * ‖p‖ - 1) / ‖p‖) • p) s := fun p h1 h2 s hs => by
    have hq : (p, s) ∈ A := ⟨by linarith, h2, by linarith⟩
    have hτp : τ (p, s) = 3 * ‖p‖ - 1 := by simp only [τ, cutoff_of_le hs]; ring
    obtain ⟨he, -, hl⟩ := hband _ hq (by rw [hτp]; linarith)
    rw [hgA _ hq, stretchRay_eq_self (Or.inr (by rw [hl]; exact cutoff_of_le hs)), he]
    simp only [out, hτp, max_eq_left (show (1 / 2 : ℝ) ≤ ‖p‖ by linarith)]
  refine ⟨stretchRay ∘ g, continuous_stretchRay.comp_continuousOn hgc,
    bijOn_stretchRay.comp ⟨hgmaps, hginj, hgsurj⟩,
    fun x hx => (htop _ (hgmaps hx)).trans (hgtop x hx), fun u hu s hs => ?_, ?_⟩
  · rw [comp_apply, hflat u (by linarith) hu.le s hs, hu]
    norm_num
    rw [band_smul zero_le_two, two_smul, two_smul]
  -- the radius of the shell
  have hmem0 : ∀ p ∈ closedBall (0 : Plane) 1, ((p, (0 : ℝ))) ∈ K := fun p hp =>
    ⟨hp, by norm_num, by norm_num⟩
  have hf : ContinuousOn (fun p : Plane => max 1 ‖stretchRay (g (c (p, 0)))‖)
      (closedBall 0 (2 / 3)) := by
    refine ContinuousOn.sup continuousOn_const (continuous_stretchRay.comp_continuousOn (hgc.comp
      (hc.comp (by fun_prop) ?_) ?_)).norm
    · exact fun p hp => hmem0 p (closedBall_subset_closedBall (by norm_num) hp)
    · exact fun p hp => mem_closedBall_zero_iff.2
        (hcn _ (hmem0 p (closedBall_subset_closedBall (by norm_num) hp))).1
  obtain ⟨p₀, hp₀, hmax⟩ := (isCompact_closedBall (0 : Plane) (2 / 3)).exists_isMaxOn
    (nonempty_closedBall.2 (by norm_num)) hf
  set m := max 1 ‖stretchRay (g (c (p₀, 0)))‖ with hm
  have hm2 : m < 2 := by
    have hp : p₀ ∈ closedBall (0 : Plane) 1 := closedBall_subset_closedBall (by norm_num) hp₀
    have hx := mem_closedBall_zero_iff.2 (hcn _ (hmem0 p₀ hp)).1
    refine max_lt one_lt_two (lt_of_le_of_ne
      (mem_closedBall_zero_iff.1 (bijOn_stretchRay.mapsTo (hgmaps hx))) fun h => ?_)
    have := (hcn _ (hmem0 p₀ hp)).2.1 ((hgtop _ hx).1 ((htop _ (hgmaps hx)).1 h))
    simp only at this
    linarith [mem_closedBall_zero_iff.1 hp₀]
  have hm1 : 1 ≤ m := le_max_left _ _
  refine ⟨(m + 2) / 2, by linarith, by linarith, fun p hp hR => ?_, fun v h1 h2 => ?_⟩
  · rw [mem_closedBall_zero_iff] at hp
    by_cases h : ‖p‖ ≤ 2 / 3
    · have := hmax (mem_closedBall_zero_iff.2 h)
      simp only [mem_ofPred_eq, comp_apply] at this hR
      linarith [le_max_right 1 ‖stretchRay (g (c (p, 0)))‖]
    · rw [comp_apply, hflat p (le_of_not_ge h) hp 0 (by norm_num), band_zero_right, height_pt]
  · set t := (‖v‖ + 1) / 3 with ht
    have hv : ‖v‖ ≠ 0 := by linarith
    have hnp : ‖(t / ‖v‖) • v‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hv]
    refine ⟨(t / ‖v‖) • v, mem_closedBall_zero_iff.2 (hnp.trans_le (by linarith)), ?_⟩
    rw [comp_apply, hflat _ (by rw [hnp]; linarith) (by rw [hnp]; linarith) 0 (by norm_num),
      band_zero_right, hnp, smul_smul, div_mul_div_comm, mul_comm t ‖v‖]
    congr 1
    rw [show (3 * t - 1) = ‖v‖ by rw [ht]; ring, mul_comm ‖v‖ t, div_self, one_smul]
    have : 0 < t := by linarith
    positivity

end Canon.DiscInBall
