import Canon.Lemmas.LittleBoxes.CentreExtension
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Extending families of little boxes

A *box family* indexed by `A` is a map `e : A → ℝ^k × ℝ^k` (lower and upper corners).  For a map
`s : A → X` it is *admissible* when every box is a sub-box of the unit box (`0 ≤ lower < upper ≤ 1`
in every coordinate) and the closed boxes of two distinct indices with the same image under `s`
are disjoint; these are the points of the space `E({B_x}, s)` of Lawson, Lipshitz and Sarkar.

The main result, `LittleBoxes.exists_box_extension`, says that an admissible box family depending
continuously on a point of a closed subset `T` of a compact metric space `K` of Hausdorff
dimension less than `k` extends to an admissible family over `K`.  With `K` a cube of dimension
`l < k` and `T` its boundary this is the connectivity statement used to build spatial
refinements; it is proved here directly from the centre extension lemma, by extending the centres
of the boxes in general position and shrinking the boxes away from `T`.
-/

open Set Metric

namespace LittleBoxes

/-- The logistic map `ℝ → (0,1)`. -/
noncomputable def squash (u : ℝ) : ℝ := 1 / (1 + Real.exp (-u))

/-- The inverse of the logistic map on `(0,1)`. -/
noncomputable def unsquash (t : ℝ) : ℝ := Real.log (t / (1 - t))

theorem squash_pos (u : ℝ) : 0 < squash u := by
  unfold squash
  positivity

theorem squash_lt_one (u : ℝ) : squash u < 1 := by
  unfold squash
  rw [div_lt_one (by positivity)]
  linarith [Real.exp_pos (-u)]

theorem squash_injective : Function.Injective squash := by
  intro u v h
  unfold squash at h
  have h1 : 1 + Real.exp (-u) = 1 + Real.exp (-v) := by
    have hu : (0 : ℝ) < 1 + Real.exp (-u) := by positivity
    have hv : (0 : ℝ) < 1 + Real.exp (-v) := by positivity
    field_simp at h
    linarith
  have h2 : Real.exp (-u) = Real.exp (-v) := by linarith
  have h3 := Real.exp_injective h2
  linarith

theorem continuous_squash : Continuous squash := by
  unfold squash
  refine Continuous.div continuous_const (by fun_prop) fun u => ?_
  positivity

theorem squash_unsquash {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : squash (unsquash t) = t := by
  unfold squash unsquash
  have h2 : 0 < 1 - t := by linarith
  rw [Real.exp_neg, Real.exp_log (by positivity)]
  field_simp
  ring

theorem continuousOn_unsquash : ContinuousOn unsquash (Ioo 0 1) := by
  unfold unsquash
  refine ContinuousOn.log (ContinuousOn.div continuousOn_id (by fun_prop) ?_) ?_
  · intro t ht
    have := ht.2
    intro h
    linarith
  · intro t ht
    have h1 := ht.1
    have h2 : 0 < 1 - t := by linarith [ht.2]
    exact (div_pos h1 h2).ne'

/-- Two closed boxes with nonempty interior are disjoint exactly when some coordinate separates
them. -/
theorem disjoint_Icc_pi_iff {k : ℕ} {l u l' u' : Fin k → ℝ} (h : ∀ i, l i ≤ u i)
    (h' : ∀ i, l' i ≤ u' i) :
    Disjoint (Icc l u) (Icc l' u') ↔ ∃ i, u i < l' i ∨ u' i < l i := by
  constructor
  · intro hd
    by_contra hcon
    push Not at hcon
    exact Set.disjoint_left.1 hd
      (show (fun i => max (l i) (l' i)) ∈ Icc l u from
        ⟨fun i => le_max_left _ _, fun i => max_le (h i) (hcon i).1⟩)
      ⟨fun i => le_max_right _ _, fun i => max_le (hcon i).2 (h' i)⟩
  · rintro ⟨i, hi⟩
    refine Set.disjoint_left.2 fun p hp hp' => ?_
    rcases hi with hi | hi
    · exact absurd ((hp'.1 i).trans (hp.2 i)) (not_le.2 hi)
    · exact absurd ((hp.1 i).trans (hp'.2 i)) (not_le.2 hi)

/-- **Box extension lemma.**  Let `K` be a compact metric space of Hausdorff dimension less than
`k`, `T ⊆ K` closed, `A` finite and `s : A → X`.  Let `g y : A → ℝ^k × ℝ^k` (lower and upper
corners) be, for `y ∈ T`, a family of sub-boxes of the unit box such that the closed boxes of
distinct indices with the same image under `s` are disjoint, depending continuously on `y ∈ T`.
Then `g` extends to a continuous family over `K` with the same properties. -/
theorem exists_box_extension {K : Type*} [MetricSpace K] [CompactSpace K] {k : ℕ} {A X : Type*}
    [Finite A] (s : A → X) (hdim : dimH (univ : Set K) < k) {T : Set K} (hT : IsClosed T)
    (g : K → A → (Fin k → ℝ) × (Fin k → ℝ)) (hg : ContinuousOn g T)
    (hbox : ∀ y ∈ T, ∀ a i, 0 ≤ (g y a).1 i ∧ (g y a).1 i < (g y a).2 i ∧ (g y a).2 i ≤ 1)
    (hdisj : ∀ y ∈ T, ∀ a b, a ≠ b → s a = s b →
      Disjoint (Icc (g y a).1 (g y a).2) (Icc (g y b).1 (g y b).2)) :
    ∃ G : K → A → (Fin k → ℝ) × (Fin k → ℝ), Continuous G ∧ (∀ y ∈ T, G y = g y) ∧
      (∀ x a i, 0 ≤ (G x a).1 i ∧ (G x a).1 i < (G x a).2 i ∧ (G x a).2 i ≤ 1) ∧
      ∀ x a b, a ≠ b → s a = s b →
        Disjoint (Icc (G x a).1 (G x a).2) (Icc (G x b).1 (G x b).2) := by
  classical
  cases nonempty_fintype A
  -- centres and half-widths on `T`
  have hg1 : ContinuousOn (fun y a i => (g y a).1 i) T := by
    refine continuousOn_pi.2 fun a => continuousOn_pi.2 fun i => ?_
    exact (continuous_apply i).comp_continuousOn
      (continuous_fst.comp_continuousOn ((continuous_apply a).comp_continuousOn hg))
  have hg2 : ContinuousOn (fun y a i => (g y a).2 i) T := by
    refine continuousOn_pi.2 fun a => continuousOn_pi.2 fun i => ?_
    exact (continuous_apply i).comp_continuousOn
      (continuous_snd.comp_continuousOn ((continuous_apply a).comp_continuousOn hg))
  have hg1' : ∀ a i, ContinuousOn (fun y => (g y a).1 i) T := fun a i =>
    (continuous_apply i).comp_continuousOn ((continuous_apply a).comp_continuousOn hg1)
  have hg2' : ∀ a i, ContinuousOn (fun y => (g y a).2 i) T := fun a i =>
    (continuous_apply i).comp_continuousOn ((continuous_apply a).comp_continuousOn hg2)
  -- Step 1: extend the centres, transported to `ℝ^k` by the logistic map.
  obtain ⟨C', hC'c, hC'T, hC'ne⟩ := exists_extension_ne (K := K) (k := k)
    (fun a b : A => a ≠ b ∧ s a = s b) (fun a b h => h.1) hdim hT
    (fun y a i => unsquash (((g y a).1 i + (g y a).2 i) / 2))
    (by
      refine continuousOn_pi.2 fun a => continuousOn_pi.2 fun i => ?_
      refine continuousOn_unsquash.comp (((hg1' a i).add (hg2' a i)).div_const 2) ?_
      intro y hy
      obtain ⟨h0, h1, h2⟩ := hbox y hy a i
      exact ⟨by linarith, by linarith⟩)
    (by
      intro y hy a b hab heq
      obtain ⟨i, hi⟩ := (disjoint_Icc_pi_iff (fun i => (hbox y hy a i).2.1.le)
        (fun i => (hbox y hy b i).2.1.le)).1 (hdisj y hy a b hab.1 hab.2)
      have hmid : ∀ c, squash (unsquash (((g y c).1 i + (g y c).2 i) / 2)) =
          ((g y c).1 i + (g y c).2 i) / 2 := fun c => by
        obtain ⟨h0, h1, h2⟩ := hbox y hy c i
        exact squash_unsquash (by linarith) (by linarith)
      have := congrArg squash (congrFun heq i)
      rw [hmid a, hmid b] at this
      obtain ⟨_, ha1, _⟩ := hbox y hy a i
      obtain ⟨_, hb1, _⟩ := hbox y hy b i
      rcases hi with hi | hi <;> linarith)
  set C : K → A → Fin k → ℝ := fun x a i => squash (C' x a i) with hC
  have hCc : Continuous C := by
    refine continuous_pi fun a => continuous_pi fun i => ?_
    exact continuous_squash.comp ((continuous_apply i).comp ((continuous_apply a).comp hC'c))
  have hCc' : ∀ a i, Continuous fun x => C x a i := fun a i =>
    (continuous_apply i).comp ((continuous_apply a).comp hCc)
  have hC0 : ∀ x a i, 0 < C x a i := fun x a i => squash_pos _
  have hC1 : ∀ x a i, C x a i < 1 := fun x a i => squash_lt_one _
  have hCT : ∀ y ∈ T, ∀ a i, C y a i = ((g y a).1 i + (g y a).2 i) / 2 := fun y hy a i => by
    obtain ⟨h0, h1, h2⟩ := hbox y hy a i
    simp only [hC, hC'T y hy]
    exact squash_unsquash (by linarith) (by linarith)
  have hCne : ∀ x a b, a ≠ b → s a = s b → C x a ≠ C x b := fun x a b hab hs h =>
    hC'ne x a b ⟨hab, hs⟩ (funext fun i => squash_injective (congrFun h i))
  -- distance of the centres to the walls
  set m : K → A → Fin k → ℝ := fun x a i => min (C x a i) (1 - C x a i) with hm
  have hmc : ∀ a i, Continuous fun x => m x a i := fun a i => (hCc' a i).min
    (continuous_const.sub (hCc' a i))
  have hmpos : ∀ x a i, 0 < m x a i := fun x a i => lt_min (hC0 x a i) (by linarith [hC1 x a i])
  have hmle : ∀ x a i, m x a i ≤ 1 / 2 := fun x a i => by
    rcases le_total (C x a i) (1 / 2) with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  -- Step 2: extend the half-widths and make them positive and at most `m`.
  obtain ⟨H₀, hH₀⟩ := ContinuousMap.exists_restrict_eq hT
    (⟨T.domRestrict fun y a i => ((g y a).2 i - (g y a).1 i) / 2,
      continuousOn_iff_continuous_domRestrict.1 (by
        refine continuousOn_pi.2 fun a => continuousOn_pi.2 fun i => ?_
        exact ((hg2' a i).sub (hg1' a i)).div_const 2)⟩ : C(T, A → Fin k → ℝ))
  have hH₀T : ∀ y ∈ T, ∀ a i, H₀ y a i = ((g y a).2 i - (g y a).1 i) / 2 := fun y hy a i =>
    congrFun (congrFun (DFunLike.congr_fun hH₀ ⟨y, hy⟩) a) i
  have hH₀c : ∀ a i, Continuous fun x => H₀ x a i := fun a i =>
    (continuous_apply i).comp ((continuous_apply a).comp H₀.continuous)
  set Z : Set K := {x | ∃ a i, H₀ x a i ≤ 0} with hZ
  have hZc : IsClosed Z := by
    have : Z = ⋃ a, ⋃ i, {x | H₀ x a i ≤ 0} := by ext x; simp [hZ]
    rw [this]
    exact isClosed_iUnion_of_finite fun a => isClosed_iUnion_of_finite fun i =>
      isClosed_le (hH₀c a i) continuous_const
  have hTZ : Disjoint T Z := by
    refine Set.disjoint_left.2 fun y hy hyZ => ?_
    obtain ⟨a, i, hai⟩ := hyZ
    rw [hH₀T y hy] at hai
    linarith [(hbox y hy a i).2.1]
  obtain ⟨γ, hγT, hγZ, hγI⟩ := exists_continuous_zero_one_of_isClosed hT hZc hTZ
  set Hh : K → A → Fin k → ℝ := fun x a i => min (m x a i) (max (H₀ x a i) (γ x * m x a i))
    with hHh
  have hHhc : ∀ a i, Continuous fun x => Hh x a i := fun a i =>
    (hmc a i).min ((hH₀c a i).max (γ.continuous.mul (hmc a i)))
  have hHhpos : ∀ x a i, 0 < Hh x a i := fun x a i => by
    refine lt_min (hmpos x a i) ?_
    by_cases hx : x ∈ Z
    · have : γ x = 1 := hγZ hx
      rw [this, one_mul]
      exact lt_of_lt_of_le (hmpos x a i) (le_max_right _ _)
    · have : 0 < H₀ x a i := by
        by_contra hcon
        exact hx ⟨a, i, not_lt.1 hcon⟩
      exact lt_of_lt_of_le this (le_max_left _ _)
  have hHhle : ∀ x a i, Hh x a i ≤ m x a i := fun x a i => min_le_left _ _
  have hHhT : ∀ y ∈ T, ∀ a i, Hh y a i = ((g y a).2 i - (g y a).1 i) / 2 := fun y hy a i => by
    obtain ⟨h0, h1, h2⟩ := hbox y hy a i
    have hγ : γ y = 0 := hγT hy
    simp only [hHh, hγ, zero_mul, hH₀T y hy]
    rw [max_eq_left (by linarith), min_eq_right]
    simp only [hm, hCT y hy]
    exact le_min (by linarith) (by linarith)
  -- Step 3: the open set `W` where the boxes with half-widths `Hh` are already disjoint.
  set W : Set K := {x | ∀ a b, a ≠ b → s a = s b →
    ∃ i, Hh x a i + Hh x b i < |C x a i - C x b i|} with hW
  have hWo : IsOpen W := by
    have : W = ⋂ a, ⋂ b, {x | a ≠ b → s a = s b →
        ∃ i, Hh x a i + Hh x b i < |C x a i - C x b i|} := by
      ext x; simp [hW]
    rw [this]
    refine isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => ?_
    by_cases hab : a ≠ b ∧ s a = s b
    · have : {x | a ≠ b → s a = s b → ∃ i, Hh x a i + Hh x b i < |C x a i - C x b i|} =
          ⋃ i, {x | Hh x a i + Hh x b i < |C x a i - C x b i|} := by
        ext x
        simp only [mem_ofPred_eq, mem_iUnion]
        exact ⟨fun h => h hab.1 hab.2, fun h _ _ => h⟩
      rw [this]
      exact isOpen_iUnion fun i => isOpen_lt ((hHhc a i).add (hHhc b i))
        (((hCc' a i).sub (hCc' b i)).abs)
    · have : {x | a ≠ b → s a = s b → ∃ i, Hh x a i + Hh x b i < |C x a i - C x b i|} =
          univ := by
        ext x
        simp only [mem_ofPred_eq, mem_univ, iff_true]
        exact fun h1 h2 => (hab ⟨h1, h2⟩).elim
      rw [this]
      exact isOpen_univ
  have hTW : T ⊆ W := by
    intro y hy a b hab hs
    obtain ⟨i, hi⟩ := (disjoint_Icc_pi_iff (fun i => (hbox y hy a i).2.1.le)
      (fun i => (hbox y hy b i).2.1.le)).1 (hdisj y hy a b hab hs)
    refine ⟨i, ?_⟩
    rw [hHhT y hy, hHhT y hy, hCT y hy, hCT y hy]
    rcases hi with hi | hi
    · rw [abs_sub_comm, abs_of_nonneg] <;> linarith [(hbox y hy a i).2.1, (hbox y hy b i).2.1]
    · rw [abs_of_nonneg] <;> linarith [(hbox y hy a i).2.1, (hbox y hy b i).2.1]
  -- a uniform separation `δ` of the centres on the compact complement of `W`
  have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Wᶜ, ∀ a b, a ≠ b → s a = s b → δ ≤ ‖C x a - C x b‖ := by
    have h : ∀ p : A × A, ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Wᶜ, p.1 ≠ p.2 → s p.1 = s p.2 →
        δ ≤ ‖C x p.1 - C x p.2‖ := by
      intro p
      by_cases hp : p.1 ≠ p.2 ∧ s p.1 = s p.2
      · obtain ⟨δ, hδ, hδ'⟩ := exists_pos_forall_le_of_isCompact hWo.isClosed_compl.isCompact
          (g := fun x => ‖C x p.1 - C x p.2‖)
          (((continuous_apply p.1).comp hCc).sub ((continuous_apply p.2).comp hCc)).norm
          (fun x _ => norm_pos_iff.2 (sub_ne_zero.2 (hCne x _ _ hp.1 hp.2)))
        exact ⟨δ, hδ, fun x hx _ _ => hδ' x hx⟩
      · exact ⟨1, one_pos, fun x _ h1 h2 => (hp ⟨h1, h2⟩).elim⟩
    choose δ' hδ'pos hδ' using h
    obtain ⟨δ, hδ, hδle⟩ := exists_pos_forall_le_of_finite δ' hδ'pos
    exact ⟨δ, hδ, fun x hx a b hab hs => (hδle (a, b)).trans (hδ' (a, b) x hx hab hs)⟩
  obtain ⟨δ, hδ, hδW⟩ := hδ
  obtain ⟨ν, hνT, hνW, hνI⟩ := exists_continuous_zero_one_of_isClosed hT hWo.isClosed_compl
    (disjoint_compl_right.mono_left hTW)
  set μ₀ : ℝ := min 1 δ / 2 with hμ₀
  have hμ₀pos : 0 < μ₀ := by rw [hμ₀]; positivity
  have hμ₀le : μ₀ ≤ 1 / 2 := by
    rw [hμ₀]
    have := min_le_left (1 : ℝ) δ
    linarith
  have hμ₀δ : μ₀ < δ := by
    rw [hμ₀]
    have := min_le_right (1 : ℝ) δ
    linarith
  set μ : K → ℝ := fun x => 1 - ν x * (1 - μ₀) with hμ
  have hμc : Continuous μ := by fun_prop
  have hμT : ∀ y ∈ T, μ y = 1 := fun y hy => by
    have : ν y = 0 := hνT hy
    simp [hμ, this]
  have hμW : ∀ x ∈ Wᶜ, μ x = μ₀ := fun x hx => by
    have : ν x = 1 := hνW hx
    simp [hμ, this]
  have hμpos : ∀ x, 0 < μ x := fun x => by
    have h1 := (hνI x).1
    have h2 := (hνI x).2
    simp only [hμ]
    nlinarith
  have hμle : ∀ x, μ x ≤ 1 := fun x => by
    have h1 := (hνI x).1
    simp only [hμ]
    nlinarith
  -- Step 4: the extension.
  set H : K → A → Fin k → ℝ := fun x a i => μ x * Hh x a i with hH
  have hHc : ∀ a i, Continuous fun x => H x a i := fun a i => hμc.mul (hHhc a i)
  have hHpos : ∀ x a i, 0 < H x a i := fun x a i => mul_pos (hμpos x) (hHhpos x a i)
  have hHle : ∀ x a i, H x a i ≤ Hh x a i := fun x a i => by
    simp only [hH]
    have := hHhpos x a i
    nlinarith [hμle x]
  have hHm : ∀ x a i, H x a i ≤ m x a i := fun x a i => (hHle x a i).trans (hHhle x a i)
  refine ⟨fun x a => (fun i => C x a i - H x a i, fun i => C x a i + H x a i), ?_, ?_, ?_, ?_⟩
  · refine continuous_pi fun a => Continuous.prodMk ?_ ?_
    · exact continuous_pi fun i => (hCc' a i).sub (hHc a i)
    · exact continuous_pi fun i => (hCc' a i).add (hHc a i)
  · intro y hy
    funext a
    have h1 : ∀ i, C y a i - H y a i = (g y a).1 i := fun i => by
      simp only [hH, hμT y hy, one_mul, hHhT y hy, hCT y hy]; ring
    have h2 : ∀ i, C y a i + H y a i = (g y a).2 i := fun i => by
      simp only [hH, hμT y hy, one_mul, hHhT y hy, hCT y hy]; ring
    exact Prod.ext (funext h1) (funext h2)
  · intro x a i
    have h1 := hHm x a i
    have h2 := hHpos x a i
    have h3 : m x a i ≤ C x a i := min_le_left _ _
    have h4 : m x a i ≤ 1 - C x a i := min_le_right _ _
    exact ⟨by simp only; linarith, by simp only; linarith, by simp only; linarith⟩
  · intro x a b hab hs
    rw [disjoint_Icc_pi_iff (fun i => by simp only; linarith [hHpos x a i])
      (fun i => by simp only; linarith [hHpos x b i])]
    have key : ∃ i, H x a i + H x b i < |C x a i - C x b i| := by
      by_cases hx : x ∈ W
      · obtain ⟨i, hi⟩ := hx a b hab hs
        exact ⟨i, lt_of_le_of_lt (add_le_add (hHle x a i) (hHle x b i)) hi⟩
      · have hd := hδW x hx a b hab hs
        have : ∃ i, δ ≤ |C x a i - C x b i| := by
          by_contra hcon
          push Not at hcon
          have : ‖C x a - C x b‖ < δ := by
            rw [pi_norm_lt_iff hδ]
            intro i
            simpa [Real.norm_eq_abs] using hcon i
          linarith
        obtain ⟨i, hi⟩ := this
        refine ⟨i, lt_of_lt_of_le ?_ hi⟩
        have e1 : H x a i + H x b i = μ₀ * (Hh x a i + Hh x b i) := by
          simp only [hH, hμW x hx]; ring
        rw [e1]
        have h1 : Hh x a i + Hh x b i ≤ 1 := by
          have := (hHhle x a i).trans (hmle x a i)
          have := (hHhle x b i).trans (hmle x b i)
          linarith
        have h2 : 0 < Hh x a i + Hh x b i := add_pos (hHhpos x a i) (hHhpos x b i)
        nlinarith
    obtain ⟨i, hi⟩ := key
    refine ⟨i, ?_⟩
    simp only
    rcases le_total (C x a i) (C x b i) with h | h
    · left
      rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hi
      linarith
    · right
      rw [abs_of_nonneg (by linarith)] at hi
      linarith

end LittleBoxes
