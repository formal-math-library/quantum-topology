import Canon.Lemmas.TopologicalFour.RadialShrink
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Shrinking a null family of starlike sets

A family of pairwise disjoint compact sets is null when, for every positive bound, only finitely
many of them have a larger diameter.  A member that some chart carries to a star-convex set can
then be squeezed to small size by a homeomorphism supported near it that keeps all other small
members small: the squeezing is done in so many thin shells that each other member meets at most
two of them.  It follows that a map of a compact metric space whose nondegenerate fibres form a
null family of such sets meets Bing's condition for shrinking.

* `TopologicalFour.exists_isOpen_of_null`: a null family is upper semicontinuous;
* `TopologicalFour.exists_homeomorph_extend`: a supported homeomorphism of a chart extends;
* `TopologicalFour.exists_homeomorph_squeeze`: squeezing one member;
* `TopologicalFour.exists_homeomorph_shrink_of_null_starlike`: Bing's condition.
-/

open Metric Set

namespace TopologicalFour

/-- A homeomorphism that fixes the points outside a set maps the set into itself. -/
theorem apply_mem_of_fixed_outside {X : Type*} [TopologicalSpace X] (h : X ≃ₜ X) {S : Set X}
    (hS : ∀ x, x ∉ S → h x = x) {x : X} (hx : x ∈ S) : h x ∈ S := by
  by_contra hn
  exact hn ((h.injective (hS _ hn)).symm ▸ hx)

/-- Near a compact set the other members of a null family of compact sets lie close to it. -/
theorem exists_isOpen_of_null {X : Type*} [MetricSpace X] {K : Set X} (hK : IsCompact K)
    {D : Set (Set X)} (hcpt : ∀ B ∈ D, IsCompact B) (hdisj : ∀ B ∈ D, B ≠ K → Disjoint B K)
    (hnull : ∀ δ > 0, {B ∈ D | δ < diam B}.Finite) {V : Set X} (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ U ⊆ V ∧ ∀ B ∈ D, B ≠ K → (B ∩ U).Nonempty → B ⊆ V := by
  obtain ⟨τ, hτ, hτV⟩ := hK.exists_thickening_subset_open hV hKV
  set bad := {B ∈ D | τ / 2 < diam B ∧ B ≠ K} with hbad
  have hfin : bad.Finite :=
    (hnull (τ / 2) (half_pos hτ)).subset fun B hB => ⟨hB.1, hB.2.1⟩
  refine ⟨thickening (τ / 2) K ∩ (⋃ B ∈ bad, B)ᶜ,
    isOpen_thickening.inter (hfin.isClosed_biUnion fun B hB => (hcpt B hB.1).isClosed).isOpen_compl,
    subset_inter (self_subset_thickening (half_pos hτ) K) ?_,
    inter_subset_left.trans ((thickening_mono (by linarith) K).trans hτV), ?_⟩
  · intro x hx hx'
    simp only [mem_iUnion, exists_prop] at hx'
    obtain ⟨B, hB, hxB⟩ := hx'
    exact (hdisj B hB.1 hB.2.2).notMem_of_mem_left hxB hx
  · rintro B hB hBK ⟨x, hxB, hxU, hxbad⟩ y hy
    have hsmall : diam B ≤ τ / 2 := le_of_not_gt fun hlt =>
      hxbad (mem_biUnion (⟨hB, hlt, hBK⟩ : B ∈ bad) hxB)
    obtain ⟨k, hk, hxk⟩ := mem_thickening_iff.1 hxU
    refine hτV (mem_thickening_iff.2 ⟨k, hk, ?_⟩)
    have hyx := dist_le_diam_of_mem (hcpt B hB).isBounded hy hxB
    have := dist_triangle y x k
    linarith

open Classical in
/-- A homeomorphism of the model that fixes the points outside a compact subset of the target of a
chart gives a homeomorphism of the space. -/
theorem exists_homeomorph_extend {X E : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace E] (e : OpenPartialHomeomorph X E) (g : E ≃ₜ E) {C : Set E}
    (hC : IsCompact C) (hCt : C ⊆ e.target) (hg : ∀ z, z ∉ C → g z = z) :
    ∃ H : X ≃ₜ X, (∀ x ∈ e.source, H x = e.symm (g (e x))) ∧
      ∀ x, x ∉ e.symm '' C → H x = x := by
  set S := e.symm '' C with hS
  have hScl : IsClosed S := (hC.image_of_continuousOn (e.continuousOn_symm.mono hCt)).isClosed
  have hSs : S ⊆ e.source := by
    rintro - ⟨z, hz, rfl⟩
    exact e.map_target (hCt hz)
  set F : (E ≃ₜ E) → X → X := fun g x => if x ∈ e.source then e.symm (g (e x)) else x with hF
  have maps : ∀ g : E ≃ₜ E, (∀ z, z ∉ C → g z = z) → ∀ z ∈ e.target, g z ∈ e.target := by
    intro g hg z hz
    by_cases hzC : z ∈ C
    · exact hCt (apply_mem_of_fixed_outside g hg hzC)
    · rwa [hg z hzC]
  have fix : ∀ g : E ≃ₜ E, (∀ z, z ∉ C → g z = z) → ∀ x, x ∉ S → F g x = x := by
    intro g hg x hx
    by_cases hxs : x ∈ e.source
    · have : e x ∉ C := fun h => hx ⟨e x, h, e.left_inv hxs⟩
      simp [hF, hxs, hg _ this]
    · simp [hF, hxs]
  have cont : ∀ g : E ≃ₜ E, (∀ z, z ∉ C → g z = z) → Continuous (F g) := by
    intro g hg
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hxs : x ∈ e.source
    · have h1 : ContinuousAt (fun y => e.symm (g (e y))) x :=
        ContinuousAt.comp (e.continuousAt_symm (maps g hg _ (e.map_source hxs)))
          (g.continuous.continuousAt.comp (e.continuousAt hxs))
      exact h1.congr (Filter.eventuallyEq_of_mem (e.open_source.mem_nhds hxs)
        fun y hy => by simp [hF, hy])
    · exact continuousAt_id.congr (Filter.eventuallyEq_of_mem
        (hScl.isOpen_compl.mem_nhds fun h => hxs (hSs h)) fun y hy => (fix g hg y hy).symm)
  have inv : ∀ g : E ≃ₜ E, (∀ z, z ∉ C → g z = z) → ∀ x, F g.symm (F g x) = x := by
    intro g hg x
    by_cases hxs : x ∈ e.source
    · have hm := maps g hg _ (e.map_source hxs)
      simp [hF, hxs, e.map_target hm, e.right_inv hm]
    · simp [hF, hxs]
  have hg' : ∀ z, z ∉ C → g.symm z = z := fun z hz => g.injective (by simp [hg z hz])
  refine ⟨⟨⟨F g, F g.symm, inv g hg, ?_⟩, cont g hg, cont _ hg'⟩,
    fun x hx => by simp [hF, hx], fix g hg⟩
  exact fun x => by simpa using inv g.symm hg' x

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- One member of a null family whose image in a chart is star-convex can be squeezed to small
size near itself, every other member being fixed pointwise or of small size afterwards. -/
theorem exists_homeomorph_squeeze {X : Type*} [MetricSpace X] {K : Set X} (hK : IsCompact K)
    (hne : K.Nonempty) (e : OpenPartialHomeomorph X E) (hKe : K ⊆ e.source) {c : E}
    (hstar : StarConvex ℝ c (e '' K)) {D : Set (Set X)} (hcpt : ∀ B ∈ D, IsCompact B)
    (hdisj : ∀ B ∈ D, B ≠ K → Disjoint B K) (hnull : ∀ δ > 0, {B ∈ D | δ < diam B}.Finite)
    {V : Set X} (hV : IsOpen V) (hKV : K ⊆ V) {ε : ℝ} (hε : 0 < ε) :
    ∃ (H : X ≃ₜ X) (S : Set X), IsCompact S ∧ S ⊆ V ∧ (∀ x, x ∉ S → H x = x) ∧
      diam (H '' K) ≤ ε ∧
      ∀ B ∈ D, B ≠ K → (∀ x ∈ B, H x = x) ∨ diam (H '' B) ≤ ε := by
  classical
  set K' := e '' K with hK'
  have hK'c : IsCompact K' := hK.image_of_continuousOn (e.continuousOn.mono hKe)
  have hK'ne : K'.Nonempty := hne.image e
  have hK't : K' ⊆ e.target := image_subset_iff.2 fun x hx => e.map_source (hKe hx)
  have hmem : ∀ {z : E} {δ : ℝ}, infDist z K' < δ → z ∈ thickening δ K' := fun h =>
    mem_thickening_iff.2 ((infDist_lt_iff hK'ne).1 h)
  -- the support: the points at distance at most `a` from the image
  obtain ⟨a₂, ha₂, ha₂t⟩ := hK'c.exists_cthickening_subset_open (e.isOpen_inter_preimage_symm hV)
    (by
      rintro - ⟨x, hx, rfl⟩
      exact ⟨e.map_source (hKe hx), by simpa [e.left_inv (hKe hx)] using hKV hx⟩)
  set a := a₂ / 2 with ha
  have ha0 : 0 < a := half_pos ha₂
  set C := {z : E | infDist z K' ≤ a} with hC
  have hCsub : C ⊆ cthickening a₂ K' := fun z hz =>
    thickening_subset_cthickening _ _ (hmem (lt_of_le_of_lt hz (by linarith)))
  have hCc : IsCompact C :=
    hK'c.cthickening.of_isClosed_subset (isClosed_le (by fun_prop) continuous_const) hCsub
  have hCt : C ⊆ e.target := fun z hz => (ha₂t (hCsub hz)).1
  set S := e.symm '' C with hS
  have hSc : IsCompact S := hCc.image_of_continuousOn (e.continuousOn_symm.mono hCt)
  have hSV : S ⊆ V := by
    rintro - ⟨z, hz, rfl⟩
    exact (ha₂t (hCsub hz)).2
  have hSs : S ⊆ e.source := by
    rintro - ⟨z, hz, rfl⟩
    exact e.map_target (hCt hz)
  -- moduli
  obtain ⟨R, hR, hCR⟩ := hCc.isBounded.subset_closedBall_lt 0 c
  obtain ⟨ω, hω, hωC⟩ := Metric.uniformContinuousOn_iff.1
    (hCc.uniformContinuousOn_of_continuous (e.continuousOn_symm.mono hCt)) ε hε
  obtain ⟨σ, hσ, hσS⟩ := Metric.uniformContinuousOn_iff.1
    (hSc.uniformContinuousOn_of_continuous (e.continuousOn.mono hSs)) (ω / 2) (half_pos hω)
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * R / ω)
  have hk0 : (0 : ℝ) < k := lt_of_le_of_lt (by positivity) hk
  set η := min 2⁻¹ (ω / (8 * R)) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := (min_le_left _ _).trans (by norm_num)
  -- the shells
  have step : ∀ δ > 0, ∃ δ' : ℝ, 0 < δ' ∧ δ' < δ ∧ ∀ B ∈ D, B ≠ K → ∀ x ∈ B, x ∈ e.source →
      infDist (e x) K' ≤ δ' → ∀ y ∈ B, y ∈ e.source ∧ infDist (e y) K' < δ := by
    intro δ hδ
    obtain ⟨U, hU, hKU, -, hUB⟩ := exists_isOpen_of_null hK hcpt hdisj hnull
      (e.isOpen_inter_preimage isOpen_thickening)
      (fun x hx => ⟨hKe hx, self_subset_thickening hδ _ (mem_image_of_mem e hx)⟩)
    obtain ⟨δ', hδ', hδU⟩ := hK'c.exists_thickening_subset_open
      (e.isOpen_inter_preimage_symm hU) (by
        rintro - ⟨x, hx, rfl⟩
        exact ⟨e.map_source (hKe hx), by simpa [e.left_inv (hKe hx)] using hKU hx⟩)
    refine ⟨min (δ' / 2) (δ / 2), by positivity, (min_le_right _ _).trans_lt (by linarith), ?_⟩
    intro B hB hBK x hxB hxs hx y hy
    have hxU := (hδU (hmem ((hx.trans (min_le_left _ _)).trans_lt (by linarith)))).2
    rw [mem_preimage, e.left_inv hxs] at hxU
    obtain ⟨hys, hyd⟩ := hUB B hB hBK ⟨x, hxB, hxU⟩ hy
    obtain ⟨z, hz, hzy⟩ := mem_thickening_iff.1 hyd
    exact ⟨hys, (infDist_le_dist_of_mem hz).trans_lt hzy⟩
  choose! next hnext0 hnextlt hnext using step
  obtain ⟨b, hb0, hb⟩ : ∃ b > 0, ∀ B ∈ D, B ≠ K → ∀ x ∈ B, x ∈ e.source →
      infDist (e x) K' ≤ b → diam B < σ := by
    set bad := {B ∈ D | σ / 2 < diam B ∧ B ≠ K}
    have hfin : bad.Finite := (hnull _ (half_pos hσ)).subset fun B hB => ⟨hB.1, hB.2.1⟩
    obtain ⟨b, hb, hbU⟩ := hK'c.exists_thickening_subset_open
      (e.isOpen_inter_preimage_symm
        (hfin.isClosed_biUnion fun B hB => (hcpt B hB.1).isClosed).isOpen_compl) (by
        rintro - ⟨x, hx, rfl⟩
        refine ⟨e.map_source (hKe hx), ?_⟩
        simp only [mem_preimage, e.left_inv (hKe hx), mem_compl_iff, mem_iUnion, exists_prop,
          not_exists, not_and]
        exact fun B hB hxB => (hdisj B hB.1 hB.2.2).notMem_of_mem_left hxB hx)
    refine ⟨b / 2, half_pos hb, fun B hB hBK x hxB hxs hx => lt_of_not_ge fun hle => ?_⟩
    have h := (hbU (hmem (hx.trans_lt (half_lt_self hb)))).2
    rw [mem_preimage, e.left_inv hxs] at h
    exact h (mem_biUnion (⟨hB, by linarith, hBK⟩ : B ∈ bad) hxB)
  set d : ℕ → ℝ := fun n => next^[n] (min (next a) b) with hd
  have hdpos : ∀ n, 0 < d n := by
    intro n
    induction n with
    | zero => exact lt_min (hnext0 a ha0) hb0
    | succ n ih => simpa only [hd, Function.iterate_succ_apply'] using hnext0 _ ih
  have hdsucc : ∀ n, d (n + 1) = next (d n) := fun n => Function.iterate_succ_apply' next n _
  have hdlt : ∀ n, d (n + 1) < d n := fun n => by rw [hdsucc]; exact hnextlt _ (hdpos n)
  have hanti : Antitone d := antitone_nat_of_succ_le fun n => (hdlt n).le
  have hd0a : d 0 < a := (min_le_left _ _).trans_lt (hnextlt a ha0)
  -- the profile
  set q : ℕ → ℝ → ℝ := fun i s => max 0 (min 1 ((s - d (i + 1)) / (d i - d (i + 1)))) with hq
  have hqm : ∀ i, Monotone (q i) := by
    intro i s t hst
    have := hdlt i
    exact max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right (by linarith)
      (by linarith)))
  have hq01 : ∀ i s, q i s ∈ Icc (0 : ℝ) 1 := fun i s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hqlow : ∀ i s, s ≤ d (i + 1) → q i s = 0 := by
    intro i s hs
    have := hdlt i
    exact max_eq_left ((min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
  have hqhigh : ∀ i s, d i ≤ s → q i s = 1 := by
    intro i s hs
    have := hdlt i
    have h1 : (1 : ℝ) ≤ (s - d (i + 1)) / (d i - d (i + 1)) := by
      rw [one_le_div (by linarith)]
      linarith
    exact (congrArg (max 0) (min_eq_left h1)).trans (max_eq_right zero_le_one)
  set φ : ℝ → ℝ := fun s => η + (1 - η) * ((∑ i ∈ Finset.range k, q i s) / k) with hφ
  have hφc : Continuous φ := by fun_prop
  have hφm : Monotone φ := fun s t hst => add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => hqm i hst) hk0.le) (by linarith))
  have hφ0 : φ 0 = η := by
    simp [hφ, Finset.sum_eq_zero fun i (_ : i ∈ Finset.range k) => hqlow i 0 (hdpos _).le]
  have hφ1 : ∀ s, d 0 ≤ s → φ s = 1 := by
    intro s hs
    simp [hφ, Finset.sum_congr rfl fun i (_ : i ∈ Finset.range k) =>
      hqhigh i s ((hanti i.zero_le).trans hs), hk0.ne']
  have hφle : ∀ s, φ s ≤ 1 := fun s => (hφm (le_max_left s (d 0))).trans_eq
    (hφ1 _ (le_max_right _ _))
  have hφge : ∀ s, 0 ≤ s → η ≤ φ s := fun s hs => hφ0.symm.le.trans (hφm hs)
  obtain ⟨h, hh⟩ := exists_radial_homeomorph hstar hK'ne hφc hφm (hφ0.symm ▸ hη0)
  have hfix : ∀ z, d 0 ≤ infDist z K' → h z = z := fun z hz => by
    rw [hh, hφ1 _ hz, one_smul, add_sub_cancel]
  obtain ⟨H, hHs, hHfix⟩ := exists_homeomorph_extend e h hCc hCt fun z hz =>
    hfix z (hd0a.le.trans (not_le.1 hz).le)
  have hhC : ∀ z ∈ C, h z ∈ C := fun z hz => apply_mem_of_fixed_outside h
    (fun w hw => hfix w (hd0a.le.trans (not_le.1 hw).le)) hz
  refine ⟨H, S, hSc, hSV, hHfix, ?_, fun B hB hBK => ?_⟩
  · refine diam_le_of_forall_dist_le hε.le ?_
    rintro - ⟨x, hx, rfl⟩ - ⟨y, hy, rfl⟩
    have hx' : infDist (e x) K' = 0 := infDist_zero_of_mem (mem_image_of_mem e hx)
    have hy' : infDist (e y) K' = 0 := infDist_zero_of_mem (mem_image_of_mem e hy)
    have hxC : e x ∈ C := hx'.le.trans ha0.le
    have hyC : e y ∈ C := hy'.le.trans ha0.le
    rw [hHs x (hKe hx), hHs y (hKe hy)]
    refine (hωC _ (hhC _ hxC) _ (hhC _ hyC) ?_).le
    rw [hh, hh, hx', hy', hφ0, dist_add_left, dist_smul₀, Real.norm_of_nonneg hη0.le,
      dist_sub_right]
    have h2 : dist (e x) (e y) ≤ 2 * R := by
      have h3 := mem_closedBall.1 (hCR hxC)
      have h4 := mem_closedBall.1 (hCR hyC)
      have h5 := dist_triangle_right (e x) (e y) c
      linarith
    calc η * dist (e x) (e y) ≤ ω / (8 * R) * (2 * R) :=
          mul_le_mul (min_le_right _ _) h2 dist_nonneg (by positivity)
      _ = ω / 4 := by field_simp; ring
      _ < ω := by linarith
  by_cases hmeet : ∃ x ∈ B, x ∈ e.source ∧ infDist (e x) K' ≤ d 0
  swap
  · refine Or.inl fun x hx => ?_
    push Not at hmeet
    by_cases hxs : x ∈ e.source
    · rw [hHs x hxs, hfix _ (hmeet x hx hxs).le, e.left_inv hxs]
    · exact hHfix x fun hxS => hxs (hSs hxS)
  refine Or.inr (diam_le_of_forall_dist_le hε.le ?_)
  obtain ⟨x₀, hx₀, hx₀s, hx₀d⟩ := hmeet
  have hall := hnext a ha0 B hB hBK x₀ hx₀ hx₀s (hx₀d.trans (min_le_left _ _))
  have hdiam := hb B hB hBK x₀ hx₀ hx₀s (hx₀d.trans (min_le_right _ _))
  -- two points of the member differ in at most two shells
  have hshell : ∀ x ∈ B, ∀ y ∈ B, infDist (e x) K' ≤ infDist (e y) K' →
      φ (infDist (e y) K') - φ (infDist (e x) K') ≤ 2 / k := by
    intro x hx y hy hst
    set s := infDist (e x) K'
    set t := infDist (e y) K'
    set A := (Finset.range k).filter fun i => q i t ≠ q i s with hA
    have hAi : ∀ i ∈ A, s < d i ∧ d (i + 1) < t := by
      intro i hi
      obtain ⟨-, hne'⟩ := Finset.mem_filter.1 hi
      constructor <;> by_contra! hle
      · exact hne' ((hqhigh i t (hle.trans hst)).trans (hqhigh i s hle).symm)
      · exact hne' ((hqlow i t hle).trans (hqlow i s (hst.trans hle)).symm)
    have hA2 : ∀ i ∈ A, ∀ l ∈ A, i + 2 ≤ l → False := by
      intro i hi l hl hil
      have h1 : s ≤ next (d (i + 1)) :=
        ((hAi l hl).1.le.trans (hanti hil)).trans_eq (hdsucc _)
      exact ((hnext _ (hdpos _) B hB hBK x hx (hall x hx).1 h1 y hy).2.trans (hAi i hi).2).false
    have hcard : A.card ≤ 2 := by
      rcases A.eq_empty_or_nonempty with h0 | hne'
      · simp [h0]
      · refine (Finset.card_le_card (t := {A.min' hne', A.min' hne' + 1}) fun i hi => ?_).trans
          Finset.card_le_two
        have hmin := A.min'_le i hi
        have := hA2 _ (A.min'_mem hne') i hi
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases lt_or_ge i (A.min' hne' + 2) with hlt | hge
        · omega
        · exact (this hge).elim
    have hsum : (∑ i ∈ Finset.range k, (q i t - q i s)) ≤ 2 := by
      rw [← Finset.sum_filter_ne_zero]
      have hfil : ((Finset.range k).filter fun i => q i t - q i s ≠ 0) = A := by
        simp only [hA, sub_ne_zero]
      rw [hfil]
      calc ∑ i ∈ A, (q i t - q i s) ≤ ∑ _i ∈ A, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => by linarith [(hq01 i t).2, (hq01 i s).1]
        _ = A.card := by simp
        _ ≤ 2 := by exact_mod_cast hcard
    calc φ t - φ s = (1 - η) * ((∑ i ∈ Finset.range k, (q i t - q i s)) / k) := by
          simp only [hφ, Finset.sum_sub_distrib]; ring
      _ ≤ 1 * ((∑ i ∈ Finset.range k, (q i t - q i s)) / k) := by
          refine mul_le_mul_of_nonneg_right (by linarith) (div_nonneg ?_ hk0.le)
          exact Finset.sum_nonneg fun i _ => sub_nonneg.2 (hqm i hst)
      _ ≤ 2 / k := by rw [one_mul]; exact div_le_div_of_nonneg_right hsum hk0.le
  rintro - ⟨x, hx, rfl⟩ - ⟨y, hy, rfl⟩
  obtain ⟨hxs, hxd⟩ := hall x hx
  obtain ⟨hys, hyd⟩ := hall y hy
  rw [hHs x hxs, hHs y hys]
  refine (hωC _ (hhC _ hxd.le) _ (hhC _ hyd.le) ?_).le
  have hxy : dist (e x) (e y) < ω / 2 :=
    hσS x ⟨e x, hxd.le, e.left_inv hxs⟩ y ⟨e y, hyd.le, e.left_inv hys⟩
      ((dist_le_diam_of_mem (hcpt B hB).isBounded hx hy).trans_lt hdiam)
  have hyR : ‖e y - c‖ ≤ R := by simpa [dist_eq_norm] using hCR hyd.le
  have hφxy : |φ (infDist (e x) K') - φ (infDist (e y) K')| ≤ 2 / k := by
    rcases le_total (infDist (e x) K') (infDist (e y) K') with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.2 (hφm hle)), neg_sub]
      exact hshell x hx y hy hle
    · rw [abs_of_nonneg (sub_nonneg.2 (hφm hle))]
      exact hshell y hy x hx hle
  have h2R : 2 / (k : ℝ) * R < ω / 2 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hk0]
    rw [div_lt_iff₀ hω] at hk
    linarith
  calc dist (h (e x)) (h (e y))
      = ‖φ (infDist (e x) K') • (e x - e y) +
          (φ (infDist (e x) K') - φ (infDist (e y) K')) • (e y - c)‖ := by
        rw [hh, hh, dist_eq_norm]; congr 1; module
    _ ≤ 1 * dist (e x) (e y) + 2 / k * R := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_of_nonneg (hη0.le.trans (hφge _ infDist_nonneg)),
            ← dist_eq_norm]
          exact mul_le_mul_of_nonneg_right (hφle _) dist_nonneg
        · rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul hφxy hyR (norm_nonneg _) (by positivity)
    _ < ω := by linarith

/-- If the nondegenerate fibres of a continuous map of a compact metric space form a null family
and each is star-convex in some chart, then the map meets Bing's condition for shrinking. -/
theorem exists_homeomorph_shrink_of_null_starlike {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] {f : X → Y} (hf : Continuous f)
    (hnull : ∀ δ > 0, {y : Y | δ < diam (f ⁻¹' {y})}.Finite)
    (hstar : ∀ y, (f ⁻¹' {y}).Nontrivial → ∃ (e : OpenPartialHomeomorph X E) (c : E),
      f ⁻¹' {y} ⊆ e.source ∧ StarConvex ℝ c (e '' (f ⁻¹' {y})))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : X ≃ₜ X, (∀ x, dist (f (h x)) (f x) < ε) ∧ ∀ y, diam (h '' (f ⁻¹' {y})) < ε := by
  classical
  set P : Y → Set X := fun y => f ⁻¹' {y} with hP
  have hPc : ∀ y, IsCompact (P y) := fun y => (isClosed_singleton.preimage hf).isCompact
  have hPd : ∀ y z, y ≠ z → Disjoint (P y) (P z) := fun y z hyz =>
    disjoint_left.2 fun x h1 h2 => hyz ((mem_singleton_iff.1 h1).symm.trans h2)
  set D := range P
  have hDc : ∀ B ∈ D, IsCompact B := forall_mem_range.2 hPc
  have hDd : ∀ y, ∀ B ∈ D, B ≠ P y → Disjoint B (P y) := by
    rintro y - ⟨z, rfl⟩ hz
    exact hPd z y fun hzy => hz (hzy ▸ rfl)
  have hDn : ∀ δ > 0, {B ∈ D | δ < diam B}.Finite := fun δ hδ =>
    ((hnull δ hδ).image P).subset (by rintro - ⟨⟨z, rfl⟩, hz⟩; exact ⟨z, hz, rfl⟩)
  set ε' := ε / 2 with hε'
  have hε'0 : 0 < ε' := half_pos hε
  set big := {y : Y | ε' < diam (P y)} with hbig
  suffices h : ∀ T : Finset Y, ↑T ⊆ big → ∃ (H : X ≃ₜ X) (S : Set X), IsCompact S ∧
      (∀ x, x ∉ S → H x = x) ∧ (∀ x, dist (f (H x)) (f x) < ε) ∧
      (∀ y ∈ big, y ∉ T → Disjoint (P y) S) ∧
      (∀ y, (∀ x ∈ P y, H x = x) ∨ diam (H '' P y) ≤ ε') ∧
      ∀ y ∈ T, diam (H '' P y) ≤ ε' by
    obtain ⟨H, -, -, -, hclose, -, hor, hT⟩ := h (hnull ε' hε'0).toFinset (by simp [hbig, hP])
    refine ⟨H, hclose, fun y => lt_of_le_of_lt (?_ : _ ≤ ε') (half_lt_self hε)⟩
    by_cases hy : y ∈ big
    · exact hT y ((hnull ε' hε'0).mem_toFinset.2 hy)
    · rcases hor y with hfixed | hsmall
      · rw [show H '' f ⁻¹' {y} = P y from (EqOn.image_eq hfixed).trans (image_id _)]
        exact le_of_not_gt hy
      · exact hsmall
  intro T
  induction T using Finset.induction with
  | empty =>
    exact fun _ => ⟨Homeomorph.refl X, ∅, isCompact_empty, fun _ _ => rfl,
      fun x => by simpa using hε, fun y _ _ => disjoint_empty _, fun y => Or.inl fun _ _ => rfl,
      by simp⟩
  | @insert y T hyT ih =>
    intro hsub
    rw [Finset.coe_insert, insert_subset_iff] at hsub
    obtain ⟨H, S, hSc, hHS, hclose, hSbig, hor, hT⟩ := ih hsub.2
    have hKS : P y ⊆ Sᶜ := fun x hx hxS => (hSbig y hsub.1 hyT).notMem_of_mem_left hx hxS
    obtain ⟨U, hU, hKU, hUS, hUB⟩ :=
      exists_isOpen_of_null (hPc y) hDc (hDd y) hDn hSc.isClosed.isOpen_compl hKS
    set others := ⋃ z ∈ big \ {y}, P z with hothers
    have hoth : IsClosed others :=
      (hnull ε' hε'0).sdiff.isClosed_biUnion fun z _ => (hPc z).isClosed
    have hnt : (P y).Nontrivial := by
      by_contra hsg
      exact (hε'0.trans hsub.1).ne' (diam_subsingleton (not_nontrivial_iff.1 hsg))
    obtain ⟨e, c, hes, hec⟩ := hstar y hnt
    obtain ⟨H₁, S₁, hS₁c, hS₁V, hH₁S, hK₁, hB₁⟩ := exists_homeomorph_squeeze (hPc y) hnt.nonempty
      e hes hec hDc (hDd y) hDn
      ((hU.inter (isOpen_ball.preimage hf)).inter hoth.isOpen_compl)
      (V := U ∩ f ⁻¹' ball y ε' ∩ othersᶜ) (fun x hx => by
        refine ⟨⟨hKU hx, ?_⟩, ?_⟩
        · rw [mem_preimage, mem_singleton_iff.1 hx]
          exact mem_ball_self hε'0
        · simp only [hothers, mem_compl_iff, mem_iUnion, exists_prop, not_exists, not_and]
          exact fun z hz hxz => (hPd z y fun h => hz.2 (mem_singleton_iff.2 h)).notMem_of_mem_left
            hxz hx) hε'0
    have hS₁S : ∀ x ∈ S₁, H x = x := fun x hx => hHS x (hUS (hS₁V hx).1.1)
    have hH₁in : ∀ x ∈ S₁, H₁ x ∈ S₁ := fun x hx => apply_mem_of_fixed_outside H₁ hH₁S hx
    -- on a member met by the new support the old homeomorphism does nothing
    have hcomp : ∀ z, z = y ∨ (P z ∩ S₁).Nonempty → (H ∘ H₁) '' P z = H₁ '' P z := by
      intro z hz
      refine EqOn.image_eq fun x hx => ?_
      by_cases hx₁ : x ∈ S₁
      · exact hS₁S _ (hH₁in x hx₁)
      · change H (H₁ x) = H₁ x
        rw [hH₁S x hx₁]
        refine hHS x ?_
        by_cases hzy : P z = P y
        · exact hKS (hzy ▸ hx)
        rcases hz with rfl | ⟨w, hw, hw₁⟩
        · exact absurd rfl hzy
        · exact hUB (P z) ⟨z, rfl⟩ hzy ⟨w, hw, (hS₁V hw₁).1.1⟩ hx
    have hKy : diam ((H ∘ H₁) '' P y) ≤ ε' := by rw [hcomp y (Or.inl rfl)]; exact hK₁
    have hcoe : (⇑(H₁.trans H) : X → X) = H ∘ H₁ := rfl
    refine ⟨H₁.trans H, S ∪ S₁, hSc.union hS₁c, fun x hx => ?_, fun x => ?_, fun z hz hzT => ?_,
      fun z => ?_, fun z hz => ?_⟩
    · simp only [mem_union, not_or] at hx
      simp [hH₁S x hx.2, hHS x hx.1]
    · by_cases hx₁ : x ∈ S₁
      · have h1 := mem_ball.1 (hS₁V hx₁).1.2
        have h2 := mem_ball.1 (hS₁V (hH₁in x hx₁)).1.2
        have h3 := dist_triangle_right (f (H₁ x)) (f x) y
        simp only [Homeomorph.trans_apply, hS₁S _ (hH₁in x hx₁)]
        linarith
      · simpa [hH₁S x hx₁] using hclose x
    · rw [Finset.mem_insert, not_or] at hzT
      exact disjoint_union_right.2 ⟨hSbig z hz hzT.2, disjoint_left.2 fun x hx hx₁ =>
        (hS₁V hx₁).2 (mem_biUnion (⟨hz, hzT.1⟩ : z ∈ big \ {y}) hx)⟩
    · by_cases hmeet : (P z ∩ S₁).Nonempty
      · by_cases hzy : P z = P y
        · exact Or.inr (by rw [hcoe, hzy]; exact hKy)
        rcases hB₁ (P z) ⟨z, rfl⟩ hzy with hfixed | hsmall
        · exact (hor z).imp (fun h x hx => by simp [hfixed x hx, h x hx])
            fun h => by
              rwa [hcoe, image_comp, (EqOn.image_eq hfixed).trans (image_id _)]
        · exact Or.inr (by rw [hcoe, hcomp z (Or.inr hmeet)]; exact hsmall)
      · have hfixed : EqOn H₁ id (P z) := fun x hx =>
          hH₁S x fun hx₁ => hmeet ⟨x, hx, hx₁⟩
        exact (hor z).imp (fun h x hx => by simp [hfixed hx, h x hx]) fun h => by
          rwa [hcoe, image_comp, (EqOn.image_eq hfixed).trans (image_id _)]
    · rcases Finset.mem_insert.1 hz with rfl | hzT
      · rw [hcoe]; exact hKy
      · have hfixed : EqOn H₁ id (P z) := fun x hx => hH₁S x fun hx₁ =>
          (hS₁V hx₁).2 (mem_biUnion (⟨hsub.2 hzT, fun h => hyT (mem_singleton_iff.1 h ▸ hzT)⟩ :
            z ∈ big \ {y}) hx)
        rw [hcoe, image_comp, (EqOn.image_eq hfixed).trans (image_id _)]
        exact hT z hzT

end TopologicalFour
