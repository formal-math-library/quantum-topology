/-
The manifold cut along a compact surface does not depend on the product neighbourhood.
-/
import Canon.Lemmas.Manifold3.LevelTorus
import Canon.Lemmas.NormalSurfaces.CutAlongCollar
import Canon.Manifold3.CutAlong
import Canon.Other.Proofs.Lemmas.Topology.CollarUniqueness
import Canon.Other.Proofs.Lemmas.Topology.Shrinking

/-!
# Uniqueness of cutting along a compact surface

Two open product neighbourhoods of a compact surface agree near it after their sides are matched
and an ambient isotopy with compact support, and bands of a product neighbourhood are carried onto
each other by stretching the line.  So any two manifolds cut along the surface differ by a
homeomorphism of the ambient space.

## Main results

* `NormalSurfaces.Haken.Hierarchy.exists_homeomorph_image_eq_of_isCutAlong`
* `NormalSurfaces.Haken.Hierarchy.nonempty_homeomorph_of_isCutAlong`
-/

open Set Function Topology Manifold3

namespace NormalSurfaces.Haken.Hierarchy

variable {C M : Type*} [TopologicalSpace C] [TopologicalSpace M] [T2Space M] [CompactSpace C]
  [T2Space C]

/-- A compactly supported stretch of the line carries `(-a, a)` onto `(-1, 1)`. -/
private theorem exists_stretch {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    ∃ ψ : ℝ ≃ₜ ℝ, ψ 0 = 0 ∧ (∀ t, t ∉ Icc (-2 : ℝ) 2 → ψ t = t) ∧
      ψ '' Ioo (-a) a = Ioo (-1) 1 := by
  have h2 : 0 < 2 - a := by linarith
  let f : ℝ → ℝ := fun t =>
    max (min (t / a) (max (1 + (t - a) / (2 - a)) t)) (min (-1 + (t + a) / (2 - a)) t)
  have hmono : StrictMono f := fun s t hst => by
    refine max_lt_max (min_lt_min ?_ (max_lt_max ?_ hst)) (min_lt_min ?_ hst) <;> gcongr
  have hid : ∀ t, t ∉ Icc (-2 : ℝ) 2 → f t = t := fun t ht => by
    simp only [f]
    rcases not_and_or.1 ht with h | h <;> rw [not_le] at h
    · have h3 : t / a ≤ t := by rw [div_le_iff₀ ha]; nlinarith
      have h4 : t ≤ -1 + (t + a) / (2 - a) := by
        rw [← sub_le_iff_le_add', le_div_iff₀ h2]; nlinarith
      rw [min_eq_right h4, max_eq_right ((min_le_left _ _).trans h3)]
    · have h3 : t ≤ t / a := by rw [le_div_iff₀ ha]; nlinarith
      have h4 : 1 + (t - a) / (2 - a) ≤ t := by
        rw [← le_sub_iff_add_le', div_le_iff₀ h2]; nlinarith
      rw [max_eq_right h4, min_eq_right h3, max_eq_left (min_le_right _ _)]
  have hc : Continuous f := by fun_prop
  have hsurj : Surjective f := hc.surjective
    (Filter.tendsto_id.congr' ((Filter.eventually_gt_atTop (2 : ℝ)).mono
      fun t ht => (hid t fun h => ht.not_ge h.2).symm))
    (Filter.tendsto_id.congr' ((Filter.eventually_lt_atBot (-2 : ℝ)).mono
      fun t ht => (hid t fun h => ht.not_ge h.1).symm))
  let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective f hmono hsurj
  have h1 : f a = 1 := by
    simp only [f, sub_self, zero_div, add_zero, div_self ha.ne', max_eq_left ha'.le, min_self]
    exact max_eq_left ((min_le_right _ _).trans ha'.le)
  have h1' : f (-a) = -1 := by
    simp only [f, neg_add_cancel, zero_div, add_zero, neg_div_self ha.ne']
    rw [min_eq_left (show (-1 : ℝ) ≤ -a by linarith)]
    exact max_eq_right (min_le_left _ _)
  refine ⟨e.toHomeomorph, ?_, hid, ?_⟩
  · show f 0 = 0
    simp only [f, zero_div, zero_sub, zero_add]
    have h3 : a / (2 - a) ≤ 1 := by rw [div_le_one h2]; linarith
    rw [min_eq_left (le_max_right _ _), max_eq_left (min_le_right _ _)]
  · show e '' Ioo (-a) a = _
    rw [OrderIso.image_Ioo, show e (-a) = -1 from h1', show e a = 1 from h1]

omit [T2Space C] in
/-- A narrow band of a product neighbourhood is carried onto the standard one. -/
private theorem exists_homeomorph_wide {c : C × ℝ → M} (hc : IsOpenEmbedding c) {a : ℝ}
    (ha : 0 < a) (ha' : a < 1) :
    ∃ e : M ≃ₜ M, (∀ x, e (c (x, 0)) = c (x, 0)) ∧
      e '' (c '' {p | p.2 ∈ Ioo (-a) a}) = c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} := by
  obtain ⟨ψ, h0, hid, him⟩ := exists_stretch ha ha'
  obtain ⟨e, he, -⟩ := Canon.exists_homeomorph_extend hc ((Homeomorph.refl C).prodCongr ψ)
    ((isCompact_univ (X := C)).prod (isCompact_Icc (a := (-2 : ℝ)) (b := 2)))
    fun p hp => Prod.ext rfl (hid p.2 fun h => hp ⟨mem_univ _, h⟩)
  refine ⟨e, fun x => (he _).trans (congrArg c (Prod.ext rfl h0)), ?_⟩
  have hs : ∀ A : Set ℝ, ({p | p.2 ∈ A} : Set (C × ℝ)) = univ ×ˢ A := fun A => by
    ext p
    simp
  rw [image_image, funext he, ← image_image c, hs, hs]
  show c '' (Prod.map id ψ '' _) = _
  rw [prodMap_image_prod, image_id, him]

omit [T2Space M] [T2Space C] in
/-- The transition between two product neighbourhoods with the same middle, squeezed into the
first one: it fixes the middle and leaves the middle only off it. -/
private theorem exists_transition {c c' : C × ℝ → M} (hc : IsOpenEmbedding c)
    (hc' : IsOpenEmbedding c') (h0 : ∀ x, c' (x, 0) = c (x, 0)) :
    ∃ (φ : ℝ → ℝ) (w : C × ℝ → C × ℝ), IsOpenEmbedding φ ∧ StrictMono φ ∧ φ 0 = 0 ∧
      (∀ t, |φ t| < 1) ∧ (∀ t, φ (-t) = -φ t) ∧ IsOpenEmbedding w ∧
      (∀ p, c (w p) = c' (p.1, φ p.2)) ∧ (∀ x, w (x, 0) = (x, 0)) ∧
      ∀ x (t : ℝ), t ≠ 0 → (w (x, t)).2 ≠ 0 := by
  obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton (x := (0 : ℝ))) (hc.isOpen_range.preimage hc'.continuous)
    fun p hp => ⟨(p.1, 0), by rw [← h0, ← show p = (p.1, 0) from Prod.ext rfl hp.2]⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hv 0 (hv0 rfl)
  set ε := min δ 1 with hε
  have hε0 : 0 < ε := lt_min hδ one_pos
  let φ : ℝ → ℝ := fun t => ε / 2 * Real.arctan t
  have hφlt : ∀ t, |φ t| < ε := fun t => by
    have h1 := Real.neg_pi_div_two_lt_arctan t
    have h2 := Real.arctan_lt_pi_div_two t
    have h3 := Real.pi_lt_four
    rw [abs_lt]
    constructor <;> simp only [φ] <;> nlinarith
  have hφm : StrictMono φ := Real.arctan_strictMono.const_mul (half_pos hε0)
  have hφe : IsOpenEmbedding φ :=
    (Homeomorph.mulLeft₀ (ε / 2) (half_pos hε0).ne').isOpenEmbedding.comp
      TorusSlice.isOpenEmbedding_arctan
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hin : ∀ p : C × ℝ, ∃ q, c q = c' (p.1, φ p.2) := fun p =>
    huv (a := (p.1, φ p.2)) ⟨hu (mem_univ _), hball (by
      rw [mem_ball_zero_iff, Real.norm_eq_abs]
      exact (hφlt _).trans_le (min_le_left _ _))⟩
  choose w hw using hin
  have hwo : IsOpenEmbedding w := by
    refine .of_comp hc (f := w) ?_
    rw [show c ∘ w = c' ∘ Prod.map id φ from funext hw]
    exact hc'.comp (IsOpenEmbedding.id.prodMap hφe)
  have hw0 : ∀ x, w (x, 0) = (x, 0) := fun x => hc.injective (by rw [hw, hφ0, h0])
  have hne : ∀ (x : C) (t : ℝ), t ≠ 0 → (w (x, t)).2 ≠ 0 := fun x t ht h => by
    have h1 := hw (x, t)
    rw [show w (x, t) = ((w (x, t)).1, (0 : ℝ)) from Prod.ext rfl h, ← h0] at h1
    exact ht (hφm.injective ((congrArg Prod.snd (hc'.injective h1)).symm.trans hφ0.symm))
  exact ⟨φ, w, hφe, hφm, hφ0, fun t => (hφlt t).trans_le (min_le_right _ _),
    fun t => by simp [φ, Real.arctan_neg], hwo, hw, hw0, hne⟩

omit [CompactSpace C] [T2Space C] in
/-- The side to which a half line goes is constant on it. -/
private theorem pos_of_mul_pos_of_pos {w : C × ℝ → C × ℝ} (hwo : IsOpenEmbedding w)
    (hne : ∀ x (t : ℝ), t ≠ 0 → (w (x, t)).2 ≠ 0) {x : C} {s t : ℝ} (hst : 0 < s * t)
    (hs : 0 < (w (x, s)).2) : 0 < (w (x, t)).2 := by
  by_contra h
  obtain ⟨r, hr, hr0⟩ := (isPreconnected_uIcc (a := s) (b := t)).intermediate_value
    right_mem_uIcc left_mem_uIcc (f := fun r => (w (x, r)).2)
    (continuous_snd.comp (hwo.continuous.comp (by fun_prop))).continuousOn
    (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 h, hs.le⟩)
  refine hne x r ?_ hr0
  rintro rfl
  rcases mem_uIcc.1 hr with h' | h' <;> nlinarith

omit [CompactSpace C] [T2Space C] in
/-- The two half lines at a point go to different sides. -/
private theorem pos_one_iff_not_pos_neg_one {w : C × ℝ → C × ℝ} (hwo : IsOpenEmbedding w)
    (hw0 : ∀ x, w (x, 0) = (x, 0)) (hne : ∀ x (t : ℝ), t ≠ 0 → (w (x, t)).2 ≠ 0) (x : C) :
    0 < (w (x, 1)).2 ↔ ¬ 0 < (w (x, -1)).2 := by
  have hsign : ∀ x (s t : ℝ), 0 < s * t → 0 < (w (x, s)).2 → 0 < (w (x, t)).2 :=
    fun _ _ _ => pos_of_mul_pos_of_pos hwo hne
  by_contra hcon
  have hiff : 0 < (w (x, 1)).2 ↔ 0 < (w (x, -1)).2 := by tauto
  have hf : ∀ t : ℝ, Continuous fun y : C => (w (y, t)).2 := fun t =>
    continuous_snd.comp (hwo.continuous.comp (by fun_prop))
  obtain ⟨V, hVo, hxV, hV⟩ : ∃ V : Set C, IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V, ∀ t : ℝ, t ≠ 0 →
      (0 < (w (y, t)).2 ↔ 0 < (w (x, 1)).2) := by
    have key : ∀ t : ℝ, t ≠ 0 → ∀ᶠ y in 𝓝 x,
        (0 < (w (y, t)).2 ↔ 0 < (w (x, t)).2) := fun t ht => by
      rcases (hne x t ht).lt_or_gt with h | h
      · filter_upwards [(hf t).continuousAt.eventually (eventually_lt_nhds h)] with y hy
        exact iff_of_false hy.not_gt h.not_gt
      · filter_upwards [(hf t).continuousAt.eventually (eventually_gt_nhds h)] with y hy
        exact iff_of_true hy h
    obtain ⟨V, hV, hVo, hxV⟩ :=
      eventually_nhds_iff.1 ((key 1 one_ne_zero).and (key (-1) (by norm_num)))
    refine ⟨V, hVo, hxV, fun y hy t ht => ?_⟩
    obtain ⟨h1, h2⟩ := hV y hy
    rcases ht.lt_or_gt with h | h
    · rw [hiff, ← h2]
      exact ⟨fun h' => hsign y t (-1) (by nlinarith) h',
        fun h' => hsign y (-1) t (by nlinarith) h'⟩
    · rw [← h1]
      exact ⟨fun h' => hsign y t 1 (by linarith) h', fun h' => hsign y 1 t (by linarith) h'⟩
  have hnhds : w '' (V ×ˢ univ) ∈ 𝓝 ((x, 0) : C × ℝ) :=
    (hwo.isOpenMap _ (hVo.prod isOpen_univ)).mem_nhds ⟨(x, 0), ⟨hxV, mem_univ _⟩, hw0 x⟩
  have hs : Filter.Tendsto (fun s : ℝ => ((x, s) : C × ℝ)) (𝓝 0) (𝓝 (x, 0)) :=
    Continuous.tendsto (by fun_prop) 0
  obtain ⟨δ', hδ', hsub⟩ := Metric.mem_nhds_iff.1 (hs hnhds)
  obtain ⟨s, hs0, hsd, hss⟩ : ∃ s : ℝ, s ≠ 0 ∧ |s| < δ' ∧
      ¬ (0 < s ↔ 0 < (w (x, 1)).2) := by
    have h2 : |δ' / 2| < δ' := by rw [abs_of_pos (half_pos hδ')]; linarith
    by_cases h : 0 < (w (x, 1)).2
    · exact ⟨-(δ' / 2), by linarith, by rwa [abs_neg],
        fun h' => (h'.2 h).not_ge (by linarith)⟩
    · exact ⟨δ' / 2, by linarith, h2, fun h' => h (h'.1 (half_pos hδ'))⟩
  obtain ⟨⟨y, t⟩, hy, hyt⟩ := hsub (mem_ball_zero_iff.2 (by rwa [Real.norm_eq_abs]))
  rcases eq_or_ne t 0 with rfl | ht
  · rw [hw0] at hyt
    exact hs0 (congrArg Prod.snd hyt).symm
  · refine hss ?_
    have := hV y hy.1 t ht
    rwa [hyt] at this

omit [CompactSpace C] [T2Space C] in
/-- A continuous sign after which the transition keeps the sides. -/
private theorem exists_sideSign {w : C × ℝ → C × ℝ} (hwo : IsOpenEmbedding w)
    (hw0 : ∀ x, w (x, 0) = (x, 0)) (hne : ∀ x (t : ℝ), t ≠ 0 → (w (x, t)).2 ≠ 0) :
    ∃ σ : C → ℝ, Continuous σ ∧ (∀ x, σ x * σ x = 1) ∧ (∀ x (t : ℝ), |σ x * t| = |t|) ∧
      ∀ x (t : ℝ), t ≠ 0 → (0 < (w (x, σ x * t)).2 ↔ 0 < t) := by
  classical
  have hsign : ∀ x (s t : ℝ), 0 < s * t → 0 < (w (x, s)).2 → 0 < (w (x, t)).2 :=
    fun _ _ _ => pos_of_mul_pos_of_pos hwo hne
  have hopp := pos_one_iff_not_pos_neg_one hwo hw0 hne
  set A : Set C := {x | 0 < (w (x, 1)).2}
  have hA : IsClopen A := by
    have hf : Continuous fun x : C => (w (x, 1)).2 :=
      continuous_snd.comp (hwo.continuous.comp (by fun_prop))
    refine ⟨?_, isOpen_lt continuous_const hf⟩
    have : A = {x | 0 ≤ (w (x, 1)).2} := by
      ext x
      show 0 < (w (x, 1)).2 ↔ 0 ≤ (w (x, 1)).2
      exact ⟨le_of_lt, fun h => h.lt_of_ne' (hne x 1 one_ne_zero)⟩
    exact this ▸ isClosed_le continuous_const hf
  let σ : C → ℝ := fun x => if x ∈ A then 1 else -1
  have hσ : Continuous σ := continuous_if (fun x hx => by
      rw [show {x | x ∈ A} = A from rfl, hA.frontier_eq] at hx
      exact hx.elim) continuousOn_const continuousOn_const
  have hkeep : ∀ x (t : ℝ), t ≠ 0 → (0 < (w (x, σ x * t)).2 ↔ 0 < t) := fun x t ht => by
    have hpm : ∀ {s : ℝ}, 0 < s → (0 < (w (x, s)).2 ↔ x ∈ A) := fun {s} hs =>
      ⟨fun h => hsign x s 1 (by linarith) h, fun h => hsign x 1 s (by linarith) h⟩
    have hnm : ∀ {s : ℝ}, s < 0 → (0 < (w (x, s)).2 ↔ x ∉ A) := fun {s} hs =>
      ⟨fun h hxA => (hopp x).1 hxA (hsign x s (-1) (by nlinarith) h),
        fun h => hsign x (-1) s (by nlinarith) (not_not.1 fun h' => h ((hopp x).2 h'))⟩
    by_cases h : x ∈ A <;> rcases ht.lt_or_gt with ht' | ht'
    · rw [show σ x * t = t by simp [σ, h], hnm ht']
      simp [h, ht'.not_gt]
    · rw [show σ x * t = t by simp [σ, h], hpm ht']
      simp [h, ht']
    · rw [show σ x * t = -t by simp [σ, h], hpm (neg_pos.2 ht')]
      simp [h, ht'.not_gt]
    · rw [show σ x * t = -t by simp [σ, h], hnm (neg_neg_iff_pos.2 ht')]
      simp [h, ht']
  exact ⟨σ, hσ, fun x => by by_cases h : x ∈ A <;> simp [σ, h],
    fun x t => by by_cases h : x ∈ A <;> simp [σ, h], hkeep⟩

/-- Two product neighbourhoods of the same middle have bands that correspond. -/
private theorem exists_homeomorph_thin {c c' : C × ℝ → M} (hc : IsOpenEmbedding c)
    (hc' : IsOpenEmbedding c') (h0 : ∀ x, c' (x, 0) = c (x, 0)) :
    ∃ e : M ≃ₜ M, ∃ a : ℝ, 0 < a ∧ a < 1 ∧ (∀ x, e (c (x, 0)) = c (x, 0)) ∧
      e '' (c' '' {p | p.2 ∈ Ioo (-a) a}) = c '' {p | p.2 ∈ Ioo (-(1 / 8) : ℝ) (1 / 8)} := by
  obtain ⟨φ, w, hφe, hφm, hφ0, hφlt, hodd, hwo, hw, hw0, hne⟩ := exists_transition hc hc' h0
  -- flip the second neighbourhood where the sides are exchanged
  obtain ⟨σ, hσ, hσσ, hσabs, hkeep⟩ := exists_sideSign hwo hw0 hne
  let R : C × ℝ ≃ₜ C × ℝ :=
    { toFun := fun p => (p.1, σ p.1 * p.2)
      invFun := fun p => (p.1, σ p.1 * p.2)
      left_inv := fun p => by simp [← mul_assoc, hσσ]
      right_inv := fun p => by simp [← mul_assoc, hσσ]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hne' : ∀ x (t : ℝ), t ≠ 0 → (w (x, σ x * t)).2 ≠ 0 := fun x t ht =>
    hne x _ (mul_ne_zero (fun h => by simpa [h] using hσσ x) ht)
  obtain ⟨J, hJ, -, ⟨K, hK, hKfix⟩, hJ0, hJw⟩ :=
    Canon.exists_isotopy_bicollar (w := w ∘ R) (hwo.comp R.isOpenEmbedding)
      (fun x => by show w (x, σ x * 0) = _; rw [mul_zero, hw0])
      (fun x t ht => (hkeep x t ht.ne').2 ht)
      (fun x t ht => lt_of_le_of_ne (not_lt.1 fun h => ht.not_gt ((hkeep x t ht.ne).1 h))
        (hne' x t ht.ne))
  have hJs : ∀ q, (J.symm q).1 = q.1 := fun q => by
    conv_rhs => rw [← J.apply_symm_apply q, hJ]
  let J₁ : C × ℝ ≃ₜ C × ℝ :=
    { toFun := fun z => (J (1, z)).2
      invFun := fun z => (J.symm (1, z)).2
      left_inv := fun z => by
        show (J.symm (1, (J (1, z)).2)).2 = z
        rw [show ((1 : unitInterval), (J (1, z)).2) = J (1, z) from Prod.ext (hJ (1, z)).symm rfl,
          J.symm_apply_apply]
      right_inv := fun z => by
        show (J (1, (J.symm (1, z)).2)).2 = z
        rw [show ((1 : unitInterval), (J.symm (1, z)).2) = J.symm (1, z) from
          Prod.ext (hJs (1, z)).symm rfl, J.apply_symm_apply]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  obtain ⟨e, he, -⟩ := Canon.exists_homeomorph_extend hc J₁ hK
    fun z hz => congrArg Prod.snd (hKfix 1 z hz)
  have hφn : φ (-(1 / 8)) = -φ (1 / 8) := hodd _
  have hb0 : 0 < φ (1 / 8) := hφ0 ▸ hφm (by norm_num)
  refine ⟨e, φ (1 / 8), hb0, (le_abs_self _).trans_lt (hφlt _),
    fun x => (he _).trans (congrArg c (congrArg Prod.snd (hJ0 1 x))), ?_⟩
  -- the isotopy at time one undoes the transition on the band
  have key : ∀ x (t : ℝ), |t| ≤ 1 / 8 → e (c' (x, φ (σ x * t))) = c (x, t) := fun x t ht => by
    rw [← hw (x, σ x * t), he]
    exact congrArg c (congrArg Prod.snd (hJw x t ht))
  ext m
  constructor
  · rintro ⟨-, ⟨⟨x, s⟩, hs, rfl⟩, rfl⟩
    have hs' : s ∈ Ioo (φ (-(1 / 8))) (φ (1 / 8)) := by rw [hφn]; exact hs
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Ioo (show (-(1 / 8) : ℝ) ≤ 1 / 8 by norm_num)
      hφe.continuous.continuousOn hs'
    have ht' : |σ x * t| < 1 / 8 := by rw [hσabs]; exact abs_lt.2 ht
    refine ⟨(x, σ x * t), abs_lt.1 ht', ?_⟩
    rw [← key x _ ht'.le, ← mul_assoc, hσσ, one_mul]
  · rintro ⟨⟨x, t⟩, ht, rfl⟩
    have ht' : |σ x * t| < 1 / 8 := by rw [hσabs]; exact abs_lt.2 ht
    refine ⟨_, ⟨(x, φ (σ x * t)), ⟨?_, hφm (abs_lt.1 ht').2⟩, rfl⟩,
      key x t (abs_lt.2 ht).le⟩
    rw [← hφn]
    exact hφm (abs_lt.1 ht').1

variable {S X X' : Set M}

/-- **Cutting along a compact surface does not depend on the neighbourhood.**  An ambient
homeomorphism fixing the surface carries one cut manifold onto the other. -/
theorem exists_homeomorph_image_eq_of_isCutAlong (hS : IsCompact S) (h : IsCutAlong S X)
    (h' : IsCutAlong S X') : ∃ e : M ≃ₜ M, (∀ x ∈ S, e x = x) ∧ e '' X' = X := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  obtain ⟨c, hc, h0, -, rfl⟩ := exists_collar_of_isCutAlong h
  obtain ⟨c', hc', h0', -, rfl⟩ := exists_collar_of_isCutAlong h'
  obtain ⟨e, a, ha, ha', he, heq⟩ := exists_homeomorph_thin hc hc' fun x => by rw [h0, h0']
  obtain ⟨f, hf, hfeq⟩ := exists_homeomorph_wide hc' ha ha'
  obtain ⟨g, hg, hgeq⟩ := exists_homeomorph_wide hc (a := 1 / 8) (by norm_num) (by norm_num)
  refine ⟨f.symm.trans (e.trans g), fun x hx => ?_, ?_⟩
  · have hfx : f x = x := by simpa [h0'] using hf ⟨x, hx⟩
    have hex : e x = x := by simpa [h0] using he ⟨x, hx⟩
    have hgx : g x = x := by simpa [h0] using hg ⟨x, hx⟩
    show g (e (f.symm x)) = x
    rw [show f.symm x = x from f.symm_apply_eq.2 hfx.symm, hex, hgx]
  · rw [Homeomorph.image_compl, ← hfeq]
    congr 1
    rw [← hgeq, ← heq]
    simp only [image_image, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]

/-- Two manifolds cut along the same compact surface are homeomorphic. -/
theorem nonempty_homeomorph_of_isCutAlong (hS : IsCompact S) (h : IsCutAlong S X)
    (h' : IsCutAlong S X') :
    Nonempty (X ≃ₜ X') := by
  obtain ⟨e, -, he⟩ := exists_homeomorph_image_eq_of_isCutAlong hS h h'
  exact ⟨((e.image X').trans (.setCongr he)).symm⟩

end NormalSurfaces.Haken.Hierarchy
