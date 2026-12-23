/-
Extension of a germ of diffeomorphism of a collar over a manifold with boundary, relative to the
points that the germ fixes.
-/
import Canon.Lemmas.Bordism.CollarGerm
import Canon.Lemmas.Manifold.CornerInverse
import Canon.Lemmas.Manifold.HalfSpaceT2
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Germs of diffeomorphisms of a collar over a manifold with boundary

`Manifold.exists_diffeomorph_eq_germ` extends a germ of diffeomorphism of the collar
`[0, ∞) × N` along its end when `N` has no boundary.  Here `N` is any compact manifold, so the
collar has corners, and the extension is relative: if the germ fixes the short segments over the
points of a set `B ⊆ N`, the extension fixes the whole half lines over `B`.  This is what the
uniqueness of collars of adjacent faces of a manifold with corners needs, with `B` the boundary of
`N` or a neighbourhood of it.

As there, the germ `g` is the level map `p ↦ (p.1, (g p).2)` followed by the inverse of a vertical
map `(s, y) ↦ (A (s, y), y)`, where `A` extends `(s, y) ↦ (g⁻¹ (s, y)).1`.  The height `A` is
`s + a (τ s, y) - τ s` for a function `τ` with slope in `[0, 1]` which is the identity near `0`
and constant far out, corrected far out by a slowly varying multiple of `a (τ s, y) - τ s`, so
that it is `s` wherever `a` is.  Both maps are smooth bijections with invertible differentials,
hence diffeomorphisms (`Manifold.exists_diffeomorph_eq_of_isClosedMap`), corners included.

## Main results

* `Manifold.exists_plateau`: the function `τ`.
* `Manifold.isClosedMap_of_eq_self_of_le`: a continuous self-map of the collar over a compact
  space which is the identity far out is closed.
* `Manifold.exists_height_interpolation_rel`: the height `A`.
* `Manifold.exists_diffeomorph_eq_germ_rel`: the extension of germs.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- A smooth function which is the identity up to `c`, has slope in `[0, 1]` and is constant
from `2 * c` on, below `2 * c`. -/
theorem exists_plateau {c : ℝ} (hc : 0 < c) :
    ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ (∀ s, s ≤ c → τ s = s) ∧
      (∀ s, 0 ≤ deriv τ s ∧ deriv τ s ≤ 1) ∧ (∀ s, 2 * c ≤ s → τ s = τ (2 * c)) ∧
      (∀ s, 2 * c ≤ s → deriv τ s = 0) ∧ (∀ s, 0 ≤ s → 0 ≤ τ s) ∧ ∀ s, τ s ≤ 2 * c := by
  have hlt : c < 2 * c := by linarith
  set f : ℝ → ℝ := fun t => 1 - SmoothReparam.step c (2 * c) t with hf
  have hfc : Continuous f := continuous_const.sub (SmoothReparam.contDiff_step _ _).continuous
  set τ : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..s, f t with hτ
  have hd : ∀ s, HasDerivAt τ (f s) s := fun s => hfc.integral_hasStrictDerivAt 0 s |>.hasDerivAt
  have hderiv : deriv τ = f := funext fun s => (hd s).deriv
  have hτd : Differentiable ℝ τ := fun s => (hd s).differentiableAt
  have hf01 : ∀ s, 0 ≤ f s ∧ f s ≤ 1 := fun s =>
    ⟨sub_nonneg.2 (SmoothReparam.step_le_one _ _ _),
      sub_le_self _ (SmoothReparam.step_nonneg _ _ _)⟩
  have hmono : Monotone τ := monotone_of_deriv_nonneg hτd fun s => by
    rw [hderiv]
    exact (hf01 s).1
  have hid : ∀ s, s ≤ c → τ s = s := by
    intro s hs
    have h : ∀ t ∈ uIcc (0 : ℝ) s, f t = 1 := fun t ht => by
      have : t ≤ c := ht.2.trans (max_le hc.le hs)
      simp only [hf, SmoothReparam.step_of_le hlt this, sub_zero]
    simp only [hτ]
    rw [intervalIntegral.integral_congr h]
    simp
  have hfar : ∀ s, 2 * c ≤ s → τ s = τ (2 * c) := by
    intro s hs
    have h : ∀ t ∈ uIcc (2 * c) s, f t = 0 := fun t ht => by
      have : 2 * c ≤ t := (le_min le_rfl hs).trans ht.1
      simp only [hf, SmoothReparam.step_of_ge hlt this, sub_self]
    have h0 : (∫ t in (2 * c)..s, f t) = 0 := by
      rw [intervalIntegral.integral_congr h]
      simp
    simp only [hτ]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hfc.intervalIntegrable _ (2 * c)) (hfc.intervalIntegrable _ _), h0, add_zero]
  have hle : τ (2 * c) ≤ 2 * c := by
    have h := Convex.image_sub_le_mul_sub_of_deriv_le (D := Icc c (2 * c)) (convex_Icc _ _)
      (C := 1) hτd.continuous.continuousOn hτd.differentiableOn
      (fun x _ => by rw [hderiv]; exact (hf01 x).2) c (left_mem_Icc.2 hlt.le) (2 * c)
      (right_mem_Icc.2 hlt.le) hlt.le
    rw [hid c le_rfl] at h
    linarith
  refine ⟨τ, ?_, hid, fun s => by rw [hderiv]; exact hf01 s, hfar, fun s hs => ?_,
    fun s hs => ?_, fun s => ?_⟩
  · rw [contDiff_infty_iff_deriv, hderiv]
    exact ⟨hτd, contDiff_const.sub (SmoothReparam.contDiff_step _ _)⟩
  · rw [hderiv]
    simp only [hf, SmoothReparam.step_of_ge hlt hs, sub_self]
  · calc (0 : ℝ) = τ 0 := (hid 0 hc.le).symm
      _ ≤ τ s := hmono hs
  · rcases le_total s (2 * c) with h | h
    · exact (hmono h).trans hle
    · rw [hfar s h]
      exact hle

/-- A continuous self-map of `[0, ∞) × N`, `N` compact, which is the identity far out is a closed
map. -/
theorem isClosedMap_of_eq_self_of_le {N : Type*} [TopologicalSpace N] [CompactSpace N] [T2Space N]
    {f : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N} (hf : Continuous f) {R : ℝ}
    (hR : ∀ q : EuclideanHalfSpace 1 × N, R ≤ halfLineCoord q.1 → f q = q) : IsClosedMap f := by
  intro C hC
  set K := {p : EuclideanHalfSpace 1 | halfLineCoord p ≤ R} ×ˢ (univ : Set N) with hK
  set L := {q : EuclideanHalfSpace 1 × N | R ≤ halfLineCoord q.1} with hL
  have hKL : C ∩ K ∪ C ∩ L = C := by
    rw [← inter_union_distrib_left, inter_eq_left]
    intro q _
    rcases le_total (halfLineCoord q.1) R with h | h
    · exact Or.inl ⟨h, mem_univ _⟩
    · exact Or.inr h
  have himg : f '' (C ∩ L) = C ∩ L :=
    (image_congr fun q hq => hR q hq.2).trans (image_id' _)
  rw [← hKL, image_union, himg]
  exact ((((isCompact_halfLineCoord_le R).prod isCompact_univ).inter_left hC).image
    hf).isClosed.union
    (hC.inter (isClosed_le continuous_const (continuous_halfLineCoord.comp continuous_fst)))

section Germ

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [CompactSpace N]

/-- Let `h` be a map of the collar `[0, ∞) × N` which is a local diffeomorphism at the points of
an open set `V` containing the end and fixes the end pointwise, and let `ε₀ > 0`.  There is a
smooth nonnegative height function `A` which is the half-line coordinate of `h` near the end, the
half-line coordinate itself far out, has positive derivative along the half lines, and is the
half-line coordinate on the whole half line over every point `y` over which `h` does not change
that coordinate below `ε₀`. -/
theorem exists_height_interpolation_rel
    {h : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N}
    {V : Set (EuclideanHalfSpace 1 × N)} (hV : IsOpen V) (hV0 : ∀ y, (halfLineMk 0, y) ∈ V)
    (hh : ∀ q ∈ V, IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ h q)
    (hfix : ∀ y, h (halfLineMk 0, y) = (halfLineMk 0, y)) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (A : EuclideanHalfSpace 1 × N → ℝ) (ε R : ℝ), 0 < ε ∧
      ContMDiff ((𝓡∂ 1).prod J) 𝓘(ℝ) ∞ A ∧ (∀ q, 0 ≤ A q) ∧
      (∀ q : EuclideanHalfSpace 1 × N, halfLineCoord q.1 < ε → A q = halfLineCoord (h q).1) ∧
      (∀ q : EuclideanHalfSpace 1 × N, R ≤ halfLineCoord q.1 → A q = halfLineCoord q.1) ∧
      (∀ y s, 0 < s → 0 < deriv (fun s' => A (halfLineMk s', y)) s) ∧
      ∀ y : N, (∀ s, 0 ≤ s → s < ε₀ → halfLineCoord (h (halfLineMk s, y)).1 = s) →
        ∀ q : EuclideanHalfSpace 1 × N, q.2 = y → A q = halfLineCoord q.1 := by
  obtain ⟨δ, hδ, hmemV, -, hderiv⟩ := exists_strip_deriv_pos hV hV0 hh hfix
  set c : ℝ := min δ ε₀ / 4 with hcdef
  have hc : 0 < c := div_pos (lt_min hδ hε₀) (by norm_num)
  have hcδ : 2 * c < δ := by
    have := min_le_left δ ε₀
    linarith
  have hcε : 2 * c < ε₀ := by
    have := min_le_right δ ε₀
    linarith
  obtain ⟨τ, hτsm, hτid, hτ01, hτfar, hτfar', hτnn, hτle⟩ := exists_plateau hc
  -- the half-line coordinate of `h`, at the level `τ s`
  set κ : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N :=
    fun q => (halfLineMk (τ (halfLineCoord q.1)), q.2) with hκ
  have hκV : ∀ q, κ q ∈ V := fun q => hmemV _ (by
    simp only [hκ]
    rw [halfLineCoord_mk_of_nonneg (hτnn _ (halfLineCoord_nonneg _))]
    exact lt_of_le_of_lt (hτle _) hcδ)
  have hκsm : ContMDiff ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ κ :=
    (contMDiff_halfLineMk_comp
      (hτsm.contMDiff.comp (contMDiff_halfLineCoord.comp contMDiff_fst))
      (fun q => hτnn _ (halfLineCoord_nonneg _))).prodMk contMDiff_snd
  set a : EuclideanHalfSpace 1 × N → ℝ := fun q => halfLineCoord (h (κ q)).1 with ha
  have hasm : ContMDiff ((𝓡∂ 1).prod J) 𝓘(ℝ) ∞ a := fun q =>
    contMDiff_halfLineCoord.contMDiffAt.comp q (contMDiffAt_fst.comp q
      (ContMDiffAt.comp (g := h) q (hh _ (hκV q)).contMDiffAt (hκsm q)))
  set D : EuclideanHalfSpace 1 × N → ℝ := fun q => a q - τ (halfLineCoord q.1) with hD
  have hcoord : ContMDiff ((𝓡∂ 1).prod J) 𝓘(ℝ) ∞
      (fun q : EuclideanHalfSpace 1 × N => halfLineCoord q.1) :=
    contMDiff_halfLineCoord.comp contMDiff_fst
  have hDsm : ContMDiff ((𝓡∂ 1).prod J) 𝓘(ℝ) ∞ D := hasm.sub (hτsm.contMDiff.comp hcoord)
  -- bounds, and a slowly varying step
  have hcont2 : Continuous fun y : N => |D (halfLineMk (2 * c), y)| :=
    (hDsm.continuous.comp (continuous_const.prodMk continuous_id)).abs
  obtain ⟨K₀, hK₀⟩ := (isCompact_range hcont2).bddAbove
  set K : ℝ := max K₀ 0 with hKdef
  have hK : ∀ y, |D (halfLineMk (2 * c), y)| ≤ K := fun y =>
    (hK₀ ⟨y, rfl⟩).trans (le_max_left _ _)
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image
    (((SmoothReparam.contDiff_step 0 1).continuous_deriv (by simp)).abs.continuousOn)
  set B : ℝ := max B₀ 0 with hBdef
  have hB : ∀ t, |deriv (SmoothReparam.step 0 1) t| ≤ B := by
    intro t
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · exact (hB₀ ⟨t, ht, rfl⟩).trans (le_max_left _ _)
    · rcases not_and_or.1 ht with h | h
      · rw [SmoothReparam.deriv_step_of_le zero_lt_one (not_le.1 h).le, abs_zero]
        exact le_max_right _ _
      · rw [SmoothReparam.deriv_step_of_ge zero_lt_one (not_le.1 h).le, abs_zero]
        exact le_max_right _ _
  set L : ℝ := B * K + 1 with hLdef
  have hL : 0 < L := by
    have : 0 ≤ B * K := mul_nonneg (le_max_right _ _) (le_max_right _ _)
    linarith
  set χ : ℝ → ℝ := fun s => SmoothReparam.step 0 1 ((s - 2 * c) / L) with hχ
  have hχsm : ContDiff ℝ ∞ χ :=
    (SmoothReparam.contDiff_step 0 1).comp ((contDiff_id.sub contDiff_const).div_const L)
  have hχ0 : ∀ s, s ≤ 2 * c → χ s = 0 := fun s hs =>
    SmoothReparam.step_of_le zero_lt_one (div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le)
  have hχ1 : ∀ s, 2 * c + L ≤ s → χ s = 1 := fun s hs =>
    SmoothReparam.step_of_ge zero_lt_one (by rw [le_div_iff₀ hL]; linarith)
  have hχd : ∀ s, HasDerivAt χ (deriv (SmoothReparam.step 0 1) ((s - 2 * c) / L) / L) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => (s - 2 * c) / L) (1 / L) s :=
      ((hasDerivAt_id s).sub_const (2 * c)).div_const L
    have h2 := (SmoothReparam.hasDerivAt_step 0 1 ((s - 2 * c) / L)).comp s h1
    rw [mul_one_div] at h2
    exact h2
  set A : EuclideanHalfSpace 1 × N → ℝ :=
    fun q => halfLineCoord q.1 + (1 - χ (halfLineCoord q.1)) * D q with hA
  have hAsm : ContMDiff ((𝓡∂ 1).prod J) 𝓘(ℝ) ∞ A :=
    hcoord.add ((contMDiff_const.sub (hχsm.contMDiff.comp hcoord)).mul hDsm)
  have ha0 : ∀ y, a (halfLineMk 0, y) = 0 := fun y => by
    simp only [ha, hκ]
    rw [halfLineCoord_mk_of_nonneg le_rfl, hτid 0 hc.le, hfix y,
      halfLineCoord_mk_of_nonneg le_rfl]
  have hA0 : ∀ y, A (halfLineMk 0, y) = 0 := fun y => by
    simp only [hA, hD]
    rw [ha0 y, halfLineCoord_mk_of_nonneg le_rfl, hτid 0 hc.le]
    ring
  have hnear : ∀ q : EuclideanHalfSpace 1 × N, halfLineCoord q.1 < c →
      A q = halfLineCoord (h q).1 := by
    intro q hq
    simp only [hA, hD, ha, hκ]
    rw [hτid _ hq.le, halfLineMk_coord, hχ0 _ (by linarith)]
    ring
  have hdpos : ∀ y s, 0 < s → 0 < deriv (fun s' => A (halfLineMk s', y)) s := by
    intro y s hs
    set α : ℝ → ℝ := fun u => halfLineCoord (h (halfLineMk u, y)).1 with hα
    have hev : (fun s' => A (halfLineMk s', y)) =ᶠ[𝓝 s]
        fun s' => s' + (1 - χ s') * (α (τ s') - τ s') := by
      filter_upwards [lt_mem_nhds hs] with s' hs'
      simp only [hA, hD, ha, hκ, hα]
      rw [halfLineCoord_mk_of_nonneg hs'.le]
    rw [hev.deriv_eq]
    have hτs : τ s ∈ Ioo 0 δ := by
      refine ⟨?_, lt_of_le_of_lt (hτle s) hcδ⟩
      rcases le_or_gt s c with hsc | hsc
      · rwa [hτid s hsc]
      · have hmono : Monotone τ :=
          monotone_of_deriv_nonneg (hτsm.differentiable (by simp)) fun u => (hτ01 u).1
        have := hmono hsc.le
        rw [hτid c le_rfl] at this
        linarith
    have hαpos : 0 < deriv α (τ s) := hderiv y _ hτs
    have hαd : HasDerivAt α (deriv α (τ s)) (τ s) :=
      (differentiableAt_of_deriv_ne_zero hαpos.ne').hasDerivAt
    have hτd : HasDerivAt τ (deriv τ s) s :=
      ((hτsm.differentiable (by simp)) s).hasDerivAt
    have hsum : HasDerivAt (fun s' => s' + (1 - χ s') * (α (τ s') - τ s'))
        (1 + (-(deriv (SmoothReparam.step 0 1) ((s - 2 * c) / L) / L) * (α (τ s) - τ s) +
          (1 - χ s) * (deriv α (τ s) * deriv τ s - deriv τ s))) s :=
      (hasDerivAt_id s).add (((hχd s).const_sub 1).mul ((hαd.comp s hτd).sub hτd))
    rw [hsum.deriv]
    rcases le_or_gt s (2 * c) with hsc | hsc
    · rw [hχ0 s hsc, SmoothReparam.deriv_step_of_le zero_lt_one
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le)]
      obtain ⟨h1, h2⟩ := hτ01 s
      simp only [zero_div, neg_zero, zero_mul, zero_add, sub_zero, one_mul]
      rcases eq_or_lt_of_le h1 with h3 | h3
      · rw [← h3]; simp
      · nlinarith [mul_pos hαpos h3]
    · rw [hτfar' s hsc.le, mul_zero, sub_zero, mul_zero, add_zero]
      have hDK : |α (τ s) - τ s| ≤ K := by
        have := hK y
        simp only [hD, ha, hκ] at this
        rw [halfLineCoord_mk_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * c)] at this
        rw [hτfar s hsc.le]
        exact this
      have h4 : |deriv (SmoothReparam.step 0 1) ((s - 2 * c) / L) * (α (τ s) - τ s)| ≤ B * K := by
        rw [abs_mul]
        exact mul_le_mul (hB _) hDK (abs_nonneg _) (le_max_right _ _)
      have h5 : deriv (SmoothReparam.step 0 1) ((s - 2 * c) / L) * (α (τ s) - τ s) < L := by
        have := le_abs_self (deriv (SmoothReparam.step 0 1) ((s - 2 * c) / L) * (α (τ s) - τ s))
        linarith
      have h6 : deriv (SmoothReparam.step 0 1) ((s - 2 * c) / L) * (α (τ s) - τ s) / L < 1 :=
        (div_lt_one hL).2 h5
      have h7 : -(deriv (SmoothReparam.step 0 1) ((s - 2 * c) / L) / L) * (α (τ s) - τ s) =
          -(deriv (SmoothReparam.step 0 1) ((s - 2 * c) / L) * (α (τ s) - τ s) / L) := by ring
      rw [h7]
      linarith
  refine ⟨A, c, 2 * c + L, hc, hAsm, fun q => ?_, hnear, fun q hq => ?_, hdpos, ?_⟩
  · have hmono : StrictMonoOn (fun s : ℝ => A (halfLineMk s, q.2)) (Ici 0) :=
      strictMonoOn_of_deriv_pos (convex_Ici 0)
        (hAsm.continuous.comp (continuous_halfLineMk.prodMk continuous_const)).continuousOn (by
          rw [interior_Ici]
          exact fun s hs => hdpos q.2 s hs)
    have h1 := hmono.monotoneOn self_mem_Ici (halfLineCoord_nonneg q.1)
      (halfLineCoord_nonneg q.1)
    simp only [hA0, halfLineMk_coord] at h1
    exact h1
  · simp only [hA]
    rw [hχ1 _ hq]
    ring
  · intro y hy q hq
    have h1 : a q = τ (halfLineCoord q.1) := by
      simp only [ha, hκ]
      rw [hq]
      exact hy _ (hτnn _ (halfLineCoord_nonneg _)) (lt_of_le_of_lt (hτle _) hcε)
    simp only [hA, hD]
    rw [h1]
    ring

/-- **Relative extension of germs of diffeomorphisms of a collar.**  Let `N` be a compact
manifold, possibly with boundary, and let `g` and `h` be mutually inverse local diffeomorphisms
between neighbourhoods `U` and `V` of the end `{0} × N` of the collar `[0, ∞) × N` which fix the
end pointwise.  If `g` fixes the points `(s, y)` with `s < ε₀` and `y ∈ B`, then some
diffeomorphism of the collar agrees with `g` near the end, is the identity far out and fixes
every point over `B`. -/
theorem exists_diffeomorph_eq_germ_rel [T2Space N]
    {g h : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N}
    {U V : Set (EuclideanHalfSpace 1 × N)} (hU : IsOpen U) (hV : IsOpen V)
    (hU0 : ∀ x, (halfLineMk 0, x) ∈ U) (hV0 : ∀ y, (halfLineMk 0, y) ∈ V)
    (hhg : ∀ p ∈ U, h (g p) = p) (hgh : ∀ q ∈ V, g (h q) = q)
    (hg : ∀ p ∈ U, IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ g p)
    (hh : ∀ q ∈ V, IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ h q)
    (hg0 : ∀ x, g (halfLineMk 0, x) = (halfLineMk 0, x))
    {B : Set N} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hB : ∀ p : EuclideanHalfSpace 1 × N, p.2 ∈ B → halfLineCoord p.1 < ε₀ → g p = p) :
    ∃ (Γ : (EuclideanHalfSpace 1 × N) ≃ₘ^∞⟮(𝓡∂ 1).prod J, (𝓡∂ 1).prod J⟯
        (EuclideanHalfSpace 1 × N)) (ε R : ℝ), 0 < ε ∧
      (∀ p : EuclideanHalfSpace 1 × N, halfLineCoord p.1 < ε → Γ p = g p) ∧
      (∀ p : EuclideanHalfSpace 1 × N, R ≤ halfLineCoord p.1 → Γ p = p) ∧
      ∀ p : EuclideanHalfSpace 1 × N, p.2 ∈ B → Γ p = p := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hfix : ∀ y, h (halfLineMk 0, y) = (halfLineMk 0, y) := fun y => by
    have := hhg _ (hU0 y)
    rwa [hg0 y] at this
  have hzero : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  obtain ⟨δV, hδV, hVmem, hVbij, -⟩ := exists_strip_deriv_pos hV hV0 hh hfix
  obtain ⟨δ, hδ, hmemU, hslice⟩ :=
    exists_strip_slice_bijective hU hV hU0 hV0 hhg hgh hg hh hg0
  set ε₁ : ℝ := min ε₀ δ with hε₁def
  have hε₁ : 0 < ε₁ := lt_min hε₀ hδ
  -- the vertical map
  obtain ⟨A, εA, RA, hεA, hAsm, hAnn, hAnear, hAfar, hAd, hAfix⟩ :=
    exists_height_interpolation_rel hV hV0 hh hfix hε₁
  have hA0 : ∀ y : N, A (halfLineMk 0, y) = 0 := fun y => by
    rw [hAnear _ (by rw [hzero]; exact hεA), hfix y, hzero]
  set S : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N :=
    fun q => (halfLineMk (A q), q.2) with hS
  have hSsm : ContMDiff ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ S :=
    (contMDiff_halfLineMk_comp hAsm hAnn).prodMk contMDiff_snd
  have hSfar : ∀ q : EuclideanHalfSpace 1 × N, RA ≤ halfLineCoord q.1 → S q = q := fun q hq => by
    simp only [hS, hAfar q hq, halfLineMk_coord]
  have hSd : ∀ q, Bijective (mfderiv ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) S q) := by
    intro q
    by_cases hq : halfLineCoord q.1 < min εA δV
    · have hopen : IsOpen {p : EuclideanHalfSpace 1 × N | halfLineCoord p.1 < εA} :=
        isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const
      have hev : S =ᶠ[𝓝 q] fun p => ((h p).1, p.2) := by
        filter_upwards [hopen.mem_nhds (lt_of_lt_of_le hq (min_le_left _ _))] with p hp
        simp only [hS, hAnear p hp, halfLineMk_coord]
      rw [hev.mfderiv_eq]
      exact hVbij q (lt_of_lt_of_le hq (min_le_right _ _))
    · have hpos : 0 < halfLineCoord q.1 := lt_of_lt_of_le (lt_min hεA hδV) (not_lt.1 hq)
      refine bijective_mfderiv_of_injective ?_
      have key := (injective_mfderiv_iff_deriv_ne_zero (J := J) (Ψ := S) hpos q.2
        ((hSsm _).mdifferentiableAt (by simp)) (fun _ => rfl)).2 (by
          have hfun : (fun s' => halfLineCoord (S (halfLineMk s', q.2)).1) =
              fun s' => A (halfLineMk s', q.2) :=
            funext fun s' => halfLineCoord_mk_of_nonneg (hAnn _)
          rw [hfun]
          exact (hAd q.2 _ hpos).ne')
      have hqeq : ((halfLineMk (halfLineCoord q.1), q.2) : EuclideanHalfSpace 1 × N) = q :=
        Prod.ext (halfLineMk_coord q.1) rfl
      rwa [hqeq] at key
  obtain ⟨eS, heS⟩ := exists_diffeomorph_eq_of_isClosedMap hSsm
    (bijective_prodMk_halfLineMk hAsm.continuous hAnn hA0 hAfar hAd)
    (isClosedMap_of_eq_self_of_le hSsm.continuous hSfar) hSd
  -- the level map
  set c : ℝ := ε₁ / 4 with hcdef
  have hc : 0 < c := div_pos hε₁ (by norm_num)
  have hη : c < 2 * c := by linarith
  set τ : ℝ → ℝ := fun t => t * (1 - SmoothReparam.step c (2 * c) t) with hτ
  have hτsm : ContDiff ℝ ∞ τ :=
    contDiff_id.mul (contDiff_const.sub (SmoothReparam.contDiff_step _ _))
  have hτnear : ∀ t, t ≤ c → τ t = t := fun t ht => by
    simp only [hτ, SmoothReparam.step_of_le hη ht, sub_zero, mul_one]
  have hτfar : ∀ t, 2 * c ≤ t → τ t = 0 := fun t ht => by
    simp only [hτ, SmoothReparam.step_of_ge hη ht, sub_self, mul_zero]
  have hτnn : ∀ t, 0 ≤ t → 0 ≤ τ t := fun t ht =>
    mul_nonneg ht (sub_nonneg.2 (SmoothReparam.step_le_one _ _ _))
  have hτlt : ∀ t, 0 ≤ t → τ t < ε₁ := by
    intro t ht
    rcases le_or_gt (2 * c) t with h1 | h1
    · rw [hτfar t h1]
      exact hε₁
    · have h2 : τ t ≤ t * 1 :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (SmoothReparam.step_nonneg _ _ _)) ht
      linarith
  set κ : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N :=
    fun q => (halfLineMk (τ (halfLineCoord q.1)), q.2) with hκdef
  have hκ : ContMDiff ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ κ :=
    (contMDiff_halfLineMk_comp
      (hτsm.contMDiff.comp (contMDiff_halfLineCoord.comp contMDiff_fst))
      (fun q => hτnn _ (halfLineCoord_nonneg _))).prodMk contMDiff_snd
  have hκlt : ∀ q, halfLineCoord (κ q).1 < ε₁ := fun q => by
    simp only [hκdef]
    rw [halfLineCoord_mk_of_nonneg (hτnn _ (halfLineCoord_nonneg _))]
    exact hτlt _ (halfLineCoord_nonneg _)
  set Φ : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N :=
    fun q => (q.1, (g (κ q)).2) with hΦ
  have hΦsm : ContMDiff ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ Φ := fun q =>
    contMDiffAt_fst.prodMk (contMDiffAt_snd.comp q (ContMDiffAt.comp (g := g) q
      (hg _ (hmemU _ (lt_of_lt_of_le (hκlt q) (min_le_right _ _)))).contMDiffAt (hκ q)))
  have hsl : ∀ t : EuclideanHalfSpace 1,
      Bijective (fun x : N => (g (halfLineMk (τ (halfLineCoord t)), x)).2) ∧
        ∀ x : N, Injective (mfderiv J J
          (fun x' : N => (g (halfLineMk (τ (halfLineCoord t)), x')).2) x) := fun t =>
    hslice _ (hτnn _ (halfLineCoord_nonneg _))
      ((hτlt _ (halfLineCoord_nonneg _)).trans_le (min_le_right _ _))
  have hΦfar : ∀ q : EuclideanHalfSpace 1 × N, 2 * c ≤ halfLineCoord q.1 → Φ q = q := fun q hq => by
    simp only [hΦ, hκdef, hτfar _ hq, hg0]
  obtain ⟨eΦ, heΦ⟩ := exists_diffeomorph_eq_of_isClosedMap hΦsm
    (by
      constructor
      · intro q q' hqq'
        obtain ⟨h1, h2⟩ := Prod.mk.inj hqq'
        have h1' : q.1 = q'.1 := h1
        simp only [hκdef, ← h1'] at h2
        exact Prod.ext h1' ((hsl q.1).1.1 h2)
      · rintro ⟨t, y⟩
        obtain ⟨x, hx⟩ := (hsl t).1.2 y
        exact ⟨(t, x), Prod.ext rfl hx⟩)
    (isClosedMap_of_eq_self_of_le hΦsm.continuous hΦfar)
    (fun q => bijective_mfderiv_of_injective
      ((injective_mfderiv_iff_of_fst_eq ((hΦsm q).mdifferentiableAt (by simp))
        (fun _ => rfl)).2 ((hsl q.1).2 q.2)))
  -- near the end the quotient of the two maps is `g`
  have hgcont : ContinuousOn g U := fun p hp =>
    (hg p hp).contMDiffAt.continuousAt.continuousWithinAt
  obtain ⟨ε₂, hε₂, hO⟩ := exists_forall_halfLineCoord_lt_mem
    (O := U ∩ g ⁻¹' {q | halfLineCoord q.1 < εA})
    (hgcont.isOpen_inter_preimage hU
      (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const))
    (fun x => ⟨hU0 x, by
      rw [mem_preimage, hg0 x]
      change halfLineCoord (halfLineMk 0) < εA
      rw [hzero]
      exact hεA⟩)
  have hsymm : ∀ p q, eS q = eΦ p → (eΦ.trans eS.symm) p = q := by
    intro p q hpq
    change eS.symm (eΦ p) = q
    rw [← hpq]
    exact eS.symm_apply_apply q
  refine ⟨eΦ.trans eS.symm, min ε₂ c, max RA (2 * c), lt_min hε₂ hc, fun p hp => hsymm _ _ ?_,
    fun p hp => hsymm _ _ ?_, fun p hp => hsymm _ _ ?_⟩
  · obtain ⟨hpU, hgp⟩ := hO p (lt_of_lt_of_le hp (min_le_left _ _))
    rw [heS, heΦ]
    simp only [hS, hΦ, hκdef]
    rw [hτnear _ (lt_of_lt_of_le hp (min_le_right _ _)).le, halfLineMk_coord, hAnear _ hgp,
      hhg p hpU, halfLineMk_coord]
  · rw [heS, heΦ, hSfar p ((le_max_left _ _).trans hp), hΦfar p ((le_max_right _ _).trans hp)]
  · rw [heS, heΦ]
    have hBh : ∀ s, 0 ≤ s → s < ε₁ → halfLineCoord (h (halfLineMk s, p.2)).1 = s := by
      intro s hs0 hs
      have hs' : halfLineCoord (halfLineMk s) = s := halfLineCoord_mk_of_nonneg hs0
      have hgq : g (halfLineMk s, p.2) = (halfLineMk s, p.2) :=
        hB (halfLineMk s, p.2) hp (by rw [hs']; exact lt_of_lt_of_le hs (min_le_left _ _))
      have := hhg _ (hmemU (halfLineMk s, p.2) (by
        rw [hs']
        exact lt_of_lt_of_le hs (min_le_right _ _)))
      rw [hgq] at this
      rw [this, hs']
    have hgκ : g (κ p) = κ p :=
      hB (κ p) hp (lt_of_lt_of_le (hκlt p) (min_le_left _ _))
    simp only [hS, hΦ, hgκ]
    rw [hAfix p.2 hBh p rfl, halfLineMk_coord]

end Germ

end Manifold
