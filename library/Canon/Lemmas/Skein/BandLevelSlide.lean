/-
Sliding the levels of a family of annuli in a surface by an isotopy of the surface.
-/
import Canon.Skein.FramedLink
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.PlaneIsotopy.Bijective
import Canon.Lemmas.Analysis.SmoothReparam
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Sliding the levels of a family of annuli in a surface

A family of bands `b i : ℝ × ℝ → F` in a surface `F` (`Skein.IsBandFamily`) parametrises
pairwise disjoint annuli; the curve `s ↦ b i (s, t)`, for `|t| ≤ 1`, is the level `t` of the
`i`-th annulus.  This file moves, for all `i` at once, a level `a i` onto a level `c i`, both
strictly inside the annulus, by an isotopy of the surface: a diffeomorphism of `ℝ × F` which
keeps the time coordinate and is the identity at time `0`.

The isotopy keeps every band and acts on the open band `|t| < 1` by `(s, t) ↦ (s, h i u t)` at
time `u`, where `h i u` is an increasing diffeomorphism of the line which is the identity near
and beyond `±1`; off the open bands it is the identity.  It is smooth because each band is a local
diffeomorphism at the points of its open strip, by the inverse function theorem.

## Main results

* `Skein.LevelSlide.exists_levelMaps`: the families of diffeomorphisms of the line.
* `Skein.LevelSlide.slide`, `Skein.LevelSlide.contMDiff_slide`: the map of `ℝ × F` and its
  smoothness.
* `Skein.IsBandFamily.exists_isotopy_slide`: the isotopy, with its action on the bands.
* `Skein.IsBandFamily.exists_isotopy_level`: the level `a i` goes onto the level `c i`.
* `Skein.exists_isotopy_bandLevel`: a level `τ i` goes, point by point, to the core.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein

namespace LevelSlide

/-- For `a` and `c` in `(-r, r)` some smooth function of the line with positive derivative is
the identity outside `(-r, r)` and takes `a` to `c`. -/
theorem exists_contDiff_deriv_pos_eq_id {a c r : ℝ} (ha : |a| < r) (hc : |c| < r) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧ (∀ t, r ≤ |t| → g t = t) ∧ g a = c := by
  obtain ⟨ha1, ha2⟩ := abs_lt.1 ha
  obtain ⟨hc1, hc2⟩ := abs_lt.1 hc
  have hm1 : -r < min a c := lt_min ha1 hc1
  have hm2 : max a c < r := max_lt ha2 hc2
  have hma : min a c ≤ a := min_le_left a c
  have hmc : min a c ≤ c := min_le_right a c
  have hMa : a ≤ max a c := le_max_left a c
  have hMc : c ≤ max a c := le_max_right a c
  obtain ⟨φ₁, hφ₁, hd₁, hl₁, hr₁⟩ := SmoothReparam.exists_contDiff_deriv_pos_eq_affine
    (a := -r) (b := a - (min a c + r) / 2) (α₀ := 1) (β₀ := 0) (α₁ := 1) (β₁ := c - a)
    (by linarith) one_pos one_pos (by linarith)
  obtain ⟨φ₂, hφ₂, hd₂, hl₂, hr₂⟩ := SmoothReparam.exists_contDiff_deriv_pos_eq_affine
    (a := a + (r - max a c) / 2) (b := r) (α₀ := 1) (β₀ := c - a) (α₁ := 1) (β₁ := 0)
    (by linarith) one_pos one_pos (by linarith)
  have hder : ∀ t, HasDerivAt (fun t => φ₁ t + φ₂ t - (t + (c - a)))
      (deriv φ₁ t + deriv φ₂ t - 1) t := fun t =>
    (((hφ₁.differentiable (by simp)) t).hasDerivAt.add
      ((hφ₂.differentiable (by simp)) t).hasDerivAt).sub ((hasDerivAt_id t).add_const (c - a))
  refine ⟨fun t => φ₁ t + φ₂ t - (t + (c - a)),
    (hφ₁.add hφ₂).sub (contDiff_id.add contDiff_const), fun t => ?_, fun t ht => ?_, ?_⟩
  · rw [(hder t).deriv]
    rcases le_or_gt t a with h | h
    · have h2 : φ₂ =ᶠ[𝓝 t] fun t => 1 * t + (c - a) := by
        filter_upwards [Iio_mem_nhds (show t < a + (r - max a c) / 2 by linarith)] with x hx
        exact hl₂ x (le_of_lt hx)
      have h3 : deriv φ₂ t = 1 := by
        rw [h2.deriv_eq]
        simp
      rw [h3]
      linarith [hd₁ t]
    · have h2 : φ₁ =ᶠ[𝓝 t] fun t => 1 * t + (c - a) := by
        filter_upwards [Ioi_mem_nhds (show a - (min a c + r) / 2 < t by linarith)] with x hx
        exact hr₁ x (le_of_lt hx)
      have h3 : deriv φ₁ t = 1 := by
        rw [h2.deriv_eq]
        simp
      rw [h3]
      linarith [hd₂ t]
  · rcases le_abs'.1 ht with h | h
    · change φ₁ t + φ₂ t - (t + (c - a)) = t
      rw [hl₁ t h, hl₂ t (by linarith)]
      ring
    · change φ₁ t + φ₂ t - (t + (c - a)) = t
      rw [hr₁ t (by linarith), hr₂ t h]
      ring
  · change φ₁ a + φ₂ a - (a + (c - a)) = c
    rw [hr₁ a (by linarith), hl₂ a (by linarith)]
    ring

/-- For two levels `a`, `c` strictly between `-1` and `1` there are a radius `r < 1` and two
smooth families `H u`, `H' u` of maps of the line, inverse to each other and the identity
outside `(-r, r)`, with `H 0` the identity and `H 1 a = c`. -/
theorem exists_levelMaps {a c : ℝ} (ha : |a| < 1) (hc : |c| < 1) :
    ∃ (r : ℝ) (H H' : ℝ → ℝ → ℝ), r < 1 ∧ ContDiff ℝ ∞ (fun q : ℝ × ℝ => H q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × ℝ => H' q.1 q.2) ∧ (∀ u t, r ≤ |t| → H u t = t) ∧
      (∀ u t, H' u (H u t) = t) ∧ (∀ u t, H u (H' u t) = t) ∧ (∀ t, H 0 t = t) ∧ H 1 a = c := by
  set r : ℝ := (max |a| |c| + 1) / 2 with hr
  have hm : max |a| |c| < 1 := max_lt ha hc
  have hr1 : r < 1 := by rw [hr]; linarith
  have har : |a| < r := by rw [hr]; linarith [le_max_left |a| |c|]
  have hcr : |c| < r := by rw [hr]; linarith [le_max_right |a| |c|]
  have hr0 : 0 < r := lt_of_le_of_lt (abs_nonneg a) har
  obtain ⟨g, hg, hgd, hgid, hga⟩ := exists_contDiff_deriv_pos_eq_id har hcr
  let H : ℝ → ℝ → ℝ := fun u t => t + Real.smoothTransition u * (g t - t)
  have hH : ContDiff ℝ ∞ (fun q : ℝ × ℝ => H q.1 q.2) :=
    contDiff_snd.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((hg.comp contDiff_snd).sub contDiff_snd))
  have hHid : ∀ u t, r ≤ |t| → H u t = t := fun u t ht => by
    change t + Real.smoothTransition u * (g t - t) = t
    rw [hgid t ht, sub_self, mul_zero, add_zero]
  have hHder : ∀ u t, HasDerivAt (H u) (1 + Real.smoothTransition u * (deriv g t - 1)) t :=
    fun u t => (hasDerivAt_id t).add
      ((((hg.differentiable (by simp)) t).hasDerivAt.sub (hasDerivAt_id t)).const_mul _)
  have hHpos : ∀ u t, 0 < 1 + Real.smoothTransition u * (deriv g t - 1) := fun u t => by
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    rcases le_total 1 (deriv g t) with h | h
    · nlinarith [mul_nonneg h0 (sub_nonneg.2 h)]
    · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h), hgd t]
  have hmono : ∀ u, StrictMono (H u) := fun u => strictMono_of_deriv_pos fun t => by
    rw [(hHder u t).deriv]
    exact hHpos u t
  have hcont : ∀ u, Continuous (H u) := fun u =>
    continuous_iff_continuousAt.2 fun t => (hHder u t).continuousAt
  have hsurj : ∀ u, Function.Surjective (H u) := fun u y => by
    rcases le_or_gt r |y| with h | h
    · exact ⟨y, hHid u y h⟩
    · obtain ⟨h1, h2⟩ := abs_lt.1 h
      have h3 : H u (-r) = -r := hHid u _ (by rw [abs_neg, abs_of_pos hr0])
      have h4 : H u r = r := hHid u _ (by rw [abs_of_pos hr0])
      have h5 := intermediate_value_Icc (show -r ≤ r by linarith) (hcont u).continuousOn
      rw [h3, h4] at h5
      obtain ⟨x, -, hx⟩ := h5 ⟨h1.le, h2.le⟩
      exact ⟨x, hx⟩
  obtain ⟨G, hG⟩ := PlaneIsotopy.exists_isotopy_of_bijective (E' := ℝ) hH
    (fun u => ⟨(hmono u).injective, hsurj u⟩) (fun u t =>
      ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ (hHpos u t).ne'), by
        rw [hasFDerivAt_iff_hasDerivAt]
        simpa using hHder u t⟩)
  have hGs : ContDiff ℝ ∞ (fun q : ℝ × ℝ => G.symm q) := by
    have h : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun q : ℝ × ℝ => G.symm q) := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact G.symm.contMDiff
    exact contMDiff_iff_contDiff.1 h
  refine ⟨r, H, fun u t => (G.symm (u, t)).2, hr1, hH, ?_, hHid, fun u t => ?_, fun u t => ?_,
    fun t => ?_, ?_⟩
  · exact contDiff_snd.comp (hGs.comp (contDiff_fst.prodMk contDiff_snd))
  · change (G.symm (u, H u t)).2 = t
    rw [← hG u t, G.symm_apply_apply]
  · have h1 : G (G.symm (u, t)) = (u, t) := G.apply_symm_apply _
    have h2 : G (G.symm (u, t)) = ((G.symm (u, t)).1, H (G.symm (u, t)).1 (G.symm (u, t)).2) :=
      hG _ _
    rw [h1] at h2
    have h3 : (G.symm (u, t)).1 = u := (congrArg Prod.fst h2).symm
    have h4 : H (G.symm (u, t)).1 (G.symm (u, t)).2 = t := (congrArg Prod.snd h2).symm
    rw [h3] at h4
    exact h4
  · change t + Real.smoothTransition 0 * (g t - t) = t
    rw [Real.smoothTransition.zero, zero_mul, add_zero]
  · change a + Real.smoothTransition 1 * (g a - a) = c
    rw [Real.smoothTransition.one, hga]
    ring

variable {F : Type*} {n : ℕ} {b : Fin n → ℝ × ℝ → F} {H H' : Fin n → ℝ → ℝ → ℝ} {r : Fin n → ℝ}

/-- The self-map of `ℝ × F` which keeps the first coordinate `u` and moves the point
`b i (s, t)` of the `i`-th open band, `|t| < 1`, to `b i (s, H i u t)`; off the open bands it is
the identity. -/
def slide (b : Fin n → ℝ × ℝ → F) (H : Fin n → ℝ → ℝ → ℝ) (q : ℝ × F) : ℝ × F :=
  open Classical in
  if h : ∃ x : Fin n × ℝ × ℝ, |x.2.2| < 1 ∧ b x.1 (x.2.1, x.2.2) = q.2 then
    (q.1, b h.choose.1 (h.choose.2.1, H h.choose.1 q.1 h.choose.2.2))
  else q

/-- The slide keeps the first coordinate. -/
theorem slide_fst (b : Fin n → ℝ × ℝ → F) (H : Fin n → ℝ → ℝ → ℝ) (q : ℝ × F) :
    (slide b H q).1 = q.1 := by
  unfold slide
  split_ifs <;> rfl

/-- Off the open bands the slide is the identity. -/
theorem slide_of_forall_ne (H : Fin n → ℝ → ℝ → ℝ) {q : ℝ × F}
    (hq : ∀ i s t, |t| < 1 → b i (s, t) ≠ q.2) : slide b H q = q := by
  unfold slide
  rw [dif_neg]
  rintro ⟨x, hx, hxq⟩
  exact hq x.1 x.2.1 x.2.2 hx hxq

variable [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- A family of bands has the same values at parameters whose first coordinates differ by an
integer. -/
theorem apply_add_int (hb : IsBandFamily (𝓡∂ 2) b) (i : Fin n) (s t : ℝ) (k : ℤ) :
    b i (s + k, t) = b i (s, t) := by
  have h : Function.Periodic (fun s : ℝ => b i (s, t)) 1 := fun s => hb.2.1 i s t
  have h2 := (h.int_mul k) s
  simpa using h2

/-- On the open bands the slide moves the levels by `H`. -/
theorem slide_apply (hb : IsBandFamily (𝓡∂ 2) b) (H : Fin n → ℝ → ℝ → ℝ) (i : Fin n)
    (u s : ℝ) {t : ℝ} (ht : |t| < 1) : slide b H (u, b i (s, t)) = (u, b i (s, H i u t)) := by
  have h : ∃ x : Fin n × ℝ × ℝ, |x.2.2| < 1 ∧ b x.1 (x.2.1, x.2.2) = b i (s, t) :=
    ⟨(i, s, t), ht, rfl⟩
  unfold slide
  rw [dif_pos h]
  have hx := h.choose_spec
  generalize h.choose = x at hx ⊢
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨h1, h2, k, hk⟩ := hb.2.2.2.1 _ _ _ _ _ _ hx1.le ht.le hx2
  rw [h1, h2]
  change (u, b i (x.2.1, H i u t)) = (u, b i (s, H i u t))
  rw [hk, apply_add_int hb]

/-- A family of maps of the line which are bijective and the identity outside `(-r, r)`, where
`r < 1`, preserves the open interval from `-1` to `1`. -/
theorem abs_lt_one {r : ℝ} (hr : r < 1) {h h' : ℝ → ℝ} (hid : ∀ t, r ≤ |t| → h t = t)
    (hleft : ∀ t, h' (h t) = t) {t : ℝ} (ht : |t| < 1) : |h t| < 1 := by
  by_contra hc
  have h1 : h (h t) = h t := hid _ (hr.le.trans (not_lt.1 hc))
  have h2 : h t = t := by
    have h3 := congrArg h' h1
    rwa [hleft, hleft] at h3
  rw [h2] at hc
  exact hc ht

/-- The slides by two families of maps of the line which are inverse to each other are inverse
to each other. -/
theorem slide_slide (hb : IsBandFamily (𝓡∂ 2) b) (hr : ∀ i, r i < 1)
    (hid : ∀ i u t, r i ≤ |t| → H i u t = t) (hleft : ∀ i u t, H' i u (H i u t) = t)
    (q : ℝ × F) : slide b H' (slide b H q) = q := by
  by_cases h : ∃ i s t, |t| < 1 ∧ b i (s, t) = q.2
  · obtain ⟨i, s, t, ht, hq⟩ := h
    obtain ⟨u, p⟩ := q
    change b i (s, t) = p at hq
    subst hq
    rw [slide_apply hb H i u s ht,
      slide_apply hb H' i u s (abs_lt_one (hr i) (hid i u) (hleft i u) ht), hleft]
  · push Not at h
    rw [slide_of_forall_ne H h, slide_of_forall_ne H' h]

variable [T2Space F] [IsManifold (𝓡∂ 2) ∞ F]

/-- The slide by a smooth family of maps of the line which are the identity outside `(-r, r)`,
where `r < 1`, is smooth. -/
theorem contMDiff_slide (hb : IsBandFamily (𝓡∂ 2) b) (hr : ∀ i, r i < 1)
    (hH : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => H i q.1 q.2)
    (hid : ∀ i u t, r i ≤ |t| → H i u t = t) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) ∞ (slide b H) := by
  intro q
  by_cases h : ∃ i s t, |t| < 1 ∧ b i (s, t) = q.2
  · -- near a point of an open band the slide is read through a local inverse of the band
    obtain ⟨i, s₀, t₀, ht₀, hq⟩ := h
    have hbij : Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (b i) (s₀, t₀)) :=
      ⟨hb.2.2.1 i s₀ t₀ ht₀.le, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := ((show ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) from
          mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (b i) (s₀, t₀)) : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))
        (by simp)).1 (hb.2.2.1 i s₀ t₀ ht₀.le)⟩
    have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (b i) (s₀, t₀) :=
      Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint
        (Eventually.of_forall fun y => (hb.1 i).contMDiffAt) hbij
    set L := hloc.localInverse
    have hLq : L q.2 = (s₀, t₀) := by
      rw [← hq]
      exact hloc.localInverse_left_inv hloc.localInverse_mem_target
    have hqL : q.2 ∈ L.source := by
      rw [← hq]
      exact hloc.localInverse_mem_source
    have hopen : IsOpen {x : ℝ × F | x.2 ∈ L.source ∩ L ⁻¹' {p : ℝ × ℝ | |p.2| < 1}} :=
      (L.toOpenPartialHomeomorph.isOpen_inter_preimage (isOpen_lt
        (continuous_abs.comp continuous_snd) continuous_const)).preimage continuous_snd
    have hmem : q ∈ {x : ℝ × F | x.2 ∈ L.source ∩ L ⁻¹' {p : ℝ × ℝ | |p.2| < 1}} := by
      refine ⟨hqL, ?_⟩
      change |(L q.2).2| < 1
      rw [hLq]
      exact ht₀
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ × ℝ) ∞ (fun x : ℝ × F => L x.2)
        {x : ℝ × F | x.2 ∈ L.source ∩ L ⁻¹' {p : ℝ × ℝ | |p.2| < 1}} :=
      hloc.localInverse_contMDiffOn.comp contMDiffOn_snd fun x hx => hx.1
    have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ × ℝ) ∞
        (fun x : ℝ × F => ((L x.2).1, H i x.1 (L x.2).2))
        {x : ℝ × F | x.2 ∈ L.source ∩ L ⁻¹' {p : ℝ × ℝ | |p.2| < 1}} :=
      (contDiff_fst.contMDiff.comp_contMDiffOn h1).prodMk_space
        ((hH i).contMDiff.comp_contMDiffOn
          (contMDiffOn_fst.prodMk_space (contDiff_snd.contMDiff.comp_contMDiffOn h1)))
    have h3 : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) ∞
        (fun x : ℝ × F => (x.1, b i ((L x.2).1, H i x.1 (L x.2).2)))
        {x : ℝ × F | x.2 ∈ L.source ∩ L ⁻¹' {p : ℝ × ℝ | |p.2| < 1}} :=
      contMDiffOn_fst.prodMk ((hb.1 i).comp_contMDiffOn h2)
    refine (h3.contMDiffAt (hopen.mem_nhds hmem)).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hmem] with x hx
    have h4 : b i ((L x.2).1, (L x.2).2) = x.2 := hloc.localInverse_right_inv hx.1
    have h5 : slide b H (x.1, b i ((L x.2).1, (L x.2).2)) =
        (x.1, b i ((L x.2).1, H i x.1 (L x.2).2)) := slide_apply hb H i x.1 (L x.2).1 hx.2
    rw [h4] at h5
    exact h5
  · -- away from the closed sub-bands the slide is the identity
    push Not at h
    have hK : IsCompact (⋃ i, b i '' (Icc (0 : ℝ) 1 ×ˢ Icc (-r i) (r i))) :=
      isCompact_iUnion fun i => (isCompact_Icc.prod isCompact_Icc).image (hb.1 i).continuous
    have hopen : IsOpen {x : ℝ × F | x.2 ∉ ⋃ i, b i '' (Icc (0 : ℝ) 1 ×ˢ Icc (-r i) (r i))} :=
      hK.isClosed.isOpen_compl.preimage continuous_snd
    have hmem : q ∈ {x : ℝ × F | x.2 ∉ ⋃ i, b i '' (Icc (0 : ℝ) 1 ×ˢ Icc (-r i) (r i))} := by
      intro hq
      obtain ⟨i, hi⟩ := mem_iUnion.1 hq
      obtain ⟨p, hp, hpq⟩ := hi
      exact h i p.1 p.2 (lt_of_le_of_lt (abs_le.2 hp.2) (hr i)) hpq
    refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hmem] with x hx
    by_cases hx' : ∃ i s t, |t| < 1 ∧ b i (s, t) = x.2
    · obtain ⟨i, s, t, ht, hxb⟩ := hx'
      obtain ⟨u, p⟩ := x
      change b i (s, t) = p at hxb
      subst hxb
      rw [slide_apply hb H i u s ht]
      have h6 : r i ≤ |t| := by
        by_contra h7
        refine hx (mem_iUnion.2 ⟨i, (Int.fract s, t), ⟨⟨Int.fract_nonneg s,
          (Int.fract_lt_one s).le⟩, abs_le.1 (not_le.1 h7).le⟩, ?_⟩)
        have h8 := apply_add_int hb i (Int.fract s) t ⌊s⌋
        rw [Int.fract_add_floor] at h8
        exact h8.symm
      rw [hid i u t h6]
      rfl
    · push Not at hx'
      rw [slide_of_forall_ne H hx']
      rfl

/-- Two families of maps of the line which are smooth, inverse to each other and the identity
outside `(-r i, r i)`, where `r i < 1`, the first one starting at the identity, give an isotopy
of the surface which acts on the `i`-th open band by the first family. -/
theorem exists_isotopy_of_levelMaps (hb : IsBandFamily (𝓡∂ 2) b) (hr : ∀ i, r i < 1)
    (hH : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => H i q.1 q.2)
    (hH' : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => H' i q.1 q.2)
    (hid : ∀ i u t, r i ≤ |t| → H i u t = t) (hleft : ∀ i u t, H' i u (H i u t) = t)
    (hright : ∀ i u t, H i u (H' i u t) = t) (h0 : ∀ i t, H i 0 t = t) :
    ∃ Φ : (ℝ × F) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × F),
      (∀ x, (Φ x).1 = x.1) ∧ (∀ p, Φ (0, p) = (0, p)) ∧
      (∀ i u s t, |t| < 1 → Φ (u, b i (s, t)) = (u, b i (s, H i u t))) ∧
      ∀ u p, (∀ i s t, |t| < 1 → b i (s, t) ≠ p) → Φ (u, p) = (u, p) := by
  have hid' : ∀ i u t, r i ≤ |t| → H' i u t = t := fun i u t ht => by
    have h1 := hleft i u t
    rwa [hid i u t ht] at h1
  let Φ : (ℝ × F) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × F) :=
    { toFun := slide b H
      invFun := slide b H'
      left_inv := slide_slide hb hr hid hleft
      right_inv := slide_slide hb hr hid' hright
      contMDiff_toFun := contMDiff_slide hb hr hH hid
      contMDiff_invFun := contMDiff_slide hb hr hH' hid' }
  have hΦ : ∀ x, Φ x = slide b H x := fun x => rfl
  refine ⟨Φ, fun x => ?_, fun p => ?_, fun i u s t ht => ?_, fun u p hp => ?_⟩
  · rw [hΦ, slide_fst]
  · rw [hΦ]
    by_cases h : ∃ i s t, |t| < 1 ∧ b i (s, t) = p
    · obtain ⟨i, s, t, ht, rfl⟩ := h
      rw [slide_apply hb H i 0 s ht, h0]
    · push Not at h
      exact slide_of_forall_ne H h
  · rw [hΦ, slide_apply hb H i u s ht]
  · rw [hΦ]
    exact slide_of_forall_ne H hp

end LevelSlide

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- **Sliding levels.**  Given a family of annuli in a surface and two levels `a i`, `c i`
strictly inside the `i`-th annulus, for every `i`, there are an isotopy `Φ` of the surface and
maps `h i u` of the line such that `Φ` at time `u` moves the point `b i (s, t)` of the `i`-th
open band to `b i (s, h i u t)`, again in the open band, with `h i 1 (a i) = c i`, and is the
identity off the open bands. -/
theorem IsBandFamily.exists_isotopy_slide {n : ℕ} {b : Fin n → ℝ × ℝ → F}
    (hb : IsBandFamily (𝓡∂ 2) b) (a c : Fin n → ℝ) (ha : ∀ i, |a i| < 1)
    (hc : ∀ i, |c i| < 1) :
    ∃ (Φ : (ℝ × F) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × F))
      (h : Fin n → ℝ → ℝ → ℝ),
      (∀ x, (Φ x).1 = x.1) ∧ (∀ p, Φ (0, p) = (0, p)) ∧
      (∀ i u s t, |t| < 1 → Φ (u, b i (s, t)) = (u, b i (s, h i u t))) ∧
      (∀ i u t, |t| < 1 → |h i u t| < 1) ∧ (∀ i, h i 1 (a i) = c i) ∧
      ∀ u p, (∀ i s t, |t| < 1 → b i (s, t) ≠ p) → Φ (u, p) = (u, p) := by
  choose r H H' hr hH hH' hid hleft hright h0 h1 using fun i =>
    LevelSlide.exists_levelMaps (ha i) (hc i)
  obtain ⟨Φ, hΦ1, hΦ0, hΦb, hΦo⟩ :=
    LevelSlide.exists_isotopy_of_levelMaps hb hr hH hH' hid hleft hright h0
  exact ⟨Φ, H, hΦ1, hΦ0, hΦb,
    fun i u t ht => LevelSlide.abs_lt_one (hr i) (hid i u) (hleft i u) ht, h1, hΦo⟩

/-- An isotopy of the surface slides the level `a i` of the `i`-th of a family of annuli in the
surface onto its level `c i`, for all `i` at once; the levels lie strictly inside the annuli. -/
theorem IsBandFamily.exists_isotopy_level {n : ℕ} {τ : Fin n → ℝ × ℝ → F}
    (hτ : IsBandFamily (𝓡∂ 2) τ) (a b : Fin n → ℝ) (ha : ∀ i, |a i| < 1) (hb : ∀ i, |b i| < 1) :
    ∃ Φ : (ℝ × F) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × F),
      (∀ x, (Φ x).1 = x.1) ∧ (∀ p, Φ (0, p) = (0, p)) ∧
      ∀ i, (fun p => (Φ (1, p)).2) '' (range fun s : ℝ => τ i (s, a i)) =
        range fun s : ℝ => τ i (s, b i) := by
  obtain ⟨Φ, h, hΦ1, hΦ0, hΦb, -, h1, -⟩ := hτ.exists_isotopy_slide a b ha hb
  refine ⟨Φ, hΦ1, hΦ0, fun i => ?_⟩
  rw [← range_comp]
  refine congrArg range (funext fun s => ?_)
  change (Φ (1, τ i (s, a i))).2 = τ i (s, b i)
  rw [hΦb i 1 s (a i) (ha i), h1]

/-- An isotopy of the surface carries the level `τ i` of the `i`-th of a family of annuli in the
surface, point by point along the fibres, onto its core, for all `i` at once. -/
theorem exists_isotopy_bandLevel {n : ℕ} {b : Fin n → ℝ × ℝ → F} (hb : IsBandFamily (𝓡∂ 2) b)
    (τ : Fin n → ℝ) (hτ : ∀ i, |τ i| ≤ 1 / 2) :
    ∃ Φ : (ℝ × F) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × F),
      (∀ x, (Φ x).1 = x.1) ∧ (∀ p, Φ (0, p) = (0, p)) ∧
        ∀ i s, (Φ (1, b i (s, τ i))).2 = b i (s, 0) := by
  have hτ1 : ∀ i, |τ i| < 1 := fun i => lt_of_le_of_lt (hτ i) (by norm_num)
  obtain ⟨Φ, h, hΦ1, hΦ0, hΦb, -, h1, -⟩ :=
    hb.exists_isotopy_slide τ (fun _ => 0) hτ1 fun _ => by simp
  refine ⟨Φ, hΦ1, hΦ0, fun i s => ?_⟩
  rw [hΦb i 1 s (τ i) (hτ1 i), h1]

end Skein
