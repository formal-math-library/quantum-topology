/-
An arc from the centre of a star chart is a ray of the star near the centre.
-/
import Canon.MarkedSurface.CurveDiagram
import Canon.Lemmas.Jordan.Arc
import Mathlib.Topology.Separation.Lemmas

/-!
# An arc from the centre of a star chart

At a marked point a curve diagram is a star in a chart: finitely many rays from the origin, in
the plane or in the closed upper half-plane.  An arc of the diagram that starts at the marked
point is one of these rays near the point (`MarkedSurface.exists_ray_of_isArc`): the picture of
the arc without its origin is connected and misses the origin, so it stays on one ray, and it
covers an initial piece of that ray by the intermediate value theorem, while the rest of the arc
stays away from the marked point (`MarkedSurface.exists_pos_forall_norm_lt_mem`).

The charts take values in a space `Y` with an embedding `c` into the plane: the plane itself,
or the closed upper half-plane with its inclusion.
-/

open Topology Metric Set

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- Points of the domain of a chart whose pictures are close to the picture of `a` are close to
`a`. -/
theorem exists_pos_forall_norm_lt_mem {Y : Type*} [TopologicalSpace Y] {c : Y → ℂ}
    (hc : IsEmbedding c) (e : OpenPartialHomeomorph S Y) {a : S} (hae : a ∈ e.source)
    {N : Set S} (hN : N ∈ 𝓝 a) :
    ∃ r > 0, ∀ x ∈ e.source, ‖c (e x) - c (e a)‖ < r → x ∈ N := by
  have hopen : IsOpen (e '' (interior N ∩ e.source)) :=
    e.isOpen_image_of_subset_source (isOpen_interior.inter e.open_source) inter_subset_right
  obtain ⟨W, hW, hWeq⟩ := hc.isInducing.isOpen_iff.1 hopen
  have haW : e a ∈ c ⁻¹' W :=
    hWeq ▸ mem_image_of_mem e ⟨mem_interior_iff_mem_nhds.2 hN, hae⟩
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 hW _ haW
  refine ⟨r, hr, fun x hx hxr => ?_⟩
  have h1 : e x ∈ c ⁻¹' W := hrW (by rwa [mem_ball, dist_eq_norm])
  rw [hWeq] at h1
  obtain ⟨x', ⟨hx'N, hx'⟩, hxx'⟩ := h1
  rw [← e.injOn hx' hx hxx']
  exact interior_subset hx'N

/-- Let `A` be an arc from `a`, and let a chart at `a` with values in `Y`, followed by the
embedding `c` of `Y` in the plane, send `a` to `0` and the part of `A` in its domain into the
star with directions `dirs`.  Then near `a` the arc is one ray of the star. -/
theorem exists_ray_of_isArc [T2Space S] {Y : Type*} [TopologicalSpace Y] {c : Y → ℂ}
    (hc : IsEmbedding c) (e : OpenPartialHomeomorph S Y) {a q : S} (hae : a ∈ e.source)
    (ha0 : c (e a) = 0) {A : Set S} (hA : Jordan.IsArc A a q) {dirs : Finset ℂ}
    (hd : ∀ u ∈ dirs, ‖u‖ = 1) (hsub : ∀ x ∈ A ∩ e.source, c (e x) ∈ star dirs) :
    ∃ w ∈ dirs, ∃ r > 0, ∀ x ∈ e.source, ‖c (e x)‖ < r → (x ∈ A ↔ c (e x) ∈ star {w}) := by
  obtain ⟨γ, hγ, hinj, rfl, hγ0, -⟩ := hA
  -- an initial piece of the arc lies in the domain of the chart
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hnhds : γ ⁻¹' e.source ∈ 𝓝[Icc 0 1] (0 : ℝ) :=
    (hγ 0 h0mem).preimage_mem_nhdsWithin (e.open_source.mem_nhds (by rwa [hγ0]))
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhdsWithin_iff.1 hnhds
  obtain ⟨t₀, ht₀, ht₀1, ht₀ε⟩ : ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧ t₀ < ε :=
    ⟨min (ε / 2) 1, lt_min (by linarith) one_pos, min_le_right _ _,
      (min_le_left _ _).trans_lt (by linarith)⟩
  have hI : Icc 0 t₀ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl ht₀1
  have hsrc : ∀ t ∈ Icc 0 t₀, γ t ∈ e.source := fun t ht => hεsub ⟨by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2.trans_lt ht₀ε, hI ht⟩
  -- the picture `f` of the initial piece: it vanishes at `0` only and stays in the star
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℂ, ∀ t, f t = c (e (γ t)) := ⟨_, fun _ => rfl⟩
  have hfc : ContinuousOn f (Icc 0 t₀) := by
    rw [funext hf]
    exact hc.continuous.comp_continuousOn (e.continuousOn.comp (hγ.mono hI) hsrc)
  have hf0 : f 0 = 0 := by rw [hf, hγ0, ha0]
  have hfne : ∀ t ∈ Ioc 0 t₀, f t ≠ 0 := by
    intro t ht h
    have ht' : t ∈ Icc 0 t₀ := ⟨ht.1.le, ht.2⟩
    rw [hf, ← ha0] at h
    have h1 : γ t = a := e.injOn (hsrc t ht') hae (hc.injective h)
    exact ht.1.ne' (hinj (hI ht') h0mem (h1.trans hγ0.symm))
  have hfstar : ∀ t ∈ Icc 0 t₀, f t ∈ star dirs := fun t ht => by
    rw [hf]
    exact hsub _ ⟨mem_image_of_mem γ (hI ht), hsrc t ht⟩
  -- the direction of `f` is constant
  have hdir : ∀ t ∈ Ioc 0 t₀, f t / (‖f t‖ : ℂ) ∈ (dirs : Set ℂ) := by
    intro t ht
    obtain ⟨u, hu, s, hs, hfs⟩ := hfstar t ⟨ht.1.le, ht.2⟩
    have hs0 : s ≠ 0 := fun h => hfne t ht (by rw [hfs, h, Complex.ofReal_zero, zero_mul])
    have hnorm : ‖f t‖ = s := by
      rw [hfs, norm_mul, hd u hu, mul_one, Complex.norm_real, Real.norm_of_nonneg hs]
    rw [hnorm, hfs, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hs0)]
    exact hu
  have hpre : IsPreconnected ((fun t => f t / (‖f t‖ : ℂ)) '' Ioc 0 t₀) :=
    isPreconnected_Ioc.image _ (ContinuousOn.div (hfc.mono Ioc_subset_Icc_self)
      (Complex.continuous_ofReal.comp_continuousOn (hfc.mono Ioc_subset_Icc_self).norm)
      fun t ht => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hfne t ht)))
  have hsubs : ((fun t => f t / (‖f t‖ : ℂ)) '' Ioc 0 t₀).Subsingleton :=
    dirs.finite_toSet.countable.isTotallyDisconnected _ (image_subset_iff.2 hdir) hpre
  have ht₀mem : t₀ ∈ Ioc 0 t₀ := ⟨ht₀, le_rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = f t₀ / (‖f t₀‖ : ℂ) := ⟨_, rfl⟩
  have hwd : w ∈ dirs := hw ▸ hdir t₀ ht₀mem
  have hfw : ∀ t ∈ Icc 0 t₀, f t = (‖f t‖ : ℂ) * w := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h, hf0, norm_zero, Complex.ofReal_zero, zero_mul]
    · have h1 : f t / (‖f t‖ : ℂ) = w := by
        rw [hw]
        exact hsubs (mem_image_of_mem _ ⟨h, ht.2⟩) (mem_image_of_mem _ ht₀mem)
      rw [← h1, mul_div_cancel₀ _
        (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hfne t ⟨h, ht.2⟩)))]
  -- the norm of `f` takes all small values
  have hivt : Icc 0 ‖f t₀‖ ⊆ (fun t => ‖f t‖) '' Icc 0 t₀ := by
    have h1 := intermediate_value_Icc ht₀.le hfc.norm
    rwa [hf0, norm_zero] at h1
  -- the rest of the arc stays away from `a`
  have hN : (γ '' Icc t₀ 1)ᶜ ∈ 𝓝 a := by
    refine IsOpen.mem_nhds (isCompact_Icc.image_of_continuousOn
      (hγ.mono (Icc_subset_Icc ht₀.le le_rfl))).isClosed.isOpen_compl ?_
    rintro ⟨t, ht, hta⟩
    have h1 : t = 0 := hinj ⟨ht₀.le.trans ht.1, ht.2⟩ h0mem (hta.trans hγ0.symm)
    linarith [ht.1]
  obtain ⟨r₁, hr₁, hr₁N⟩ := exists_pos_forall_norm_lt_mem hc e hae hN
  refine ⟨w, hwd, min r₁ ‖f t₀‖, lt_min hr₁ (norm_pos_iff.2 (hfne t₀ ht₀mem)),
    fun x hx hxr => ?_⟩
  have hxr₁ : ‖c (e x)‖ < r₁ := hxr.trans_le (min_le_left _ _)
  have hxs : ‖c (e x)‖ < ‖f t₀‖ := hxr.trans_le (min_le_right _ _)
  constructor
  · rintro ⟨t, ht, rfl⟩
    have htt : t < t₀ := by
      by_contra hcon
      exact hr₁N _ hx (by rwa [ha0, sub_zero]) (mem_image_of_mem γ ⟨not_lt.1 hcon, ht.2⟩)
    have h1 := hfw t ⟨ht.1, htt.le⟩
    rw [hf] at h1
    exact ⟨w, Finset.mem_singleton_self w, ‖c (e (γ t))‖, norm_nonneg _, h1⟩
  · rintro ⟨u, hu, s, hs, hxs'⟩
    rw [Finset.mem_singleton] at hu
    subst hu
    have hnorm : ‖c (e x)‖ = s := by
      rw [hxs', norm_mul, hd _ hwd, mul_one, Complex.norm_real, Real.norm_of_nonneg hs]
    obtain ⟨t, ht, hts⟩ := hivt ⟨hs, by rw [← hnorm]; exact hxs.le⟩
    have hts' : ‖f t‖ = s := hts
    have h1 : c (e (γ t)) = c (e x) := by rw [← hf, hfw t ht, hts', hxs']
    have h2 : γ t = x := e.injOn (hsrc t ht) hx (hc.injective h1)
    exact h2 ▸ mem_image_of_mem γ (hI ht)

end MarkedSurface
