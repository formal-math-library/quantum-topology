/-
Adding a ray to a star in a chart.
-/
import Canon.Lemmas.MarkedSurface.Parallel.FanCone
import Canon.Lemmas.MarkedSurface.GeneralPosition.PlanarHalfPlanar

/-!
# Adding a ray to a star

Let a subset `X` of a Hausdorff space be a star at the point `p` in a planar or a half-planar
chart, and let `A` be an arc from `p` which, near `p`, meets `X` in `p` only.  Then there is a
chart at `p` of the same kind in which `X` is the same star and `A` is one more straight ray.

The initial piece of the arc up to its first exit from a small round disc of the chart and the
radii of the star form a cone of arcs; the cone lemma gives a homeomorphism of the plane which
keeps every radius of the star and carries a radius onto the piece of the arc.  The chart
followed by the inverse of this homeomorphism is restricted to a neighbourhood of `p` which the
rest of the arc does not meet, and rescaled so that its image is the open unit disc.

## Main results

* `MarkedSurface.PlanarAt.exists_star_insert`: the planar chart.
* `MarkedSurface.HalfPlanarAt.exists_star_insert`: the half-planar chart; here the points of the
  arc near `p`, other than `p`, are assumed to have planar charts.
-/

open Set Metric Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

namespace AddRay

/-! ### The first exit of a path from a disc -/

/-- A path in the plane which starts in the open disc of radius `r` about the origin and ends
off it has a first point on the circle of radius `r`. -/
theorem exists_first_exit {g : ℝ → ℂ} {δ r : ℝ} (hδ : 0 ≤ δ) (hg : ContinuousOn g (Icc 0 δ))
    (h0 : ‖g 0‖ < r) (hδr : r ≤ ‖g δ‖) :
    ∃ s ∈ Ioc 0 δ, ‖g s‖ = r ∧ ∀ t ∈ Ico 0 s, ‖g t‖ < r := by
  have hn : ContinuousOn (fun t => ‖g t‖) (Icc 0 δ) := hg.norm
  have hT : IsCompact (Icc 0 δ ∩ (fun t => ‖g t‖) ⁻¹' Ici r) :=
    isCompact_Icc.of_isClosed_subset (hn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
      inter_subset_left
  obtain ⟨s, ⟨⟨hs0, hsδ⟩, hsr⟩, hleast⟩ := hT.exists_isLeast ⟨δ, ⟨hδ, le_rfl⟩, hδr⟩
  have hsr' : r ≤ ‖g s‖ := hsr
  have hlt : ∀ t ∈ Ico 0 s, ‖g t‖ < r := fun t ht => by
    by_contra h
    exact absurd (hleast ⟨⟨ht.1, ht.2.le.trans hsδ⟩, not_lt.1 h⟩) (not_le.2 ht.2)
  have hs_pos : 0 < s := by
    rcases hs0.eq_or_lt with rfl | h
    · exact absurd hsr' (not_le.2 h0)
    · exact h
  refine ⟨s, ⟨hs_pos, hsδ⟩, le_antisymm ?_ hsr', hlt⟩
  obtain ⟨t, ht, htr⟩ :=
    intermediate_value_Icc hs0 (hn.mono (Icc_subset_Icc_right hsδ)) ⟨h0.le, hsr'⟩
  have htr' : ‖g t‖ = r := htr
  have hts : s ≤ t := hleast ⟨⟨ht.1, ht.2.trans hsδ⟩, htr'.ge⟩
  rw [← le_antisymm ht.2 hts, htr']

/-! ### The initial piece of the arc -/

/-- Let `φ` be continuous and injective on a neighbourhood `W` of `p`, with `φ p = 0` and with
the part of `X` in `W` sent to a star, and let `A` be an arc from `p` which meets `X` in `W` in
`p` only.  Then a rescaled image under `φ` of an initial piece of `A` is an arc from the centre
of the unit disc to a point `u` of the unit circle, inside the open disc up to `u`, which meets
the star in the centre only; the rest of `A` is a closed set `C` which misses `p`. -/
theorem exists_arc [T2Space S] {X A W : Set S} {p q : S} {D : Finset ℂ} {φ : S → ℂ}
    (hA : Jordan.IsArc A p q) (hW : W ∈ 𝓝 p) (hφc : ContinuousOn φ W) (hφi : InjOn φ W)
    (hφp : φ p = 0) (hX : ∀ x ∈ W, (x ∈ X ↔ φ x ∈ star D)) (hAX : A ∩ X ∩ W ⊆ {p}) :
    ∃ (r : ℝ) (a : Set ℂ) (u : ℂ) (C : Set S), 0 < r ∧ ‖u‖ = 1 ∧ Jordan.IsArc a 0 u ∧
      a ⊆ ball 0 1 ∪ {u} ∧ a ∩ star D ⊆ {0} ∧ IsClosed C ∧ p ∉ C ∧
      a ⊆ (fun x => r⁻¹ • φ x) '' (A ∩ W) ∧
      ∀ x ∈ W, x ∉ C → (x ∈ A ↔ r⁻¹ • φ x ∈ a) := by
  obtain ⟨γ, hγ, hγi, rfl, rfl, rfl⟩ := hA
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  -- an initial piece of the arc inside `W`
  obtain ⟨ε, hε, hεW⟩ : ∃ ε > 0, ball (0 : ℝ) ε ∩ Icc 0 1 ⊆ γ ⁻¹' W :=
    Metric.mem_nhdsWithin_iff.1 ((hγ 0 h01) hW)
  obtain ⟨δ, hδ0, hδ1, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ < ε :=
    ⟨min (ε / 2) 1, lt_min (half_pos hε) one_pos, min_le_right _ _,
      (min_le_left _ _).trans_lt (half_lt_self hε)⟩
  have hsub : Icc 0 δ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hδ1
  have hδW : ∀ t ∈ Icc 0 δ, γ t ∈ W := fun t ht => hεW
    ⟨by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact ht.2.trans_lt hδε,
      hsub ht⟩
  have hgc : ContinuousOn (fun t => φ (γ t)) (Icc 0 δ) := hφc.comp (hγ.mono hsub) hδW
  have hgi : InjOn (fun t => φ (γ t)) (Icc 0 δ) := fun s hs t ht hst =>
    hγi (hsub hs) (hsub ht) (hφi (hδW s hs) (hδW t ht) hst)
  have hδmem : δ ∈ Icc 0 δ := right_mem_Icc.2 hδ0.le
  have h0mem : (0 : ℝ) ∈ Icc 0 δ := left_mem_Icc.2 hδ0.le
  have hgδ : φ (γ δ) ≠ 0 := fun h => hδ0.ne' (hgi hδmem h0mem (h.trans hφp.symm))
  obtain ⟨r, hr⟩ : ∃ r, r = ‖φ (γ δ)‖ := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ norm_pos_iff.2 hgδ
  -- the first exit from the disc of radius `r`
  obtain ⟨s, ⟨hs0, hsδ⟩, hsr, hlt⟩ :=
    exists_first_exit hδ0.le hgc (by rw [hφp, norm_zero]; exact hr0) hr.le
  have hs1 : s ≤ 1 := hsδ.trans hδ1
  have hsW : ∀ t ∈ Icc 0 s, γ t ∈ W := fun t ht => hδW t ⟨ht.1, ht.2.trans hsδ⟩
  have hrinv : 0 < r⁻¹ := inv_pos.2 hr0
  have harc : Jordan.IsArc ((fun t => r⁻¹ • φ (γ t)) '' Icc 0 s) 0 (r⁻¹ • φ (γ s)) := by
    have h := Jordan.IsArc.of_Icc hs0 (γ := fun t => r⁻¹ • φ (γ t))
      ((hgc.const_smul r⁻¹).mono (Icc_subset_Icc_right hsδ))
      (fun t ht t' ht' h => hgi ⟨ht.1, ht.2.trans hsδ⟩ ⟨ht'.1, ht'.2.trans hsδ⟩
        (smul_right_injective ℂ hrinv.ne' h))
    simp only [hφp, smul_zero] at h
    exact h
  refine ⟨r, (fun t => r⁻¹ • φ (γ t)) '' Icc 0 s, r⁻¹ • φ (γ s), γ '' Icc s 1, hr0, ?_, harc,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [norm_smul, hsr, Real.norm_of_nonneg hrinv.le, inv_mul_cancel₀ hr0.ne']
  · rintro _ ⟨t, ht, rfl⟩
    rcases ht.2.eq_or_lt with rfl | hts
    · exact Or.inr rfl
    · left
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hrinv.le, inv_mul_lt_iff₀ hr0,
        mul_one]
      exact hlt t ⟨ht.1, hts⟩
  · rintro _ ⟨⟨t, ht, rfl⟩, hD⟩
    rw [smul_mem_star_iff hrinv] at hD
    have hp := hAX ⟨⟨mem_image_of_mem γ ⟨ht.1, ht.2.trans hs1⟩, (hX _ (hsW t ht)).2 hD⟩,
      hsW t ht⟩
    rw [mem_singleton_iff] at hp ⊢
    change r⁻¹ • φ (γ t) = 0
    rw [hp, hφp, smul_zero]
  · exact (isCompact_Icc.image_of_continuousOn
      (hγ.mono (Icc_subset_Icc_left hs0.le))).isClosed
  · rintro ⟨t, ht, htp⟩
    rw [hγi ⟨hs0.le.trans ht.1, ht.2⟩ h01 htp] at ht
    exact absurd ht.1 (not_le.2 hs0)
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨γ t, ⟨mem_image_of_mem γ ⟨ht.1, ht.2.trans hs1⟩, hsW t ht⟩, rfl⟩
  · intro x hxW hxC
    constructor
    · rintro ⟨t, ht, rfl⟩
      have hts : t ≤ s := by
        by_contra h
        exact hxC ⟨t, ⟨(not_le.1 h).le, ht.2⟩, rfl⟩
      exact ⟨t, ⟨ht.1, hts⟩, rfl⟩
    · rintro ⟨t, ht, hxt⟩
      have h1 : φ (γ t) = φ x := smul_right_injective ℂ hrinv.ne' hxt
      rw [← hφi (hsW t ht) hxW h1]
      exact mem_image_of_mem γ ⟨ht.1, ht.2.trans hs1⟩

/-! ### The chart -/

/-- An open partial homeomorphism restricted to the preimage of an open set `O` which lies in
the image of a subset `W` of its source: the image of the restriction is `O`, and its source
lies in `W`. -/
theorem exists_restr {T : Type*} [TopologicalSpace T] (f : OpenPartialHomeomorph S T)
    {W : Set S} {O : Set T} (hO : IsOpen O) (hOW : O ⊆ f '' (f.source ∩ W)) :
    ∃ e : OpenPartialHomeomorph S T, e.source ⊆ f.source ∩ W ∧ e.target = O ∧
      (∀ x, e x = f x) ∧ ∀ x ∈ f.source, f x ∈ O → x ∈ e.source := by
  have hs : IsOpen (f.source ∩ f ⁻¹' O) := f.isOpen_inter_preimage hO
  have hsrc : (f.restr (f.source ∩ f ⁻¹' O)).source = f.source ∩ f ⁻¹' O := by
    rw [f.restr_source' _ hs, ← inter_assoc, inter_self]
  refine ⟨f.restr (f.source ∩ f ⁻¹' O), ?_, ?_, fun x => rfl, ?_⟩
  · rw [hsrc]
    rintro x ⟨hx, hxO⟩
    obtain ⟨y, hy, hyx⟩ := hOW hxO
    rw [← f.injOn hy.1 hx hyx]
    exact hy
  · rw [OpenPartialHomeomorph.restr_target, hs.interior_eq]
    ext z
    constructor
    · rintro ⟨hz, -, hzO⟩
      rwa [mem_preimage, f.right_inv hz] at hzO
    · intro hz
      obtain ⟨y, hy, rfl⟩ := hOW hz
      refine ⟨f.map_source hy.1, ?_, ?_⟩
      · rw [f.left_inv hy.1]
        exact hy.1
      · rw [f.left_inv hy.1]
        exact hz
  · intro x hx hxO
    rw [hsrc]
    exact ⟨hx, hxO⟩

/-- The chart with one more ray, for a chart `e₀` into a model `T` which is mapped into the
plane by `c`: the plane itself, or the closed upper half-plane.  The data are the output of
`MarkedSurface.AddRay.exists_arc` for the map `c ∘ e₀` and a homeomorphism `Ψ` of the model
which acts in the plane as the rescaling by `r⁻¹` followed by a map `G` which fixes the origin,
preserves the open unit disc and the star in it, and sends the arc `a` onto the radius to
`u`. -/
theorem exists_chart {T : Type*} [TopologicalSpace T] {c : T → ℂ} (hc : Continuous c)
    (hbase : ∀ O : Set T, IsOpen O → ∀ t ∈ O, c t = 0 → ∃ ε > 0, ∀ t', ‖c t'‖ < ε → t' ∈ O)
    (hscale : ∀ ρ : ℝ, 0 < ρ → ∃ σ : T ≃ₜ T, ∀ t, c (σ t) = ρ⁻¹ • c t)
    {X A U C : Set S} {p : S} {D : Finset ℂ} (e₀ : OpenPartialHomeomorph S T)
    (hp : p ∈ e₀.source) (hp0 : c (e₀ p) = 0)
    (hX : ∀ x ∈ e₀.source, (x ∈ X ↔ c (e₀ x) ∈ star D)) (hU : U ∈ 𝓝 p)
    {r : ℝ} {a : Set ℂ} {u : ℂ} (hr : 0 < r) (hu : ‖u‖ = 1) (hC : IsClosed C) (hpC : p ∉ C)
    (hAa : ∀ x ∈ e₀.source ∩ U, x ∉ C → (x ∈ A ↔ r⁻¹ • c (e₀ x) ∈ a))
    (Ψ : T ≃ₜ T) {G : ℂ → ℂ} (hΨ : ∀ t, c (Ψ t) = G (r⁻¹ • c t)) (hG0 : G 0 = 0)
    (hG1 : ∀ z, ‖z‖ < 1 → ‖G z‖ < 1) (hGD : ∀ z, ‖z‖ < 1 → (G z ∈ star D ↔ z ∈ star D))
    (hGa : ∀ z, G z ∈ segment ℝ 0 u ↔ z ∈ a) :
    ∃ e : OpenPartialHomeomorph S T, p ∈ e.source ∧ c (e p) = 0 ∧ e.source ⊆ U ∧
      e.target = {t | ‖c t‖ < 1} ∧ (∀ x ∈ e.source, (x ∈ X ↔ c (e x) ∈ star D)) ∧
      ∀ x ∈ e.source, (x ∈ A ↔ c (e x) ∈ star {u}) := by
  have hrinv : 0 < r⁻¹ := inv_pos.2 hr
  -- the chart followed by `Ψ`, on a neighbourhood `V` of `p`
  obtain ⟨f₁, hf₁⟩ : ∃ f₁ : OpenPartialHomeomorph S T, f₁ = e₀.transHomeomorph Ψ := ⟨_, rfl⟩
  have hf₁s : f₁.source = e₀.source := by rw [hf₁]; rfl
  have hf₁a : ∀ x, c (f₁ x) = G (r⁻¹ • c (e₀ x)) := fun x => by rw [hf₁]; exact hΨ (e₀ x)
  obtain ⟨V, hVdef⟩ : ∃ V : Set S,
      V = (e₀.source ∩ e₀ ⁻¹' {t | ‖c t‖ < r}) ∩ (interior U ∩ Cᶜ) := ⟨_, rfl⟩
  have hVo : IsOpen V := by
    rw [hVdef]
    exact (e₀.isOpen_inter_preimage (isOpen_lt hc.norm continuous_const)).inter
      (isOpen_interior.inter hC.isOpen_compl)
  have hVs : V ⊆ f₁.source := by
    rw [hVdef, hf₁s]
    exact fun x hx => hx.1.1
  have hpV : p ∈ V := by
    rw [hVdef]
    refine ⟨⟨hp, ?_⟩, mem_interior_iff_mem_nhds.2 hU, hpC⟩
    change ‖c (e₀ p)‖ < r
    rw [hp0, norm_zero]
    exact hr
  have hp1 : c (f₁ p) = 0 := by rw [hf₁a, hp0, smul_zero, hG0]
  -- a round disc in the image, rescaled to the unit disc
  obtain ⟨ε, hε, hεO⟩ := hbase (f₁ '' V) (f₁.isOpen_image_of_subset_source hVo hVs) (f₁ p)
    (mem_image_of_mem f₁ hpV) hp1
  have hεinv : 0 < ε⁻¹ := inv_pos.2 hε
  obtain ⟨σ, hσ⟩ := hscale ε hε
  obtain ⟨f, hf⟩ : ∃ f : OpenPartialHomeomorph S T, f = f₁.transHomeomorph σ := ⟨_, rfl⟩
  have hfs : f.source = f₁.source := by rw [hf]; rfl
  have hfa : ∀ x, c (f x) = ε⁻¹ • c (f₁ x) := fun x => by rw [hf]; exact hσ (f₁ x)
  have hfσ : ∀ x, f x = σ (f₁ x) := fun x => by rw [hf]; rfl
  obtain ⟨e, hes, het, hea, hmem⟩ := exists_restr f (W := V) (O := {t | ‖c t‖ < 1})
    (isOpen_lt hc.norm continuous_const) (by
      intro t ht
      have h1 : c t = ε⁻¹ • c (σ.symm t) := by rw [← hσ, σ.apply_symm_apply]
      have h2 : ‖c (σ.symm t)‖ < ε := by
        have h3 : ‖c t‖ < 1 := ht
        rw [h1, norm_smul, Real.norm_of_nonneg hεinv.le, inv_mul_lt_iff₀ hε, mul_one] at h3
        exact h3
      obtain ⟨x, hx, hxt⟩ := hεO _ h2
      exact ⟨x, ⟨hfs ▸ hVs hx, hx⟩, by rw [hfσ, hxt, σ.apply_symm_apply]⟩)
  have hec : ∀ x, c (e x) = ε⁻¹ • G (r⁻¹ • c (e₀ x)) := fun x => by rw [hea, hfa, hf₁a]
  have hV : ∀ x ∈ e.source, x ∈ V := fun x hx => (hes hx).2
  have hnorm : ∀ x ∈ V, ‖r⁻¹ • c (e₀ x)‖ < 1 := fun x hx => by
    rw [hVdef] at hx
    rw [norm_smul, Real.norm_of_nonneg hrinv.le, inv_mul_lt_iff₀ hr, mul_one]
    exact hx.1.2
  refine ⟨e, hmem p (hfs ▸ hVs hpV) ?_, ?_, fun x hx => ?_, het, fun x hx => ?_, fun x hx => ?_⟩
  · change ‖c (f p)‖ < 1
    rw [hfa, hp1, smul_zero, norm_zero]
    exact one_pos
  · rw [hea, hfa, hp1, smul_zero]
  · have h := hV x hx
    rw [hVdef] at h
    exact interior_subset h.2.1
  · have h := hV x hx
    have hxs : x ∈ e₀.source := by
      rw [hVdef] at h
      exact h.1.1
    rw [hec, smul_mem_star_iff hεinv, hGD _ (hnorm x h), smul_mem_star_iff hrinv]
    exact hX x hxs
  · have h := hV x hx
    have hxs : x ∈ e₀.source ∩ U ∧ x ∉ C := by
      rw [hVdef] at h
      exact ⟨⟨h.1.1, interior_subset h.2.1⟩, h.2.2⟩
    have h1 := mem_star_singleton_iff_mem_segment one_pos hu (hG1 _ (hnorm x h))
    rw [inv_one, one_smul] at h1
    rw [hec, smul_mem_star_iff hεinv, h1, hGa]
    exact hAa x hxs.1 hxs.2

/-- A homeomorphism of the plane that fixes every point off the open unit disc maps the open
unit disc into itself. -/
theorem norm_lt_one_of_fix {G : ℂ ≃ₜ ℂ} (hG : ∀ z : ℂ, 1 ≤ ‖z‖ → G z = z) {z : ℂ}
    (hz : ‖z‖ < 1) : ‖G z‖ < 1 := by
  by_contra h
  have h1 : G (G z) = G z := hG _ (not_lt.1 h)
  rw [G.injective h1] at h
  exact h hz

end AddRay

open AddRay

/-- **Adding a ray to a star, planar chart.**  Let `X` be a star at `p` in a planar chart, with
unit directions `D`, and let `A` be an arc from `p` which meets `X` in a neighbourhood `U` of
`p` in `p` only.  Then there are a planar chart at `p`, with domain in `U` and with image the
open unit disc, and a unit direction `u` not in `D`, such that in this chart `X` is the star on
`D` and `A` is the ray in the direction `u`. -/
theorem PlanarAt.exists_star_insert [T2Space S] {X A U : Set S} {p q : S} {D : Finset ℂ}
    (hX : PlanarAt X p (star D)) (hD : ∀ u ∈ D, ‖u‖ = 1) (hA : Jordan.IsArc A p q)
    (hU : U ∈ 𝓝 p) (hAX : A ∩ X ∩ U ⊆ {p}) :
    ∃ (e : OpenPartialHomeomorph S ℂ) (u : ℂ), p ∈ e.source ∧ e p = 0 ∧ e.source ⊆ U ∧
      e.target = ball 0 1 ∧ ‖u‖ = 1 ∧ u ∉ D ∧
      (∀ x ∈ e.source, (x ∈ X ↔ e x ∈ star D)) ∧
      ∀ x ∈ e.source, (x ∈ A ↔ e x ∈ star {u}) := by
  obtain ⟨e₀, hp, hp0, hX'⟩ := hX
  rw [image_inter_source_eq_iff] at hX'
  obtain ⟨r, a, u, C, hr, hu, ha, hball, haD, hC, hpC, -, hAa⟩ :=
    exists_arc hA (Filter.inter_mem (e₀.open_source.mem_nhds hp) hU)
      (e₀.continuousOn.mono inter_subset_left) (e₀.injOn.mono inter_subset_left) hp0
      (fun x hx => hX' x hx.1) (fun x hx => hAX ⟨hx.1, hx.2.2⟩)
  obtain ⟨G, hG0, hGfix, hGD, hGa⟩ := exists_homeomorph_straighten hD one_pos ha hu hball haD
  have hrne : r⁻¹ ≠ 0 := inv_ne_zero hr.ne'
  obtain ⟨e, hpe, hpe0, heU, het, heX, heA⟩ := exists_chart (c := fun z : ℂ => z) continuous_id
    (fun O hO t ht ht0 => by
      obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO t ht
      have ht0' : t = 0 := ht0
      exact ⟨ε, hε, fun t' ht' => hεO (by rw [mem_ball, ht0', dist_zero_right]; exact ht')⟩)
    (fun ρ hρ => ⟨Homeomorph.smulOfNeZero ρ⁻¹ (inv_ne_zero hρ.ne'), fun t => rfl⟩)
    e₀ hp hp0 hX' hU hr hu hC hpC hAa ((Homeomorph.smulOfNeZero r⁻¹ hrne).trans G) (G := G)
    (fun t => rfl) hG0 (fun z hz => norm_lt_one_of_fix hGfix hz) hGD hGa
  refine ⟨e, u, hpe, hpe0, heU, ?_, hu, ?_, heX, heA⟩
  · rw [het]
    ext z
    exact mem_ball_zero_iff.symm
  · intro huD
    have h0 : u = 0 :=
      haD ⟨ha.right_mem, mem_star_of_mem_segment huD (right_mem_segment ℝ 0 u)⟩
    rw [h0, norm_zero] at hu
    exact zero_ne_one hu

/-- **Adding a ray to a star, half-planar chart.**  Let `X` be a star at `p` in a half-planar
chart, with unit directions `D` which point into the open half-plane, and let `A` be an arc
from `p` which meets `X` in a neighbourhood `U` of `p` in `p` only, and whose points in `U`
other than `p` have planar charts.  Then there are a half-planar chart at `p`, with domain in
`U` and with image the open unit half disc, and a unit direction `u` not in `D` which points
into the open half-plane, such that in this chart `X` is the star on `D` and `A` is the ray in
the direction `u`. -/
theorem HalfPlanarAt.exists_star_insert [T2Space S] {X A U : Set S} {p q : S} {D : Finset ℂ}
    (hX : HalfPlanarAt X p (star D)) (hD : ∀ u ∈ D, ‖u‖ = 1) (hD' : ∀ u ∈ D, 0 < u.im)
    (hA : Jordan.IsArc A p q) (hU : U ∈ 𝓝 p) (hAX : A ∩ X ∩ U ⊆ {p})
    (hAp : ∀ x ∈ A ∩ U, x ≠ p → ∃ f : OpenPartialHomeomorph S ℂ, x ∈ f.source) :
    ∃ (e : OpenPartialHomeomorph S halfPlane) (u : ℂ), p ∈ e.source ∧ (e p : ℂ) = 0 ∧
      e.source ⊆ U ∧ e.target = {z : halfPlane | ‖(z : ℂ)‖ < 1} ∧ ‖u‖ = 1 ∧ 0 < u.im ∧ u ∉ D ∧
      (∀ x ∈ e.source, (x ∈ X ↔ (e x : ℂ) ∈ star D)) ∧
      ∀ x ∈ e.source, (x ∈ A ↔ (e x : ℂ) ∈ star {u}) := by
  obtain ⟨e₀, hp, hp0, hX'⟩ := hX
  rw [image_inter_source_eq_iff] at hX'
  have hX'' : ∀ x ∈ e₀.source, (x ∈ X ↔ (e₀ x : ℂ) ∈ star D) := hX'
  obtain ⟨r, a, u, C, hr, hu, ha, hball, haD, hC, hpC, haA, hAa⟩ :=
    exists_arc (φ := fun x => (e₀ x : ℂ)) hA
      (Filter.inter_mem (e₀.open_source.mem_nhds hp) hU)
      (continuous_subtype_val.comp_continuousOn (e₀.continuousOn.mono inter_subset_left))
      (fun x hx y hy hxy => e₀.injOn hx.1 hy.1 (Subtype.ext hxy)) hp0
      (fun x hx => hX'' x hx.1) (fun x hx => hAX ⟨hx.1, hx.2.2⟩)
  have hrinv : 0 < r⁻¹ := inv_pos.2 hr
  -- the arc lies in the open upper half-plane
  have him : ∀ z ∈ a, z ≠ 0 → 0 < z.im := by
    intro z hz hz0
    obtain ⟨x, ⟨hxA, hxe, hxU⟩, rfl⟩ := haA hz
    have hxp : x ≠ p := fun h => hz0 (by
      change r⁻¹ • (e₀ x : ℂ) = 0
      rw [h, hp0, smul_zero])
    obtain ⟨f, hxf⟩ := hAp x ⟨hxA, hxU⟩ hxp
    have hpos : 0 < (e₀ x : ℂ).im := by
      refine lt_of_le_of_ne (e₀ x).2 fun h0 => ?_
      -- the picture of the common domain of the two charts, moved to the origin
      refine not_subset_halfPlane_of_isOpen
        ((isOpen_image_halfPlane_of_charts f e₀).preimage
          (continuous_add_const (e₀ x : ℂ))) ?_ ?_
      · rw [mem_preimage, zero_add]
        exact ⟨x, ⟨hxe, hxf⟩, rfl⟩
      · rintro z ⟨y, -, hy⟩
        have hy' : ((e₀ y : halfPlane) : ℂ) = z + (e₀ x : ℂ) := hy
        have h1 : 0 ≤ (z + (e₀ x : ℂ)).im := hy' ▸ (e₀ y).2
        rwa [Complex.add_im, ← h0, add_zero] at h1
    change 0 < (r⁻¹ • (e₀ x : ℂ)).im
    rw [Complex.smul_im]
    exact mul_pos hrinv hpos
  have hu0 : u ≠ 0 := fun h => by
    rw [h, norm_zero] at hu
    exact zero_ne_one hu
  obtain ⟨G, hGfix, hGD, hGa⟩ :=
    exists_homeomorph_straighten_half hD hD' one_pos ha hu hball haD him
  have hG0 : G 0 = 0 := hGfix 0 (Or.inr (by simp))
  have hGim : ∀ z : ℂ, 0 ≤ z.im ↔ 0 ≤ (G z).im := fun z => by
    constructor
    · intro h
      by_contra hz
      have h1 := hGfix (G z) (Or.inr (not_le.1 hz).le)
      rw [G.injective h1] at hz
      exact hz h
    · intro h
      by_contra hz
      rw [hGfix z (Or.inr (not_le.1 hz).le)] at h
      exact hz h
  have hsmul : ∀ ρ : ℝ, 0 < ρ → ∀ z : ℂ, z ∈ halfPlane ↔ ρ⁻¹ • z ∈ halfPlane :=
    fun ρ hρ z => by
      change 0 ≤ z.im ↔ 0 ≤ (ρ⁻¹ • z).im
      rw [Complex.smul_im, smul_eq_mul]
      exact (mul_nonneg_iff_of_pos_left (inv_pos.2 hρ)).symm
  obtain ⟨e, hpe, hpe0, heU, het, heX, heA⟩ :=
    exists_chart (c := fun z : halfPlane => (z : ℂ)) continuous_subtype_val
      (fun O hO t ht ht0 => by
        obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO t ht
        refine ⟨ε, hε, fun t' ht' => hεO ?_⟩
        have ht0' : (t : ℂ) = 0 := ht0
        rw [mem_ball, Subtype.dist_eq, ht0', dist_zero_right]
        exact ht')
      (fun ρ hρ => ⟨(Homeomorph.smulOfNeZero ρ⁻¹ (inv_ne_zero hρ.ne')).subtype
        (p := (· ∈ halfPlane)) (q := (· ∈ halfPlane)) (hsmul ρ hρ), fun t => rfl⟩)
      e₀ hp hp0 hX'' hU hr hu hC hpC hAa
      (((Homeomorph.smulOfNeZero r⁻¹ hrinv.ne').trans G).subtype
        (p := (· ∈ halfPlane)) (q := (· ∈ halfPlane))
        (fun z => (hsmul r hr z).trans (hGim _)))
      (G := G) (fun t => rfl) hG0
      (fun z hz => norm_lt_one_of_fix (fun w hw => hGfix w (Or.inl hw)) hz) hGD hGa
  refine ⟨e, u, hpe, hpe0, heU, het, hu, him u ha.right_mem hu0, fun huD => ?_, heX, heA⟩
  exact hu0 (haD ⟨ha.right_mem, mem_star_of_mem_segment huD (right_mem_segment ℝ 0 u)⟩)

end MarkedSurface
