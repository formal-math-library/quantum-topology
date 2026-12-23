/-
Models for the circles of a fibred band.
-/
import Canon.Lemmas.NormalSurfaces.TorusFamily.FibredGluing
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue

/-!
# Models for a fibred band

A fibred disc times the circle is a fibred solid torus; an interval of the edge of the half plane
thickens into it, folded onto a quadrant at an end.

## Main results

* `NormalSurfaces.AnnulusCut.exists_nhds_of_disc`: a fibred disc times the circle is a model.
* `NormalSurfaces.AnnulusCut.exists_edgeFold`: the thickened interval.
-/

noncomputable section

open Set Function Topology Metric Filter Manifold3 NormalSurfaces.TorusFamily
open scoped unitInterval

namespace NormalSurfaces.AnnulusCut

variable {X : Type} [TopologicalSpace X]

/-- A convex body of the plane times the circle, embedded with its circles as classes and with
its image a neighbourhood of one of them, is a fibred solid torus around that class. -/
theorem exists_nhds_of_disc [T2Space X] {r : Setoid X} {D : Set ℂ} (hD : IsCompact D)
    (hconv : Convex ℝ D) (hint : (interior D).Nonempty) {f : D × Circle → X} (hf : Continuous f)
    (hi : Injective f) (hr : ∀ a y, r (f a) y ↔ ∃ θ, y = f (a.1, θ)) (a₀ : D × Circle)
    (hnhds : ∀ θ, range f ∈ 𝓝 (f (a₀.1, θ))) :
    ∃ (N : Set X) (p q : ℤ) (e : N ≃ₜ closedBall (0 : ℂ) 1 × Circle),
      N ∈ 𝓝ˢ {y | r y (f a₀)} ∧ (∀ a ∈ N, ∀ b, r a b → b ∈ N) ∧ IsCoprime p q ∧
        q ≠ 0 ∧ ∀ a b : N, r a b ↔ (fibredSolidTorus p q).r (e a) (e b) := by
  have : CompactSpace D := isCompact_iff_compactSpace.1 hD
  obtain ⟨g, -, hg, -⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hint hD.isBounded
  rw [hD.isClosed.closure_eq] at hg
  let d : D ≃ₜ closedBall (0 : ℂ) 1 := (g.image D).trans (Homeomorph.setCongr hg)
  have he := hf.isClosedEmbedding hi
  refine ⟨range f, 0, 1,
    he.isEmbedding.toHomeomorph.symm.trans (d.prodCongr (Homeomorph.refl Circle)),
    mem_nhdsSet_iff_forall.2 fun y hy => ?_, ?_, isCoprime_one_right, one_ne_zero, fun a b => ?_⟩
  · obtain ⟨θ, rfl⟩ := (hr _ _).1 (r.symm hy)
    exact hnhds θ
  · rintro _ ⟨a, rfl⟩ y hy
    obtain ⟨θ, rfl⟩ := (hr _ _).1 hy
    exact mem_range_self _
  · obtain ⟨a, rfl⟩ := he.isEmbedding.toHomeomorph.surjective a
    obtain ⟨b, rfl⟩ := he.isEmbedding.toHomeomorph.surjective b
    simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply,
      IsEmbedding.toHomeomorph_apply_coe]
    refine (hr a (f b)).trans ⟨?_, ?_⟩
    · rintro ⟨θ, hθ⟩
      obtain rfl := hi hθ
      exact ⟨θ / a.2, by simp, by simp⟩
    · rintro ⟨η, h, -⟩
      refine ⟨b.2, congrArg f (Prod.ext (d.injective (Subtype.ext ?_)) rfl)⟩
      simpa using h

/-- A rectangle of the plane is convex. -/
theorem convex_rectangle (a b a' b' : ℝ) : Convex ℝ (Icc a b ×ℂ Icc a' b') :=
  ((convex_Icc a b).linear_preimage Complex.reLm).inter
    ((convex_Icc a' b').linear_preimage Complex.imLm)

/-- An interval of the line with the marked point at an end, folded onto a quadrant of the half
plane. -/
private theorem exists_edgeFold_end {a b t₀ δ : ℝ} (hab : a < b) (ht₀ : t₀ ∈ Icc a b) (hδ : 0 < δ)
    {u : ℝ → ℝ} (hu : Continuous u) (hi : InjOn u (Icc a b)) (h0 : u t₀ = 0)
    (hend : ¬(t₀ ≠ a ∧ t₀ ≠ b)) :
    ∃ κ : ℂ → ℂ, Continuous κ ∧ (∀ t : ℝ, t ∈ Icc a b → κ t = u t) ∧
      InjOn κ (Icc a b ×ℂ Icc 0 δ) ∧ (∀ w : ℂ, 0 ≤ w.im → 0 ≤ (κ w).im) ∧
        κ '' (Icc a b ×ℂ Icc 0 δ) ∈ 𝓝[{z : ℂ | 0 ≤ z.im}] 0 := by
  have hne : ∀ {t}, t ∈ Icc a b → t ≠ t₀ → u t ≠ 0 :=
    fun ht h e => h (hi ht ht₀ (e.trans h0.symm))
  have hza : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have hzb : b ∈ Icc a b := right_mem_Icc.2 hab.le
  obtain ⟨e, he, hte⟩ : ∃ e, e ∈ Icc a b ∧ t₀ ≠ e ∧ ∀ t ∈ Icc a b, t₀ ∈ uIcc t e → t = t₀ := by
    rcases not_and_or.1 hend with h | h <;> rw [not_not] at h <;> subst h
    · refine ⟨b, hzb, hab.ne, fun t ht h => ?_⟩
      rw [uIcc_of_le ht.2] at h
      exact le_antisymm h.1 ht.1
    · refine ⟨a, hza, hab.ne', fun t ht h => ?_⟩
      rw [uIcc_of_ge ht.1] at h
      exact le_antisymm ht.2 h.2
  set ε : ℝ := if 0 < u e then 1 else -1 with hε
  have hε2 : ε * ε = 1 := by rw [hε]; split_ifs <;> norm_num
  have hue : 0 < ε * u e := by
    rw [hε]
    split_ifs with h
    · simpa using h
    · have := lt_of_le_of_ne (not_lt.1 h) (hne he hte.1.symm)
      linarith
  have hsign : ∀ t ∈ Icc a b, 0 ≤ ε * u t := fun t ht => by
    by_contra hneg
    rw [not_le] at hneg
    obtain ⟨t', ht', h'⟩ : (0 : ℝ) ∈ (fun s => ε * u s) '' uIcc t e :=
      intermediate_value_uIcc (by fun_prop : Continuous fun s => ε * u s).continuousOn
        (Icc_subset_uIcc ⟨hneg.le, hue.le⟩)
    obtain rfl : t' = t₀ := hi (ordConnected_Icc.uIcc_subset ht he ht') ht₀
      (by
        rw [h0]
        exact (mul_eq_zero.1 h').resolve_left (by rintro h; simp [h] at hε2))
    rw [hte.2 t ht ht', h0, mul_zero] at hneg
    exact hneg.false
  have habs : ∀ t ∈ Icc a b, |u t| = ε * u t := fun t ht => by
    rw [← abs_of_nonneg (hsign t ht), abs_mul,
      show |ε| = 1 by rw [hε]; split_ifs <;> norm_num, one_mul]
  refine ⟨fun w => Complex.equivRealProdCLM.symm (ε * (|u w.re| - w.im), min |u w.re| w.im),
    by fun_prop, fun t ht => ?_, fun w hw v hv h => ?_, fun w hw => ?_, ?_⟩
  · apply Complex.ext
    · simp [habs t ht, ← mul_assoc, hε2]
    · simp
  · have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [Complex.equivRealProdCLM_symm_apply] at h1 h2
    have h1' : |u w.re| - w.im = |u v.re| - v.im := by
      have := congrArg (ε * ·)
        (show ε * (|u w.re| - w.im) = ε * (|u v.re| - v.im) by simpa using h1)
      simpa [← mul_assoc, hε2] using this
    have h2' : min |u w.re| w.im = min |u v.re| v.im := by simpa using h2
    have him : w.im = v.im := by
      rcases min_cases |u w.re| w.im with h | h <;> rcases min_cases |u v.re| v.im with h' | h' <;>
        linarith [h.1, h.2, h'.1, h'.2]
    refine Complex.ext (hi hw.1 hv.1 ?_) him
    have h3 : ε * u w.re = ε * u v.re := by rw [← habs _ hw.1, ← habs _ hv.1]; linarith
    simpa [← mul_assoc, hε2] using congrArg (ε * ·) h3
  · simpa using hw
  have hball : ball (0 : ℂ) (min (ε * u e) δ / 2) ∈ 𝓝[{z : ℂ | 0 ≤ z.im}] 0 :=
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (half_pos (lt_min hue hδ)))
  refine mem_of_superset (inter_mem hball self_mem_nhdsWithin) ?_
  rintro z ⟨hz, hz0 : 0 ≤ z.im⟩
  rw [mem_ball_zero_iff] at hz
  have hre := abs_le.1 ((Complex.abs_re_le_norm z).trans hz.le)
  have him := abs_le.1 ((Complex.abs_im_le_norm z).trans hz.le)
  have hεabs : |ε * z.re| = |z.re| := by rw [hε]; split_ifs <;> simp
  have hX : z.im + max (ε * z.re) 0 ∈ Icc 0 (ε * u e) := by
    refine ⟨add_nonneg hz0 (le_max_right _ _), ?_⟩
    have h1 := le_abs_self (ε * z.re)
    have h2 := abs_le.2 ⟨hre.1, hre.2⟩
    have h3 : max (ε * z.re) 0 ≤ |ε * z.re| := max_le h1 (abs_nonneg _)
    have := min_le_left (ε * u e) δ
    linarith [him.2]
  obtain ⟨t, ht, htX⟩ : ∃ t ∈ Icc a b, ε * u t = z.im + max (ε * z.re) 0 := by
    obtain ⟨t, ht, h⟩ := intermediate_value_uIcc
      (by fun_prop : Continuous fun s => ε * u s).continuousOn
      (show z.im + max (ε * z.re) 0 ∈ uIcc (ε * u t₀) (ε * u e) by
        rw [h0, mul_zero, uIcc_of_le hue.le]; exact hX)
    exact ⟨t, ordConnected_Icc.uIcc_subset ht₀ he ht, h⟩
  have hY : z.im + max (-(ε * z.re)) 0 ∈ Icc 0 δ := by
    refine ⟨add_nonneg hz0 (le_max_right _ _), ?_⟩
    have h2 := abs_le.2 ⟨hre.1, hre.2⟩
    have h3 : max (-(ε * z.re)) 0 ≤ |ε * z.re| := max_le (neg_le_abs _) (abs_nonneg _)
    have := min_le_right (ε * u e) δ
    linarith [him.2]
  refine ⟨⟨t, z.im + max (-(ε * z.re)) 0⟩, ⟨ht, hY⟩, ?_⟩
  apply Complex.ext
  · simp only [habs t ht, htX, Complex.equivRealProdCLM_symm_apply]
    rcases le_total 0 (ε * z.re) with h | h <;> simp [h, ← mul_assoc, hε2]
  · simp only [habs t ht, htX, Complex.equivRealProdCLM_symm_apply]
    rcases le_total 0 (ε * z.re) with h | h <;> simp [h]

/-- An interval of the line as it lies in the edge of the closed half plane, thickened into the
half plane: injective on a rectangle, with image a neighbourhood of the origin there. -/
theorem exists_edgeFold {a b t₀ δ : ℝ} (hab : a < b) (ht₀ : t₀ ∈ Icc a b) (hδ : 0 < δ)
    {u : ℝ → ℝ} (hu : Continuous u) (hi : InjOn u (Icc a b)) (h0 : u t₀ = 0) :
    ∃ κ : ℂ → ℂ, Continuous κ ∧ (∀ t : ℝ, t ∈ Icc a b → κ t = u t) ∧
      InjOn κ (Icc a b ×ℂ Icc 0 δ) ∧ (∀ w : ℂ, 0 ≤ w.im → 0 ≤ (κ w).im) ∧
        κ '' (Icc a b ×ℂ Icc 0 δ) ∈ 𝓝[{z : ℂ | 0 ≤ z.im}] 0 := by
  have hsurj : ∀ {p q}, p ∈ Icc a b → q ∈ Icc a b → uIcc (u p) (u q) ⊆ u '' Icc a b :=
    fun hp hq => (intermediate_value_uIcc hu.continuousOn).trans
      (image_mono (ordConnected_Icc.uIcc_subset hp hq))
  have hza : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have hzb : b ∈ Icc a b := right_mem_Icc.2 hab.le
  by_cases hend : t₀ ≠ a ∧ t₀ ≠ b
  · -- an inner point: the strip over the interval
    obtain ⟨ha, hb⟩ : a < t₀ ∧ t₀ < b :=
      ⟨lt_of_le_of_ne ht₀.1 hend.1.symm, lt_of_le_of_ne ht₀.2 hend.2⟩
    refine ⟨fun w => Complex.equivRealProdCLM.symm (u w.re, w.im), by fun_prop, fun t _ => ?_,
      fun w hw v hv h => ?_, fun w hw => ?_, ?_⟩
    · apply Complex.ext <;> simp
    · have h1 := congrArg Complex.re h
      have h2 := congrArg Complex.im h
      simp only [Complex.equivRealProdCLM_symm_apply] at h1 h2
      exact Complex.ext (hi hw.1 hv.1 (by simpa using h1)) (by simpa using h2)
    · simpa using hw
    have hsub : u '' Icc a b ∈ 𝓝 (0 : ℝ) := by
      rcases hu.continuousOn.strictMonoOn_of_injOn_Icc' hab.le hi with h | h
      · refine mem_of_superset (Icc_mem_nhds (h0 ▸ h hza ht₀ ha) (h0 ▸ h ht₀ hzb hb))
          ((Icc_subset_uIcc).trans (hsurj hza hzb))
      · refine mem_of_superset (Icc_mem_nhds (h0 ▸ h ht₀ hzb hb) (h0 ▸ h hza ht₀ ha))
          ((Icc_subset_uIcc).trans (hsurj hzb hza))
    have h1 : Complex.re ⁻¹' (u '' Icc a b) ∈ 𝓝 (0 : ℂ) :=
      Complex.continuous_re.continuousAt.preimage_mem_nhds (by simpa using hsub)
    have h2 : Complex.im ⁻¹' Iic δ ∈ 𝓝 (0 : ℂ) :=
      Complex.continuous_im.continuousAt.preimage_mem_nhds (by simpa using Iic_mem_nhds hδ)
    refine mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds (inter_mem h1 h2))
      self_mem_nhdsWithin) ?_
    rintro z ⟨⟨⟨t, ht, htz⟩, hz : z.im ≤ δ⟩, hz0 : 0 ≤ z.im⟩
    refine ⟨⟨t, z.im⟩, ⟨ht, hz0, hz⟩, Complex.ext ?_ ?_⟩ <;> simp [htz]
  exact exists_edgeFold_end hab ht₀ hδ hu hi h0 hend

/-- The parameters round a point of the interval. -/
theorem exists_params (t₀ : I) {U : Set I} (hU : U ∈ 𝓝 t₀) :
    ∃ a b : ℝ, a < b ∧ (t₀ : ℝ) ∈ Icc a b ∧ Icc a b ⊆ Icc 0 1 ∧
      (∀ t : I, (t : ℝ) ∈ Icc a b → t ∈ U) ∧ {t : I | (t : ℝ) ∈ Icc a b} ∈ 𝓝 t₀ := by
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨max 0 ((t₀ : ℝ) - ρ / 2), min 1 ((t₀ : ℝ) + ρ / 2), ?_, ?_,
    Icc_subset_Icc (le_max_left _ _) (min_le_left _ _), fun t ht => hρU ?_, ?_⟩
  · exact max_lt (lt_min one_pos (by linarith [t₀.2.1]))
      (lt_min (by linarith [t₀.2.2]) (by linarith))
  · exact ⟨max_le t₀.2.1 (by linarith), le_min t₀.2.2 (by linarith)⟩
  · have h1 := (le_max_right _ _).trans ht.1
    have h2 := ht.2.trans (min_le_right _ _)
    rw [mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    constructor <;> linarith
  · refine mem_of_superset (ball_mem_nhds t₀ (half_pos hρ)) fun t ht => ?_
    rw [mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt] at ht
    exact ⟨max_le t.2.1 (by linarith), le_min t.2.2 (by linarith)⟩

/-- Two maps that agree at height zero, each injective on its half and with separate images off
it, glue to an injective map. -/
theorem exists_glued {D Z : Type*} [TopologicalSpace D] [TopologicalSpace Z] {h : D → ℝ}
    (hh : Continuous h) {up down : D → Z} (hupc : Continuous up) (hdownc : Continuous down)
    (hedge : ∀ v, h v = 0 → up v = down v)
    (hupi : ∀ v v', 0 ≤ h v → 0 ≤ h v' → up v = up v' → v = v')
    (hdowni : ∀ v v', h v ≤ 0 → h v' ≤ 0 → down v = down v' → v = v')
    (hsep : ∀ v v', 0 ≤ h v → h v' ≤ 0 → up v = down v' → h v' = 0) :
    ∃ f : D → Z, Continuous f ∧ Injective f ∧ (∀ v, 0 ≤ h v → f v = up v) ∧
      ∀ v, h v ≤ 0 → f v = down v := by
  have hdown : ∀ v, h v ≤ 0 → (if 0 ≤ h v then up v else down v) = down v := fun v hv => by
    rcases hv.lt_or_eq with h' | h'
    · exact if_neg h'.not_ge
    · rw [if_pos h'.ge, hedge v h']
  have hmix : ∀ v v', 0 ≤ h v → h v' ≤ 0 → up v = down v' → v = v' := fun v v' hv hv' e =>
    have h0 := hsep v v' hv hv' e
    hupi v v' hv h0.ge (e.trans (hedge v' h0).symm)
  refine ⟨fun v => if 0 ≤ h v then up v else down v,
    hupc.if_le hdownc continuous_const hh fun v hv => hedge v hv.symm, fun v v' e => ?_,
    fun v hv => if_pos hv, hdown⟩
  dsimp only at e
  rcases le_total 0 (h v) with hv | hv <;> rcases le_total 0 (h v') with hv' | hv'
  · exact hupi v v' hv hv' (by rwa [if_pos hv, if_pos hv'] at e)
  · exact hmix v v' hv hv' (by rwa [if_pos hv, hdown v' hv'] at e)
  · exact (hmix v' v hv' hv (by rwa [hdown v hv, if_pos hv', eq_comm] at e)).symm
  · exact hdowni v v' hv hv' (by rwa [hdown v hv, hdown v' hv'] at e)

end NormalSurfaces.AnnulusCut
