/-
The annulus as a surface with two boundary circles: collars of the boundary circles, the band
over the middle circle, and an embedding of the thickened annulus into `ℝ³`.
-/
import Canon.Lemmas.QuantumRep.Plane
import Canon.Lemmas.QuantumRep.Thickened
import Canon.Lemmas.Manifold.AnnulusBoundary
import Canon.Lemmas.Skein.ThickTorusEmbedding
import Canon.Lemmas.Skein.VerticalBandFamily
import Canon.Lemmas.Torus.SlopeParam
import Canon.Manifold.Orientation.Interval
import Canon.Surface.Torus

/-!
# The annulus and its two boundary circles

The annulus `Circle × [0, 1]` is a compact surface, for the model `(𝓡 1).prod (𝓡∂ 1)`, whose
boundary consists of two circles.  This file provides what is needed to compute with framed
links in its thickening near the boundary.

## Main definitions

* `QuantumRep.annulusCollar`: the collar `(z, t) ↦ (z, t / 2)` of the bottom circle, for
  `t ∈ [0, 1]`; it is extended to all `t` by clamping `t` to `[0, 1]`.
* `QuantumRep.annulusFlip`: the reflection `(z, s) ↦ (z, 1 - s)`; composed with the collar of
  the bottom circle it is a collar of the top circle.
* `QuantumRep.annulusBoundaryBot`, `QuantumRep.annulusBoundaryTop`: the two components of the
  boundary.
* `QuantumRep.annulusMiddleCurve`: the middle circle `Circle × {1 / 2}`, parametrised with
  period `1`.

## Main results

* `QuantumRep.continuous_annulusCollar`, `QuantumRep.injOn_annulusCollar`,
  `QuantumRep.image_annulusCollar_level`: the collar of the bottom circle is continuous, and
  injective on `Circle × [0, 1]`, and its circle at level `t` is the circle at height `t / 2`;
  likewise for the collar of the top circle.
* `QuantumRep.val_image_mk_preimage_annulusBoundaryBot`,
  `QuantumRep.val_image_mk_preimage_annulusBoundaryTop`: the points of the two boundary
  components are those at the heights `0` and `1`.
* `QuantumRep.eq_annulusBoundaryBot_or_eq_annulusBoundaryTop`,
  `QuantumRep.annulusBoundaryBot_ne_annulusBoundaryTop`: the boundary has exactly these two
  components.
* `QuantumRep.image_ne_boundary_annulus`: the whole boundary is not the image of one circle.
* `QuantumRep.exists_framedLink_annulus_middleCircle`: the thickened annulus contains the framed
  link over the middle circle with its vertical framing.
* `QuantumRep.exists_embedding_thickened_annulus`: the thickened annulus, with any orientation
  of the annulus, has a smooth injective orientation-preserving map into `ℝ³`;
  `QuantumRep.exists_embedding_thickened_annulus_opens`: so has the thickening of each of its
  open subsets.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace QuantumRep

/-! ### The collars of the two boundary circles -/

/-- The height of the circle at level `t` of the collar of the bottom circle: `t / 2` for
`t ∈ [0, 1]`, with `t` clamped to this interval otherwise. -/
def annulusCollarHeight (t : ℝ) : ℝ :=
  max 0 (min t 1) / 2

/-- For `t ∈ [0, 1]` the height of the circle at level `t` of the collar is `t / 2`. -/
theorem annulusCollarHeight_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    annulusCollarHeight t = t / 2 := by
  unfold annulusCollarHeight
  rw [min_eq_left ht.2, max_eq_right ht.1]

/-- The heights of the circles of the collar lie in `[0, 1]`. -/
theorem annulusCollarHeight_mem (t : ℝ) : annulusCollarHeight t ∈ Icc (0 : ℝ) 1 := by
  unfold annulusCollarHeight
  have h0 : (0 : ℝ) ≤ max 0 (min t 1) := le_max_left _ _
  have h1 : max 0 (min t 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
  constructor <;> linarith

/-- The height of the circle at level `t` of the collar is continuous in `t`. -/
theorem continuous_annulusCollarHeight : Continuous annulusCollarHeight :=
  (continuous_const.max (continuous_id.min continuous_const)).div_const 2

/-- The collar of the bottom circle of the annulus `Circle × [0, 1]`: the point `(z, t)` of the
cylinder `Circle × [0, 1]` goes to the point `(z, t / 2)`. -/
def annulusCollar (p : Circle × ℝ) : Circle × Icc (0 : ℝ) 1 :=
  (p.1, ⟨annulusCollarHeight p.2, annulusCollarHeight_mem p.2⟩)

/-- The reflection `(z, s) ↦ (z, 1 - s)` of the annulus, which exchanges its two boundary
circles. -/
def annulusFlip (p : Circle × Icc (0 : ℝ) 1) : Circle × Icc (0 : ℝ) 1 :=
  (p.1, unitInterval.symm p.2)

/-- The collar of the bottom circle is continuous. -/
theorem continuous_annulusCollar : Continuous annulusCollar :=
  continuous_fst.prodMk
    ((continuous_annulusCollarHeight.comp continuous_snd).subtype_mk _)

/-- The collar of the bottom circle is injective on the cylinder `Circle × [0, 1]`. -/
theorem injOn_annulusCollar : InjOn annulusCollar (univ ×ˢ Icc (0 : ℝ) 1) := by
  rintro ⟨z, t⟩ ⟨-, ht⟩ ⟨z', t'⟩ ⟨-, ht'⟩ h
  have h1 : z = z' := congrArg Prod.fst h
  have h2 : annulusCollarHeight t = annulusCollarHeight t' :=
    congrArg (fun p : Circle × Icc (0 : ℝ) 1 => (p.2 : ℝ)) h
  rw [annulusCollarHeight_of_mem ht, annulusCollarHeight_of_mem ht'] at h2
  rw [h1, show t = t' by linarith]

/-- The circle at a level `t ∈ [0, 1]` of the collar of the bottom circle is the circle at the
height `t / 2` of the annulus. -/
theorem image_annulusCollar_level {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    annulusCollar '' (univ ×ˢ {t}) = {p : Circle × Icc (0 : ℝ) 1 | (p.2 : ℝ) = t / 2} := by
  ext ⟨z, s⟩
  constructor
  · rintro ⟨⟨z', t'⟩, ⟨-, ht'⟩, h⟩
    have ht'' : t' = t := ht'
    subst ht''
    have h2 : annulusCollarHeight t' = (s : ℝ) :=
      congrArg (fun p : Circle × Icc (0 : ℝ) 1 => (p.2 : ℝ)) h
    rw [annulusCollarHeight_of_mem ht] at h2
    exact h2.symm
  · intro hs
    have hs' : (s : ℝ) = t / 2 := hs
    refine ⟨(z, t), ⟨mem_univ _, rfl⟩, Prod.ext rfl (Subtype.ext ?_)⟩
    change annulusCollarHeight t = (s : ℝ)
    rw [annulusCollarHeight_of_mem ht, hs']

/-- The reflection of the annulus is continuous. -/
theorem continuous_annulusFlip : Continuous annulusFlip :=
  continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd)

/-- The reflection of the annulus is an involution. -/
theorem annulusFlip_annulusFlip (p : Circle × Icc (0 : ℝ) 1) :
    annulusFlip (annulusFlip p) = p :=
  Prod.ext rfl (unitInterval.symm_symm p.2)

/-- The reflection of the annulus maps the circle at the height `a` onto the circle at the
height `1 - a`. -/
theorem image_annulusFlip_level (a : ℝ) :
    annulusFlip '' {p : Circle × Icc (0 : ℝ) 1 | (p.2 : ℝ) = a} =
      {p : Circle × Icc (0 : ℝ) 1 | (p.2 : ℝ) = 1 - a} := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hq' : (q.2 : ℝ) = a := hq
    change ((unitInterval.symm q.2 : unitInterval) : ℝ) = 1 - a
    rw [unitInterval.coe_symm_eq, hq']
  · intro hp
    have hp' : (p.2 : ℝ) = 1 - a := hp
    refine ⟨annulusFlip p, ?_, annulusFlip_annulusFlip p⟩
    change ((unitInterval.symm p.2 : unitInterval) : ℝ) = a
    rw [unitInterval.coe_symm_eq, hp']
    ring

/-- The collar of the top circle of the annulus, the reflection of the collar of the bottom
circle, is continuous. -/
theorem continuous_annulusFlip_comp_annulusCollar : Continuous (annulusFlip ∘ annulusCollar) :=
  continuous_annulusFlip.comp continuous_annulusCollar

/-- The collar of the top circle is injective on the cylinder `Circle × [0, 1]`. -/
theorem injOn_annulusFlip_comp_annulusCollar :
    InjOn (annulusFlip ∘ annulusCollar) (univ ×ˢ Icc (0 : ℝ) 1) :=
  (LeftInverse.injective annulusFlip_annulusFlip).comp_injOn injOn_annulusCollar

/-- The circle at a level `t ∈ [0, 1]` of the collar of the top circle is the circle at the
height `1 - t / 2` of the annulus. -/
theorem image_annulusFlip_comp_annulusCollar_level {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (annulusFlip ∘ annulusCollar) '' (univ ×ˢ {t}) =
      {p : Circle × Icc (0 : ℝ) 1 | (p.2 : ℝ) = 1 - t / 2} := by
  rw [image_comp, image_annulusCollar_level ht, image_annulusFlip_level]

/-! ### The two boundary circles -/

/-- The bottom circle `Circle × {0}` of the annulus, a connected component of its boundary. -/
def annulusBoundaryBot :
    ConnectedComponents (((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Icc (0 : ℝ) 1)) :=
  ConnectedComponents.mk ⟨(1, ⊥), by rw [AnnulusBoundary.boundary_eq]; simp⟩

/-- The top circle `Circle × {1}` of the annulus, a connected component of its boundary. -/
def annulusBoundaryTop :
    ConnectedComponents (((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Icc (0 : ℝ) 1)) :=
  ConnectedComponents.mk ⟨(1, ⊤), by rw [AnnulusBoundary.boundary_eq]; simp⟩

/-- The boundary of the annulus is the union of the bottom circle and the top circle. -/
theorem annulus_boundary_eq_union :
    ((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Icc (0 : ℝ) 1) =
      (univ : Set Circle) ×ˢ {(⊥ : Icc (0 : ℝ) 1)} ∪ (univ : Set Circle) ×ˢ {⊤} := by
  rw [AnnulusBoundary.boundary_eq, ← prod_union]
  rfl

/-- The bottom circle of the annulus is the set of its points at the height `0`. -/
theorem univ_prod_bot_eq :
    (univ : Set Circle) ×ˢ {(⊥ : Icc (0 : ℝ) 1)} =
      {p : Circle × Icc (0 : ℝ) 1 | (p.2 : ℝ) = 0} := by
  ext ⟨z, s⟩
  simp only [mem_prod, mem_univ, true_and, mem_singleton_iff, mem_ofPred_eq]
  exact ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext h⟩

/-- The top circle of the annulus is the set of its points at the height `1`. -/
theorem univ_prod_top_eq :
    (univ : Set Circle) ×ˢ {(⊤ : Icc (0 : ℝ) 1)} =
      {p : Circle × Icc (0 : ℝ) 1 | (p.2 : ℝ) = 1} := by
  ext ⟨z, s⟩
  simp only [mem_prod, mem_univ, true_and, mem_singleton_iff, mem_ofPred_eq]
  exact ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext h⟩

/-- The points of the bottom boundary component of the annulus are those at the height `0`. -/
theorem val_image_mk_preimage_annulusBoundaryBot :
    Subtype.val '' (ConnectedComponents.mk ⁻¹' {annulusBoundaryBot}) =
      {p : Circle × Icc (0 : ℝ) 1 | (p.2 : ℝ) = 0} := by
  unfold annulusBoundaryBot
  rw [connectedComponents_preimage_singleton, ← connectedComponentIn_eq_image,
    ← univ_prod_bot_eq]
  simp only [annulus_boundary_eq_union]
  exact connectedComponentIn_prod_singleton_union isPreconnected_univ
    AnnulusBoundary.bot_ne_top (mem_univ _)

/-- The points of the top boundary component of the annulus are those at the height `1`. -/
theorem val_image_mk_preimage_annulusBoundaryTop :
    Subtype.val '' (ConnectedComponents.mk ⁻¹' {annulusBoundaryTop}) =
      {p : Circle × Icc (0 : ℝ) 1 | (p.2 : ℝ) = 1} := by
  unfold annulusBoundaryTop
  rw [connectedComponents_preimage_singleton, ← connectedComponentIn_eq_image,
    ← univ_prod_top_eq]
  simp only [annulus_boundary_eq_union]
  rw [union_comm]
  exact connectedComponentIn_prod_singleton_union isPreconnected_univ
    AnnulusBoundary.bot_ne_top.symm (mem_univ _)

/-- The two boundary circles of the annulus are different components of its boundary. -/
theorem annulusBoundaryBot_ne_annulusBoundaryTop : annulusBoundaryBot ≠ annulusBoundaryTop := by
  intro h
  have h1 := val_image_mk_preimage_annulusBoundaryBot
  rw [h, val_image_mk_preimage_annulusBoundaryTop] at h1
  have h2 : ((1 : Circle), (⊤ : Icc (0 : ℝ) 1)) ∈
      {p : Circle × Icc (0 : ℝ) 1 | (p.2 : ℝ) = 1} := rfl
  rw [h1] at h2
  exact one_ne_zero (h2 : ((⊤ : Icc (0 : ℝ) 1) : ℝ) = 0)

/-- The boundary of the annulus has no other component than its two circles. -/
theorem eq_annulusBoundaryBot_or_eq_annulusBoundaryTop
    (b : ConnectedComponents (((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Icc (0 : ℝ) 1))) :
    b = annulusBoundaryBot ∨ b = annulusBoundaryTop := by
  obtain ⟨⟨⟨z, s⟩, hx⟩, rfl⟩ := ConnectedComponents.surjective_coe b
  have hx' := hx
  rw [annulus_boundary_eq_union] at hx'
  rcases hx' with h | h
  · left
    have hmem : (z, s) ∈ Subtype.val '' (ConnectedComponents.mk ⁻¹' {annulusBoundaryBot}) := by
      rw [val_image_mk_preimage_annulusBoundaryBot, ← univ_prod_bot_eq]
      exact h
    obtain ⟨y, hy, hyx⟩ := hmem
    have : y = ⟨(z, s), hx⟩ := Subtype.ext hyx
    rw [← this]
    exact hy
  · right
    have hmem : (z, s) ∈ Subtype.val '' (ConnectedComponents.mk ⁻¹' {annulusBoundaryTop}) := by
      rw [val_image_mk_preimage_annulusBoundaryTop, ← univ_prod_top_eq]
      exact h
    obtain ⟨y, hy, hyx⟩ := hmem
    have : y = ⟨(z, s), hx⟩ := Subtype.ext hyx
    rw [← this]
    exact hy


/-- The boundary of the annulus is not the image of one circle: no continuous map of the
cylinder `Circle × [0, 1]` into the annulus maps its circle at level `0` onto the whole
boundary. -/
theorem image_ne_boundary_annulus {e : Circle × ℝ → Circle × Icc (0 : ℝ) 1}
    (he : ContinuousOn e (univ ×ˢ Icc (0 : ℝ) 1)) :
    e '' (univ ×ˢ {(0 : ℝ)}) ≠ ((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Icc (0 : ℝ) 1) := by
  intro h
  have hsub : (univ : Set Circle) ×ˢ {(0 : ℝ)} ⊆ univ ×ˢ Icc (0 : ℝ) 1 :=
    prod_mono_right (singleton_subset_iff.2 ⟨le_rfl, zero_le_one⟩)
  have hpre : IsPreconnected (Prod.snd '' (e '' ((univ : Set Circle) ×ˢ {(0 : ℝ)}))) :=
    (((isPreconnected_univ (α := Circle)).prod isPreconnected_singleton).image e
      (he.mono hsub)).image _ continuous_snd.continuousOn
  rw [h, annulus_boundary_eq_union] at hpre
  have hbot : (⊥ : Icc (0 : ℝ) 1) ∈ Prod.snd '' ((univ : Set Circle) ×ˢ {(⊥ : Icc (0 : ℝ) 1)} ∪
      (univ : Set Circle) ×ˢ {⊤}) := ⟨(1, ⊥), Or.inl ⟨mem_univ _, rfl⟩, rfl⟩
  have htop : (⊤ : Icc (0 : ℝ) 1) ∈ Prod.snd '' ((univ : Set Circle) ×ˢ {(⊥ : Icc (0 : ℝ) 1)} ∪
      (univ : Set Circle) ×ˢ {⊤}) := ⟨(1, ⊤), Or.inr ⟨mem_univ _, rfl⟩, rfl⟩
  have hmid : (⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1) ∈
      Prod.snd '' ((univ : Set Circle) ×ˢ {(⊥ : Icc (0 : ℝ) 1)} ∪ (univ : Set Circle) ×ˢ {⊤}) :=
    hpre.Icc_subset hbot htop ⟨bot_le, le_top⟩
  obtain ⟨⟨z, s⟩, hzs, hs⟩ := hmid
  have hs' : (s : ℝ) = 1 / 2 := congrArg Subtype.val hs
  rcases hzs with hz | hz
  · have h0 : (s : ℝ) = 0 := congrArg Subtype.val (hz.2 : s = ⊥)
    rw [h0] at hs'
    norm_num at hs'
  · have h1 : (s : ℝ) = 1 := congrArg Subtype.val (hz.2 : s = ⊤)
    rw [h1] at hs'
    norm_num at hs'

/-! ### The band over the middle circle -/

/-- The middle circle `Circle × {1 / 2}` of the annulus, as a curve of period `1`. -/
def annulusMiddleCurve (t : ℝ) : Circle × Icc (0 : ℝ) 1 :=
  (Circle.exp (2 * Real.pi * t), ⟨1 / 2, by norm_num, by norm_num⟩)

/-- The middle circle is a smooth curve of the annulus. -/
theorem contMDiff_annulusMiddleCurve :
    ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡∂ 1)) ∞ annulusMiddleCurve :=
  (contMDiff_circleExp.comp
    ((contDiff_const.mul contDiff_id).contMDiff (f := fun t : ℝ => 2 * Real.pi * t))).prodMk
    contMDiff_const

/-- The parametrisation of the middle circle has period `1`. -/
theorem periodic_annulusMiddleCurve : Periodic annulusMiddleCurve 1 := by
  intro t
  unfold annulusMiddleCurve
  rw [mul_add, mul_one, Circle.exp_add_two_pi]

/-- The middle circle is an immersed curve. -/
theorem mfderiv_annulusMiddleCurve_ne_zero (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡∂ 1)) annulusMiddleCurve t ≠ 0 := by
  intro h0
  have hfst : MDifferentiableAt ((𝓡 1).prod (𝓡∂ 1)) (𝓡 1)
      (Prod.fst : Circle × Icc (0 : ℝ) 1 → Circle) (annulusMiddleCurve t) :=
    mdifferentiableAt_fst
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡∂ 1)) annulusMiddleCurve t :=
    (contMDiff_annulusMiddleCurve t).mdifferentiableAt (by simp)
  have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 1)
      ((Prod.fst : Circle × Icc (0 : ℝ) 1 → Circle) ∘ annulusMiddleCurve) t =
      (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡 1) (Prod.fst : Circle × Icc (0 : ℝ) 1 → Circle)
        (annulusMiddleCurve t)).comp
        (mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡∂ 1)) annulusMiddleCurve t) :=
    mfderiv_comp t hfst hγ
  have h2 : ((Prod.fst : Circle × Icc (0 : ℝ) 1 → Circle) ∘ annulusMiddleCurve) =
      fun t : ℝ => Circle.exp (2 * Real.pi * t) := rfl
  have h3 := Torus.mfderiv_circleExp_comp_mul (2 * Real.pi) t
  rw [← h2, h1, h0, ContinuousLinearMap.comp_zero] at h3
  exact smul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    (Manifold.circleExpVelocity_ne_zero _) h3.symm

/-- Two times with the same point on the middle circle differ by a whole number. -/
theorem annulusMiddleCurve_eq_imp {t t' : ℝ}
    (h : annulusMiddleCurve t = annulusMiddleCurve t') : ∃ k : ℤ, t' = t + k := by
  have h1 : Circle.exp (2 * Real.pi * t) = Circle.exp (2 * Real.pi * t') :=
    congrArg Prod.fst h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
  refine ⟨-m, ?_⟩
  have hπ : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have h2 : 2 * Real.pi * (t' - (t + ((-m : ℤ) : ℝ))) = 0 := by
    push_cast
    linear_combination -hm
  have h3 := (mul_eq_zero.1 h2).resolve_left hπ
  linarith

/-- The points of the middle circle are the values of its parametrisation. -/
theorem range_annulusMiddleCurve :
    range annulusMiddleCurve = {p : Circle × Icc (0 : ℝ) 1 | (p.2 : ℝ) = 1 / 2} := by
  ext ⟨z, s⟩
  constructor
  · rintro ⟨t, ht⟩
    rw [← ht]
    rfl
  · intro hs
    have hs' : (s : ℝ) = 1 / 2 := hs
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    refine ⟨θ / (2 * Real.pi), Prod.ext ?_ (Subtype.ext hs'.symm)⟩
    change Circle.exp (2 * Real.pi * (θ / (2 * Real.pi))) = Circle.exp θ
    rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]

/-- The middle circle lies in the interior of the annulus. -/
theorem isInteriorPoint_annulusMiddleCurve (t : ℝ) :
    ((𝓡 1).prod (𝓡∂ 1)).IsInteriorPoint (annulusMiddleCurve t) := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  intro hb
  have hb' : annulusMiddleCurve t ∈
      ((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Icc (0 : ℝ) 1) := hb
  rw [annulus_boundary_eq_union, univ_prod_bot_eq, univ_prod_top_eq] at hb'
  rcases hb' with h | h
  · have h' : (1 / 2 : ℝ) = 0 := h
    norm_num at h'
  · have h' : (1 / 2 : ℝ) = 1 := h
    norm_num at h'

/-- The thickening of the annulus carries the framed link over the middle circle at height `0`
with its vertical framing: the cylinder of heights `[-1, 1]` over this circle. -/
theorem exists_framedLink_annulus_middleCircle :
    ∃ K : Skein.FramedLink (((𝓡 1).prod (𝓡∂ 1)).prod 𝓘(ℝ, ℝ))
        (punctured (∅ : Set (Circle × Icc (0 : ℝ) 1)) × ℝ),
      Prod.map Subtype.val id '' (K : Set (punctured (∅ : Set (Circle × Icc (0 : ℝ) 1)) × ℝ)) =
        {p : Circle × Icc (0 : ℝ) 1 | (p.2 : ℝ) = 1 / 2} ×ˢ Icc (-1 : ℝ) 1 := by
  have hmem : ∀ t : ℝ, annulusMiddleCurve t ∈ punctured (∅ : Set (Circle × Icc (0 : ℝ) 1)) :=
    fun t => mem_punctured.2 (by rw [closure_empty]; exact notMem_empty _)
  let γ : ℝ → punctured (∅ : Set (Circle × Icc (0 : ℝ) 1)) :=
    fun t => ⟨annulusMiddleCurve t, hmem t⟩
  have hγ : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡∂ 1)) ∞ γ :=
    (ContMDiff.subtypeVal_comp_iff (punctured (∅ : Set (Circle × Icc (0 : ℝ) 1))) γ).1
      contMDiff_annulusMiddleCurve
  have himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡∂ 1)) γ t ≠ 0 := by
    intro t h0
    apply mfderiv_annulusMiddleCurve_ne_zero t
    have h1 : MDifferentiableAt ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1))
        (Subtype.val : punctured (∅ : Set (Circle × Icc (0 : ℝ) 1)) → Circle × Icc (0 : ℝ) 1)
        (γ t) :=
      (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
    have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡∂ 1)) γ t :=
      hγ.mdifferentiableAt (by simp)
    have h3 : mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡∂ 1)) annulusMiddleCurve t =
        (mfderiv ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1))
          (Subtype.val : punctured (∅ : Set (Circle × Icc (0 : ℝ) 1)) → Circle × Icc (0 : ℝ) 1)
          (γ t)).comp (mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡∂ 1)) γ t) :=
      mfderiv_comp t h1 h2
    rw [h3, h0]
    exact ContinuousLinearMap.comp_zero _
  obtain ⟨k, β, hβ, hset⟩ := Skein.exists_isBandFamily_iUnion_prod_Icc
    (I := (𝓡 1).prod (𝓡∂ 1)) (γ := fun _ : Fin 1 => γ) (a := fun _ => (-1 : ℝ))
    (b := fun _ => (1 : ℝ)) (fun _ => by norm_num) (fun _ => hγ)
    (fun _ t => Subtype.ext (periodic_annulusMiddleCurve t)) (fun _ => himm)
    (fun _ t t' h => annulusMiddleCurve_eq_imp (congrArg Subtype.val h))
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun _ t => (Skein.isInteriorPoint_opens_iff (γ t)).2 (isInteriorPoint_annulusMiddleCurve t))
  refine ⟨⟨Skein.bandSet β, k, β, hβ, rfl⟩, ?_⟩
  change Prod.map Subtype.val id '' Skein.bandSet β = _
  rw [← hset, iUnion_const, prodMap_image_prod, image_id, ← range_comp]
  exact congrArg (· ×ˢ Icc (-1 : ℝ) 1) range_annulusMiddleCurve

/-! ### The thickened annulus in `ℝ³` -/

/-- The map `(z, s) ↦ (z, exp (i s))` of the annulus into the torus. -/
def annulusToTorus (p : Circle × Icc (0 : ℝ) 1) : Circle × Circle :=
  (p.1, Circle.exp p.2)

/-- The map of the annulus into the torus is injective: the heights lie in `[0, 1]`, an
interval shorter than `2 π`. -/
theorem injective_annulusToTorus : Injective annulusToTorus := by
  rintro ⟨z, s⟩ ⟨z', s'⟩ h
  have h1 : z = z' := congrArg Prod.fst h
  have h2 : Circle.exp s = Circle.exp s' := congrArg Prod.snd h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h2
  have hm0 : m = 0 := by
    by_contra hne
    have h1m : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have hπ := Real.pi_gt_three
    have habs : |(s : ℝ) - s'| ≤ 1 :=
      abs_sub_le_iff.2 ⟨by linarith [s.2.2, s'.2.1], by linarith [s'.2.2, s.2.1]⟩
    have e : (s : ℝ) - s' = m * (2 * Real.pi) := by linarith
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at habs
    nlinarith
  rw [hm0, Int.cast_zero, zero_mul, add_zero] at hm
  exact Prod.ext h1 (Subtype.ext hm)

/-- The map `s ↦ exp (i s)` from the interval `[0, 1]` to the circle is smooth. -/
theorem contMDiff_circleExp_val :
    ContMDiff (𝓡∂ 1) (𝓡 1) ∞ (fun s : Icc (0 : ℝ) 1 => Circle.exp s) :=
  contMDiff_circleExp.comp contMDiff_subtypeVal_Icc

/-- The map of the annulus into the torus is smooth. -/
theorem contMDiff_annulusToTorus :
    ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡 1)) ∞ annulusToTorus :=
  contMDiff_fst.prodMk (contMDiff_circleExp_val.comp contMDiff_snd)

/-- The differential of `s ↦ exp (i s)` on the segment `[0, 1]` is bijective at every point,
the end points included. -/
theorem bijective_mfderiv_circleExp_val (s : Icc (0 : ℝ) 1) :
    Bijective (mfderiv (𝓡∂ 1) (𝓡 1) (fun s : Icc (0 : ℝ) 1 => Circle.exp s) s) := by
  have hexp : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (s : ℝ)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (s : ℝ)) :=
    (Manifold.mdifferentiableAt_circleExp (s : ℝ)).hasMFDerivAt
  have hcomp : (fun s : Icc (0 : ℝ) 1 => Circle.exp s) =
      Circle.exp ∘ (Subtype.val : Icc (0 : ℝ) 1 → ℝ) := rfl
  have hvel := Manifold.circleExpVelocity_ne_zero (s : ℝ)
  have key : ∃ ε : ℝ, ε ≠ 0 ∧ ∀ v : EuclideanSpace ℝ (Fin 1),
      (mfderiv (𝓡∂ 1) (𝓡 1) (fun s : Icc (0 : ℝ) 1 => Circle.exp s) s v :
        EuclideanSpace ℝ (Fin 1)) = (ε * v 0) • Manifold.circleExpVelocity (s : ℝ) := by
    rcases lt_or_ge (s : ℝ) 1 with hs | hs
    · refine ⟨1, one_ne_zero, fun v => ?_⟩
      rw [hcomp, (hexp.comp s (Manifold.hasMFDerivAt_subtypeVal_Icc_of_lt 0 1 hs)).mfderiv]
      change (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (s : ℝ) (v 0) : EuclideanSpace ℝ (Fin 1)) = _
      rw [Manifold.mfderiv_circleExp_apply, one_mul]
    · refine ⟨-1, by norm_num, fun v => ?_⟩
      rw [hcomp, (hexp.comp s (Manifold.hasMFDerivAt_subtypeVal_Icc_of_le 0 1 hs)).mfderiv]
      change (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (s : ℝ) (-(v 0)) : EuclideanSpace ℝ (Fin 1)) = _
      rw [Manifold.mfderiv_circleExp_apply, neg_one_mul]
  obtain ⟨ε, hε, hv⟩ := key
  have hvel0 : Manifold.circleExpVelocity (s : ℝ) 0 ≠ 0 := by
    intro h0
    apply hvel
    ext i
    fin_cases i
    exact h0
  constructor
  · intro (v : EuclideanSpace ℝ (Fin 1)) (w : EuclideanSpace ℝ (Fin 1)) hvw
    have h1 : (ε * v 0) • Manifold.circleExpVelocity (s : ℝ) =
        (ε * w 0) • Manifold.circleExpVelocity (s : ℝ) := by
      rw [← hv v, ← hv w]
      exact hvw
    have h2 : ε * v 0 = ε * w 0 := smul_left_injective ℝ hvel h1
    have h3 : v 0 = w 0 := mul_left_cancel₀ hε h2
    change @Eq (EuclideanSpace ℝ (Fin 1)) v w
    ext i
    fin_cases i
    exact h3
  · intro w
    let w' : EuclideanSpace ℝ (Fin 1) := w
    let v : EuclideanSpace ℝ (Fin 1) :=
      EuclideanSpace.single 0 (ε⁻¹ * (w' 0 / Manifold.circleExpVelocity (s : ℝ) 0))
    refine ⟨v, ?_⟩
    change @Eq (EuclideanSpace ℝ (Fin 1))
      (mfderiv (𝓡∂ 1) (𝓡 1) (fun s : Icc (0 : ℝ) 1 => Circle.exp s) s v) w'
    rw [hv v]
    ext i
    fin_cases i
    simp only [v, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue,
      PiLp.single_apply, if_true]
    field_simp

/-- The differential of the map of the annulus into the torus is bijective at every point. -/
theorem bijective_mfderiv_annulusToTorus (p : Circle × Icc (0 : ℝ) 1) :
    Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡 1)) annulusToTorus p) := by
  have h : annulusToTorus =
      Prod.map (id : Circle → Circle) (fun s : Icc (0 : ℝ) 1 => Circle.exp s) := rfl
  rw [h, mfderiv_prodMap mdifferentiableAt_id
    ((contMDiff_circleExp_val p.2).mdifferentiableAt (by simp)), mfderiv_id]
  exact bijective_id.prodMap (bijective_mfderiv_circleExp_val p.2)

/-- The thickening of the annulus, with any orientation of the annulus and the standard
orientation of the line, has a smooth injective orientation-preserving map into `ℝ³`. -/
theorem exists_embedding_thickened_annulus
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (0 : ℝ) 1)) :
    ∃ j : (Circle × Icc (0 : ℝ) 1) × ℝ → EuclideanSpace ℝ (Fin 3),
      ContMDiff (((𝓡 1).prod (𝓡∂ 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j ∧ Injective j ∧
        (o.prod Manifold3.realLine).Preserves (Manifold.Orientation.euclidean 3) j := by
  have hι : ContMDiff (((𝓡 1).prod (𝓡∂ 1)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map annulusToTorus (id : ℝ → ℝ)) :=
    contMDiff_annulusToTorus.prodMap contMDiff_id
  have hJ := Skein.TorusChart.contMDiff_thickTorusEmbedding.comp hι
  have hbij : ∀ q : (Circle × Icc (0 : ℝ) 1) × ℝ,
      Bijective (mfderiv (((𝓡 1).prod (𝓡∂ 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3)
        (Skein.TorusChart.thickTorusEmbedding ∘ Prod.map annulusToTorus (id : ℝ → ℝ)) q) := by
    intro q
    obtain ⟨T, hT, -⟩ := Skein.TorusChart.preserves_thickTorusEmbedding
      (Prod.map annulusToTorus (id : ℝ → ℝ) q)
    have h1 : mfderiv (((𝓡 1).prod (𝓡∂ 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3)
        (Skein.TorusChart.thickTorusEmbedding ∘ Prod.map annulusToTorus (id : ℝ → ℝ)) q =
        (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) Skein.TorusChart.thickTorusEmbedding
          (Prod.map annulusToTorus (id : ℝ → ℝ) q)).comp
          (mfderiv (((𝓡 1).prod (𝓡∂ 1)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
            (Prod.map annulusToTorus (id : ℝ → ℝ)) q) :=
      mfderiv_comp q
        ((Skein.TorusChart.contMDiff_thickTorusEmbedding _).mdifferentiableAt (by simp))
        ((hι q).mdifferentiableAt (by simp))
    have h2 : Bijective (mfderiv (((𝓡 1).prod (𝓡∂ 1)).prod 𝓘(ℝ, ℝ))
        (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (Prod.map annulusToTorus (id : ℝ → ℝ)) q) := by
      rw [mfderiv_prodMap ((contMDiff_annulusToTorus q.1).mdifferentiableAt (by simp))
        mdifferentiableAt_id, mfderiv_id]
      exact (bijective_mfderiv_annulusToTorus q.1).prodMap bijective_id
    have h3 : ⇑(mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3)
        Skein.TorusChart.thickTorusEmbedding (Prod.map annulusToTorus (id : ℝ → ℝ) q)) = ⇑T :=
      funext fun v => (hT v).symm
    rw [h1]
    change Bijective (⇑(mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3)
        Skein.TorusChart.thickTorusEmbedding (Prod.map annulusToTorus (id : ℝ → ℝ) q)) ∘ _)
    rw [h3]
    exact T.bijective.comp h2
  exact exists_preserves_euclidean (o.prod Manifold3.realLine) hJ
    (Skein.TorusChart.injective_thickTorusEmbedding.comp
      (injective_annulusToTorus.prodMap injective_id)) hbij

/-- The thickening `U × ℝ` of an open subset `U` of the annulus, with the restriction of any
orientation of the annulus and the standard orientation of the line, has a smooth injective
orientation-preserving map into `ℝ³`. -/
theorem exists_embedding_thickened_annulus_opens
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (0 : ℝ) 1))
    (U : TopologicalSpace.Opens (Circle × Icc (0 : ℝ) 1)) :
    ∃ j : U × ℝ → EuclideanSpace ℝ (Fin 3),
      ContMDiff (((𝓡 1).prod (𝓡∂ 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j ∧ Injective j ∧
        ((o.restrictOpens U).prod Manifold3.realLine).Preserves
          (Manifold.Orientation.euclidean 3) j := by
  obtain ⟨j, hj, hinj, ho⟩ := exists_embedding_thickened_annulus o
  have hι : ContMDiff (((𝓡 1).prod (𝓡∂ 1)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod (𝓡∂ 1)).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (Subtype.val : U → Circle × Icc (0 : ℝ) 1) (id : ℝ → ℝ)) :=
    contMDiff_subtype_val.prodMap contMDiff_id
  have hιo : ((o.restrictOpens U).prod Manifold3.realLine).Preserves
      (o.prod Manifold3.realLine)
      (Prod.map (Subtype.val : U → Circle × Icc (0 : ℝ) 1) (id : ℝ → ℝ)) :=
    Manifold.Orientation.Preserves.prodMap (o.restrictOpens_preserves U)
      (Manifold.Orientation.Preserves.id Manifold3.realLine)
      ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero) mdifferentiable_id
  refine ⟨j ∘ Prod.map (Subtype.val : U → Circle × Icc (0 : ℝ) 1) (id : ℝ → ℝ), hj.comp hι,
    hinj.comp (Subtype.val_injective.prodMap injective_id), fun q => ?_⟩
  exact (ho _).comp (hιo q) ((hj _).mdifferentiableAt (by simp))
    ((hι q).mdifferentiableAt (by simp))

/-- The annulus has an orientation. -/
theorem nonempty_orientation_annulus :
    Nonempty (Manifold.Orientation ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (0 : ℝ) 1)) :=
  ⟨Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)⟩

end QuantumRep
