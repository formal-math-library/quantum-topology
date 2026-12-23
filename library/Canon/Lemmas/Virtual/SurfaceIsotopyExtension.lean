/-
Isotopy extension in a thickened surface: the point-set transfer from the product with a circle.
-/
import Canon.Knot.Complement
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.IsotopyExtensionCompact
import Canon.Lemmas.Virtual.CircleThickening
import Canon.Virtual.SurfaceLink
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UnitInterval

/-!
# Isotopy extension in a thickened surface

If two links in the interior of the thickened surface `S × [0, 1]` of a pair `P` are isotopic as
parametrized links, then a homeomorphism of `S × [0, 1]` which fixes the two boundary surfaces
pointwise carries the one to the other, point by point
(`Virtual.SurfaceLink.exists_homeomorph_apply_eq_of_isotopic`).  The links in between may touch
the boundary surfaces, so the isotopy is not extended in the thickened surface itself.

For the link of `P` and a link `L` in the interior this gives a homeomorphism with
`Φ (P.link i t) = L i t` when the two are isotopic
(`Virtual.SurfaceLink.exists_homeomorph_of_isotopic`), one with `Φ (P.link (σ i) t) = L i t` for
a relabelling `σ` when they are equivalent as oriented links
(`Virtual.SurfaceLink.exists_perm_homeomorph_of_equivalent`), and so one which carries the image
of the link of `P` onto the image of `L` (`Virtual.SurfaceLink.exists_homeomorph_of_equivalent`).

## Method

* The thickened surface is embedded in the closed manifold `S × S¹` by
  `Virtual.SurfaceLink.circleThickening`, `(x, h) ↦ (x, e^{i(π/4 + πh/2)})`, whose image lies in
  the open upper half `S × {Im z > 0}`.  Isotopy extension in a closed manifold
  (`Knot.Link.exists_homeomorph_of_isotopy`) gives a homeomorphism `ψ` of `S × S¹` which carries
  the first link to the second and fixes every point outside the open upper half.
* Such a `ψ` preserves the closed upper half, the image of `S × [0, 1]` under
  `(x, h) ↦ (x, e^{iπh})` (`Virtual.halfCircleMap`, with retraction `Virtual.halfCircleRetract`),
  and read through this map it is a homeomorphism of `S × [0, 1]` that fixes `S × 0` and
  `S × 1` pointwise (`Virtual.halfCircleConj`).
* The two embeddings differ by the affine map `h ↦ 1/4 + h/2` of the interval.  A homeomorphism
  of the interval that fixes the end points and is this affine map on `[δ, 1 - δ]`
  (`Virtual.exists_homeomorph_unitInterval_eq_affine_on`), where the two links have their heights
  (`Virtual.SurfaceLink.exists_pos_le_height`), conjugates the homeomorphism into the one wanted
  (`Virtual.exists_homeomorph_of_fixes_lower_half`).
-/

open Real

namespace Virtual

section HalfCircle

variable {S : Type*} [TopologicalSpace S]

/-- The map `(x, h) ↦ (x, e^{iπh})` from `S × [0, 1]` onto the closed upper half of `S × S¹`. -/
noncomputable def halfCircleMap (p : S × unitInterval) : S × Circle :=
  (p.1, Circle.exp (π * p.2))

/-- The map onto the closed upper half is continuous. -/
theorem continuous_halfCircleMap : Continuous (halfCircleMap (S := S)) := by
  unfold halfCircleMap
  fun_prop

/-- The angle `arccos x`, as a fraction of `π`, lies in the unit interval. -/
theorem arccos_div_pi_mem (x : ℝ) : Real.arccos x / π ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (Real.arccos_nonneg x) Real.pi_pos.le,
    div_le_one_of_le₀ (Real.arccos_le_pi x) Real.pi_pos.le⟩

/-- The retraction `(x, z) ↦ (x, arccos (Re z) / π)` of `S × S¹` onto `S × [0, 1]`: it is inverse
to `Virtual.halfCircleMap` on the closed upper half. -/
noncomputable def halfCircleRetract (q : S × Circle) : S × unitInterval :=
  (q.1, ⟨Real.arccos (q.2 : ℂ).re / π, arccos_div_pi_mem _⟩)

/-- The retraction onto `S × [0, 1]` is continuous. -/
theorem continuous_halfCircleRetract : Continuous (halfCircleRetract (S := S)) := by
  unfold halfCircleRetract
  refine continuous_fst.prodMk (Continuous.subtype_mk ?_ _)
  exact (Real.continuous_arccos.comp
    (Complex.continuous_re.comp (continuous_subtype_val.comp continuous_snd))).div_const _

omit [TopologicalSpace S] in
/-- The retraction is a left inverse of the map onto the closed upper half. -/
theorem halfCircleRetract_halfCircleMap (p : S × unitInterval) :
    halfCircleRetract (halfCircleMap p) = p := by
  obtain ⟨x, h⟩ := p
  refine Prod.ext rfl (Subtype.ext ?_)
  change Real.arccos (Circle.exp (π * h) : ℂ).re / π = h
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Real.arccos_cos (mul_nonneg Real.pi_pos.le h.2.1)
      (mul_le_of_le_one_right Real.pi_pos.le h.2.2),
    mul_div_cancel_left₀ _ Real.pi_ne_zero]

omit [TopologicalSpace S] in
/-- On the closed upper half the retraction is a right inverse of the map onto it. -/
theorem halfCircleMap_halfCircleRetract {q : S × Circle} (hq : 0 ≤ (q.2 : ℂ).im) :
    halfCircleMap (halfCircleRetract q) = q := by
  obtain ⟨x, z⟩ := q
  refine Prod.ext rfl (Circle.ext ?_)
  change (Circle.exp (π * (Real.arccos (z : ℂ).re / π)) : ℂ) = z
  rw [mul_div_cancel₀ _ Real.pi_ne_zero, Circle.coe_exp]
  have hz : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have := Circle.normSq_coe z
    rw [Complex.normSq_apply] at this
    nlinarith [this]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_arccos] <;> nlinarith [sq_nonneg (z : ℂ).im]
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_arccos]
    have : 1 - (z : ℂ).re ^ 2 = (z : ℂ).im ^ 2 := by linarith
    rw [this, Real.sqrt_sq hq]

omit [TopologicalSpace S] in
/-- The imaginary part of the circle coordinate of the point over height `h` is `sin (π h)`. -/
theorem halfCircleMap_im (p : S × unitInterval) :
    ((halfCircleMap p).2 : ℂ).im = Real.sin (π * p.2) := by
  change (Circle.exp (π * p.2) : ℂ).im = _
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

omit [TopologicalSpace S] in
/-- The map `Virtual.halfCircleMap` takes its values in the closed upper half. -/
theorem halfCircleMap_im_nonneg (p : S × unitInterval) : 0 ≤ ((halfCircleMap p).2 : ℂ).im := by
  rw [halfCircleMap_im]
  exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le p.2.2.1)
    (mul_le_of_le_one_right Real.pi_pos.le p.2.2.2)

/-- A bijection of `S × S¹` that fixes every point outside the open upper half maps the closed
upper half into itself. -/
theorem im_nonneg_apply_of_fixes {ψ : S × Circle ≃ₜ S × Circle}
    (hψ : ∀ q : S × Circle, ¬ 0 < (q.2 : ℂ).im → ψ q = q) {q : S × Circle}
    (hq : 0 ≤ (q.2 : ℂ).im) : 0 ≤ ((ψ q).2 : ℂ).im := by
  by_contra hneg
  have h1 : ψ (ψ q) = ψ q := hψ _ fun h => hneg h.le
  rw [ψ.injective h1] at hneg
  exact hneg hq

/-- The inverse of a bijection that fixes every point outside the open upper half fixes these
points too. -/
theorem symm_apply_of_fixes {ψ : S × Circle ≃ₜ S × Circle}
    (hψ : ∀ q : S × Circle, ¬ 0 < (q.2 : ℂ).im → ψ q = q) (q : S × Circle)
    (hq : ¬ 0 < (q.2 : ℂ).im) : ψ.symm q = q :=
  ψ.symm_apply_eq.2 (hψ q hq).symm

/-- A homeomorphism of `S × S¹` that fixes every point outside the open upper half
`S × {Im z > 0}` restricts to the closed upper half; read through `(x, h) ↦ (x, e^{iπh})` it is
a homeomorphism of `S × [0, 1]`. -/
noncomputable def halfCircleConj (ψ : S × Circle ≃ₜ S × Circle)
    (hψ : ∀ q : S × Circle, ¬ 0 < (q.2 : ℂ).im → ψ q = q) :
    S × unitInterval ≃ₜ S × unitInterval where
  toFun p := halfCircleRetract (ψ (halfCircleMap p))
  invFun p := halfCircleRetract (ψ.symm (halfCircleMap p))
  left_inv p := by
    beta_reduce
    rw [halfCircleMap_halfCircleRetract (im_nonneg_apply_of_fixes hψ (halfCircleMap_im_nonneg p)),
      ψ.symm_apply_apply, halfCircleRetract_halfCircleMap]
  right_inv p := by
    beta_reduce
    rw [halfCircleMap_halfCircleRetract
        (im_nonneg_apply_of_fixes (symm_apply_of_fixes hψ) (halfCircleMap_im_nonneg p)),
      ψ.apply_symm_apply, halfCircleRetract_halfCircleMap]
  continuous_toFun :=
    continuous_halfCircleRetract.comp (ψ.continuous.comp continuous_halfCircleMap)
  continuous_invFun :=
    continuous_halfCircleRetract.comp (ψ.symm.continuous.comp continuous_halfCircleMap)

/-- The induced homeomorphism of `S × [0, 1]` sends `p` to `p'` when the homeomorphism of
`S × S¹` sends the point over `p` to the point over `p'`. -/
theorem halfCircleConj_apply_of_eq (ψ : S × Circle ≃ₜ S × Circle)
    (hψ : ∀ q : S × Circle, ¬ 0 < (q.2 : ℂ).im → ψ q = q) {p p' : S × unitInterval}
    (h : ψ (halfCircleMap p) = halfCircleMap p') : halfCircleConj ψ hψ p = p' := by
  change halfCircleRetract (ψ (halfCircleMap p)) = p'
  rw [h, halfCircleRetract_halfCircleMap]

/-- The induced homeomorphism of `S × [0, 1]` fixes the bottom surface `S × 0` pointwise. -/
theorem halfCircleConj_zero (ψ : S × Circle ≃ₜ S × Circle)
    (hψ : ∀ q : S × Circle, ¬ 0 < (q.2 : ℂ).im → ψ q = q) (x : S) :
    halfCircleConj ψ hψ (x, 0) = (x, 0) := by
  refine halfCircleConj_apply_of_eq ψ hψ (hψ _ ?_)
  rw [halfCircleMap_im]
  simp

/-- The induced homeomorphism of `S × [0, 1]` fixes the top surface `S × 1` pointwise. -/
theorem halfCircleConj_one (ψ : S × Circle ≃ₜ S × Circle)
    (hψ : ∀ q : S × Circle, ¬ 0 < (q.2 : ℂ).im → ψ q = q) (x : S) :
    halfCircleConj ψ hψ (x, 1) = (x, 1) := by
  refine halfCircleConj_apply_of_eq ψ hψ (hψ _ ?_)
  rw [halfCircleMap_im]
  simp

end HalfCircle

section Rescale

/-- A homeomorphism of the unit interval fixing its end points which is the affine map
`h ↦ 1/4 + h/2` on `[δ, 1 - δ]`: the piecewise affine map with corners at `δ` and `1 - δ`. -/
theorem exists_homeomorph_unitInterval_eq_affine_on {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    ∃ ρ : unitInterval ≃ₜ unitInterval, ρ 0 = 0 ∧ ρ 1 = 1 ∧
      ∀ h : unitInterval, δ ≤ (h : ℝ) → (h : ℝ) ≤ 1 - δ → (ρ h : ℝ) = 1 / 4 + h / 2 := by
  set c : ℝ := 1 / (4 * δ) + 1 / 2 with hc
  have hc1 : 1 ≤ c := by
    rw [hc]
    have : 1 / 2 ≤ 1 / (4 * δ) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith
  have hcδ : c * δ = 1 / 4 + δ / 2 := by
    rw [hc]
    field_simp
  let f : ℝ → ℝ := fun h => max (min (c * h) (1 / 4 + h / 2)) (1 - c * (1 - h))
  have hfmono : StrictMono f := by
    intro a b hab
    refine max_lt_max (min_lt_min ?_ ?_) ?_
    · exact mul_lt_mul_of_pos_left hab (by linarith)
    · linarith
    · have := mul_lt_mul_of_pos_left hab (show (0 : ℝ) < c by linarith)
      linarith
  have hfcont : Continuous f := by
    simp only [f]
    fun_prop
  have hf0 : f 0 = 0 := by
    simp only [f]
    rw [mul_zero, zero_div, add_zero, sub_zero, mul_one, min_eq_left (by norm_num),
      max_eq_left (by linarith)]
  have hf1 : f 1 = 1 := by
    simp only [f]
    rw [sub_self, mul_zero, sub_zero, mul_one]
    exact max_eq_right (min_le_of_right_le (by norm_num))
  have hfmid : ∀ h : ℝ, δ ≤ h → h ≤ 1 - δ → f h = 1 / 4 + h / 2 := by
    intro h h1 h2
    simp only [f]
    have e1 : 1 / 4 + h / 2 ≤ c * h := by
      have : c * δ ≤ c * h - (h - δ) / 2 := by nlinarith
      linarith
    have e2 : 1 - c * (1 - h) ≤ 1 / 4 + h / 2 := by
      have : c * δ ≤ c * (1 - h) - ((1 - h) - δ) / 2 := by nlinarith
      linarith
    rw [min_eq_right e1, max_eq_left e2]
  have hfmem : ∀ h : unitInterval, f h ∈ Set.Icc (0 : ℝ) 1 := fun h =>
    ⟨hf0 ▸ hfmono.monotone h.2.1, hf1 ▸ hfmono.monotone h.2.2⟩
  let g : unitInterval → unitInterval := fun h => ⟨f h, hfmem h⟩
  have hginj : Function.Injective g := fun a b hab =>
    Subtype.ext (hfmono.injective (congrArg Subtype.val hab))
  have hgsurj : Function.Surjective g := by
    intro y
    have hy : (y : ℝ) ∈ Set.Icc (f 0) (f 1) := by rw [hf0, hf1]; exact y.2
    obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc zero_le_one hfcont.continuousOn hy
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  have hgcont : Continuous g := (hfcont.comp continuous_subtype_val).subtype_mk _
  exact ⟨hgcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hginj, hgsurj⟩),
    Subtype.ext hf0, Subtype.ext hf1, fun h h1 h2 => hfmid h h1 h2⟩

end Rescale

section Transfer

variable {S : Type*} [TopologicalSpace S]

/-- Point-set transfer of an isotopy extension from `S × S¹` to `S × [0, 1]`.  Let `ψ` be a
homeomorphism of `S × S¹` which fixes every point outside the open upper half `S × {Im z > 0}`,
and let `a k`, `b k` be points of `S × [0, 1]` at heights in `[δ, 1 - δ]` such that `ψ` carries
the image of `a k` to the image of `b k` under `(x, h) ↦ (x, e^{i(π/4 + πh/2)})`.  Then some
homeomorphism of `S × [0, 1]` fixes `S × 0` and `S × 1` pointwise and carries `a k` to `b k`. -/
theorem exists_homeomorph_of_fixes_lower_half {κ : Type*} {a b : κ → S × unitInterval} {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (ha : ∀ k, δ ≤ ((a k).2 : ℝ) ∧ ((a k).2 : ℝ) ≤ 1 - δ)
    (hb : ∀ k, δ ≤ ((b k).2 : ℝ) ∧ ((b k).2 : ℝ) ≤ 1 - δ)
    (ψ : S × Circle ≃ₜ S × Circle) (hψ : ∀ q : S × Circle, ¬ 0 < (q.2 : ℂ).im → ψ q = q)
    (hab : ∀ k, ψ ((a k).1, Circle.exp (π / 4 + π * ((a k).2 : ℝ) / 2)) =
      ((b k).1, Circle.exp (π / 4 + π * ((b k).2 : ℝ) / 2))) :
    ∃ Φ : S × unitInterval ≃ₜ S × unitInterval,
      (∀ x, Φ (x, 0) = (x, 0)) ∧ (∀ x, Φ (x, 1) = (x, 1)) ∧ ∀ k, Φ (a k) = b k := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_homeomorph_unitInterval_eq_affine_on hδ hδ'
  let τ : S × unitInterval ≃ₜ S × unitInterval := (Homeomorph.refl S).prodCongr ρ
  have hτ : ∀ p : S × unitInterval, δ ≤ (p.2 : ℝ) → (p.2 : ℝ) ≤ 1 - δ →
      halfCircleMap (τ p) = (p.1, Circle.exp (π / 4 + π * (p.2 : ℝ) / 2)) := by
    intro p h1 h2
    refine Prod.ext rfl ?_
    change Circle.exp (π * (ρ p.2 : ℝ)) = _
    rw [hρ p.2 h1 h2]
    congr 1
    ring
  refine ⟨τ.trans ((halfCircleConj ψ hψ).trans τ.symm), fun x => ?_, fun x => ?_, fun k => ?_⟩
  · change τ.symm (halfCircleConj ψ hψ (x, ρ 0)) = (x, 0)
    rw [hρ0, halfCircleConj_zero, Homeomorph.symm_apply_eq]
    exact Prod.ext rfl hρ0.symm
  · change τ.symm (halfCircleConj ψ hψ (x, ρ 1)) = (x, 1)
    rw [hρ1, halfCircleConj_one, Homeomorph.symm_apply_eq]
    exact Prod.ext rfl hρ1.symm
  · change τ.symm (halfCircleConj ψ hψ (τ (a k))) = b k
    rw [Homeomorph.symm_apply_eq]
    refine halfCircleConj_apply_of_eq ψ hψ ?_
    rw [hτ _ (ha k).1 (ha k).2, hτ _ (hb k).1 (hb k).2]
    exact hab k

end Transfer

namespace SurfaceLink

open scoped Manifold ContDiff

/-- A link in the interior of a thickened surface keeps a positive distance from the two
boundary surfaces. -/
theorem exists_pos_le_height (P : SurfaceLink) {n : ℕ}
    (L : Knot.Link (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) n)
    (hL : ∀ i t, ((L i t).2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i t, δ ≤ ((L i t).2 : ℝ) ∧ ((L i t).2 : ℝ) ≤ 1 - δ := by
  have hcont : ContinuousOn (fun p : P.S × unitInterval => (p.2 : ℝ)) L.carrier :=
    (continuous_subtype_val.comp continuous_snd).continuousOn
  rcases L.carrier.eq_empty_or_nonempty with hempty | hne
  · refine ⟨1, one_pos, fun i t => ?_⟩
    have := L.apply_mem_carrier i t
    rw [hempty] at this
    exact this.elim
  · obtain ⟨p₀, hp₀, hmin⟩ := L.isCompact_carrier.exists_isMinOn hne hcont
    obtain ⟨p₁, hp₁, hmax⟩ := L.isCompact_carrier.exists_isMaxOn hne hcont
    obtain ⟨i₀, t₀, rfl⟩ := Knot.Link.mem_carrier.1 hp₀
    obtain ⟨i₁, t₁, rfl⟩ := Knot.Link.mem_carrier.1 hp₁
    have h0 := (hL i₀ t₀).1
    have h1 := (hL i₁ t₁).2
    refine ⟨min ((L i₀ t₀).2 : ℝ) (1 - ((L i₁ t₁).2 : ℝ)), lt_min h0 (by linarith),
      fun i t => ⟨?_, ?_⟩⟩
    · exact (min_le_left _ _).trans (hmin (L.apply_mem_carrier i t))
    · have h2 : ((L i t).2 : ℝ) ≤ ((L i₁ t₁).2 : ℝ) := hmax (L.apply_mem_carrier i t)
      have h3 := min_le_right ((L i₀ t₀).2 : ℝ) (1 - ((L i₁ t₁).2 : ℝ))
      linarith

/-- **Isotopy extension in a thickened surface, for parametrized links.**  If two links `L₀` and
`L₁` in the interior of the thickened surface `S × [0, 1]` of `P` are isotopic, as parametrized
links in `S × [0, 1]`, then a homeomorphism of the thickened surface which fixes the two
boundary surfaces `S × 0` and `S × 1` pointwise carries the point `L₀ i t` to the point
`L₁ i t`, for every component `i` and every parameter `t`.  The intermediate links of the isotopy
may touch the boundary surfaces. -/
theorem exists_homeomorph_apply_eq_of_isotopic (P : SurfaceLink) {n : ℕ}
    (L₀ L₁ : Knot.Link (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) n)
    (h₀ : ∀ i t, ((L₀ i t).2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (h₁ : ∀ i t, ((L₁ i t).2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (h : L₀.IsotopicB L₁) :
    ∃ Φ : P.S × unitInterval ≃ₜ P.S × unitInterval,
      (∀ x, Φ (x, 0) = (x, 0)) ∧ (∀ x, Φ (x, 1) = (x, 1)) ∧ ∀ i t, Φ (L₀ i t) = L₁ i t := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  -- the isotopy, pushed into the closed manifold `S × S¹`
  let G : ℝ → Knot.Link (P.model.prod (𝓡 1)) (P.S × Circle) n := fun u =>
    (F u).map P.circleThickening P.contMDiff_circleThickening P.injective_circleThickening
      P.injective_mfderiv_circleThickening
  have hG : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (P.model.prod (𝓡 1)) ∞
      fun p : ℝ × ℝ => G p.1 i p.2 := fun i => P.contMDiff_circleThickening.comp (hF i)
  let U : Set (P.S × Circle) := {q | 0 < (q.2 : ℂ).im}
  have hU : IsOpen U :=
    isOpen_lt continuous_const
      (Complex.continuous_im.comp (continuous_subtype_val.comp continuous_snd))
  have hGU : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i t, G u i t ∈ U := by
    intro u _ i t
    change 0 < (Circle.exp (π / 4 + π * ((F u i t).2 : ℝ) / 2) : ℂ).im
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    have h0 := (F u i t).2.2.1
    have h1 := (F u i t).2.2.2
    have hπ := Real.pi_pos
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have : FiniteDimensional ℝ P.E :=
    FiniteDimensional.of_finrank_pos (by rw [P.finrank_eq]; exact Nat.zero_lt_two)
  obtain ⟨ψ, hψG, hψU⟩ := Knot.Link.exists_homeomorph_of_isotopy G hG hU hGU
  -- both end links stay away from the boundary surfaces
  obtain ⟨δ₀, hδ₀, hh₀⟩ := P.exists_pos_le_height (F 0) h₀
  obtain ⟨δ₁, hδ₁, hh₁⟩ := P.exists_pos_le_height (F 1) h₁
  have hmin₀ : min (min δ₀ δ₁) (1 / 2) ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hmin₁ : min (min δ₀ δ₁) (1 / 2) ≤ δ₁ := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨Φ, hΦ0, hΦ1, hΦ⟩ := exists_homeomorph_of_fixes_lower_half
    (a := fun k : Fin n × ℝ => F 0 k.1 k.2) (b := fun k : Fin n × ℝ => F 1 k.1 k.2)
    (lt_min (lt_min hδ₀ hδ₁) (by norm_num)) (min_le_right _ _)
    (fun k => by
      have := hh₀ k.1 k.2
      exact ⟨hmin₀.trans this.1, by linarith⟩)
    (fun k => by
      have := hh₁ k.1 k.2
      exact ⟨hmin₁.trans this.1, by linarith⟩)
    ψ hψU (fun k => hψG k.1 k.2)
  exact ⟨Φ, hΦ0, hΦ1, fun i t => hΦ (i, t)⟩

/-- Isotopy extension in a thickened surface for the link of a pair: if the link of `P` is
isotopic, as a parametrized link in the thickened surface `S × [0, 1]`, to a link `L` in the
interior, then a homeomorphism of the thickened surface which fixes the two boundary surfaces
pointwise carries the point `P.link i t` to the point `L i t`, for every component `i` and every
parameter `t`. -/
theorem exists_homeomorph_of_isotopic (P : SurfaceLink)
    (L : Knot.Link (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) P.n)
    (hL : ∀ i t, ((L i t).2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (h : P.link.IsotopicB L) :
    ∃ Φ : P.S × unitInterval ≃ₜ P.S × unitInterval,
      (∀ x, Φ (x, 0) = (x, 0)) ∧ (∀ x, Φ (x, 1) = (x, 1)) ∧ ∀ i t, Φ (P.link i t) = L i t :=
  P.exists_homeomorph_apply_eq_of_isotopic P.link L
    (fun i t => ⟨(P.mem_interior i t).1, (P.mem_interior i t).2⟩) hL h

/-- Isotopy extension in a thickened surface for oriented links with unnumbered components: if
the link of `P` is equivalent, as an oriented link in the thickened surface `S × [0, 1]`, to a
link `L` in the interior, then there are a relabelling `σ` of the components and a homeomorphism
of the thickened surface which fixes the two boundary surfaces pointwise and carries the point
`P.link (σ i) t` to the point `L i t`, for every component `i` and every parameter `t`. -/
theorem exists_perm_homeomorph_of_equivalent (P : SurfaceLink)
    (L : Knot.Link (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) P.n)
    (hL : ∀ i t, ((L i t).2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (h : P.link.Equivalent L) :
    ∃ (σ : Equiv.Perm (Fin P.n)) (Φ : P.S × unitInterval ≃ₜ P.S × unitInterval),
      (∀ x, Φ (x, 0) = (x, 0)) ∧ (∀ x, Φ (x, 1) = (x, 1)) ∧
        ∀ i t, Φ (P.link (σ i) t) = L i t := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨Φ, hΦ0, hΦ1, hΦ⟩ := P.exists_homeomorph_apply_eq_of_isotopic (P.link.reindex σ) L
    (fun i t => by
      rw [Knot.Link.reindex_apply]
      exact ⟨(P.mem_interior (σ i) t).1, (P.mem_interior (σ i) t).2⟩) hL hσ
  exact ⟨σ, Φ, hΦ0, hΦ1, fun i t => by rw [← hΦ i t, Knot.Link.reindex_apply]⟩

/-- **Isotopy extension in a thickened surface.**  If the link of `P` is equivalent, as an
oriented link in the thickened surface `S × [0, 1]`, to a link `L` in the interior, then a
homeomorphism of the thickened surface which fixes the two boundary surfaces `S × 0` and `S × 1`
pointwise carries the image of the link of `P` onto the image of `L`.  The intermediate links of
the isotopy may touch the boundary surfaces. -/
theorem exists_homeomorph_of_equivalent (P : SurfaceLink)
    (L : Knot.Link (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) P.n)
    (hL : ∀ i t, ((L i t).2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (h : P.link.Equivalent L) :
    ∃ Φ : P.S × unitInterval ≃ₜ P.S × unitInterval,
      (∀ x, Φ (x, 0) = (x, 0)) ∧ (∀ x, Φ (x, 1) = (x, 1)) ∧ Φ '' P.link.carrier = L.carrier := by
  obtain ⟨σ, Φ, hΦ0, hΦ1, hΦ⟩ := P.exists_perm_homeomorph_of_equivalent L hL h
  refine ⟨Φ, hΦ0, hΦ1, ?_⟩
  ext x
  simp only [Set.mem_image, Knot.Link.mem_carrier]
  constructor
  · rintro ⟨y, ⟨i, t, rfl⟩, rfl⟩
    exact ⟨σ.symm i, t, by rw [← hΦ, Equiv.apply_symm_apply]⟩
  · rintro ⟨i, t, rfl⟩
    exact ⟨P.link (σ i) t, ⟨σ i, t, rfl⟩, hΦ i t⟩

end SurfaceLink

end Virtual
