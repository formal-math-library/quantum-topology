/-
A block glued to itself along two rectangles is a solid torus and an interval bundle piece.
-/
import Canon.Lemmas.SkeinStructure.Guts.Arcs.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# A block glued to itself

Let a product of a closed disc with the interval be mapped into a Hausdorff space, injectively
but for the rectangles over two disjoint arcs of the rim, which are matched by the identity of the
arcs and of the interval kept or turned, coherently oriented.  The image is a solid torus: the
disc is turned into a square with the two arcs on opposite sides, and the fibres over the second
coordinate turn by half a turn along the first when the interval is turned.  With its two ends in
`P` it is an interval bundle piece.

## Main results

* `SkeinStructure.Guts.SelfGlued.nonempty_homeomorph_solidTorus`: the solid torus.
* `SkeinStructure.Guts.SelfGlued.isIntervalBundlePiece`: the interval bundle.
-/

open Set Topology Metric Filter Manifold3
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts

/-- Two maps of a compact space onto Hausdorff spaces with the same fibres have homeomorphic
targets. -/
theorem nonempty_homeomorph_of_sameFibres {K Y Z : Type*} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] [T2Space Z] {f : K → Y} {g : K → Z}
    (hf : Continuous f) (hg : Continuous g) (hfs : Function.Surjective f)
    (hgs : Function.Surjective g) (h : ∀ p q, f p = f q ↔ g p = g q) : Nonempty (Y ≃ₜ Z) := by
  let e : Y → Z := g ∘ Function.surjInv hfs
  have he : ∀ p, e (f p) = g p := fun p => (h _ _).1 (Function.surjInv_eq hfs _)
  have hcont : Continuous e :=
    ((hf.isClosedMap.isQuotientMap hf hfs).continuous_iff).2 (hg.congr fun p => (he p).symm)
  have : CompactSpace Y := ⟨hfs.range_eq ▸ isCompact_range hf⟩
  refine ⟨hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective e ⟨fun y y' hy => ?_, fun z => ?_⟩)⟩
  · obtain ⟨p, rfl⟩ := hfs y
    obtain ⟨q, rfl⟩ := hfs y'
    rw [he, he] at hy
    exact (h p q).2 hy
  · obtain ⟨p, rfl⟩ := hgs z
    exact ⟨f p, he p⟩

section Cone

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The radial extension of a map of the unit spheres. -/
def coneExtend (τ : sphere (0 : E) 1 → F) (x : E) : F :=
  ‖x‖ • Function.extend Subtype.val τ 0 (‖x‖⁻¹ • x)

/-- The direction of a vector lies on the sphere. -/
theorem direction_mem_sphere {x : E} (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

/-- The radial extension at the centre. -/
theorem coneExtend_zero (τ : sphere (0 : E) 1 → F) : coneExtend τ 0 = 0 := by
  simp [coneExtend]

/-- The radial extension away from the centre. -/
theorem coneExtend_of_ne (τ : sphere (0 : E) 1 → F) {x : E} (hx : x ≠ 0) :
    coneExtend τ x = ‖x‖ • τ ⟨_, direction_mem_sphere hx⟩ := by
  rw [coneExtend, ← Subtype.val_injective.extend_apply τ 0 ⟨_, direction_mem_sphere hx⟩]

/-- The radial extension keeps the norm. -/
theorem norm_coneExtend {τ : sphere (0 : E) 1 → F} (hτ : ∀ u, ‖τ u‖ = 1) (x : E) :
    ‖coneExtend τ x‖ = ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [coneExtend_zero]
  · rw [coneExtend_of_ne τ hx, norm_smul, norm_norm, hτ, mul_one]

/-- The radial extension of a continuous map is continuous. -/
theorem continuous_coneExtend {τ : sphere (0 : E) 1 → F} (hτ : ∀ u, ‖τ u‖ = 1)
    (hc : Continuous τ) : Continuous (coneExtend τ) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · rw [ContinuousAt, coneExtend_zero]
    refine squeeze_zero_norm (fun y => (norm_coneExtend hτ y).le) ?_
    simpa using (continuous_norm (E := E)).tendsto 0
  · have hc' : ContinuousOn (coneExtend τ) {0}ᶜ := by
      rw [continuousOn_iff_continuous_domRestrict]
      have h1 : Continuous fun y : ({0}ᶜ : Set E) => ‖(y : E)‖⁻¹ • (y : E) :=
        (continuous_subtype_val.norm.inv₀ fun y => norm_ne_zero_iff.2 y.2).smul
          continuous_subtype_val
      exact (continuous_subtype_val.norm.smul (hc.comp (h1.subtype_mk fun y =>
        direction_mem_sphere y.2))).congr fun y => (coneExtend_of_ne τ y.2).symm
    exact hc'.continuousAt (isOpen_compl_singleton.mem_nhds hx)

/-- On the sphere the radial extension is the map. -/
theorem coneExtend_coe (τ : sphere (0 : E) 1 → F) (u : sphere (0 : E) 1) :
    coneExtend τ u = τ u := by
  have hu : ‖(u : E)‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
  rw [coneExtend, hu, one_smul, inv_one, one_smul, Subtype.val_injective.extend_apply]

/-- The radial extension of an injective map is injective. -/
theorem injective_coneExtend {τ : sphere (0 : E) 1 → F} (hτ : ∀ u, ‖τ u‖ = 1)
    (hi : Function.Injective τ) : Function.Injective (coneExtend τ) := by
  intro x y hxy
  have hn : ‖x‖ = ‖y‖ := by rw [← norm_coneExtend hτ x, hxy, norm_coneExtend hτ]
  rcases eq_or_ne x 0 with rfl | hx
  · exact (norm_eq_zero.1 (hn.symm.trans norm_zero)).symm
  · have hy : y ≠ 0 := fun h => hx (norm_eq_zero.1 (hn.trans (by simp [h])))
    rw [coneExtend_of_ne τ hx, coneExtend_of_ne τ hy] at hxy
    have h2 := congrArg Subtype.val (hi (smul_right_injective F (norm_ne_zero_iff.2 hx)
      (hxy.trans (congrArg (· • τ ⟨_, direction_mem_sphere hy⟩) hn.symm))))
    simp only at h2
    rw [← hn] at h2
    exact smul_right_injective E (inv_ne_zero (norm_ne_zero_iff.2 hx)) h2

/-- The radial extension of a map onto the sphere is onto. -/
theorem exists_coneExtend_eq {τ : sphere (0 : E) 1 → F}
    (hs : ∀ w : F, ‖w‖ = 1 → ∃ u, τ u = w) (w : F) : ∃ x, coneExtend τ x = w := by
  rcases eq_or_ne w 0 with rfl | hw
  · exact ⟨0, coneExtend_zero τ⟩
  · obtain ⟨u, hu⟩ := hs (‖w‖⁻¹ • w) (mem_sphere_zero_iff_norm.1 (direction_mem_sphere hw))
    have hu1 : ‖(u : E)‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
    have hn : ‖‖w‖ • (u : E)‖ = ‖w‖ := by rw [norm_smul, norm_norm, hu1, mul_one]
    refine ⟨‖w‖ • (u : E), ?_⟩
    rw [coneExtend, hn, inv_smul_smul₀ (norm_ne_zero_iff.2 hw),
      Subtype.val_injective.extend_apply, hu, smul_inv_smul₀ (norm_ne_zero_iff.2 hw)]

/-- The radial extension of an odd map is odd. -/
theorem coneExtend_neg {τ : sphere (0 : E) 1 → F} (h : ∀ u, τ (-u) = -τ u) (x : E) :
    coneExtend τ (-x) = -coneExtend τ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [coneExtend_zero]
  · rw [coneExtend_of_ne τ hx, coneExtend_of_ne τ (neg_ne_zero.2 hx), ← smul_neg, ← h]
    exact congrArg₂ (· • ·) (norm_neg x) (congrArg τ (Subtype.ext (by simp)))

end Cone

/-- The direction of a point of the square's boundary on the circle. -/
def squareDirection (u : sphere (0 : ℝ × ℝ) 1) : ℂ :=
  ‖Complex.equivRealProdCLM.symm (u : ℝ × ℝ)‖⁻¹ • Complex.equivRealProdCLM.symm (u : ℝ × ℝ)

/-- The square turned round: a homeomorphism from the square onto the round disc. -/
def squareToDisc : ℝ × ℝ → ℂ :=
  coneExtend squareDirection

/-- The points of the square's boundary are not the centre. -/
theorem complex_ne_zero_of_mem_sphere (u : sphere (0 : ℝ × ℝ) 1) :
    Complex.equivRealProdCLM.symm (u : ℝ × ℝ) ≠ 0 := by
  intro h
  have hu : ‖(u : ℝ × ℝ)‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
  rw [(LinearEquiv.map_eq_zero_iff Complex.equivRealProdCLM.symm.toLinearEquiv).1 h,
    norm_zero] at hu
  exact zero_ne_one hu

/-- Directions have size one. -/
theorem norm_squareDirection (u : sphere (0 : ℝ × ℝ) 1) : ‖squareDirection u‖ = 1 := by
  rw [squareDirection, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (complex_ne_zero_of_mem_sphere u))]

/-- Turning the square round is continuous. -/
theorem continuous_squareToDisc : Continuous squareToDisc := by
  refine continuous_coneExtend norm_squareDirection ?_
  have h : Continuous fun u : sphere (0 : ℝ × ℝ) 1 =>
      Complex.equivRealProdCLM.symm (u : ℝ × ℝ) :=
    Complex.equivRealProdCLM.symm.continuous.comp continuous_subtype_val
  exact (h.norm.inv₀ fun u => norm_ne_zero_iff.2 (complex_ne_zero_of_mem_sphere u)).smul h

/-- Turning the square round keeps the norm. -/
theorem norm_squareToDisc (q : ℝ × ℝ) : ‖squareToDisc q‖ = ‖q‖ :=
  norm_coneExtend norm_squareDirection q

/-- Turning the square round is injective. -/
theorem injective_squareToDisc : Function.Injective squareToDisc := by
  refine injective_coneExtend norm_squareDirection fun u v h => Subtype.ext ?_
  set φ := Complex.equivRealProdCLM.symm
  have hu := complex_ne_zero_of_mem_sphere u
  have hv := complex_ne_zero_of_mem_sphere v
  set r := ‖φ (u : ℝ × ℝ)‖ * ‖φ (v : ℝ × ℝ)‖⁻¹
  have huv : (u : ℝ × ℝ) = r • (v : ℝ × ℝ) := by
    apply φ.injective
    rw [map_smul]
    calc φ (u : ℝ × ℝ) = ‖φ (u : ℝ × ℝ)‖ • (‖φ (u : ℝ × ℝ)‖⁻¹ • φ (u : ℝ × ℝ)) :=
          (smul_inv_smul₀ (norm_ne_zero_iff.2 hu) _).symm
      _ = r • φ (v : ℝ × ℝ) := by
          rw [show ‖φ (u : ℝ × ℝ)‖⁻¹ • φ (u : ℝ × ℝ) = _ from h, squareDirection, smul_smul]
  have hr : r = 1 := by
    have := congrArg norm huv
    rw [norm_smul, mem_sphere_zero_iff_norm.1 u.2, mem_sphere_zero_iff_norm.1 v.2, mul_one,
      Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (inv_nonneg.2 (norm_nonneg _)))]
      at this
    exact this.symm
  rw [huv, hr, one_smul]

/-- Turning the square round is onto. -/
theorem exists_squareToDisc_eq (w : ℂ) : ∃ q, squareToDisc q = w := by
  refine exists_coneExtend_eq (fun w hw => ?_) w
  set φ := Complex.equivRealProdCLM
  have hne : φ w ≠ 0 := fun h => by
    rw [(LinearEquiv.map_eq_zero_iff φ.toLinearEquiv).1 h, norm_zero] at hw
    exact zero_ne_one hw
  have hpos : 0 < ‖φ w‖ := norm_pos_iff.2 hne
  refine ⟨⟨‖φ w‖⁻¹ • φ w, ?_⟩, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  · simp only [squareDirection, map_smul]
    rw [φ.symm_apply_apply, norm_smul, hw, mul_one, norm_inv, norm_norm, inv_inv,
      smul_inv_smul₀ hpos.ne']

/-- Turning the square round commutes with the half turn. -/
theorem squareToDisc_neg (q : ℝ × ℝ) : squareToDisc (-q) = -squareToDisc q :=
  coneExtend_neg (fun u => by simp [squareDirection]) q

/-- The boundary of the square, traversed with breaks at the angles `c₀ < d₀ < c₁ < d₁`. -/
def squareLoop (c₀ d₀ c₁ d₁ θ : ℝ) : ℝ × ℝ :=
  if θ ≤ d₀ then (-1, 1 - 2 * ((θ - c₀) / (d₀ - c₀)))
  else if θ ≤ c₁ then (-1 + 2 * ((θ - d₀) / (c₁ - d₀)), -1)
  else if θ ≤ d₁ then (1, -1 + 2 * ((θ - c₁) / (d₁ - c₁)))
  else (1 - 2 * ((θ - d₁) / (c₀ + 2 * π - d₁)), 1)

/-- The disc may be turned into the square with two arcs of the rim going to two sides. -/
theorem exists_square {c₀ d₀ c₁ d₁ : ℝ} (h₀ : c₀ < d₀) (h₁ : d₀ < c₁) (h₂ : c₁ < d₁)
    (h₃ : d₁ < c₀ + 2 * π) :
    ∃ S : closedBall (0 : ℂ) 1 → ℝ × ℝ, Continuous S ∧ Function.Injective S ∧
      range S = closedBall 0 1 ∧
      (∀ θ ∈ Icc c₀ d₀, S (anglePoint θ) = (-1, 1 - 2 * ((θ - c₀) / (d₀ - c₀)))) ∧
      (∀ θ ∈ Icc c₁ d₁, S (anglePoint θ) = (1, -1 + 2 * ((θ - c₁) / (d₁ - c₁)))) ∧
      (∀ z, (S z).1 = -1 → z ∈ anglePoint '' Icc c₀ d₀) ∧
      ∀ z, (S z).1 = 1 → z ∈ anglePoint '' Icc c₁ d₁ := by
  set γ := squareLoop c₀ d₀ c₁ d₁ with hγ
  have e₀ : 0 < d₀ - c₀ := sub_pos.2 h₀
  have e₁ : 0 < c₁ - d₀ := sub_pos.2 h₁
  have e₂ : 0 < d₁ - c₁ := sub_pos.2 h₂
  have e₃ : 0 < c₀ + 2 * π - d₁ := sub_pos.2 h₃
  have hγc : Continuous γ := by
    unfold γ squareLoop
    refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const fun θ hθ => ?_
    · refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const fun θ hθ => ?_
      · refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
          fun θ hθ => ?_
        obtain rfl : θ = d₁ := hθ
        simp [div_self e₂.ne']
        norm_num
      · obtain rfl : θ = c₁ := hθ
        rw [if_pos h₂.le]
        simp [div_self e₁.ne']
        norm_num
    · obtain rfl : θ = d₀ := hθ
      rw [if_pos h₁.le]
      simp [div_self e₀.ne']
      norm_num
  -- the four sides
  have v₀ : ∀ θ ∈ Icc c₀ d₀, γ θ = (-1, 1 - 2 * ((θ - c₀) / (d₀ - c₀))) := fun θ hθ => by
    rw [hγ, squareLoop, if_pos hθ.2]
  have v₁ : ∀ θ ∈ Ioc d₀ c₁, γ θ = (-1 + 2 * ((θ - d₀) / (c₁ - d₀)), -1) := fun θ hθ => by
    rw [hγ, squareLoop, if_neg (not_le.2 hθ.1), if_pos hθ.2]
  have v₂ : ∀ θ ∈ Ioc c₁ d₁, γ θ = (1, -1 + 2 * ((θ - c₁) / (d₁ - c₁))) := fun θ hθ => by
    rw [hγ, squareLoop, if_neg (not_le.2 (h₁.trans hθ.1)), if_neg (not_le.2 hθ.1), if_pos hθ.2]
  have v₃ : ∀ θ, d₁ < θ → γ θ = (1 - 2 * ((θ - d₁) / (c₀ + 2 * π - d₁)), 1) := fun θ hθ => by
    rw [hγ, squareLoop, if_neg (not_le.2 ((h₁.trans h₂).trans hθ)),
      if_neg (not_le.2 (h₂.trans hθ)), if_neg (not_le.2 hθ)]
  have v₂' : ∀ θ ∈ Icc c₁ d₁, γ θ = (1, -1 + 2 * ((θ - c₁) / (d₁ - c₁))) := fun θ hθ => by
    rcases hθ.1.eq_or_lt with rfl | h
    · rw [v₁ _ ⟨h₁, le_rfl⟩]
      simp [div_self e₁.ne']
      norm_num
    · exact v₂ θ ⟨h, hθ.2⟩
  have hcases : ∀ θ ∈ Ico c₀ (c₀ + 2 * π),
      (θ ∈ Icc c₀ d₀ ∧ ∃ u ∈ Icc (0 : ℝ) 1, θ = c₀ + u * (d₀ - c₀) ∧ γ θ = (-1, 1 - 2 * u)) ∨
      (∃ u ∈ Ioc (0 : ℝ) 1, θ = d₀ + u * (c₁ - d₀) ∧ γ θ = (-1 + 2 * u, -1)) ∨
      (θ ∈ Icc c₁ d₁ ∧ ∃ u ∈ Ioc (0 : ℝ) 1, θ = c₁ + u * (d₁ - c₁) ∧ γ θ = (1, -1 + 2 * u)) ∨
      ∃ u ∈ Ioo (0 : ℝ) 1, θ = d₁ + u * (c₀ + 2 * π - d₁) ∧ γ θ = (1 - 2 * u, 1) := by
    intro θ hθ
    rcases le_or_gt θ d₀ with ha | ha
    · exact Or.inl ⟨⟨hθ.1, ha⟩, _, ⟨div_nonneg (sub_nonneg.2 hθ.1) e₀.le,
        (div_le_one e₀).2 (by linarith)⟩, by field_simp; ring, v₀ θ ⟨hθ.1, ha⟩⟩
    rcases le_or_gt θ c₁ with hb | hb
    · exact Or.inr (Or.inl ⟨_, ⟨div_pos (sub_pos.2 ha) e₁, (div_le_one e₁).2 (by linarith)⟩,
        by field_simp; ring, v₁ θ ⟨ha, hb⟩⟩)
    rcases le_or_gt θ d₁ with hc | hc
    · exact Or.inr (Or.inr (Or.inl ⟨⟨hb.le, hc⟩, _, ⟨div_pos (sub_pos.2 hb) e₂,
        (div_le_one e₂).2 (by linarith)⟩, by field_simp; ring, v₂ θ ⟨hb, hc⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨_, ⟨div_pos (sub_pos.2 hc) e₃,
        (div_lt_one e₃).2 (by linarith [hθ.2])⟩, by field_simp; ring, v₃ θ hc⟩))
  have hnorm : ∀ θ ∈ Ico c₀ (c₀ + 2 * π), ‖γ θ‖ = 1 := by
    intro θ hθ
    rcases hcases θ hθ with ⟨-, u, hu, -, e⟩ | ⟨u, hu, -, e⟩ | ⟨-, u, hu, -, e⟩ | ⟨u, hu, -, e⟩
    all_goals
      rw [e, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    all_goals simp only [abs_neg, abs_one]
    all_goals first
      | exact max_eq_left (abs_le.2 ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩)
      | exact max_eq_right (abs_le.2 ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩)
  have hinj : InjOn γ (Ico c₀ (c₀ + 2 * π)) := by
    intro θ hθ θ' hθ' he
    rcases hcases θ hθ with ⟨-, u, hu, eθ, e⟩ | ⟨u, hu, eθ, e⟩ | ⟨-, u, hu, eθ, e⟩ |
      ⟨u, hu, eθ, e⟩ <;>
    rcases hcases θ' hθ' with ⟨-, u', hu', eθ', e'⟩ | ⟨u', hu', eθ', e'⟩ | ⟨-, u', hu', eθ', e'⟩ |
      ⟨u', hu', eθ', e'⟩ <;>
    rw [e, e', Prod.mk.injEq] at he
    all_goals first
      | (rw [eθ, eθ', show u = u' by linarith [he.1, he.2]]; done)
      | linarith [he.1, he.2, hu.1, hu.2, hu'.1, hu'.2]
  have hsurj : ∀ q : ℝ × ℝ, ‖q‖ = 1 → ∃ θ ∈ Ico c₀ (c₀ + 2 * π), γ θ = q := by
    rintro ⟨x, y⟩ hq
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hq
    simp only at hq
    obtain ⟨hx1, hx2⟩ := abs_le.1 (le_of_max_le_left hq.le)
    obtain ⟨hy1, hy2⟩ := abs_le.1 (le_of_max_le_right hq.le)
    have hπ : d₁ ≤ c₀ + 2 * π := h₃.le
    rcases eq_or_lt_of_le hx1 with rfl | hxl
    · refine ⟨c₀ + (1 - y) / 2 * (d₀ - c₀), ⟨by nlinarith, by nlinarith⟩, ?_⟩
      rw [v₀ _ ⟨by nlinarith, by nlinarith⟩]
      ext
      · rfl
      · field_simp
        ring
    rcases eq_or_lt_of_le hy1 with rfl | hyl
    · refine ⟨d₀ + (1 + x) / 2 * (c₁ - d₀), ⟨by nlinarith, by nlinarith⟩, ?_⟩
      rw [v₁ _ ⟨by nlinarith, by nlinarith⟩]
      ext
      · field_simp
        ring
      · rfl
    rcases eq_or_lt_of_le hx2 with rfl | hxu
    · refine ⟨c₁ + (1 + y) / 2 * (d₁ - c₁), ⟨by nlinarith, by nlinarith⟩, ?_⟩
      rw [v₂ _ ⟨by nlinarith, by nlinarith⟩]
      ext
      · rfl
      · field_simp
        ring
    obtain rfl : y = 1 := by
      rcases max_choice |x| |y| with h | h <;> rw [h] at hq
      · exact absurd hq (abs_lt.2 ⟨hxl, hxu⟩).ne
      · rcases eq_or_lt_of_le hy2 with rfl | hyu
        · rfl
        · exact absurd hq (abs_lt.2 ⟨hyl, hyu⟩).ne
    refine ⟨d₁ + (1 - x) / 2 * (c₀ + 2 * π - d₁), ⟨by nlinarith, by nlinarith⟩, ?_⟩
    rw [v₃ _ (by nlinarith)]
    ext
    · field_simp
      ring
    · rfl
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  have hend : γ c₀ = γ (c₀ + 2 * π) := by
    rw [v₀ _ ⟨le_rfl, h₀.le⟩, v₃ _ h₃]
    simp [div_self e₃.ne']
    norm_num
  let τ : sphere (0 : ℂ) 1 → ℝ × ℝ := fun u =>
    AddCircle.liftIco (2 * π) c₀ γ
      (AddCircle.homeomorphCircle'.symm ⟨u, mem_sphere_zero_iff_norm.2
        (mem_sphere_zero_iff_norm.1 u.2)⟩)
  have hval : ∀ θ ∈ Ico c₀ (c₀ + 2 * π),
      τ ⟨Circle.exp θ, mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)⟩ = γ θ := by
    intro θ hθ
    simp only [τ]
    rw [show (⟨(Circle.exp θ : ℂ), _⟩ : Circle) =
      AddCircle.homeomorphCircle' (θ : AddCircle (2 * π))
      from Subtype.ext rfl, Homeomorph.symm_apply_apply]
    exact AddCircle.liftIco_coe_apply hθ
  have hrep : ∀ u : sphere (0 : ℂ) 1, ∃ θ ∈ Ico c₀ (c₀ + 2 * π),
      u = ⟨Circle.exp θ, mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)⟩ := by
    intro u
    obtain ⟨θ, hθ, he⟩ := exists_anglePoint_eq (z := ⟨u, sphere_subset_closedBall u.2⟩)
      (mem_sphere_zero_iff_norm.1 u.2) c₀
    exact ⟨θ, hθ, Subtype.ext (congrArg Subtype.val he).symm⟩
  have hτn : ∀ u, ‖τ u‖ = 1 := fun u => by
    obtain ⟨θ, hθ, rfl⟩ := hrep u
    rw [hval θ hθ, hnorm θ hθ]
  have hτc : Continuous τ :=
    (AddCircle.liftIco_continuous hend hγc.continuousOn).comp
      (AddCircle.homeomorphCircle'.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
  have hτi : Function.Injective τ := fun u v huv => by
    obtain ⟨θ, hθ, rfl⟩ := hrep u
    obtain ⟨θ', hθ', rfl⟩ := hrep v
    rw [hval θ hθ, hval θ' hθ'] at huv
    obtain rfl := hinj hθ hθ' huv
    rfl
  let S : closedBall (0 : ℂ) 1 → ℝ × ℝ := fun z => coneExtend τ z
  have hSa : ∀ θ ∈ Ico c₀ (c₀ + 2 * π), S (anglePoint θ) = γ θ := fun θ hθ => by
    show coneExtend τ
      ((⟨Circle.exp θ, mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)⟩ : sphere (0 : ℂ) 1) : ℂ) = _
    rw [coneExtend_coe, hval θ hθ]
  have hside : ∀ z, ∀ x : ℝ, |x| = 1 → (S z).1 = x →
      ∃ θ ∈ Ico c₀ (c₀ + 2 * π), anglePoint θ = z ∧ (γ θ).1 = x := by
    intro z x hx hz
    have h1 : ‖(z : ℂ)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 z.2) <| calc
      (1 : ℝ) = ‖(S z).1‖ := by rw [hz, Real.norm_eq_abs, hx]
      _ ≤ ‖S z‖ := norm_fst_le _
      _ = ‖(z : ℂ)‖ := norm_coneExtend hτn _
    obtain ⟨θ, hθ, rfl⟩ := exists_anglePoint_eq h1 c₀
    exact ⟨θ, hθ, rfl, by rw [← hSa θ hθ, hz]⟩
  refine ⟨S, (continuous_coneExtend hτn hτc).comp continuous_subtype_val,
    (injective_coneExtend hτn hτi).comp Subtype.val_injective, ?_, ?_, ?_, fun z hz => ?_,
    fun z hz => ?_⟩
  · ext q
    rw [mem_closedBall_zero_iff]
    constructor
    · rintro ⟨z, rfl⟩
      rw [norm_coneExtend hτn]
      exact mem_closedBall_zero_iff.1 z.2
    · intro hq
      obtain ⟨x, rfl⟩ := exists_coneExtend_eq (τ := τ) (fun w hw => by
        obtain ⟨θ, hθ, rfl⟩ := hsurj w hw
        exact ⟨_, hval θ hθ⟩) q
      rw [norm_coneExtend hτn] at hq
      exact ⟨⟨x, mem_closedBall_zero_iff.2 hq⟩, rfl⟩
  · exact fun θ hθ => by rw [hSa θ ⟨hθ.1, by linarith [hθ.2]⟩, v₀ θ hθ]
  · exact fun θ hθ => by rw [hSa θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, v₂' θ hθ]
  · obtain ⟨θ, hθ, rfl, hx⟩ := hside z (-1) (by simp) hz
    rcases hcases θ hθ with ⟨hm, -⟩ | ⟨u, hu, -, e⟩ | ⟨-, u, hu, -, e⟩ | ⟨u, hu, -, e⟩
    · exact ⟨θ, hm, rfl⟩
    all_goals
      rw [e] at hx
      simp only at hx
      linarith [hu.1, hu.2]
  · obtain ⟨θ, hθ, rfl, hx⟩ := hside z 1 (by simp) hz
    rcases hcases θ hθ with ⟨-, u, hu, -, e⟩ | ⟨u, hu, eθ, e⟩ | ⟨hm, -⟩ | ⟨u, hu, -, e⟩
    · rw [e] at hx
      norm_num at hx
    · rw [e] at hx
      simp only at hx
      obtain rfl : u = 1 := by linarith
      exact ⟨θ, ⟨by linarith, by linarith⟩, rfl⟩
    · exact ⟨θ, hm, rfl⟩
    · rw [e] at hx
      simp only at hx
      linarith [hu.1]

/-- The affine parameter of a segment runs in the segment. -/
theorem add_mul_sub_mem_uIcc (a b : ℝ) (t : I) : a + t * (b - a) ∈ uIcc a b := by
  rcases le_total a b with h | h
  · rw [uIcc_of_le h]
    exact ⟨by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1, t.2.2]⟩
  · rw [uIcc_of_ge h]
    exact ⟨by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1, t.2.2]⟩

/-- A block glued to itself: the map, with the angles of the two arcs and the turn. -/
structure SelfGlued {X : Type*} [TopologicalSpace X] (G : closedBall (0 : ℂ) 1 × I → X)
    (first last : Bool → ℝ) (f : Bool) : Prop where
  continuous : Continuous G
  ne (o : Bool) : first o ≠ last o
  lt (o : Bool) : |last o - first o| < 2 * π
  disjoint : Disjoint (range (rimArc (first false) (last false)))
    (range (rimArc (first true) (last true)))
  orient : first false < last false ↔ (first true < last true ↔ f = true)
  eq_iff (p p' : closedBall (0 : ℂ) 1 × I) : G p = G p' ↔ p = p' ∨ ∃ o t,
    p.1 = rimArc (first o) (last o) t ∧ p'.1 = rimArc (first !o) (last !o) t ∧
      p'.2 = turnHeight f p.2

variable {X : Type*} [TopologicalSpace X] {G : closedBall (0 : ℂ) 1 × I → X}
  {first last : Bool → ℝ} {f : Bool}

/-- **A block glued to itself is a solid torus.** -/
theorem SelfGlued.nonempty_homeomorph_solidTorus [T2Space X] (h : SelfGlued G first last f) :
    Nonempty (range G ≃ₜ closedBall (0 : ℂ) 1 × Circle) := by
  -- put the second arc after the first one
  set c₀ := min (first false) (last false) with hc₀
  set d₀ := max (first false) (last false) with hd₀
  have h₀ : c₀ < d₀ := min_lt_max.2 (h.ne false)
  obtain ⟨n, hn⟩ := exists_shift (a := first true) (b := last true) (c := c₀) (d := d₀) h₀.le (by
    rw [← range_rimArc, ← uIcc, ← range_rimArc]
    exact h.disjoint.symm)
  set a₁ := first true + n * (2 * π) with ha₁
  set b₁ := last true + n * (2 * π) with hb₁
  have hne₁ : a₁ ≠ b₁ := fun e => h.ne true (add_right_cancel e)
  have hm₁ := hn (left_mem_uIcc : a₁ ∈ uIcc a₁ b₁)
  have hm₂ := hn (right_mem_uIcc : b₁ ∈ uIcc a₁ b₁)
  obtain ⟨S, hSc, hSi, hSr, hS₀, hS₁, hSm, hSp⟩ := exists_square h₀ (lt_min hm₁.1 hm₂.1)
    (min_lt_max.2 hne₁) (max_lt hm₁.2 hm₂.2)
  set ε₀ : ℝ := if first false < last false then -1 else 1 with hε₀
  set ε₁ : ℝ := if first true < last true then 1 else -1 with hε₁
  set K : ℝ := if f = true then -1 else 1 with hK
  have hε : ε₁ = K * ε₀ := by
    have := h.orient
    rw [hε₀, hε₁, hK]
    by_cases h1 : first false < last false <;> by_cases h2 : first true < last true <;>
      cases hf : f <;> simp [h1, h2, hf] at this ⊢
  have harc₀ : ∀ t : I, S (rimArc (first false) (last false) t) = (-1, ε₀ * (2 * (t : ℝ) - 1)) := by
    intro t
    have hmem : first false + t * (last false - first false) ∈ Icc c₀ d₀ :=
      add_mul_sub_mem_uIcc _ _ t
    rw [rimArc, hS₀ _ hmem, hε₀]
    refine Prod.ext rfl ?_
    rcases lt_or_gt_of_ne (h.ne false) with hlt | hlt
    · rw [if_pos hlt, hc₀, hd₀, min_eq_left hlt.le, max_eq_right hlt.le, add_sub_cancel_left,
        mul_div_cancel_right₀ _ (sub_pos.2 hlt).ne']
      ring
    · rw [if_neg hlt.not_gt, hc₀, hd₀, min_eq_right hlt.le, max_eq_left hlt.le]
      field_simp [(sub_pos.2 hlt).ne']
      ring
  have harc₁ : ∀ t : I, S (rimArc (first true) (last true) t) = (1, ε₁ * (2 * (t : ℝ) - 1)) := by
    intro t
    have hmem : a₁ + t * (b₁ - a₁) ∈ Icc (min a₁ b₁) (max a₁ b₁) := add_mul_sub_mem_uIcc _ _ t
    rw [← rimArc_add_int _ _ n, ← ha₁, ← hb₁, rimArc, hS₁ _ hmem, hε₁]
    refine Prod.ext rfl ?_
    rcases lt_or_gt_of_ne hne₁ with hlt | hlt
    · rw [if_pos (lt_of_add_lt_add_right hlt), min_eq_left hlt.le, max_eq_right hlt.le,
        add_sub_cancel_left, mul_div_cancel_right₀ _ (sub_pos.2 hlt).ne']
      ring
    · rw [if_neg (lt_of_add_lt_add_right hlt).not_gt, min_eq_right hlt.le,
        max_eq_left hlt.le]
      field_simp [(sub_pos.2 hlt).ne']
      ring
  have hleft : ∀ z, (S z).1 = -1 → ∃ t, z = rimArc (first false) (last false) t := fun z hz => by
    have := hSm z hz
    rw [hc₀, hd₀, ← uIcc, ← range_rimArc] at this
    obtain ⟨t, ht⟩ := this
    exact ⟨t, ht.symm⟩
  have hright : ∀ z, (S z).1 = 1 → ∃ t, z = rimArc (first true) (last true) t := fun z hz => by
    have := hSp z hz
    rw [← uIcc, ← range_rimArc, ha₁, hb₁, rimArc_add_int] at this
    obtain ⟨t, ht⟩ := this
    exact ⟨t, ht.symm⟩
  have hSmem : ∀ z, |(S z).1| ≤ 1 ∧ |(S z).2| ≤ 1 := fun z => by
    have : S z ∈ closedBall 0 1 := hSr ▸ mem_range_self z
    rw [mem_closedBall_zero_iff, Prod.norm_def] at this
    exact ⟨le_of_max_le_left this, le_of_max_le_right this⟩
  -- the fibre coordinate and the rotation
  let κ : ℝ := if f = true then π else 0
  let ω : ℝ → ℂ := fun x => (Circle.exp (κ * ((x + 1) / 2)) : ℂ)
  have hω : ∀ x, ‖ω x‖ = 1 := fun x => Circle.norm_coe _
  have hω₀ : ω (-1) = 1 := by simp [ω]
  have hω₁ : ω 1 = (K : ℂ) := by
    have : κ * ((1 + 1) / 2) = κ := by ring
    simp only [ω, this, κ, hK, Circle.coe_exp]
    split_ifs <;> simp [Complex.exp_pi_mul_I]
  let fib : closedBall (0 : ℂ) 1 × I → ℝ × ℝ := fun p => ((S p.1).2, 2 * (p.2 : ℝ) - 1)
  let F : closedBall (0 : ℂ) 1 × I → closedBall (0 : ℂ) 1 × Circle := fun p =>
    (⟨ω (S p.1).1 * squareToDisc (fib p), by
      rw [mem_closedBall_zero_iff, norm_mul, hω, one_mul, norm_squareToDisc, Prod.norm_def]
      exact max_le (hSmem p.1).2 (abs_le.2 ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩)⟩,
      Circle.exp (π * ((S p.1).1 + 1)))
  have hFc : Continuous F := by
    refine Continuous.prodMk (Continuous.subtype_mk (Continuous.mul ?_ ?_) _) ?_
    · exact continuous_subtype_val.comp (Circle.exp.continuous.comp (by fun_prop))
    · exact continuous_squareToDisc.comp (by fun_prop)
    · exact Circle.exp.continuous.comp (by fun_prop)
  have hFs : Function.Surjective F := by
    rintro ⟨⟨w, hw⟩, e⟩
    obtain ⟨θ, hθ, he⟩ : ∃ θ ∈ Ico (0 : ℝ) (0 + 2 * π), Circle.exp θ = e := by
      obtain ⟨θ, hθ, he⟩ := exists_anglePoint_eq (z := ⟨e, mem_closedBall_zero_iff.2
        (Circle.norm_coe e).le⟩) (Circle.norm_coe e) 0
      exact ⟨θ, hθ, Subtype.ext (congrArg Subtype.val he :)⟩
    set x := θ / π - 1 with hx
    obtain ⟨q, hq⟩ := exists_squareToDisc_eq ((ω x)⁻¹ * w)
    have hqn : ‖q‖ ≤ 1 := by
      rw [← norm_squareToDisc, hq, norm_mul, norm_inv, hω, inv_one, one_mul]
      exact mem_closedBall_zero_iff.1 hw
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hqn
    have hxy : (x, q.1) ∈ closedBall (0 : ℝ × ℝ) 1 := by
      rw [mem_closedBall_zero_iff, Prod.norm_def]
      refine max_le (abs_le.2 ⟨?_, ?_⟩) (le_of_max_le_left hqn)
      · linarith [div_nonneg hθ.1 Real.pi_pos.le]
      · have : θ / π ≤ 2 := (div_le_iff₀ Real.pi_pos).2 (by linarith [hθ.2])
        linarith
    rw [← hSr] at hxy
    obtain ⟨z, hz⟩ := hxy
    obtain ⟨hl, hu⟩ := abs_le.1 (le_of_max_le_right hqn)
    refine ⟨(z, ⟨(q.2 + 1) / 2, by linarith, by linarith⟩), Prod.ext (Subtype.ext ?_) ?_⟩
    · have h2 : 2 * ((q.2 + 1) / 2) - 1 = q.2 := by ring
      show ω (S z).1 * squareToDisc ((S z).2, 2 * ((q.2 + 1) / 2) - 1) = w
      rw [hz, h2]
      show ω x * squareToDisc q = w
      rw [hq, ← mul_assoc, mul_inv_cancel₀ (fun h0 => by simpa [h0] using hω x), one_mul]
    · show Circle.exp (π * ((S z).1 + 1)) = e
      rw [hz, ← he]
      congr 1
      rw [hx]
      field_simp
      ring
  have hsq : ∀ {y y' : ℝ} {s s' : I},
      squareToDisc (y, 2 * (s : ℝ) - 1) = (K : ℂ) * squareToDisc (y', 2 * (s' : ℝ) - 1) ↔
        y = K * y' ∧ s' = turnHeight f s := by
    intro y y' s s'
    rw [hK]
    cases hf : f
    · simp only [Bool.false_eq_true, if_false, Complex.ofReal_one, one_mul, turnHeight,
        injective_squareToDisc.eq_iff, Prod.mk.injEq, sub_left_inj,
        mul_right_inj' (two_ne_zero : (2 : ℝ) ≠ 0)]
      exact and_congr_right fun _ => Subtype.coe_injective.eq_iff.trans eq_comm
    · simp only [if_true, Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul, turnHeight,
        ← squareToDisc_neg, Prod.neg_mk, injective_squareToDisc.eq_iff, Prod.mk.injEq]
      refine and_congr_right fun _ => ⟨fun e => Subtype.ext ?_, fun e => ?_⟩
      · rw [unitInterval.coe_symm_eq]
        linarith
      · rw [e, unitInterval.coe_symm_eq]
        ring
  have hcirc : ∀ x x' : ℝ, |x| ≤ 1 → |x'| ≤ 1 →
      (Circle.exp (π * (x + 1)) = Circle.exp (π * (x' + 1)) ↔
        x = x' ∨ (x = -1 ∧ x' = 1) ∨ (x = 1 ∧ x' = -1)) := by
    intro x x' hx hx'
    obtain ⟨hxl, hxu⟩ := abs_le.1 hx
    obtain ⟨hxl', hxu'⟩ := abs_le.1 hx'
    constructor
    · intro e
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e
      have hd : x - x' = 2 * m := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
      have hm1 : m ≤ 1 := by
        by_contra hgt
        have : (2 : ℝ) ≤ m := by exact_mod_cast (not_le.1 hgt : 1 < m)
        linarith
      have hm2 : -1 ≤ m := by
        by_contra hgt
        have : (m : ℝ) ≤ -2 := by exact_mod_cast (show m ≤ -2 by omega)
        linarith
      obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
      · exact Or.inr (Or.inl ⟨by push_cast at hd; linarith, by push_cast at hd; linarith⟩)
      · exact Or.inl (by push_cast at hd; linarith)
      · exact Or.inr (Or.inr ⟨by push_cast at hd; linarith, by push_cast at hd; linarith⟩)
    · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · exact Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩
      · exact Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩
  -- the rectangles over the two arcs are matched
  have hmatch : ∀ t s, F (rimArc (first false) (last false) t, s) =
      F (rimArc (first true) (last true) t, turnHeight f s) := by
    intro t s
    refine Prod.ext (Subtype.ext ?_) ?_
    · show ω _ * squareToDisc _ = ω _ * squareToDisc _
      simp only [fib, harc₀, harc₁, hω₀, hω₁, one_mul]
      refine hsq.2 ⟨?_, rfl⟩
      rw [hε]
      rcases (show K = 1 ∨ K = -1 by rw [hK]; split_ifs <;> simp) with e | e <;> rw [e] <;> ring
    · show Circle.exp _ = Circle.exp _
      simp only [harc₀, harc₁]
      exact Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩
  have hsep : ∀ p p', (S p.1).1 = -1 → (S p'.1).1 = 1 → F p = F p' →
      ∃ t, p.1 = rimArc (first false) (last false) t ∧
        p'.1 = rimArc (first true) (last true) t ∧ p'.2 = turnHeight f p.2 := by
    rintro ⟨z, s⟩ ⟨z', s'⟩ hz hz' e
    obtain ⟨t, rfl⟩ := hleft z hz
    obtain ⟨t', rfl⟩ := hright z' hz'
    have h1 : ω _ * squareToDisc _ = ω _ * squareToDisc _ := congrArg (fun q => ((q.1 : _) : ℂ)) e
    simp only [fib, harc₀, harc₁, hω₀, hω₁, one_mul] at h1
    obtain ⟨hy, hs⟩ := hsq.1 h1
    have ht : t = t' := by
      rw [hε] at hy
      refine Subtype.ext ?_
      rcases (show K = 1 ∨ K = -1 by rw [hK]; split_ifs <;> simp) with eK | eK <;>
        rcases (show ε₀ = 1 ∨ ε₀ = -1 by rw [hε₀]; split_ifs <;> simp) with eε | eε <;>
        rw [eK, eε] at hy <;> linarith
    subst ht
    exact ⟨t, rfl, rfl, hs⟩
  have hker : ∀ p p', G p = G p' ↔ F p = F p' := by
    intro p p'
    rw [h.eq_iff]
    constructor
    · rintro (rfl | ⟨o, t, h1, h2, h3⟩)
      · rfl
      · obtain ⟨z, s⟩ := p
        obtain ⟨z', s'⟩ := p'
        simp only at h1 h2 h3
        subst h1 h2 h3
        cases o
        · exact hmatch t s
        · have := hmatch t (turnHeight f s)
          rw [turnHeight_turnHeight] at this
          exact this.symm
    · intro e
      have he2 := congrArg Prod.snd e
      rcases (hcirc _ _ (hSmem p.1).1 (hSmem p'.1).1).1 he2 with hx | ⟨hx, hx'⟩ | ⟨hx, hx'⟩
      · have h1 : ω _ * squareToDisc _ = ω _ * squareToDisc _ :=
          congrArg (fun q => ((q.1 : _) : ℂ)) e
        rw [hx] at h1
        have h2 := injective_squareToDisc (mul_left_cancel₀
          (fun h0 => by simpa [h0] using hω (S p'.1).1) h1)
        simp only [fib, Prod.mk.injEq] at h2
        refine Or.inl (Prod.ext (hSi (Prod.ext hx h2.1)) (Subtype.ext ?_))
        linarith [h2.2]
      · obtain ⟨t, h1, h2, h3⟩ := hsep p p' hx hx' e
        exact Or.inr ⟨false, t, h1, h2, h3⟩
      · obtain ⟨t, h1, h2, h3⟩ := hsep p' p hx' hx e.symm
        exact Or.inr ⟨true, t, h2, h1, by rw [h3, turnHeight_turnHeight]⟩
  exact nonempty_homeomorph_of_sameFibres (f := rangeFactorization G)
    (h.continuous.subtype_mk _) hFc rangeFactorization_surjective hFs
    fun p q => by rw [← hker]; exact Subtype.ext_iff

/-- The height at parameter `s` of the half of a fibre from the middle to an end. -/
def halfHeight (e : Bool) (s : I) : I :=
  ⟨1 / 2 + (if e then 1 else -1) * (s : ℝ) / 2, by
    obtain ⟨h0, h1⟩ := s.2
    cases e <;> constructor <;>
      simp only [Bool.false_eq_true, if_false, if_true] <;> linarith⟩

/-- The half of a fibre is continuous. -/
theorem continuous_halfHeight (e : Bool) : Continuous (halfHeight e) :=
  Continuous.subtype_mk (by fun_prop) _

/-- The value of the height on the half of a fibre. -/
@[simp] theorem coe_halfHeight (e : Bool) (s : I) :
    (halfHeight e s : ℝ) = 1 / 2 + (if e then 1 else -1) * (s : ℝ) / 2 :=
  rfl

/-- The halves end at the ends. -/
theorem halfHeight_one (e : Bool) : halfHeight e 1 = if e then 1 else 0 := by
  cases e <;> ext <;> norm_num

/-- Turning exchanges the halves. -/
theorem turnHeight_halfHeight (f e : Bool) (s : I) :
    turnHeight f (halfHeight e s) = halfHeight (f ^^ e) s := by
  cases f <;> cases e <;> ext <;>
    simp only [turnHeight, Bool.false_eq_true, if_false, if_true, Bool.false_bne, Bool.bne_false,
      Bool.true_bne, unitInterval.coe_symm_eq, coe_halfHeight, Bool.not_true] <;>
    ring

/-- The halves meet only at the middle. -/
theorem halfHeight_eq_iff {e e' : Bool} {s s' : I} :
    halfHeight e s = halfHeight e' s' ↔ s = s' ∧ (e = e' ∨ s = 0) := by
  constructor
  · intro h
    have h' := congrArg Subtype.val h
    simp only [coe_halfHeight] at h'
    cases e <;> cases e' <;> simp only [Bool.false_eq_true, if_false, if_true] at h'
    case false.false => exact ⟨Subtype.ext (by linarith), Or.inl rfl⟩
    case true.true => exact ⟨Subtype.ext (by linarith), Or.inl rfl⟩
    all_goals
      have hs : (s : ℝ) = 0 := by linarith [s.2.1, s'.2.1]
      exact ⟨Subtype.ext (by linarith [s'.2.1]), Or.inr (Subtype.ext hs)⟩
  · rintro ⟨rfl, rfl | rfl⟩
    · rfl
    · ext
      cases e <;> cases e' <;> simp

/-- **A block glued to itself is an interval bundle piece.** -/
theorem SelfGlued.isIntervalBundlePiece [T2Space X] (h : SelfGlued G first last f) {P : Set X}
    (hP : ∀ p, G p ∈ P ↔ p.2 = 0 ∨ p.2 = 1) : IsIntervalBundlePiece P (range G) := by
  have hend : ∀ q : closedBall (0 : ℂ) 1 × Bool, G (q.1, halfHeight q.2 1) ∈ range G ∩ P :=
    fun q => ⟨mem_range_self _, (hP _).2 (by rw [halfHeight_one]; cases q.2 <;> simp)⟩
  let Φ : closedBall (0 : ℂ) 1 × Bool → ↥(range G ∩ P) := fun q =>
    ⟨G (q.1, halfHeight q.2 1), hend q⟩
  have hΦc : Continuous Φ := Continuous.subtype_mk (h.continuous.comp
    (continuous_fst.prodMk
      ((continuous_of_discreteTopology (f := fun e => halfHeight e 1)).comp continuous_snd))) _
  have hΦs : Function.Surjective Φ := by
    rintro ⟨x, ⟨p, rfl⟩, hx⟩
    rcases (hP p).1 hx with hp | hp
    · exact ⟨(p.1, false), Subtype.ext (congrArg G
        (Prod.ext rfl (by rw [halfHeight_one, hp]; rfl)))⟩
    · exact ⟨(p.1, true), Subtype.ext (congrArg G (Prod.ext rfl (by rw [halfHeight_one, hp]; rfl)))⟩
  have : CompactSpace ↥(range G ∩ P) := ⟨hΦs.range_eq ▸ isCompact_range hΦc⟩
  choose rep hrep using hΦs
  -- equal ends stay equal along the fibres
  have hfibre : ∀ (q q' : closedBall (0 : ℂ) 1 × Bool), Φ q = Φ q' →
      ∀ e s, G (q.1, halfHeight (e ^^ q.2) s) = G (q'.1, halfHeight (e ^^ q'.2) s) := by
    intro q q' hqq e s
    rcases (h.eq_iff _ _).1 (congrArg Subtype.val hqq) with hp | ⟨o, t, h1, h2, h3⟩
    · obtain ⟨hz, hh⟩ := Prod.ext_iff.1 hp
      rcases (halfHeight_eq_iff.1 hh).2 with hb | hb
      · rw [show q.1 = q'.1 from hz, hb]
      · exact absurd hb one_ne_zero
    · refine (h.eq_iff _ _).2 (Or.inr ⟨o, t, h1, h2, ?_⟩)
      simp only at h3 ⊢
      rw [turnHeight_halfHeight] at h3 ⊢
      rcases (halfHeight_eq_iff.1 h3).2 with hb | hb
      · rw [hb]
        cases e <;> cases f <;> cases q.2 <;> rfl
      · exact absurd hb one_ne_zero
  let hmap : ↥(range G ∩ P) × I → X := fun p => G ((rep p.1).1, halfHeight (rep p.1).2 p.2)
  have hmapΦ : ∀ q s, hmap (Φ q, s) = G (q.1, halfHeight q.2 s) := fun q s => by
    simpa using hfibre (rep (Φ q)) q (hrep _) false s
  have hmap_c : Continuous hmap := by
    let Ψ : (closedBall (0 : ℂ) 1 × Bool) × I → ↥(range G ∩ P) × I := fun p => (Φ p.1, p.2)
    have hΨc : Continuous Ψ := (hΦc.comp continuous_fst).prodMk continuous_snd
    have hΨs : Function.Surjective Ψ := fun p => ⟨(rep p.1, p.2), Prod.ext (hrep p.1) rfl⟩
    refine ((hΨc.isClosedMap.isQuotientMap hΨc hΨs).continuous_iff).2 ?_
    have hhh : Continuous fun p : (closedBall (0 : ℂ) 1 × Bool) × I => halfHeight p.1.2 p.2 :=
      (continuous_prod_of_discrete_left (f := fun p : Bool × I => halfHeight p.1 p.2)).2
        continuous_halfHeight |>.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    exact (h.continuous.comp ((continuous_fst.comp continuous_fst).prodMk hhh)).congr
      fun p => (hmapΦ p.1 p.2).symm
  let τ : ↥(range G ∩ P) → ↥(range G ∩ P) := fun x => Φ ((rep x).1, !(rep x).2)
  have hτΦ : ∀ q, τ (Φ q) = Φ (q.1, !q.2) := fun q => Subtype.ext (by
    simpa using hfibre (rep (Φ q)) q (hrep _) true 1)
  refine ⟨τ, hmap, ?_, ?_, hmap_c, hmap_c.isClosedMap, fun x => ?_, ?_, ?_⟩
  · refine ((hΦc.isClosedMap.isQuotientMap hΦc fun x => ⟨rep x, hrep x⟩).continuous_iff).2 ?_
    exact (hΦc.comp (continuous_fst.prodMk
      ((continuous_of_discreteTopology (f := fun e : Bool => !e)).comp continuous_snd))).congr
        fun q => (hτΦ q).symm
  · intro x hx
    rw [← hrep x, hτΦ] at hx
    rcases (h.eq_iff _ _).1 (congrArg Subtype.val hx) with hp | ⟨o, t, h1, h2, -⟩
    · rcases (halfHeight_eq_iff.1 (congrArg Prod.snd hp)).2 with hb | hb
      · revert hb
        cases (rep x).2 <;> simp
      · exact one_ne_zero hb
    · simp only at h1 h2
      rw [h1] at h2
      cases o
      · exact disjoint_left.1 h.disjoint ⟨t, rfl⟩ ⟨t, h2.symm⟩
      · exact disjoint_left.1 h.disjoint ⟨t, rfl⟩ ⟨t, h2⟩
  · conv_rhs => rw [← hrep x]
  · intro x y s s'
    obtain ⟨q, rfl⟩ : ∃ q, Φ q = x := ⟨_, hrep x⟩
    obtain ⟨q', rfl⟩ : ∃ q', Φ q' = y := ⟨_, hrep y⟩
    rw [hmapΦ, hmapΦ, hτΦ]
    constructor
    · intro he
      rcases (h.eq_iff _ _).1 he with hp | ⟨o, t, h1, h2, h3⟩
      · obtain ⟨hz, hh⟩ := Prod.ext_iff.1 hp
        simp only at hz hh
        obtain ⟨hs, hb⟩ := halfHeight_eq_iff.1 hh
        refine ⟨hs, ?_⟩
        rcases hb with hb | hb
        · exact Or.inl (by rw [show q = q' from Prod.ext hz hb])
        · by_cases hqb : q.2 = q'.2
          · exact Or.inl (by rw [show q = q' from Prod.ext hz hqb])
          · refine Or.inr ⟨hb, congrArg Φ (Prod.ext hz.symm ?_)⟩
            revert hqb
            cases q.2 <;> cases q'.2 <;> simp
      · simp only at h3
        rw [turnHeight_halfHeight] at h3
        obtain ⟨hs, hb⟩ := halfHeight_eq_iff.1 h3
        subst hs
        refine ⟨rfl, ?_⟩
        have key : ∀ e : Bool, Φ (q'.1, f ^^ e) = Φ (q.1, e) := fun e => Subtype.ext (Eq.symm
          ((h.eq_iff _ _).2 (Or.inr ⟨o, t, h1, h2, (turnHeight_halfHeight _ _ _).symm⟩)))
        rcases hb with hb | hb
        · left
          rw [← key q.2, ← hb]
        · by_cases hqb : q'.2 = (f ^^ q.2)
          · left
            rw [← key q.2, ← hqb]
          · refine Or.inr ⟨hb, ?_⟩
            rw [← key (!q.2)]
            congr 2
            refine Prod.ext rfl ?_
            revert hqb
            cases f <;> cases q.2 <;> cases q'.2 <;> simp
    · rintro ⟨rfl, he | ⟨rfl, he⟩⟩
      · rw [← hmapΦ, ← hmapΦ, he]
      · rw [← hmapΦ q', he, hmapΦ, halfHeight_eq_iff.2 ⟨rfl, Or.inr rfl⟩]
  · refine Subset.antisymm (by rintro _ ⟨p, rfl⟩; exact mem_range_self _) ?_
    rintro _ ⟨⟨z, s⟩, rfl⟩
    obtain ⟨h0, h1⟩ := s.2
    rcases le_total (1 / 2) (s : ℝ) with hs | hs
    · refine ⟨(Φ (z, true), ⟨2 * (s : ℝ) - 1, by linarith, by linarith⟩), ?_⟩
      rw [hmapΦ]
      refine congrArg G (Prod.ext rfl (Subtype.ext ?_))
      simp only [coe_halfHeight, if_true]
      ring
    · refine ⟨(Φ (z, false), ⟨1 - 2 * (s : ℝ), by linarith, by linarith⟩), ?_⟩
      rw [hmapΦ]
      refine congrArg G (Prod.ext rfl (Subtype.ext ?_))
      simp only [coe_halfHeight, Bool.false_eq_true, if_false]
      ring

end SkeinStructure.Guts

end
