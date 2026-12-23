/-
Natural rectangles between a segment and a part of another one.
-/
import Canon.Lemmas.StandardForms.CurveGraph.Transition

/-!
# Shadows

A segment on `[A, B]` shadows another when a natural rectangle joins it to a translate of a part
of the other, possibly reversed.  Shadows restrict, shift, compose with rectangles and pass to
images under stretch maps; a crossing which occurs in an image shadows it on each of its parts.

* `StandardForms.CurveGraph.Shadows`.
* `StandardForms.CurveGraph.shadows_of_occurs`, `shadows_stretched`, `shadows_trans`.
-/

open Complex Filter Topology Set
open Surface Surface.FlatCover

namespace StandardForms.CurveGraph

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] {D : FlatCover G X}
  {l l' g h : ℝ → X} {A B A' B' a b : ℝ} {Φ : X ≃ₜ X} {θ : G ≃* G} {c : ℝ}

/-- A natural rectangle joins `l` on `[A, B]` to a translate of a part of `g` on `[0, a]`. -/
def Shadows (D : FlatCover G X) (l : ℝ → X) (A B : ℝ) (g : ℝ → X) (a : ℝ) : Prop :=
  ∃ (F : ℂ → X) (J : Set ℝ), IsOpen J ∧ IsPreconnected J ∧
    IsNatural D.charts F (Icc A B ×ℂ J) ∧ (∃ y ∈ J, ∀ x ∈ Icc A B, F ⟨x, y⟩ = l x) ∧
      ∃ y ∈ J, ∃ (δ : G) (σ : ℤˣ) (e : ℝ), ∀ x ∈ Icc A B,
        ((σ : ℤ) : ℝ) * x + e ∈ Icc 0 a ∧ F ⟨x, y⟩ = δ • g (((σ : ℤ) : ℝ) * x + e)

/-- A shadow restricts to smaller intervals. -/
theorem shadows_mono (h : Shadows D l A B g a) (hA : A ≤ A') (hB : B' ≤ B) :
    Shadows D l A' B' g a := by
  have hsub : Icc A' B' ⊆ Icc A B := Icc_subset_Icc hA hB
  obtain ⟨F, J, hJ, hJc, hF, ⟨y, hy, hl⟩, y', hy', δ, σ, e, hg⟩ := h
  exact ⟨F, J, hJ, hJc, hF.mono fun z hz => ⟨hsub hz.1, hz.2⟩, ⟨y, hy, fun x hx => hl x (hsub hx)⟩,
    y', hy', δ, σ, e, fun x hx => hg x (hsub hx)⟩

/-- A shadow of a shifted segment. -/
theorem shadows_shift {s : ℝ} (h : Shadows D (fun x => l (x + s)) A B g a) :
    Shadows D l (A + s) (B + s) g a := by
  obtain ⟨F, J, hJ, hJc, hF, ⟨y, hy, hl⟩, y', hy', δ, σ, e, hg⟩ := h
  have hm : ∀ x ∈ Icc (A + s) (B + s), x - s ∈ Icc A B := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have ez : ∀ x w : ℝ, (⟨x, w⟩ : ℂ) - (s : ℂ) = ⟨x - s, w⟩ := fun x w =>
    Complex.ext (by simp) (by simp)
  refine ⟨fun z => F (z - s), J, hJ, hJc, ?_, ⟨y, hy, fun x hx => ?_⟩, y', hy', δ, σ,
    e - ((σ : ℤ) : ℝ) * s, fun x hx => ?_⟩
  · refine (hF.comp_affine 1 (-(s : ℂ)) (U := Icc (A + s) (B + s) ×ℂ J) fun z hz => ?_).congr
      fun z _ => by simp [sub_eq_add_neg]
    exact ⟨by simpa [sub_eq_add_neg] using hm _ hz.1, by simpa using hz.2⟩
  · simp only [ez, hl _ (hm x hx), sub_add_cancel]
  · obtain ⟨h1, h2⟩ := hg _ (hm x hx)
    have e1 : ((σ : ℤ) : ℝ) * x + (e - ((σ : ℤ) : ℝ) * s) = ((σ : ℤ) : ℝ) * (x - s) + e := by ring
    simp only [ez, e1]
    exact ⟨h1, h2⟩

/-- The image of a shadow is a shadow. -/
theorem shadows_stretched (hc : 0 < c) (hΦ : D.IsStretch Φ θ c) (h : Shadows D l A B g a) :
    Shadows D (stretched Φ c l) (c * A) (c * B) (stretched Φ c g) (c * a) := by
  obtain ⟨F, J, hJ, hJc, hF, ⟨y, hy, hl⟩, y', hy', δ, σ, e, hg⟩ := h
  have hm : ∀ x ∈ Icc (c * A) (c * B), x / c ∈ Icc A B := fun x hx =>
    ⟨(le_div_iff₀ hc).2 (by linarith [hx.1]), (div_le_iff₀ hc).2 (by linarith [hx.2])⟩
  refine ⟨_, _, hJ.preimage (continuous_id.mul continuous_const),
    Set.OrdConnected.isPreconnected ⟨fun p hp q hq u hu => hJc.ordConnected.out hp hq
      ⟨mul_le_mul_of_nonneg_right hu.1 hc.le, mul_le_mul_of_nonneg_right hu.2 hc.le⟩⟩,
    isNatural_stretch_rect hc hΦ hF, ⟨y / c, by simpa [hc.ne'] using hy, fun x hx => ?_⟩, y' / c,
    by simpa [hc.ne'] using hy', θ δ, σ, c * e, fun x hx => ?_⟩
  · simp only [div_mul_cancel₀ _ hc.ne', hl _ (hm x hx)]
    rfl
  · obtain ⟨h1, h2⟩ := hg _ (hm x hx)
    have e1 : ((σ : ℤ) : ℝ) * x + c * e = c * (((σ : ℤ) : ℝ) * (x / c) + e) := by field_simp
    refine ⟨e1 ▸ ⟨mul_nonneg hc.le h1.1, mul_le_mul_of_nonneg_left h1.2 hc.le⟩, ?_⟩
    simp only [div_mul_cancel₀ _ hc.ne', h2, hΦ.1, stretched, e1, mul_div_cancel_left₀ _ hc.ne']

variable [T2Space X]

/-- A shadow composed with a rectangle. -/
theorem shadows_trans (hAB : A < B) {F : ℂ → X} {J : Set ℝ} (hJ : IsOpen J)
    (hJc : IsPreconnected J) (hF : IsNatural D.charts F (Icc A B ×ℂ J)) {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ J)
    (hy₂ : y₂ ∈ J) (hl : ∀ x ∈ Icc A B, F ⟨x, y₁⟩ = l x)
    (hl' : ∀ x ∈ Icc A B, F ⟨x, y₂⟩ = l' x) (h : Shadows D l' A B g a) :
    Shadows D l A B g a := by
  obtain ⟨E, K, hK, hKc, hE, ⟨z, hz, hzl⟩, z', hz', δ, σ, e, hg⟩ := h
  have ez : ∀ x w : ℝ, (⟨x, w⟩ : ℂ) + ⟨0, z - y₂⟩ = ⟨x, w + (z - y₂)⟩ := fun x w =>
    Complex.ext (by simp) (by simp)
  have hE' : IsNatural D.charts (fun u => E (u + ⟨0, z - y₂⟩))
      (Icc A B ×ℂ ((· + (z - y₂)) ⁻¹' K)) := by
    simpa using hE.comp_affine 1 (⟨0, z - y₂⟩ : ℂ) (U := Icc A B ×ℂ ((· + (z - y₂)) ⁻¹' K))
      fun u hu => ⟨by simpa using hu.1, by simpa using hu.2⟩
  have hy₂' : y₂ ∈ (· + (z - y₂)) ⁻¹' K := by simpa using hz
  have hKc' : IsPreconnected ((· + (z - y₂)) ⁻¹' K) := Set.OrdConnected.isPreconnected
    ⟨fun p hp q hq u hu => hKc.ordConnected.out hp hq ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩
  obtain ⟨H, hH, hHF, hHE⟩ := exists_rect_glue hAB hJ (hK.preimage (by fun_prop)) hJc hKc' hF hE'
    hy₂ hy₂' fun x hx => by rw [ez, add_sub_cancel, hzl x hx]; exact hl' x hx
  have hz'' : z' - (z - y₂) ∈ (· + (z - y₂)) ⁻¹' K := by
    show z' - (z - y₂) + (z - y₂) ∈ K
    rwa [sub_add_cancel]
  refine ⟨H, _, hJ.union (hK.preimage (by fun_prop)), hJc.union y₂ hy₂ hy₂' hKc', hH,
    ⟨y₁, Or.inl hy₁, fun x hx => (hHF ⟨hx, hy₁⟩).trans (hl x hx)⟩,
    _, Or.inr hz'', δ, σ, e, fun x hx => ⟨(hg x hx).1, ?_⟩⟩
  rw [hHE ⟨hx, hz''⟩]
  simp only [ez, sub_add_cancel]
  exact (hg x hx).2

omit [T2Space X] in
/-- A part of a crossing shadows an image in which the crossing occurs. -/
theorem shadows_of_occurs {p : ℝ} (ho : Occurs D Φ c g a h b) (hA : p ≤ A) (hB : B ≤ p + b)
    (hl : ∀ x ∈ Icc A B, l x = h (x - p)) : Shadows D l A B (stretched Φ c g) (c * a) := by
  obtain ⟨x₀, hx₀, hxa, f, J, hf, ⟨y₁, hy₁, hl₁⟩, y₂, hy₂, hl₂⟩ := ho
  obtain ⟨F, K, hF, ⟨w, hw, hwe⟩, hFl⟩ := exists_band_align hf hy₂ hl₂
  obtain ⟨u, hu, hul⟩ := hFl y₁ hy₁
  have hm : ∀ x ∈ Icc A B, x - p ∈ Icc 0 b := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have ez : ∀ x v : ℝ, (⟨x, v⟩ : ℂ) - (p : ℂ) = ⟨x - p, v⟩ := fun x v =>
    Complex.ext (by simp) (by simp)
  have hnat : IsNatural D.charts (fun z => F (z - p)) (Icc A B ×ℂ K) := by
    refine (hF.2.2.2.1.comp_affine 1 (-(p : ℂ)) (U := Icc A B ×ℂ K) fun z hz => ?_).congr
      fun z _ => by simp [sub_eq_add_neg]
    exact ⟨by simpa [sub_eq_add_neg] using hm _ hz.1, by simpa using hz.2⟩
  obtain ⟨δ, hδ | hδ⟩ := sameLine_trans hul hl₁
  · refine ⟨_, K, hF.2.1, hF.2.2.1, hnat, ⟨w, hw, fun x hx => ?_⟩, u, hu, δ, 1, x₀ - p,
      fun x hx => ?_⟩
    · simp only [ez, hwe _ (hm x hx), hl x hx]
    · have := hδ _ (hm x hx)
      simp only [ez] at this ⊢
      simp only [Units.val_one, Int.cast_one, one_mul]
      refine ⟨⟨by linarith [(hm x hx).1], by linarith [(hm x hx).2]⟩, this.trans ?_⟩
      congr 2
      ring
  · refine ⟨_, K, hF.2.1, hF.2.2.1, hnat, ⟨w, hw, fun x hx => ?_⟩, u, hu, δ, -1, b + p + x₀,
      fun x hx => ?_⟩
    · simp only [ez, hwe _ (hm x hx), hl x hx]
    · have := hδ _ (hm x hx)
      simp only [ez] at this ⊢
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
      refine ⟨⟨by linarith [(hm x hx).2], by linarith [(hm x hx).1]⟩, this.trans ?_⟩
      congr 2
      ring

end StandardForms.CurveGraph
