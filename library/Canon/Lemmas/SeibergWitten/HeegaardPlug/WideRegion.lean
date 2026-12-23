/-
The surface of a disc off the places where its tuples are not simple.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscOverPages

/-!
# The surface of a disc off the bad places

A holomorphic disc has finitely many places where its tuples are not simple, or contain the
basepoint.  Off a neighbourhood of them its surface is over the pages, up to the edges of the strip.

## Main definitions

* `SeibergWitten.HeegaardPlug.DiscSetting.HasRegion`: regions off a tube about the short orbit.
* `SeibergWitten.HeegaardPlug.discPlace`: places of the disc and of the closed pages.

## Main results

* `SeibergWitten.HeegaardPlug.IsDiscPlan.exists_isOverPages_compl`: the part over the pages.
-/

open Complex FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Manifold Metric Set
open SeibergWitten.VortexSurface SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {F : PlugField o ι a b c thin T L} {w d : ℝ} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ t : ℝ} {f : Fin g ⊕ Fin g → ℂ → ℂ}

/-- Except for a tube of the size `s` about the short orbit, the region contains the surface off the
balls of radius `a₀` about the zeros. -/
def DiscSetting.HasRegion {q : ℂ → SymmetricProductSpace S g}
    (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q f t) (s : ℝ) : Prop :=
  ∀ p ∈ D.surface, (∀ i, p.2 ∉ D.field.handle i '' closedBall 0 a₀) → s ≤ ‖F.winding p.2‖ →
    p ∈ D.region

/-- The place of the disc at the place `z` of the closed pages on the wide strip. -/
def discPlace (ε μ : ℝ) (z : ℂ) : ℂ :=
  ((1 - 2 * ε : ℝ) * z + μ) / (1 - 2 * ε + 2 * μ : ℝ)

theorem re_discPlace (ε μ : ℝ) (z : ℂ) :
    (discPlace ε μ z).re = ((1 - 2 * ε) * z.re + μ) / (1 - 2 * ε + 2 * μ) := by
  rw [discPlace, div_ofReal_re, add_re, re_ofReal_mul, ofReal_re]

variable [RiemannSurface S] [CompactSpace S] [Nonempty S]
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}

/-- Off a neighbourhood `Z` of the places where the tuples are not simple, or contain the basepoint,
the surface is over the pages. -/
theorem IsDiscPlan.exists_isOverPages_compl
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f) {μ : ℝ}
    (hμ : μ ∈ Ioc 0 (ε / 2)) {Z : Set ℂ}
    (hZb : ∀ z : ℂ, discPlace ε μ z ∈ verticalStrip 0 1 →
      ¬((points (stripForm u ((discPlace ε μ z).re, (discPlace ε μ z).im))).Nodup ∧
        c.symm 0 ∉ points (stripForm u ((discPlace ε μ z).re, (discPlace ε μ z).im))) →
      z ∈ interior Z) :
    ∃ (r : ℝ) (E : Set ℂ), 0 < r ∧
      (∀ z : ℂ, z.re ∈ Ioo 0 1 → z ∉ interior Z → discPlace ε μ z ∈ E) ∧
      ∀ {t : ℝ} (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁
        (fun ζ => stripForm u (ζ.re, ζ.im)) f t),
        D.μ = μ → D.HasRegion r → D.IsOverPages (8 * μ) r E := by
  have hε := hP.mem_Ioc
  have hc₁ : 0 < 1 - 2 * ε := by linarith [hε.2]
  have hc₂ : 0 < 1 - 2 * ε + 2 * μ := by linarith [hμ.1]
  let e (ζ : ℂ) : ℂ := ((1 - 2 * ε + 2 * μ : ℝ) * ζ - μ) / (1 - 2 * ε : ℝ)
  have he (ζ : ℂ) : discPlace ε μ (e ζ) = ζ := by
    have h1 := ofReal_ne_zero.2 hc₁.ne'
    have h2 := ofReal_ne_zero.2 hc₂.ne'
    rw [discPlace, mul_div_cancel₀ _ h1, sub_add_cancel, mul_div_cancel_left₀ _ h2]
  have he' (z : ℂ) : e (discPlace ε μ z) = z := by
    have h1 := ofReal_ne_zero.2 hc₁.ne'
    have h2 := ofReal_ne_zero.2 hc₂.ne'
    rw [discPlace]
    show ((1 - 2 * ε + 2 * μ : ℝ) * _ - (μ : ℂ)) / (1 - 2 * ε : ℝ) = z
    rw [mul_div_cancel₀ _ h2, add_sub_cancel_right, mul_div_cancel_left₀ _ h1]
  set A : Set ℂ := {ζ | ζ.re ∈ Icc (μ / (1 - 2 * ε + 2 * μ)) (1 - μ / (1 - 2 * ε + 2 * μ)) ∧
    e ζ ∉ interior Z}
  have hA : IsClosed A := by
    have hec : Continuous e := by fun_prop
    exact (isClosed_Icc.preimage continuous_re).inter
      (isOpen_interior.isClosed_compl.preimage hec)
  have hx₁ : 0 < μ / (1 - 2 * ε + 2 * μ) := div_pos hμ.1 hc₂
  obtain ⟨r, E, hr, hE, hAE, hEq⟩ := hP.exists_goodPart hA hx₁ fun ζ hζ => ⟨hζ.1, by
    by_contra h
    refine hζ.2 (hZb (e ζ) ?_ ?_)
    · rw [he]
      exact ⟨hx₁.trans_le hζ.1.1, hζ.1.2.trans_lt (by linarith)⟩
    · rwa [he]⟩
  refine ⟨r, E ∩ {ζ | ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε)}, hr, fun z hz hzZ =>
    ⟨hAE ⟨?_, by rwa [he']⟩, ?_⟩, fun {t} D hD hDr => ?_⟩
  · rw [re_discPlace]
    constructor
    · exact div_le_div_of_nonneg_right (by nlinarith [hz.1]) hc₂.le
    · rw [le_sub_iff_add_le, ← add_div, div_le_one hc₂]
      nlinarith [hz.2]
  · show ε - μ + (1 - 2 * ε + 2 * μ) * (discPlace ε μ z).re ∈ Ioo ε (1 - ε)
    rw [re_discPlace, mul_div_cancel₀ _ hc₂.ne']
    constructor <;> nlinarith [hz.1, hz.2]
  · obtain rfl := hD
    have haB : a₀ < D.size := by
      linarith [H.tubeLength_le_core, H.le_radius (d + 1) (by linarith [hP.two_lt]), D.radius_le,
        hP.add_le, hP.nine_le, hP.lt, hP.add_le_tubeLength]
    have hd : 0 < d := by linarith [hP.two_lt]
    refine ⟨hE.inter ((isOpen_Ioo.preimage (by fun_prop : Continuous fun x : ℝ =>
      ε - D.μ + (1 - 2 * ε + 2 * D.μ) * x)).preimage continuous_re), by linarith, hμ,
      (D.isPageSection hd hε hP.isProductAt haB).1, fun ζ hζ => hζ.2, fun ζ hζ => (hEq ζ hζ.1).2.1,
      fun ζ hζ s hs => ?_⟩
    obtain ⟨h1, h2⟩ := (hEq ζ hζ.1).2.2 s hs
    have h3 := h2 _ (F.mem_source_narrowPoint hε (x := (ζ, s)) ⟨hζ.2, h1⟩).1
    have h4 := D.isDiscSection.page_props haB (D.isRaised.radius_eq ▸ D.radius_le) hd hε D.pos
      (fun x hx hx' => ⟨D.page_notMem x hx hx', (hP.isProductAt x hx hx').2⟩) hζ.2 hs h1
    exact ⟨h1, hDr _ h4.1 h4.2.1 h3, h3⟩

end SeibergWitten.HeegaardPlug
