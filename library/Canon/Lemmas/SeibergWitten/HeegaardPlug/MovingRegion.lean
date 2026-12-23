/-
Lines of moving fields with a region of solutions.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MovingCurveLine
import Canon.Lemmas.SeibergWitten.VortexSurface.RegionFamily

/-!
# Moving fields give lines with a region

The one-forms of a stopped moving field are a line with a region of solutions if the two ends are
known, and if the labels do not rise along the solutions.

## Main results

* `SeibergWitten.HeegaardPlug.IsMovingField.isRegionLine`: the line.
* `SeibergWitten.HeegaardPlug.IsMovingField.isRegionFamily`: the lines between it and its late end.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {field : ℝ → ExactField o} {S : Set Y} {G₁ G₂ : ExactField o}

/-- **The line of a moving field** with a region of solutions. -/
theorem IsMovingField.isRegionLine (hG : IsMovingField field S G₁ G₂) {P : DataPath Y} {s : ℝ}
    (hP : ∀ k x, P.frame s k x = -G₁.frame k x) {r t₀ : ℝ} (ht₀ : 0 ≤ t₀) {Λ : Type*} {A : Λ → ℝ}
    {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {l : GradedLabel A}
    {R E₀ h a ε E C v α v' φ b b' : ℝ}
    (hend : (P.datum s).IsLevelEnd lab h b a ε E v v' (r • formField (P.frame s) G₂.form))
    (hend' : (P.datum s).IsLevelEnd lab h b' a ε E v v' (r • formField (P.frame s) G₁.form))
    {ξ : ℝ → Y → Fin 3 → ℝ}
    (hξ : ∀ t, ξ t = r • stoppedForm (P.frame s) field G₁ G₂ t₀ (-t))
    (hE₀ : (b' - b) / h + (φ - (P.datum s).velocityFlux ξ 0) / 4 ≤ E₀)
    (hfollow : ∀ z, IsFlowOn (P.datum s).isLocalFrameOn (P.datum s).field
        (fun t _ => (r • stoppedField field G₁ G₂ t₀ (-t), 0)) univ z →
      (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm (P.datum s).frame 0 (timeDeriv 1 z t) ^ 2 ≤ E) →
      ∀ m, (∀ᶠ t in atBot, z t ∈ lab m) → (∃ m' ≤ m, ∀ᶠ t in atTop, z t ∈ lab m') ∧
        ((∀ᶠ t in atTop, z t ∈ lab m) → |(P.datum s).velocityFlux ξ z - φ| < R))
    (hint : HasFlatConnection (P.datum s).isLocalFrameOn (P.datum s).field →
      let u t := fieldNorm (P.datum s).frame 0 (timeDeriv 1 (fun t => (ξ t, 0)) t)
      v + ∫ t, u t * (3 * u t + fieldNorm (P.datum s).frame 0
        (exactForm (P.datum s).isLocalFrameOn (ξ t), 0) + C) < α) :
    (P.datum s).IsRegionLine lab l R E₀ h a ε E C v α v' (t₀ + 1) ξ φ := by
  obtain rfl : ξ = fun t => r • stoppedForm (P.frame s) field G₁ G₂ t₀ (-t) := funext hξ
  have hs := hG.isSmoothFunctionFamily_stoppedForm hP t₀
  have hw (t : ℝ) : exactPerturbation (P.datum s).isLocalFrameOn
      (r • stoppedForm (P.frame s) field G₁ G₂ t₀ (-t)) =
        fun _ => (r • stoppedField field G₁ G₂ t₀ (-t), 0) :=
    funext fun _ => Prod.ext (hG.exactForm_smul_stoppedForm (P.isLocalFrameOn s) hP r t₀ (-t)) rfl
  have hflow {z : ℝ → MonopoleFloer.Field Y} (hz : IsFlowOn (P.datum s).isLocalFrameOn
      (P.datum s).field (fun t => exactPerturbation (P.datum s).isLocalFrameOn
        (r • stoppedForm (P.frame s) field G₁ G₂ t₀ (-t))) univ z) :
      IsFlowOn (P.datum s).isLocalFrameOn (P.datum s).field
        (fun t _ => (r • stoppedField field G₁ G₂ t₀ (-t), 0)) univ z := by
    rwa [funext hw] at hz
  have hle {t : ℝ} (ht : t ≤ -(t₀ + 1)) : r • stoppedForm (P.frame s) field G₁ G₂ t₀ (-t) =
      r • formField (P.frame s) G₂.form :=
    congrArg (r • ·) (stoppedForm_of_le ht₀ (le_neg_of_le_neg ht)).2
  have hge {t : ℝ} (ht : t₀ + 1 ≤ t) : r • stoppedForm (P.frame s) field G₁ G₂ t₀ (-t) =
      r • formField (P.frame s) G₁.form :=
    congrArg (r • ·) (stoppedForm_of_le ht₀ ht).1
  exact {
    nonneg := by linarith
    isSmooth := (r • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp
      (hs.comp ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
    eq_left := fun ht => (hle ht).trans (hle le_rfl).symm
    eq_right := fun ht => (hge ht).trans (hge le_rfl).symm
    exists_isLevelEnd := ⟨b, b', (hle le_rfl).symm ▸ hend, (hge le_rfl).symm ▸ hend', hE₀⟩
    exists_le := fun hz hE _ _ hm => (hfollow _ (hflow hz) hE _ hm).1
    abs_sub_lt := fun hz hE _ hl hl' => (hfollow _ (hflow hz) hE _ hl).2 hl'
    add_integral_lt := hint }

/-- **The lines between the late end and a moving field** are a family of lines with regions, if
each of them has a region. -/
theorem IsMovingField.isRegionFamily (hG : IsMovingField field S G₁ G₂) {P : DataPath Y} {s : ℝ}
    (hP : ∀ k x, P.frame s k x = -G₁.frame k x) {r t₀ : ℝ} (ht₀ : 0 ≤ t₀) {Λ : Type*} {A : Λ → ℝ}
    {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {l : GradedLabel A}
    {R E₀ h a ε E C v α v' : ℝ} {ξ : ℝ → ℝ → Y → Fin 3 → ℝ}
    (hξ : ∀ u t, ξ u t = r • AffineMap.lineMap (formField (P.frame s) G₂.form)
      (stoppedForm (P.frame s) field G₁ G₂ t₀ (-t)) (Real.smoothTransition u)) {φ : ℝ → ℝ}
    (hφ : Continuous φ) (hl : ∀ u ∈ Icc (0 : ℝ) 1,
      (P.datum s).IsRegionLine lab l R E₀ h a ε E C v α v' (t₀ + 1) (ξ u) (φ u)) :
    (P.datum s).IsRegionFamily lab l R E₀ h a ε E C v α v' (t₀ + 1) ξ φ where
  isSmooth := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
        fun q : (ℝ × ℝ) × Y => Real.smoothTransition q.1.1 :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).contMDiff.comp contMDiff_fst
    have h2 : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        fun q : (ℝ × ℝ) × Y => (-q.1.2, q.2) :=
      ((contDiff_snd.neg).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    have h3 := (r • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp
      ((((contMDiff_const (c := (1 : ℝ))).sub h1).smul ((contMDiff_formField (P.isLocalFrameOn s)
        G₂.isSmoothForm).comp contMDiff_snd)).add
          (h1.smul ((hG.isSmoothFunctionFamily_stoppedForm hP t₀).comp h2)))
    obtain rfl : ξ = _ := funext₂ hξ
    simp only [AffineMap.lineMap_apply_module]
    exact h3
  continuous := hφ
  eq_left u t ht := by
    have h1 {t : ℝ} (ht : t ≤ -(t₀ + 1)) := (stoppedForm_of_le (e := P.frame s) (F := field)
      (G := G₁) (G' := G₂) ht₀ (le_neg_of_le_neg ht)).2
    rw [hξ, hξ, h1 ht, h1 le_rfl, AffineMap.lineMap_same_apply, AffineMap.lineMap_same_apply]
  eq_right u t ht := by
    have h1 {t : ℝ} (ht : t₀ + 1 ≤ t) := (stoppedForm_of_le (e := P.frame s) (F := field)
      (G := G₁) (G' := G₂) ht₀ ht).1
    rw [hξ, hξ, h1 ht, h1 le_rfl]
  isRegionLine hu := hl _ hu

end SeibergWitten.HeegaardPlug
