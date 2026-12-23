/-
Solutions for moving fields that follow curves.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceSpeed
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveLine

/-!
# Solutions for moving fields that follow curves

A rigid solution for a moving field leads from a monopole of the late field to one of the early
field, since it runs backwards. If it is unique near a curve, it gives a term of the differential.
We collect what must be known of the fields at the ends, of their monopoles and of the solution.

## Main results

* `SeibergWitten.HeegaardPlug.ExactField.isOnlyPair`: the only monopole with a label.
* `SeibergWitten.HeegaardPlug.IsMovingField.exists_curveLine`: the line of a moving field, with its
  one-forms and its solution.
-/

open Filter FloerAnalysis MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold

noncomputable section

/-- The flux of the curvature through the velocity of large multiples of one-forms. -/
theorem FurtherProofs.MonopoleKnot.SliceDatum.velocityFlux_smul_sub_lt {D : SliceDatum} {r : ℝ}
    (hr : 0 < r) {ξ : ℝ → D.Slice → Fin 3 → ℝ} {z z' : ℝ → MonopoleFloer.Field D.Slice}
    (h : |curvatureFlux D.isLocalFrameOn D.field (fun t y => deriv (fun t => ξ t y) t) z -
      curvatureFlux D.isLocalFrameOn D.field (fun t y => deriv (fun t => ξ t y) t) z'| ≤ 1 / 2) :
    (D.velocityFlux (fun t => r • ξ t) z - D.velocityFlux (fun t => r • ξ t) z') ^ 2 - r ^ 2 <
      0 := by
  have h1 (z : ℝ → MonopoleFloer.Field D.Slice) : D.velocityFlux (fun t => r • ξ t) z =
      r * curvatureFlux D.isLocalFrameOn D.field (fun t y => deriv (fun t => ξ t y) t) z := by
    have h2 (t : ℝ) (y : D.Slice) : deriv (fun t => (r • ξ t) y) t = r • deriv (fun t => ξ t y) t :=
      deriv_const_smul_field r _
    simp only [velocityFlux, curvatureFlux, h2, smul_dotProduct, smul_eq_mul,
      integral_const_mul]
  rw [h1, h1, ← mul_sub, mul_pow]
  have h2 := (sq_le_sq' (by linarith [(abs_le.1 h).1]) (abs_le.1 h).2).trans_lt
    (show ((1 : ℝ) / 2) ^ 2 < 1 by norm_num)
  nlinarith [pow_pos hr 2]

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {P : DataPath Y} {s : ℝ} {Λ κ Q : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field Y)}

section End

variable {G : ExactField o} (hG : ∀ k y, P.frame s k y = -G.frame k y) {r : ℝ}
include hG

/-- The perturbation by a multiple of an exact field, in the opposite frame. -/
theorem ExactField.exactPerturbation_smul : exactPerturbation (P.datum s).isLocalFrameOn
    (r • formField (P.frame s) G.form) = fun _ => (r • G.field, 0) :=
  funext fun _ => Prod.ext (G.exactForm_smul (P.isLocalFrameOn s) hG r) rfl

/-- **The only monopole with a label** for a multiple of an exact field, if all such monopoles are
gauge transforms of one pair. -/
theorem ExactField.isOnlyPair {l : GradedLabel A} {p z : MonopoleFloer.Field Y} (hp : p ∈ lab l)
    (hps : IsStationary (P.datum s).isLocalFrameOn (P.datum s).field (fun _ => (r • G.field, 0)) p)
    (h : ∀ {y m}, IsStationary (P.datum s).isLocalFrameOn (P.datum s).field
      (fun _ => (r • G.field, 0)) y → y ∈ lab m → m.label = l.label →
        ∃ γ ∈ gaugeGroup Y, gaugeField (P.datum s).isLocalFrameOn (P.datum s).field γ z = y) :
    (P.datum s).IsOnlyPair lab l (r • formField (P.frame s) G.form) p where
  mem := hp
  exists_eq {y m} hy hm hml := by
    obtain ⟨γ, hγ, rfl⟩ := h (exactPerturbation_smul hG ▸ hy) hm hml
    obtain ⟨γ', hγ', rfl⟩ := h hps hp rfl
    exact ⟨_, mul_mem_gaugeGroup (inv_mem_gaugeGroup hγ) hγ', (gaugeField_gaugeField
      (P.datum s).field_ne_zero hγ' (inv_mem_gaugeGroup hγ) _).symm.trans
        (congrArg _ (gaugeField_inv_gaugeField (P.datum s).field_ne_zero hγ z))⟩

end End

/-- **The line of a moving field**: a rigid solution that follows a curve. -/
theorem IsMovingField.exists_curveLine {field : ℝ → ExactField o} {S : Set Y} {G₁ G₂ : ExactField o}
    (hG : IsMovingField field S G₁ G₂) (hP : ∀ k x, P.frame s k x = -G₁.frame k x) {r t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) {l : Fin 2 → GradedLabel A} {ρ : κ → Weight} {η : κ → Y → Fin 3 → ℝ}
    {x : Fin 2 → κ → ℝ} {c : Q → ℝ → κ → ℝ} {V : Set ((κ → ℝ) × (κ → ℝ))} {J : Finset κ}
    {r' R E₀ h a ε E C v α v' : ℝ} (hR : 0 ≤ R) {k : κ} {q : Q}
    (hend : (P.datum s).IsCurveEnd lab l ρ η x c V h a ε E v v' (r • formField (P.frame s) G₂.form))
    {w : ℝ → Y → Fin 3 → ℝ} (hw : ∀ t, w t = r • stoppedField field G₁ G₂ t₀ (-t))
    {b : Fin 1 → ℝ → ℝ} (hb : b = fun _ => (ρ k).1) {η' : Fin 1 → Y → Fin 3 → ℝ}
    (hη : η' = fun _ => η k) {left right : MonopoleFloer.Field Y} {path : ℝ → MonopoleFloer.Field Y}
    {S' : ℝ} (hS' : S' = t₀ + 1 + 22) (hline : (P.datum s).IsRigidLine w S' b η' left right path)
    (hleft : (P.datum s).IsOnlyPair lab (l 0) (r • formField (P.frame s) G₂.form) left)
    (hright : (P.datum s).IsOnlyPair lab (l 1) (r • formField (P.frame s) G₁.form) right)
    (hmem : ∀ τ, (c q τ, (P.datum s).curvatureMeans ρ η fun t => path (t + τ)) ∈ V)
    (hE₀ : ∀ a b, a ≤ b → ∫ t in a..b, fieldNorm (P.datum s).frame 0 (timeDeriv 1 path t) ^ 2 ≤ E₀)
    {Φ : (ℝ → MonopoleFloer.Field Y) → ℝ} (hΦ : Φ = (P.datum s).velocityFlux
      fun t => r • stoppedForm (P.frame s) field G₁ G₂ t₀ (-t))
    (hfollow : (P.datum s).FollowsCurves lab l ((P.datum s).curvatureMeans ρ η) x c V
      (fun z => (Φ z - Φ path) ^ 2 - R ^ 2) E fun t _ => (w t, 0))
    (honly : ∀ {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
      (Z : TameFamily (P.datum s).isLocalFrameOn (P.datum s).field H)
      (B : (ℝ → MonopoleFloer.Field Y) → ℝ), (∀ z, B z ≤ 0 →
        ∑ j ∈ J, ((P.datum s).curvatureMeans ρ η z j - c q 0 j) ^ 2 ≤ r' ∧ |Φ z - Φ path| ≤ R) →
          hline.IsOnlyIn Z B)
    (hint : HasFlatConnection (P.datum s).isLocalFrameOn (P.datum s).field →
      let ξ t y := r • stoppedForm (P.frame s) field G₁ G₂ t₀ (-t) y
      let u t := fieldNorm (P.datum s).frame 0 (timeDeriv 1 (fun t => (ξ t, 0)) t)
      v + ∫ t, u t * (3 * u t + fieldNorm (P.datum s).frame 0
        (exactForm (P.datum s).isLocalFrameOn (ξ t), 0) + C) < α) :
    ∃ L : (P.datum s).CurveLine lab l ρ η x c V J r' R E₀ h a ε E C v α v'
      (r • formField (P.frame s) G₁.form) k q,
        L.primitive = (fun t => r • stoppedForm (P.frame s) field G₁ G₂ t₀ (-t)) ∧
        L.primitive (-L.time) = r • formField (P.frame s) G₂.form ∧
        (P.datum s).IsRigidLine w S' b η' L.left L.right L.path ∧ L.path = path := by
  obtain rfl := hb
  obtain rfl := hη
  obtain rfl := hS'
  obtain rfl := hΦ
  let ξ (t : ℝ) : Y → Fin 3 → ℝ := r • stoppedForm (P.frame s) field G₁ G₂ t₀ (-t)
  have hs := hG.isSmoothFunctionFamily_stoppedForm hP t₀
  have hξ : IsSmoothFunctionFamily ξ := (r • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp
    (hs.comp ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
  have hwξ : w = fun t => exactForm (P.datum s).isLocalFrameOn (ξ t) := funext fun t =>
    (hw t).trans (hG.exactForm_smul_stoppedForm (P.isLocalFrameOn s) hP r t₀ (-t)).symm
  have hle {t : ℝ} (ht : t ≤ -(t₀ + 1)) : ξ t = r • formField (P.frame s) G₂.form :=
    congrArg (r • ·) (stoppedForm_of_le ht₀ (le_neg_of_le_neg ht)).2
  have hge {t : ℝ} (ht : t₀ + 1 ≤ t) : ξ t = r • formField (P.frame s) G₁.form :=
    congrArg (r • ·) (stoppedForm_of_le ht₀ ht).1
  clear hw
  subst hwξ
  refine ⟨{
    primitive := ξ
    isSmooth := hξ
    time := t₀ + 1
    nonneg := by linarith
    eq_left := fun ht => (hle ht).trans (hle le_rfl).symm
    eq_right := hge
    isCurveEnd := (hle le_rfl).symm ▸ hend
    left := left
    right := right
    path := path
    isRigidLine := hline
    isOnlyPair_left := (hle le_rfl).symm ▸ hleft
    isOnlyPair_right := hright
    mem := hmem
    integral_le := hE₀
    followsCurves := hfollow
    isOnlyIn := fun Z => honly Z _ fun z hz => by
      have h1 := (le_max_left _ _).trans hz
      have h2 := (le_max_right _ _).trans hz
      exact ⟨by linarith, abs_le_of_sq_le_sq (by linarith) hR⟩
    add_integral_lt := hint }, rfl, hle le_rfl, hline, rfl⟩

end SeibergWitten.HeegaardPlug
