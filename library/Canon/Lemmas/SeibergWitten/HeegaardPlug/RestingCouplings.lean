/-
The couplings of a static end which is carried along a leg at rest.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelPaths
import Canon.Lemmas.SeibergWitten.VortexSurface.InsideEnds

/-!
# Couplings at the end of a leg at rest

Let the exact field of a plug move, but not near the curve of a static end. Then the couplings of
the end, carried along to the last field `G`, are nearly those of the same curve for `G`.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsEndCurve.exists_isStaticEnd_sliceChange`
-/

open ContinuousLinearMap Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory MonopoleFloer Set
open FloerAnalysis.Orientation FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open SeibergWitten.DiscSurface SeibergWitten.VortexSurface SymmetricProductSpace Topology
open UniformSpace
open scoped BoundedContinuousFunction ContDiff Manifold Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {thin : Set (E.Surface × ℝ)} {T L w d : ℝ}
  {F : PlugField (-o) E.inclusion E.upper E.lower c thin T L} {A : Set Y} {H : Handle w d}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ δ₀ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {Ω : StripSigns E or P ν δ₀} {s : FineScale w d}
  {m : Y → Fin 3 → ℝ} {Z : StripSize (E.genus + 1 - 1)}

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- The opposite frames of a datum and an exact field. -/
private theorem areOpposite_datum {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Q : DataPath Y V} {v : V} {G : ExactField (-o)} (hQ : Q.direction = m)
    (h : Q.frame v = fun k y => -G.frame k y) :
    AreOpposite G.frame (Q.datum v).frame (fun y => G.vector (m y) y) (Q.datum v).field 0 0 := by
  have h5 := (ExactField.areOpposite_smul h Q.direction 0).symm
  exact ⟨h, hQ ▸ h5.field, fun _ => Prod.ext (neg_neg _).symm neg_zero.symm⟩

/-- **The couplings of a static end** which is carried to the field `G`. Over `U` the fields are the
same, and there the curve `X₁` has the modes of the end. The operator `b` is the term of the
monopole `y`. -/
theorem AlignedField.IsEndCurve.exists_isStaticEnd_sliceChange {k : ℕ} {e : StopEnd E}
    {X : EndCurve Y (E.genus + 1 - 1)} (hX : N.IsEndCurve Ω s k m e X) (hB : 1 / 10 < B)
    (hH : H.core < B) (hZ : N.IsStripSize s Z) (hk : Z.toStripBounds.IsAtLeast k)
    (hη : ∃ η, IsEdgeCutoff Z.p₁ Z.q η) (hm : ∀ y, m y ⬝ᵥ m y = 1) {G : ExactField (-o)}
    (hG0 : ∀ y, G.field y = 0 → N.field y = 0)
    (hGN : ∀ y, 0 < 1 + N.exchangeUnit (N.inFrame G).field y ⬝ᵥ N.exchangeUnit G.field y)
    {U : Set Y} (hG : ∀ y ∈ U, (∀ i, G.frame i y = e.1.frame i y) ∧ G.field y = e.1.field y) {d : ℝ}
    (hd : 0 < d) (hdX : 2 * d ≤ X.curve.d) {X₁ : WideCurve Y (E.genus + 1 - 1)}
    (hX₁ : X₁.IsWide G.isFrame (fun y => G.vector (m y) y) Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q
      Z.q')
    (hs₁ : X₁.IsStatic Z.c) (hZ₁ : X₁.Z = ∅)
    (hS₁ : ∀ t, X₁.stripTerm Z t = X.curve.stripTerm Z t)
    (hm₁ : ∀ (ρ : ℝ) (a : ℂ → EuclideanSpace ℂ (Fin (E.genus + 1 - 1))),
      (∀ j, IsPlaneTest (stripPart Z.r ∅ Z.q' j) fun z => a z j) →
        X₁.mode G.isFrame (fun y => G.vector (m y) y) (1 / 2) vortexProfile ρ a =
          WideCurve.mode e.1.isFrame (fun y => e.1.vector (m y) y) (1 / 2) vortexProfile ρ
            { X.curve with d := d } a ∧
        X₁.comode G.isFrame (fun y => G.vector (m y) y) (1 / 2) vortexProfile ρ a =
          WideCurve.comode e.1.isFrame (fun y => e.1.vector (m y) y) (1 / 2) vortexProfile ρ
            { X.curve with d := d } a ∧
        tsupport (fun p : ℝ × Y => X₁.mode G.isFrame (fun y => G.vector (m y) y) (1 / 2)
          vortexProfile ρ a p.1 p.2) ⊆ univ ×ˢ U ∧
        tsupport (fun p : ℝ × Y => X₁.comode G.isFrame (fun y => G.vector (m y) y) (1 / 2)
          vortexProfile ρ a p.1 p.2) ⊆ univ ×ˢ U)
    (C₀ : ℝ) : ∃ C : ℝ, ∀ᶠ r in atTop, ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {Q : DataPath Y V} {v₀ v : V} {β₀ : (Q.datum v₀).ZeroTerm} {β : (Q.datum v).ZeroTerm}
      {A₀ φ₀ : Y → ℍ[ℝ]} {y : MonopoleFloer.Field Y}
      {a₀ : CoupledEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
        (Completion (SmoothSection (Q.datum v₀).pairs))}
      {b : Completion (SmoothSection (Q.datum v).pairs) →L[ℝ]
        Completion (SmoothSection (Q.datum v).pairs)}, Q.direction = m →
      (Q.frame v₀ = fun k y => -e.1.frame k y) → (Q.frame v = fun k y => -G.frame k y) →
      ((Q.datum v).line (.const ℝ β)).IsInvertible →
      ‖(Q.sliceChange v₀ v).toContinuousLinearMap‖ ≤ C₀ →
      X.curve.IsStaticEnd e.1.isFrame (fun y => e.1.vector (m y) y) Z vortexProfile Z.cutoff √r
        A₀ φ₀ (fun V => (Q.datum v₀).oppositePath 1 (turnBack (fun _ => N.exchangeUnit e.1.field)
          (N.exchangeUnit (N.inFrame e.1).field) 1 V)) (oppositeOperator ((Q.datum v₀).green β₀))
        a₀ →
      IsSmoothField y → IsPairOperator G.isFrame (fun q => G.vector (m q) q)
        (fun V => (Q.datum v).oppositePath 1 (turnBack (fun _ => N.exchangeUnit G.field)
          (N.exchangeUnit (N.inFrame G).field) 1 V)) (oppositeOperator ((Q.datum v).green β))
        (.const ℝ b) (fun _ q => imQ (y.1 q)) (fun _ => y.2) →
      ∃ a : CoupledEnd (IntervalFunctions (E.genus + 1 - 1) Z.α Z.β)
          (Completion (SmoothSection (Q.datum v).pairs)), a.β₁ = a₀.β₁ ∧ a.β₂ = b ∧
        X₁.IsStaticEnd G.isFrame (fun q => G.vector (m q) q) Z vortexProfile Z.cutoff √r
          (fun q => imQ (y.1 q)) y.2
          (fun V => (Q.datum v).oppositePath 1 (turnBack (fun _ => N.exchangeUnit G.field)
            (N.exchangeUnit (N.inFrame G).field) 1 V)) (oppositeOperator ((Q.datum v).green β)) a ∧
        ‖(Q.sliceChange v₀ v).toContinuousLinearMap ∘L a₀.n - a.n‖ ≤ C / √r ∧
        ‖(Q.sliceChange v₀ v).toContinuousLinearMap ∘L a₀.n' - a.n'‖ ≤ C / √r := by
  obtain ⟨Λ, hΛ, hΛf, hΛX, -⟩ := hX.exists_line hZ hk
  have hu (y : Y) : direction e.1.isFrame (fun y => e.1.vector (m y) y) y ⬝ᵥ
      direction e.1.isFrame (fun y => e.1.vector (m y) y) y = 1 := by
    have h1 := direction_sum_smul e.1.isFrame (x := y) (n := m)
      ((Finset.sum_congr rfl fun j _ => sq _).trans (hm y))
    rw [show direction e.1.isFrame (fun y => e.1.vector (m y) y) y = m y from h1, hm]
  have h1 : ∃ c > 0, ∀ y, c ≤ 1 + N.exchangeUnit (N.inFrame e.1).field y ⬝ᵥ
      N.exchangeUnit e.1.field y := by
    rw [← hΛf, ← ExactField.eq_of_form_eq (F := N.inFrame Λ.G₁) (G := N.inFrame e.1)
      Λ.surface.frame_first rfl]
    exact Λ.exists_le_dotProduct.imp fun c hc => ⟨hc.1, hc.2 0⟩
  have e1 := AlignedField.contMDiff_exchangeUnit hB hH e.1.contMDiff fun y hy =>
    Λ.surface.eq_zero hu (t := 0) (by rw [hΛf, hy])
  have e2 := AlignedField.contMDiff_exchangeUnit hB hH G.contMDiff hG0
  have e₀ (G : ExactField (-o)) : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
      (N.exchangeUnit (N.inFrame G).field) :=
    AlignedField.contMDiff_exchangeUnit hB hH (N.inFrame G).contMDiff fun _ =>
      (ExactField.field_eq_zero_iff (F := N.toExactField) (G := N.inFrame G) rfl).1
  have hμ0 : 0 < μ := by linarith [Z.r_pos, hZ.r_eq]
  have hα : Z.α ≤ 0 := by
    rw [hZ.α_eq]
    have : 0 ≤ ∑ j, |N.rayPlace s s.strip j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have h2 : ∃ c > 0, ∀ y, c ≤ 1 + N.exchangeUnit (N.inFrame G).field y ⬝ᵥ
      N.exchangeUnit G.field y := by
    obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMinOn univ_nonempty
      (continuous_const.add ((e₀ G).continuous.dotProduct e2.continuous)).continuousOn
    exact ⟨_, hGN y, fun z => hy (mem_univ z)⟩
  have h3 : Λ.curve.IsWide e.1.isFrame (fun y => e.1.vector (m y) y) Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h
    Z.p Z.q Z.q' := Λ.hasLine.isWide
  rw [hΛX] at h3
  have hXZ : X.curve.Z = ∅ := hΛX ▸ hΛ.region_eq
  have hS (t : ℝ) : X.curve.stripTerm Z t = X.curve.stripTerm Z 0 := hΛX ▸ hΛ.stripTerm_eq t
  refine (h3.exists_isStaticEnd_sliceChange hα (by linarith [hZ.β_eq]) hXZ hd hdX hX₁ hs₁ hZ₁
    (fun t => (hS₁ t).trans (hS t)) (VortexLine.exists_isProfile (κ := 1 / 2)
      (by norm_num)).choose_spec hm₁ (StripSize.isEdgeCutoff_cutoff hη) C₀).imp fun C h4 => h4.elim
        fun ρ₀ h4 => ?_
  obtain ⟨c₁, hc₁, h1⟩ := h1
  obtain ⟨c₂, hc₂, h2⟩ := h2
  filter_upwards [eventually_ge_atTop (ρ₀ ^ 2)] with r hr V _ _ Q v₀ v β₀ β A₀ φ₀ y a₀ b hQ hQ₀ hQ₁
    hβ hC ha hy hb
  refine h4 Q v₀ v (Real.le_sqrt_of_sq_le hr) hC hβ (areOpposite_datum hQ hQ₀)
    (areOpposite_datum hQ hQ₁) e1 (e₀ _) e2 (e₀ _) (lt_min hc₁ hc₂)
    (fun z => (min_le_left _ _).trans (h1 z)) (fun z => (min_le_right _ _).trans (h2 z))
    (fun z hz => ?_) (imQCLM.contMDiff.comp hy.1) hy.2 ha hb
  have h5 : (N.inFrame G).field z = (N.inFrame e.1).field z :=
    ExactField.inFrame_field_eq (N := N.inFrame e.1) (hG z hz).1
  simp only [AlignedField.exchangeUnit, (hG z hz).2, h5, and_self]

end SeibergWitten.HeegaardPlug
