/-
Lines near surfaces that do not move, in a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HasStrips
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MovedLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugBuilder
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StaticStripCurve
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripCurveCoefficients
import Canon.Lemmas.SeibergWitten.VortexEnd.StaticLines

/-!
# Lines at rest in a plug

If a surface does not move and its lines consist of strips that do not move either, then the line in
the plug is at rest.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.IsPlugCurve.isStatic`: the curves.
* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.isStill_plugLine`: the lines.
-/

open Complex HeegaardFloer Manifold FurtherProofs.MonopoleKnot SeibergWitten.VortexEnd
open SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface

variable {M : Type} {S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {w d : ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
  {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
  {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B} {s : FineScale w d} {Z : StripSize g}
  {f : ℂ → ℝ} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k m n₀ : ℕ} {δ₁ η₁ K κ h r : ℝ}
  {τ : Fin g ≃ Fin g} {v : Fin g → ℂ} {x' : Fin g ⊕ Fin g → ℝ} {ξ f' : Fin g ⊕ Fin g → ℝ → ℝ}
  {F₁ : Fin g → ℂ → ℝ × M} {E : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]} {B₁ : Fin g → Set ℝ}
  {m₁ c₁ : Fin g → ℂ → ℝ} {A₁ A₁' Q : Fin g → ℂ → ℂ →L[ℝ] ℂ} {a₁ : Fin g → Bool → ℂ}
  {G₀ : ℝ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)} {π₀ : ℝ × M → ℂ}
  {L₀ L₀' : ℝ × M → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]} {k' : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]}
  {n n' : Fin g → ℂ → ℂ} {S₂ : Fin g → ℂ → ℂ →L[ℝ] ℂ}

/-- **The curve of the lines near a surface that does not move** is static, and so are its terms, if
its strips do not move. -/
theorem IsPlugCurve.isStatic {R : N.SolvableSurface he u G₁ G₂ k m n₀ δ₁ η₁}
    {x₁ x₂ : ℝ → MonopoleFloer.Field M} {z : ℝ → ℝ → MonopoleFloer.Field M}
    {Λ : R.LineStart f (lineBound M g) x₁ x₂ z} {θ : M → ℝ} {X : WideCurve M g}
    (hX : R.IsPlugCurve s Z Λ θ X)
    (hw : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    (hR : ∀ t, R.unit t = R.unit 0) (hΛ : Λ.IsStatic) (hZ : N.IsStripSize s Z)
    (hS : R.HasStrips s K κ h τ v F₁ E B₁ m₁ c₁ A₁ A₁' Q)
    (hXS : IsStripCurve he u Z.K Z.r (4 * Z.ℓ) τ a₁ G₀ Z.p Z.q' F₁ E m₁ c₁ A₁ A₁' Q π₀ L₀ L₀' k' n
      n' S₂ X) (hℓ : Z.ℓ ≤ 1 / 8)
    (hF : N.FollowLines e τ v x' (N.rayPlace s s.strip) ξ f' F₁ E m₁ c₁ A₁ A₁' Q univ)
    (hXS' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, X.S (s, t) = X.S (s, 0)) :
    X.IsStatic Z.c ∧ ∀ t, X.stripTerm Z t = X.stripTerm Z 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hX.curve_eq
  have hq (i : Fin g) : Z.q' i false ≤ 0 ∧ 1 ≤ Z.q' i true := by
    obtain ⟨-, h2, h3, h4⟩ := hw.hasBarriers.left i
    obtain ⟨h5, h6, h7, -⟩ := hw.hasBarriers.right i
    exact ⟨by linarith, by linarith⟩
  have hS' : AreStrips he X.v K κ h Z.r τ (fun i => starRingEnd ℂ (v i) / v i) Z.p Z.q Z.q' F₁ E B₁
      m₁ c₁ A₁ A₁' Q := by
    rw [h1, hZ.r_eq, hZ.p_eq, hZ.q_eq, hZ.q'_eq]
    exact hS.toAreStrips
  have hadd (i : Fin g) (z : ℂ) (s' : ℝ) (hz : z.re ∈ Ioo (Z.q' (τ i) false - Z.r)
      (Z.q' i true + Z.r)) := hF.add_eq i z s' (by
    rw [hZ.q'_eq, hZ.r_eq] at hz
    simp only [edgePlaces, if_true, Bool.false_eq_true, if_false] at hz
    have := Z.r_pos
    rw [hZ.r_eq] at this
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩) trivial trivial
  have hI (i : Fin g) : {z : ℂ | z.re ∈ stripInterval τ Z.r Z.q' i} ⊆
      {z | z.re ∈ Ioo (Z.q' (τ i) false - 2 * Z.r) (1 - (1 - Z.q' i true) + 2 * Z.r)} :=
    preimage_mono (Ioo_subset_Ioo (by linarith [Z.r_pos]) (by linarith [Z.r_pos]))
  refine ⟨hXS.isStatic Z.r_pos (by linarith) hq Z.c_pos.ne' (fun t => by rw [h1, hR t])
    (fun t => by rw [h2, (hΛ.section_eq t).1]) (fun t y _ => by rw [h5]; exact hΛ.foot_eq t y)
    (fun i => ⟨K, (hS'.isWalledStrip i).isSurfaceChart.mono (isOpen_Ioo.preimage continuous_re)
      (hI i) le_rfl⟩) fun i z hz => ?_, hXS.stripTerm_eq hw (fun i z s' hz => ?_) hXS'⟩
  · obtain ⟨h7, h8, -, -, h9, h10, -⟩ := hadd i z.re z.im (by rwa [ofReal_re])
    rw [re_add_im] at h7 h8 h9 h10
    exact ⟨by rw [h7, hZ.c_eq, ofReal_im, zero_add], h8, h9, h10⟩
  · obtain ⟨-, -, h7, h8, -⟩ := hadd i z s' hz
    exact ⟨h7, h8⟩

/-- **The line near a surface that does not move** is at rest, if its curve is static. -/
theorem isStill_plugLine {R : N.SolvableSurface he u G₁ G₂ k m 0 δ₁ η₁} (hR : R.IsPlugSurface s)
    {x : ℝ → MonopoleFloer.Field M} {Λ : R.LineStart f (lineBound M g) x x fun r _ => x r}
    (hΛ : R.IsPlugStart s r Λ) {θ : M → ℝ} {X : WideCurve M g} (hX : R.IsPlugCurve s Z Λ θ X)
    {G : Fin 0 → ℝ → ℝ → M → SpinorPair} (hclass : Λ.HasClass Z θ G X)
    (hline : X.HasLine he u Z f (fun _ => θ) G (fun _ i => clockField he (R.weight i) (R.test i))
      Λ.A Λ.φ fun ρ _ => x (ρ ^ 2))
    (hRt : ∀ t, (R.field t).field = (R.field 0).field) (hst : Λ.IsStatic) (hXZ : X.Z = ∅)
    (hXc : X.IsStatic Z.c ∧ ∀ t, X.stripTerm Z t = X.stripTerm Z 0) :
    (plugLine hR hΛ hX hclass hline).IsStill where
  isStatic := hXc.1
  region_eq := hXZ
  stripTerm_eq := hXc.2
  clock_eq := rfl
  column_eq := rfl
  field_eq := hRt
  pair_eq ρ t := ⟨(hst.pair_eq ρ t).1, (hst.pair_eq ρ t).2.1⟩
  monopole_eq _ _ := rfl

end SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface
