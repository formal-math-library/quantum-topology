/-
The official sign of the solutions near a holomorphic disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClockedLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.DiscLineCurves
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceEnds

/-!
# The sign of a disc

Near a rigid holomorphic disc there are exact solutions of the monopole equations. We prove that
their official sign is the sign of the disc, up to signs of the ends.

## Main result

* `SeibergWitten.HeegaardPlug.exists_hasClockSign`
-/

open ContinuousLog Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Manifold
open MeasureTheory Metric MonopoleFloer Set Topology
open FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot SeibergWitten.VortexLine SeibergWitten.VortexSurface
open FarFloer.Signs (levelSum)
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] {o : Manifold.Orientation (𝓡 3) Y}
  {E : HeegaardFloer.AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ}
  {s : Manifold.VectorFieldClass (𝓡 3) Y}

/-- The signs of the ends of a disc in its official sign. -/
private theorem StripSigns.neg_mul_endSign {or : E.Orientations} {δ₀ : ℝ}
    (Ω : StripSigns E or P ν δ₀) (σ₀ : ℤˣ) {x y : E.spinGenerators s} {n : ℤ} (q : RigidDisc y x n)
    {k : ℤ}
    (hk : 2 * k = 1 + levelSum Ω.tori x.1.1 - levelSum Ω.tori y.1.1) (a b c d : ℤ) :
    -(a * (b * (Ω.weight x.1 * Ω.weight y.1 * Ω.parity y.1 * q.sign or)) *
      (Ω.endSign σ₀ (x.1, 0) * Ω.endSign σ₀ (y.1, k)) * c * d) =
        a * Ω.generatorSign σ₀ x.1 * b * q.sign or * c * d := by
  have h1 := congrArg ((↑) : ℤˣ → ℤ) (Ω.endSign_mul_endSign σ₀ q hk)
  push_cast at h1
  linear_combination -(a * b * q.sign or * c * d) * h1

variable [CompactSpace Y] [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  (hE : IsGenericDiagram E) (hD : IsPlugDiagram E.upper E.lower c T)
  (hz : c.symm 0 = E.basepoint) {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
  (ht : (F 0).HasTime) (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {ε δ : ℕ → ℝ} {δ₀ : ℝ} (hA : IsAligning F w A P ν ε δ δ₀) (hLT : L ≤ T) {a : ℝ}
  (haL : a < L) {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1) {or : E.Orientations}
  (Ω : StripSigns E or P ν δ₀) {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m)
  (hm1 : ∀ y, m y ⬝ᵥ m y = 1)

include hE hD hz hF ht hcl hwind hv hw hA hLT haL hx' hm hm1

/-- The sign of a disc in one metric: the surface of the disc and the solutions near it exist for
all fine fields, and their linearised equations with the clock have the sign of the disc, up to
signs of the ends. -/
theorem exists_hasClockSign (C : (E.Surface × ℝ → ℝ) → ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp' : p ≠ ⊤) :
    ∃ σ : ℤˣ → E.spinGenerators s → ℤˣ,
      (∀ σ₀ x y n, RigidDisc x y n → σ σ₀ y = σ₀ * σ σ₀ x) ∧
    ∃ δ₁ > 0, ∃ η₁ > 0, ∀ δ₂ ∈ Ioc 0 δ₁, ∀ η₂ ∈ Ioc 0 η₁,
      ∀ {x y : E.spinGenerators s} {i : ℤ} (q : RigidDisc y x i)
        {u : C(closedBall (0 : ℂ) 1, E.SymProduct)}, Duality.halfTurn u ∈ q.1.2.1 →
        IsRigidDisc E.upper E.lower E.basepoint x.1.1 y.1.1 i u →
    ∃ (j : ℕ) (D : RegularDisc p E.upper E.lower (c.symm 0) x.1.1 y.1.1 u 1)
      (H : Fin 1 → StripClock (fun ζ => stripForm u (ζ.re, ζ.im)) (c.symm '' closedBall 0 1))
      (κ ℓ : ℝ) (C₁ : ℕ → ℝ) (y' : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ)
      (K₁ : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ), j = i ∧ D.AreClocks H ∧ 0 < κ ∧ 0 < ℓ ∧
      (∀ j, P j (y' j) ∈ SymmetricProductSpace.points y.1.1) ∧ AreLiftedEnds P (x' x) y' ∧
    ∃ n₁ : ℕ, ∀ n₀ ≥ n₁, ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ →
      HoldsWithScale F w A P ν ε δ fun {n d H' _ _} sc η N => ∀ G G₀ Q, N.IsStar η x' G G₀ Q →
        Q.direction = m → G₀.HasMildZeros → (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) →
        (∃ G₂, N.IsStill η y' G₂) ∧ ∃ v : (y : Y) → TangentSpace (𝓡 3) y,
          ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, v y⟩ : TangentBundle (𝓡 3) Y)) ∧
          (∀ y, v y ≠ 0) ∧ direction N.isFrame v = m ∧
        ∀ G₂, N.IsStill η y' G₂ → ∀ k : ℕ, (F n).action y.1.1 + (k + j : ℕ) ≤ a →
        ∃ (R : N.RigidSurface (K₁ d H'.stretch H'.radius) κ ℓ C₁ η
            (fun ζ => stripForm u (ζ.re, ζ.im)) v (G x) G₂ x.1.1 k (k + j) 1 δ₂ η₂)
          (x₁ x₂ : ℝ → MonopoleFloer.Field Y) (z : ℝ → ℝ → MonopoleFloer.Field Y),
          R.HasClocks H ∧ R.still.IsRigidSurface R.cutoff R.unit (fun _ : Unit => R.tube)
            (fun _ => k) (fun _ => k) (fun _ => k + j) (fun _ => (F n).short.rotation 0) R.ends
            (N.surface (fun ζ => stripForm u (ζ.re, ζ.im)) R.curve) R.σ R.weight R.test ∧
          R.AreLines y.1.1 ε₁ x₁ x₂ z ∧
        ∀ᶠ r in atTop, let B := Q.opposite.datum r
        ∀ ρ, B.IsLimitLine ρ → ∀ σ₀ e, N.IsCommonSign Ω n₀ sc η Q r ρ σ₀ e →
        ∀ k₀ : Weight × PageFunction c, (∀ t, k₀.1.1 t = (H 0).im (-t)) →
          (∀ p, k₀.2.1 p = -((H 0).re (2 - p.2) * (H 0).weight p.1)) →
        ∀ γ ∈ gaugeGroup Y, ∀ left right,
          let path t := gaugeField B.isLocalFrameOn B.field γ (reverseField (z r) t)
          B.IsRigidLine (fun t => R.perturbation r (-t)) (Real.log r ^ 2 + 1 + 22)
            (fun j t => R.weight j (-t)) R.test left right path →
          ∀ s t, B.IsLimitAt (r • G₂.field) left s → B.IsLimitAt (r • (G x).field) right t →
            B.HasClockSign ρ (fun j t => R.weight j (-t)) R.test s t path
              (σ σ₀ x * (if 0 < discMeans (fun h => C h.1) u 0 (Prod.map Weight.velocity id k₀)
                then -1 else 1) * q.sign or * e (y', k + j) * e (x' x, k)) := by
  let ς₁ : ℤˣ := ⟨frameSign (Pi.basisFun ℝ (Fin 1)), frameSign (Pi.basisFun ℝ (Fin 1)),
    frameSign_mul_self _, frameSign_mul_self _⟩
  refine ⟨fun σ₀ x => ς₁ * Ω.generatorSign σ₀ x.1, fun σ₀ x y n q => ?_,
    (exists_isLineCurve hE hD hz hF ht hcl hwind hv hw hA hLT haL hx' Ω hm hm1 C hp hp').imp
      fun δ₁ => And.imp_right (Exists.imp fun η₁ => And.imp_right fun hG => ?_)⟩
  · simp only [Ω.generatorSign_eq σ₀ q]
    exact mul_left_comm _ _ _
  intro δ₂ hδ₂ η₂ hη₂ x y i q u hu hu'
  refine (hG δ₂ hδ₂ η₂ hη₂ q hu hu').imp fun j => Exists.imp fun D => Exists.imp fun H =>
    Exists.imp fun κ => Exists.imp fun ℓ => Exists.imp fun C₁ => Exists.imp fun y' =>
      Exists.imp fun K₁ => And.imp_right <| And.imp_right <| And.imp_right <| And.imp_right <|
        And.imp_right <| And.imp_right fun hG => ?_
  obtain ⟨k', hk', hG⟩ := hG
  refine hG.imp fun n₁ h n₀ hn₀ => (h n₀ hn₀).elim fun b hb => hb.2.imp fun ε₀ =>
    And.imp_right fun hG ε₁ hε₁ hF₁ => ((hG ε₁ hε₁ hF₁).and (holdsWithScale_hasClockSign
      (x' := x') hF hwind hw hA Ω hm1 n₀ b hb.1)).mono ?_
  intro n d H' μ B sc η N h G G₀ Q hN hQ hG₀ hs
  refine (h.1 G G₀ Q hN hQ hG₀ hs).imp_right (Exists.imp fun v hv => ⟨hv.1, hv.2.1, hv.2.2.1,
    fun G₂ hG₂ k hk => ?_⟩)
  refine (hv.2.2.2.2 G₂ hG₂ k hk).imp fun R hR => ?_
  obtain ⟨Z, l, l', Z₁, T', hRH, hR, hZ, hZb, hZe, hZ₁, hl, hl', hu₁, hu₂, hG⟩ := hR
  obtain ⟨t, ht, hJ⟩ := h.2 G G₀ Q hN hQ hv.2.2.2.1 hZ hZb hZe hZ₁
  refine (hG t ht).imp fun x₁ => Exists.imp fun x₂ => Exists.imp fun z hz => ⟨hRH, hR, hz.1, ?_⟩
  obtain ⟨-, X, θ, A', φ, hXZ, hX⟩ := hz
  by_cases h0 : ∃ k₀ : Weight × PageFunction c, (∀ t, k₀.1.1 t = (H 0).im (-t)) ∧
    ∀ p, k₀.2.1 p = -((H 0).re (2 - p.2) * (H 0).weight p.1)
  swap
  · exact .of_forall fun r ρ _ σ₀ e _ k₀ h1 h2 => (h0 ⟨k₀, h1, h2⟩).elim
  obtain ⟨k₀, h1, h2⟩ := h0
  refine (hJ (w' := R.weight) (η' := R.test) hl hl' hu₁ hu₂ hXZ (hX k₀ h1 h2)).mono fun r h => ?_
  intro B ρ hρ σ₀ e he k₁ h3 h4 γ hγ left right path hpath s₁ t₁ hs₁ ht₁
  obtain rfl : k₁ = k₀ := Prod.ext (Subtype.ext (funext fun t => (h3 t).trans (h1 t).symm))
    (Subtype.ext (funext fun p => (h4 p).trans (h2 p).symm))
  have h5 : R.perturbation r (-(Real.log r ^ 2 + 1 + 22)) = r • (G x).field ∧
      R.perturbation r (Real.log r ^ 2 + 1 + 22) = r • G₂.field :=
    R.toSolvable.perturbation_eq_smul_field (by linarith)
  have h7 := h ρ hρ σ₀ e he γ hγ hpath s₁ t₁ (by simpa only [neg_neg, h5.2] using hs₁)
    (by simpa only [h5.1] using ht₁)
  rw [Ω.neg_mul_endSign σ₀ q hk'] at h7
  convert h7 using 1
  push_cast
  rfl

end SeibergWitten.HeegaardPlug
