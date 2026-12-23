/-
Families of lines from the constant line at an end to a line that follows a disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.PlugRegions

/-!
# Families of lines to a guided line

The line of a rigid surface ends at two generators. Between it and the constant line at its late
end there is a family of lines. For fine fields each of them has a region of solutions: those whose
flux is near a given number. We choose these numbers smooth in the family, and such that the last
one is the flux of a given solution that follows the disc.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holds_isRegionFamily`
-/

open ContinuousLog Filter HeegaardFloer Metric MonopoleFloer Set Uniformity
open FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Continuous functions are near smooth ones with a given value at the end. -/
private theorem exists_contDiff_near {φ : ℝ → ℝ} (hφ : Continuous φ) {f δ ε : ℝ}
    (hf : |f - φ 1| ≤ δ) (hδ : δ < ε) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ ψ 1 = f ∧ ∀ u ∈ Icc (0 : ℝ) 1, |ψ u - φ u| ≤ ε := by
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 φ hφ.continuousOn ((ε - δ) / 2)
    (by linarith)
  refine ⟨fun u => p.eval u + (f - p.eval 1), (Polynomial.contDiff_aeval p _).add contDiff_const,
    by ring, fun u hu => ?_⟩
  obtain ⟨h1, h2⟩ := abs_lt.1 (hp u hu)
  obtain ⟨h3, h4⟩ := abs_lt.1 (hp 1 (right_mem_Icc.2 zero_le_one))
  obtain ⟨h5, h6⟩ := abs_le.1 hf
  exact abs_le.2 ⟨by linarith, by linarith⟩

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : HeegaardFloer.AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  (hE : IsGenericDiagram E) (hD : IsPlugDiagram E.upper E.lower c T)
  (hz : c.symm 0 = E.basepoint) {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
  (ht : (F 0).HasTime) (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
  (hshort : ∀ t, (F 0).density ((F 0).short (t, 0)) = 1)
  (hpos : ∀ x, (F 0).field x ≠ 0 → 0 < (F 0).density x)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀)
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1)
include hE hD hz hF ht hcl hshort hpos hwind hv hw hA hx'

/-- **Guided lines are the ends of families with regions**: the flux at the end is that of a given
solution that follows the disc. -/
theorem exists_holds_isRegionFamily (hLT : L ≤ T) {a : ℝ} (haL : a < L)
    (hx : ∀ x : E.spinGenerators s, (F 0).action x.1.1 ≤ a) {m : Y → Fin 3 → ℝ}
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
    {C : (E.Surface × ℝ → ℝ) → ℝ} (hC : letI : MeasurableSpace Y := borel Y
      haveI : BorelSpace Y := ⟨rfl⟩
      HasVacuumMeans F m C) {x y : E.spinGenerators s × ℕ}
    {u : C(closedBall (0 : ℂ) 1, E.SymProduct)}
    (hu : IsWhitneyDisk (torus fun j => range (E.upper j)) (torus fun j => range (E.lower j))
      x.1.1.1 y.1.1.1 u)
    (hJ : IsHolomorphicDisk 𝓘(ℝ, Fin (E.genus + 1 - 1) → ℂ) (complexStructurePath _) u)
    (hn : HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (E.upper j))
      (fun j => range (E.lower j)) (c.symm 0) (Quot.mk _ ⟨u, hu⟩) ((y.2 : ℤ) - x.2))
    {y' : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
    (hy' : ∀ j, P j (y' j) ∈ SymmetricProductSpace.points y.1.1.1) {κ ℓ : ℝ} (hκ : 0 < κ)
    (hℓ : 0 < ℓ) (C₁ : ℕ → ℝ) (K₁ : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ) {ρ : ℝ} (hρ : ρ ∈ Ioo 0 (1 / 2))
    {β γ : ℕ → ℝ} (hβ : ∀ n, 0 < β n) (hγ : ∀ n, β n < γ n) :
    ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ → ∀ K : Set E.Surface, IsClosed K →
      Disjoint K (c.symm '' closedBall 0 1) → (∀ p ∈ Manifold3.circleSet E.upper ∩
        Manifold3.circleSet E.lower, Disjoint K (chartDisc p ε₁)) →
      (∀ f : E.Surface → ℂ, Continuous f → (∀ p, f p ≠ 0) → HasLogOn f K → HasLogOn f univ) →
      ∀ D₀ : ℝ, ∃ V ∈ 𝓤 (Weight × PageFunction c → ℝ),
        HoldsForFineFields F w A P ν ε δ fun {n d H' _ _} η N =>
          letI : MeasurableSpace Y := borel Y
          haveI : BorelSpace Y := ⟨rfl⟩
          ∀ G G₀ Q, N.IsStar η x' G G₀ Q → Q.direction = m → G₀.HasMildZeros →
          (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) →
          ∀ (q : ℂ → E.SymProduct) (v : (y : Y) → TangentSpace (𝓡 3) y) (G₂ : ExactField (-o))
            (p : E.SymProduct) (k l i : ℕ) (δ₁ η₁ : ℝ) (σ₀ : Option ℂ)
            (R : N.RigidSurface (K₁ d H'.stretch H'.radius) κ ℓ C₁ η q v (G x.1) G₂ p k l i δ₁ η₁
              σ₀), N.IsStill η y' G₂ → ∀ C₀ : ℝ, ∀ᶠ r in atTop,
          let B := Q.opposite.datum r
          let S := Real.log r ^ 2
          let ξ (u t : ℝ) : Y → Fin 3 → ℝ := r • AffineMap.lineMap (formField B.frame G₂.form)
            (stoppedForm B.frame R.field (G x.1) G₂ S (-t)) (Real.smoothTransition u)
          ∀ D, (F n).HasLabelDegrees Q
            (fun x : E.spinGenerators s => x.1.1) (fun x => (G x).field) ε₁ r K D →
          let lab := (F n).gradedSet m ε₁ r a D fun x : E.spinGenerators s => x.1.1
          ∀ z, IsFlowOn B.isLocalFrameOn B.field
              (fun t _ => (r • stoppedField R.field (G x.1) G₂ S (-t), 0)) univ z →
            (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm B.frame 0 (timeDeriv 1 z t) ^ 2 ≤ D₀ * r) →
            (∃ l l', l.label = y ∧ l'.label = x ∧ l.degree ≤ l'.degree + 1 ∧
              (∀ᶠ t in atBot, z t ∈ lab l) ∧ ∀ᶠ t in atTop, z t ∈ lab l') →
            (∃ σ, ∀ τ, (discMeans (fun h => C h.1) u τ,
              (F n).pageMeans B.isLocalFrameOn B.field fun t => z (t + (σ + τ))) ∈ V) →
          ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ |φ 0| ≤ ρ * r ∧ φ 1 = B.velocityFlux (ξ 1) z ∧
            ∀ l, B.IsRegionFamily lab l r (ρ * r) (π * r)⁻¹ a (1 / 2) (D₀ * r) C₀ (β n * r ^ 2)
              (γ n * r ^ 2) ((F n).reducibleValue (A n) * r ^ 2) (S + 1) ξ φ := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨ε₀, hε₀, h⟩ := exists_holds_isRegionLine hE hD hz hF ht hcl hshort hpos hwind hv hw hA hx'
    hLT haL hx hm hm1 hC hu hJ hn hy' hκ hℓ C₁ K₁ hρ hβ hγ
  refine ⟨ε₀, hε₀, fun ε₁ hε₁ hfine K hK hK1 hK2 hK3 D₀ => ?_⟩
  obtain ⟨V, hV, h⟩ := h ε₁ hε₁ hfine K hK hK1 hK2 hK3 D₀
  refine ⟨V, hV, h.mono ?_⟩
  intro n d H' μ B η N _ h G G₀ Q hG hQ hG₀ hs q v G₂ p k l i δ₁ η₁ σ₀ R hG₂ C₀
  filter_upwards [h G G₀ Q hG hQ hG₀ hs q v G₂ p k l i δ₁ η₁ σ₀ R hG₂ C₀, eventually_gt_atTop 0]
    with r ⟨φ, hφ, hφ0, h⟩ hr
  intro B S ξ D hD' lab z hz hzE hl hσ
  obtain ⟨h1, h2⟩ := h D hD'
  obtain ⟨ψ, hψ, hψ1, hψφ⟩ := exists_contDiff_near hφ (h1 z hz hzE hl hσ)
    (mul_lt_mul_of_pos_right (half_lt_self hρ.1) hr)
  have hfr (k p) : Q.opposite.frame r k p = -(G x.1).frame k p := by
    rw [(hG.isStill x.1).frame_eq, ← hG.frame_eq, ← hG.isFieldPath.frame_eq r]
    rfl
  exact ⟨ψ, hψ, by simpa [hφ0] using hψφ 0 (left_mem_Icc.2 zero_le_one), hψ1, fun l =>
    R.isMovingField.isRegionFamily hfr (sq_nonneg _) (fun _ _ => rfl) hψ.continuous fun u hu =>
      h2 u hu _ (hψφ u hu) l⟩

end SeibergWitten.HeegaardPlug
