/-
The orders of two-sided leaves along the seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.SquashedReadings
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.JoinedSides

/-!
# Orders of leaves below half the normal counts

A form which near each seam point is on both sides one side with one limit, of an order less than
one half, is read by the foot and the height as a form whose orders are less than half the normal
counts.  So the joined representatives are leaves whose squashings have seam families.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.exists_halfOrder_joinSides`: the orders of two sides.
* `QuantisationTheory.BVBFV.ClusterLimit.isHalfRegularLeaf_of_isTwoSided`
* `QuantisationTheory.BVBFV.ClusterLimit.isHalfRegularLeaf_joined`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Module
open QuantisationTheory.BVBFV.CrossPropagator QuantisationTheory.BVBFV.SeamRegularisation
open scoped Manifold ContDiff Topology
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

section Sides

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ : Type*} {b : Basis κ ℝ X}
  {U : Set X} {q : ℕ} {δ : ℝ}
  {Gp Gm : X × (Unit → ℝ) → (X × (Unit → ℝ)) [⋀^Fin q]→L[ℝ] ℝ} {L : X → X [⋀^Fin q]→L[ℝ] ℝ}

/-- **Two sides of order less than one half** have orders less than half the normal counts. -/
theorem exists_halfOrder_joinSides (hδ : δ < 1 / 2) (hU : IsOpen U) (hL : ContDiffOn ℝ ∞ L U)
    (hp : HasSideLimit b U δ Gp L) (hm : HasSideLimit b U δ Gm L) (S : Finset Unit)
    (c : S → Bool) (w : Fin q → κ ⊕ S) (r : ℕ) :
    ∃ k : S → ℝ, (∀ j, k j < normalCount w j / 2) ∧
      HasOrder U r k fun z =>
        strataPart S c (joinSides Gp Gm L) z fun s => heightVector b (w s) := by
  obtain ⟨k, hk, hord⟩ := exists_order_strataPart hU (contDiffOn_faceForm_joinSides hL)
    (b := b) (θ := 1 / 2) (fun c hc w r => exists_order_sidePart_joinSides (b := b) hδ
      (by norm_num) (by norm_num)
      hU hL (by rintro G (rfl | rfl); exacts [hp.smooth, hm.smooth])
      (by rintro G (rfl | rfl); exacts [hp.order, hm.order])
      (by
        rintro G (rfl | rfl)
        exacts [fun w => ⟨hp.order_heightDeriv w, hp.tendsto w⟩,
          fun w => ⟨hm.order_heightDeriv w, hm.tendsto w⟩]) hc w r) S c w r
  exact ⟨k, fun j => (hk j).trans_eq (one_div_mul_eq_div 2 _), hord⟩

end Sides

variable {n q : ℕ}

/-- It passes to smaller neighbourhoods. -/
theorem IsHalfRegularLeaf.mono {Sm : Type} [TopologicalSpace Sm]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Sm] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] {V V' : Set M} {p : M → Sm} {t : M → ℝ}
    {R : (x : M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (h : IsHalfRegularLeaf V p t R) (hV : V' ⊆ V) : IsHalfRegularLeaf V' p t R := fun s₀ => by
  obtain ⟨d, φ, O, U, δ', F, hO, hs, hδ', hφ, hmap, hF, hord, hread⟩ := h s₀
  exact ⟨d, φ, O, U, δ', F, hO, hs, hδ', hφ, hmap, hF, hord,
    fun y hy => hread y ⟨hV hy.1, hy.2⟩⟩

section TwoSided

variable {P Q₁ Q₂ : PolarisedManifold n} {S : Type} [TopologicalSpace S]
  [ChartedSpace (SeamVector n) S] [IsManifold (𝓡 n) ∞ S] {seam : S → P.M} {V : Set P.M}
  {B : S × ℝ → P.M} {p : P.M → S} {t : P.M → ℝ} {δ δo : ℝ}
  {f₁ : Q₁.M → P.M} {f₂ : Q₂.M → P.M}

/-- **Two-sided forms of order less than one half are half regular leaves.** -/
theorem isHalfRegularLeaf_of_isTwoSided (hC : IsSeamCollar (k := n) seam V B p t δ)
    (hδo : δo < 1 / 2) {R : (y : P.M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin q]→L[ℝ] ℝ}
    (hR : ∀ s₀, ∃ D : SeamCharts f₁ f₂ B s₀, D.IsTwoSided V p t δo R) :
    IsHalfRegularLeaf V p t R := fun s₀ => by
  obtain ⟨D, L, hL, h₁, h₂, hseam⟩ := hR s₀
  refine ⟨n, extChartAt (𝓡 n) s₀,
    (extChartAt (𝓡 n) s₀).source ∩ extChartAt (𝓡 n) s₀ ⁻¹' D.U, D.U, D.width, _,
    (continuousOn_extChartAt s₀).isOpen_inter_preimage (isOpen_extChartAt_source s₀) D.isOpen,
    ⟨mem_extChartAt_source s₀, D.centre_mem⟩, D.width_pos,
    (contMDiffOn_extChartAt (I := 𝓡 n) (x := s₀)).mono fun s hs => by
      simpa [extChartAt_source] using hs.1,
    fun s hs => hs.2, h₁.isStrataRegular_joinSides (hδo.trans (by norm_num)) D.isOpen hL h₂,
    fun T c w => exists_halfOrder_joinSides hδo D.isOpen hL h₁ h₂ T c w 0, fun y hy ht => ?_⟩
  rw [show (fun y => (extChartAt (𝓡 n) s₀ (p y), fun _ : Unit => t y)) =
    sideCoordinates s₀ p t 1 from funext fun y => by simp [sideCoordinates]]
  exact pullback_joinSides hC D.isSideChart₁ D.isSideChart₂ D.near (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) hy.1 hy.2.1 hy.2.2 ht fun h => hseam y hy.1 h hy.2.1

end TwoSided

variable {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P} {gf₁ : GaugeFixing P₁}
  {gf₂ : GaugeFixing P₂} {c₁ : ResidualBases gf₁} {c₂ : ResidualBases gf₂} {V : Set P.M}
  {B : G.S × ℝ → P.M} {p : P.M → G.S} {t : P.M → ℝ} {δ : ℝ}
  {chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {eta : (p : P.M × P.M) →
    TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}

/-- **The joined representatives are half regular leaves.** -/
theorem isHalfRegularLeaf_joined (hC : IsSeamCollar (k := n) G.seam V B p t δ)
    (hpos : ∀ s, 0 < mvfderiv (𝓡∂ (n + 1)) (t ∘ (G.fold ∘ Sum.inl)) (P₁.incl (G.seam₁ s))
      (EuclideanSpace.single 0 1))
    (hneg : ∀ s, mvfderiv (𝓡∂ (n + 1)) (t ∘ (G.fold ∘ Sum.inr)) (P₂.incl (G.seam₂ s))
      (EuclideanSpace.single 0 1) < 0)
    (hflux : HasUnitFlux G B gf₁ gf₂) (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta)
    (hval : IsSeamValued G c₁ c₂ p chi chiDual) :
    (∀ R, IsHalfRegularLeaf V p t (chi R)) ∧ ∀ R, IsHalfRegularLeaf V p t (chiDual R) := by
  choose D hD using fun s₀ =>
    exists_seamCharts_joined G c₁ c₂ hC hpos hneg hflux hJ hval (δo := 1 / 4) (by norm_num) s₀
  exact ⟨fun R => isHalfRegularLeaf_of_isTwoSided hC (by norm_num) fun s₀ => ⟨D s₀, (hD s₀).1 R⟩,
    fun R => isHalfRegularLeaf_of_isTwoSided hC (by norm_num) fun s₀ => ⟨D s₀, (hD s₀).2 R⟩⟩

end QuantisationTheory.BVBFV.ClusterLimit

end
