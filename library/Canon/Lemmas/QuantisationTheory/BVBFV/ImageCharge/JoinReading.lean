/-
Forms of a glued manifold read at a point of its seam.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.SideReading
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.SideData
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.SquashRest

/-!
# Forms at a seam point

A form of a glued manifold whose pull-backs to the two pieces are, in collar coordinates, sides
with one tangential limit, and which on the seam is this limit, is read by the seam point and the
height as a form regular along the strata, with its differential.

## Main definitions

* `QuantisationTheory.BVBFV.IsSideChart`: coordinates of a piece on one side of the seam.

## Main results

* `QuantisationTheory.BVBFV.pullback_joinSides`: the form near the seam.
* `QuantisationTheory.BVBFV.isStrataReading_of_sides`: the reading.

This file contains lemmas and auxiliary definitions only.
-/

open Module Set Filter Function
open QuantisationTheory.BVBFV.CrossPropagator QuantisationTheory.BVBFV.SeamRegularisation
open scoped Manifold ContDiff Topology
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n q : ℕ} {P Q₁ Q₂ : PolarisedManifold n} {S : Type} [TopologicalSpace S]
  [ChartedSpace (SeamVector n) S]

/-- `Φ` on `O` gives coordinates of `Q` over the chart at `s₀`, in which the map `f` to the glued
manifold is the collar with the height times `c`. -/
structure IsSideChart {Q : PolarisedManifold n} (f : Q.M → P.M) (B : S × ℝ → P.M) (s₀ : S) (c : ℝ)
    (x₀ : Q.M) (Φ : PointVector n → PointVector n) (O : Set (PointVector n)) : Prop where
  smooth : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f
  isOpen : IsOpen O
  contDiffOn : ContDiffOn ℝ ∞ Φ O
  mem : ∀ u ∈ O, 0 < u 0 → Φ u ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target ∧ 0 < Φ u 0 ∧
    f ((extChartAt (𝓡∂ (n + 1)) x₀).symm (Φ u)) =
      B ((extChartAt (𝓡 n) s₀).symm (horizontal u), c * u 0)

variable [IsManifold (𝓡 n) ∞ S] {seam : S → P.M} {V : Set P.M} {B : S × ℝ → P.M} {p : P.M → S}
  {t : P.M → ℝ} {δ δ₁ : ℝ} (hC : IsSeamCollar (k := n) seam V B p t δ) {s₀ : S}
  {U : Set (SeamVector n)} {κ : PointVector n → ℝ}
  {f₁ : Q₁.M → P.M} {x₁ : Q₁.M} {Φ₁ : PointVector n → PointVector n} {O₁ : Set (PointVector n)}
  {f₂ : Q₂.M → P.M} {x₂ : Q₂.M} {Φ₂ : PointVector n → PointVector n} {O₂ : Set (PointVector n)}
  (h₁ : IsSideChart f₁ B s₀ 1 x₁ Φ₁ O₁) (h₂ : IsSideChart f₂ B s₀ (-1) x₂ Φ₂ O₂)
  (hN : ∀ a ∈ U, ∀ s : ℝ, 0 < s → s < δ₁ →
    polarPoint s a ∈ O₁ ∧ polarPoint s a ∈ O₂ ∧ κ (polarPoint s a) = 1)

/-- The reflection of the height. -/
def reflectHeight : SeamVector n × (Unit → ℝ) →L[ℝ] SeamVector n × (Unit → ℝ) :=
  (ContinuousLinearMap.id ℝ (SeamVector n)).prodMap (-ContinuousLinearMap.id ℝ (Unit → ℝ))

include hC h₁ h₂ hN in
/-- **The form near the seam** is the pull-back of the joined sides. -/
theorem pullback_joinSides {R : (y : P.M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin q]→L[ℝ] ℝ}
    {χ₁ : (x : Q₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    {χ₂ : (x : Q₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hχ₁ : ∀ u ∈ O₁, 0 < u 0 → χ₁ ((extChartAt (𝓡∂ (n + 1)) x₁).symm (Φ₁ u)) =
      Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f₁ R
        ((extChartAt (𝓡∂ (n + 1)) x₁).symm (Φ₁ u)))
    (hχ₂ : ∀ u ∈ O₂, 0 < u 0 → χ₂ ((extChartAt (𝓡∂ (n + 1)) x₂).symm (Φ₂ u)) =
      Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f₂ R
        ((extChartAt (𝓡∂ (n + 1)) x₂).symm (Φ₂ u)))
    {L : SeamVector n → SeamVector n [⋀^Fin q]→L[ℝ] ℝ} {y : P.M} (hy : y ∈ V)
    (hs : p y ∈ (extChartAt (𝓡 n) s₀).source) (hU : extChartAt (𝓡 n) s₀ (p y) ∈ U)
    (hδ : |t y| < δ₁)
    (hseam : t y = 0 → R y = Manifold.pullback (𝓡∂ (n + 1)) 𝓘(ℝ, SeamVector n)
      (fun y => extChartAt (𝓡 n) s₀ (p y)) L y) :
    R y = Manifold.pullback (𝓡∂ (n + 1)) 𝓘(ℝ, SeamVector n × (Unit → ℝ))
      (sideCoordinates s₀ p t 1)
      (joinSides (collarForm κ x₁ Φ₁ χ₁) (collarForm κ x₂ Φ₂ χ₂) L) y := by
  have hσ : ∀ c : ℝ, MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, SeamVector n × (Unit → ℝ))
      (sideCoordinates s₀ p t c) y := fun c =>
    (contMDiffAt_sideCoordinates hC c hy hs).mdifferentiableAt (by simp)
  have hlin : ∀ (T : SeamVector n × (Unit → ℝ) →L[ℝ] SeamVector n × (Unit → ℝ))
      (K : SeamVector n × (Unit → ℝ) → (SeamVector n × (Unit → ℝ)) [⋀^Fin q]→L[ℝ] ℝ) (z),
      Manifold.pullback 𝓘(ℝ, SeamVector n × (Unit → ℝ)) 𝓘(ℝ, SeamVector n × (Unit → ℝ)) T K z =
        (K (T z)).compContinuousLinearMap T := fun T K z =>
    ContinuousAlternatingMap.ext fun v => by
      refine (Manifold.pullback_apply (I := 𝓘(ℝ, SeamVector n × (Unit → ℝ)))
        (I' := 𝓘(ℝ, SeamVector n × (Unit → ℝ))) T K z v).trans ?_
      rw [mfderiv_eq_fderiv, T.fderiv]
      rfl
  rcases lt_trichotomy (t y) 0 with hneg | h0 | hpos
  · have hcomp : sideCoordinates s₀ p t (-1) = reflectHeight ∘ sideCoordinates s₀ p t 1 :=
      funext fun z => Prod.ext rfl (funext fun _ => by simp [sideCoordinates, reflectHeight])
    have hK : joinSides (collarForm κ x₁ Φ₁ χ₁) (collarForm κ x₂ Φ₂ χ₂) L
        (sideCoordinates s₀ p t 1 y) = Manifold.pullback 𝓘(ℝ, SeamVector n × (Unit → ℝ))
          𝓘(ℝ, SeamVector n × (Unit → ℝ)) reflectHeight (collarForm κ x₂ Φ₂ χ₂)
            (sideCoordinates s₀ p t 1 y) := by
      rw [hlin]
      simp [joinSides, sideCoordinates, reflectHeight, hneg, hneg.not_gt]
    obtain ⟨-, hO, hκ⟩ := hN _ hU (-t y) (neg_pos.2 hneg) (by rwa [abs_of_neg hneg] at hδ)
    refine Eq.trans ?_ ((Manifold.BoundaryKernel.pullback_comp_apply (g := reflectHeight)
      (ContinuousLinearMap.differentiableAt _).mdifferentiableAt (hσ 1)
      (collarForm κ x₂ Φ₂ χ₂)).trans (Manifold.BoundaryKernel.pullback_congr_apply hK).symm)
    rw [← hcomp]
    exact (pullback_collarForm hC h₂.smooth h₂.isOpen h₂.contDiffOn (Or.inr rfl) h₂.mem hχ₂ hy hs
      (by simpa using hneg) (by simpa [sideCoordinates] using hO)
      (by simpa [sideCoordinates] using hκ)).symm
  · have hK : joinSides (collarForm κ x₁ Φ₁ χ₁) (collarForm κ x₂ Φ₂ χ₂) L
        (sideCoordinates s₀ p t 1 y) = Manifold.pullback 𝓘(ℝ, SeamVector n × (Unit → ℝ))
          𝓘(ℝ, SeamVector n) (Prod.fst : SeamVector n × (Unit → ℝ) → SeamVector n) L
            (sideCoordinates s₀ p t 1 y) := by
      refine ContinuousAlternatingMap.ext fun v => ?_
      refine Eq.trans ?_ (Manifold.pullback_apply (I := 𝓘(ℝ, SeamVector n × (Unit → ℝ)))
        (I' := 𝓘(ℝ, SeamVector n)) _ L _ v).symm
      rw [mfderiv_eq_fderiv, fderiv_fst]
      simp [joinSides, sideCoordinates, h0]
      rfl
    rw [Manifold.BoundaryKernel.pullback_congr_apply hK]
    exact (hseam h0).trans (Manifold.BoundaryKernel.pullback_comp_apply
      (g := (Prod.fst : SeamVector n × (Unit → ℝ) → SeamVector n))
      differentiableAt_fst.mdifferentiableAt (hσ 1) L)
  · obtain ⟨hO, -, hκ⟩ := hN _ hU (t y) hpos (by rwa [abs_of_pos hpos] at hδ)
    refine Eq.trans ?_ (Manifold.BoundaryKernel.pullback_congr_apply (f := sideCoordinates s₀ p t 1)
      (show joinSides (collarForm κ x₁ Φ₁ χ₁) (collarForm κ x₂ Φ₂ χ₂) L
          (sideCoordinates s₀ p t 1 y) = collarForm κ x₁ Φ₁ χ₁ (sideCoordinates s₀ p t 1 y) by
        simp [joinSides, sideCoordinates, hpos])).symm
    exact (pullback_collarForm hC h₁.smooth h₁.isOpen h₁.contDiffOn (Or.inl rfl) h₁.mem hχ₁ hy hs
      (by simpa using hpos) (by simpa [sideCoordinates] using hO)
      (by simpa [sideCoordinates] using hκ)).symm

include hC h₁ h₂ hN in
/-- **The reading at a seam point.** -/
theorem isStrataReading_of_sides (hUo : IsOpen U) (hUt : U ⊆ (extChartAt (𝓡 n) s₀).target)
    (hδ₁ : δ₁ ≤ δ) {R : (y : P.M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin q]→L[ℝ] ℝ}
    {R' : (y : P.M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    (hRs : Manifold.IsSmoothFormOn (𝓡∂ (n + 1)) (V ∩ {y | t y ≠ 0}) R)
    (hRd : ∀ y ∈ V, t y ≠ 0 → Manifold.extDeriv (𝓡∂ (n + 1)) R y = R' y)
    {χ₁ : (x : Q₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    {χ₁' : (x : Q₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    {χ₂ : (x : Q₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    {χ₂' : (x : Q₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    (hχ₁ : ∀ u ∈ O₁, 0 < u 0 → χ₁ ((extChartAt (𝓡∂ (n + 1)) x₁).symm (Φ₁ u)) =
      Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f₁ R
        ((extChartAt (𝓡∂ (n + 1)) x₁).symm (Φ₁ u)))
    (hχ₁' : ∀ u ∈ O₁, 0 < u 0 → χ₁' ((extChartAt (𝓡∂ (n + 1)) x₁).symm (Φ₁ u)) =
      Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f₁ R'
        ((extChartAt (𝓡∂ (n + 1)) x₁).symm (Φ₁ u)))
    (hχ₂ : ∀ u ∈ O₂, 0 < u 0 → χ₂ ((extChartAt (𝓡∂ (n + 1)) x₂).symm (Φ₂ u)) =
      Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f₂ R
        ((extChartAt (𝓡∂ (n + 1)) x₂).symm (Φ₂ u)))
    (hχ₂' : ∀ u ∈ O₂, 0 < u 0 → χ₂' ((extChartAt (𝓡∂ (n + 1)) x₂).symm (Φ₂ u)) =
      Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f₂ R'
        ((extChartAt (𝓡∂ (n + 1)) x₂).symm (Φ₂ u)))
    {L : SeamVector n → SeamVector n [⋀^Fin q]→L[ℝ] ℝ}
    {L' : SeamVector n → SeamVector n [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    (hL : ContDiffOn ℝ ∞ L U) (hL' : ContDiffOn ℝ ∞ L' U) {δo : ℝ} (hδo : δo < 1)
    (hG₁ : HasSideLimit (finBasis ℝ (SeamVector n)) U δo (collarForm κ x₁ Φ₁ χ₁) L)
    (hG₂ : HasSideLimit (finBasis ℝ (SeamVector n)) U δo (collarForm κ x₂ Φ₂ χ₂) L)
    (hG₁' : HasSideLimit (finBasis ℝ (SeamVector n)) U δo (collarForm κ x₁ Φ₁ χ₁') L')
    (hG₂' : HasSideLimit (finBasis ℝ (SeamVector n)) U δo (collarForm κ x₂ Φ₂ χ₂') L')
    (hseam : ∀ y ∈ V, t y = 0 → p y ∈ (extChartAt (𝓡 n) s₀).source →
      R y = Manifold.pullback (𝓡∂ (n + 1)) 𝓘(ℝ, SeamVector n)
        (fun y => extChartAt (𝓡 n) s₀ (p y)) L y)
    (hseam' : ∀ y ∈ V, t y = 0 → p y ∈ (extChartAt (𝓡 n) s₀).source →
      R' y = Manifold.pullback (𝓡∂ (n + 1)) 𝓘(ℝ, SeamVector n)
        (fun y => extChartAt (𝓡 n) s₀ (p y)) L' y) :
    IsStrataReading (𝓡∂ (n + 1)) R R'
      (V ∩ p ⁻¹' ((extChartAt (𝓡 n) s₀).source ∩ extChartAt (𝓡 n) s₀ ⁻¹' U) ∩ {y | |t y| < δ₁})
      (fun y (_ : Unit) => t y) δ₁ := by
  set F := joinSides (collarForm κ x₁ Φ₁ χ₁) (collarForm κ x₂ Φ₂ χ₂) L
  set F' := joinSides (collarForm κ x₁ Φ₁ χ₁') (collarForm κ x₂ Φ₂ χ₂') L'
  have hcoord : (fun y => (extChartAt (𝓡 n) s₀ (p y), fun _ : Unit => t y)) =
      sideCoordinates s₀ p t 1 := funext fun y => by simp [sideCoordinates]
  set D : Set (SeamVector n × (Unit → ℝ)) := U ×ˢ univ.pi fun _ => {a : ℝ | a ≠ 0 ∧ |a| < δ₁}
  have hD : IsOpen D := hUo.prod (isOpen_set_pi finite_univ fun _ _ =>
    isOpen_ne.inter (isOpen_lt continuous_abs continuous_const))
  set Ψ : SeamVector n × (Unit → ℝ) → P.M := fun z => B ((extChartAt (𝓡 n) s₀).symm z.1, z.2 ())
  -- the inverse coordinates
  have hmem : ∀ z ∈ D, Ψ z ∈ V ∧ p (Ψ z) = (extChartAt (𝓡 n) s₀).symm z.1 ∧
      t (Ψ z) = z.2 () := fun z hz =>
    hC.param_mem _ ⟨mem_univ _, abs_lt.1 ((hz.2 () (mem_univ _)).2.trans_le hδ₁)⟩
  have hΨs : ∀ z ∈ D, ContMDiffAt 𝓘(ℝ, SeamVector n × (Unit → ℝ)) (𝓡∂ (n + 1)) ∞ Ψ z :=
    fun z hz => (hC.contMDiffOn_param.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
      ⟨mem_univ _, abs_lt.1 ((hz.2 () (mem_univ _)).2.trans_le hδ₁)⟩)).comp z
        ((((contMDiffOn_extChartAt_symm s₀).contMDiffAt
          ((isOpen_extChartAt_target s₀).mem_nhds (hUt hz.1))).comp z
            contDiff_fst.contMDiff.contMDiffAt).prodMk
          ((contDiff_apply ℝ ℝ ()).comp contDiff_snd).contMDiff.contMDiffAt)
  have hmaps : MapsTo Ψ D (V ∩ {y | t y ≠ 0}) := fun z hz =>
    ⟨(hmem z hz).1, by rw [mem_ofPred_eq, (hmem z hz).2.2]; exact (hz.2 () (mem_univ _)).1⟩
  have hback : ∀ {k : ℕ} (K : SeamVector n × (Unit → ℝ) →
      (SeamVector n × (Unit → ℝ)) [⋀^Fin k]→L[ℝ] ℝ)
      (T : (y : P.M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin k]→L[ℝ] ℝ),
      (∀ y ∈ V, p y ∈ (extChartAt (𝓡 n) s₀).source → extChartAt (𝓡 n) s₀ (p y) ∈ U →
        |t y| < δ₁ → T y = Manifold.pullback (𝓡∂ (n + 1)) 𝓘(ℝ, SeamVector n × (Unit → ℝ))
          (sideCoordinates s₀ p t 1) K y) →
      ∀ z ∈ D, Manifold.pullback 𝓘(ℝ, SeamVector n × (Unit → ℝ)) (𝓡∂ (n + 1)) Ψ T z = K z := by
    intro k K T hT z hz
    obtain ⟨hV, hp, ht⟩ := hmem z hz
    have hs : p (Ψ z) ∈ (extChartAt (𝓡 n) s₀).source :=
      hp ▸ (extChartAt (𝓡 n) s₀).map_target (hUt hz.1)
    have hσz : sideCoordinates s₀ p t 1 ∘ Ψ =ᶠ[𝓝 z] id :=
      eventually_of_mem (hD.mem_nhds hz) fun w hw => by
        obtain ⟨-, hp, ht⟩ := hmem w hw
        simp only [comp_apply, sideCoordinates, hp, ht, one_mul,
          (extChartAt (𝓡 n) s₀).right_inv (hUt hw.1)]
        exact Prod.ext rfl (funext fun _ => rfl)
    rw [Manifold.BoundaryKernel.pullback_congr_apply (hT _ hV hs
        (by rw [hp, (extChartAt (𝓡 n) s₀).right_inv (hUt hz.1)]; exact hz.1)
        (by rw [ht]; exact (hz.2 () (mem_univ _)).2)),
      ← Manifold.BoundaryKernel.pullback_comp_apply
        ((contMDiffAt_sideCoordinates hC 1 hV hs).mdifferentiableAt (by simp))
        ((hΨs z hz).mdifferentiableAt (by simp)) K]
    refine ContinuousAlternatingMap.ext fun v => ?_
    refine (Manifold.pullback_apply (I := 𝓘(ℝ, SeamVector n × (Unit → ℝ)))
      (I' := 𝓘(ℝ, SeamVector n × (Unit → ℝ))) _ K z v).trans ?_
    rw [hσz.mfderiv_eq, mfderiv_id, hσz.self_of_nhds]
    rfl
  have hread : ∀ y ∈ V, p y ∈ (extChartAt (𝓡 n) s₀).source →
      extChartAt (𝓡 n) s₀ (p y) ∈ U → |t y| < δ₁ →
      R y = Manifold.pullback (𝓡∂ (n + 1)) 𝓘(ℝ, SeamVector n × (Unit → ℝ))
        (sideCoordinates s₀ p t 1) F y := fun y hy hs hU ht =>
    pullback_joinSides hC h₁ h₂ hN hχ₁ hχ₂ hy hs hU ht fun h => hseam y hy h hs
  have hread' : ∀ y ∈ V, p y ∈ (extChartAt (𝓡 n) s₀).source →
      extChartAt (𝓡 n) s₀ (p y) ∈ U → |t y| < δ₁ →
      R' y = Manifold.pullback (𝓡∂ (n + 1)) 𝓘(ℝ, SeamVector n × (Unit → ℝ))
        (sideCoordinates s₀ p t 1) F' y := fun y hy hs hU ht =>
    pullback_joinSides hC h₁ h₂ hN hχ₁' hχ₂' hy hs hU ht fun h => hseam' y hy h hs
  have hopen : IsOpen (V ∩ {y | t y ≠ 0}) :=
    hC.isOpen.inter (isOpen_ne.preimage hC.contMDiff_height.continuous)
  refine ⟨n, fun y => extChartAt (𝓡 n) s₀ (p y), U, F, F',
    hG₁.isStrataRegular_joinSides hδo hUo hL hG₂, hG₁'.isStrataRegular_joinSides hδo hUo hL' hG₂',
    (contDiffOn_joinSides hUo hG₁.smooth hG₂.smooth).mono
      (prod_mono subset_rfl fun a ha => (ha () (mem_univ _)).1),
    fun z hz => ?_, fun y hy => hy.1.2.2, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · refine ((congrFun (Manifold.extDeriv_self F) z).symm.trans ?_).trans (hback F' R' hread' z hz)
    rw [← Manifold.extDeriv_congr_of_eventuallyEq
      (eventually_of_mem (hD.mem_nhds hz) fun w hw => hback F R hread w hw),
      hRs.extDeriv_pullback hD hΨs hmaps hz]
    exact Manifold.BoundaryKernel.pullback_congr_apply (hRd _ (hmaps hz).1 (hmaps hz).2)
  · exact (contMDiffAt_extChartAt' (by simpa [extChartAt_source] using hy.1.2.1)).comp y
      (hC.contMDiffOn_retraction.contMDiffAt (hC.isOpen.mem_nhds hy.1.1))
  · rw [hcoord]; exact hread y hy.1.1 hy.1.2.1 hy.1.2.2 hy.2
  · rw [hcoord]; exact hread' y hy.1.1 hy.1.2.1 hy.1.2.2 hy.2

omit [IsManifold (𝓡 n) ∞ S] in
/-- A shorter collar. -/
theorem _root_.QuantisationTheory.BVBFV.SeamRegularisation.IsSeamCollar.restrict
    (hC : IsSeamCollar (k := n) seam V B p t δ) (hδ₀ : 0 < δ₁) (hδ : δ₁ ≤ δ) :
    IsSeamCollar (k := n) seam (V ∩ {y | |t y| < δ₁}) B p t δ₁ := by
  have hsub : Ioo (-δ₁) δ₁ ⊆ Ioo (-δ) δ := Ioo_subset_Ioo (neg_le_neg hδ) hδ
  refine ⟨hδ₀, hC.isOpen.inter (isOpen_lt hC.contMDiff_height.continuous.abs continuous_const),
    ?_, fun x hx => hC.isInteriorPoint x hx.1,
    hC.contMDiffOn_param.mono (prod_mono subset_rfl hsub),
    hC.contMDiffOn_retraction.mono inter_subset_left, hC.contMDiff_height, fun q hq => ?_,
    fun x hx => ⟨hx.2, (hC.param_inverse x hx.1).2⟩, hC.param_zero⟩
  · rintro _ ⟨s, rfl⟩
    refine ⟨hC.range_subset (mem_range_self s), ?_⟩
    have h := (hC.param_mem (s, 0) ⟨mem_univ _, neg_neg_of_pos hC.pos, hC.pos⟩).2.2
    rw [hC.param_zero] at h
    rwa [mem_ofPred_eq, h, abs_zero]
  · obtain ⟨h1, h2, h3⟩ := hC.param_mem q ⟨hq.1, hsub hq.2⟩
    exact ⟨⟨h1, by rw [mem_ofPred_eq, h3]; exact abs_lt.2 hq.2⟩, h2, h3⟩

end QuantisationTheory.BVBFV

end
