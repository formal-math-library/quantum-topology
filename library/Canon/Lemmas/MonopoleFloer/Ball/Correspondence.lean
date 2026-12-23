/-
Sections over a ball in the cylinder and over the slice at time zero with the same pull-backs.
-/
import Canon.Lemmas.MonopoleFloer.Ball.PullBack
import Canon.Lemmas.MonopoleFloer.BlownUp.GenericSection
import Canon.Lemmas.MonopoleFloer.PathSections.Charts
import Canon.Lemmas.MonopoleFloer.PathSections.Variations

/-!
# Corresponding sections over a ball and over the slice

A section of the line bundle of a basepoint over a ball in the cylinder and one over the slice at
time zero correspond to each other if they have the same pull-backs to the trajectories.  Then they
are generic together.

## Main results

* `MonopoleFloer.isGenericSection_iff_isGenericOver`: corresponding sections are generic together.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold FurtherProofs.MonopoleKnot
open SeibergWitten (direction contMDiff_direction direction_sq_add_sq_add_sq spinorInner
  spinorInner_smul_left)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

/-- Trajectories restrict to every piece of the cylinder which contains a slice. -/
theorem IsTrajectory.mem_pathsOver {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y}
    (hγ : IsTrajectory he u q a b γ) {X : Type*} {j : X → ℝ × Y} {t : ℝ}
    (ht : ∀ y, (t, y) ∈ range j) : γ ∈ pathsOver j := by
  obtain ⟨y, hy⟩ := Function.ne_iff.1 (spinor_ne_zero (hγ.2.1 t))
  obtain ⟨x, hx⟩ := ht y
  exact ⟨x, by rwa [hx]⟩

variable [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  (ha : IsAdmissiblePerturbation he u q)

include hu hu0 hq ha

/-- **Sections over paths which agree on the trajectories** up to a factor without zeros are
transverse to zero together. -/
theorem IsPathSection.isTransverseFunction_iff {U U' V : Set (ℝ → BlownUp Y)} {p p' : Y}
    {S S' ρ : (ℝ → BlownUp Y) → ℂ} (hS : IsPathSection he u U p S)
    (hS' : IsPathSection he u U' p' S') (hρ : IsPathFunction V ρ)
    (h : ∀ (a b : CriticalClass he u q) γ, IsTrajectory he u q a b γ → γ ∈ U ∧ γ ∈ U' ∧ γ ∈ V ∧
      ρ γ ≠ 0 ∧ S γ = ρ γ * S' γ) {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y}
    (hγ : IsTrajectory he u q a b γ) :
    IsTransverseFunction he u q S γ ↔ IsTransverseFunction he u q S' γ := by
  obtain ⟨hU, hU', hV, hρ0, hSρ⟩ := h a b γ hγ
  by_cases h0 : S' γ = 0
  swap
  · exact iff_of_true (fun h1 => absurd (hSρ ▸ h1) (mul_ne_zero hρ0 h0)) fun h1 => absurd h1 h0
  have key {T : Set (ℝ → Tangent Y)} (hT : T = univ ∧ (∀ t, 0 < (γ t).radius) ∨
      T = boundaryVariations ∧ ∀ t, (γ t).radius = 0) :
      IsTransverseFunctionAt he u q S T γ ↔ IsTransverseFunctionAt he u q S' T γ := by
    obtain ⟨k, F, hF, rfl⟩ := hγ.exists_isTrajectoryChart hu hu0 hq ha hT
    have hn := contMDiff_direction he u hu hu0
    have hF' := hF.isSmoothPathFamily
    have h1 (v) (hv : v ∈ T) (hd : IsDecaying he u (F 0) v)
        (hl : linearisedFlow he u q (F 0) v = 0) :
        pathDeriv S (F 0) v = ρ (F 0) * pathDeriv S' (F 0) v := by
      obtain ⟨w, f, hf, hw⟩ := (hF.existsUnique 0 ⟨hv, hd, hl⟩).exists
      obtain rfl : v = fun t => familyVelocity F 0 w t + gaugeDirection he u (F 0 t) f :=
        funext fun t => sub_eq_iff_eq_add'.1 (hw t)
      rw [hS.pathDeriv_familyVelocity_add hn hF' hU (by rw [hSρ, h0, mul_zero]) w hf,
        hS'.pathDeriv_familyVelocity_add hn hF' hU' h0 w hf,
        funext fun s => (h a b _ (hF.isTrajectory s)).2.2.2.2,
        fderiv_fun_mul ((hρ.contDiffAt hF' hV).differentiableAt (by simp))
          ((hS'.contDiffAt hF' hU').differentiableAt (by simp)), h0]
      simp
    constructor
    · intro h2 z
      obtain ⟨v, hv, hd, hl, h3⟩ := h2 (ρ (F 0) * z)
      exact ⟨v, hv, hd, hl, mul_left_cancel₀ hρ0 ((h1 v hv hd hl).symm.trans h3)⟩
    · intro h2 z
      obtain ⟨v, hv, hd, hl, h3⟩ := h2 ((ρ (F 0))⁻¹ * z)
      exact ⟨v, hv, hd, hl, by rw [h1 v hv hd hl, h3, mul_inv_cancel_left₀ hρ0]⟩
  have h0' : S γ = 0 := by rw [hSρ, h0, mul_zero]
  simp only [IsTransverseFunction, h0, h0', forall_const]
  by_cases hr : ∀ t, (γ t).radius = 0
  · -- on the boundary the variations tangent to it suffice
    have h1 {S : (ℝ → BlownUp Y) → ℂ} (h : IsTransverseFunctionAt he u q S boundaryVariations γ) :
        IsTransverseFunctionAt he u q S univ γ := fun z =>
      (h z).imp fun _ h => ⟨mem_univ _, h.2⟩
    simp only [hr, implies_true, forall_const]
    rw [and_iff_right_of_imp h1, and_iff_right_of_imp h1, key (.inr ⟨rfl, hr⟩)]
  · obtain ⟨t, ht⟩ := not_forall.1 hr
    simp only [hr, IsEmpty.forall_iff, and_true]
    exact key (.inl ⟨rfl, hγ.radius_pos hu hu0 hq ((hγ.2.1 t).2.1.lt_of_ne' ht)⟩)

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] {f : Option (Fin 3) → (x : X) → TangentSpace I x} {j : X → ℝ × Y}
  (hj : IsPiece e f j)
  (hX : ∀ (a b : CriticalClass he u q) γ, IsTrajectory he u q a b γ → γ ∈ pathsOver j) {x : X}

include hj hX

/-- **Sections over the slice and over the ball with the same pull-backs** to the trajectories, up
to a smooth factor without zeros, are generic together. -/
theorem isGenericSection_iff_isGenericOver {σ : BlownUp Y → ℂ}
    (hσ : IsBasepointSection e (direction he u) (j x).2 σ)
    {s : (X → Option (Fin 3) → ℝ) ×' ℝ ×' (X → ℍ[ℝ]) → ℂ}
    (hs : IsBasepointSection f (fun y => direction he u (j y).2) x s)
    {U : Set (ℝ → BlownUp Y)} {ρ : (ℝ → BlownUp Y) → ℂ} (hρ : IsPathFunction U ρ)
    (h : ∀ (a b : CriticalClass he u q) γ, IsTrajectory he u q a b γ → γ ∈ U ∧ ρ γ ≠ 0 ∧
      σ (γ 0) = ρ γ * s ((pathField he u q γ).restrict f j)) :
    IsGenericSection he u q (j x).2 σ ↔ IsGenericOver he u q f j x s := by
  refine and_congr (iff_of_true hσ hs) (forall₄_congr fun a b γ hγ => ?_)
  exact hσ.isPathSection.isTransverseFunction_iff hu hu0 hq ha (hj.isPathSection hu hu0 hq hs) hρ
    (fun a b γ hγ => ⟨mem_univ γ, hX a b γ hγ, h a b γ hγ⟩) hγ

/-- **The coordinates of the spinor at the centre** of the ball and at the basepoint of the slice at
time zero correspond to each other. -/
theorem isGenericSection_spinorInner_iff (hx : (j x).1 = 0) (w : ℍ[ℝ]) :
    IsGenericSection he u q (j x).2
        (fun c => spinorInner (direction he u (j x).2) (c.spinor (j x).2) w) ↔
      IsGenericOver he u q f j x fun c => spinorInner (direction he u (j x).2) (c.2.2 x) w := by
  have hn := direction_sq_add_sq_add_sq he u (hu0 (j x).2)
  refine isGenericSection_iff_isGenericOver hu hu0 hq ha hj hX
    (isBasepointSection_spinorInner hu0 _ w) (isBasepointSection_value f hn w)
    (hj.isPathFunction_normOver hu hu0 hq) fun a b γ hγ => ?_
  have h0 := (hj.normOver_pathField_ne_zero_iff hu hu0 hq hγ.1).2 (hX a b γ hγ)
  refine ⟨hX a b γ hγ, Complex.ofReal_ne_zero.2 h0, ?_⟩
  have h1 : ((pathField he u q γ).restrict f j).2.2 x =
      ((pathField he u q γ).normOver f j)⁻¹ • (γ 0).spinor (j x).2 := by
    change _ • (radialSolution _ (j x).1 • (γ (j x).1).spinor (j x).2) = _
    rw [hx, radialSolution_zero, one_smul]
  rw [h1, spinorInner_smul_left, Complex.ofReal_inv,
    mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 h0)]

end MonopoleFloer
