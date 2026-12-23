/-
Signs of trajectories as signs of operators with oriented kernels.
-/
import Canon.Lemmas.AdditionalLemmas.MonopoleSigns.TrajectoryBorders
import Canon.Lemmas.Supplements.Monopole.OrientedTrajectories
import Canon.Lemmas.MonopoleFloer.Push.Orientation
import Canon.Lemmas.MonopoleFloer.Push.Paths
import Canon.Lemmas.MonopoleFloer.Push.TrajectoryEnds
import Canon.Lemmas.MonopoleFloer.Signs.KernelPaths
import Canon.Lemmas.MonopoleFloer.Signs.NormalPoints
import Canon.Lemmas.MonopoleFloer.Signs.PlacedTerms
import Canon.Lemmas.MonopoleFloer.Signs.TrajectorySigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.KernelSigns

/-!
# Signs of trajectories and oriented kernels

The signs of trajectories in the counts compare framings at their ends.  They are the signs of the
linearised equation over the cylinder, whose kernel is oriented by the velocity of the trajectory
or by the derivative of a section.  In the boundary obstructed case the outward normal completes the
image.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_hasKernelSign_rigid`: rigid trajectories.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_hasKernelSign_cut`: trajectories at the zeros of a
  section.
-/

open scoped BoundedContinuousFunction
open Set Filter MeasureTheory MonopoleFloer
open AdditionalLemmas (isLeastBorder_of_isPositiveOn)
open Supplements (orientsTrajectory)
open SingularInstanton (Border)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

attribute [local instance] normedSections innerSections

variable {D : SliceDatum}

private theorem borderParity_ne_zero {U T : Type*} (b : Border U T) : borderParity b ≠ 0 :=
  pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)

/-- Signs of borders are signs of the operator over the cylinder with an oriented kernel. -/
theorem HasLineSign.hasKernelSign
    {σ : BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    {γ : ℝ → BlownUp D.Slice} {β : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)} {s : ℤ}
    (h : D.HasLineSign σ γ β s) {c : ℝ →ᵇ D.ZeroTerm} (hc : ∀ t, D.IsPointTerm (γ t) (c t))
    (hψ : ∀ j, β.ψ j ∈ decayingPaths D.Slice) {k : ℕ} {w : Fin k → ExtendedPath D.Slice}
    (hw : ∀ j, w j ∈ decayingPaths D.Slice) {v : Fin k → D.spinc.pairs.jets}
    (hv : ∀ j, D.spinc.pairs.jetValue (v j) = D.pathLp (w j)) (hv0 : ∀ j, D.line c (v j) = 0)
    (hpos : IsPositiveOn β w) : HasKernelSign σ (D.line c) (fun j => D.pathLp (β.ψ j)) v s := by
  obtain ⟨b, hb, h⟩ := h
  obtain rfl : b = c := BoundedContinuousFunction.ext fun t => (hb t).eq (hc t)
  have h1 := h.hasKernelSign (m := β.m) rfl (ψ := fun j => D.pairLp (D.pathLp (β.ψ j)))
    (fun j => ⟨⟨β.ψ j, hψ j⟩, rfl, (pairLp_pathLp (hψ j)).symm⟩) (w := fun j => D.pairJets (v j))
    (u := fun j => ⟨w j, hw j⟩)
    (fun j => (jetValue_pairJets _).trans ((congrArg _ (hv j)).trans (pairLp_pathLp (hw j))))
    (fun j => by rw [evolution_pairJets, hv0, map_zero]) hpos
  have h2 := h1.carried (a := D.pairJets.symm) (b := D.pairLp.symm) (σ' := σ) (L' := D.line b)
    (fun x => by
      rw [← D.pairJets.apply_symm_apply x, evolution_pairJets]
      simp) fun R _ _ => rfl
  simpa using h2

variable (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
  {a b : D.BlownUpClass} {γ : ℝ → BlownUp D.Slice} (hγ : IsTrajectory _ _ _ a b γ)
  {x y : D.Point} (h₀ : TendsToPoint D.frame atBot γ x.1) (h₁ : TendsToPoint D.frame atTop γ y.1)
  {c : ℝ →ᵇ D.ZeroTerm} (hc : ∀ t, D.IsPointTerm (γ t) (c t))

include hD hγ h₀ h₁ hc

/-- Trajectories in moduli spaces of positive dimension are not constant. -/
private theorem not_isConstantModuloGauge {T : Set (ℝ → Tangent D.Slice)} (hT : 0 ∈ T) {n : ℕ}
    (hn : HasDimensionWithin D.isLocalFrameOn D.field D.perturbation T γ (n + 1)) :
    ¬ IsConstantModuloGauge D.isLocalFrameOn D.field γ := fun h => by
  obtain ⟨w, hi, hw, -⟩ := hn.exists_basis D.contMDiff_field D.field_ne_zero D.isTame hγ
    (hD.1 _ x.2) (hD.1 _ y.2) h₀ h₁ hT
  have h1 := gains_decayingPaths D.contMDiff_field D.field_ne_zero D.isTame hγ
    (hD.1 _ x.2) (hD.1 _ y.2) h₀ h₁ (w 0) (hw 0).1 ((hw 0).2.1 ▸ zero_mem _)
  obtain ⟨v, hv, hv0⟩ := exists_jet hD hγ h₀ h₁ hc h1 (hw 0).2.1
  obtain ⟨-, z, hz, rfl⟩ := exists_eq_const hγ h
  obtain rfl : c = .const ℝ (D.pointTerm z) := BoundedContinuousFunction.ext fun t =>
    (hc t).eq (isPointTerm_pointTerm ⟨z, hz.1⟩)
  obtain rfl : v = 0 := (isInvertible_line_point hD (.inl ⟨z, hz.1⟩)).injective
    (hv0.trans (map_zero _).symm)
  have h2 := pairLp_pathLp h1
  rw [← hv, map_zero, map_zero, eq_comm, map_eq_zero_iff _ D.decayingSpaces.value_injective] at h2
  exact hi.ne_zero 0 (congrArg Subtype.val h2)

omit h₀ h₁ hc in
/-- The unknowns of the borders for the counts. -/
private theorem exists_hasUnknowns (d : D.OrientationData)
    (h0 : a ∈ stableClasses _ _ _ ∧ b ∈ unstableClasses _ _ _ → ∀ t, (γ t).radius = 0) :
    ∃ C : (ℝ → BlownUp D.Slice) → Border (ExtendedPath D.Slice) (ExtendedPath D.Slice) → Prop,
      (∀ S, ∀ g ∈ gaugeGroup D.Slice, HasUnknowns D.isLocalFrameOn D.field D.perturbation C S
        fun t => (γ t).gauge (e := D.frame) D.isLocalFrameOn D.field g) ∧
      ∀ β, (∀ j, β.ψ j ∈ weightedPaths D.Slice) → C γ β → (∀ j, β.ψ j ∈ decayingPaths D.Slice) ∧
        (a ∈ stableClasses _ _ _ ∧ b ∈ unstableClasses _ _ _ ∧ β.m = 1 ∧
            (∀ j, IsObstructingVector γ (β.ψ j)) ∨
          ¬(a ∈ stableClasses _ _ _ ∧ b ∈ unstableClasses _ _ _) ∧ β.m = 0) ∧
        ∀ P (t : ℤ), (D.IsRigidSign d a b P t ↔ d.IsSignOf (fun γ β =>
            IsRigidBorder D.isLocalFrameOn D.field D.perturbation γ β ∧ C γ β) a b P
              (borderParity (d.framing a) ^ β.m * t)) ∧
          ∀ σ, D.IsCutSign d a b P t σ ↔ d.IsSignOf (fun γ β =>
            IsPlaneBorder D.isLocalFrameOn D.field D.perturbation σ γ β ∧ C γ β) a b P
              ((-borderParity (d.framing a)) ^ β.m * t) := by
  by_cases hab : a ∈ stableClasses _ _ _ ∧ b ∈ unstableClasses _ _ _
  · refine ⟨IsCompleted, fun S g hg => ?_, fun β hβ ⟨hm, hψ⟩ => ⟨fun j =>
      (hψ j).mem_decayingPaths (hβ j), .inl ⟨hab.1, hab.2, hm, hψ⟩, fun P t => ?_⟩⟩
    · have hγ' := hγ.gauge D.contMDiff_field D.field_ne_zero D.isTame hg
      exact hasUnknowns_obstructing D.contMDiff_field D.field_ne_zero D.isTame hD.1 hγ' (h0 hab)
        hab.1 hab.2 ((hD.2.1 a b _ hγ').1 hab)
    · simp only [IsRigidSign, IsCutSign, if_pos hab, hm, pow_one, implies_true, and_self]
  · refine ⟨fun _ β => β.m = 0, fun S g hg => ?_, fun β hβ hm => ⟨fun j =>
      absurd j.2 (by simp [hm]), .inr ⟨hab, hm⟩, fun P t => ?_⟩⟩
    · have hγ' := hγ.gauge D.contMDiff_field D.field_ne_zero D.isTame hg
      exact hasUnknowns_zero D.contMDiff_field D.field_ne_zero D.isTame hD.1 hγ'
        ((hD.2.1 a b _ hγ').2 hab)
    · simp only [IsRigidSign, IsCutSign, if_neg hab, hm, pow_zero, one_mul, implies_true, and_self]

variable {ρ : D.Limit → D.Limit →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
  {d : D.OrientationData} {μ : D.BlownUpClass → ℤ}
  (hd : GivesSigns (fun s t => ρ (Sum.map (placed hD) id s) (Sum.map (placed hD) id t)) d μ)
  {g : D.turns}
  (hx : x.1 = d.representative a)
  (hy : y.1 = (d.representative b).gauge (e := D.frame) D.isLocalFrameOn D.field
    (fun y => (g.1 y : ℂ)))

include hd hx hy

/-- The sign of a class of trajectories, for a border of one of them. -/
private theorem exists_hasKernelSign
    {B : (ℝ → BlownUp D.Slice) → Border (ExtendedPath D.Slice) (ExtendedPath D.Slice) → Prop}
    {P : Set (ℝ → BlownUp D.Slice)} (hP : γ ∈ P) (hu : ∃! t, d.IsSignOf B a b P t)
    {β : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)} (hβ : B γ β)
    (hf : β.IsFraming (pathOperator D.isLocalFrameOn D.field D.perturbation γ fun _ => 0)
      (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice))
    (hψ : ∀ j, β.ψ j ∈ decayingPaths D.Slice) {k : ℕ} {w : Fin k → ExtendedPath D.Slice}
    (hw : ∀ j, w j ∈ weightedPaths D.Slice ∧
      pathOperator D.isLocalFrameOn D.field D.perturbation γ (fun _ => 0) (w j) = 0)
    (hpos : IsPositiveOn β w) :
    ∃ (v : Fin k → D.spinc.pairs.jets) (s : ℤ),
      (∀ j, w j ∈ decayingPaths D.Slice ∧ D.spinc.pairs.jetValue (v j) = D.pathLp (w j)) ∧
      HasKernelSign (ρ (.inl (placed hD y)) (.inl (placed hD x))) (D.line c)
        (fun j => D.pathLp (β.ψ j)) v s ∧
      ∀ t, d.IsSignOf B a b P t ↔ t = borderParity (d.framing a) ^ β.m * (μ a * μ b * s) := by
  have h1 (j) := gains_decayingPaths D.contMDiff_field D.field_ne_zero D.isTame hγ
    (hD.1 _ x.2) (hD.1 _ y.2) h₀ h₁ _ (hw j).1 ((hw j).2 ▸ zero_mem _)
  choose v hv hv0 using fun j => exists_jet hD hγ h₀ h₁ hc (h1 j) (hw j).2
  obtain ⟨s, hs⟩ := exists_hasLineSign hD hγ h₀ h₁ hψ hf
    (ρ (.inl (placed hD y)) (.inl (placed hD x)))
  have h2 : d.IsSignOf B a b P (borderParity (d.framing a) ^ β.m * (μ a * μ b * s)) :=
    ⟨γ, hP, _, coe_mem_gaugeGroup g, hx ▸ h₀, hy ▸ h₁, β, hβ, ((orientsTrajectory D.isTame d hγ
      (hx ▸ h₀) (coe_mem_gaugeGroup g) (hy ▸ h₁) hf).isTrajectorySign_iff
        (isLeastBorder_of_isPositiveOn D.contMDiff_field D.field_ne_zero D.isTame hD.1 hγ hf hw
          hpos)).2 ((hd hγ h₀ h₁ hx hy hf hs _).2 rfl)⟩
  exact ⟨v, s, fun j => ⟨h1 j, hv j⟩, hs.hasKernelSign hc hψ h1 hv hv0 hpos, fun t =>
    ⟨fun ht => hu.unique ht h2, fun h => h ▸ h2⟩⟩

/-- **The sign of a rigid trajectory** is the sign of its operator, whose kernel is oriented by the
velocity. -/
theorem exists_hasKernelSign_rigid
    (hP : HasDimension D.isLocalFrameOn D.field D.perturbation γ 1 ∧
        ¬(a ∈ stableClasses _ _ _ ∨ b ∈ unstableClasses _ _ _) ∨
      HasReducibleDimension D.isLocalFrameOn D.field D.perturbation γ 1 ∧
        (∀ t, (γ t).radius = 0) ∧ a ∈ stableClasses _ _ _)
    {v : D.spinc.pairs.jets} (hv : D.spinc.pairs.jetValue v = D.pathLp (velocity γ)) :
    ∃ (m : ℕ) (ψ : Fin m → ExtendedPath D.Slice) (s : ℤ),
      (a ∈ stableClasses _ _ _ ∧ b ∈ unstableClasses _ _ _ ∧ m = 1 ∧
          (∀ j, IsObstructingVector γ (ψ j)) ∨
        ¬(a ∈ stableClasses _ _ _ ∧ b ∈ unstableClasses _ _ _) ∧ m = 0) ∧
      HasKernelSign (ρ (.inl (placed hD y)) (.inl (placed hD x))) (D.line c)
        (fun j => D.pathLp (ψ j)) ![v] s ∧
      ∀ t, D.IsRigidSign d a b (unparametrisedOrbit D.isLocalFrameOn D.field γ) t ↔
        t = μ a * μ b * s := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hq := D.isTame
  have hc' : ¬ IsConstantModuloGauge D.isLocalFrameOn D.field γ := by
    obtain ⟨h, -⟩ | ⟨h, -⟩ := hP
    · exact not_isConstantModuloGauge hD hγ h₀ h₁ hc (mem_univ _) h
    · exact not_isConstantModuloGauge hD hγ h₀ h₁ hc (T := boundaryVariations) (fun _ => rfl) h
  obtain ⟨C, hC, hC'⟩ := exists_hasUnknowns hD hγ d fun h => (hP.resolve_left fun h' =>
    h'.2 (.inl h.1)).2.1
  obtain ⟨⟨β, ⟨hf, hn, hpos⟩, hβC⟩, huniq⟩ := existsUnique_isSignOf_isRigidBorder hq hD d hγ hc'
    (hP.imp (fun h => h.1) fun h => ⟨h.1, h.2.1, fun h' =>
      notMem_unstableClasses hu hu0 hq h.2.2 h'.1⟩) (hC univ)
  obtain ⟨hψ, hm, h1⟩ := hC' β hf.1 hβC
  obtain ⟨v', s, hv', hs, h2⟩ := exists_hasKernelSign hD hγ h₀ h₁ hc hd hx hy
    (mem_unparametrisedOrbit_self hu0 γ) huniq ⟨⟨hf, hn, hpos⟩, hβC⟩ hf hψ (w := ![velocity γ])
    (Fin.forall_fin_one.2 ⟨velocity_mem_weightedPaths hu hu0 hq hγ (hD.1 _ x.2) (hD.1 _ y.2) h₀ h₁,
      pathOperator_velocity hu hu0 hq hγ.1 hγ.2.1 hγ.2.2.1⟩) ⟨hn, by
        rw [Matrix.det_unique]
        exact hpos _⟩
  obtain rfl : v' = ![v] := funext (Fin.forall_fin_one.2
    (D.spinc.pairs.injective_jetValue ((hv' 0).2.trans hv.symm)))
  refine ⟨β.m, β.ψ, s, hm, hs, fun t => ?_⟩
  rw [(h1 _ t).1, h2]
  exact mul_right_inj' (pow_ne_zero _ (borderParity_ne_zero _))

/-- **The sign of a trajectory at a zero of a section** is the sign of its operator, whose kernel is
oriented by the derivative of the section. -/
theorem exists_hasKernelSign_cut
    (hP : HasDimension D.isLocalFrameOn D.field D.perturbation γ 2 ∧
        ¬(a ∈ stableClasses _ _ _ ∨ b ∈ unstableClasses _ _ _) ∨
      HasReducibleDimension D.isLocalFrameOn D.field D.perturbation γ 2 ∧
        (∀ t, (γ t).radius = 0) ∧ a ∈ stableClasses _ _ _)
    {p : D.Slice} {σ : BlownUp D.Slice → ℂ}
    (hσ : IsGenericSection D.isLocalFrameOn D.field D.perturbation p σ) (h0 : σ (γ 0) = 0) :
    ∃ (m : ℕ) (ψ : Fin m → ExtendedPath D.Slice) (s : ℤ) (w : Fin 2 → ExtendedPath D.Slice)
      (v : Fin 2 → D.spinc.pairs.jets),
      (a ∈ stableClasses _ _ _ ∧ b ∈ unstableClasses _ _ _ ∧ m = 1 ∧
          (∀ j, IsObstructingVector γ (ψ j)) ∨
        ¬(a ∈ stableClasses _ _ _ ∧ b ∈ unstableClasses _ _ _) ∧ m = 0) ∧
      (∀ j, w j ∈ decayingPaths D.Slice ∧
        pathOperator D.isLocalFrameOn D.field D.perturbation γ (fun _ => 0) (w j) = 0 ∧
        D.spinc.pairs.jetValue (v j) = D.pathLp (w j)) ∧
      0 < (starRingEnd ℂ (sectionDeriv σ γ fun t => toTangent D.frame (γ t) (w 0 t).2) *
        sectionDeriv σ γ fun t => toTangent D.frame (γ t) (w 1 t).2).im ∧
      HasKernelSign (ρ (.inl (placed hD y)) (.inl (placed hD x))) (D.line c)
        (fun j => D.pathLp (ψ j)) v s ∧
      ∀ t, D.IsCutSign d a b (gaugeOrbit D.isLocalFrameOn D.field γ) t σ ↔
        t = (-1) ^ m * (μ a * μ b * s) := by
  have hu0 := D.field_ne_zero
  obtain ⟨C, hC, hC'⟩ := exists_hasUnknowns hD hγ d fun h => (hP.resolve_left fun h' =>
    h'.2 (.inl h.1)).2.1
  obtain ⟨⟨β, hβ, hβC⟩, huniq⟩ := existsUnique_isSignOf_isPlaneBorder D.isTame hD d ⟨σ, hσ⟩ hγ h0
    (hP.imp (fun h => h.1) fun h => ⟨h.1, h.2.1, fun h' =>
      notMem_unstableClasses D.contMDiff_field hu0 D.isTame h.2.2 h'.1⟩) (hC {0})
  obtain ⟨hf, hn, w, hw, hpos, ho⟩ := id hβ
  obtain ⟨hψ, hm, h1⟩ := hC' β hf.1 hβC
  obtain ⟨v, s, hv, hs, h2⟩ := exists_hasKernelSign hD hγ h₀ h₁ hc hd hx hy
    (mem_gaugeOrbit_self hu0 γ) huniq ⟨hβ, hβC⟩ hf hψ hw ⟨hn, hpos⟩
  refine ⟨β.m, β.ψ, s, w, v, hm, fun j => ⟨(hv j).1, (hw j).2, (hv j).2⟩, ho, hs, fun t => ?_⟩
  rw [(h1 _ t).2, h2, neg_pow, mul_comm ((-1) ^ β.m), mul_assoc,
    mul_right_inj' (pow_ne_zero _ (borderParity_ne_zero _))]
  obtain ⟨-, -, hm, -⟩ | ⟨-, hm⟩ := hm <;> rw [hm] <;> omega

end FurtherProofs.MonopoleKnot.SliceDatum
