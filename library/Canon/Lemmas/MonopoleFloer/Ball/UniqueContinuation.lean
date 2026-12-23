/-
Trajectories restrict to balls if the perturbation of the Dirac equation is local.
-/
import Canon.Lemmas.Analysis.DiracUniqueContinuation.Frame
import Canon.Lemmas.MonopoleFloer.Ball.PullBack
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Cylinder
import Canon.Lemmas.SeibergWitten.Generic.UniqueContinuation

/-!
# Unique continuation on the cylinder

The spinor of a trajectory solves a Dirac equation on the cylinder.  If the spinor part of the
perturbation is bounded at each point by the spinor there, the spinor does not vanish on any open
set, so the trajectory restricts to all balls.

## Main result

* `MonopoleFloer.IsTrajectory.mem_pathsOver_of_interior`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold FurtherProofs.MonopoleKnot
open FurtherProofs.InstantonKnot (cylinderFrame isLocalFrameOn_cylinderFrame
  frameDeriv_cylinderFrame_zero frameDeriv_cylinderFrame_succ)
open SeibergWitten

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- A perturbation bounded at each point by the spinor is so on the blow-up. -/
theorem norm_blownPerturbation_le {q : Field Y → Field Y} {C : ℝ}
    (hC : ∀ x, IsSmoothField x → ∀ y, ‖(q x).2 y‖ ≤ C * ‖x.2 y‖) {c : BlownUp Y}
    (hc : IsSmoothField (c.form, c.spinor)) (y : Y) :
    ‖blownPerturbation q c y‖ ≤ C * ‖c.spinor y‖ := by
  have h1 (s : ℝ) : ‖(q (c.form, s • c.spinor)).2 y‖ ≤ C * ‖c.spinor y‖ * ‖s‖ := by
    refine (hC (c.form, s • c.spinor)
      ⟨hc.1, (s • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.2⟩ y).trans_eq ?_
    exact (congrArg (C * ·) (norm_smul s (c.spinor y))).trans (by ring)
  unfold blownPerturbation
  split_ifs with hr
  · rw [norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 hr), mul_comm]
    exact h1 c.radius
  · refine norm_deriv_le_of_lip' ((norm_nonneg _).trans ((h1 1).trans_eq (by simp))) ?_
    have h0 : (q (c.form, (0 : ℝ) • c.spinor)).2 y = 0 := norm_le_zero_iff.1 (by simpa using h1 0)
    refine .of_forall fun s => ?_
    rw [h0, sub_zero, sub_zero]
    exact h1 s

/-- The symbol of the Dirac operator of the cylinder. -/
private def cylinderClifford : Fin 4 → ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  Fin.cons (-.id ℝ ℍ[ℝ]) fun i => ContinuousLinearMap.mul ℝ ℍ[ℝ] (imQ (Pi.single i 1))

/-- It multiplies all norms by one positive number. -/
private theorem exists_norm_sum_cylinderClifford {ξ : Fin 4 → ℝ} (hξ : ξ ≠ 0) :
    ∃ r > 0, ∀ v, ‖∑ i, ξ i • cylinderClifford i v‖ = r * ‖v‖ := by
  have h (v : ℍ[ℝ]) : ∑ i, ξ i • cylinderClifford i v =
      (imQ (fun i => ξ i.succ) - (ξ 0 : ℍ[ℝ])) * v := by
    rw [Fin.sum_univ_succ, sub_mul, sub_eq_neg_add]
    refine congrArg₂ (· + ·) ?_ (sum_clifford_single_smul (fun i => ξ i.succ) v)
    exact (smul_neg _ _).trans (congrArg Neg.neg (Quaternion.coe_mul_eq_smul _ _).symm)
  refine ⟨‖imQ (fun i => ξ i.succ) - (ξ 0 : ℍ[ℝ])‖, norm_pos_iff.2 fun h0 => hξ ?_,
    fun v => by rw [h, norm_mul]⟩
  have h1 : 0 - ξ 0 = 0 := congrArg QuaternionAlgebra.re h0
  have h2 : ξ 1 - 0 = 0 := congrArg QuaternionAlgebra.imI h0
  have h3 : ξ 2 - 0 = 0 := congrArg QuaternionAlgebra.imJ h0
  have h4 : ξ 3 - 0 = 0 := congrArg QuaternionAlgebra.imK h0
  funext i
  fin_cases i
  exacts [by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4]

variable [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [PreconnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)

include hu hu0 hq

/-- **Trajectories restrict to all balls** if the spinor part of the perturbation is bounded at each
point by the spinor there. -/
theorem IsTrajectory.mem_pathsOver_of_interior {C : ℝ}
    (hC : ∀ x, IsSmoothField x → ∀ y, ‖(q x).2 y‖ ≤ C * ‖x.2 y‖) {a b : CriticalClass he u q}
    {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q a b γ) {X : Type*} {j : X → ℝ × Y}
    (hj : (interior (range j)).Nonempty) : γ ∈ pathsOver j := by
  by_contra! hcon
  obtain ⟨p₀, hp₀⟩ := hj
  have h0 : ∀ᶠ p in 𝓝 p₀, (γ p.1).spinor p.2 = 0 := by
    filter_upwards [mem_interior_iff_mem_nhds.1 hp₀] with _ ⟨x, hx⟩
    by_contra h
    exact hcon ⟨x, hx ▸ h⟩
  have hn := contMDiff_direction he u hu hu0
  have hz : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => (γ p.1).spinor p.2 := hγ.1.1.2
  have ha (i : Fin 3) : Continuous fun p : ℝ × Y => (γ p.1).form p.2 i :=
    (continuous_apply i).comp hγ.1.1.1.continuous
  have hr := (contDiff_rate_family hu hu0 hq (c := γ) hγ.1.1 hγ.1.2).continuous
  have hN : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQ (direction he u y) := imQCLM.contMDiff.comp hn
  set K : ℝ × Y → ℝ := fun p => ∑ i, ‖imQ (Pi.single i (1 : ℝ))‖ * (‖spinCoeff he i p.2‖ +
    (‖frameDeriv e i (fun y => imQ (direction he u y)) p.2‖ + |(γ p.1).form p.2 i|) *
      ‖imQ (direction he u p.2)‖)
  have hK : Continuous K := continuous_finsetSum _ fun i _ => continuous_const.mul
    (((contMDiff_spinCoeff (he := he) i).continuous.comp continuous_snd).norm.add
      ((((contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i)
        hN).continuous.comp continuous_snd).norm.add (ha i).abs).mul
          (hN.continuous.comp continuous_snd).norm))
  have h1 := DiracUniqueContinuation.eq_zero_of_norm_frameDeriv_le (isLocalFrameOn_cylinderFrame he)
    (fun ξ hξ => exists_norm_sum_cylinderClifford hξ) hz
    (f := fun p => K p + (C + |rate he u q (γ p.1)|))
    (hK.add (continuous_const.add (hr.comp continuous_fst).abs)) (fun p => ?_) h0
  · exact spinor_ne_zero (hγ.2.1 0) (funext fun y => h1 (0, y))
  obtain ⟨t, y⟩ := p
  set ψ := (γ t).spinor
  set d := deriv (fun s => (γ s).spinor y) t
  -- the derivative in time is moved into the Dirac operator of the slice
  obtain ⟨w, hw⟩ : ∃ w : Fin 3 → ℍ[ℝ], ∑ i, imQ (Pi.single i 1) * w i = -d := by
    have h : imQ (Pi.single 0 1) ≠ 0 := fun h =>
      one_ne_zero (α := ℝ) (congrArg QuaternionAlgebra.imI h)
    refine ⟨Pi.single 0 ((imQ (Pi.single 0 1))⁻¹ * -d), ?_⟩
    rw [Finset.sum_eq_single 0 (fun i _ hi => by simp [hi]) (by simp), Pi.single_eq_same,
      mul_inv_cancel_left₀ h]
  have h2 := (hγ.2.2.1 t : _ = -blownGradient he u q (γ t))
  have h3 : d = -(spinorGradient he u q (γ t) y - rate he u q (γ t) • ψ y) :=
    congrFun (congrArg (fun v => v.2.2) h2) y
  have h4 : dirac he u y ((γ t).form y) (ψ y) (fun i => frameDeriv e i ψ y + w i) =
      dirac he u y ((γ t).form y) (ψ y) (fun i => frameDeriv e i ψ y) - d := by
    rw [sub_eq_add_neg, ← hw]
    simp only [dirac, spinorDeriv, SeibergWitten.clifford, ← Finset.sum_add_distrib, ← mul_add]
    congr! 2
    abel
  have h5 : dirac he u y ((γ t).form y) (ψ y) (fun i => frameDeriv e i ψ y) - d =
      blownPerturbation q (γ t) y - rate he u q (γ t) • ψ y := by
    rw [h3, spinorGradient, diracOperator]
    abel
  have h6 := norm_sum_clifford_le_add_dirac (u := u) he y ((γ t).form y) (ψ y)
    fun i => frameDeriv e i ψ y + w i
  rw [h4, h5] at h6
  have hz' := hz.mdifferentiable (by simp) (t, y)
  have h7 : ∑ i, cylinderClifford i (frameDeriv (cylinderFrame e) i
      (fun p : ℝ × Y => (γ p.1).spinor p.2) (t, y)) =
        ∑ i, imQ (Pi.single i 1) * (frameDeriv e i ψ y + w i) := by
    simp only [mul_add, Finset.sum_add_distrib, hw]
    rw [Fin.sum_univ_succ, frameDeriv_cylinderFrame_zero hz', add_comm]
    simp only [frameDeriv_cylinderFrame_succ hz']
    rfl
  rw [h7, add_mul]
  refine h6.trans (add_le_add_right ((norm_sub_le _ _).trans ?_) _)
  rw [norm_smul, Real.norm_eq_abs, add_mul]
  exact add_le_add_left (norm_blownPerturbation_le hC (hγ.2.1 t).1 y) _

end MonopoleFloer
