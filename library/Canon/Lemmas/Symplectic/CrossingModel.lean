/-
Holomorphic strips between the two axes of the plane, for the tests of Floer cohomology.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.DiskSign
import Canon.Lemmas.FloerAnalysis.Orientation.Model.Crossing
import Canon.Lemmas.HeegaardFloer.BigonDisk
import Mathlib.Analysis.Complex.AbsMax

/-!
# Strips between the axes of the plane

The only holomorphic strip between the real and the imaginary axis with both ends at their
crossing is the constant one, and its operator has index zero.

## Main definitions

* `EmbeddedKahler.Models.planeEmb`: `ℂ^1` as `ℂ`; `axis₀` and `axis₁`: its two axes.

## Main results

* `EmbeddedKahler.Models.eqOn_zero_of_boundary_axes`: a function holomorphic in the disk, with
  values on the axes at the circle and zero at `i`, is zero.
* `EmbeddedKahler.Models.eq_zero_of_mem_moduliSpace_crossing`: the only holomorphic strip is the
  constant one.
* `EmbeddedKahler.Models.n_eq_zero_of_isFraming_crossing`: a framing without added unknowns of an
  operator along the constant strip has no equations.
-/

open Set Metric HeegaardFloer FloerAnalysis.Orientation
open scoped Manifold ContDiff

noncomputable section

namespace EmbeddedKahler.Models

/-- `ℂ^1` as `ℂ`. -/
def planeEmb : (Fin 1 → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj 0

/-- The real axis of `ℂ`. -/
def axis₀ : Set ℂ := {z | z.im = 0}

/-- The imaginary axis of `ℂ`. -/
def axis₁ : Set ℂ := {z | z.re = 0}

/-- A function that is holomorphic in the disk and has real values on the circle is real in the
disk. -/
theorem im_eq_zero_of_sphere {f : ℂ → ℂ} (hd : DiffContOnCl ℂ f (ball 0 1))
    (hr : ∀ z ∈ sphere (0 : ℂ) 1, (f z).im = 0) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    (f z).im = 0 := by
  have hb : ∀ c : ℂ, c.re = 0 → (c * f z).re ≤ 0 := fun c hc => by
    have hg : DiffContOnCl ℂ (fun w => Complex.exp (c * f w)) (ball 0 1) :=
      Complex.differentiable_exp.comp_diffContOnCl (hd.const_smul c)
    have h := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hg (C := 1)
      (fun w hw => ?_) (by rwa [closure_ball _ one_ne_zero] : z ∈ closure (ball (0 : ℂ) 1))
    · rwa [Complex.norm_exp, Real.exp_le_one_iff] at h
    · rw [frontier_ball _ one_ne_zero] at hw
      simp [Complex.norm_exp, hr w hw, hc]
  have h1 := hb Complex.I Complex.I_re
  have h2 := hb (-Complex.I) (by simp)
  simp at h1 h2
  linarith

/-- A function holomorphic in the disk with values on the axes at the circle, zero at `i`, is
zero. -/
theorem eqOn_zero_of_boundary_axes {f : ℂ → ℂ} (hd : DiffContOnCl ℂ f (ball 0 1))
    (hr : ∀ z ∈ sphere (0 : ℂ) 1, (f z).re = 0 ∨ (f z).im = 0) (hI : f Complex.I = 0) :
    EqOn f 0 (closedBall 0 1) := by
  have hg : DiffContOnCl ℂ (fun z => f z * f z) (ball 0 1) :=
    ⟨hd.1.mul hd.1, hd.2.mul hd.2⟩
  have him : ∀ z ∈ closedBall (0 : ℂ) 1, (f z * f z).im = 0 := fun z hz =>
    im_eq_zero_of_sphere hg (fun w hw => by
      rcases hr w hw with h | h <;> simp [Complex.mul_im, h]) hz
  have hder : ∀ z ∈ ball (0 : ℂ) 1, deriv (fun z => f z * f z) z = 0 := fun z hz => by
    have hc := (hg.1.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have key : ∀ v : ℂ, (deriv (fun z => f z * f z) z * v).im = 0 := fun v => by
      have h1 : HasDerivAt (fun t : ℝ => (f (z + t • v) * f (z + t • v)).im)
          (deriv (fun z => f z * f z) z * v).im 0 := by
        have h2 := (hc.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq (0 : ℝ)
          (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z) (by simp)
        simpa [mul_comm, Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
      refine h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
      have hn : ∀ᶠ t : ℝ in nhds 0, z + t • v ∈ ball (0 : ℂ) 1 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.eventually_mem
          (isOpen_ball.mem_nhds (by simpa using hz))
      filter_upwards [hn] with t ht
      exact him _ (ball_subset_closedBall ht)
    have h1 := key 1
    have hi := key Complex.I
    simp [Complex.mul_im] at h1 hi
    exact Complex.ext hi h1
  obtain ⟨a, ha⟩ := isOpen_ball.exists_is_const_of_deriv_eq_zero
    (convex_ball (0 : ℂ) 1).isPreconnected hg.1 hder
  have hcl : EqOn (fun z => f z * f z) (fun _ => a) (closedBall 0 1) := by
    rw [← closure_ball (0 : ℂ) one_ne_zero]
    exact EqOn.of_subset_closure ha hg.continuousOn continuousOn_const subset_closure subset_rfl
  intro z hz
  have h0 := (hcl hz).trans (hcl (show Complex.I ∈ closedBall (0 : ℂ) 1 by simp)).symm
  simpa [hI] using h0

/-- The only holomorphic strip between the axes with both ends at the origin is the constant
one, and it is in the class of the constant. -/
theorem eq_zero_of_mem_moduliSpace_crossing {φ : WhitneyClass realAxis imaginaryAxis
      (0 : Fin 1 → ℂ) 0} {U : C(closedBall (0 : ℂ) 1, Fin 1 → ℂ)}
    (hU : U ∈ moduliSpace 𝓘(ℝ, Fin 1 → ℂ) (complexStructurePath (Fin 1 → ℂ)) realAxis imaginaryAxis
      0 0 φ) : U = ContinuousMap.const _ 0 ∧ φ = crossingClass := by
  obtain ⟨-, h, hφ, hhol⟩ := hU
  let w : C(closedBall (0 : ℂ) 1, ℂ) := ⟨fun z => U z 0, by fun_prop⟩
  have hd : DifferentiableOn ℂ (diskExtension w) (ball 0 1) :=
    (PlaneModel.isHolomorphicDisk_planeDisk_iff w).1 (by rwa [PlaneModel.planeDisk_eval U])
  have heq : ∀ z : closedBall (0 : ℂ) 1, diskExtension w z = U z 0 := fun z => by
    unfold diskExtension
    rw [dif_pos z.2]
    rfl
  have hc : ContinuousOn (diskExtension w) (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact w.continuous.congr fun z => (heq z).symm
  have hz := eqOn_zero_of_boundary_axes ⟨hd, by rwa [closure_ball _ one_ne_zero]⟩
    (fun z hz => ?_) ((heq ⟨Complex.I, by simp⟩).trans (congrFun (h.2.1 _ rfl) 0))
  · have hUz : U = ContinuousMap.const _ 0 := by
      ext z k
      rw [Subsingleton.elim k 0, ← heq z]
      exact hz z.2
    refine ⟨hUz, ?_⟩
    subst hUz
    exact hφ.symm
  · have hzb : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    rw [heq ⟨z, hzb⟩]
    rcases le_total 0 z.re with hre | hre
    · exact Or.inr (h.2.2.1 ⟨z, hzb⟩ (by simpa using hz) hre)
    · exact Or.inl (h.2.2.2 ⟨z, hzb⟩ (by simpa using hz) hre)

/-- A translate of the constant strip is constant. -/
theorem eq_const_of_isTranslate_const {v : C(closedBall (0 : ℂ) 1, Fin 1 → ℂ)}
    (h : IsTranslate (ContinuousMap.const _ 0) v) : v = ContinuousMap.const _ 0 := by
  obtain ⟨c, hc, rfl⟩ := h.exists_eq_comp_diskTranslation
  rfl

/-- A framing without added unknowns of an operator along the constant strip at the crossing has
no equations. -/
theorem n_eq_zero_of_isFraming_crossing {r : StripRep 1 (Fin 1 → ℂ)} {b : StripBorder 1}
    (hr : r.IsSmoothlyOver crossingClass)
    (hm : ∀ p ∈ HeegaardFloer.strip, r.map p = (0 : Fin 1 → ℂ))
    (hl : r.IsLinearization (complexStructurePath (Fin 1 → ℂ))) (hbm : b.m = 0)
    (hb : b.IsFraming (r.operator (complexStructurePath (Fin 1 → ℂ))) (stripSections 1)
      (stripTargets 1) (stripForms 1)) : b.n = 0 := by
  have h0 := isFraming_transport (c := 0) isSmoothlyOver_crossingRep hr
    (fun p hp => by rw [hm p hp]; simp [crossingRep])
    (PlaneModel.isAlmostComplexPath_smul_I 1) isLinearization_crossingRep hl isFraming_crossingRep
  have hop : r.operator (complexStructurePath (Fin 1 → ℂ)) 0 = 0 := operator_zero r
  obtain ⟨m, n, ψ, Q, M⟩ := b
  obtain rfl : m = 0 := hbm
  show n = 0
  obtain ⟨-, -, hadd, -, hsol⟩ := hb
  have hQ0 : Q 0 = 0 := by
    have h : Q (0 + 0) = Q 0 + Q 0 :=
      hadd 0 (sectionSubmodule 1).zero_mem 0 (sectionSubmodule 1).zero_mem
    simpa using h
  have hf0 : (0 : ℝ × ℝ → Fin 1 → ℂ) ∈ stripTargets 1 := (targetSubmodule 1).zero_mem
  by_contra hn
  obtain ⟨⟨ξ, q⟩, ⟨hξ, hξe⟩, -⟩ := hsol 0 hf0 (fun _ => 1)
  obtain ⟨x, -, hx⟩ := h0.2.2.2.2 0 hf0 Fin.elim0
  have e1 : r.operator (complexStructurePath (Fin 1 → ℂ)) ξ + ∑ j : Fin 0, q j • ψ j = 0 :=
    congrArg Prod.fst hξe
  have e2 : Q ξ + M.mulVec q = fun _ => 1 := congrArg Prod.snd hξe
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at e1
  have hξ0 : ξ = 0 := by
    have hA := hx (ξ, Fin.elim0) ⟨hξ, Prod.ext
      (show r.operator (complexStructurePath (Fin 1 → ℂ)) ξ + ∑ j : Fin 0, _ = 0 by simp [e1])
      (funext fun i => i.elim0)⟩
    have hB := hx (0, Fin.elim0) ⟨(sectionSubmodule 1).zero_mem, Prod.ext
      (show r.operator (complexStructurePath (Fin 1 → ℂ)) 0 + ∑ j : Fin 0, _ = 0 by simp [hop])
      (funext fun i => i.elim0)⟩
    exact congrArg Prod.fst (hA.trans hB.symm)
  have e3 := congrFun e2 ⟨0, Nat.pos_of_ne_zero hn⟩
  simp [hξ0, hQ0] at e3

end EmbeddedKahler.Models

end
