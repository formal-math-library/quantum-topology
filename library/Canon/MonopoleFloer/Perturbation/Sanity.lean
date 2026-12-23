/-
Tests for tame perturbations of the Chern-Simons-Dirac functional.
-/
import Canon.MonopoleFloer.Perturbation
import Canon.Lemmas.SeibergWitten.ChernSimonsDirac
import Canon.Lemmas.Manifold.FrameStokes
import Canon.Lemmas.Manifold.TorusCoefficients
import Canon.Lemmas.MonopoleFloer.SpinorScaling
import Canon.Lemmas.MonopoleFloer.TameCosine
import Canon.Lemmas.SeibergWitten.GaugeOrthogonality
import Canon.Lemmas.SeibergWitten.GaugeRotationField
import Canon.Lemmas.SeibergWitten.Spinor
import Canon.Lemmas.SeibergWitten.TorusGaugeGroup
import Canon.Lemmas.SeibergWitten.TorusLinearization
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Tests for tame perturbations

The scalar product is the one in which `MonopoleFloer.gradient` is the gradient of the
Chern-Simons-Dirac functional; it is invariant under the gauge group, and that gradient is
orthogonal to the orbits.  The zero perturbation is tame, and so is the perturbation of every exact
two-form, the constant gradient `∗dα`; on the flat torus it is not zero.  The gradient of the cosine
of the pairing with an exact two-form is tame too and is not affine.  So is every multiple of the
spinor, the gradient of a multiple of its squared norm, which has a derivative and is not bounded.
A harmonic constant gradient, a spinor term of cubic growth, a constant spinor and a constant form
that is not smooth are not tame, and a tame perturbation commutes with the gauge group and has a
continuous potential.  The norms on the cylinder have their values on constant paths, the dual norm
is positive on the constant spinor, and a map with a jump does not extend continuously.
-/

noncomputable section

namespace MonopoleFloer

open scoped Manifold ContDiff Quaternion RealInnerProductSpace ComplexConjugate Real
open Set Manifold MeasureTheory

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

section Functional

variable (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (y : Y) → TangentSpace (𝓡 3) y)

/-- The derivatives along the frame fields commute with continuous linear maps of the values. -/
private theorem frameDeriv_clm_comp {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x)
    (i : Fin 3) (L : V →L[ℝ] W) {f : Y → V} {y : Y}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) f y) :
    frameDeriv e i (fun z => L (f z)) y = L (frameDeriv e i f y) := by
  have h := (L.hasMFDerivAt (x := f y)).comp y hf.hasMFDerivAt
  have h2 := DFunLike.congr_fun h.mfderiv (e i y)
  first
    | exact h2
    | simpa [frameDeriv] using h2

set_option maxHeartbeats 1000000 in
/-- The Seiberg-Witten equations at `(2 Φ, a)` are the negative of the gradient at `(a, Φ)`, with
its spinor part doubled. -/
theorem seibergWittenAt_two_smul (x : Field Y) (y : Y)
    (ha : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) x.1 y)
    (hψ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) x.2 y) :
    SeibergWitten.seibergWittenAt he u 0 y
        (((2 : ℝ) • x.2 y, x.1 y),
          fun i => frameDeriv e i (fun z => ((2 : ℝ) • x.2 z, x.1 z)) y) =
      (-((2 : ℝ) • (gradient he u 0 x).2 y), -(gradient he u 0 x).1 y) := by
  have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ))
      (fun z => ((2 : ℝ) • x.2 z, x.1 z)) y :=
    MDifferentiableAt.prodMk_space (hψ.const_smul 2) ha
  have h1 : ∀ i, (frameDeriv e i (fun z => ((2 : ℝ) • x.2 z, x.1 z)) y).1 =
      (2 : ℝ) • frameDeriv e i x.2 y := fun i =>
    (frameDeriv_clm_comp e i (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)) hd).symm.trans
      (frameDeriv_clm_comp e i ((2 : ℝ) • ContinuousLinearMap.id ℝ ℍ[ℝ]) hψ)
  have h2 : ∀ i, (frameDeriv e i (fun z => ((2 : ℝ) • x.2 z, x.1 z)) y).2 =
      fun j => frameDeriv e i (fun z => x.1 z j) y := fun i => by
    funext j
    exact (frameDeriv_clm_comp e i ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 3 => ℝ) j).comp (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))) hd).symm
  have hc : ∀ (c : ℝ) (ψ : ℍ[ℝ]), c • (2 : ℝ) • ψ = (2 : ℝ) • c • ψ :=
    fun c ψ => smul_comm c (2 : ℝ) ψ
  -- products with quaternions that are given by their components
  have hl : ∀ p ψ : ℍ[ℝ], p * ((2 : ℝ) • ψ) = (2 : ℝ) • (p * ψ) :=
    fun p ψ => mul_smul_comm (2 : ℝ) p ψ
  have hr : ∀ ψ p : ℍ[ℝ], ((2 : ℝ) • ψ) * p = (2 : ℝ) • (ψ * p) :=
    fun ψ p => smul_mul_assoc (2 : ℝ) ψ p
  have hl' := fun (a b c d : ℝ) (ψ : ℍ[ℝ]) => hl ⟨a, b, c, d⟩ ψ
  have hr' := fun (a b c d : ℝ) (ψ : ℍ[ℝ]) => hr ψ ⟨a, b, c, d⟩
  -- the Dirac operator is homogeneous in the spinor
  have hD : SeibergWitten.dirac he u y (x.1 y) ((2 : ℝ) • x.2 y)
      (fun i => (2 : ℝ) • frameDeriv e i x.2 y) =
      (2 : ℝ) • SeibergWitten.dirac he u y (x.1 y) (x.2 y) (fun i => frameDeriv e i x.2 y) := by
    first
      | (simp only [SeibergWitten.dirac, SeibergWitten.spinorDeriv, SeibergWitten.spinorSMul,
          SeibergWitten.clifford, hl, hr, hc, ← smul_add, ← smul_sub, ← smul_neg,
          ← Finset.smul_sum]; done)
      | (delta SeibergWitten.dirac SeibergWitten.spinorDeriv SeibergWitten.spinorSMul
           SeibergWitten.clifford SeibergWitten.imQ
         first
           | (simp only [hl', hr', hl, hr, hc, ← smul_add, ← smul_sub, ← smul_neg,
               ← Finset.smul_sum]; done)
           | (simp only [hl', hr', mul_smul_comm, smul_mul_assoc, hc, ← smul_add, ← smul_sub,
               ← smul_neg, ← Finset.smul_sum]; done)
           | (set_option backward.isDefEq.respectTransparency false in
               ext <;> simp [Fin.sum_univ_three, -mul_eq_mul_left_iff,
                 -mul_eq_mul_right_iff] <;> ring1))
      | (delta SeibergWitten.dirac SeibergWitten.spinorDeriv SeibergWitten.spinorSMul
           SeibergWitten.clifford
         ext <;> simp [Fin.sum_univ_three, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring1)
  -- Clifford multiplication is homogeneous in the spinor
  have hcl : ∀ k : Fin 3, SeibergWitten.clifford (Pi.single k 1) ((2 : ℝ) • x.2 y) =
      (2 : ℝ) • SeibergWitten.clifford (Pi.single k 1) (x.2 y) := by
    intro k
    first
      | exact hl _ (x.2 y)
      | exact hl ⟨0, (Pi.single k 1 : Fin 3 → ℝ) 0, (Pi.single k 1 : Fin 3 → ℝ) 1,
          (Pi.single k 1 : Fin 3 → ℝ) 2⟩ (x.2 y)
      | (delta SeibergWitten.clifford SeibergWitten.imQ
         first
           | exact hl _ (x.2 y)
           | (simp only [hl', hl, hc, ← smul_add, ← Finset.smul_sum]; done))
  -- the hermitian product is homogeneous in both spinors
  have hs : ∀ φ ψ : ℍ[ℝ], (SeibergWitten.spinorInner (SeibergWitten.direction he u y)
      ((2 : ℝ) • φ) ((2 : ℝ) • ψ)).im =
      4 * (SeibergWitten.spinorInner (SeibergWitten.direction he u y) φ ψ).im := by
    intro φ ψ
    first
      | (simp only [SeibergWitten.spinorInner, SeibergWitten.spinorSMul, SeibergWitten.clifford,
          hl, hr, inner_neg_left, inner_neg_right, real_inner_smul_left, real_inner_smul_right]
         ring1)
      | (delta SeibergWitten.spinorInner SeibergWitten.spinorSMul SeibergWitten.clifford
           SeibergWitten.imQ
         first
           | (simp only [hl', hr', hl, hr, inner_add_left, inner_add_right, inner_neg_left,
               inner_neg_right, real_inner_smul_left, real_inner_smul_right]
              ring1)
           | (simp [Fin.sum_univ_three, Quaternion.inner_def, -mul_eq_mul_left_iff,
               -mul_eq_mul_right_iff] <;> ring1)
           | (set_option backward.isDefEq.respectTransparency false in
               simp [Fin.sum_univ_three, Quaternion.inner_def, -mul_eq_mul_left_iff,
                 -mul_eq_mul_right_iff] <;> ring1))
      | (delta SeibergWitten.spinorInner SeibergWitten.spinorSMul SeibergWitten.clifford
         simp [Fin.sum_univ_three, Quaternion.inner_def, -mul_eq_mul_left_iff,
           -mul_eq_mul_right_iff] <;> ring1)
  -- the quadratic map is homogeneous of degree two
  have hq : ∀ k : Fin 3, (SeibergWitten.spinorInner (SeibergWitten.direction he u y)
      (SeibergWitten.clifford (Pi.single k 1) ((2 : ℝ) • x.2 y)) ((2 : ℝ) • x.2 y)).im =
      4 * (SeibergWitten.spinorInner (SeibergWitten.direction he u y)
        (SeibergWitten.clifford (Pi.single k 1) (x.2 y)) (x.2 y)).im := by
    intro k
    rw [hcl k]
    exact hs _ _
  refine Prod.ext ?_ (funext fun k => ?_)
  · simp only [SeibergWitten.seibergWittenAt, gradient, h1, h2, hD]
    first
      | (simp [diracOperator]; done)
      | (ext <;> simp [diracOperator] <;> ring1)
      | (delta MonopoleFloer.diracOperator SeibergWitten.dirac SeibergWitten.spinorDeriv
           SeibergWitten.spinorSMul SeibergWitten.clifford SeibergWitten.imQ
         ext <;> simp [Fin.sum_univ_three, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring1)
  · simp only [SeibergWitten.seibergWittenAt, gradient, h1, h2]
    have hk := hq k
    first
      | (simp [starCurvature, SeibergWitten.quadratic]; linarith)
      | (simp [starCurvature, SeibergWitten.quadratic, hk]; done)
      | (simp [starCurvature, SeibergWitten.quadratic, hk]; ring1)

/-- A field of unit vectors is orthogonal to its derivatives along the frame fields. -/
private theorem unit_mul_frameDeriv (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x)
    {n : Y → Fin 3 → ℝ} {y : Y} (hn : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) n y)
    (h1 : ∀ z, n z 0 ^ 2 + n z 1 ^ 2 + n z 2 ^ 2 = 1) (i : Fin 3) :
    n y 0 * (frameDeriv e i n y) 0 + n y 1 * (frameDeriv e i n y) 1 +
      n y 2 * (frameDeriv e i n y) 2 = 0 := by
  have chain : ∀ {Q : (Fin 3 → ℝ) → ℝ} {L : (Fin 3 → ℝ) →L[ℝ] ℝ}, HasFDerivAt Q L (n y) →
      frameDeriv e i (fun z => Q (n z)) y = L (frameDeriv e i n y) := by
    intro Q L hQ
    have h := hQ.hasMFDerivAt.comp y hn.hasMFDerivAt
    have h2 := DFunLike.congr_fun h.mfderiv (e i y)
    first
      | exact h2
      | simpa [frameDeriv] using h2
  have hp : ∀ k : Fin 3, HasFDerivAt (fun v : Fin 3 → ℝ => v k)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k) (n y) := fun k => by
    first
      | exact hasFDerivAt_apply k (n y)
      | exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).hasFDerivAt
  have hq := (((hp 0).mul (hp 0)).add ((hp 1).mul (hp 1))).add ((hp 2).mul (hp 2))
  have h3' := chain hq
  have h3 : frameDeriv e i (fun z => n z 0 * n z 0 + n z 1 * n z 1 + n z 2 * n z 2) y = _ := h3'
  have hf : (fun z => n z 0 * n z 0 + n z 1 * n z 1 + n z 2 * n z 2) = fun _ => (1 : ℝ) :=
    funext fun z => by linarith [h1 z]
  rw [hf] at h3
  have h4' := chain (hasFDerivAt_const (1 : ℝ) (n y))
  have h4 : frameDeriv e i (fun _ : Y => (1 : ℝ)) y = _ := h4'
  have h5 := h3.symm.trans h4
  first
    | (simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.proj_apply, ContinuousLinearMap.zero_apply, smul_eq_mul] at h5
       linarith)
    | (have h6 : (n y 0 * (frameDeriv e i n y) 0 + n y 0 * (frameDeriv e i n y) 0) +
          (n y 1 * (frameDeriv e i n y) 1 + n y 1 * (frameDeriv e i n y) 1) +
          (n y 2 * (frameDeriv e i n y) 2 + n y 2 * (frameDeriv e i n y) 2) = 0 := h5
       linarith)
    | (simp at h5
       linarith)

/-- The gradient is the gradient of the Chern-Simons-Dirac functional, which is written through the
density of the library at `(2 Φ, a)`. -/
theorem hasDerivAt_chernSimonsDirac [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y]
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y)))
    (hu0 : ∀ y, u y ≠ 0) {x h : Field Y} (hx : IsSmoothField x) (hh : IsSmoothField h) :
    HasDerivAt (fun s : ℝ => -(1 / 8 : ℝ) * ∫ y, SeibergWitten.chernSimonsDiracDensity he u 0 y
        ((((2 : ℝ) • x.2 y, x.1 y),
            fun i => frameDeriv e i (fun z => ((2 : ℝ) • x.2 z, x.1 z)) y) +
          s • (((2 : ℝ) • h.2 y, h.1 y),
            fun i => frameDeriv e i (fun z => ((2 : ℝ) • h.2 z, h.1 z)) y)) ∂frameVolume e)
      (∫ y, ⟪(gradient he u 0 x).2 y, h.2 y⟫ +
        (1 / 4) * ∑ k, (gradient he u 0 x).1 y k * h.1 y k ∂frameVolume e) 0 := by
  have hdir := SeibergWitten.contMDiff_direction he u hu hu0
  have hpair : ∀ {z : Field Y}, IsSmoothField z → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) 1
      (fun y => ((2 : ℝ) • z.2 y, z.1 y)) := fun {z} hz =>
    ((((2 : ℝ) • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hz.2).prodMk_space hz.1).of_le
      (by simp)
  have hsw := fun y => seibergWittenAt_two_smul he u x y
    (hx.1.mdifferentiableAt (by simp)) (hx.2.mdifferentiableAt (by simp))
  have hsq := fun y => SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 y)
  have hort := fun (i : Fin 3) (y : Y) =>
    unit_mul_frameDeriv e (hdir.mdifferentiableAt (x := y) (by simp)) hsq i
  -- the library differentiates half the integral of the density
  have hhalf : ∀ {f : ℝ → ℝ} {f' : ℝ}, HasDerivAt (fun s => 1 / 2 * f s) f' 0 →
      HasDerivAt (fun s => -(1 / 8 : ℝ) * f s) (-(1 / 4 : ℝ) * f') 0 := by
    intro f f' hf
    have h1 := hf.const_mul (-(1 / 4 : ℝ))
    have h2 : (fun s => -(1 / 4 : ℝ) * (1 / 2 * f s)) = fun s => -(1 / 8 : ℝ) * f s :=
      funext fun s => by ring
    rw [← h2]
    exact h1
  refine (hhalf (SeibergWitten.hasDerivAt_integral_chernSimonsDiracDensity (η := 0) he
    (hdir.of_le (by simp)) ?_ ?_ (hpair hx) (hpair hh))).congr_deriv ?_
  · first
      | exact hsq
      | exact hu0
      | (intro i y
         have h := hort i y
         simp only [dotProduct, Fin.sum_univ_three]
         linarith)
      | (intro i y
         have h := hort i y
         linarith)
      | (intro i y
         have h := hort i y
         have hcomp : ∀ j : Fin 3, frameDeriv e i (fun z => SeibergWitten.direction he u z j) y =
             (frameDeriv e i (SeibergWitten.direction he u) y) j := fun j =>
           frameDeriv_clm_comp e i (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j)
             (hdir.mdifferentiableAt (x := y) (by simp))
         simp only [dotProduct, Fin.sum_univ_three, hcomp]
         linarith)
      | (intro y i
         have h := hort i y
         simp only [dotProduct, Fin.sum_univ_three]
         linarith)
      | (intro y i
         have h := hort i y
         linarith)
      | (intro y i
         have h := hort i y
         have hcomp : ∀ j : Fin 3, frameDeriv e i (fun z => SeibergWitten.direction he u z j) y =
             (frameDeriv e i (SeibergWitten.direction he u) y) j := fun j =>
           frameDeriv_clm_comp e i (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j)
             (hdir.mdifferentiableAt (x := y) (by simp))
         simp only [dotProduct, Fin.sum_univ_three, hcomp]
         linarith)
      | (intro y
         have h := hsq y
         simp only [dotProduct, Fin.sum_univ_three]
         linarith)
      | exact continuous_const
      | exact contMDiff_const
      | (intros; simp; done)
  first
  | · first
        | exact hsq
        | exact hu0
        | exact continuous_const
        | exact contMDiff_const
        | exact fun _ => contMDiff_const
        | (intro i y
           have hi := hort i y
           first
             | (simp only [dotProduct, Fin.sum_univ_three]
                linarith)
             | linarith
             | (have hcomp : ∀ j : Fin 3,
                    frameDeriv e i (fun z => SeibergWitten.direction he u z j) y =
                      (frameDeriv e i (SeibergWitten.direction he u) y) j := fun j =>
                  frameDeriv_clm_comp e i
                    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j)
                    (hdir.mdifferentiableAt (x := y) (by simp))
                simp only [dotProduct, Fin.sum_univ_three, hcomp]
                linarith))
        | (intro y i
           have hi := hort i y
           first
             | (simp only [dotProduct, Fin.sum_univ_three]
                linarith)
             | linarith
             | (have hcomp : ∀ j : Fin 3,
                    frameDeriv e i (fun z => SeibergWitten.direction he u z j) y =
                      (frameDeriv e i (SeibergWitten.direction he u) y) j := fun j =>
                  frameDeriv_clm_comp e i
                    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j)
                    (hdir.mdifferentiableAt (x := y) (by simp))
                simp only [dotProduct, Fin.sum_univ_three, hcomp]
                linarith))
        | (intros; simp; done)
    · have hin : ∀ a b : ℍ[ℝ], ⟪-((2 : ℝ) • a), (2 : ℝ) • b⟫ = -(4 * ⟪a, b⟫) := by
        intro a b
        have h1 : ⟪-((2 : ℝ) • a), (2 : ℝ) • b⟫ = -⟪(2 : ℝ) • a, (2 : ℝ) • b⟫ :=
          inner_neg_left _ _
        have h2 : ⟪(2 : ℝ) • a, (2 : ℝ) • b⟫ = 2 * ⟪a, (2 : ℝ) • b⟫ :=
          real_inner_smul_left _ _ _
        have h3 : ⟪a, (2 : ℝ) • b⟫ = 2 * ⟪a, b⟫ := real_inner_smul_right _ _ _
        linarith
      have hpt : ∀ (y : Y) (w : ℍ[ℝ] × (Fin 3 → ℝ)),
          w = (-((2 : ℝ) • (gradient he u 0 x).2 y), -(gradient he u 0 x).1 y) →
          -(1 / 4 : ℝ) * (⟪w.1, (2 : ℝ) • h.2 y⟫ + ∑ k, w.2 k * h.1 y k) =
            ⟪(gradient he u 0 x).2 y, h.2 y⟫ +
              (1 / 4) * ∑ k, (gradient he u 0 x).1 y k * h.1 y k := by
        rintro y _ rfl
        have h1 := hin ((gradient he u 0 x).2 y) (h.2 y)
        simp only [Fin.sum_univ_three, Pi.neg_apply]
        linarith
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      have hq := hpt y _ ((hsw y).trans (by simp))
      first
        | exact hq
        | (beta_reduce
           rw [hsw y]
           simp [SeibergWitten.configurationPairing, Fin.sum_univ_three, Quaternion.inner_def]
           ring)
  |
  · first
      | exact continuous_zero
      | exact continuous_const
      | exact contMDiff_const
      | exact fun _ => (continuous_const : Continuous fun _ : Y => (0 : ℝ))
      | exact fun _ _ => (continuous_const : Continuous fun _ : Y => (0 : ℝ))
      | exact fun _ => (contMDiff_const : ContMDiff (𝓡 3) 𝓘(ℝ) _ fun _ : Y => (0 : ℝ))
      | exact fun _ _ => (contMDiff_const : ContMDiff (𝓡 3) 𝓘(ℝ) _ fun _ : Y => (0 : ℝ))
      | exact fun _ => integrable_zero _ _ _
      | exact fun _ _ => integrable_zero _ _ _
      | (intros; simp; done)
  simp only [hsw, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hcomm := real_inner_comm ((gradient he u 0 x).2 y) (h.2 y)
  first
    | (simp only [inner_neg_left, inner_neg_right, real_inner_smul_left, real_inner_smul_right,
        hcomm, Pi.neg_apply, Fin.sum_univ_three]
       ring1)
    | (simp [Quaternion.inner_def, Fin.sum_univ_three, dotProduct, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff] <;> ring1)
    | (delta SeibergWitten.configurationPairing
       simp [Quaternion.inner_def, Fin.sum_univ_three, dotProduct, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff] <;> ring1)

end Functional

section Zero

variable [MeasurableSpace Y] [BorelSpace Y]

/-- The zero field has norm zero in every order. -/
theorem fieldNorm_zero (k : ℕ) : fieldNorm e k 0 = 0 := by
  have hs : (0 : Field Y).2 = fun _ => (0 : ℍ[ℝ]) := rfl
  have hf : ∀ i, (fun p : Y => (0 : Field Y).1 p i) = fun _ => (0 : ℝ) := fun _ => rfl
  have h0 : ∀ l y, derivNormSq e l (0 : Y → ℍ[ℝ]) y = 0 := derivNormSq_const_zero
  have h1 : ∀ l y, derivNormSq e l (fun _ : Y => (0 : ℝ)) y = 0 := derivNormSq_const_zero
  simp [fieldNorm, h0, h1]

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] in
/-- The time derivatives of the zero path vanish. -/
theorem timeDeriv_zero (j : ℕ) (t : ℝ) : timeDeriv j (0 : ℝ → Field Y) t = 0 := by
  refine Prod.ext (funext fun y => ?_) (funext fun y => ?_) <;>
  · cases j with
    | zero => simp [timeDeriv]
    | succ j => simp [timeDeriv]

/-- The zero path has norm zero in every order. -/
theorem pathNormNat_zero (k : ℕ) : pathNormNat e k (0 : ℝ → Field Y) = 0 := by
  simp [pathNormNat, timeDeriv_zero, fieldNorm_zero]

/-- The norms of paths are not negative. -/
theorem pathNormNat_nonneg (k : ℕ) (z : ℝ → Field Y) : 0 ≤ pathNormNat e k z :=
  Real.sqrt_nonneg _

/-- The dual norm of a path is not negative. -/
theorem dualPathNorm_nonneg (k : ℕ) (z : ℝ → Field Y) : 0 ≤ dualPathNorm e k z := by
  refine Real.sSup_nonneg' ⟨_, ⟨0, ⟨contMDiff_const, contMDiff_const⟩, by simp [tsupport],
    by simp [pathNormNat_zero], rfl⟩, ?_⟩
  simp [pathPairing, fieldInner]

/-- The zero path has dual norm zero. -/
theorem dualPathNorm_zero (k : ℕ) : dualPathNorm e k (0 : ℝ → Field Y) = 0 := by
  refine le_antisymm (Real.sSup_le ?_ le_rfl) (dualPathNorm_nonneg k 0)
  rintro r ⟨w, -, -, -, rfl⟩
  simp [pathPairing, fieldInner]

end Zero

section Constant

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] in
/-- The derivatives of a constant map of fields vanish. -/
theorem fieldDerivative_const (b : Field Y) {m : ℕ} (hs : Fin (m + 1) → Field Y) (x : Field Y) :
    fieldDerivative (fun _ => b) hs x = 0 := by
  induction m generalizing x with
  | zero =>
    refine Prod.ext (funext fun y => ?_) (funext fun y => ?_) <;> simp [fieldDerivative]
  | succ m ih =>
    have h : ∀ s : ℝ, fieldDerivative (fun _ => b) (Fin.tail hs) (x + s • hs 0) = 0 :=
      fun s => ih _ _
    refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
    · show deriv (fun s : ℝ => (fieldDerivative (fun _ => b) (Fin.tail hs) (x + s • hs 0)).1 y) 0
        = 0
      simp [h]
    · show deriv (fun s : ℝ => (fieldDerivative (fun _ => b) (Fin.tail hs) (x + s • hs 0)).2 y) 0
        = 0
      simp [h]

variable [MeasurableSpace Y] [BorelSpace Y]

/-- A constant map extends continuously with all its derivatives, for any norms. -/
theorem extendsContinuously_const (b : Field Y) (k : ℕ) {m : ℕ}
    (σ : Fin m → (ℝ → Field Y) → ℝ) (hσ : ∀ i h, 0 ≤ σ i h) (l : (ℝ → Field Y) → ℝ)
    (hl : l 0 = 0) : ExtendsContinuously e (fun _ => b) k σ l := by
  have hC : ∀ z z' : ℝ → Field Y, ∀ hs : Fin m → ℝ → Field Y,
      slicewiseDerivative (fun _ => b) hs z = slicewiseDerivative (fun _ => b) hs z' := by
    intro z z' hs
    funext t
    cases m with
    | zero => rfl
    | succ m => simp [slicewiseDerivative, fieldDerivative_const]
  refine ⟨fun z _ => ?_, fun z _ _ ε hε => Filter.Eventually.of_forall fun p hs _ => ?_⟩
  · cases m with
    | zero =>
      refine ⟨l fun _ => b, fun hs _ => ?_⟩
      rw [show slicewiseDerivative (fun _ => b) hs z = fun _ => b from rfl]
      simp
    | succ m =>
      refine ⟨0, fun hs _ => ?_⟩
      rw [show slicewiseDerivative (fun _ => b) hs z = 0 from
        funext fun t => fieldDerivative_const b _ _, hl, zero_mul]
  · rw [hC (z p.1) (z p.2), sub_self, hl]
    exact mul_nonneg hε.le (Finset.prod_nonneg fun i _ => hσ i _)

variable (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x)

/-- A constant one-form orthogonal to the logarithmic derivatives of gauge transformations is a
tame perturbation. -/
theorem isTame_const [T2Space Y] [CompactSpace Y] (b : Y → Fin 3 → ℝ)
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
    (horth : ∀ g ∈ gaugeGroup Y,
      ∫ y, ∑ k, b y k * ((g y)⁻¹ * frameDeriv e k g y).im ∂frameVolume e = 0) :
    IsTame he u (fun _ => (b, 0)) := by
  have hloc := isLocallyFiniteMeasure_frameVolume he
  have hint : ∀ {c : Y → Fin 3 → ℝ}, Continuous c →
      Integrable (fun y => ∑ k, b y k * c y k) (frameVolume e) := fun {c} hc =>
    (continuous_finsetSum _ fun k _ => ((continuous_apply k).comp hb.continuous).mul
      ((continuous_apply k).comp hc)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hθ : ∀ g ∈ gaugeGroup Y, Continuous fun y k => ((g y)⁻¹ * frameDeriv e k g y).im :=
    fun g hg => continuous_pi fun k => Complex.continuous_im.comp
      ((hg.1.continuous.inv₀ fun y h => by simpa [h] using hg.2 y).mul
        (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k) hg.1).continuous)
  refine
    { exists_gradient := ⟨fun x => (1 / 4) * ∫ y, ∑ k, b y k * x.1 y k ∂frameVolume e, ?_, ?_⟩
      smooth := fun n z _ => ⟨hb.comp contMDiff_snd, contMDiff_const⟩
      smooth_sobolev := fun k _ m => extendsContinuously_const _ _ _
        (fun _ => pathNormNat_nonneg _) _ (pathNormNat_zero _)
      continuous_sobolev := fun j _ => extendsContinuously_const _ _ _
        (fun _ => pathNormNat_nonneg _) _ (pathNormNat_zero _)
      derivative_sobolev := fun k _ j _ m => extendsContinuously_const _ _ _
        (Fin.cases (pathNormNat_nonneg _) fun _ => pathNormNat_nonneg _) _ (pathNormNat_zero _)
      derivative_sobolev_dual := fun k _ j _ m => extendsContinuously_const _ _ _
        (Fin.cases (dualPathNorm_nonneg _) fun _ => pathNormNat_nonneg _) _ (dualPathNorm_zero _)
      linear_bound := ?_
      covariant_bound := ?_
      continuous_slice := fun x _ _ => by simp [fieldNorm_zero]
      derivative_slice := fun x _ => ⟨0, fun h _ => by
        rw [fieldDerivative_const, fieldNorm_zero, zero_mul]⟩
      derivative_slice_continuous := fun x _ _ ε hε => Filter.Eventually.of_forall fun p h _ => by
        rw [fieldDerivative_const, fieldDerivative_const, sub_zero, fieldNorm_zero]
        exact mul_nonneg hε.le (Real.sqrt_nonneg _) }
  · intro g hg x hx
    show (1 / 4 : ℝ) * _ = (1 / 4 : ℝ) * _
    congr 1
    have hi := hint (hθ g hg)
    have hxi := hint hx.1.continuous
    have h : (fun y => ∑ k, b y k * (gaugeField he u g x).1 y k) = fun y =>
        (∑ k, b y k * x.1 y k) - 2 * ∑ k, b y k * ((g y)⁻¹ * frameDeriv e k g y).im := by
      funext y
      simp only [gaugeField, Fin.sum_univ_three]
      ring
    rw [h, integral_sub hxi (hi.const_mul 2), integral_const_mul, horth g hg, mul_zero, sub_zero]
  · intro x h hx hh
    have hxi := hint hx.1.continuous
    have hhi := hint hh.1.continuous
    have heq : (fun s : ℝ => (1 / 4 : ℝ) *
        ∫ y, ∑ k, b y k * (x + s • h).1 y k ∂frameVolume e) = fun s =>
        (1 / 4 : ℝ) * ∫ y, ∑ k, b y k * x.1 y k ∂frameVolume e +
          s * ((1 / 4 : ℝ) * ∫ y, ∑ k, b y k * h.1 y k ∂frameVolume e) := by
      funext s
      have h2 : (fun y => ∑ k, b y k * (x + s • h).1 y k) = fun y =>
          (∑ k, b y k * x.1 y k) + s * ∑ k, b y k * h.1 y k := by
        funext y
        simp [Fin.sum_univ_three]
        ring
      rw [h2, integral_add hxi (hhi.const_mul s), integral_const_mul]
      ring
    rw [heq]
    refine ((hasDerivAt_id (0 : ℝ)).mul_const _).const_add _ |>.congr_deriv ?_
    rw [one_mul, fieldInner, ← integral_const_mul]
    simp
  · refine ⟨fieldNorm e 0 (b, 0), fun x _ => ?_⟩
    have h0 : 0 ≤ fieldNorm e 0 (b, 0) := Real.sqrt_nonneg _
    have h1 : 0 ≤ √(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e) := Real.sqrt_nonneg _
    nlinarith
  · intro c₀ a₀ _ _
    refine ⟨fun _ => √(covariantNormSq he u 0 0 fun _ => (b, 0)), fun c z _ _ => le_of_eq ?_⟩
    simp [covariantNormSq, SeibergWitten.spinorDeriv, SeibergWitten.spinorSMul]

/-- The zero perturbation is tame. -/
theorem isTame_zero [T2Space Y] [CompactSpace Y] : IsTame he u 0 :=
  isTame_const he u 0 contMDiff_const fun g _ => by simp

/-- The perturbation by an exact two-form `dα` is tame: its gradient is the constant one-form
`∗dα`. -/
theorem isTame_frameCurl [T2Space Y] [CompactSpace Y] (α : Fin 3 → Y → ℝ)
    (hα : ∀ l, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (α l))
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y k => frameCurl he α k y) :
    IsTame he u (fun _ => (fun y k => frameCurl he α k y, 0)) := by
  refine isTame_const he u _ hs fun g hg => ?_
  let θ : Fin 3 → Y → ℝ := fun j z => (conj (g z) * frameDeriv e j g z).im
  have hθ : ∀ j, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (θ j) := fun j =>
    Complex.imCLM.contMDiff.comp (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℂ)
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff.comp hg.1)
      (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he j) hg.1))
  have hcl : ∀ k y, frameCurl he θ k y = 0 := fun k y => by
    rw [frameCurl, SeibergWitten.frameDeriv_im_conj_mul_frameDeriv_sub he hg.1 hg.2, sub_self]
  have h := (integral_sum_mul_frameCurl he hθ hα hcl).2
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun y => Finset.sum_congr rfl fun k _ => ?_)
  have hinv : (g y)⁻¹ = conj (g y) :=
    inv_eq_of_mul_eq_one_right (by rw [Complex.mul_conj', hg.2 y]; norm_num)
  simp [θ, hinv, mul_comm]

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] in
/-- The first derivative of the identity is the direction. -/
theorem slicewiseDerivative_id (hs : Fin 1 → ℝ → Field Y) (z : ℝ → Field Y) :
    slicewiseDerivative id hs z = hs 0 := by
  funext t
  refine Prod.ext (funext fun y => ?_) (funext fun y => ?_) <;>
    simp [slicewiseDerivative, fieldDerivative, deriv_smul_const]

/-- The identity extends continuously from `L²_k` to `L²_k`. -/
theorem extendsContinuously_id (k : ℕ) :
    ExtendsContinuously e id k (fun _ : Fin 0 => pathNormNat e k) (pathNormNat e k) := by
  refine ⟨fun z _ => ⟨pathNormNat e k z, fun hs _ => ?_⟩, fun z _ hz ε hε => ?_⟩
  · rw [show slicewiseDerivative id hs z = z from rfl]
    simp
  · filter_upwards [hz.eventually_lt_const hε] with p hp hs _
    rw [show slicewiseDerivative id hs (z p.1) = z p.1 from rfl,
      show slicewiseDerivative id hs (z p.2) = z p.2 from rfl]
    simpa using hp.le

/-- The first derivative of the identity extends continuously from `L²_j` to `L²_j`. -/
theorem extendsContinuously_id_one (k j : ℕ) :
    ExtendsContinuously e id k (fun _ : Fin 1 => pathNormNat e j) (pathNormNat e j) := by
  refine ⟨fun z _ => ⟨1, fun hs _ => ?_⟩,
    fun z _ _ ε hε => Filter.Eventually.of_forall fun p hs _ => ?_⟩
  · simp [slicewiseDerivative_id]
  · rw [slicewiseDerivative_id, slicewiseDerivative_id, sub_self, pathNormNat_zero]
    exact mul_nonneg hε.le (Finset.prod_nonneg fun i _ => pathNormNat_nonneg _ _)

end Constant

section Line

/-- A function whose derivative along a line is `c` everywhere is affine on that line. -/
theorem sub_eq_of_hasDerivAt_line {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → ℝ)
    (x h : E) {c : ℝ} (hd : ∀ s : ℝ, HasDerivAt (fun t : ℝ => f (x + s • h + t • h)) c 0)
    (a b : ℝ) : f (x + b • h) - f (x + a • h) = (b - a) * c := by
  have hder : ∀ s : ℝ, HasDerivAt (fun t : ℝ => f (x + t • h) - c * t) 0 s := by
    intro s
    have h1 : HasDerivAt (fun t : ℝ => f (x + s • h + t • h)) c (s - s) := by
      rw [sub_self]; exact hd s
    have h2 : HasDerivAt (fun t : ℝ => f (x + t • h)) c s := by
      refine (h1.comp_sub_const s s).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ?_)
      show f (x + t • h) = f (x + s • h + (t - s) • h)
      rw [add_assoc, ← add_smul, add_sub_cancel]
    exact (h2.sub ((hasDerivAt_id s).const_mul c)).congr_deriv (by simp)
  have := is_const_of_deriv_eq_zero (fun s => (hder s).differentiableAt)
    (fun s => (hder s).deriv) b a
  linarith

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The fields of a line through a smooth field in a smooth direction are smooth. -/
theorem isSmoothField_line {x h : Field Y} (hx : IsSmoothField x) (hh : IsSmoothField h) (s : ℝ) :
    IsSmoothField (x + s • h) :=
  ⟨hx.1.add ((ContinuousLinearMap.lsmul ℝ ℝ s).contMDiff.comp hh.1),
    hx.2.add ((ContinuousLinearMap.lsmul ℝ ℝ s).contMDiff.comp hh.2)⟩

end Line

section Derivative

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] in
/-- The first derivative of a linear map of fields is the map. -/
theorem fieldDerivative_linear (h x : Field Y) :
    fieldDerivative (fun z : Field Y => (0, (3 : ℝ) • z.2)) ![h] x = (0, (3 : ℝ) • h.2) := by
  refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
  · simp [fieldDerivative]
  · show deriv (fun s : ℝ => ((3 : ℝ) • (x + s • h).2) y) 0 = ((3 : ℝ) • h.2) y
    have he : (fun s : ℝ => ((3 : ℝ) • (x + s • h).2) y) =
        fun s => (3 : ℝ) • x.2 y + s • ((3 : ℝ) • h.2 y) := by
      funext s
      simp [smul_smul, mul_comm]
    rw [he, deriv_const_add, deriv_smul_const differentiableAt_id]
    simp

/-- The second derivative of the square of the spinor is the symmetrised product. -/
theorem fieldDerivative_sq :
    fieldDerivative (fun z : Field Unit => (0, fun y => z.2 y * z.2 y))
      ![(0, fun _ => (1 : ℍ[ℝ])), (0, fun _ => (3 : ℝ) • 1)] 0 = (0, fun _ => (6 : ℝ) • 1) := by
  refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
  · simp [fieldDerivative]
  · have hd : ∀ a : ℍ[ℝ], deriv (fun s : ℝ => (a + s • ((3 : ℝ) • (1 : ℍ[ℝ]))) *
        (a + s • ((3 : ℝ) • (1 : ℍ[ℝ])))) 0 = (6 : ℝ) • a := by
      intro a
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const ((3 : ℝ) • (1 : ℍ[ℝ]))).const_add a
      refine ((h.fun_mul h).congr_deriv ?_).deriv
      simp [← add_smul]
      norm_num
    have h1 : deriv (fun s : ℝ => (6 : ℝ) • s • (1 : ℍ[ℝ])) 0 = (6 : ℝ) • (1 : ℍ[ℝ]) :=
      ((((hasDerivAt_id (0 : ℝ)).smul_const (1 : ℍ[ℝ])).const_smul (6 : ℝ)).congr_deriv
        (by simp)).deriv
    simp [fieldDerivative, Fin.tail, hd, h1]

/-- The slicewise map applies the map at each time, to the path at that time. -/
theorem slicewiseDerivative_add_self :
    slicewiseDerivative (fun x : Field Unit => x + x) ![] (fun _ => (0, fun _ => 1)) 0 =
      (0, fun _ => 2) := by
  refine Prod.ext (funext fun y => ?_) (funext fun y => ?_) <;>
    simp [slicewiseDerivative, fieldDerivative, one_add_one_eq_two]

/-- The time derivative of order zero of a path is the path. -/
theorem timeDeriv_order_zero :
    timeDeriv 0 (fun _ : ℝ => ((fun _ _ => 1, 0) : Field Unit)) 0 = (fun _ _ => 1, 0) := by
  simp [timeDeriv]
  rfl

/-- The first time derivative of the path `t ↦ 3 t` is `3`. -/
theorem timeDeriv_one_linear :
    timeDeriv 1 (fun t : ℝ => ((0, fun _ => (3 * t) • 1) : Field Unit)) 5 =
      (0, fun _ => (3 : ℝ) • 1) := by
  refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
  · simp [timeDeriv, iteratedDeriv_one]
  · simp only [timeDeriv, iteratedDeriv_one]
    exact ((((hasDerivAt_id (5 : ℝ)).const_mul 3).smul_const (1 : ℍ[ℝ])).congr_deriv
      (by simp)).deriv

end Derivative

section Torus

open Manifold.FlatTorus

/-- The scalar product of `(dx₂, 1)` with itself on the torus of volume one is `1 + 1/4`. -/
theorem fieldInner_torus :
    fieldInner (torusFrame (d := 3)) (fun _ => Pi.single 2 1, fun _ => 1)
      (fun _ => Pi.single 2 1, fun _ => 1) = 5 / 4 := by
  simp only [fieldInner, frameVolume_torusFrame_eq_haar, Fin.sum_univ_three]
  norm_num +decide [Quaternion.inner_def, Pi.single_apply]

/-- The scalar product of two spinors `1` and `2` is `2`. -/
theorem fieldInner_torus_spinor :
    fieldInner (torusFrame (d := 3)) (fun _ => 0, fun _ => 1)
      (fun _ => 0, fun _ => (2 : ℝ) • 1) = 2 := by
  simp only [fieldInner, frameVolume_torusFrame_eq_haar, Fin.sum_univ_three]
  norm_num [Quaternion.inner_def]

/-- The gradient on the torus is the formal gradient of the Chern-Simons-Dirac functional for
`MonopoleFloer.fieldInner`. -/
theorem hasDerivAt_chernSimonsDirac_fieldInner {u : (x : FlatTorus 3) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) (FlatTorus 3))))
    (hu0 : ∀ y, u y ≠ 0) {x h : Field (FlatTorus 3)} (hx : IsSmoothField x)
    (hh : IsSmoothField h) :
    HasDerivAt (fun s : ℝ => -(1 / 8 : ℝ) * ∫ y,
        SeibergWitten.chernSimonsDiracDensity (isLocalFrameOn_torusFrame (d := 3)) u 0 y
        ((((2 : ℝ) • x.2 y, x.1 y),
            fun i => frameDeriv torusFrame i (fun z => ((2 : ℝ) • x.2 z, x.1 z)) y) +
          s • (((2 : ℝ) • h.2 y, h.1 y),
            fun i => frameDeriv torusFrame i (fun z => ((2 : ℝ) • h.2 z, h.1 z)) y))
        ∂frameVolume (torusFrame (d := 3)))
      (fieldInner (torusFrame (d := 3))
        (gradient (isLocalFrameOn_torusFrame (d := 3)) u 0 x) h) 0 :=
  hasDerivAt_chernSimonsDirac _ u hu hu0 hx hh

/-- The smooth one-form `sin (2π x₀) dx₁` of the torus. -/
def waveForm : Fin 3 → FlatTorus 3 → ℝ :=
  fun l q => (Pi.single 1 (torusPhase (Pi.single 0 1) q).im : Fin 3 → ℝ) l

/-- The exact perturbation of the wave form is tame and is not zero. -/
theorem isTame_waveForm (u : (x : FlatTorus 3) → TangentSpace (𝓡 3) x) :
    IsTame (isLocalFrameOn_torusFrame (d := 3)) u
        (fun _ => (fun q k => frameCurl (isLocalFrameOn_torusFrame (d := 3)) waveForm k q, 0)) ∧
      frameCurl (isLocalFrameOn_torusFrame (d := 3)) waveForm 2 0 = 2 * π := by
  have hP : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (torusPhase (Pi.single (0 : Fin 3) 1)) :=
    (contMDiff_iff_contDiff_comp_proj _).2 (contDiff_torusPhase _)
  have hw : ∀ l, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (waveForm l) := by
    intro l
    by_cases hl : l = 1
    · subst hl
      rw [show waveForm 1 = fun q => Complex.imCLM (torusPhase (Pi.single (0 : Fin 3) 1) q) from
        funext fun q => by simp [waveForm]]
      exact Complex.imCLM.contMDiff.comp hP
    · have h : waveForm l = fun _ => 0 := funext fun q => by simp [waveForm, hl]
      rw [h]
      exact contMDiff_const
  refine ⟨isTame_frameCurl _ u waveForm hw (contMDiff_pi_space.2 fun k => ?_), ?_⟩
  · simp only [frameCurl, structureFunction_torusFrame, zero_mul, Finset.sum_const_zero,
      sub_zero]
    exact (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn
        isLocalFrameOn_torusFrame _) (hw _)).sub
      (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn
        isLocalFrameOn_torusFrame _) (hw _))
  · have h0 : torusPhase (Pi.single (0 : Fin 3) 1) 0 = 1 := by
      have h := torusPhase_proj (Pi.single (0 : Fin 3) 1) 0
      rw [show proj (0 : EuclideanSpace ℝ (Fin 3)) = (0 : FlatTorus 3) by
        funext i; simp [proj]; rfl] at h
      simpa using h
    have hi : ∀ i : Fin 3, frameDeriv (torusFrame (d := 3)) i
        (fun q => (torusPhase (Pi.single (0 : Fin 3) 1) q).im) 0 =
        2 * π * ((Pi.single (0 : Fin 3) (1 : ℤ) : Fin 3 → ℤ) i : ℝ) := fun i => by
      refine (frameDeriv_clm_comp (torusFrame (d := 3)) i Complex.imCLM
        (hP.mdifferentiableAt (by simp))).trans ?_
      rw [frameDeriv_torusPhase, h0]
      simp
    have h1 : waveForm 1 = fun q => (torusPhase (Pi.single (0 : Fin 3) 1) q).im :=
      funext fun q => by simp [waveForm]
    have h00 : waveForm 0 = fun _ => 0 := funext fun q => by simp [waveForm]
    have e01 : (2 : Fin 3) + 1 = 0 := rfl
    have e11 : (2 : Fin 3) + 2 = 1 := rfl
    simp [frameCurl, structureFunction_torusFrame, e01, e11, h1, h00, hi,
      frameDeriv_torusFrame_const]

/-- The gradient of the cosine of the pairing with the exact two-form of the wave form is tame.
It is not affine: it vanishes at twice a field where it does not vanish. -/
theorem isTame_cosine_waveForm :
    let b : Field (FlatTorus 3) :=
      (fun y k => frameCurl (isLocalFrameOn_torusFrame (d := 3)) waveForm k y, 0)
    let q : Field (FlatTorus 3) → Field (FlatTorus 3) := fun x =>
      (-4 * Real.sin (4 * fieldInner (torusFrame (d := 3)) b x)) • b
    IsTame (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 0) q ∧
      ∃ x, IsSmoothField x ∧ q x ≠ 0 ∧ q ((2 : ℝ) • x) = 0 := by
  intro b q
  let ξ : FlatTorus 3 → Fin 3 → ℝ := fun y l => waveForm l y
  have hξ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ :=
    (ContinuousLinearMap.contMDiff (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℝ) 1)).comp
      (Complex.imCLM.contMDiff.comp
        ((contMDiff_iff_contDiff_comp_proj _).2 (contDiff_torusPhase (Pi.single (0 : Fin 3) 1))))
  have hb : b ≠ 0 := fun h => Real.two_pi_pos.ne' <|
    (isTame_waveForm (torusFrame 0)).2.symm.trans (congrFun (congrFun (congrArg Prod.fst h) 0) 2)
  have hq : ∀ x, q x = (-(4 * Real.sin (∫ y, ∑ k, x.1 y k * b.1 y k
      ∂frameVolume (torusFrame (d := 3)))) • b.1, 0) := fun x => by
    have h : 4 * fieldInner (torusFrame (d := 3)) b x =
        ∫ y, ∑ k, x.1 y k * b.1 y k ∂frameVolume (torusFrame (d := 3)) := by
      rw [fieldInner, ← integral_const_mul]
      simp [b, mul_comm]
    simp only [q, h, neg_mul]
    exact Prod.ext rfl (smul_zero _)
  obtain ⟨x, hx, h1, h2⟩ := exists_sin_integral_exactForm_eq (he := isLocalFrameOn_torusFrame) hξ
    fun h => hb (Prod.ext h rfl)
  refine ⟨(funext hq : q = _) ▸ isTame_sin_exactForm (contMDiff_torusFrame 0)
    (torusFrame_ne_zero 0) hξ, x, hx, fun h => hb (Prod.ext ?_ rfl), ?_⟩
  · have h3 := (congrArg (fun s : ℝ => -(4 * s) • b.1) h1).symm.trans
      (congrArg Prod.fst ((hq x).symm.trans h))
    exact (smul_eq_zero.1 h3).resolve_left (by norm_num)
  · exact (hq _).trans (Prod.ext ((congrArg (fun s : ℝ => -(4 * s) • b.1) h2).trans (by simp)) rfl)

/-- The harmonic form `dx₂` is not the gradient of a gauge invariant function: it pairs with a
gauge transformation of frequency one. -/
theorem not_isTame_harmonic :
    ¬ IsTame (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      (fun _ : Field (FlatTorus 3) => (fun _ => Pi.single 2 1, 0)) := by
  intro hq
  obtain ⟨f, hf, hd⟩ := hq.exists_gradient
  set g := torusPhase (Pi.single (2 : Fin 3) 1) with hg
  have hg' : g ∈ gaugeGroup (FlatTorus 3) :=
    ⟨(contMDiff_iff_contDiff_comp_proj _).2 (contDiff_torusPhase _), norm_torusPhase _⟩
  let x : Field (FlatTorus 3) := 0
  let h : Field (FlatTorus 3) := (fun _ => Pi.single 2 (-4 * π), 0)
  have hx : IsSmoothField x := ⟨contMDiff_const, contMDiff_const⟩
  have hh : IsSmoothField h := ⟨contMDiff_const, contMDiff_const⟩
  have hgx : gaugeField (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) g x = x + h := by
    refine Prod.ext (funext fun q => funext fun k => ?_) (funext fun q => ?_)
    · have h0 : torusPhase (Pi.single (2 : Fin 3) 1) q ≠ 0 := fun hh => by
        simpa [hh] using norm_torusPhase (Pi.single (2 : Fin 3) 1) q
      simp only [gaugeField, hg, frameDeriv_torusPhase, x, h]
      rw [mul_comm _ (torusPhase (Pi.single (2 : Fin 3) 1) q), ← mul_assoc, inv_mul_cancel₀ h0]
      fin_cases k <;> simp
      ring
    · simp [gaugeField, x, h, SeibergWitten.spinorSMul]
  have hval : fieldInner (torusFrame (d := 3))
      (((fun _ => Pi.single 2 1), 0) : Field (FlatTorus 3)) h = -π := by
    simp only [fieldInner, h, frameVolume_torusFrame_eq_haar, Fin.sum_univ_three]
    simp
  have hline := sub_eq_of_hasDerivAt_line f x h (c := -π) (fun s => hval ▸ hd (x + s • h) h
    (isSmoothField_line hx hh s) hh) 0 1
  simp only [zero_smul, one_smul, add_zero, sub_zero, one_mul] at hline
  rw [← hgx, hf g hg' x hx, sub_self] at hline
  linarith [Real.pi_pos]

/-- A cubic spinor term grows faster than linearly, so it is not tame. -/
theorem not_isTame_cubic (u : (x : FlatTorus 3) → TangentSpace (𝓡 3) x) :
    ¬ IsTame (isLocalFrameOn_torusFrame (d := 3)) u
      (fun x : Field (FlatTorus 3) => (0, fun y => ‖x.2 y‖ ^ 2 • x.2 y)) := by
  intro hq
  obtain ⟨C, hC⟩ := hq.linear_bound
  set R : ℝ := |C| + 2 with hR
  have hR2 : 2 ≤ R := by linarith [abs_nonneg C]
  have h := hC ((0 : FlatTorus 3 → Fin 3 → ℝ), fun _ => R • 1)
    ⟨contMDiff_const, contMDiff_const⟩
  have hn : ‖R • (1 : ℍ[ℝ])‖ = R := by
    rw [norm_smul, norm_one, mul_one, Real.norm_of_nonneg (by linarith)]
  have hl : fieldNorm (torusFrame (d := 3)) 0
      ((0, fun _ => ‖R • (1 : ℍ[ℝ])‖ ^ 2 • R • 1) : Field (FlatTorus 3)) = R ^ 3 := by
    simp only [fieldNorm, zero_add, Finset.sum_range_one, derivNormSq, hn]
    simp [frameVolume_torusFrame_eq_haar, norm_smul, abs_of_nonneg (by linarith : (0:ℝ) ≤ R)]
    rw [show (R ^ 2 * R) ^ 2 = (R ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hr : √(∫ _ : FlatTorus 3, ‖R • (1 : ℍ[ℝ])‖ ^ 2 ∂frameVolume (torusFrame (d := 3))) = R := by
    rw [hn, frameVolume_torusFrame_eq_haar, integral_const]
    simp [Real.sqrt_sq (by linarith : (0:ℝ) ≤ R)]
  simp only [hl, hr] at h
  nlinarith [le_abs_self C, mul_le_mul_of_nonneg_left hR2 (sq_nonneg R)]

/-- The map that takes a field to the wave `cos (2 π x₀) dx₂`, multiplied by the coefficient of that
wave in its one-form, is not tame: it grows with the connection while the spinor is zero. -/
theorem not_isTame_waveCoefficient (u : (x : FlatTorus 3) → TangentSpace (𝓡 3) x) :
    ¬ IsTame (isLocalFrameOn_torusFrame (d := 3)) u (fun x : Field (FlatTorus 3) =>
      (fun q => Pi.single 2 (cosCoeff (Pi.single 0 1) (fun p => x.1 p 2) *
        (torusPhase (Pi.single 0 1) q).re), 0)) := by
  intro hq
  obtain ⟨C, hC⟩ := hq.linear_bound
  set c : FlatTorus 3 → ℝ := fun q => (torusPhase (Pi.single 0 1) q).re with hc
  have hcs : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ c := contMDiff_re_torusPhase _
  have hA : ∫ q, c q * c q ∂haar 3 = 1 / 2 := by
    have hP : ∀ q : FlatTorus 3, torusPhase (Pi.single (0 : Fin 3) 2) q =
        torusPhase (Pi.single (0 : Fin 3) 1) q ^ 2 := fun q => by
      obtain ⟨x, rfl⟩ := proj_surjective q
      rw [torusPhase_proj, torusPhase_proj, ← Complex.exp_nat_mul]
      simp [Fin.sum_univ_three]
      ring_nf
    have h0 : ∫ q : FlatTorus 3, (torusPhase (Pi.single (0 : Fin 3) 2) q).re ∂haar 3 = 0 := by
      have h := cosCoeff_const (Pi.single (0 : Fin 3) 2) (1 : ℝ)
      rw [if_neg (by simp)] at h
      simpa [cosCoeff] using h
    have h1 : ∀ q : FlatTorus 3, c q * c q =
        1 / 2 + 1 / 2 * (torusPhase (Pi.single (0 : Fin 3) 2) q).re := fun q => by
      have h := Complex.sq_norm (torusPhase (Pi.single (0 : Fin 3) 1) q)
      rw [norm_torusPhase, Complex.normSq_apply] at h
      rw [hP, pow_two, Complex.mul_re]
      simp only [hc]
      linarith
    have hI : Integrable (fun q => (torusPhase (Pi.single (0 : Fin 3) 2) q).re) (haar 3) :=
      (Complex.continuous_re.comp (continuous_torusPhase _)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simp only [h1]
    rw [integral_add (integrable_const _) (hI.const_mul _), integral_const_mul, h0]
    simp
  set r : ℝ := 4 * (|C| + 1) with hr
  have h := hC (fun q => Pi.single 2 (r * c q), 0) ⟨contMDiff_pi_space.2 fun i => by
    by_cases hi : i = 2
    · subst hi
      simp only [Pi.single_eq_same]
      exact contMDiff_const.mul hcs
    · simpa [hi] using contMDiff_const, contMDiff_const⟩
  have hv : cosCoeff (Pi.single 0 1) (fun p : FlatTorus 3 => r * c p) = r / 2 := by
    have h2 : ∀ q, c q * (r * c q) = r * (c q * c q) := fun q => by ring
    simp only [cosCoeff, smul_eq_mul]
    change ∫ q, c q * (r * c q) ∂haar 3 = _
    simp only [h2]
    rw [integral_const_mul, hA]
    ring
  have hn : fieldNorm (torusFrame (d := 3)) 0
      ((fun q => Pi.single 2 (r / 2 * c q), 0) : Field (FlatTorus 3)) = √((r / 2) ^ 2 * (1 / 2)) := by
    have h3 : ∀ q, (r / 2 * c q) ^ 2 = (r / 2) ^ 2 * (c q * c q) := fun q => by ring
    simp only [fieldNorm, zero_add, Finset.sum_range_one, derivNormSq, Fin.sum_univ_three,
      frameVolume_torusFrame_eq_haar, Real.norm_eq_abs, sq_abs, Pi.single_eq_same, h3]
    rw [← hA, ← integral_const_mul]
    simp
  simp only [Pi.single_eq_same, hv] at h
  rw [hn] at h
  simp only [Pi.zero_apply, norm_zero] at h
  have h4 : |C| + 1 ≤ √((r / 2) ^ 2 * (1 / 2)) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [hr]
    nlinarith [abs_nonneg C]
  have h5 := h4.trans (h.trans (le_of_eq (by simp : _ = C)))
  linarith [le_abs_self C]

/-- A constant spinor is not the gradient of a gauge invariant function: along a line of
constant spinors such a function would be linear, and the gauge transformation `-1` reverses
the line. -/
theorem not_isTame_spinor :
    ¬ IsTame (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      (fun _ : Field (FlatTorus 3) => (0, fun _ => 1)) := by
  intro hq
  obtain ⟨f, hf, hd⟩ := hq.exists_gradient
  let h : Field (FlatTorus 3) := (0, fun _ => 1)
  have hh : IsSmoothField h := ⟨contMDiff_const, contMDiff_const⟩
  have hs : ∀ s : ℝ, IsSmoothField (0 + s • h) :=
    isSmoothField_line ⟨contMDiff_const, contMDiff_const⟩ hh
  have hval : fieldInner (torusFrame (d := 3)) ((0, fun _ => 1) : Field (FlatTorus 3)) h = 1 := by
    simp only [fieldInner, h, frameVolume_torusFrame_eq_haar, Fin.sum_univ_three]
    simp
  have hline := sub_eq_of_hasDerivAt_line f 0 h (c := 1) (fun s => hval ▸ hd _ h (hs s) hh) (-1) 1
  have hflip : gaugeField (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) (fun _ => -1)
      (0 + (-1 : ℝ) • h) = 0 + (1 : ℝ) • h := by
    refine Prod.ext (funext fun q => funext fun k => ?_) (funext fun q => ?_)
    · simp [gaugeField, h, frameDeriv_torusFrame_const]
    · ext <;> simp [gaugeField, h, SeibergWitten.spinorSMul]
  rw [← hflip, hf _ ⟨contMDiff_const, fun _ => by simp⟩ _ (hs _), sub_self] at hline
  norm_num at hline

/-- The norm of order zero of the constant path of the spinor `c` is the absolute value of `c`. -/
theorem pathNormNat_torus_spinor (c : ℝ) :
    pathNormNat (torusFrame (d := 3)) 0 (fun _ => (0, fun _ => c • 1)) = |c| := by
  simp [pathNormNat, fieldNorm, timeDeriv, derivNormSq, frameVolume_torusFrame_eq_haar,
    norm_smul, Real.sqrt_sq_eq_abs]

/-- The norm of a constant field counts the squares of the form and of the spinor. -/
theorem fieldNorm_torus_one :
    fieldNorm (torusFrame (d := 3)) 1 (fun _ => Pi.single 1 3, fun _ => (2 : ℝ) • 1) = √13 := by
  simp [fieldNorm, derivNormSq, Finset.sum_range_succ,
    frameVolume_torusFrame_eq_haar, norm_smul, Fin.sum_univ_three,
    frameDeriv_fun_const (torusFrame (d := 3))]
  norm_num

/-- The first derivative norm of a wave of frequency one at a zero is `2 π`. -/
theorem derivNormSq_torus_wave :
    derivNormSq (torusFrame (d := 3)) 1
      (fun q => (torusPhase (Pi.single (0 : Fin 3) 1) q).im) 0 = (2 * π) ^ 2 := by
  have hP : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (torusPhase (Pi.single (0 : Fin 3) 1)) :=
    (contMDiff_iff_contDiff_comp_proj _).2 (contDiff_torusPhase _)
  have h0 : torusPhase (Pi.single (0 : Fin 3) 1) 0 = 1 := by
    have h := torusPhase_proj (Pi.single (0 : Fin 3) 1) 0
    rw [show proj (0 : EuclideanSpace ℝ (Fin 3)) = (0 : FlatTorus 3) by
      funext i; simp [proj]; rfl] at h
    simpa using h
  have hi : ∀ i : Fin 3, frameDeriv (torusFrame (d := 3)) i
      (fun q => (torusPhase (Pi.single (0 : Fin 3) 1) q).im) 0 =
      2 * π * ((Pi.single (0 : Fin 3) (1 : ℤ) : Fin 3 → ℤ) i : ℝ) := fun i => by
    refine (frameDeriv_clm_comp (torusFrame (d := 3)) i Complex.imCLM
      (hP.mdifferentiableAt (by simp))).trans ?_
    rw [frameDeriv_torusPhase, h0]
    simp
  simp [derivNormSq, hi, Fin.sum_univ_three, mul_pow]

/-- The norm of order one on the cylinder counts the time derivative: the square of the path
`t ↦ t` has integral `1 / 3` and that of its derivative `1`. -/
theorem pathNormNat_one_linear :
    pathNormNat (torusFrame (d := 3)) 1 (fun t => (0, fun _ => t • 1)) = √(4 / 3) := by
  have hd : ∀ t : ℝ, timeDeriv 1 (fun t : ℝ => ((0, fun _ => t • 1) : Field (FlatTorus 3))) t =
      (0, fun _ => 1) := fun t => by
    refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
    · simp [timeDeriv, iteratedDeriv_one]
    · simp only [timeDeriv, iteratedDeriv_one]
      exact (((hasDerivAt_id t).smul_const (1 : ℍ[ℝ])).congr_deriv (one_smul ℝ _)).deriv
  have h0 : ∀ t : ℝ, timeDeriv 0 (fun t : ℝ => ((0, fun _ => t • 1) : Field (FlatTorus 3))) t =
      (0, fun _ => t • 1) := fun t => by simp [timeDeriv]; rfl
  simp [pathNormNat, Finset.sum_range_succ, hd, h0, fieldNorm, derivNormSq,
    frameDeriv_fun_const (torusFrame (d := 3)),
    frameVolume_torusFrame_eq_haar, norm_smul, sq_abs, Real.sq_sqrt (sq_nonneg _)]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  norm_num

/-- The covariant norm squared of a constant path: the two squares, the time component `2` and
the slice component `2` of the connection, each acting by `i` on the spinor `2`. -/
theorem covariantNormSq_torus :
    covariantNormSq (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) (fun _ _ => 2)
      (fun _ _ => Pi.single 2 2) (fun _ => (fun _ => Pi.single 1 3, fun _ => (2 : ℝ) • 1)) =
      21 := by
  have hk : ∀ (c : ℍ[ℝ]) i (y : FlatTorus 3),
      frameDeriv (torusFrame (d := 3)) i (fun _ => c) y = 0 :=
    fun c i y => frameDeriv_fun_const _ i c y
  simp only [covariantNormSq, SeibergWitten.spinorDeriv, hk, SeibergWitten.spinCoeff_torusFrame,
    SeibergWitten.direction_torusFrame_two, frameVolume_torusFrame_eq_haar, Fin.sum_univ_three]
  have hK : ‖SeibergWitten.imQ (Pi.single 2 1)‖ = 1 := by
    have h := Quaternion.normSq_eq_norm_mul_self (SeibergWitten.imQ (Pi.single 2 1))
    have c0 : ∀ v : Fin 3 → ℝ, (SeibergWitten.imQ v).re = 0 := fun v => by
      first
        | rfl
        | simp [SeibergWitten.imQ]
    have c1 : ∀ v : Fin 3 → ℝ, (SeibergWitten.imQ v).imI = v 0 := fun v => by
      first
        | rfl
        | simp [SeibergWitten.imQ]
    have c2 : ∀ v : Fin 3 → ℝ, (SeibergWitten.imQ v).imJ = v 1 := fun v => by
      first
        | rfl
        | simp [SeibergWitten.imQ]
    have c3 : ∀ v : Fin 3 → ℝ, (SeibergWitten.imQ v).imK = v 2 := fun v => by
      first
        | rfl
        | simp [SeibergWitten.imQ]
    simp only [Quaternion.normSq_def', c0, c1, c2, c3] at h
    norm_num +decide [Pi.single_apply] at h
    nlinarith [norm_nonneg (SeibergWitten.imQ (Pi.single 2 1))]
  simp [SeibergWitten.spinorSMul, frameDeriv_torusFrame_const, norm_smul, hK]
  norm_num

/-- The squares of the real and the imaginary part of a character of the torus add up to one. -/
theorem re_sq_add_im_sq_torusPhase (n : Fin 3 → ℤ) (q : FlatTorus 3) :
    (torusPhase n q).re ^ 2 + (torusPhase n q).im ^ 2 = 1 := by
  have h := Complex.sq_norm (torusPhase n q)
  rw [norm_torusPhase, Complex.normSq_apply] at h
  linarith

/-- The derivative along the frame of a linear image of the wave of frequency one. -/
theorem frameDeriv_clm_wave {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (L : ℂ →L[ℝ] V)
    (j : Fin 3) (q : FlatTorus 3) :
    frameDeriv (torusFrame (d := 3)) j (fun q => L (torusPhase (Pi.single (0 : Fin 3) 1) q)) q =
      (2 * π * (Pi.single (0 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) j) •
        L (Complex.I * torusPhase (Pi.single (0 : Fin 3) 1) q) := by
  have hP : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (torusPhase (Pi.single (0 : Fin 3) 1)) :=
    (contMDiff_iff_contDiff_comp_proj _).2 (contDiff_torusPhase _)
  rw [frameDeriv_clm_comp (torusFrame (d := 3)) j L (hP.mdifferentiableAt (by simp)),
    frameDeriv_torusPhase, ← map_smul]
  congr 1
  fin_cases j <;> simp [mul_assoc]

/-- The covariant norm squared counts all derivatives: a form and a spinor that are waves of
frequency one growing with the time `t` have each the square `t ^ 2`, the time derivative of square
`1` and the derivative of square `(2 π t) ^ 2` along the frame. -/
theorem covariantNormSq_wave :
    covariantNormSq (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) (fun _ _ => 0)
      (fun _ _ => 0) (fun t => (fun q => ![t * (torusPhase (Pi.single (0 : Fin 3) 1) q).re,
        t * (torusPhase (Pi.single (0 : Fin 3) 1) q).im, 0],
        fun q => t • (torusPhase (Pi.single (0 : Fin 3) 1) q : ℍ[ℝ]))) =
      (8 + 8 * π ^ 2) / 3 := by
  have hn : ∀ z : ℂ, ‖(z : ℍ[ℝ])‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [pow_two, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp
  have h1 := re_sq_add_im_sq_torusPhase (Pi.single (0 : Fin 3) 1)
  have hq := fun (t : ℝ) => frameDeriv_clm_wave
    (t • LinearMap.toContinuousLinearMap Quaternion.ofComplex.toLinearMap)
  have hr := fun (t : ℝ) => frameDeriv_clm_wave (t • Complex.reCLM)
  have hi := fun (t : ℝ) => frameDeriv_clm_wave (t • Complex.imCLM)
  have hs : ∀ (c : ℍ[ℝ]) (t : ℝ), deriv (fun s : ℝ => s • c) t = c := fun c t =>
    (((hasDerivAt_id t).smul_const c).congr_deriv (one_smul ℝ c)).deriv
  simp only [_root_.smul_apply, LinearMap.coe_toContinuousLinearMap', AlgHom.toLinearMap_apply,
    Quaternion.coe_ofComplex, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul] at hq hr hi
  simp only [covariantNormSq, SeibergWitten.spinorDeriv, SeibergWitten.spinCoeff_torusFrame,
    SeibergWitten.direction_torusFrame_two, frameVolume_torusFrame_eq_haar, Fin.sum_univ_three, hq,
    frameDeriv_torusFrame_const, hs]
  refine (integral_congr_ae (g := fun t => ∫ _ : FlatTorus 3, (2 + 8 * π ^ 2) * t ^ 2 + 2 ∂haar 3)
    (ae_of_all _ fun t => integral_congr_ae (ae_of_all _ fun y => ?_))).trans ?_
  · simp [hr, hi, norm_smul, mul_pow, hn, frameDeriv_torusFrame_const]
    linear_combination (2 * t ^ 2 + 2 + 8 * π ^ 2 * t ^ 2) * h1 y
  · simp only [integral_const, probReal_univ, one_smul]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring

/-- The norm squared of the constant time component `2` is `4`. -/
theorem functionNormSq_torus :
    functionNormSq (torusFrame (d := 3)) (fun _ _ => 2) = 4 := by
  simp [functionNormSq, frameDeriv_torusFrame_const, frameVolume_torusFrame_eq_haar]
  norm_num

/-- The norm squared of a function counts all derivatives: the wave `t cos (2 π x₀)` has the squares
`t ^ 2 / 2`, `1 / 2` for the time and `(2 π t) ^ 2 / 2` along the frame. -/
theorem functionNormSq_wave :
    functionNormSq (torusFrame (d := 3))
      (fun t q => t * (torusPhase (Pi.single (0 : Fin 3) 1) q).re) = (2 + 2 * π ^ 2) / 3 := by
  have hP : ∀ q : FlatTorus 3, torusPhase (Pi.single (0 : Fin 3) 2) q =
      torusPhase (Pi.single (0 : Fin 3) 1) q ^ 2 := fun q => by
    obtain ⟨x, rfl⟩ := proj_surjective q
    rw [torusPhase_proj, torusPhase_proj, ← Complex.exp_nat_mul]
    simp [Fin.sum_univ_three]
    ring_nf
  have hr := fun (t : ℝ) => frameDeriv_clm_wave (t • Complex.reCLM)
  simp only [_root_.smul_apply, Complex.reCLM_apply, smul_eq_mul] at hr
  have h0 : ∫ q : FlatTorus 3, (torusPhase (Pi.single (0 : Fin 3) 2) q).re ∂haar 3 = 0 := by
    have h := cosCoeff_const (Pi.single (0 : Fin 3) 2) (1 : ℝ)
    rw [if_neg (by simp)] at h
    simpa [cosCoeff] using h
  simp only [functionNormSq, frameVolume_torusFrame_eq_haar, Fin.sum_univ_three, hr]
  refine (integral_congr_ae (g := fun t => (1 / 2 + 2 * π ^ 2) * t ^ 2 + 1 / 2)
    (ae_of_all _ fun t => ?_)).trans ?_
  · refine (integral_congr_ae (g := fun q => (1 / 2 + 2 * π ^ 2) * t ^ 2 + 1 / 2 +
      ((1 / 2 - 2 * π ^ 2) * t ^ 2 + 1 / 2) * (torusPhase (Pi.single (0 : Fin 3) 2) q).re)
      (ae_of_all _ fun q => ?_)).trans ?_
    · have hd : deriv (fun s : ℝ => s * (torusPhase (Pi.single (0 : Fin 3) 1) q).re) t =
          (torusPhase (Pi.single (0 : Fin 3) 1) q).re := by simp
      simp [hd, hP, pow_two]
      linear_combination (1 / 2 * (t ^ 2 + 1) + 2 * π ^ 2 * t ^ 2) *
        re_sq_add_im_sq_torusPhase (Pi.single (0 : Fin 3) 1) q
    · have hI : Integrable (fun q => (torusPhase (Pi.single (0 : Fin 3) 2) q).re) (haar 3) :=
        (Complex.continuous_re.comp (continuous_torusPhase _)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [integral_add (integrable_const _) (hI.const_mul _), integral_const_mul, h0]
      simp
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring

/-- The zero map extends continuously from `L²` to `L²`. -/
theorem extendsContinuously_zero_torus :
    ExtendsContinuously (torusFrame (d := 3)) (fun _ => 0) 0
      (fun _ : Fin 0 => pathNormNat (torusFrame (d := 3)) 0)
      (pathNormNat (torusFrame (d := 3)) 0) :=
  extendsContinuously_const _ _ _ (fun i => i.elim0) _ (pathNormNat_zero _)

/-- The derivative of the identity is not bounded by the norm zero. -/
theorem not_extendsContinuously_zero_norm :
    ¬ ExtendsContinuously (torusFrame (d := 3)) id 0 (fun _ : Fin 1 => fun _ => 0)
      (pathNormNat (torusFrame (d := 3)) 0) := by
  rintro ⟨hb, -⟩
  obtain ⟨C, hC⟩ := hb 0 ⟨contMDiff_const, contMDiff_const⟩
  have h := hC (fun _ _ => (0, fun _ => (1 : ℝ) • 1)) fun _ => ⟨contMDiff_const, contMDiff_const⟩
  have hd : slicewiseDerivative id (fun (_ : Fin 1) (_ : ℝ) =>
      ((0, fun _ => (1 : ℝ) • 1) : Field (FlatTorus 3))) 0 =
      fun _ => (0, fun _ => (1 : ℝ) • 1) := by
    funext t
    refine Prod.ext (funext fun y => ?_) (funext fun y => ?_) <;>
      simp [slicewiseDerivative, fieldDerivative, deriv_smul_const]
  rw [hd, pathNormNat_torus_spinor] at h
  norm_num at h

/-- A map with a jump at the zero spinor does not extend continuously to the completion. -/
theorem not_extendsContinuously_jump :
    ¬ ExtendsContinuously (torusFrame (d := 3))
      (fun x : Field (FlatTorus 3) => open Classical in
        if x.2 = 0 then (0, fun _ => 1) else 0) 0
      (fun _ : Fin 0 => pathNormNat (torusFrame (d := 3)) 0)
      (pathNormNat (torusFrame (d := 3)) 0) := by
  classical
  rintro ⟨-, hc⟩
  let a : ℕ → ℝ := fun n => if Even n then 1 / ((n : ℝ) + 1) else 0
  let z : ℕ → ℝ → Field (FlatTorus 3) := fun n _ => (0, fun _ => a n • 1)
  have ha : Filter.Tendsto a Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun n => ?_) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    · simp only [a]; split_ifs <;> positivity
    · simp only [a]; split_ifs <;> first | exact le_rfl | positivity
  have hz : Filter.Tendsto (fun p : ℕ × ℕ => pathNormNat (torusFrame (d := 3)) 0 (z p.1 - z p.2))
      Filter.atTop (nhds 0) := by
    have heq : ∀ i j, z i - z j = fun _ => ((0, fun _ => (a i - a j) • 1) : Field (FlatTorus 3)) :=
      fun i j => funext fun t => Prod.ext (sub_zero _) (funext fun y => (sub_smul _ _ _).symm)
    simp only [heq, pathNormNat_torus_spinor]
    rw [← Filter.prod_atTop_atTop_eq]
    simpa using ((ha.comp Filter.tendsto_fst).sub (ha.comp Filter.tendsto_snd)).abs
  obtain ⟨⟨N, M⟩, hN⟩ := Filter.eventually_atTop.1
    (hc z (fun i => ⟨contMDiff_const, contMDiff_const⟩) hz (1 / 2) (by norm_num))
  have h := hN (2 * (N + M), 2 * (N + M) + 1) ⟨by simp; omega, by simp; omega⟩ ![] (fun i => i.elim0)
  have h0 : a (2 * (N + M)) ≠ 0 := by simp only [a, even_two_mul, if_true]; positivity
  have h1 : a (2 * (N + M) + 1) = 0 := by simp [a]
  have hne : ¬ (fun _ : FlatTorus 3 => a (2 * (N + M)) • (1 : ℍ[ℝ])) = 0 := fun hh =>
    h0 (by simpa using congrFun hh 0)
  have heq : (fun _ : FlatTorus 3 => a (2 * (N + M) + 1) • (1 : ℍ[ℝ])) = 0 := by
    funext y; simp [h1]
  have hd : (fun _ : ℝ => (0 : Field (FlatTorus 3))) - (fun _ => (0, fun _ => 1)) =
      fun _ => (0, fun _ => (-1 : ℝ) • 1) := by
    refine funext fun t => Prod.ext (funext fun y => ?_) (funext fun y => ?_) <;> simp
  change pathNormNat (torusFrame (d := 3)) 0
    ((fun _ : ℝ => if (fun _ : FlatTorus 3 => a (2 * (N + M)) • (1 : ℍ[ℝ])) = 0
      then ((0, fun _ => 1) : Field (FlatTorus 3)) else 0) -
      fun _ => if (fun _ : FlatTorus 3 => a (2 * (N + M) + 1) • (1 : ℍ[ℝ])) = 0
        then ((0, fun _ => 1) : Field (FlatTorus 3)) else 0) ≤ _ at h
  rw [if_neg hne, if_pos heq, hd, pathNormNat_torus_spinor] at h
  norm_num at h

/-- Integrals over the slices of a continuous function are continuous in the time. -/
theorem continuous_integral_slices {G : ℝ × FlatTorus 3 → ℝ} (hG : Continuous G) :
    Continuous fun t => ∫ y, G (t, y) ∂haar 3 := by
  have h := continuous_parametric_integral_of_continuous (μ := haar 3)
    (f := fun t y => G (t, y)) hG isCompact_univ
  simpa only [setIntegral_univ] using h

/-- The pairing with the constant spinor `1` is at most one on the unit ball of `L²`. -/
theorem pathPairing_torus_le_one {w : ℝ → Field (FlatTorus 3)} (hw : IsSmoothFamily w)
    (hn : pathNormNat (torusFrame (d := 3)) 0 w ≤ 1) :
    pathPairing (torusFrame (d := 3)) (fun _ => (0, fun _ => 1)) w ≤ 1 := by
  let F : ℝ × FlatTorus 3 → ℝ := fun p => ‖(w p.1).2 p.2‖ ^ 2 + ∑ i, ‖(w p.1).1 p.2 i‖ ^ 2
  let P : ℝ × FlatTorus 3 → ℝ := fun p => ⟪(1 : ℍ[ℝ]), (w p.1).2 p.2⟫
  have hF : Continuous F := (hw.2.continuous.norm.pow 2).add
    (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hw.1.continuous).norm.pow 2)
  have hP : Continuous P := (continuous_const (y := (1 : ℍ[ℝ]))).inner hw.2.continuous
  have hFt := continuous_integral_slices hF
  have hPt := continuous_integral_slices hP
  have hF0 : ∀ p, 0 ≤ F p := fun p => add_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hnorm : pathNormNat (torusFrame (d := 3)) 0 w =
      √(∫ t in Icc (0 : ℝ) 1, ∫ y, F (t, y) ∂haar 3) := by
    simp only [pathNormNat, fieldNorm, timeDeriv, derivNormSq, zero_add, Finset.sum_range_one,
      iteratedDeriv_zero, Nat.sub_zero, frameVolume_torusFrame_eq_haar]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    exact Real.sq_sqrt (integral_nonneg fun y => hF0 (t, y))
  rw [hnorm, Real.sqrt_le_one] at hn
  have hval : pathPairing (torusFrame (d := 3)) (fun _ => (0, fun _ => 1)) w =
      ∫ t in Icc (0 : ℝ) 1, ∫ y, P (t, y) ∂haar 3 := by
    simp [pathPairing, fieldInner, frameVolume_torusFrame_eq_haar, P]
  have hint : ∀ {f : FlatTorus 3 → ℝ}, Continuous f → Integrable f (haar 3) := fun hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hle : ∀ t, ∫ y, P (t, y) ∂haar 3 ≤ (1 / 2 : ℝ) * (1 + ∫ y, F (t, y) ∂haar 3) := by
    intro t
    have hc : Continuous fun y => F (t, y) := hF.comp (Continuous.prodMk_right t)
    have hcP : Continuous fun y => P (t, y) := hP.comp (Continuous.prodMk_right t)
    refine (integral_mono (hint hcP) (hint (continuous_const.mul (continuous_const.add hc)))
      (g := fun y => (1 / 2 : ℝ) * (1 + F (t, y))) fun y => ?_).trans (le_of_eq ?_)
    · have h := real_inner_le_norm (1 : ℍ[ℝ]) ((w t).2 y)
      rw [norm_one, one_mul] at h
      have hs : 0 ≤ ∑ i, ‖(w t).1 y i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      simp only [P, F]
      nlinarith [sq_nonneg (‖(w t).2 y‖ - 1)]
    · rw [integral_const_mul, integral_add (integrable_const 1) (hint hc)]
      simp
  rw [hval]
  refine (setIntegral_mono hPt.integrableOn_Icc
    (continuous_const.mul (continuous_const.add hFt)).integrableOn_Icc hle).trans ?_
  simp only [Pi.mul_apply, Pi.add_apply]
  rw [integral_const_mul, integral_add continuous_const.integrableOn_Icc hFt.integrableOn_Icc]
  simp
  linarith

/-- The dual norm of the constant spinor `1` is positive. -/
theorem dualPathNorm_torus_pos :
    0 < dualPathNorm (torusFrame (d := 3)) 0 (fun _ => (0, fun _ => 1)) := by
  have hbdd : BddAbove {r : ℝ | ∃ w : ℝ → Field (FlatTorus 3), IsSmoothFamily w ∧
      tsupport w ⊆ Ioo 0 1 ∧ pathNormNat (torusFrame (d := 3)) 0 w ≤ 1 ∧
      r = pathPairing (torusFrame (d := 3)) (fun _ => (0, fun _ => 1)) w} :=
    ⟨1, fun r ⟨w, hw, _, hn, hr⟩ => hr ▸ pathPairing_torus_le_one hw hn⟩
  let φ : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let w : ℝ → Field (FlatTorus 3) := fun t => (0, fun _ => φ t • 1)
  have hw : IsSmoothFamily w := ⟨contMDiff_const,
    (φ.contDiff.smul (contDiff_const (c := (1 : ℍ[ℝ])))).contMDiff.comp contMDiff_fst⟩
  have hts : tsupport w ⊆ Metric.closedBall (1 / 2 : ℝ) (1 / 4) := by
    rw [show Metric.closedBall (1 / 2 : ℝ) (1 / 4) = tsupport φ from φ.tsupport_eq.symm]
    refine closure_mono fun t ht hφ => ht ?_
    refine Prod.ext rfl (funext fun y => ?_)
    simp [w, hφ]
  have hsub : Metric.closedBall (1 / 2 : ℝ) (1 / 4) ⊆ Ioo 0 1 := by
    intro t ht
    rw [Real.closedBall_eq_Icc, mem_Icc] at ht
    exact ⟨by linarith, by linarith⟩
  have hn : pathNormNat (torusFrame (d := 3)) 0 w ≤ 1 := by
    simp [pathNormNat, fieldNorm, timeDeriv, derivNormSq, w, frameVolume_torusFrame_eq_haar,
      norm_smul, Real.sqrt_le_one]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    refine le_trans (intervalIntegral.integral_mono_on zero_le_one
      ((φ.continuous.pow 2).intervalIntegrable 0 1) intervalIntegrable_const
      fun t _ => pow_le_one₀ φ.nonneg φ.le_one) (by simp)
  refine lt_of_lt_of_le ?_ (le_csSup hbdd ⟨w, hw, hts.trans hsub, hn, rfl⟩)
  have hval : pathPairing (torusFrame (d := 3)) (fun _ => (0, fun _ => 1)) w =
      ∫ t in Icc (0 : ℝ) 1, φ t := by
    simp [pathPairing, fieldInner, w, frameVolume_torusFrame_eq_haar, inner_smul_right]
  rw [hval, setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_]
  · exact φ.integral_pos
  · refine image_eq_zero_of_notMem_tsupport fun hh => ht (Ioo_subset_Icc_self (hsub ?_))
    rwa [φ.tsupport_eq] at hh

/-- A constant form that is one at a single point and zero elsewhere is not tame, since it does
not send smooth fields to smooth fields. -/
theorem not_isTame_spike :
    ¬ IsTame (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      (fun _ : Field (FlatTorus 3) =>
        (({0} : Set (FlatTorus 3)).indicator fun _ => Pi.single 2 1, 0)) := by
  intro hq
  have h := (hq.smooth 0 0 ⟨contMDiff_const, contMDiff_const⟩).1.continuous
  have h2 : Continuous (({0} : Set (FlatTorus 3)).indicator fun _ => (1 : ℝ)) := by
    refine ((continuous_apply (2 : Fin 3)).comp
      (h.comp (continuous_const (y := (0 : Fin 0 → ℝ)).prodMk continuous_id))).congr fun y => ?_
    by_cases hy : y = 0 <;> simp [hy]
  have hopen : IsOpen ({0} : Set (FlatTorus 3)) := by
    convert (isOpen_Ioi (a := (1 / 2 : ℝ))).preimage h2 using 1
    ext y
    by_cases hy : y = 0 <;> simp [hy]
    norm_num
  have : PreconnectedSpace (FlatTorus 3) :=
    inferInstanceAs (PreconnectedSpace (UnitAddTorus (Fin 3)))
  rcases isClopen_iff.1 ⟨isClosed_singleton, hopen⟩ with h0 | h0
  · exact singleton_ne_empty _ h0
  · have hmem : (fun _ => ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) : FlatTorus 3) ∈
        ({0} : Set (FlatTorus 3)) := h0 ▸ mem_univ _
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1
      (congrFun (mem_singleton_iff.1 hmem) 0)
    simp at hk
    have h4 : (2 : ℤ) * k = 1 := by exact_mod_cast (by rw [hk]; norm_num : (2 : ℝ) * k = 1)
    omega

end Torus

section Equivariance

open Manifold.FlatTorus SeibergWitten

/-- On the torus a tame perturbation is gauge equivariant: the gradient of an invariant
function commutes with the gauge group. -/
theorem IsTame.equivariant_torus {q : Field (FlatTorus 3) → Field (FlatTorus 3)}
    (hq : IsTame (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) q) {g : FlatTorus 3 → ℂ}
    (hg : g ∈ gaugeGroup (FlatTorus 3)) {x : Field (FlatTorus 3)} (hx : IsSmoothField x) :
    q (gaugeField (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) g x) =
      ((q x).1, fun y => spinorSMul (direction (isLocalFrameOn_torusFrame (d := 3))
        (torusFrame 2) y) (g y) ((q x).2 y)) := by
  obtain ⟨f, hf, hd⟩ := hq.exists_gradient
  set n : Fin 3 → ℝ := Pi.single 2 1 with hn
  have hdir : ∀ y : FlatTorus 3,
      direction (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) y = n := fun y => by
    rw [direction_torusFrame_two]
  have hn1 : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by simp [n]
  have hgn : ∀ y, g y ≠ 0 := fun y h => by simpa [h] using hg.2 y
  have hsmul : ∀ {c : FlatTorus 3 → ℂ} {ψ : FlatTorus 3 → ℍ[ℝ]},
      ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ c → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => spinorSMul n (c y) (ψ y) := by
    intro c ψ hc hψ
    have h := contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hψ
      ((Complex.reCLM.smulRight (1 : ℍ[ℝ]) - Complex.imCLM.smulRight (imQ n)).contMDiff.comp hc)
    refine h.congr fun y => ?_
    simp [spinorSMul, ← Quaternion.coe_mul_eq_smul]
  have hinner : ∀ y (a b : ℍ[ℝ]), ⟪spinorSMul n (g y) a, spinorSMul n (g y) b⟫ = ⟪a, b⟫ := by
    intro y a b
    simp only [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
    rw [← spinorSMul_add, norm_spinorSMul hn1 (hg.2 y), norm_spinorSMul hn1 (hg.2 y),
      norm_spinorSMul hn1 (hg.2 y)]
  set he := isLocalFrameOn_torusFrame (d := 3)
  have hgx : IsSmoothField (gaugeField he (torusFrame 2) g x) := by
    refine ⟨?_, ?_⟩
    · refine contMDiff_pi_space.2 fun k => ?_
      have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y =>
          x.1 y k - 2 * (conj (g y) * frameDeriv (torusFrame (d := 3)) k g y).im :=
        ((contMDiff_pi_space.1 hx.1) k).sub (contMDiff_const.mul
          (Complex.imCLM.contMDiff.comp (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℂ)
            ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff.comp hg.1)
            (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k) hg.1))))
      refine h1.congr fun y => ?_
      have hinv : (g y)⁻¹ = conj (g y) :=
        inv_eq_of_mul_eq_one_right (by rw [Complex.mul_conj', hg.2 y]; norm_num)
      simp only [gaugeField, hinv]
    · refine (hsmul hg.1 hx.2).congr fun y => ?_
      simp [gaugeField, hdir]
  have hq' : ∀ z, IsSmoothField z → IsSmoothField (q z) := fun z hz => by
    have h := hq.smooth 0 (fun _ => z) ⟨hz.1.comp contMDiff_snd, hz.2.comp contMDiff_snd⟩
    exact ⟨h.1.comp (contMDiff_const (c := (0 : Fin 0 → ℝ)) |>.prodMk contMDiff_id),
      h.2.comp (contMDiff_const (c := (0 : Fin 0 → ℝ)) |>.prodMk contMDiff_id)⟩
  set p := q (gaugeField he (torusFrame 2) g x)
  set k : Field (FlatTorus 3) :=
    (p.1 - (q x).1, fun y => p.2 y - spinorSMul n (g y) ((q x).2 y)) with hk
  have hks : IsSmoothField k :=
    ⟨(hq' _ hgx).1.sub (hq' x hx).1, (hq' _ hgx).2.sub (hsmul hg.1 (hq' x hx).2)⟩
  set h : Field (FlatTorus 3) := (k.1, fun y => spinorSMul n (g y)⁻¹ (k.2 y)) with hh
  have hhs : IsSmoothField h :=
    ⟨hks.1, hsmul ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff.comp hg.1 |>.congr fun y =>
      (inv_eq_of_mul_eq_one_right (by rw [Complex.mul_conj', hg.2 y]; norm_num) : (g y)⁻¹ =
        conj (g y))) hks.2⟩
  have hkh : ∀ y, spinorSMul n (g y) (h.2 y) = k.2 y := fun y => by
    simp only [h]
    rw [spinorSMul_spinorSMul hn1, inv_mul_cancel₀ (hgn y)]
    first
      | (simp [SeibergWitten.spinorSMul]; done)
      | (ext <;> simp [SeibergWitten.spinorSMul, SeibergWitten.imQ])
  have hline : ∀ s : ℝ, gaugeField he (torusFrame 2) g (x + s • h) =
      gaugeField he (torusFrame 2) g x + s • k := fun s => by
    refine Prod.ext (funext fun y => funext fun i => ?_) (funext fun y => ?_)
    · simp [gaugeField, h]
      ring
    · simp [gaugeField, hdir, spinorSMul_add, spinorSMul_smul, hkh]
  have h1 := hd _ k hgx hks
  have h2 := hd x h hx hhs
  have heq : (fun s : ℝ => f (x + s • h)) = fun s =>
      f (gaugeField he (torusFrame 2) g x + s • k) := funext fun s => by
    rw [← hline, hf g hg _ (isSmoothField_line hx hhs s)]
  rw [heq] at h2
  have hpair : fieldInner (torusFrame (d := 3)) p k = fieldInner (torusFrame (d := 3)) (q x) h :=
    h1.unique h2
  have hsplit : ∀ y, (⟪p.2 y, k.2 y⟫ + 1 / 4 * ∑ i, p.1 y i * k.1 y i) -
      (⟪(q x).2 y, h.2 y⟫ + 1 / 4 * ∑ i, (q x).1 y i * h.1 y i) =
      ‖k.2 y‖ ^ 2 + 1 / 4 * ∑ i, k.1 y i ^ 2 := fun y => by
    rw [← hinner y ((q x).2 y) (h.2 y), hkh, ← real_inner_self_eq_norm_sq]
    simp only [k, h, inner_sub_left, Pi.sub_apply, Fin.sum_univ_three]
    ring
  let F : FlatTorus 3 → ℝ := fun y => ‖k.2 y‖ ^ 2 + 1 / 4 * ∑ i, k.1 y i ^ 2
  have hF : Continuous F := (hks.2.continuous.norm.pow 2).add (continuous_const.mul
    (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hks.1.continuous).pow 2))
  have hc : ∀ {a b : Field (FlatTorus 3)}, IsSmoothField a → IsSmoothField b →
      Integrable (fun y => ⟪a.2 y, b.2 y⟫ + 1 / 4 * ∑ i, a.1 y i * b.1 y i) (haar 3) :=
    fun {a b} ha hb => ((ha.2.continuous.inner hb.2.continuous).add (continuous_const.mul
      (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp ha.1.continuous).mul
        ((continuous_apply i).comp hb.1.continuous)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint : ∫ y, F y ∂haar 3 = 0 := by
    have := sub_eq_zero.2 hpair
    simp only [fieldInner, frameVolume_torusFrame_eq_haar] at this
    rw [← integral_sub (hc (hq' _ hgx) hks) (hc (hq' x hx) hhs)] at this
    rw [← this]
    exact integral_congr_ae (ae_of_all _ fun y => (hsplit y).symm)
  have : (haar 3).IsOpenPosMeasure := by
    have hc : (AddCircle.haarAddCircle : Measure UnitAddCircle).IsOpenPosMeasure := inferInstance
    unfold haar
    exact Measure.pi.isOpenPosMeasure _
  have h0 : F = fun _ => 0 := Continuous.ae_eq_iff_eq (haar 3) hF continuous_const |>.1
    ((integral_eq_zero_iff_of_nonneg (fun y => by positivity)
      (hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).1 hint)
  refine Prod.ext (funext fun y => funext fun i => ?_) (funext fun y => ?_)
  · have hy := congrFun h0 y
    simp only [F, Fin.sum_univ_three] at hy
    have h3 : k.1 y i = 0 := by
      fin_cases i <;> simp <;> nlinarith [sq_nonneg (k.1 y 0), sq_nonneg (k.1 y 1),
        sq_nonneg (k.1 y 2), sq_nonneg ‖k.2 y‖]
    simpa [k, sub_eq_zero] using h3
  · have hy := congrFun h0 y
    simp only [F, Fin.sum_univ_three] at hy
    have h3 : ‖k.2 y‖ = 0 := by
      nlinarith [sq_nonneg (k.1 y 0), sq_nonneg (k.1 y 1), sq_nonneg (k.1 y 2),
        norm_nonneg (k.2 y)]
    simpa [k, sub_eq_zero, hdir] using h3

end Equivariance

section Potential

variable [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y]

omit [T2Space Y] in
/-- The scalar product is bounded by the product of the norms of order zero. -/
theorem abs_fieldInner_le (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {a b : Field Y} (ha : IsSmoothField a) (hb : IsSmoothField b) :
    |fieldInner e a b| ≤ fieldNorm e 0 a * fieldNorm e 0 b := by
  have hloc := isLocallyFiniteMeasure_frameVolume he
  have hint : ∀ {f : Y → ℝ}, Continuous f → Integrable f (frameVolume e) := fun hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let N : Field Y → Y → ℝ := fun x y => ‖x.2 y‖ ^ 2 + ∑ i, x.1 y i ^ 2
  have hN : ∀ {x : Field Y}, IsSmoothField x → Integrable (N x) (frameVolume e) := fun hx =>
    hint ((hx.2.continuous.norm.pow 2).add
      (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hx.1.continuous).pow 2))
  let P : Y → ℝ := fun y => ⟪a.2 y, b.2 y⟫ + 1 / 4 * ∑ i, a.1 y i * b.1 y i
  have hP : Continuous P := (ha.2.continuous.inner hb.2.continuous).add (continuous_const.mul
    (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp ha.1.continuous).mul
      ((continuous_apply i).comp hb.1.continuous)))
  have hp : ∀ (t : ℝ) (y : Y), 2 * t * |P y| ≤ t ^ 2 * N a y + N b y := fun t y => by
    have h1 := abs_real_inner_le_norm (a.2 y) (b.2 y)
    have h2 : |P y| ≤ ‖a.2 y‖ * ‖b.2 y‖ + 1 / 4 * ∑ i, |a.1 y i| * |b.1 y i| := by
      refine (abs_add_le _ _).trans (add_le_add h1 ?_)
      rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1 / 4)]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_))
        (by norm_num)
      exact Finset.sum_congr rfl fun i _ => abs_mul _ _
    by_cases ht : 0 ≤ t
    · refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
      simp only [N, Fin.sum_univ_three]
      nlinarith [sq_nonneg (t * ‖a.2 y‖ - ‖b.2 y‖), sq_nonneg (t * |a.1 y 0| - |b.1 y 0|),
        sq_nonneg (t * |a.1 y 1| - |b.1 y 1|), sq_nonneg (t * |a.1 y 2| - |b.1 y 2|),
        sq_abs (a.1 y 0), sq_abs (a.1 y 1), sq_abs (a.1 y 2), sq_abs (b.1 y 0), sq_abs (b.1 y 1),
        sq_abs (b.1 y 2), sq_nonneg (a.1 y 0), sq_nonneg (a.1 y 1), sq_nonneg (a.1 y 2),
        sq_nonneg (b.1 y 0), sq_nonneg (b.1 y 1), sq_nonneg (b.1 y 2)]
    · have h3 : 2 * t * |P y| ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _)
      have h4 : ∀ x : Field Y, 0 ≤ N x y := fun x => add_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun i _ => sq_nonneg _)
      nlinarith [h4 a, h4 b, sq_nonneg t]
  set I := ∫ y, |P y| ∂frameVolume e with hI
  have hI0 : 0 ≤ I := integral_nonneg fun y => abs_nonneg _
  have hq : ∀ t : ℝ, 0 ≤ fieldNorm e 0 a ^ 2 * (t * t) + -(2 * I) * t + fieldNorm e 0 b ^ 2 := by
    intro t
    have h := integral_mono ((hint hP.abs).const_mul (2 * t))
      (((hN ha).const_mul (t ^ 2)).add (hN hb)) (hp t)
    rw [integral_const_mul, integral_add' ((hN ha).const_mul (t ^ 2)) (hN hb),
      integral_const_mul, ← hI] at h
    rw [fieldNorm_zero_sq, fieldNorm_zero_sq]
    simp only [N] at h
    linarith
  have hd := discrim_le_zero hq
  rw [discrim] at hd
  refine abs_integral_le_integral_abs.trans ?_
  have ha0 : 0 ≤ fieldNorm e 0 a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ fieldNorm e 0 b := Real.sqrt_nonneg _
  change I ≤ _
  nlinarith [mul_nonneg ha0 hb0]

/-- The function of which a tame perturbation is the gradient is continuous. -/
theorem IsTame.tendsto_gradient {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} (hq : IsTame he u q)
    {f : Field Y → ℝ} (hf : ∀ x h, IsSmoothField x → IsSmoothField h →
      HasDerivAt (fun s : ℝ => f (x + s • h)) (fieldInner e (q x) h) 0)
    {x : Field Y} (hx : IsSmoothField x) {z : ℕ → Field Y} (hz : ∀ i, IsSmoothField (z i))
    (hlim : Filter.Tendsto (fun i => fieldNorm e 0 (z i - x)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun i => f (z i)) Filter.atTop (nhds (f x)) := by
  have hloc := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨C, hC⟩ := hq.linear_bound
  have hq' : ∀ w, IsSmoothField w → IsSmoothField (q w) := fun w hw => by
    have h := hq.smooth 0 (fun _ => w) ⟨hw.1.comp contMDiff_snd, hw.2.comp contMDiff_snd⟩
    exact ⟨h.1.comp (contMDiff_const (c := (0 : Fin 0 → ℝ)) |>.prodMk contMDiff_id),
      h.2.comp (contMDiff_const (c := (0 : Fin 0 → ℝ)) |>.prodMk contMDiff_id)⟩
  have hint : ∀ {g : Y → ℝ}, Continuous g → Integrable g (frameVolume e) := fun hg =>
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set D := √(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e)
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have key : ∀ i, |f (z i) - f x| ≤
      (|C| * (2 * D + 2 * fieldNorm e 0 (z i - x) + 1)) * fieldNorm e 0 (z i - x) := by
    intro i
    set d := z i - x with hd0
    have hd : IsSmoothField d := ⟨(hz i).1.sub hx.1, (hz i).2.sub hx.2⟩
    have hs : ∀ s : ℝ, IsSmoothField (x + s • d) := isSmoothField_line hx hd
    have hder : ∀ s : ℝ, HasDerivAt (fun t : ℝ => f (x + t • d))
        (fieldInner e (q (x + s • d)) d) s := fun s => by
      have h1 : HasDerivAt (fun t : ℝ => f (x + s • d + t • d))
          (fieldInner e (q (x + s • d)) d) (s - s) := by
        rw [sub_self]; exact hf _ _ (hs s) hd
      refine (h1.comp_sub_const s s).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ?_)
      show f (x + t • d) = f (x + s • d + (t - s) • d)
      rw [add_assoc, ← add_smul, add_sub_cancel]
    obtain ⟨s, hs01, hs'⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => f (x + t • d)) _
      zero_lt_one (fun t _ => (hder t).continuousAt.continuousWithinAt) (fun t _ => hder t)
    have hzi : x + d = z i := by simp [d]
    simp only [one_smul, zero_smul, add_zero, sub_zero, div_one, hzi] at hs'
    rw [← hs']
    refine (abs_fieldInner_le he (hq' _ (hs s)) hd).trans
      (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    refine (hC _ (hs s)).trans ?_
    have hb : √(∫ y, ‖(x + s • d).2 y‖ ^ 2 ∂frameVolume e) ≤ 2 * D + 2 * fieldNorm e 0 d := by
      have hd2 : Integrable (fun y => ‖d.2 y‖ ^ 2) (frameVolume e) :=
        hint (hd.2.continuous.norm.pow 2)
      have hx2 : Integrable (fun y => ‖x.2 y‖ ^ 2) (frameVolume e) :=
        hint (hx.2.continuous.norm.pow 2)
      have hle : ∫ y, ‖(x + s • d).2 y‖ ^ 2 ∂frameVolume e ≤
          2 * D ^ 2 + 2 * fieldNorm e 0 d ^ 2 := by
        rw [Real.sq_sqrt (integral_nonneg fun y => sq_nonneg _), fieldNorm_zero_sq,
          ← integral_const_mul, ← integral_const_mul]
        have hN : Integrable (fun y => ‖d.2 y‖ ^ 2 + ∑ i, d.1 y i ^ 2) (frameVolume e) :=
          hint ((hd.2.continuous.norm.pow 2).add (continuous_finsetSum _ fun i _ =>
            ((continuous_apply i).comp hd.1.continuous).pow 2))
        rw [← integral_add (hx2.const_mul 2) (hN.const_mul 2)]
        refine integral_mono (hint ((hs s).2.continuous.norm.pow 2))
          ((hx2.const_mul 2).add (hN.const_mul 2)) fun y => ?_
        have h1 : ‖(x + s • d).2 y‖ ≤ ‖x.2 y‖ + ‖d.2 y‖ := by
          refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
          rw [Prod.smul_snd, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hs01.1.le]
          exact mul_le_of_le_one_left (norm_nonneg _) hs01.2.le
        have h2 : 0 ≤ ∑ i, d.1 y i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
        have h3 := norm_nonneg ((x + s • d).2 y)
        nlinarith [sq_nonneg (‖x.2 y‖ - ‖d.2 y‖)]
      have hn : 0 ≤ fieldNorm e 0 d := Real.sqrt_nonneg _
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity, by nlinarith⟩
    have h0 : 0 ≤ √(∫ y, ‖(x + s • d).2 y‖ ^ 2 ∂frameVolume e) := Real.sqrt_nonneg _
    calc C * (√(∫ y, ‖(x + s • d).2 y‖ ^ 2 ∂frameVolume e) + 1)
        ≤ |C| * (√(∫ y, ‖(x + s • d).2 y‖ ^ 2 ∂frameVolume e) + 1) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
      _ ≤ |C| * (2 * D + 2 * fieldNorm e 0 d + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun i => norm_nonneg _) key ?_
  simpa using ((((hlim.const_mul 2).const_add (2 * D)).add_const 1).const_mul |C|).mul hlim

end Potential

section Orbits

variable [MeasurableSpace Y] [BorelSpace Y]

/-- The scalar product is invariant under the gauge group, which acts on variations through the
spinor alone. -/
theorem fieldInner_gauge (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {u : (x : Y) → TangentSpace (𝓡 3) x} (hu0 : ∀ y, u y ≠ 0) {g : Y → ℂ}
    (hg : g ∈ gaugeGroup Y) (a b : Field Y) :
    fieldInner e
        (a.1, fun y => SeibergWitten.spinorSMul (SeibergWitten.direction he u y) (g y) (a.2 y))
        (b.1, fun y => SeibergWitten.spinorSMul (SeibergWitten.direction he u y) (g y) (b.2 y)) =
      fieldInner e a b := by
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have h : ∀ p, ‖SeibergWitten.spinorSMul (SeibergWitten.direction he u y) (g y) p‖ = ‖p‖ :=
    SeibergWitten.norm_spinorSMul (SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 y)) (hg.2 y)
  have hab : ⟪SeibergWitten.spinorSMul (SeibergWitten.direction he u y) (g y) (a.2 y),
      SeibergWitten.spinorSMul (SeibergWitten.direction he u y) (g y) (b.2 y)⟫ =
        ⟪a.2 y, b.2 y⟫ := by
    rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
    simp only [SeibergWitten.spinorSMul, ← add_mul] at h ⊢
    simp only [h]
  simp only [hab]

/-- The gradient of the Chern-Simons-Dirac functional is orthogonal to the orbits of the gauge
group. -/
theorem fieldInner_gradient_orbit [T2Space Y] [CompactSpace Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {u : (x : Y) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y)))
    (hu0 : ∀ y, u y ≠ 0) {x : Field Y} (hx : IsSmoothField x) {f : Y → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) :
    fieldInner e (gradient he u 0 x) (fun y k => -2 * frameDeriv e k f y, fun y =>
      f y • SeibergWitten.spinorSMul (SeibergWitten.direction he u y) Complex.I (x.2 y)) = 0 := by
  have hdir := SeibergWitten.contMDiff_direction he u hu hu0
  have hsq := fun y => SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 y)
  have hort := fun (i : Fin 3) (y : Y) =>
    unit_mul_frameDeriv e (hdir.mdifferentiableAt (x := y) (by simp)) hsq i
  have h := SeibergWitten.integral_configurationPairing_seibergWittenAt_gaugeDirectionField
    (η := 0) he (SeibergWitten.contMDiff_direction he u hu hu0)
    (fun y => SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 y))
    (fun i y => by
      have h := hort i y
      first
        | (simp only [dotProduct, Fin.sum_univ_three]
           linarith)
        | linarith
        | (have hcomp : ∀ j : Fin 3, frameDeriv e i (fun z => SeibergWitten.direction he u z j) y =
               (frameDeriv e i (SeibergWitten.direction he u) y) j := fun j =>
             frameDeriv_clm_comp e i
               (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j)
               (hdir.mdifferentiableAt (x := y) (by simp))
           simp only [dotProduct, Fin.sum_univ_three, hcomp]
           linarith))
    (fun k => by simp) (f := fun y => ((2 : ℝ) • x.2 y, x.1 y))
    (((((2 : ℝ) • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hx.2).prodMk_space hx.1).of_le
      (by simp)) hf
  replace h := h.trans (show _ = (0 : ℝ) by simp)
  rw [← mul_right_inj' (four_ne_zero (α := ℝ)), mul_zero, fieldInner, ← integral_const_mul]
  refine (integral_congr_ae (ae_of_all _ fun y => ?_)).trans h
  rw [seibergWittenAt_two_smul he u x y (hx.1.mdifferentiableAt (by simp))
    (hx.2.mdifferentiableAt (by simp))]
  simp only [SeibergWitten.configurationPairing, SeibergWitten.gaugeDirectionField,
    SeibergWitten.spinorSMul, Quaternion.inner_def, dotProduct, Fin.sum_univ_three]
  simp
  ring

end Orbits

section Scaling

variable {X : Type*}

/-- The first derivative of a multiple of the spinor is that multiple. -/
theorem fieldDerivative_scale_one (r : ℝ) (hs : Fin 1 → Field X) (x : Field X) :
    fieldDerivative (fun v : Field X => (0, r • v.2)) hs x = (0, r • (hs 0).2) := by
  refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
  · simp [fieldDerivative]
  · show deriv (fun s : ℝ => (r • (x + s • hs 0).2) y) 0 = (r • (hs 0).2) y
    have h : (fun s : ℝ => (r • (x + s • hs 0).2) y) =
        fun s => r • x.2 y + s • (r • (hs 0).2 y) := by
      funext s
      simp [smul_smul, mul_comm]
    rw [h, deriv_const_add, deriv_smul_const differentiableAt_id]
    simp

/-- The higher derivatives of a multiple of the spinor vanish. -/
theorem fieldDerivative_scale_two (r : ℝ) {m : ℕ} (hs : Fin (m + 2) → Field X) (x : Field X) :
    fieldDerivative (fun v : Field X => (0, r • v.2)) hs x = 0 := by
  induction m generalizing x with
  | zero =>
    refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
    · show deriv (fun s : ℝ => (fieldDerivative _ (Fin.tail hs) (x + s • hs 0)).1 y) 0 = 0
      simp [fieldDerivative_scale_one]
    · show deriv (fun s : ℝ => (fieldDerivative _ (Fin.tail hs) (x + s • hs 0)).2 y) 0 = 0
      simp [fieldDerivative_scale_one]
  | succ m ih =>
    refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
    · show deriv (fun s : ℝ => (fieldDerivative _ (Fin.tail hs) (x + s • hs 0)).1 y) 0 = 0
      simp [ih]
    · show deriv (fun s : ℝ => (fieldDerivative _ (Fin.tail hs) (x + s • hs 0)).2 y) 0 = 0
      simp [ih]

variable [MeasurableSpace Y] [BorelSpace Y]

/-- A multiple of the spinor is continuous from `L²_k` to `L²_k` on the cylinder. -/
theorem extendsContinuously_scale_zero [CompactSpace Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (r : ℝ) (k : ℕ)
    (σ : Fin 0 → (ℝ → Field Y) → ℝ) :
    ExtendsContinuously e (fun v : Field Y => (0, r • v.2)) k σ (pathNormNat e k) := by
  refine ⟨fun z _ => ⟨pathNormNat e k fun t => (0, r • (z t).2), fun hs _ =>
    le_of_eq (by simp only [Finset.prod_of_isEmpty, mul_one]; rfl)⟩, fun z hz hc ε hε => ?_⟩
  have hc' := hc.const_mul |r|
  rw [mul_zero] at hc'
  filter_upwards [hc'.eventually_lt_const hε] with p hp hs _
  have hw : IsSmoothFamily (z p.1 - z p.2) := ⟨(hz _).1.sub (hz _).1, (hz _).2.sub (hz _).2⟩
  have h : slicewiseDerivative (fun v : Field Y => (0, r • v.2)) hs (z p.1) -
      slicewiseDerivative (fun v : Field Y => (0, r • v.2)) hs (z p.2) =
      fun t => (0, r • ((z p.1 - z p.2) t).2) := by
    funext t
    simp [slicewiseDerivative, fieldDerivative, smul_sub]
  rw [h, Finset.prod_of_isEmpty, mul_one]
  exact ((pathNormNat_scale_le he r hw k).trans_lt hp).le

/-- The derivatives of a multiple of the spinor extend continuously for norms that shrink with
it. -/
theorem extendsContinuously_scale_succ (r : ℝ) (k : ℕ) {m : ℕ}
    (σ : Fin (m + 1) → (ℝ → Field Y) → ℝ) (hσ : ∀ i h, 0 ≤ σ i h) (l : (ℝ → Field Y) → ℝ)
    (hl : l 0 = 0)
    (h1 : ∀ h : ℝ → Field Y, IsSmoothFamily h → l (fun t => (0, r • (h t).2)) ≤ |r| * σ 0 h) :
    ExtendsContinuously e (fun v : Field Y => (0, r • v.2)) k σ l := by
  have hC : ∀ z z' : ℝ → Field Y, ∀ hs : Fin (m + 1) → ℝ → Field Y,
      slicewiseDerivative (fun v : Field Y => (0, r • v.2)) hs z =
        slicewiseDerivative (fun v : Field Y => (0, r • v.2)) hs z' := fun z z' hs => by
    funext t
    cases m <;> simp [slicewiseDerivative, fieldDerivative_scale_one, fieldDerivative_scale_two]
  refine ⟨fun z _ => ⟨|r|, fun hs hhs => ?_⟩,
    fun z _ _ ε hε => Filter.Eventually.of_forall fun p hs _ => ?_⟩
  · cases m with
    | zero =>
      rw [show slicewiseDerivative (fun v : Field Y => (0, r • v.2)) hs z =
        fun t => (0, r • (hs 0 t).2) from funext fun t => fieldDerivative_scale_one r _ _,
        Fin.prod_univ_one]
      exact h1 (hs 0) (hhs 0)
    | succ m =>
      rw [show slicewiseDerivative (fun v : Field Y => (0, r • v.2)) hs z = 0 from
        funext fun t => fieldDerivative_scale_two r _ _, hl]
      exact mul_nonneg (abs_nonneg r) (Finset.prod_nonneg fun i _ => hσ i _)
  · rw [hC (z p.1) (z p.2) hs, sub_self, hl]
    exact mul_nonneg hε.le (Finset.prod_nonneg fun i _ => hσ i _)

open Manifold.FlatTorus in
/-- Every multiple of the spinor, the gradient of the multiple `r / 2` of the squared `L²` norm
of the spinor, is a tame perturbation on the flat torus. -/
theorem isTame_scale (r : ℝ) :
    IsTame (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      (fun v : Field (FlatTorus 3) => (0, r • v.2)) := by
  have he := isLocalFrameOn_torusFrame (d := 3)
  have hint : ∀ {G : FlatTorus 3 → ℝ}, Continuous G →
      Integrable G (frameVolume (torusFrame (d := 3))) := fun hG => integrable_frameVolume he hG
  refine
    { exists_gradient := ⟨fun v => r / 2 *
        ∫ y, ‖v.2 y‖ ^ 2 ∂frameVolume (torusFrame (d := 3)), ?_, ?_⟩
      smooth := fun n z hz => ⟨contMDiff_const,
        (contMDiff_const (I := 𝓘(ℝ, Fin n → ℝ).prod (𝓡 3)) (I' := 𝓘(ℝ, ℝ)) (c := r)).smul hz.2⟩
      smooth_sobolev := fun k _ m => ?_
      continuous_sobolev := fun j _ => extendsContinuously_scale_zero he r j _
      derivative_sobolev := fun k _ j _ m => extendsContinuously_scale_succ r k _
        (Fin.cases (pathNormNat_nonneg _) fun _ => pathNormNat_nonneg _) _ (pathNormNat_zero _)
        fun h hh => by simpa using pathNormNat_scale_le he r hh j
      derivative_sobolev_dual := fun k _ j _ m => extendsContinuously_scale_succ r k _
        (Fin.cases (dualPathNorm_nonneg _) fun _ => pathNormNat_nonneg _) _ (dualPathNorm_zero _)
        fun h hh => by simpa using dualPathNorm_scale_le he r hh j
      linear_bound := ⟨|r|, fun x _ => ?_⟩
      covariant_bound := fun c₀ a₀ hc₀ ha₀ => exists_covariantNormSq_scale_le r c₀ a₀ hc₀ ha₀
      continuous_slice := fun x hx hc => ?_
      derivative_slice := fun x _ => ⟨|r|, fun h hh => ?_⟩
      derivative_slice_continuous := fun x _ _ ε hε => Filter.Eventually.of_forall fun p h _ => by
        rw [fieldDerivative_scale_one, fieldDerivative_scale_one, sub_self, fieldNorm_zero]
        exact mul_nonneg hε.le (Real.sqrt_nonneg _) }
  · intro g hg v _
    have h : ∀ y, ‖(gaugeField he (torusFrame 2) g v).2 y‖ = ‖v.2 y‖ := fun y => by
      simp only [gaugeField, SeibergWitten.direction_torusFrame_two]
      exact SeibergWitten.norm_spinorSMul (by simp) (hg.2 y) _
    simp only [h]
  · intro x h hx hh
    have i1 := hint (hx.2.continuous.norm.fun_pow 2)
    have i2 := hint (hh.2.continuous.norm.fun_pow 2)
    have i3 : Integrable (fun y => ⟪x.2 y, h.2 y⟫) (frameVolume (torusFrame (d := 3))) :=
      hint (hx.2.continuous.inner hh.2.continuous)
    have heq : (fun s : ℝ => r / 2 *
        ∫ y, ‖(x + s • h).2 y‖ ^ 2 ∂frameVolume (torusFrame (d := 3))) = fun s : ℝ => r / 2 *
        ((∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume (torusFrame (d := 3))) +
          s * (2 * ∫ y, ⟪x.2 y, h.2 y⟫ ∂frameVolume (torusFrame (d := 3))) +
          s * s * ∫ y, ‖h.2 y‖ ^ 2 ∂frameVolume (torusFrame (d := 3))) := by
      funext s
      congr 1
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
        ← integral_add i1 ((i3.const_mul 2).const_mul s),
        ← integral_add (i1.fun_add ((i3.const_mul 2).const_mul s)) (i2.const_mul (s * s))]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply]
      rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    rw [heq]
    refine (((((hasDerivAt_id (0 : ℝ)).mul_const _).const_add _).add
      (((hasDerivAt_id (0 : ℝ)).fun_mul (hasDerivAt_id 0)).mul_const _)).const_mul _).congr_deriv ?_
    simp only [fieldInner, id_eq, mul_zero, zero_mul, add_zero, one_mul, Pi.zero_apply,
      Pi.smul_apply, inner_smul_left, Finset.sum_const_zero, RCLike.conj_to_real]
    rw [integral_const_mul]
    ring
  · cases m with
    | zero => exact extendsContinuously_scale_zero he r k _
    | succ m =>
      exact extendsContinuously_scale_succ r k _ (fun _ => pathNormNat_nonneg _) _
        (pathNormNat_zero _) fun h hh => pathNormNat_scale_le he r hh k
  · have hn : fieldNorm (torusFrame (d := 3)) 0 ((0, r • x.2) : Field (FlatTorus 3)) =
        |r| * √(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume (torusFrame (d := 3))) := by
      simp only [fieldNorm, derivNormSq, zero_add, Finset.sum_range_one]
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg r), ← integral_const_mul]
      simp [norm_smul, mul_pow]
    rw [hn]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg r)
  · refine squeeze_zero (fun p => Real.sqrt_nonneg _) (fun p => ?_)
      (by simpa using hc.const_mul |r|)
    rw [show ((0, r • (x p.1).2) : Field (FlatTorus 3)) - (0, r • (x p.2).2) =
      (0, r • (x p.1 - x p.2).2) by simp [smul_sub]]
    exact fieldNorm_scale_le he r ⟨(hx _).1.sub (hx _).1, (hx _).2.sub (hx _).2⟩ zero_le_one
  · rw [fieldDerivative_scale_one]
    exact fieldNorm_scale_le he r hh zero_le_one

open Manifold.FlatTorus in
/-- A non-zero multiple of the spinor has no bound independent of the field. -/
theorem not_bounded_scale {r : ℝ} (hr : r ≠ 0) :
    ¬ ∃ C, ∀ x : Field (FlatTorus 3), IsSmoothField x →
      fieldNorm (torusFrame (d := 3)) 0 (0, r • x.2) ≤ C := by
  rintro ⟨C, hC⟩
  have h := hC (0, fun _ => ((|C| + 1) / r) • (1 : ℍ[ℝ])) ⟨contMDiff_const, contMDiff_const⟩
  have hn : fieldNorm (torusFrame (d := 3)) 0
      ((0, r • fun _ => ((|C| + 1) / r) • (1 : ℍ[ℝ])) : Field (FlatTorus 3)) = |C| + 1 := by
    simp [fieldNorm, derivNormSq, norm_smul, smul_smul, mul_div_cancel₀ _ hr, frameVolume_torusFrame_eq_haar,
      abs_of_nonneg (by positivity : 0 ≤ |C| + 1), Real.sqrt_sq (by positivity : 0 ≤ |C| + 1)]
  rw [hn] at h
  linarith [le_abs_self C]

end Scaling

end MonopoleFloer

end
