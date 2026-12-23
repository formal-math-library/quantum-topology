/-
The Seiberg-Witten equations in components, on the flat three-torus and the half-turn manifold.
-/
import Canon.Lemmas.SeibergWitten.TorusGaugeFixing
import Canon.Lemmas.SeibergWitten.HalfTurnSymbol
import Canon.Lemmas.SeibergWitten.PillowField

/-!
# The Seiberg-Witten equations in components

A configuration is a monopole (`SeibergWitten.IsMonopole`) exactly when it solves the two
equations `D_A ψ = 0` and `∗(F_A + i η) = (1/2) q(ψ)` almost everywhere, the second one in its
three components in the frame.  This file proves this and evaluates the three terms of the
equations in two models.

* `SeibergWitten.isMonopole_iff_dirac_eq_zero_and_curvature_add_eq`: the two equations.
* `SeibergWitten.dirac_torusFrame`, `SeibergWitten.curvature_torusFrame`,
  `SeibergWitten.quadratic_im_torusFrame`: the Dirac operator, the curvature and the quadratic
  map on the flat three-torus, for the spin-c structure of the third coordinate field.
* `SeibergWitten.direction_torusFrame_twisting`, `SeibergWitten.dirac_torusFrame_twisting`,
  `SeibergWitten.curvature_torusFrame_twisting`: the same on the flat three-torus for the spin-c
  structure of the field `cos (2 π q₂) e 0 + sin (2 π q₂) e 1`, whose direction `n` turns along
  the third coordinate; the term `-(1/2) ψ (e 2 n) n` of the connection on spinors is `π ψ k`.
* `SeibergWitten.curvature_halfTurnFrame`: the curvature on the half-turn manifold, for the
  spin-c structure of a field of the twisted frame; there the gauge field `A₀ + i a` with
  constant `a` has the curvature `-a ([e i, e j])`, which does not vanish.
* `SeibergWitten.dirac_halfTurnFrame_one`: the Dirac operator on the half-turn manifold, for the
  spin-c structure of the second field of the twisted frame; the spin connection of the frame
  contributes the term `-π ψ`.
-/

open Set Quaternion Manifold MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace SeibergWitten

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- A configuration is a monopole exactly when, almost everywhere, `D_A ψ = 0` and
`∗(F_A + i η) = (1/2) q(ψ)`, the second equation in its three components in the frame. -/
theorem isMonopole_iff_dirac_eq_zero_and_curvature_add_eq (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (c : Configuration he) :
    IsMonopole he u η c ↔ ∀ᵐ x ∂frameVolume e,
      dirac he u x (c.1 x).1.2 (c.1 x).1.1 (fun i => ((c.1 x).2 i).1) = 0 ∧
      ∀ k : Fin 3, curvature he u x (c.1 x).1.2 (fun i => ((c.1 x).2 i).2) (k + 1) (k + 2)
          + η x ![e (k + 1) x, e (k + 2) x] =
        (1 / 2) * (quadratic (direction he u x) (c.1 x).1.1 (Pi.single k 1)).im := by
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [seibergWittenAt, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, funext_iff,
    Pi.zero_apply, sub_eq_zero]
  exact and_congr Iff.rfl (forall_congr' fun k => eq_comm)

end General

section Torus

open Manifold.FlatTorus

/-- The Dirac operator of the flat three-torus for the spin-c structure of the third coordinate
field. -/
theorem dirac_torusFrame (q : FlatTorus 3) (a : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (dψ : Fin 3 → ℍ[ℝ]) :
    dirac (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) q a ψ dψ =
      ∑ i, imQ (Pi.single i 1) * (dψ i - (a i / 2) • (ψ * imQ (Pi.single 2 1))) := by
  have hd := direction_torusFrame_two
  have hfd : ∀ i, frameDeriv (torusFrame (d := 3)) i
      (fun _ : FlatTorus 3 => imQ (Pi.single 2 1 : Fin 3 → ℝ)) q = 0 :=
    fun i => frameDeriv_torusFrame_const i _ q
  simp only [dirac, spinorDeriv, hd, hfd, spinCoeff_torusFrame, clifford]
  simp

/-- On the flat three-torus, for the spin-c structure of a coordinate field, the curvature of
the gauge field `A₀ + i a` is the exterior derivative of `a`. -/
theorem curvature_torusFrame (j : Fin 3) (q : FlatTorus 3) (a : Fin 3 → ℝ)
    (da : Fin 3 → Fin 3 → ℝ) (i l : Fin 3) :
    curvature (isLocalFrameOn_torusFrame (d := 3)) (torusFrame j) q a da i l =
      da i l - da l i := by
  rw [curvature_frame]
  simp [structureFunction_torusFrame]

/-- The quadratic map of the flat three-torus for the spin-c structure of the third coordinate
field, in components. -/
theorem quadratic_im_torusFrame (q : FlatTorus 3) (ψ : ℍ[ℝ]) (k : Fin 3) :
    (quadratic (direction (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) q) ψ
      (Pi.single k 1)).im =
      (1 / 2) * ![2 * (ψ.imI * ψ.imK + ψ.re * ψ.imJ), 2 * (ψ.imJ * ψ.imK - ψ.re * ψ.imI),
        ψ.re ^ 2 - ψ.imI ^ 2 - ψ.imJ ^ 2 + ψ.imK ^ 2] k := by
  rw [direction_torusFrame_two]
  simp only [quadratic, spinorInner, spinorSMul, clifford]
  fin_cases k <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring

variable {u : (q : FlatTorus 3) → TangentSpace (𝓡 3) q}

/-- The direction of the field `cos (2 π q₂) e 0 + sin (2 π q₂) e 1` on the flat three-torus: a
field of unit vectors which turns once in the plane of the first two coordinate fields, along
the third coordinate. -/
theorem direction_torusFrame_twisting
    (hu : ∀ q, u q = (torusPhase (Pi.single 2 1) q).re • torusFrame 0 q +
      (torusPhase (Pi.single 2 1) q).im • torusFrame 1 q) (q : FlatTorus 3) :
    direction (isLocalFrameOn_torusFrame (d := 3)) u q =
      ![(torusPhase (Pi.single 2 1) q).re, (torusPhase (Pi.single 2 1) q).im, 0] := by
  have he := isLocalFrameOn_torusFrame (d := 3)
  have hx : q ∈ (univ : Set (FlatTorus 3)) := mem_univ q
  have hn := torusPhase_re_sq_add_im_sq (Pi.single 2 1) q
  have hcoef : ∀ j, he.coeff j q (u q) =
      ![(torusPhase (Pi.single 2 1) q).re, (torusPhase (Pi.single 2 1) q).im, 0] j := by
    intro j
    rw [hu, map_add, map_smul, map_smul, he.coeff_self hx, he.coeff_self hx]
    fin_cases j <;> simp
  unfold direction
  simp only [hcoef, Fin.sum_univ_three]
  simp [hn]

/-- The derivatives of the direction of the field `cos (2 π q₂) e 0 + sin (2 π q₂) e 1` along
the coordinate fields: `2 π (-sin (2 π q₂), cos (2 π q₂), 0)` along `e 2` and zero along the
other two. -/
theorem frameDeriv_direction_torusFrame_twisting
    (hu : ∀ q, u q = (torusPhase (Pi.single 2 1) q).re • torusFrame 0 q +
      (torusPhase (Pi.single 2 1) q).im • torusFrame 1 q) (i : Fin 3) (q : FlatTorus 3) :
    frameDeriv torusFrame i (direction (isLocalFrameOn_torusFrame (d := 3)) u) q =
      (if i = 2 then 2 * Real.pi else 0) •
        ![-(torusPhase (Pi.single 2 1) q).im, (torusPhase (Pi.single 2 1) q).re, 0] := by
  set L : ℂ →L[ℝ] (Fin 3 → ℝ) :=
    Complex.reCLM.smulRight (Pi.single 0 1 : Fin 3 → ℝ) +
      Complex.imCLM.smulRight (Pi.single 1 1 : Fin 3 → ℝ) with hL
  have hLz : ∀ z : ℂ, L z = ![z.re, z.im, 0] := by
    intro z
    funext j
    fin_cases j <;> simp [hL]
  have hfun : direction (isLocalFrameOn_torusFrame (d := 3)) u =
      fun q => L (torusPhase (Pi.single 2 1) q) := by
    funext q
    rw [direction_torusFrame_twisting hu, hLz]
  have hph : ContDiff ℝ 1 (torusPhase (Pi.single 2 1 : Fin 3 → ℤ) ∘ proj) :=
    (contDiff_torusPhase _).of_le (by simp)
  rw [hfun, frameDeriv_torusFrame_clm_comp L hph, frameDeriv_torusPhase, hLz]
  funext j
  fin_cases i <;> fin_cases j <;> simp

/-- The derivatives along the coordinate fields of the direction of the field
`cos (2 π q₂) e 0 + sin (2 π q₂) e 1`, read as an imaginary quaternion. -/
theorem frameDeriv_imQ_direction_torusFrame_twisting
    (hu : ∀ q, u q = (torusPhase (Pi.single 2 1) q).re • torusFrame 0 q +
      (torusPhase (Pi.single 2 1) q).im • torusFrame 1 q) (i : Fin 3) (q : FlatTorus 3) :
    frameDeriv torusFrame i
        (fun y => imQ (direction (isLocalFrameOn_torusFrame (d := 3)) u y)) q =
      (if i = 2 then 2 * Real.pi else 0) •
        imQ ![-(torusPhase (Pi.single 2 1) q).im, (torusPhase (Pi.single 2 1) q).re, 0] := by
  set L : ℂ →L[ℝ] ℍ[ℝ] :=
    Complex.reCLM.smulRight (imQ (Pi.single 0 1)) +
      Complex.imCLM.smulRight (imQ (Pi.single 1 1)) with hL
  have hLz : ∀ z : ℂ, L z = imQ ![z.re, z.im, 0] := by
    intro z
    ext <;> simp [hL, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  have hfun : (fun y => imQ (direction (isLocalFrameOn_torusFrame (d := 3)) u y)) =
      fun q => L (torusPhase (Pi.single 2 1) q) := by
    funext q
    rw [direction_torusFrame_twisting hu, hLz]
  have hph : ContDiff ℝ 1 (torusPhase (Pi.single 2 1 : Fin 3 → ℤ) ∘ proj) :=
    (contDiff_torusPhase _).of_le (by simp)
  rw [hfun, frameDeriv_torusFrame_clm_comp L hph, frameDeriv_torusPhase, hLz]
  fin_cases i <;> ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]

/-- The field `cos (2 π q₂) e 0 + sin (2 π q₂) e 1` is a smooth vector field without zeros on the
flat three-torus. -/
theorem contMDiff_and_ne_zero_torusFrame_twisting
    (hu : ∀ q, u q = (torusPhase (Pi.single 2 1) q).re • torusFrame 0 q +
      (torusPhase (Pi.single 2 1) q).im • torusFrame 1 q) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        (fun q => (⟨q, u q⟩ : TangentBundle (𝓡 3) (FlatTorus 3))) ∧ ∀ q, u q ≠ 0 := by
  have hre : ContMDiff (𝓡 3) 𝓘(ℝ) ∞
      fun q : FlatTorus 3 => (torusPhase (Pi.single 2 1 : Fin 3 → ℤ) q).re :=
    (contMDiff_iff_contDiff_comp_proj _).2 (Complex.reCLM.contDiff.comp (contDiff_torusPhase _))
  have him : ContMDiff (𝓡 3) 𝓘(ℝ) ∞
      fun q : FlatTorus 3 => (torusPhase (Pi.single 2 1 : Fin 3 → ℤ) q).im :=
    (contMDiff_iff_contDiff_comp_proj _).2 (Complex.imCLM.contDiff.comp (contDiff_torusPhase _))
  refine ⟨?_, fun q h0 => ?_⟩
  · rw [funext hu]
    exact (hre.smul_section (contMDiff_torusFrame 0)).add_section
      (him.smul_section (contMDiff_torusFrame 1))
  · have h1 := direction_torusFrame_twisting hu q
    have h2 : direction (isLocalFrameOn_torusFrame (d := 3)) u q = 0 := by
      funext i
      simp [direction, h0]
    rw [h2] at h1
    have h3 := torusPhase_re_sq_add_im_sq (Pi.single 2 1) q
    have h4 := congrFun h1 0
    have h5 := congrFun h1 1
    simp at h4 h5
    rw [← h4, ← h5] at h3
    norm_num at h3

/-- The Dirac operator of the flat three-torus for the spin-c structure of the field
`cos (2 π q₂) e 0 + sin (2 π q₂) e 1`, with direction `n`: the term `-(1/2) ψ (e 2 n) n` of the
connection on spinors is `π ψ k`. -/
theorem dirac_torusFrame_twisting
    (hu : ∀ q, u q = (torusPhase (Pi.single 2 1) q).re • torusFrame 0 q +
      (torusPhase (Pi.single 2 1) q).im • torusFrame 1 q) (q : FlatTorus 3)
    (a : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (dψ : Fin 3 → ℍ[ℝ]) :
    dirac (isLocalFrameOn_torusFrame (d := 3)) u q a ψ dψ =
      ∑ i, imQ (Pi.single i 1) * (dψ i - (a i / 2) • (ψ *
          imQ ![(torusPhase (Pi.single 2 1) q).re, (torusPhase (Pi.single 2 1) q).im, 0]))
        + Real.pi • (imQ (Pi.single 2 1) * ψ * imQ (Pi.single 2 1)) := by
  have hn := torusPhase_re_sq_add_im_sq (Pi.single 2 1 : Fin 3 → ℤ) q
  generalize hc : (torusPhase (Pi.single 2 1 : Fin 3 → ℤ) q).re = c at hn
  generalize hs : (torusPhase (Pi.single 2 1 : Fin 3 → ℤ) q).im = s at hn
  have hk : imQ ![-s, c, 0] * imQ ![c, s, 0] = -imQ (Pi.single 2 1) := by
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> linarith
  have hterm : ∀ i : Fin 3,
      ψ * ((if i = 2 then 2 * Real.pi else 0) • imQ ![-s, c, 0]) * imQ ![c, s, 0] =
        -((if i = 2 then 2 * Real.pi else 0 : ℝ) • (ψ * imQ (Pi.single 2 1))) := by
    intro i
    rw [mul_smul_comm, smul_mul_assoc, mul_assoc, hk, mul_neg]
    simp
  simp only [dirac, spinorDeriv, frameDeriv_imQ_direction_torusFrame_twisting hu]
  simp only [direction_torusFrame_twisting hu, spinCoeff_torusFrame, clifford, hc, hs, hterm,
    Fin.sum_univ_three]
  ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring

/-- On the flat three-torus, for the spin-c structure of the field
`cos (2 π q₂) e 0 + sin (2 π q₂) e 1`, whose direction depends on one coordinate only, the base
gauge field is flat: the curvature of `A₀ + i a` is the exterior derivative of `a`. -/
theorem curvature_torusFrame_twisting
    (hu : ∀ q, u q = (torusPhase (Pi.single 2 1) q).re • torusFrame 0 q +
      (torusPhase (Pi.single 2 1) q).im • torusFrame 1 q) (q : FlatTorus 3)
    (a : Fin 3 → ℝ) (da : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) :
    curvature (isLocalFrameOn_torusFrame (d := 3)) u q a da i j = da i j - da j i := by
  have hcross : ∀ (r r' : ℝ) (v : Fin 3 → ℝ), crossProduct (r • v) (r' • v) = 0 := by
    intro r r' v
    rw [LinearMap.map_smul₂, LinearMap.map_smul, cross_self, smul_zero, smul_zero]
  unfold curvature
  rw [frameDeriv_direction_torusFrame_twisting hu, frameDeriv_direction_torusFrame_twisting hu,
    hcross]
  simp [structureFunction_torusFrame]

end Torus

section HalfTurn

open Manifold.HalfTurn

/-- On the half-turn manifold, for the spin-c structure of a field of the twisted frame, the
curvature of the gauge field `A₀ + i a` is the exterior derivative of `a`, with the structure
constants of the frame. -/
theorem curvature_halfTurnFrame (j : Fin 3) (Q : HalfTurn) (a : Fin 3 → ℝ)
    (da : Fin 3 → Fin 3 → ℝ) (i l : Fin 3) :
    curvature isLocalFrameOn_frame (frame j) Q a da i l =
      da i l - da l i - ∑ m, structureConst i l m * a m := by
  rw [curvature_frame]
  simp [structureFunction_frame]

/-- The Dirac operator of the half-turn manifold with its twisted frame, for the spin-c structure
of the second frame field.  The frame turns about its first field at the rate `2 π` along that
field, and its spin connection contributes `(1/2) e₀ · (2 π e₀) · ψ = -π ψ`. -/
theorem dirac_halfTurnFrame_one (Q : HalfTurn) (a : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (dψ : Fin 3 → ℍ[ℝ]) :
    dirac isLocalFrameOn_frame (frame 1) Q a ψ dψ =
      ∑ i, imQ (Pi.single i 1) * (dψ i - (a i / 2) • (ψ * imQ (Pi.single 1 1)))
        - Real.pi • ψ := by
  have hd := direction_halfTurnFrame_one
  have hfd : ∀ i, frameDeriv frame i
      (fun _ : HalfTurn => imQ (Pi.single 1 1 : Fin 3 → ℝ)) Q = 0 := by
    intro i
    unfold frameDeriv
    rw [mfderiv_const]
    rfl
  simp only [dirac, spinorDeriv, hd, hfd, spinCoeff_halfTurnFrame, clifford, Fin.sum_univ_three]
  ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring

end HalfTurn

end SeibergWitten
