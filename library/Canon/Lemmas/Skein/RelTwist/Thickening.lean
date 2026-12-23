/-
Thickenings of germs of annuli and Möbius bands along their cores.
-/
import Canon.Lemmas.Skein.RelTwist.Lift
import Canon.Lemmas.Skein.SameBands.MoebiusTube
import Canon.Lemmas.Skein.IsotopyExtension.TwistedThin
import Canon.Lemmas.Skein.MarkedReidemeister.Framed

/-!
# Thickenings of band germs

A *thickening* of a band `g : ℝ × ℝ → M` in an oriented three-manifold is a smooth map
`N : ℝ³ → M` which is the band on the plane of the first two coordinates, preserves orientation
at the points of the first axis, and has the symmetry of the band: it is invariant under the turn
`(s, u, v) ↦ (s + 2π, ε u, ε v)`, with `ε = 1` for an annulus and `ε = -1` for a Möbius band
(`Skein.RelTwist.IsCoreThickening`).  Every band of a germ of a family of annuli and Möbius bands
has one (`Skein.IsTwistedBandGerm.exists_isCoreThickening`).

A thickening gives coordinates near the core in which the band is the plane; other bands with
the same core are compared with it in these coordinates.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

open BallStandard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

namespace RelTwist

/-- The linear map of `ℝ³` which multiplies the first coordinate by `c`. -/
def scaleFst (c : ℝ) : E3 →L[ℝ] E3 :=
  (c • (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ)).smulRight
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
    (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).smulRight
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) +
    (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).smulRight
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))

/-- The coordinates of the image of a point under the scaling of the first coordinate. -/
theorem scaleFst_apply (c : ℝ) (q : E3) : scaleFst c q = !₂[c * q 0, q 1, q 2] := by
  ext j
  fin_cases j <;> simp [scaleFst]

/-- Multiplying the first coordinate by a positive number preserves the orientation of `ℝ³`. -/
theorem preservesAt_scaleFst {c : ℝ} (hc : 0 < c) (x : E3) :
    (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      (scaleFst c) x := by
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
  have hM : ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.toMatrix
      fun j => fderiv ℝ (scaleFst c) x (EuclideanSpace.single j (1 : ℝ))) =
      Matrix.diagonal ![c, 1, 1] := by
    ext i j
    rw [Module.Basis.toMatrix_apply]
    simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    rw [(scaleFst c).fderiv, scaleFst_apply, Matrix.diagonal_apply]
    fin_cases i <;> fin_cases j <;> simp
  rw [Module.Basis.det_apply, hM, Matrix.det_diagonal]
  simpa [Fin.prod_univ_three] using hc

/-- The map `N` of `ℝ³` is a **thickening** of the band `g` along its core, for the sign `ε`: it
is smooth, it is the band on the plane of the first two coordinates, it preserves orientation at
the points of the first axis, and it is invariant under the turn
`(s, u, v) ↦ (s + 2π, ε u, ε v)`. -/
structure IsCoreThickening (o : Manifold.Orientation I M) (g : ℝ × ℝ → M) (ε : ℝ)
    (N : E3 → M) : Prop where
  /-- The thickening is smooth. -/
  contMDiff : ContMDiff (𝓡 3) I ∞ N
  /-- On the plane of the first two coordinates the thickening is the band. -/
  apply_planeIncl : ∀ p, N (planeIncl p) = g p
  /-- The thickening preserves orientation at the points of the first axis. -/
  preservesAt : ∀ s, (Manifold.Orientation.euclidean 3).PreservesAt o N (planeIncl (s, 0))
  /-- The thickening is invariant under the turn. -/
  apply_turn : ∀ q, N (turn ε q) = N q

end RelTwist

open RelTwist

/-- **Thickening a band of a germ.**  Every band of a germ of a family of annuli and Möbius
bands in an oriented three-manifold has a thickening along its core, for the sign `ε = 1` if
the band is an annulus and `ε = -1` if it is a Möbius band. -/
theorem IsTwistedBandGerm.exists_isCoreThickening (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) {g : Fin n → ℝ × ℝ → M} (hg : IsTwistedBandGerm I g)
    (i : Fin n) :
    ∃ (ε : ℝ) (N : E3 → M), (ε = 1 ∨ ε = -1) ∧
      (∀ s u, g i (s + 2 * Real.pi, u) = g i (s, ε * u)) ∧ IsCoreThickening o (g i) ε N := by
  obtain ⟨hsm, htype, hinj, -, hint⟩ := hg
  have key : ∀ (c : ℝ), 0 < c → ∀ Ψ : E3 → M, ContMDiff (𝓡 3) I ∞ Ψ →
      (∀ q : E3, q 2 = 0 → Ψ q = g i (c * q 0, q 1)) →
      (∀ s, (Manifold.Orientation.euclidean 3).PreservesAt o Ψ !₂[s, 0, 0]) →
      ContMDiff (𝓡 3) I ∞ (fun q => Ψ (scaleFst (1 / c) q)) ∧
        (∀ p, Ψ (scaleFst (1 / c) (planeIncl p)) = g i p) ∧
        ∀ s, (Manifold.Orientation.euclidean 3).PreservesAt o
          (fun q => Ψ (scaleFst (1 / c) q)) (planeIncl (s, 0)) := by
    intro c hc Ψ hΨ hΨb hΨo
    refine ⟨hΨ.comp (scaleFst (1 / c)).contMDiff, fun p => ?_, fun s => ?_⟩
    · rw [hΨb _ (by simp [scaleFst_apply])]
      simp only [scaleFst_apply, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        planeIncl_apply_zero, planeIncl_apply_one]
      rw [show c * (1 / c * p.1) = p.1 by field_simp]
    · have e : scaleFst (1 / c) (planeIncl (s, 0)) = !₂[1 / c * s, 0, 0] := by
        rw [scaleFst_apply]
        simp
      have h1 := hΨo (1 / c * s)
      rw [← e] at h1
      exact Manifold.Orientation.PreservesAt.comp h1
        (preservesAt_scaleFst (by positivity) _) (hΨ.mdifferentiableAt (by simp))
        (scaleFst (1 / c)).differentiableAt.mdifferentiableAt
  rcases htype i with hper | hanti
  · -- an annulus
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    set L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      ((2 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
      with hL
    have hLapp : ∀ p : ℝ × ℝ, L p = (2 * Real.pi * p.1, p.2) := fun p => rfl
    have hLinj : Injective L := by
      intro p p' h
      rw [hLapp, hLapp, Prod.mk.injEq] at h
      exact Prod.ext (mul_left_cancel₀ hpi.ne' h.1) h.2
    have hβ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (g i ∘ L) := (hsm i).comp L.contMDiff
    have hper' : ∀ s t, (g i ∘ L) (s + 1, t) = (g i ∘ L) (s, t) := fun s t => by
      show g i (2 * Real.pi * (s + 1), t) = g i (2 * Real.pi * s, t)
      rw [show 2 * Real.pi * (s + 1) = 2 * Real.pi * s + 2 * Real.pi by ring, hper]
    have hβinj : ∀ s, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g i ∘ L) (s, 0)) := fun s => by
      have h := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := I)
        ((s, 0) : ℝ × ℝ) (g := g i) (f := L) ((hsm i).mdifferentiableAt (by simp))
        L.differentiableAt.mdifferentiableAt
      rw [h, mfderiv_eq_fderiv, L.fderiv]
      exact (hinj i (2 * Real.pi * s)).comp hLinj
    obtain ⟨Ψ, hΨ, hΨper, hΨb, hΨo⟩ := CoreTube.exists_preservesAt_axis o hE hβ hper' hβinj
      (fun s => hint i _)
    obtain ⟨h1, h2, h3⟩ := key (2 * Real.pi) hpi Ψ hΨ (fun q hq => hΨb q hq) hΨo
    refine ⟨1, fun q => Ψ (scaleFst (1 / (2 * Real.pi)) q), Or.inl rfl, fun s u => ?_,
      h1, h2, h3, fun q => ?_⟩
    · rw [one_mul, hper]
    · have e : scaleFst (1 / (2 * Real.pi)) (turn 1 q) =
          scaleFst (1 / (2 * Real.pi)) q + EuclideanSpace.single 0 1 := by
        rw [scaleFst_apply, scaleFst_apply]
        ext j
        fin_cases j
        · simp [turn]
          field_simp
        · simp [turn]
        · simp [turn]
      show Ψ (scaleFst (1 / (2 * Real.pi)) (turn 1 q)) = Ψ (scaleFst (1 / (2 * Real.pi)) q)
      rw [e, hΨper]
  · -- a Möbius band
    have hpi : (0 : ℝ) < 4 * Real.pi := by positivity
    set L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      ((4 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
      with hL
    have hLapp : ∀ p : ℝ × ℝ, L p = (4 * Real.pi * p.1, p.2) := fun p => rfl
    have hLinj : Injective L := by
      intro p p' h
      rw [hLapp, hLapp, Prod.mk.injEq] at h
      exact Prod.ext (mul_left_cancel₀ hpi.ne' h.1) h.2
    have hβ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (g i ∘ L) := (hsm i).comp L.contMDiff
    have hhalf : ∀ s t, (g i ∘ L) (s + 1 / 2, t) = (g i ∘ L) (s, -t) := fun s t => by
      show g i (4 * Real.pi * (s + 1 / 2), t) = g i (4 * Real.pi * s, -t)
      rw [show 4 * Real.pi * (s + 1 / 2) = 4 * Real.pi * s + 2 * Real.pi by ring, hanti]
    have hβinj : ∀ s, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g i ∘ L) (s, 0)) := fun s => by
      have h := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := I)
        ((s, 0) : ℝ × ℝ) (g := g i) (f := L) ((hsm i).mdifferentiableAt (by simp))
        L.differentiableAt.mdifferentiableAt
      rw [h, mfderiv_eq_fderiv, L.fderiv]
      exact (hinj i (4 * Real.pi * s)).comp hLinj
    obtain ⟨Ψ, hΨ, hΨglide, hΨb, hΨo⟩ := MoebiusTube.exists_preservesAt_axis o hE hβ hhalf
      hβinj (fun s => hint i _)
    obtain ⟨h1, h2, h3⟩ := key (4 * Real.pi) hpi Ψ hΨ (fun q hq => hΨb q hq) hΨo
    refine ⟨-1, fun q => Ψ (scaleFst (1 / (4 * Real.pi)) q), Or.inr rfl, fun s u => ?_,
      h1, h2, h3, fun q => ?_⟩
    · rw [neg_one_mul, hanti]
    · have e : scaleFst (1 / (4 * Real.pi)) (turn (-1) q) =
          MoebiusTube.glide (scaleFst (1 / (4 * Real.pi)) q) := by
        rw [scaleFst_apply, scaleFst_apply]
        ext j
        fin_cases j
        · simp [turn, MoebiusTube.glide]
          field_simp
          ring
        · simp [turn, MoebiusTube.glide]
        · simp [turn, MoebiusTube.glide]
      show Ψ (scaleFst (1 / (4 * Real.pi)) (turn (-1) q)) = Ψ (scaleFst (1 / (4 * Real.pi)) q)
      rw [e, hΨglide]

end Skein
