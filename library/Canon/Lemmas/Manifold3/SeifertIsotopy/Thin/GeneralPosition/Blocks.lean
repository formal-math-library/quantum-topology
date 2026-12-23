/-
General position for the height on a manifold with Seifert blocks.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Height.Levels
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.GeneralPosition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.Basic

/-!
# General position for the height of a sweep-out

Across a core the height of a sweep-out is the square of the distance up to sign and constant, so a
plane across a core meets it in a nondegenerate critical point.  Hence a knot and its band are
isotopic to a pair in general position, of which the band misses the saddles and meets only the
cores, inside and transversely.

## Main results

* `Manifold3.SeifertBlocks.IsSweep.exists_isGeneralPosition`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace Manifold3.SeifertBlocks

open SeifertIsotopy.Thin

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b) {ε : ℝ}

/-- The core of a solid torus, run through once in time one. -/
def coreCurve (i : Fin 3) (t : ℝ) : M :=
  B.torus i (t * (2 * Real.pi), 0)

/-- The cores are smooth. -/
theorem contMDiff_coreCurve (i : Fin 3) : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (B.coreCurve i) :=
  (B.contMDiff_torus i).comp
    ((contDiff_id.mul contDiff_const).prodMk (contDiff_const (c := (0 : ℂ)))).contMDiff

/-- A plane across a core meets it in a nondegenerate critical point of the height. -/
theorem nondegenerate_of_isTransverseMeeting (ε : ℝ) {i : Fin 3} {t : ℝ} {ψ : ℝ × ℝ → M}
    (hψ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ ψ) {z : ℝ × ℝ} (hz : ψ z = B.coreCurve i t)
    (htr : IsTransverseMeeting (B.coreCurve i) ψ z t) {u : ℝ × ℝ} (hu : u ≠ 0) :
    ∃ v, fderiv ℝ (fderiv ℝ (B.height ε ∘ ψ)) z u v ≠ 0 := by
  set p : ℝ × ℂ := (t * (2 * Real.pi), 0) with hp
  have hT := B.isLocalDiffeomorph_torus i p
  set e := hT.localInverse
  set φ : ℝ × ℝ → ℝ × ℂ := fun x => e (ψ x) with hφdef
  have hzp : ψ z = B.torus i p := hz
  have hφ : ContDiffAt ℝ ∞ φ z := by
    have h := hT.localInverse_contMDiffAt
    rw [← hzp] at h
    exact (h.comp z hψ.contMDiffAt).contDiffAt
  have hφz : φ z = p := by
    show e (ψ z) = p
    rw [hzp]
    exact hT.localInverse_left_inv hT.localInverse_mem_target
  have hright : ∀ᶠ x in 𝓝 z, B.torus i (φ x) = ψ x :=
    (hψ.continuous.tendsto' z (B.torus i p) hzp).eventually hT.localInverse_eventuallyEq_right
  set w : ℝ × ℝ → ℂ := fun x => (φ x).2 with hwdef
  have hw : ContDiffAt ℝ ∞ w z := contDiffAt_snd.comp z hφ
  have hw0 : w z = 0 := by simp [hwdef, hφz, hp]
  -- the plane is mapped onto the disc
  set L : ℝ × ℝ →L[ℝ] ℂ := fderiv ℝ w z with hLdef
  have hL : Injective L := by
    have hsurj : Surjective L := fun y => by
      set D : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := modelDeriv (B.torus i) p
      obtain ⟨q, hq⟩ := htr (D (0, y))
      have hD : Injective D := (hT.mfderivToContinuousLinearEquiv (by simp)).injective
      have h1 : planeDeriv ψ z q.1 = D (fderiv ℝ φ z q.1) := by
        have hc := modelDeriv_comp (f := B.torus i) (g := φ) (z := z)
          ((B.contMDiff_torus i).mdifferentiableAt (by simp))
          (hφ.differentiableAt (by simp)).hasFDerivAt
        rw [hφz] at hc
        have he : modelDeriv (B.torus i ∘ φ) z = planeDeriv ψ z :=
          Filter.EventuallyEq.mfderiv_eq hright
        rw [← he, hc]
        rfl
      have h2 : q.2 • curveVelocity (B.coreCurve i) t = D (q.2 * (2 * Real.pi), 0) := by
        have hl : HasFDerivAt (fun s : ℝ => ((s * (2 * Real.pi), 0) : ℝ × ℂ))
            (((ContinuousLinearMap.id ℝ ℝ).smulRight (2 * Real.pi)).prod 0) t :=
          (((hasFDerivAt_id t).mul_const (2 * Real.pi)).congr_fderiv (by ext; simp)).prodMk
            (hasFDerivAt_const _ _)
        have hc := modelDeriv_comp (f := B.torus i) (z := t)
          ((B.contMDiff_torus i).mdifferentiableAt (by simp)) hl
        rw [show curveVelocity (B.coreCurve i) t = D (2 * Real.pi, 0) from
          (DFunLike.congr_fun hc 1).trans (by simp [hp, D]), ← map_smul]
        simp
      simp only [h1, h2, ← map_sub] at hq
      refine ⟨q.1, ?_⟩
      have h3 := congrArg Prod.snd (hD hq)
      rw [hLdef, show fderiv ℝ w z = (ContinuousLinearMap.snd ℝ ℝ ℂ).comp (fderiv ℝ φ z) from
        (hasFDerivAt_snd.comp z (hφ.differentiableAt (by simp)).hasFDerivAt).fderiv]
      simpa using h3
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap)
      (by simp [Complex.finrank_real_complex])).2 hsurj
  -- the height near the point
  have hev : B.height ε ∘ ψ =ᶠ[𝓝 z] fun x => coreValue i + coreSign i * ‖w x‖ ^ 2 := by
    have hsmall : ∀ᶠ x in 𝓝 z, ‖w x‖ ^ 2 ≤ 1 / 31 :=
      (((hw.continuousAt.norm).pow 2).tendsto.eventually (Iic_mem_nhds (by simp [hw0])))
    filter_upwards [hright, hsmall] with x hx hx'
    rw [comp_apply, ← hx, ← B.height_torus ε i (φ x).1 hx']
  set σ := coreSign i
  have hd : fderiv ℝ (B.height ε ∘ ψ) =ᶠ[𝓝 z]
      fun x => (2 * σ) • (innerSL ℝ (w x)).comp (fderiv ℝ w x) := by
    filter_upwards [hev.eventuallyEq_nhds, (hw.of_le (m := 1) (by simp)).eventually (by simp)]
      with x hx hwx
    rw [hx.fderiv_eq, (((hwx.differentiableAt (by simp)).hasFDerivAt.norm_sq.const_mul σ).const_add
      (coreValue i)).fderiv, two_smul, two_mul, add_smul, smul_add]
  refine ⟨u, ?_⟩
  have hF : DifferentiableAt ℝ (fderiv ℝ (B.height ε ∘ ψ)) z := by
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hd
    exact DifferentiableAt.fun_const_smul (((innerSL ℝ).differentiableAt.comp z
      (hw.differentiableAt (by simp))).clm_comp
        ((hw.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp))) _
  have happ : fderiv ℝ (fun x => fderiv ℝ (B.height ε ∘ ψ) x u) z u =
      fderiv ℝ (fderiv ℝ (B.height ε ∘ ψ)) z u u := by
    have h' : HasFDerivAt (fun x => fderiv ℝ (B.height ε ∘ ψ) x u) _ z :=
      (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp z hF.hasFDerivAt
    rw [h'.fderiv]
    rfl
  have he : (fun x => fderiv ℝ (B.height ε ∘ ψ) x u) =ᶠ[𝓝 z]
      fun x => (2 * σ) * ⟪w x, fderiv ℝ w x u⟫ := hd.mono fun x hx => by
    simp only [hx]
    simp
  have hg : HasFDerivAt (fun x => fderiv ℝ w x u)
      ((ContinuousLinearMap.apply ℝ ℂ u).comp (fderiv ℝ (fderiv ℝ w) z)) z :=
    (ContinuousLinearMap.apply ℝ ℂ u).hasFDerivAt.comp z
      ((hw.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)).hasFDerivAt
  rw [← happ, he.fderiv_eq,
    (((hw.differentiableAt (by simp)).hasFDerivAt.inner ℝ hg).const_mul (2 * σ)).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, hw0, inner_zero_left, zero_add, smul_eq_mul, ← hLdef]
  have hσ : σ ≠ 0 := by
    simp only [σ, coreSign]
    fin_cases i <;> simp
  simpa [hσ] using fun h => hu (hL (h.trans (map_zero L).symm))

variable {B} [T2Space M] [CompactSpace M]

omit [T2Space M] [CompactSpace M] in
/-- The critical set of a sweep-out is the cores and two points, with finitely many values. -/
theorem IsSweep.criticalSet_cores (hB : B.IsSweep ε) :
    (∀ x, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (B.height ε) x = 0 → ∀ S : Finset M,
      B.pants (0, Sweep.saddle) ∈ S → B.pants (Real.pi, Sweep.saddle) ∈ S →
        x ∈ S ∨ ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, B.coreCurve i t = x) ∧
      (B.height ε '' {x | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (B.height ε) x = 0}).Finite := by
  refine ⟨fun x hx S hS hS' => ?_, ?_⟩
  · rcases (hB.mfderiv_eq_zero_iff x).1 hx with ⟨i, t, rfl⟩ | rfl | rfl
    · refine Or.inr ⟨i, Int.fract (t / (2 * Real.pi)),
        ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
        (B.torus_eq_iff _ _ _ _ _ _).2 ⟨rfl, rfl, -⌊t / (2 * Real.pi)⌋, ?_⟩⟩
      rw [Int.fract]
      push_cast
      field_simp
      ring
    · exact Or.inl hS
    · exact Or.inl hS'
  · refine (Set.toFinite ({-6, 6, Sweep.lowSaddle ε, Sweep.highSaddle ε} : Set ℝ)).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    rcases hB.eq_of_mfderiv_eq_zero hx with ⟨-, h⟩ | ⟨-, h⟩ | h | h <;> simp [h]

/-- **General position for a sweep-out.** -/
theorem IsSweep.exists_isGeneralPosition (hB : B.IsSweep ε) {γ : ℝ → M} {n : ℕ}
    {A : ℝ × ℝ → M} (hA : IsBandMap γ n A) :
    ∃ T : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × M => T q.1 q.2) ∧
      T 0 = Diffeomorph.refl (𝓡 3) M ∞ ∧ IsBandMap (T 1 ∘ γ) n (T 1 ∘ A) ∧
      IsGeneralPosition (B.height ε) (T 1 ∘ γ) (T 1 ∘ A) ∧
      ∀ z : ℝ × ℝ, |z.1| ≤ 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (B.height ε) (T 1 (A z)) = 0 →
        |z.1| < 1 ∧ ∃ i t, B.coreCurve i t = T 1 (A z) ∧
          IsTransverseMeeting (B.coreCurve i) (T 1 ∘ A) z t := by
  classical
  obtain ⟨hcrit, hval⟩ := hB.criticalSet_cores
  obtain ⟨T, hT, hT0, hA', hav, hG⟩ := SeifertIsotopy.Thin.exists_isGeneralPosition
    (B.contMDiff_height ε) hA (fun i => B.contMDiff_coreCurve i)
    (S := {B.pants (0, Sweep.saddle), B.pants (Real.pi, Sweep.saddle)})
    (fun x hx => hcrit x hx _ (by simp) (by simp)) hval
    fun i t ψ hψ z hz _ htr u hu => B.nondegenerate_of_isTransverseMeeting ε hψ hz htr hu
  refine ⟨T, hT, hT0, hA', hG, fun z hz h0 => ?_⟩
  obtain ⟨hlt, -, h⟩ := hav.band_crossing z hz h0
  exact ⟨hlt, h⟩

end Manifold3.SeifertBlocks
