/-
Boundary stable and boundary unstable classes by the normal vector to the boundary.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.AdjointObstruction
import Canon.Lemmas.MonopoleFloer.BlownUp.HessianSpectrum
import Canon.Lemmas.MonopoleFloer.CriticalKinds

/-!
# The normal vector to the boundary of the blow-up

At a reducible critical point `c` the tangent space of the quotient by gauge has the subspaces `K⁺`
and `K⁻`: the closures of the sums of the generalised eigenvectors of the derivative of the vector
field for positive and for negative eigenvalues.  The normal vector `(0, 1, 0)` to the boundary is
an eigenvector with eigenvalue `Λ`, and all generalised eigenvectors for other eigenvalues are
tangent to the boundary.  So the normal vector lies in `K⁺` exactly if `Λ > 0` and in `K⁻` exactly
if `Λ < 0`.

## Main definitions

* `RefinedNotions.IsGeneralizedEigenvector he u q c μ v`: generalised eigenvectors modulo gauge.
* `RefinedNotions.eigenSpan he u q c k S`: the closure in the `L²_k` norm of the sum of those with
  eigenvalues in `S`.

## Main results

* `RefinedNotions.normal_mem_eigenSpan_iff`: the normal vector and the number `Λ`.
* `RefinedNotions.mem_stableClasses_iff_normal`, `RefinedNotions.mem_unstableClasses_iff_normal`: the two
  kinds of reducible classes by the normal vector.
-/

open scoped Manifold ContDiff
open Set Manifold MonopoleFloer FurtherProofs.MonopoleKnot

noncomputable section

namespace RefinedNotions

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) (q : MonopoleFloer.Field Y → MonopoleFloer.Field Y)

/-- The variation `v` is, modulo the tangents of the gauge orbit, a *generalised eigenvector* for
the eigenvalue `μ` of the derivative of the vector field at `c`. -/
def IsGeneralizedEigenvector (c : BlownUp Y) (μ : ℝ) (v : Tangent Y) : Prop :=
  IsTangent e c v ∧
    ∃ n : ℕ, IsOrbitTangent he u c ((fun w => hessian he u q c w - μ • w)^[n] v)

/-- The closure in the `L²_k` norm of the sum of the generalised eigenvectors for the eigenvalues in
`S`.  It contains the tangents of the gauge orbit if `S` is not empty. -/
def eigenSpan (c : BlownUp Y) (k : ℕ) (S : Set ℝ) : Set (Tangent Y) :=
  {v | IsTangent e c v ∧ ∀ ε > 0,
    ∃ w ∈ Submodule.span ℝ {w | ∃ μ ∈ S, IsGeneralizedEigenvector he u q c μ w},
      fieldNorm e k (v.1 - w.1, v.2.2 - w.2.2) < ε ∧ |v.2.1 - w.2.1| < ε}

variable [T2Space Y] [CompactSpace Y] {he u q}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {c : BlownUp Y} {v : Tangent Y} {μ : ℝ}

include hu hu0 hq

/-- Generalised eigenvectors for eigenvalues other than `Λ` are tangent to the boundary. -/
theorem IsGeneralizedEigenvector.radial_eq_zero (hc : IsCriticalPoint he u q c)
    (hr : c.radius = 0) (hv : IsGeneralizedEigenvector he u q c μ v) (hμ : rate he u q c ≠ μ) :
    v.2.1 = 0 := by
  obtain ⟨hv, n, f, -, hf⟩ := hv
  have h1 {w : Tangent Y} (hw : IsTangent e c w) :
      (hessian he u q c w).2.1 = rate he u q c * w.2.1 := by
    have h2 := hessian_boundary hu hu0 hq hc.1.1.1 hw.1.1 hc.1.1.2 hw.1.2 w.2.1
    rw [← show c = ⟨c.form, 0, c.spinor⟩ from BlownUp.ext rfl hr rfl] at h2
    exact congrArg (fun v : Tangent Y => v.2.1) h2
  have h2 : IsTangent e c ((fun w => hessian he u q c w - μ • w)^[n] v) ∧
      ((fun w => hessian he u q c w - μ • w)^[n] v).2.1 = (rate he u q c - μ) ^ n * v.2.1 := by
    clear hf
    induction n with
    | zero => exact ⟨hv, by simp⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨?_, ?_⟩
      · simpa only [neg_smul, ← sub_eq_add_neg] using
          isTangent_add_smul he hc.1 (hc.isTangent_hessian hu hu0 hq ih.1) ih.1 (-μ)
      · simp only [Prod.snd_sub, Prod.fst_sub, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, h1 ih.1,
          ih.2]
        ring
  rw [hf] at h2
  exact (mul_eq_zero.1 h2.2.symm).resolve_left (pow_ne_zero n (sub_ne_zero.2 hμ))

/-- **The normal vector to the boundary** at a reducible critical point lies in the closure of the
sum of the generalised eigenvectors for the eigenvalues in `S` exactly if `Λ` is in `S`. -/
theorem normal_mem_eigenSpan_iff (hc : IsCriticalPoint he u q c) (hr : c.radius = 0) (k : ℕ)
    {S : Set ℝ} : (0, 1, 0) ∈ eigenSpan he u q c k S ↔ rate he u q c ∈ S := by
  have h0 : IsSmoothField (0 : MonopoleFloer.Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have ht : IsTangent e c ((0, 1, 0) : Tangent Y) := ⟨h0, by simp⟩
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨w, hw, -, h1⟩ := h 1 one_pos
    by_contra hS
    have h2 : w.2.1 = 0 := by
      clear h1
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨μ, hμ, hw⟩ := hw
        exact hw.radial_eq_zero hu hu0 hq hc hr fun h => hS (h ▸ hμ)
      | zero => rfl
      | add v w _ _ hv hw => simp [hv, hw]
      | smul r w _ hw => simp [hw]
    simp [h2] at h1
  · intro hS
    obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
    refine ⟨ht, fun ε hε => ⟨_, Submodule.subset_span ⟨_, hS, ht, 1, 0, contMDiff_const, ?_⟩, ?_⟩⟩
    · have h1 : hessian he u q c (0, 1, 0) - rate he u q c • ((0, 1, 0) : Tangent Y) = 0 := by
        rw [hessian_normal hu hu0 hq hc.1.1 hr]
        simp
      refine h1.trans ?_
      simp only [gaugeDirection, Pi.zero_def, frameDeriv_fun_const, mul_zero, zero_smul]
      rfl
    · have h1 := fieldNorm_smul e.isFrame k h0 0
      rw [zero_smul, abs_zero, zero_mul] at h1
      simpa using ⟨h1.trans_lt hε, hε⟩

variable {a : CriticalClass he u q}

/-- **Boundary stable classes** are those of the reducible critical points where the normal vector
to the boundary lies in `K⁺`. -/
theorem mem_stableClasses_iff_normal (k : ℕ) :
    a ∈ stableClasses he u q ↔ ∃ c : BlownUp Y, a.IsRepresentedBy he u q c ∧ c.radius = 0 ∧
      (0, 1, 0) ∈ eigenSpan he u q c k (Ioi 0) :=
  exists_congr fun _ => and_congr_right fun h => and_congr_right fun hr =>
    (normal_mem_eigenSpan_iff (S := Ioi 0) hu hu0 hq h.1 hr k).symm

/-- **Boundary unstable classes** are those of the reducible critical points where the normal vector
to the boundary lies in `K⁻`. -/
theorem mem_unstableClasses_iff_normal (k : ℕ) :
    a ∈ unstableClasses he u q ↔ ∃ c : BlownUp Y, a.IsRepresentedBy he u q c ∧ c.radius = 0 ∧
      (0, 1, 0) ∈ eigenSpan he u q c k (Iio 0) :=
  exists_congr fun _ => and_congr_right fun h => and_congr_right fun hr =>
    (normal_mem_eigenSpan_iff (S := Iio 0) hu hu0 hq h.1 hr k).symm

end RefinedNotions
