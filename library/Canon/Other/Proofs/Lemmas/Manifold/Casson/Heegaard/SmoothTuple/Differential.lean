import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.SmoothTuple
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The differential of a smooth map of tuples in `SU(2)`

A smooth map of tuples carries curves with tangents to curves with tangents and their velocities
by its differential matrix, so the differential matrix of a composite is the product.

## Main results

* `Canon.CassonHeegaard.IsSmoothFamily.velocity_comp`
* `Canon.CassonHeegaard.IsSmoothFamily.differentialMatrix_comp`
* `Canon.CassonHeegaard.IsSmoothFamily.continuous_uncurry`
* `Canon.CassonHeegaard.IsSmoothFamily.continuous_differentialMatrix`
-/

noncomputable section

open Matrix Function
open scoped ContDiff

namespace Canon.CassonHeegaard

open CharacterVariety (ofCoords toCoords ofCoords_add ofCoords_smul self_mul_star_suTwo)

variable {ι κ μ : Type*} [Fintype κ]

/-- A smooth value has a linear differential along curves through a tuple. -/
theorem IsSmoothValue.exists_differential {φ : ℝ → SUTwoTuple κ → SUTwoGroup}
    (hφ : IsSmoothValue φ) (t₀ : ℝ) (u : SUTwoTuple κ) :
    ∃ L : (κ × Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ), ∀ c : ℝ → SUTwoTuple κ, c 0 = u → HasTangents c →
      ∃ E, HasTangent (fun t => φ t₀ (c t)) E ∧
        toCoords (star (φ t₀ u : Matrix (Fin 2) (Fin 2) ℂ) * E) = L (velocity c) := by
  obtain ⟨F, hF, hFφ⟩ := hφ
  have hF0 : DifferentiableAt ℝ (fun e => F (t₀, e)) (entries u) :=
    ((hF.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) _
  let T : (κ × Fin 3 → ℝ) →ₗ[ℝ] (κ → Fin 2 → Fin 2 → ℂ) :=
    { toFun := fun a j r s =>
        ((u j : Matrix (Fin 2) (Fin 2) ℂ) * ofCoords (fun l => a (j, l))) r s
      map_add' := fun a b => by
        funext j r s
        simp only [Pi.add_apply, ← Matrix.add_apply, ← Matrix.mul_add, ← ofCoords_add]
        rfl
      map_smul' := fun t a => by
        funext j r s
        simp only [Pi.smul_apply, RingHom.id_apply, ← Matrix.smul_apply, ← Matrix.mul_smul,
          ← ofCoords_smul]
        rfl }
  let V : (Fin 2 → Fin 2 → ℂ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun w => toCoords (star (φ t₀ u : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.of w)
      map_add' := fun a b => by simp only [← Matrix.of_add_of, Matrix.mul_add, map_add]
      map_smul' := fun t a => by
        simp only [← Matrix.smul_of, Matrix.mul_smul, map_smul, RingHom.id_apply] }
  refine ⟨V.comp ((fderiv ℝ (fun e => F (t₀, e)) (entries u)).toLinearMap.comp T),
    fun c hcu hc => ?_⟩
  subst hcu
  choose D hD using hc
  have hT : T (velocity c) = fun j r s => D j r s := by
    funext j r s
    change ((c 0 j : Matrix (Fin 2) (Fin 2) ℂ) * ofCoords (fun l => velocity c (j, l))) r s = _
    simp only [velocity_eq hD]
    rw [(hD j).ofCoords_toCoords, ← mul_assoc, self_mul_star_suTwo, one_mul]
  have hc' : HasDerivAt (fun t => entries (c t)) (fun j r s => D j r s) 0 :=
    hasDerivAt_pi.2 fun j => hasDerivAt_pi.2 fun r => hasDerivAt_pi.2 fun s => hD j r s
  have hd := hF0.hasFDerivAt.comp_hasDerivAt 0 hc'
  refine ⟨Matrix.of (fderiv ℝ (fun e => F (t₀, e)) (entries (c 0)) fun j r s => D j r s),
    fun r s => ?_, ?_⟩
  · simpa [comp_def, hFφ] using hasDerivAt_pi.1 (hasDerivAt_pi.1 hd r) s
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hT]
    rfl

variable {φ : ℝ → SUTwoTuple κ → SUTwoTuple ι}

/-- A smooth map carries curves with tangents to such curves. -/
theorem IsSmoothFamily.hasTangents_comp (hφ : IsSmoothFamily φ) (t₀ : ℝ)
    {c : ℝ → SUTwoTuple κ} (hc : HasTangents c) : HasTangents fun t => φ t₀ (c t) := fun i => by
  obtain ⟨L, hL⟩ := (hφ i).exists_differential t₀ (c 0)
  obtain ⟨E, hE, -⟩ := hL c rfl hc
  exact ⟨E, hE⟩

/-- The chain rule along curves. -/
theorem IsSmoothFamily.velocity_comp [DecidableEq κ] (hφ : IsSmoothFamily φ) (t₀ : ℝ)
    {u : SUTwoTuple κ} {c : ℝ → SUTwoTuple κ} (hu : c 0 = u) (hc : HasTangents c) :
    velocity (fun t => φ t₀ (c t)) = differentialMatrix (φ t₀) u *ᵥ velocity c := by
  choose L hL using fun i => (hφ i).exists_differential t₀ u
  refine velocity_comp_eq_mulVec (LinearMap.pi fun p => (LinearMap.proj p.2).comp (L p.1))
    (fun d hd0 hd => funext fun ⟨i, l⟩ => ?_) hu hc
  choose E hE hEL using fun i => hL i d hd0 hd
  refine (velocity_eq (c := fun t => φ t₀ (d t)) hE i l).trans ?_
  rw [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, ← hEL]
  simp [hd0]

/-- The differential of a composite is the product of the differentials. -/
theorem IsSmoothFamily.differentialMatrix_comp [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    {ψ : ℝ → SUTwoTuple ι → SUTwoTuple μ} (hψ : IsSmoothFamily ψ) (hφ : IsSmoothFamily φ)
    (s₀ t₀ : ℝ) (u : SUTwoTuple κ) :
    differentialMatrix (fun x => ψ s₀ (φ t₀ x)) u =
      differentialMatrix (ψ s₀) (φ t₀ u) * differentialMatrix (φ t₀) u := by
  ext r ⟨k, l⟩
  have hc := hasTangents_update u k l
  have h := congrFun (hψ.velocity_comp s₀ (u := φ t₀ u)
    (c := fun t => φ t₀ (update u k (u k * oneParameter l t)))
    (by simp [oneParameter_zero]) (hφ.hasTangents_comp t₀ hc)) r
  rw [hφ.velocity_comp t₀ (u := u) (by simp [oneParameter_zero]) hc, velocity_update,
    Matrix.mulVec_single_one] at h
  exact h

/-- A smooth family is continuous in the parameter and the tuple. -/
theorem IsSmoothFamily.continuous_uncurry (hφ : IsSmoothFamily φ) :
    Continuous fun p : ℝ × SUTwoTuple κ => φ p.1 p.2 := by
  refine continuous_pi fun i => ?_
  obtain ⟨F, hF, hFφ⟩ := hφ i
  refine continuous_induced_rng.2 (continuous_matrix fun r c => ?_)
  have : Continuous fun p : ℝ × SUTwoTuple κ => F (p.1, entries p.2) r c :=
    (continuous_apply c).comp ((continuous_apply r).comp (hF.continuous.comp
      (continuous_fst.prodMk (continuous_pi fun j => continuous_pi fun r => continuous_pi fun c =>
        (continuous_subtype_val.comp
          ((continuous_apply j).comp continuous_snd)).matrix_elem r c))))
  simpa [comp_def, hFφ] using this

/-- The differential of a smooth map depends continuously on the tuple. -/
theorem IsSmoothFamily.continuous_differentialMatrix [DecidableEq κ] (hφ : IsSmoothFamily φ)
    (t₀ : ℝ) : Continuous fun u => differentialMatrix (φ t₀) u := by
  refine continuous_matrix fun r ⟨k, l⟩ => ?_
  obtain ⟨F, hF, hFφ⟩ := hφ r.1
  have hF' : ContDiff ℝ ∞ fun e => F (t₀, e) := hF.comp (contDiff_const.prodMk contDiff_id)
  have hval : Continuous fun u => (φ t₀ u r.1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    continuous_subtype_val.comp ((continuous_apply r.1).comp
      (hφ.continuous_uncurry.comp (continuous_const.prodMk continuous_id)))
  let D : SUTwoTuple κ → κ → Fin 2 → Fin 2 → ℂ := fun u i a b =>
    if i = k then ((u k : Matrix (Fin 2) (Fin 2) ℂ) * suTwoUnit l) a b else 0
  have hD : Continuous D := continuous_pi fun i => continuous_pi fun a => continuous_pi fun b => by
    by_cases hi : i = k
    · simp only [D, if_pos hi]
      exact (((continuous_subtype_val.comp (continuous_apply k)).mul
        continuous_const).matrix_elem a b)
    · simp only [D, if_neg hi]
      exact continuous_const
  have hent : Continuous (entries (ι := κ)) :=
    continuous_pi fun i => continuous_pi fun a => continuous_pi fun b =>
      (continuous_subtype_val.comp (continuous_apply i)).matrix_elem a b
  let W : SUTwoTuple κ → Matrix (Fin 2) (Fin 2) ℂ := fun u =>
    Matrix.of (fderiv ℝ (fun e => F (t₀, e)) (entries u) (D u))
  have hW : Continuous W :=
    ((hF'.continuous_fderiv (by simp)).comp hent).clm_apply hD
  have e : ∀ u, differentialMatrix (φ t₀) u r (k, l) =
      toCoords (star (φ t₀ u r.1 : Matrix (Fin 2) (Fin 2) ℂ) * W u) r.2 := fun u => by
    have hc : HasDerivAt (fun t => entries (update u k (u k * oneParameter l t))) (D u) 0 :=
      hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun b => by
        by_cases hi : i = k
        · subst hi
          simpa [D, entries] using (hasTangent_const (u i)).mul (hasTangent_oneParameter l) a b
        · simpa [D, entries, hi] using hasTangent_const (u i) a b
    have h0 : entries (update u k (u k * oneParameter l 0)) = entries u := by
      simp [oneParameter_zero]
    have hd := (hF'.differentiable (by simp) (entries u)).hasFDerivAt
    rw [← h0] at hd
    have hd' := hd.comp_hasDerivAt 0 hc
    rw [h0] at hd'
    have hT : HasTangent (fun t => φ t₀ (update u k (u k * oneParameter l t)) r.1) (W u) :=
      fun a b => by simpa [W, comp_def, hFφ] using hasDerivAt_pi.1 (hasDerivAt_pi.1 hd' a) b
    have hv : ∀ c : ℝ → SUTwoTuple Unit, (∀ i, HasTangent (fun t => c t i) (W u)) →
        velocity c ((), r.2) = toCoords (star (c 0 () : Matrix (Fin 2) (Fin 2) ℂ) * W u) r.2 :=
      fun c h => velocity_eq h () r.2
    have := hv (fun t _ => φ t₀ (update u k (u k * oneParameter l t)) r.1) fun _ => hT
    simp only [oneParameter_zero, mul_one, update_eq_self] at this
    exact this
  simp only [e]
  exact (continuous_apply _).comp
    (toCoords.continuous_of_finiteDimensional.comp (hval.star.mul hW))

end Canon.CassonHeegaard

end
