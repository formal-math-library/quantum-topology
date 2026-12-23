import Canon.Other.Proofs.Lemmas.CharacterVariety.SUTwo.Slice
import Canon.Other.Proofs.Lemmas.CharacterVariety.SUTwo.SurfaceForm

/-!
# The relator and the slice as equations on a deformation

For a tuple with no common centraliser but the scalars, whose product of commutators is one, the
relator and the three slice equations have surjective derivative at the centre of the deformation.
-/

noncomputable section

open Matrix Filter
open scoped Matrix.Norms.Operator Topology ContDiff

namespace Canon.CharacterVariety

/-- The coordinates of `toCoords`, as a continuous linear map. -/
def toCoordsCLM : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Fin 3 → ℝ :=
  LinearMap.toContinuousLinearMap toCoords

@[simp]
theorem toCoordsCLM_apply (X : Matrix (Fin 2) (Fin 2) ℂ) : toCoordsCLM X = toCoords X := rfl

variable {g : ℕ} {A : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ}

/-- The matrices of the deformed generators. -/
def pointMatrices (A : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ)
    (s : Fin g × Fin 2 → Fin 3 → ℝ) : Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  fun p => deformation A s (FreeGroup.of p)

/-- The relator and slice equations of a deformation. -/
def chartEquations (A : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ)
    (s : Fin g × Fin 2 → Fin 3 → ℝ) : (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  (toCoords (deformation A s (SurfaceWord.orientableWord g) : Matrix (Fin 2) (Fin 2) ℂ),
    sliceMap A (pointMatrices A s))

theorem pointMatrices_zero : pointMatrices A 0 = tupleCoe A := by
  funext p; simp [pointMatrices, tupleCoe, deformation_zero]

theorem contDiffAt_pointMatrices {s : Fin g × Fin 2 → Fin 3 → ℝ}
    (hs : s ∈ coordBall (Fin g × Fin 2)) : ContDiffAt ℝ ∞ (pointMatrices A) s :=
  contDiffAt_pi.2 fun _ => contDiffAt_deformation A hs _

theorem contDiffAt_chartEquations {s : Fin g × Fin 2 → Fin 3 → ℝ}
    (hs : s ∈ coordBall (Fin g × Fin 2)) : ContDiffAt ℝ ∞ (chartEquations A) s :=
  (toCoordsCLM.contDiff.contDiffAt.comp s (contDiffAt_deformation A hs _)).prodMk
    ((sliceMap A).contDiff.contDiffAt.comp s (contDiffAt_pointMatrices hs))

theorem fderiv_pointMatrices {v : Fin g × Fin 2 → Fin 3 → ℝ}
    (hv : v ∈ coordBall (Fin g × Fin 2)) (e : Fin g × Fin 2 → Fin 3 → ℝ) (p : Fin g × Fin 2) :
    fderiv ℝ (pointMatrices A) v e p = velocityAt (deformation A) v e (FreeGroup.of p) *
      (deformation A v (FreeGroup.of p) : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [velocityAt_mul_self]
  have hd := ((contDiffAt_pointMatrices (A := A) hv).differentiableAt (by simp)).hasFDerivAt
  exact (DFunLike.congr_fun ((hasFDerivAt_apply (𝕜 := ℝ) p _).comp v hd).fderiv e).symm

theorem fderiv_chartEquations_zero (hW : FreeGroup.lift A (SurfaceWord.orientableWord g) = 1)
    (e : Fin g × Fin 2 → Fin 3 → ℝ) :
    fderiv ℝ (chartEquations A) 0 e =
      (toCoords (velocityAt (deformation A) 0 e (SurfaceWord.orientableWord g)),
        sliceMap A fun p => ofCoords (e p) * (A p : Matrix (Fin 2) (Fin 2) ℂ)) := by
  have h1 := (contDiffAt_deformation A zero_mem_coordBall
    (SurfaceWord.orientableWord g)).differentiableAt (n := ∞) (by simp)
  have h2 := (contDiffAt_pointMatrices (A := A) zero_mem_coordBall).differentiableAt (by simp)
  have h := ((toCoordsCLM.hasFDerivAt.comp 0 h1.hasFDerivAt).prodMk
    ((sliceMap A).hasFDerivAt.comp 0 h2.hasFDerivAt)).fderiv
  refine (DFunLike.congr_fun h e).trans (Prod.ext ?_ ?_)
  · show toCoords (fderiv ℝ _ 0 e) = _
    rw [velocityAt, deformation_zero, hW]
    simp
  · show sliceMap A (fderiv ℝ (pointMatrices A) 0 e) = _
    congr 1
    funext p
    rw [fderiv_pointMatrices zero_mem_coordBall, velocityAt_deformation_of, deformation_zero,
      FreeGroup.lift_apply_of]

/-- The velocity in the direction of the values of a cocycle on the generators is that cocycle. -/
theorem velocityAt_deformation_eq {u : FreeGroup (Fin g × Fin 2) → Matrix (Fin 2) (Fin 2) ℂ}
    (hu : IsAdjointCocycle (FreeGroup.lift A) u) (hsu : ∀ z, IsSUTwoMatrix (u z)) :
    velocityAt (deformation A) 0 (fun p => toCoords (u (FreeGroup.of p))) = u := by
  have hc := isAdjointCocycle_velocityAt (differentiableAt_deformation A)
    fun p => toCoords (u (FreeGroup.of p))
  rw [deformation_zero] at hc
  refine hc.ext_of_surjective (f := MonoidHom.id _) Function.surjective_id hu fun p => ?_
  simp only [MonoidHom.id_apply]
  rw [velocityAt_deformation_of, (hsu _).ofCoords_toCoords]

theorem commutes_of_adjointMap_eq {π : Type*} [Group π]
    {ρ : π →* specialUnitaryGroup (Fin 2) ℂ} {x : π} {X : Matrix (Fin 2) (Fin 2) ℂ}
    (h : adjointMap ρ x X = X) :
    X * (ρ x : Matrix (Fin 2) (Fin 2) ℂ) = (ρ x : Matrix (Fin 2) (Fin 2) ℂ) * X := by
  conv_lhs => rw [← h]
  rw [adjointMap, mul_assoc, star_mul_self_suTwo, mul_one]

/-- The derivative of the equations is surjective at an irreducible point. -/
theorem fderiv_chartEquations_surjective (hA : IsIrreducibleTuple A)
    (hW : FreeGroup.lift A (SurfaceWord.orientableWord g) = 1) :
    Function.Surjective (fderiv ℝ (chartEquations A) 0) := by
  set σ := FreeGroup.lift A with hσ
  -- the values of cocycles on the relator fill `su(2)`
  have hsurj : Function.Surjective
      (fun e => (fderiv ℝ (chartEquations A) 0 e).1) := by
    let T : (Fin g × Fin 2 → Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ :=
      (LinearMap.fst ℝ _ _).comp (fderiv ℝ (chartEquations A) 0).toLinearMap
    show Function.Surjective T
    rw [← LinearMap.range_eq_top]
    by_contra hne
    obtain ⟨f, hf, hker⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
      (lt_top_iff_ne_top.2 hne) inferInstance
    let y : Fin 3 → ℝ := fun i => f (Pi.single i 1)
    have hy : ∀ r, f r = ∑ i, r i * y i := fun r => by
      conv_lhs => rw [pi_eq_sum_univ' r]
      simp [map_sum, y]
    have hY : adjointCoboundary σ (ofCoords y) = 0 := by
      refine eq_zero_of_goldmanForm_free (isAdjointCocycle_adjointCoboundary _)
        (fun z => ((isSUTwoMatrix_ofCoords y).adjointMap z).sub (isSUTwoMatrix_ofCoords y))
        fun w hw hwsu => ?_
      have hr : f (T fun p => toCoords (w (FreeGroup.of p))) = 0 := by
        have := Submodule.mem_map_of_mem (f := f)
          (LinearMap.mem_range_self T fun p => toCoords (w (FreeGroup.of p)))
        rw [hker] at this
        exact (Submodule.mem_bot ℝ).1 this
      rw [show T (fun p => toCoords (w (FreeGroup.of p))) =
        toCoords (w (SurfaceWord.orientableWord g)) from
          (congrArg Prod.fst (fderiv_chartEquations_zero hW _)).trans
            (by rw [velocityAt_deformation_eq hw hwsu]), hy] at hr
      rw [goldmanForm_coboundary_free hw, ← (hwsu _).ofCoords_toCoords, traceForm_ofCoords,
        show ∑ i, y i * toCoords (w (SurfaceWord.orientableWord g)) i = 0 by
          rw [← hr]; simp [mul_comm]]
      simp
    have h0 : ofCoords y = 0 := by
      refine hA _ (isSUTwoMatrix_ofCoords y) fun p => ?_
      have := commutes_of_adjointMap_eq (ρ := σ) (x := FreeGroup.of p)
        (sub_eq_zero.1 (congrFun hY (FreeGroup.of p)))
      rwa [hσ, FreeGroup.lift_apply_of] at this
    refine hf (LinearMap.ext fun r => ?_)
    rw [hy, show y = 0 by rw [← toCoords_ofCoords y, h0, map_zero]]
    simp
  intro z
  obtain ⟨e, he⟩ := hsurj z.1
  have hbij : Function.Surjective (orbitSlice A (tupleCoe A) 1) :=
    LinearMap.injective_iff_surjective.1 (injective_orbitSlice_self hA (.inl rfl))
  obtain ⟨r, hr⟩ := hbij (z.2 - (fderiv ℝ (chartEquations A) 0 e).2)
  refine ⟨e - fun p => toCoords (adjointCoboundary σ (ofCoords r) (FreeGroup.of p)), ?_⟩
  have hsu := fun q => ((isSUTwoMatrix_ofCoords r).adjointMap (ρ := σ) q).sub
    (isSUTwoMatrix_ofCoords r)
  have h2 := fderiv_chartEquations_zero hW
    (fun p => toCoords (adjointCoboundary σ (ofCoords r) (FreeGroup.of p)))
  rw [velocityAt_deformation_eq (isAdjointCocycle_adjointCoboundary _) hsu] at h2
  rw [map_sub, h2]
  refine Prod.ext ?_ ?_
  · have h1 : adjointCoboundary σ (ofCoords r) (SurfaceWord.orientableWord g) = 0 := by
      rw [adjointCoboundary, adjointMap, hW]; simp
    simp only [Prod.fst_sub, ← hσ, h1, map_zero, sub_zero]
    exact he
  · have hmat : (fun p => ofCoords (toCoords (adjointCoboundary σ (ofCoords r) (FreeGroup.of p))) *
        (A p : Matrix (Fin 2) (Fin 2) ℂ)) =
        -(fun p => (ofCoords r * tupleCoe A p - tupleCoe A p * ofCoords r) * 1) := by
      funext p
      have : IsSUTwoMatrix (adjointCoboundary σ (ofCoords r) (FreeGroup.of p)) := hsu _
      rw [this.ofCoords_toCoords, adjointCoboundary, adjointMap, hσ, FreeGroup.lift_apply_of,
        sub_mul, mul_assoc, star_mul_self_suTwo]
      simp [tupleCoe]
    simp only [Prod.snd_sub, hmat, map_neg, ← orbitSlice_apply, hr]
    abel

end Canon.CharacterVariety

end
