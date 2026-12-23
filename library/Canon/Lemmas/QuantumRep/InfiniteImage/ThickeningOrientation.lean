/-
The gradient push of the thickened standard surface preserves orientation.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.ThickeningRange

/-!
# The thickened standard surface: orientation

The standard surface of genus `g` is oriented by its outward normal `∇ G`
(`Surface.standardOrientation`): a pair `(v, w)` of tangent vectors is positive when
`(∇ G, v, w)` is a positive frame of `ℝ³`.  The gradient push
`(x, t) ↦ x + δ arctan t • ∇ G x` of the thickened surface has at height `0` the differential
`(v, τ) ↦ dι v + (δ τ) • ∇ G x`, so for `δ > 0` it carries a positive pair followed by the
positive vector of the line to the frame `(dι v, dι w, δ ∇ G)`, which is positive since moving
the last of three vectors to the front is an even permutation.  By connectedness the push then
preserves orientation at every height.

## Main statements

* `QuantumRep.carriesOrientation_prod_of_transverse`: the linear statement, for a plane mapped
  into `ℝ³` with a transverse vector.
* `QuantumRep.preserves_standardThickening`: for `δ > 0` a gradient push with bijective
  differentials carries the product orientation of the thickened surface to the standard
  orientation of `ℝ³`.
* `QuantumRep.exists_standardThickening_preserves`: injective orientation-preserving
  thickenings with range in a given open neighbourhood of the surface.
-/

open Set Function Module
open scoped Manifold ContDiff Gradient

noncomputable section

namespace QuantumRep

/-- The determinant of three vectors of `ℝ³` with respect to the standard basis, expanded. -/
theorem basisFun_det_fin_three (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det v =
      v 0 0 * v 1 1 * v 2 2 - v 1 0 * v 0 1 * v 2 2 - v 0 0 * v 2 1 * v 1 2
        + v 2 0 * v 0 1 * v 1 2 + v 1 0 * v 2 1 * v 0 2 - v 2 0 * v 1 1 * v 0 2 := by
  rw [Basis.det_apply, Matrix.det_fin_three]
  simp only [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr]
  ring

/-- Moving the last of three vectors of `ℝ³` to the front does not change their determinant. -/
theorem basisFun_det_rotate (a b n : EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![a, b, c • n] =
      c * (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![n, a, b] := by
  rw [basisFun_det_fin_three, basisFun_det_fin_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, PiLp.smul_apply, smul_eq_mul]
  ring

/-- A nonzero form of top degree whose ray is the orientation of a basis is positive on it. -/
theorem pos_of_orientation_eq_rayOfNeZero {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (e : Basis (Fin n) ℝ V) {θ : V [⋀^Fin n]→ₗ[ℝ] ℝ} (hθ : θ ≠ 0)
    (h : e.orientation = rayOfNeZero ℝ θ hθ) : 0 < θ e := by
  have h1 : SameRay ℝ e.det θ := (ray_eq_iff _ _).1 h
  have h2 := AlternatingMap.eq_smul_basis_det e θ
  rw [h2] at h1
  exact (sameRay_smul_right_iff_of_ne e.det_ne_zero
    (Manifold.alternatingMap_apply_basis_ne_zero e hθ)).1 h1

/-- **Transverse orientation times the line.**  Let `ι` be a linear map of the plane into `ℝ³`
and `n` a vector of `ℝ³` such that the form `θ (v₀, v₁) = det (n, ι v₀, ι v₁)` is not zero, and
orient the plane by `θ`.  For `c > 0` the map `(v, τ) ↦ ι v + (c τ) • n` carries the product of
this orientation with the standard orientation of the line to the standard orientation of
`ℝ³`. -/
theorem carriesOrientation_prod_of_transverse
    (ι : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (n : EuclideanSpace ℝ (Fin 3))
    {θ : EuclideanSpace ℝ (Fin 2) [⋀^Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))]→ₗ[ℝ] ℝ}
    (hθ : θ ≠ 0)
    (hθι : ∀ v, θ v = Surface.euclideanBasisThree.det (Fin.cons n fun i => ι (v i)))
    {c : ℝ} (hc : 0 < c) {L : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hL : ∀ v τ, L (v, τ) = ι v + (c * τ) • n) (hbij : Bijective L) :
    Manifold.CarriesOrientation
      (_root_.Orientation.prod (rayOfNeZero ℝ θ hθ)
        ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation)
      (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) L := by
  have h2 : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) := ⟨Fin.cast h2.symm 0⟩
  let e : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (finBasis ℝ (EuclideanSpace ℝ (Fin 2))).adjustToOrientation (rayOfNeZero ℝ θ hθ)
  have he : e.orientation = rayOfNeZero ℝ θ hθ := Basis.orientation_adjustToOrientation _ _
  have hpos : 0 < θ e := pos_of_orientation_eq_rayOfNeZero e hθ he
  let c1 : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ :=
    (Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)
  let B := (e.prod c1).reindex (Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)
  have hprod : _root_.Orientation.prod (rayOfNeZero ℝ θ hθ) c1.orientation = B.orientation := by
    rw [← he]
    exact Orientation.prod_basis_orientation e c1
  let A : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearEquiv.ofBijective (L : EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) hbij
  refine ⟨A, fun v => rfl, ?_⟩
  rw [hprod, ← Basis.orientation_map, ← Basis.orientation_reindex, ← Basis.orientation_reindex,
    eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_reindex]
  have hA : ∀ (v : EuclideanSpace ℝ (Fin 2)) (τ : ℝ), A (v, τ) = ι v + (c * τ) • n := hL
  have hB : ∀ s, B (Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 2)) ℝ s) =
      (e.prod c1) s := fun s => by
    rw [Basis.reindex_apply, Equiv.symm_apply_apply]
  have hfam : (⇑((B.map A).reindex (finCongr A.finrank_eq)) ∘
      ⇑(finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)) =
      ![ι (e (Fin.cast h2.symm 0)), ι (e (Fin.cast h2.symm 1)), c • n] := by
    funext j
    rw [Function.comp_apply, Basis.reindex_apply, Basis.map_apply]
    fin_cases j
    · have hk : (finCongr A.finrank_eq).symm
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm (0 : Fin 3)) =
          Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 2)) ℝ
            (Sum.inl (Fin.cast h2.symm 0)) := by
        apply Fin.ext
        simp [Orientation.finSumFinrankEquiv]
      show A (B ((finCongr A.finrank_eq).symm
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm (0 : Fin 3)))) = _
      rw [hk, hB, Basis.prod_apply]
      simp [hA]
    · have hk : (finCongr A.finrank_eq).symm
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm (1 : Fin 3)) =
          Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 2)) ℝ
            (Sum.inl (Fin.cast h2.symm 1)) := by
        apply Fin.ext
        simp [Orientation.finSumFinrankEquiv]
      show A (B ((finCongr A.finrank_eq).symm
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm (1 : Fin 3)))) = _
      rw [hk, hB, Basis.prod_apply]
      simp [hA]
    · have hk : (finCongr A.finrank_eq).symm
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm (2 : Fin 3)) =
          Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 2)) ℝ
            (Sum.inr (Fin.cast (finrank_self ℝ).symm 0)) := by
        apply Fin.ext
        simp [Orientation.finSumFinrankEquiv]
      show A (B ((finCongr A.finrank_eq).symm
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm (2 : Fin 3)))) = _
      rw [hk, hB, Basis.prod_apply]
      simp [hA, c1]
  have hθe : θ e = (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      ![n, ι (e (Fin.cast h2.symm 0)), ι (e (Fin.cast h2.symm 1))] := by
    rw [hθι, Surface.euclideanBasisThree, Basis.det_reindex]
    congr 1
    funext j
    fin_cases j
    · rfl
    · have hk : ∀ h : 3 = finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 1, finCongr h (1 : Fin 3) =
          Fin.succ (Fin.cast h2.symm 0) := fun h => Fin.ext (by simp)
      show (Fin.cons n fun i => ι (e i) : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 1) → _)
        (finCongr _ (1 : Fin 3)) = _
      rw [hk, Fin.cons_succ]
      rfl
    · have hk : ∀ h : 3 = finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 1, finCongr h (2 : Fin 3) =
          Fin.succ (Fin.cast h2.symm 1) := fun h => Fin.ext (by simp)
      show (Fin.cons n fun i => ι (e i) : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 1) → _)
        (finCongr _ (2 : Fin 3)) = _
      rw [hk, Fin.cons_succ]
      rfl
  rw [hfam, basisFun_det_rotate]
  rw [hθe] at hpos
  exact mul_pos hc hpos

/-- At height `0` the gradient push of the thickened standard surface, for `δ > 0`, carries the
product of the orientation of the surface by its outward normal and the standard orientation of
the line to the standard orientation of `ℝ³`: its differential there sends `(v, τ)` to
`dι v + (δ τ) • ∇ G x`, where `dι` is the differential of the inclusion of the surface. -/
theorem preservesAt_standardThickening_zero (g : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (x : Surface.standard g)
    (hbij : Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (standardThickening g δ) (x, 0))) :
    ((Surface.standardOrientation g).prod Manifold3.realLine).PreservesAt
      (Manifold.Orientation.euclidean 3) (standardThickening g δ) (x, 0) := by
  refine carriesOrientation_prod_of_transverse
    (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (Subtype.val : Surface.standard g → EuclideanSpace ℝ (Fin 3)) x)
    (Surface.standardNormal g x)
    (Manifold.transverseForm_ne_zero Surface.euclideanBasisThree
      (Surface.injective_mfderiv_standard_val g x) (Surface.standardNormal_notMem_range g x))
    (fun _ => rfl) hδ (fun v τ => ?_) hbij
  have key : ∀ w : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ (Manifold.gradientPush (Surface.StandardModel.defect g) δ)
        ((x : EuclideanSpace ℝ (Fin 3)), 0) (w, τ) = w + (δ * τ) • Surface.standardNormal g x := by
    intro w
    have hN : ∇ (Surface.StandardModel.defect g) (x : EuclideanSpace ℝ (Fin 3)) =
        Surface.standardNormal g x := rfl
    rw [Manifold.fderiv_gradientPush_apply ((Surface.contDiff_defect g).of_le (by decide)),
      Real.arctan_zero, mul_zero, zero_smul, add_zero, hN]
    norm_num
  exact (mfderiv_standardThickening_apply g δ (x, 0) v τ).trans (key _)

/-- **The gradient push preserves orientation.**  For `δ > 0`, a gradient push
`(x, t) ↦ x + δ arctan t • ∇ G x` of the thickened standard surface with bijective differentials
carries the product of the orientation of the surface by its outward normal and the standard
orientation of the line to the standard orientation of `ℝ³`. -/
theorem preserves_standardThickening (g : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hbij : ∀ q, Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (standardThickening g δ) q)) :
    ((Surface.standardOrientation g).prod Manifold3.realLine).Preserves
      (Manifold.Orientation.euclidean 3) (standardThickening g δ) := by
  have : ConnectedSpace (Surface.standard g) :=
    isConnected_iff_connectedSpace.1 (Surface.StandardModel.isPathConnected_carrier g).isConnected
  intro q
  exact Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected isOpen_univ
    isPreconnected_univ ((contMDiff_standardThickening g δ).of_le (by simp)).contMDiffOn
    (fun y _ => hbij y) (mem_univ (q.1, 0))
    (preservesAt_standardThickening_zero g hδ q.1 (hbij _)) (mem_univ q)

/-- **Oriented thickenings inside a neighbourhood.**  For every open subset `U` of `ℝ³` that
contains the standard surface of genus `g` there is `δ > 0` such that the gradient push on the
thickened surface is injective, preserves orientation and takes all its values in `U`. -/
theorem exists_standardThickening_preserves (g : ℕ) {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : IsOpen U) (hSU : Surface.standard g ⊆ U) :
    ∃ δ > 0, Injective (standardThickening g δ) ∧
      ((Surface.standardOrientation g).prod Manifold3.realLine).Preserves
        (Manifold.Orientation.euclidean 3) (standardThickening g δ) ∧
      range (standardThickening g δ) ⊆ U := by
  obtain ⟨δ, hδ, hinj, hbij, hrange⟩ := exists_standardThickening_range_subset g hU hSU
  exact ⟨δ, hδ, hinj, preserves_standardThickening g hδ hbij, hrange⟩

end QuantumRep
