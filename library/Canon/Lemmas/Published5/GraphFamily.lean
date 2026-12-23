/-
Graphs in `ℝ^r × ℝ^(m+1)`.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# Graphs of functions

The graph of a function on `ℝ^m`, as a submanifold of `ℝ^r × ℝ^(m+1)`: the last coordinate of a
point is the value of the function, and the first `r` coordinates are zero.
-/

open Set Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Published5

variable {r m : ℕ}

/-- The inclusion of `ℝ^m` in `ℝ^r × ℝ^(m+1)` as the plane of the middle coordinates. -/
def graphBase (r m : ℕ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin r ⊕ Fin (m + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => WithLp.toLp 2 (Sum.elim 0 (Fin.snoc (fun i => y i) 0))
      map_add' := fun y z => by
        ext i
        rcases i with i | i
        · simp
        · refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
      map_smul' := fun c y => by
        ext i
        rcases i with i | i
        · simp
        · refine Fin.lastCases ?_ (fun i => ?_) i <;> simp }

/-- The projection of `ℝ^r × ℝ^(m+1)` to the middle coordinates. -/
def graphProj (r m : ℕ) :
    EuclideanSpace ℝ (Fin r ⊕ Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun i => v (Sum.inr i.castSucc)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The last coordinate vector of `ℝ^r × ℝ^(m+1)`. -/
def graphTop (r m : ℕ) : EuclideanSpace ℝ (Fin r ⊕ Fin (m + 1)) :=
  WithLp.toLp 2 (Sum.elim 0 (Fin.snoc 0 1))

/-- The point of the graph of `f` over `y`. -/
def graphMap (r : ℕ) (f : EuclideanSpace ℝ (Fin m) → ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin r ⊕ Fin (m + 1)) :=
  graphBase r m y + f y • graphTop r m

variable {f : EuclideanSpace ℝ (Fin m) → ℝ} {y : EuclideanSpace ℝ (Fin m)}

@[simp]
theorem graphProj_graphBase (y : EuclideanSpace ℝ (Fin m)) :
    graphProj r m (graphBase r m y) = y := by
  ext i
  change (Fin.snoc (fun i => y i) 0 : Fin (m + 1) → ℝ) i.castSucc = y i
  simp

@[simp]
theorem graphProj_graphTop : graphProj r m (graphTop r m) = 0 := by
  ext i
  change (Fin.snoc 0 1 : Fin (m + 1) → ℝ) i.castSucc = 0
  simp

@[simp]
theorem graphProj_graphMap : graphProj r m (graphMap r f y) = y := by
  simp [graphMap]

theorem graphBase_single (i : Fin m) (c : ℝ) : graphBase r m (EuclideanSpace.single i c) =
    EuclideanSpace.single (Sum.inr i.castSucc) c := by
  ext k
  rcases k with k | k
  · change (0 : ℝ) = _
    simp
  · change (Fin.snoc (fun k => EuclideanSpace.single i c k) 0 : Fin (m + 1) → ℝ) k = _
    refine Fin.lastCases ?_ (fun k => ?_) k
    · simp [(Fin.castSucc_lt_last i).ne']
    · simp

theorem graphMap_zero (h : f 0 = 0) : graphMap r f 0 = 0 := by
  rw [graphMap, h, map_zero, zero_smul, add_zero]

theorem graphMap_last : graphMap r f y (Sum.inr (Fin.last m)) = f y := by
  change (Fin.snoc (fun i => y i) 0 : Fin (m + 1) → ℝ) (Fin.last m) +
    f y * (Fin.snoc 0 1 : Fin (m + 1) → ℝ) (Fin.last m) = f y
  simp

theorem contDiff_graphMap (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (graphMap r f) :=
  (graphBase r m).contDiff.add (hf.smul contDiff_const)

theorem fderiv_graphMap (hf : DifferentiableAt ℝ f y) (u : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (graphMap r f) y u = graphBase r m u + fderiv ℝ f y u • graphTop r m := by
  have h := (graphBase r m).hasFDerivAt.add (hf.hasFDerivAt.smul_const (graphTop r m))
  exact congrArg (fun L : _ →L[ℝ] _ => L u) h.fderiv

theorem graphProj_fderiv_graphMap (hf : DifferentiableAt ℝ f y) (u : EuclideanSpace ℝ (Fin m)) :
    graphProj r m (fderiv ℝ (graphMap r f) y u) = u := by
  rw [fderiv_graphMap hf, map_add, map_smul, graphProj_graphTop, smul_zero, add_zero,
    graphProj_graphBase]

/-- A smooth section of a linear map to `ℝ^m` is a smooth embedding. -/
theorem isSmoothEmbedding_of_section {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {π : V →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {γ : EuclideanSpace ℝ (Fin m) → V}
    (hγ : ContDiff ℝ ∞ γ) (hπ : ∀ y, π (γ y) = y) : IsSmoothEmbedding (𝓡 m) 𝓘(ℝ, V) ∞ γ := by
  refine ⟨isImmersion_of_injective_mfderiv (by simp) hγ.contMDiff fun x => ?_,
    Topology.IsEmbedding.of_leftInverse hπ π.continuous hγ.continuous⟩
  rw [mfderiv_eq_fderiv]
  refine Function.LeftInverse.injective (g := π) fun u => ?_
  have h1 : fderiv ℝ (π ∘ γ) x = ContinuousLinearMap.id ℝ _ := by
    rw [show π ∘ γ = id from funext hπ, fderiv_id]
  rw [fderiv_comp _ π.differentiableAt (hγ.differentiable (by simp) _),
    ContinuousLinearMap.fderiv] at h1
  exact congrArg (fun L : _ →L[ℝ] _ => L u) h1

/-- The graph of a smooth function is the image of a smooth embedding. -/
theorem isSmoothEmbedding_graphMap (hf : ContDiff ℝ ∞ f) :
    IsSmoothEmbedding (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin r ⊕ Fin (m + 1))) ∞ (graphMap r f) :=
  isSmoothEmbedding_of_section (contDiff_graphMap hf) fun _ => graphProj_graphMap

end Published5
