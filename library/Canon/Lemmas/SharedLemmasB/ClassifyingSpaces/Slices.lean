/-
Equivariant maps of the universal space to the join for discrete, circular and unitary groups.
-/
import Canon.Lemmas.SharedLemmasB.ClassifyingSpaces.StepAverages
import Canon.Lemmas.StatementNotions.WebsterWilliamson.GramSchmidt
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Groups that are retracts in a representation

In a representation of a discrete group on bounded functions, of the circle on the plane and of the
unitary group on tuples of vectors a suitable orbit is an equivariant retract of an open set.  So
the universal space of each of these groups has an equivariant map to Milnor's join.

## Main results

* `SharedLemmasB.StepAverage.exists_joinMap_of_discreteTopology`.
* `SharedLemmasB.StepAverage.exists_joinMap_circle`.
* `SharedLemmasB.StepAverage.exists_joinMap_unitaryGroup`.
-/

universe u

open Set Function Topology InnerProductSpace

noncomputable section

namespace SharedLemmasB.StepAverage

/-- The universal space of the circle has an equivariant map to the join. -/
theorem exists_joinMap_circle :
    ∃ f : C(UniversalSpace Circle, MilnorJoin.Point Circle), ∀ (g : Circle) p,
      f (g • p) = g • f p := by
  classical
  let ρ : ℂ → Circle := fun w => if h : w = 0 then 1 else ⟨w / ‖w‖, mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h)])⟩
  have hρ : ∀ w : ℂ, w ≠ 0 → (ρ w : ℂ) = w / ‖w‖ := fun w hw =>
    congrArg (fun z : Circle => (z : ℂ)) (dif_neg hw)
  have hi : IsInducing fun z : Circle => (z : ℂ) := ⟨rfl⟩
  refine exists_joinMap (V := ℂ) (v := fun g : Circle => (g : ℂ)) hi.continuous
    (T := fun g => LinearMap.mulLeft ℝ (g : ℂ)) (fun g h => rfl) (τ := fun w => ‖w‖) (by fun_prop)
    (fun w => norm_nonneg w) (fun g w => by simp [Circle.norm_coe]) (by simp) (ρ := ρ) ?_
    fun g w hw => ?_
  · rw [hi.continuousOn_iff]
    have : ContinuousOn (fun w : ℂ => w / (‖w‖ : ℂ)) {w | ‖w‖ ≠ 0} :=
      continuousOn_id.div (by fun_prop) fun w hw => by simpa using hw
    exact this.congr fun w hw => hρ w (norm_ne_zero_iff.1 hw)
  · have hw' : w ≠ 0 := norm_ne_zero_iff.1 hw
    refine Circle.ext ?_
    show (ρ (g * w) : ℂ) = g * ρ w
    rw [hρ _ (mul_ne_zero (Circle.coe_ne_zero g) hw'), hρ w hw', norm_mul, Circle.norm_coe, one_mul,
      mul_div_assoc]

/-- The universal space of a discrete group has an equivariant map to the join. -/
theorem exists_joinMap_of_discreteTopology (G : Type u) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] :
    ∃ f : C(UniversalSpace G, MilnorJoin.Point G), ∀ (g : G) p, f (g • p) = g • f p := by
  classical
  let v : G → BoundedContinuousFunction G ℝ := fun g => .indicator {g} (isClopen_discrete _)
  let L : G → C(G, G) := fun g => ⟨fun h => g⁻¹ * h, continuous_of_discreteTopology⟩
  let T : G → BoundedContinuousFunction G ℝ →ₗ[ℝ] BoundedContinuousFunction G ℝ := fun g =>
    { toFun := fun f => f.compContinuous (L g)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hv : ∀ g h, v (g * h) = T g (v h) := fun g h => by
    ext k
    show Set.indicator {g * h} 1 k = Set.indicator {h} 1 (g⁻¹ * k)
    simp [Set.indicator_apply, inv_mul_eq_iff_eq_mul]
  have hT : ∀ g f, T g⁻¹ (T g f) = f := fun g f => by
    ext k
    show f (g⁻¹ * (g⁻¹⁻¹ * k)) = f k
    rw [inv_inv, inv_mul_cancel_left]
  have hle : ∀ g f f', dist (T g f) (T g f') ≤ dist f f' := fun g f f' => by
    have := (BoundedContinuousFunction.lipschitz_compContinuous (L g)).dist_le_mul f f'
    rwa [NNReal.coe_one, one_mul] at this
  have hdist : ∀ g f f', dist (T g f) (T g f') = dist f f' := fun g f f' =>
    (hle g f f').antisymm (by simpa only [hT] using hle g⁻¹ (T g f) (T g f'))
  -- different members of the orbit have distance one
  have hone : ∀ g h, dist (v g) (v h) < 1 → g = h := fun g h hgh => by
    by_contra hne
    have := (BoundedContinuousFunction.dist_coe_le_dist (f := v g) (g := v h) g).trans_lt hgh
    simp [v, hne] at this
  let τ : BoundedContinuousFunction G ℝ → ℝ := fun f => max 0 (1 / 2 - Metric.infDist f (range v))
  have hτ : ∀ f, τ f ≠ 0 → ∃ g, dist f (v g) < 1 / 2 := fun f hf => by
    have h : Metric.infDist f (range v) < 1 / 2 := by
      by_contra h
      exact hf (max_eq_left (by linarith))
    obtain ⟨_, ⟨g, rfl⟩, hg⟩ := (Metric.infDist_lt_iff (range_nonempty v)).1 h
    exact ⟨g, hg⟩
  let ρ : BoundedContinuousFunction G ℝ → G := fun f =>
    if h : ∃ g, dist f (v g) < 1 / 2 then h.choose else 1
  have hρ : ∀ f g, dist f (v g) < 1 / 2 → ρ f = g := fun f g hg => by
    have h : ∃ g, dist f (v g) < 1 / 2 := ⟨g, hg⟩
    simp only [ρ, dif_pos h]
    refine hone _ _ ((dist_triangle_left _ _ f).trans_lt ?_)
    linarith [h.choose_spec]
  refine exists_joinMap (V := BoundedContinuousFunction G ℝ) (v := v)
    continuous_of_discreteTopology (T := T) hv (τ := τ)
    (continuous_const.max (continuous_const.sub (Metric.continuous_infDist_pt _)))
    (fun f => le_max_left _ _) (fun g f => ?_) ?_ (ρ := ρ) ?_ fun g f hf => ?_
  · have hr : T g '' range v = range v := by
      rw [← range_comp, ← (Equiv.mulLeft g).surjective.range_comp v]
      exact congrArg range (funext fun h => (hv g h).symm)
    have : Metric.infDist (T g f) (range v) = Metric.infDist f (range v) := by
      conv_lhs => rw [← hr]
      exact Metric.infDist_image (Isometry.of_dist_eq (hdist g))
    simp only [τ, this]
  · simp [τ, Metric.infDist_zero_of_mem (mem_range_self (f := v) 1)]
  · intro f hf
    obtain ⟨g, hg⟩ := hτ f hf
    refine (ContinuousAt.congr (f := fun _ => g) continuousAt_const ?_).continuousWithinAt
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.2 hg)] with f' hf'
    exact (hρ f' g hf').symm
  · obtain ⟨h, hh⟩ := hτ f hf
    rw [hρ f h hh]
    refine hρ _ _ ?_
    rwa [hv, hdist]

/-- The Gram–Schmidt process commutes with linear isometries. -/
theorem gramSchmidt_comp_linearIsometry {𝕜 E F ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [LinearOrder ι]
    [LocallyFiniteOrderBot ι] [WellFoundedLT ι] (U : E →ₗᵢ[𝕜] F) (f : ι → E) (i : ι) :
    gramSchmidt 𝕜 (U ∘ f) i = U (gramSchmidt 𝕜 f i) := by
  induction i using WellFoundedLT.induction with
  | _ i ih =>
    rw [gramSchmidt_def, gramSchmidt_def, map_sub, map_sum]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun j hj => ?_)
    rw [ih j (Finset.mem_Iio.1 hj)]
    simp [Submodule.starProjection_singleton]

/-- The orthonormal tuples of the Gram–Schmidt process commute with linear isometries. -/
theorem gramSchmidtNormed_comp_linearIsometry {𝕜 E F ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [LinearOrder ι]
    [LocallyFiniteOrderBot ι] [WellFoundedLT ι] (U : E →ₗᵢ[𝕜] F) (f : ι → E) (i : ι) :
    gramSchmidtNormed 𝕜 (U ∘ f) i = U (gramSchmidtNormed 𝕜 f i) := by
  simp [gramSchmidtNormed, gramSchmidt_comp_linearIsometry]

/-- The columns of a square matrix as vectors of the Hermitian space. -/
def columns {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (A.col j)

/-- The columns of an invertible matrix are independent. -/
theorem linearIndependent_columns {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.det ≠ 0) :
    LinearIndependent ℂ (columns A) :=
  (Matrix.linearIndependent_cols_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det A).2
    (isUnit_iff_ne_zero.2 hA))).map' (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm.toLinearMap
    (LinearEquiv.ker _)

/-- The columns of the product with a unitary matrix are the images under an isometry. -/
theorem exists_columns_mul {n : ℕ} (g : Matrix.unitaryGroup (Fin n) ℂ) :
    ∃ U : EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n),
      (∀ x, U x = WithLp.toLp 2 (g.1.mulVec x.ofLp)) ∧ ∀ A, columns (g.1 * A) = U ∘ columns A := by
  refine ⟨(Matrix.toEuclideanLin g.1).isometryOfInner fun x y => ?_, fun x => rfl, fun A => rfl⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  show g.1.mulVec y.ofLp ⬝ᵥ star (g.1.mulVec x.ofLp) = y.ofLp ⬝ᵥ star x.ofLp
  rw [Matrix.star_mulVec, dotProduct_comm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    ← Matrix.star_eq_conjTranspose, Matrix.UnitaryGroup.star_mul_self, Matrix.one_mulVec,
    dotProduct_comm]

/-- The universal space of a unitary group has an equivariant map to the join. -/
theorem exists_joinMap_unitaryGroup (n : ℕ) :
    ∃ f : C(UniversalSpace (Matrix.unitaryGroup (Fin n) ℂ),
        MilnorJoin.Point (Matrix.unitaryGroup (Fin n) ℂ)),
      ∀ (g : Matrix.unitaryGroup (Fin n) ℂ) p, f (g • p) = g • f p := by
  classical
  let F : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ := fun A =>
    .of fun i j => gramSchmidtNormed ℂ (columns A) j i
  have hF : ∀ A : Matrix (Fin n) (Fin n) ℂ, A.det ≠ 0 → F A ∈ Matrix.unitaryGroup (Fin n) ℂ :=
    fun A hA => by
      rw [Matrix.mem_unitaryGroup_iff']
      ext i j
      have := orthonormal_iff_ite.1
        (gramSchmidtNormed_orthonormal (linearIndependent_columns hA)) i j
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at this
      rw [Matrix.one_apply, ← this]
      rfl
  let ρ : Matrix (Fin n) (Fin n) ℂ → Matrix.unitaryGroup (Fin n) ℂ := fun A =>
    if h : A.det ≠ 0 then ⟨F A, hF A h⟩ else 1
  have hρ : ∀ A, A.det ≠ 0 → (ρ A).1 = F A := fun A hA => by
    simp only [ρ, dif_pos hA]
  have hdet : ∀ (g : Matrix.unitaryGroup (Fin n) ℂ) (A : Matrix (Fin n) (Fin n) ℂ),
      ‖(g.1 * A).det‖ = ‖A.det‖ := fun g A => by
    have : ‖g.1.det‖ = 1 := CStarRing.norm_of_mem_unitary (E := ℂ) (Matrix.det_of_mem_unitary g.2)
    rw [Matrix.det_mul, norm_mul, this, one_mul]
  refine exists_joinMap (V := Matrix (Fin n) (Fin n) ℂ) (v := fun g => g.1) continuous_subtype_val
    (T := fun g => LinearMap.mulLeft ℝ g.1) (fun g h => rfl) (τ := fun A => ‖A.det‖)
    (continuous_id.matrix_det.norm) (fun A => norm_nonneg _) hdet (by simp) (ρ := ρ) ?_
    fun g A hA => ?_
  · rw [IsInducing.subtypeVal.continuousOn_iff]
    refine ContinuousOn.congr (f := F) ?_ fun A hA => hρ A (norm_ne_zero_iff.1 hA)
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_matrix fun i j => ?_
    exact (EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp
      (WebsterWilliamson.continuous_gramSchmidtNormed (𝕜 := ℂ)
        (f := fun A : {A : Matrix (Fin n) (Fin n) ℂ | ‖A.det‖ ≠ 0} => columns A.1)
        (continuous_pi fun k => (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l =>
          (continuous_apply_apply l k).comp continuous_subtype_val))
        (fun A => linearIndependent_columns (norm_ne_zero_iff.1 A.2)) j)
  · have hA' : A.det ≠ 0 := norm_ne_zero_iff.1 hA
    have hg : (g.1 * A).det ≠ 0 := norm_ne_zero_iff.1 ((hdet g A).trans_ne hA)
    obtain ⟨U, hU, hUA⟩ := exists_columns_mul g
    refine Subtype.ext ?_
    show (ρ (g.1 * A)).1 = g.1 * (ρ A).1
    rw [hρ _ hg, hρ A hA']
    ext i j
    show gramSchmidtNormed ℂ (columns (g.1 * A)) j i = _
    rw [hUA, gramSchmidtNormed_comp_linearIsometry, hU]
    rfl

end SharedLemmasB.StepAverage
