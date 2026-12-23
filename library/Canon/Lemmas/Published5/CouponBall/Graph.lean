/-
The ball with one coupon and legs to the marked points of a standard sphere, as a ribbon graph.
-/
import Canon.Lemmas.Published5.CouponBall.Cone
import Canon.Lemmas.Published5.CouponBall.Diagram

/-!
# The graph of a coupon in the ball

The map of the cube into the ball carries the diagram of one coupon with vertical legs to the graph
of one coupon with legs on the rays to the marked points of the standard decorated sphere.

## Main definitions and results

* `Published5.CouponModel.graph B U d hd h0 f`: the ribbon graph.
* `Published5.CouponModel.image_figure_graph`: its figure in space.
-/

open scoped Manifold ContDiff Topology
open BordismB QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory MonoidalCategory Set CGP
  CGP.DecoratedSurface CGP.UnitBall Filter

noncomputable section

namespace Published5.CouponModel

variable (n : ℕ)

/-- The leg of index `k` stands under the marked point of index `k`. -/
theorem coordA_place (k : ℕ) (x : ℝ) :
    coordA n (x, place n k) = IsStandardSphere.scale n * k - 1 := by
  have h : (n : ℝ) + 3 ≠ 0 := by positivity
  simp only [coordA, place]
  field_simp
  ring

/-- The leg of index `k` stands under the marked point of index `k`. -/
theorem direction_place (k : ℕ) :
    direction n (1 / 2, place n k) = IsStandardSphere.point n k := by
  refine Subtype.ext ?_
  simp only [direction, IsStandardSphere.point, coordA_place, coordB]
  rw [IsStandardSphere.planeVector_eq]
  congr 1 <;> simp

/-- The length of the framing vector of a leg. -/
def weight (k : ℕ) : ℝ :=
  (1 + (IsStandardSphere.scale n * k - 1) ^ 2) / (2 * IsStandardSphere.scale n)

/-- The framing vectors of the legs are not zero. -/
theorem weight_pos (k : ℕ) : 0 < weight n k :=
  div_pos (by positivity) (mul_pos two_pos (IsStandardSphere.scale_pos n))

/-- The map of the square to the sphere is smooth. -/
theorem contMDiff_direction : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (direction n) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hA : ContDiff ℝ ∞ (coordA n) := by
    unfold coordA
    fun_prop
  have hB : ContDiff ℝ ∞ (coordB n) := by
    unfold coordB
    fun_prop
  have hs : ContDiff ℝ ∞ fun q : ℝ × ℝ => stereoVector (coordA n q) (coordB n q) := by
    unfold stereoVector
    refine ((contDiff_const.add ((hA.pow 2).add (hB.pow 2))).inv fun q => by positivity).smul
      ((((contDiff_const.mul hA).smul contDiff_const).add
        ((contDiff_const.mul hB).smul contDiff_const)).add
          ((contDiff_const.sub ((hA.pow 2).add (hB.pow 2))).smul contDiff_const))
  exact ContMDiff.codRestrict_sphere hs.contMDiff fun q => mem_sphere_zero_iff_norm.2
    (norm_stereoVector _ _)

/-- The framing vector of a leg goes to minus the framing vector of the marked point. -/
theorem fderiv_direction_place (k : ℕ) :
    fderiv ℝ (fun q => ((direction n q).1 : EuclideanSpace ℝ (Fin 3))) (1 / 2, place n k)
      (weight n k, 0) = -EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hd : DifferentiableAt ℝ (fun q => ((direction n q).1 : EuclideanSpace ℝ (Fin 3)))
      (1 / 2, place n k) :=
    ((contMDiff_coe_sphere (m := ∞)).comp (contMDiff_direction n)).contDiff.differentiable
      (by simp) _
  have hl : HasDerivAt (fun t : ℝ => ((1 / 2, place n k) : ℝ × ℝ) + t • ((weight n k : ℝ), (0 : ℝ)))
      ((weight n k : ℝ), (0 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((weight n k : ℝ), (0 : ℝ))).const_add
      ((1 / 2, place n k) : ℝ × ℝ)
  refine (hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).unique ?_
  refine ((hasDerivAt_stereoVector_imaginary (IsStandardSphere.scale n * k - 1)
    (-(IsStandardSphere.scale n * weight n k))).congr_of_eventuallyEq
      (Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · simp only [Function.comp_apply, direction, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero,
      coordA_place, coordB]
    congr 1
    simp
    ring
  · have hs := IsStandardSphere.scale_pos n
    rw [← neg_one_smul ℝ (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))]
    congr 1
    simp only [weight]
    field_simp

/-- The part of space on which the map is used. -/
def nhd : Set (ℝ × ℝ × ℝ) :=
  {p | 0 < p.2.2 ∧ p.2.2 < 1}

/-- This part is open. -/
theorem isOpen_nhd : IsOpen nhd :=
  (isOpen_lt continuous_const continuous_snd.snd).inter
    (isOpen_lt continuous_snd.snd continuous_const)

/-- This part is not empty. -/
theorem nonempty_nhd : nhd.Nonempty :=
  ⟨(0, 0, 1 / 2), by norm_num [nhd]⟩

/-- The map carries this part into the open ball. -/
theorem cone_mem_ball {p : ℝ × ℝ × ℝ} (hp : p ∈ nhd) :
    (cone n p).1 ^ 2 + (cone n p).2.1 ^ 2 + (cone n p).2.2 ^ 2 < 1 := by
  rw [sq_cone]
  nlinarith [hp.1, hp.2]

variable {r : ℕ} [NeZero r] (B : UnitBall.Model) (U : List (WeightModuleB r × Bool))
  (d : Fin U.length → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
  (hd : ∀ k, WeightModuleB.hasDegree r (d k) U[k].1)
  (h0 : ∑ k : Fin U.length, (if U[k].2 then d k else -d k) = 0)

/-- The map `ι` undoes `σ` on the closed ball. -/
private theorem ι_σ {p : ℝ × ℝ × ℝ} (hp : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1) :
    B.ι (B.σ p) = p := by
  obtain ⟨-, -, hrange, -⟩ := B.isSpaceModel
  have hp' : p ∈ range B.ι := by
    rw [hrange]
    exact hp
  obtain ⟨x, rfl⟩ := hp'
  rw [B.σ_ι]

/-- The open unit ball of space is open. -/
private theorem isOpen_openBall :
    IsOpen {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < 1} :=
  isOpen_lt (by fun_prop) continuous_const

/-- The embedding of the cube into the ball. -/
def chart (p : ℝ × ℝ × ℝ) : B.W.carrier :=
  B.σ (cone n p)

/-- In space the embedding is the map of the cube. -/
theorem ι_chart {p : ℝ × ℝ × ℝ} (hp : p ∈ nhd) : B.ι (chart n B p) = cone n p :=
  ι_σ B (cone_mem_ball n hp).le

omit [NeZero r] in
/-- Near the top face the embedding is a product with the collar over the marked points. -/
theorem isProductEnd (k : Fin U.length) :
    IsProductEnd B.W.outCollar nhd (chart U.length B) true
      ((1 / 2, place U.length k), (weight U.length k, 0), U[k].1, U[k].2)
      (IsStandardSphere.mark U d hd k) := by
  refine ⟨rfl, rfl, direction U.length, fun u => 1 - u, univ, 1 / 16, isOpen_univ, mem_univ _,
    by norm_num, Continuous.continuousOn (by fun_prop),
    fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩, ?_, direction_place _ _, ?_, ?_⟩
  · have hk : ContinuousAt (fun u : ℝ => 1 - u) 0 := by fun_prop
    have hk' := hk.tendsto
    rw [sub_zero] at hk'
    exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa [level] using hk')
  · have key := Model.spaceVector_mfderiv
      (((contMDiff_direction U.length).mdifferentiable (by simp)) (1 / 2, place U.length k))
      (weight U.length k, 0)
    rw [fderiv_direction_place, direction_place] at key
    have hv := spaceVector_sphereTangent (IsStandardSphere.point U.length k)
      (EuclideanSpace.single 1 1) (inner_single_one (IsStandardSphere.point_apply_one _ _))
    exact spaceVector_injective (IsStandardSphere.point U.length k)
      (key.trans ((congrArg Neg.neg hv.symm).trans (map_neg _ _).symm))
  · rintro q - u ⟨hu0, hu1⟩
    have hmem : ((q.1, q.2, 1 - u) : ℝ × ℝ × ℝ) ∈ nhd :=
      ⟨by simp only; linarith, by simp only; linarith⟩
    refine ⟨hmem, ?_⟩
    have hcoord : (Manifold.halfLineMk u).1 0 = u := Manifold.halfLineCoord_mk_of_nonneg hu0.le
    have hι : B.ι (B.W.outCollar (Manifold.halfLineMk u, direction U.length q)) =
        cone U.length (q.1, q.2, 1 - u) := by
      rw [B.ι_outCollar _ (by rw [hcoord]; linarith) _, hcoord]
      simp [cone, spherePoint]
    change B.σ (cone U.length (q.1, q.2, 1 - u)) = _
    rw [← hι, B.σ_ι]

/-- The ribbon graph of one coupon coloured by `f` with legs to the marked points of the standard
sphere. -/
def graph (f : 𝟙_ (WeightModuleB r) ⟶ tensorList (U.map fun u => if u.2 then u.1 else u.1ᘁ)) :
    CobordismGraph (S := DecoratedSurface.empty r) (S' := standardSphere U d hd h0) B.W where
  bottom := Boundary.empty
  top := top (weight U.length) (weight_pos U.length) U
  diagram := diagram (weight U.length) (weight_pos U.length) U f
  nhd := nhd
  chart _ := chart U.length B
  isOpen_nhd := isOpen_nhd
  support_subset_nhd := fun _ hp => hp.2.2
  contMDiffOn_chart _ := B.contMDiffOn_σ.comp
    (contDiff_cone U.length).contMDiff.contMDiffOn fun _ hp => cone_mem_ball _ hp
  injOn_chart _ p hp q hq h := by
    have h' := congrArg B.ι h
    rw [ι_chart _ B hp, ι_chart _ B hq] at h'
    exact injOn_cone _ hp.1 hq.1 h'
  preservesAt_chart _ p hp :=
    Manifold.Orientation.PreservesAt.comp (B.preservesAt_σ _ (cone_mem_ball _ hp))
      (Pants.preservesAt_of_det3_fderiv_pos (det3_fderiv_cone_pos _ hp.1))
      ((B.contMDiffOn_σ.contMDiffAt
        (isOpen_openBall.mem_nhds (cone_mem_ball _ hp))).mdifferentiableAt (by simp))
      ((contDiff_cone U.length).contMDiff.mdifferentiable (by simp) p)
  bottom_end a ha := (Set.notMem_empty a ha).elim
  marks_bottom p hp := (Set.notMem_empty p hp).elim
  top_end := by
    rintro _ ⟨k, rfl⟩
    exact ⟨_, ⟨k, rfl⟩, nonempty_nhd, isProductEnd B U d hd k⟩
  marks_top := by
    rintro _ ⟨k, rfl⟩
    exact ⟨_, ⟨k, rfl⟩, nonempty_nhd, isProductEnd B U d hd k⟩

end Published5.CouponModel
