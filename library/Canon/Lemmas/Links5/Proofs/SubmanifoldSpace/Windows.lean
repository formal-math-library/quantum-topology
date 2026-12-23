import Canon.CobordismLow.Structured.Proofs.Continuous.Comparison
import Canon.CobordismProgram.Collapse.Proofs.BordismLoops
import Canon.Lemmas.CobordismProgram.Theta.Riemannian
import Canon.Lemmas.Links5.Proofs.SubmanifoldSpace.Stretch
import Canon.Lemmas.Links5.Proofs.SubmanifoldSpace.Tuples
import Canon.Published5.BordismLoops

/-!
# The windows of families of bordisms as members

The closed manifolds seen in a family of bordisms are those of the proof with stretched times.

## Main results

* `Links5.SubmanifoldSpace.tupleMember_windowTuple`
-/

open Set Bundle HigherBord Published5 Canon Canon.Bordism CobordismLow
open CobordismProgram CobordismProgram.Submanifolds CobordismProgram.Theta
open CobordismProgram.Collapse

noncomputable section

namespace Links5.SubmanifoldSpace

/-- Squashing after a stretch is the sigmoid function scaled to `(-1, 1)`. -/
theorem squashCoord_stretchCoord (x : ℝ) :
    squashCoord 1 (stretchCoord 0 x) = 2 * Real.sigmoid x - 1 := by
  have h : √(1 + (1 * Real.sinh (x / 2)) ^ 2) = Real.cosh (x / 2) := by
    rw [one_mul, add_comm, ← Real.cosh_sq, Real.sqrt_sq (Real.cosh_pos _).le]
  have h1 := Real.cosh_pos (x / 2)
  have h2 : Real.exp (-x) * Real.exp (x / 2) = Real.exp (-(x / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 := Real.exp_pos (-x)
  have h4 := Real.cosh_add_sinh (x / 2)
  have h5 := Real.cosh_sub_sinh (x / 2)
  rw [stretchCoord, sub_zero, one_mul, zero_mul, add_zero, squashCoord, h, Real.sigmoid_def]
  field_simp
  linear_combination Real.exp (-x) * h4 + h2 - h5

/-- The derivatives of the two coordinates. -/
theorem deriv_squashCoord_stretchCoord (x : ℝ) :
    deriv (squashCoord 1) (stretchCoord 0 x) * deriv (stretchCoord 0) x =
      2 * deriv Real.sigmoid x := by
  have h := ((hasDerivAt_squashCoord 1 (stretchCoord 0 x)).differentiableAt.hasDerivAt.comp x
    (hasDerivAt_stretchCoord 0 x).differentiableAt.hasDerivAt).deriv
  rw [← h, show squashCoord 1 ∘ stretchCoord 0 = fun x => 2 * Real.sigmoid x - 1 from
    funext squashCoord_stretchCoord]
  exact ((differentiableAt_sigmoid.hasDerivAt.const_mul 2).sub_const 1).deriv

variable {d m r : ℕ} {X : Type} [TopologicalSpace X] {θ : C(X, TopCat.infiniteGrassmannian d)}
  {a : SimplexCategory} {p : StableStrTuple (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d d m
    (fun _ => a.len) a.len}

variable (p) in
/-- The points of the windows of the two maps from bordisms to closed manifolds. -/
theorem windowPoint_eq (s : TopologicalSimplex a.len) (e : EuclideanSpace ℝ (Fin (d + r))) :
    windowPoint p.1.1 (.ofStdSimplex s) e = coordEquiv d r
      (windowMap (meanLo (strToFields p).family.intervals)
        (meanHi (strToFields p).family.intervals) (stretchTimes 0 e, s)) := by
  simp only [windowMap, stretchTimes, ContinuousLinearEquiv.apply_symm_apply,
    squashCoord_stretchCoord]
  refine Prod.ext rfl (funext fun i => (AffineMap.lineMap_apply_ring' _ _ _).trans ?_)
  let A : ℝ := meanEnd (p.1.1 i).a (.ofStdSimplex s)
  let B : ℝ := meanEnd (p.1.1 i).b (.ofStdSimplex s)
  let x : ℝ := Real.sigmoid (e (Fin.castAdd r i))
  change x * (B - A) + A = (A + B) / 2 + (B - A) / 2 * (2 * x - 1)
  ring

variable (p) in
/-- The vectors in the windows of the two maps from bordisms to closed manifolds. -/
theorem fderiv_windowPoint_eq (s : TopologicalSimplex a.len)
    (e v : EuclideanSpace ℝ (Fin (d + r))) :
    fderiv ℝ (windowPoint p.1.1 (.ofStdSimplex s)) e v = coordEquiv d r (scaleTimes d r
      (windowFactor (meanLo (strToFields p).family.intervals)
        (meanHi (strToFields p).family.intervals) (stretchTimes 0 e, s))
          (scaleTimes d r (stretchFactor 0 e) v)) := by
  refine (fderiv_windowPoint_apply _ _ _ _).trans ?_
  simp only [scaleTimes_apply, windowFactor, stretchTimes, ContinuousLinearEquiv.apply_symm_apply]
  refine Prod.ext rfl (funext fun i => ?_)
  let x : ℝ := e (Fin.castAdd r i)
  let y : ℝ := v (Fin.castAdd r i)
  let c : ℝ := meanEnd (p.1.1 i).b (.ofStdSimplex s) - meanEnd (p.1.1 i).a (.ofStdSimplex s)
  change deriv Real.sigmoid x * c * y =
    c / 2 * deriv (squashCoord 1) (stretchCoord 0 x) * (deriv (stretchCoord 0) x * y)
  linear_combination -(c / 2 * y) * deriv_squashCoord_stretchCoord x

/-- The graph of the windows of a tuple of bordisms, in the coordinates of the proof. -/
theorem mem_graph_windowTuple (hr : FitsIn p r) (s : TopologicalSimplex a.len)
    {e v : EuclideanSpace ℝ (Fin (d + r))}
    {z : TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ)} {j : Fin m} :
    ((e, v), z) ∈ ((windowTuple hr s).part {j}).graph ↔
      ((FramedTuple.pointInf (ofCoords d r (windowMap (meanLo (strToFields p).family.intervals)
        (meanHi (strToFields p).family.intervals) (stretchTimes 0 e, s)), stdToExt s),
          ofCoords d r (scaleTimes d r (windowFactor (meanLo (strToFields p).family.intervals)
            (meanHi (strToFields p).family.intervals) (stretchTimes 0 e, s))
              (scaleTimes d r (stretchFactor 0 e) v))), z) ∈ p.1.2 j := by
  have h (x : EuclideanSpace ℝ (Fin (d + r))) :
      ofCoords d r x = (extendZero r (coordEquiv d r x).1, (coordEquiv d r x).2) := inclLinear_eq _
  rw [graph_windowTuple, mem_preimage, biUnion_singleton, windowGraph, windowTotal,
    fderiv_windowPoint_eq, windowPoint_eq, h, h]
  rfl

/-- The value of a tuple of bordisms at a point, given by a frame and the vectors it
corresponds to. -/
theorem pointValue_strToFields {x : Canon.Bordism.Ambient d} {s : TopologicalSimplex a.len}
    (h : (x, s) ∈ (strToFields p).family.total) {z : Frames θ × (Fin d → Canon.Bordism.Ambient d)}
    {β : Fin m} (hz : ∀ c : Fin d → ℝ, ((FramedTuple.pointInf (x, stdToExt s), ∑ j, c j • z.2 j),
      TotalSpace.mk' _ z.1.proj (∑ j, c j • z.1.basis j)) ∈ p.1.2 β) :
    Opens.value (strToFields p) ⟨_, h⟩ = Quotient.mk _ z ∧
      pointValue (strToFields p) r ⟨_, h⟩ = ((z.1.proj, β), frameColumns (toCoords d r) z) := by
  have hc : Opens.value (strToFields p) ⟨_, h⟩ = Quotient.mk _ z := classAt_eq_of_isRepAt
    ⟨_, FramedParamFamily.mem_total_of_mem_pull (g := stdIncl a.len) h⟩ ⟨β, hz⟩
  refine ⟨hc, ?_⟩
  rw [pointValue, hc, label_eq_of_mem (strToFields p).family (β := β) ⟨_, hz 0, rfl⟩]
  rfl

/-- The vectors at a point of a family of bordisms lie in the first `d + r` coordinates. -/
theorem ofCoords_toCoords_sum (hq : HasHeights (strToFields p) r) {x : Canon.Bordism.Ambient d}
    {s : TopologicalSimplex a.len} (h : (x, s) ∈ (strToFields p).family.total)
    {z : Frames θ × (Fin d → Canon.Bordism.Ambient d)}
    (hz : Opens.value (strToFields p) ⟨_, h⟩ = Quotient.mk _ z) (k : Fin d → ℝ) :
    ofCoords d r (toCoords d r (∑ j, k j • z.2 j)) = ∑ j, k j • z.2 j := by
  have ha := ((strToFields p).str : TangentField (structureClassType d (Frames θ))
    (strToFields p).family.total).isAdmissible ⟨_, h⟩
  obtain ⟨v, hv⟩ := verticalTangent_le_range hq h ((ha z.1 z.2 hz).2 ▸ Submodule.sum_mem _
    fun j _ => Submodule.smul_mem _ (k j) (Submodule.subset_span (mem_range_self j)))
  rw [← hv]
  simp [ofCoords, toCoords_inclLinear]

/-- The linear map given by a frame and vectors. -/
theorem columnsMap_frameColumns_vec {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Canon.Bordism.Ambient d →L[ℝ] E) (z : Frames θ × (Fin d → Canon.Bordism.Ambient d))
    (w : TangentialFibre θ z.1.proj) : columnsMap (frameColumns L z) (TangentialFibre.vec w) =
      L (∑ j, inner ℝ (z.1.basis j) w • z.2 j) := by
  rw [columnsMap_frameColumns, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]
  exact congrArg (· • L (z.2 j)) (real_inner_comm (z.1.basis j) w)

/-- The windows of a tuple of bordisms as a member. -/
theorem tupleMember_windowTuple (hr : FitsIn p r) (hq : HasHeights (strToFields p) r)
    (s : TopologicalSimplex a.len) : tupleMember (windowTuple hr s) =
      stretchMember 0 (diagonalMember (strToFields p) r s) := by
  let σ := strToFields p
  funext e
  let c := windowFactor (meanLo σ.family.intervals) (meanHi σ.family.intervals)
    (stretchTimes 0 e, s)
  have hc (i) : c i * c⁻¹ i = 1 :=
    mul_inv_cancel₀ (windowFactor_pos _ _ (meanLo_lt_meanHi _) _ i).ne'
  have hc' (i) : stretchFactor 0 e i * (stretchFactor 0 e)⁻¹ i = 1 :=
    mul_inv_cancel₀ (stretchFactor_pos 0 e i).ne'
  let u := windowMap (meanLo σ.family.intervals) (meanHi σ.family.intervals) (stretchTimes 0 e, s)
  change _ = ((boxMember σ r s u).map _).map _
  by_cases h : (ofCoords d r u, s) ∈ σ.family.total
  · obtain ⟨z, β, hz⟩ := exists_isRepAt p
      (FramedParamFamily.mem_total_of_mem_pull (g := stdIncl a.len) h)
    obtain ⟨hz', hv⟩ := pointValue_strToFields (r := r) h hz
    rw [boxMember, dif_pos h, hv]
    let S := (scaleTimes d r (stretchFactor 0 e)⁻¹).comp (scaleTimes d r c⁻¹)
    have hF : (fun i => S (frameColumns (toCoords d r) z i)) =
        frameColumns (S.comp (toCoords d r)) z := funext fun i => by simp [frameColumns]
    have hy : toMember ((windowTuple hr s).part {β}) e =
        some (z.1.proj, frameColumns (S.comp (toCoords d r)) z) := by
      refine toMember_eq_some (fun i => ?_) fun w => ?_
      · exact (columnsMap_frameColumns _ z _).trans (Finset.sum_congr rfl fun j _ =>
          congrArg (· • _) ((projColumn_spec _ i).2 _ (TangentialFibre.vec_mem _)))
      · have hS (x) : scaleTimes d r c (scaleTimes d r (stretchFactor 0 e) (S x)) = x :=
          (congrArg _ (scaleTimes_scaleTimes d r hc' _)).trans (scaleTimes_scaleTimes d r hc x)
        have hw := hz fun j => inner ℝ (z.1.basis j) w
        rw [z.1.basis.sum_repr' w, ← ofCoords_toCoords_sum hq h hz'] at hw
        rw [columnsMap_frameColumns_vec, mem_graph_windowTuple, ContinuousLinearMap.comp_apply, hS]
        exact hw
    exact tupleMember_eq_some.2 (hy.trans (congrArg (fun b => some (z.1.proj, b)) hF.symm))
  · rw [boxMember, dif_neg h]
    refine Option.eq_none_iff_forall_ne_some.2 fun y hy => h ?_
    have hy' := (mem_graph (p := ((e, _), ⟨y.1.1, 0⟩))).2 ⟨_, tupleMember_eq_some.1 hy, rfl, rfl⟩
    exact mem_iUnion.2 ⟨y.1.2, _, (mem_graph_windowTuple hr s).1 hy', rfl⟩

end Links5.SubmanifoldSpace
