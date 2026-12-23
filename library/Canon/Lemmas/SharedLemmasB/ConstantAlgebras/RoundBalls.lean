/-
Round balls in open sets with coordinates.
-/
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.UnitInterval

/-!
# Round balls in open sets with coordinates

An open set `W` with coordinates in the unit ball of a normed space contains the round balls of
all radii.  Scaling shows that the inclusion of a round ball in `W` is invertible up to isotopy,
that is up to homotopies through open embeddings.

## Main results

* `SharedLemmasB.RoundBall.exists_isotopy_roundBall`: the inclusion is invertible up to isotopy.
-/

open TopologicalSpace Topology Metric Set unitInterval

noncomputable section

namespace SharedLemmasB.RoundBall

variable {X : Type*} [TopologicalSpace X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Scaling of the unit ball by a factor between `0` and `1`. -/
def scaleBall (s : I) (y : ball (0 : E) 1) : ball (0 : E) 1 :=
  ⟨(s : ℝ) • (y : E), by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg s.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) s.2.2).trans_lt (mem_ball_zero_iff.1 y.2)⟩

/-- Scaling is continuous in the factor and the point. -/
theorem continuous_scaleBall :
    Continuous fun p : I × ball (0 : E) 1 => scaleBall p.1 p.2 := by
  unfold scaleBall
  fun_prop

/-- Scaling by a factor other than zero is an open embedding of the ball in itself. -/
theorem isOpenEmbedding_scaleBall {s : I} (hs : s ≠ 0) :
    IsOpenEmbedding (scaleBall (E := E) s) := by
  refine .of_comp _ isOpen_ball.isOpenEmbedding_subtypeVal ?_
  exact (Homeomorph.smulOfNeZero (s : ℝ) fun h => hs (Subtype.ext h)).isOpenEmbedding.comp
    isOpen_ball.isOpenEmbedding_subtypeVal

/-- The factors of an isotopy from the identity to the scaling by `r`. -/
def factor (r : I) (t : I) : I :=
  σ (t * σ r)

/-- The isotopy begins with the factor one. -/
theorem factor_zero (r : I) : factor r 0 = 1 := by simp [factor]

/-- The isotopy ends with the factor `r`. -/
theorem factor_one (r : I) : factor r 1 = r := by simp [factor]

/-- No factor of the isotopy is zero. -/
theorem factor_ne_zero {r : I} (hr : r ≠ 0) (t : I) : factor r t ≠ 0 := by
  intro h
  have h1 : t * σ r = 1 := by simpa [factor] using congrArg σ h
  have h2 : (1 : I) ≤ σ r := h1 ▸ unitInterval.mul_le_right
  exact hr (by simpa using congrArg σ (le_antisymm unitInterval.le_one' h2))

variable {W K : Opens X} (φ : W ≃ₜ ball (0 : E) 1) (hK : K ≤ W)

/-- The open `K` in `W` is star-shaped in the coordinates `φ` of `W`. -/
def IsStar : Prop :=
  ∀ (s : I) (w : K), ((φ.symm (scaleBall s (φ (Set.inclusion hK w))) : W) : X) ∈ K

variable {φ hK}

/-- Scaling of a star-shaped open in the coordinates `φ`. -/
def IsStar.scale (h : IsStar φ hK) (s : I) : C(K, K) where
  toFun w := ⟨φ.symm (scaleBall s (φ (Set.inclusion hK w))), h s w⟩
  continuous_toFun := by
    have := (continuous_scaleBall (E := E)).comp
      ((continuous_const (y := s)).prodMk (φ.continuous.comp (continuous_inclusion hK)))
    exact (continuous_subtype_val.comp (φ.symm.continuous.comp this)).subtype_mk _

/-- Scaling of a star-shaped open by a factor other than zero is an open embedding. -/
theorem IsStar.isOpenEmbedding_scale (h : IsStar φ hK) {s : I} (hs : s ≠ 0) :
    IsOpenEmbedding (h.scale s) := by
  refine .of_comp _ K.2.isOpenEmbedding_subtypeVal ?_
  exact W.2.isOpenEmbedding_subtypeVal.comp (φ.symm.isOpenEmbedding.comp
    ((isOpenEmbedding_scaleBall hs).comp (φ.isOpenEmbedding.comp
      (Opens.isOpenEmbedding_of_le hK))))

/-- Scaling of a star-shaped open is continuous in the factor and the point. -/
theorem IsStar.continuous_scale (h : IsStar φ hK) :
    Continuous fun p : I × K => h.scale p.1 p.2 := by
  have := (continuous_scaleBall (E := E)).comp (continuous_fst.prodMk
    ((φ.continuous.comp (continuous_inclusion hK)).comp (continuous_snd (X := I))))
  exact (continuous_subtype_val.comp (φ.symm.continuous.comp this)).subtype_mk _

/-- Scaling by one changes nothing. -/
theorem IsStar.scale_one (h : IsStar φ hK) (w : K) : h.scale 1 w = w := by
  refine Subtype.ext ?_
  have : scaleBall 1 (φ (Set.inclusion hK w)) = φ (Set.inclusion hK w) :=
    Subtype.ext (one_smul ℝ _)
  exact (congrArg (fun y => ((φ.symm y : W) : X)) this).trans
    (congrArg Subtype.val (φ.symm_apply_apply _))

/-- Scaling of a star-shaped open is isotopic to the identity. -/
theorem IsStar.homotopicWith (h : IsStar φ hK) {r : I} (hr : r ≠ 0) :
    (ContinuousMap.id K).HomotopicWith (h.scale r) fun f => IsOpenEmbedding f :=
  ⟨{ toFun := fun p => h.scale (factor r p.1) p.2
     continuous_toFun := h.continuous_scale.comp
       (((show Continuous (factor r) by unfold factor; fun_prop).comp continuous_fst).prodMk
         continuous_snd)
     map_zero_left := fun w => by rw [factor_zero]; exact h.scale_one w
     map_one_left := fun w => by rw [factor_one]
     prop' := fun t => h.isOpenEmbedding_scale (factor_ne_zero hr t) }⟩

variable (φ)

/-- The round ball of radius `r` in the coordinates `φ`. -/
def roundBall (r : I) : Opens X where
  carrier := Subtype.val '' {w : W | ‖((φ w : ball (0 : E) 1) : E)‖ < r}
  is_open' := W.2.isOpenEmbedding_subtypeVal.isOpenMap _
    (isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp φ.continuous)) continuous_const)

omit [NormedSpace ℝ E] in
/-- A round ball lies in the open set. -/
theorem roundBall_le (r : I) : roundBall φ r ≤ W := by
  rintro _ ⟨w, -, rfl⟩
  exact w.2

omit [NormedSpace ℝ E] in
/-- The points of the round ball of radius `r` have norm less than `r`. -/
theorem norm_lt_of_roundBall {r : I} (w : roundBall φ r) :
    ‖((φ (Set.inclusion (roundBall_le φ r) w) : ball (0 : E) 1) : E)‖ < r := by
  obtain ⟨_, w', hw', rfl⟩ := w
  exact hw'

/-- The norm of a scaled point. -/
theorem norm_scaleBall (s : I) (y : ball (0 : E) 1) :
    ‖((scaleBall s y : ball (0 : E) 1) : E)‖ = s * ‖(y : E)‖ := by
  rw [scaleBall, norm_smul, Real.norm_of_nonneg s.2.1]

/-- The whole open set is star-shaped. -/
theorem isStar_self : IsStar φ le_rfl := fun _ _ => Subtype.property _

/-- Round balls are star-shaped. -/
theorem isStar_roundBall (r : I) : IsStar φ (roundBall_le φ r) := fun s w => by
  refine ⟨_, ?_, rfl⟩
  change ‖((φ (φ.symm _) : ball (0 : E) 1) : E)‖ < r
  rw [φ.apply_symm_apply, norm_scaleBall]
  exact (mul_le_of_le_one_left (norm_nonneg _) s.2.2).trans_lt (norm_lt_of_roundBall φ w)

/-- The inclusion of a round ball is invertible up to isotopy. -/
theorem exists_isotopy_roundBall {r : I} (hr : r ≠ 0) :
    ∃ j : C(W, roundBall φ r), IsOpenEmbedding j ∧
      (ContinuousMap.id (roundBall φ r)).HomotopicWith
        (j.comp ⟨Set.inclusion (roundBall_le φ r), continuous_inclusion _⟩)
          (fun f => IsOpenEmbedding f) ∧
      (ContinuousMap.id W).HomotopicWith
        (ContinuousMap.comp ⟨Set.inclusion (roundBall_le φ r), continuous_inclusion _⟩ j)
          (fun f => IsOpenEmbedding f) := by
  have hr0 : (0 : ℝ) < r := lt_of_le_of_ne r.2.1 fun h => hr (Subtype.ext h.symm)
  let j : C(W, roundBall φ r) :=
    { toFun := fun w => ⟨(isStar_self φ).scale r w, ⟨_, by
        change ‖((φ (φ.symm _) : ball (0 : E) 1) : E)‖ < r
        rw [φ.apply_symm_apply, norm_scaleBall]
        exact mul_lt_of_lt_one_right hr0 (mem_ball_zero_iff.1 (Subtype.property _)), rfl⟩⟩
      continuous_toFun :=
        (continuous_subtype_val.comp ((isStar_self φ).scale r).continuous).subtype_mk _ }
  exact ⟨j, .of_comp _ (Opens.isOpenEmbedding_of_le (roundBall_le φ r))
    ((isStar_self φ).isOpenEmbedding_scale hr),
    (isStar_roundBall φ r).homotopicWith hr, (isStar_self φ).homotopicWith hr⟩

end SharedLemmasB.RoundBall
