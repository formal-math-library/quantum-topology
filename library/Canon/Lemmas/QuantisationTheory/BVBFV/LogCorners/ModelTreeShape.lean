/-
Shapes of all clusters of points of a half space.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.ModelTree
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Shapes of clusters in the half space

A configuration of points of the half space, some of them on its hyperplane, has for each cluster
a centre, which is on the hyperplane if the cluster is bound to it, and a shape: the positions
relative to the centre divided by their norm.  Positions and shapes lie in a space of finite
dimension, and on the closure of their image the shapes still are normalised and restrict to one
another up to factors which are polynomials in them.

## Main definitions

* `QuantisationTheory.BVBFV.clusterCentre`, `QuantisationTheory.BVBFV.relativePositions`: the centre of
  a cluster and the positions relative to it.
* `QuantisationTheory.BVBFV.halfBlowupMap`: the positions and shapes of a configuration.
* `QuantisationTheory.BVBFV.IsShapeSystem`: the relations of shapes.

## Main results

* `QuantisationTheory.BVBFV.IsShapeSystem.of_mem_closure`: they hold on the closure of the image.
-/

open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace QuantisationTheory.BVBFV

variable {P : Type*} [DecidableEq P] {wall : Finset P} {n : ℕ}

/-- The centre of the cluster `C`: the mean of its points, projected to the hyperplane if the
cluster is bound to it. -/
def clusterCentre (C : PointCluster P) (v : P → EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  (C.1.card : ℝ)⁻¹ • ∑ i ∈ C.1, if C.2 then hyperplaneProjection n (v i) else v i

/-- The positions of the points of `C` relative to its centre, zero for the other points. -/
def relativePositions (C : PointCluster P) (v : P → EuclideanSpace ℝ (Fin (n + 1))) (i : P) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  if i ∈ C.1 then v i - clusterCentre C v else 0

omit [DecidableEq P] in
theorem clusterCentre_apply_zero {C : PointCluster P} (h : C.2 = true)
    (v : P → EuclideanSpace ℝ (Fin (n + 1))) : clusterCentre C v 0 = 0 := by
  simp [clusterCentre, h]

omit [DecidableEq P] in
theorem clusterCentre_smul (C : PointCluster P) (a : ℝ)
    (v : P → EuclideanSpace ℝ (Fin (n + 1))) :
    clusterCentre C (a • v) = a • clusterCentre C v := by
  cases h : C.2 <;> simp [clusterCentre, h, ← Finset.smul_sum, smul_comm a]

theorem relativePositions_smul (C : PointCluster P) (a : ℝ)
    (v : P → EuclideanSpace ℝ (Fin (n + 1))) :
    relativePositions C (a • v) = a • relativePositions C v := by
  funext i
  by_cases h : i ∈ C.1 <;> simp [relativePositions, h, clusterCentre_smul, smul_sub]

theorem relativePositions_apply_of_notMem {C : PointCluster P}
    (v : P → EuclideanSpace ℝ (Fin (n + 1))) {i : P} (h : i ∉ C.1) :
    relativePositions C v i = 0 :=
  if_neg h

omit [DecidableEq P] in
/-- The centre of a subcluster of relative positions. -/
theorem clusterCentre_sub {C : PointCluster P} {b : EuclideanSpace ℝ (Fin (n + 1))}
    (hC : C.1.Nonempty) (hb : C.2 = true → b 0 = 0) {v w : P → EuclideanSpace ℝ (Fin (n + 1))}
    (h : ∀ i ∈ C.1, w i = v i - b) : clusterCentre C w = clusterCentre C v - b := by
  have hne : (C.1.card : ℝ) ≠ 0 := by simpa using hC.ne_empty
  unfold clusterCentre
  cases hf : C.2
  all_goals simp only [Bool.false_eq_true, if_false, if_true]
  · rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, smul_sub, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hne, one_smul]
  · rw [Finset.sum_congr rfl fun i hi => by rw [h i hi, map_sub,
      hyperplaneProjection_eq_self (hb hf)], Finset.sum_sub_distrib, smul_sub, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- Relative positions in a subcluster of relative positions are those in the subcluster. -/
theorem relativePositions_relativePositions {C E : PointCluster P} (hC : C.1.Nonempty)
    (h : C ≤ E) (v : P → EuclideanSpace ℝ (Fin (n + 1))) :
    relativePositions C (relativePositions E v) = relativePositions C v := by
  funext i
  by_cases hi : i ∈ C.1
  · have hw : ∀ j ∈ C.1, relativePositions E v j = v j - clusterCentre E v := fun j hj =>
      if_pos (h.1 hj)
    rw [relativePositions, if_pos hi, hw i hi, clusterCentre_sub hC (fun hC2 =>
      clusterCentre_apply_zero (Bool.eq_true_of_true_le (hC2 ▸ h.2)) v) hw, relativePositions,
      if_pos hi]
    abel
  · rw [relativePositions_apply_of_notMem _ hi, relativePositions_apply_of_notMem _ hi]

/-- The cluster is not one point in the place of a cluster: it is not empty, if free it avoids
the hyperplane, and it is not the cluster of one point. -/
def IsProperCluster (wall : Finset P) (C : PointCluster P) : Prop :=
  C.1.Nonempty ∧ (C.2 = false → Disjoint C.1 wall) ∧ ∀ i, leafCluster wall i ≠ C

theorem IsProperCluster.mono {C U : PointCluster P} (hC : IsProperCluster wall C) (h : C ≤ U)
    (hU : U.2 = false → Disjoint U.1 wall) : IsProperCluster wall U := by
  refine ⟨hC.1.mono h.1, hU, fun i hi => hC.2.2 i ?_⟩
  obtain ⟨j, hj⟩ := hC.1
  have hji : j = i := by simpa [← hi, leafCluster] using h.1 hj
  subst hji
  have h1 : C.1 = {j} := Finset.eq_singleton_iff_unique_mem.2
    ⟨hj, fun k hk => by simpa [← hi, leafCluster] using h.1 hk⟩
  refine Prod.ext h1.symm ?_
  cases hf : C.2 with
  | false =>
    simpa [leafCluster] using Finset.disjoint_left.1 (hC.2.1 hf) hj
  | true => exact Bool.eq_true_of_true_le (by simpa [← hi, hf] using h.2)

/-- Being collapsed is inherited by subclusters. -/
theorem relativePositions_eq_zero_of_le {C E : PointCluster P} (hC : C.1.Nonempty) (h : C ≤ E)
    {v : P → EuclideanSpace ℝ (Fin (n + 1))} (hE : relativePositions E v = 0) :
    relativePositions C v = 0 := by
  rw [← relativePositions_relativePositions hC h, hE]
  funext i
  simpa using congrFun (relativePositions_smul C (0 : ℝ) (0 : P → EuclideanSpace ℝ (Fin (n + 1)))) i

omit [DecidableEq P] in
theorem clusterCentre_eq_of_forall {C : PointCluster P} (hC : C.1.Nonempty)
    {v : P → EuclideanSpace ℝ (Fin (n + 1))} {a : EuclideanSpace ℝ (Fin (n + 1))}
    (ha : C.2 = true → a 0 = 0) (h : ∀ i ∈ C.1, v i = a) : clusterCentre C v = a := by
  have hne : (C.1.card : ℝ) ≠ 0 := by simpa using hC.ne_empty
  unfold clusterCentre
  rw [Finset.sum_congr rfl fun i hi => by rw [h i hi], Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hne, one_smul]
  cases hf : C.2
  · rfl
  · simp [hyperplaneProjection_eq_self (ha hf)]

/-- A cluster is collapsed when its points agree, on the hyperplane if it is bound to it. -/
theorem relativePositions_eq_zero_iff {C : PointCluster P} (hC : C.1.Nonempty)
    {v : P → EuclideanSpace ℝ (Fin (n + 1))} :
    relativePositions C v = 0 ↔ ∃ a, (C.2 = true → a 0 = 0) ∧ ∀ i ∈ C.1, v i = a := by
  constructor
  · intro h
    refine ⟨clusterCentre C v, fun h2 => clusterCentre_apply_zero h2 v, fun i hi => ?_⟩
    simpa [relativePositions, hi, sub_eq_zero] using congrFun h i
  · rintro ⟨a, ha, h⟩
    funext i
    by_cases hi : i ∈ C.1
    · simp [relativePositions, hi, clusterCentre_eq_of_forall hC ha h, h i hi]
    · simp [relativePositions, hi]

variable [Fintype P]

/-- The positions, with the shapes of all clusters. -/
abbrev HalfBlowup (P : Type*) (n : ℕ) : Type _ :=
  (P → EuclideanSpace ℝ (Fin (n + 1))) ×
    (PointCluster P → P → EuclideanSpace ℝ (Fin (n + 1)))

/-- The norm of the positions relative to the centre of a cluster. -/
def clusterRadius (C : PointCluster P) (x : P → EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  Real.sqrt (∑ i, ‖relativePositions C x i‖ ^ 2)

/-- The map of a configuration to its positions and shapes. -/
def halfBlowupMap (x : P → EuclideanSpace ℝ (Fin (n + 1))) : HalfBlowup P n :=
  (x, fun C => (clusterRadius C x)⁻¹ • relativePositions C x)

/-- Points in the half space, different from one another, those of `wall` on the hyperplane and
the others above it. -/
def IsHalfConfiguration (wall : Finset P) (x : P → EuclideanSpace ℝ (Fin (n + 1))) : Prop :=
  Function.Injective x ∧ (∀ i ∈ wall, x i 0 = 0) ∧ ∀ i ∉ wall, 0 < x i 0

/-- The positions or the shape of a cluster. -/
def shapeAt (z : HalfBlowup P n) : WithTop (PointCluster P) → P → EuclideanSpace ℝ (Fin (n + 1))
  | none => z.1
  | some C => z.2 C

/-- The pairing of the positions relative to `C` in `v` with the shape of `C`. -/
def shapeFactor (z : HalfBlowup P n) (C : PointCluster P)
    (v : P → EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  ∑ i, ⟪relativePositions C v i, z.2 C i⟫

/-- The whole space or a proper cluster. -/
def IsLevel (wall : Finset P) (E : WithTop (PointCluster P)) : Prop :=
  ∀ C : PointCluster P, E = C → IsProperCluster wall C

/-- Shapes are **compatible**: each is centred and of norm one, they restrict to one another up to
factors, points of `wall` lie on the hyperplane and no point lies below it. -/
structure IsShapeSystem (wall : Finset P) (z : HalfBlowup P n) : Prop where
  /-- A shape is centred. -/
  centred : ∀ C, IsProperCluster wall C → relativePositions C (z.2 C) = z.2 C
  /-- A shape has norm one. -/
  normalised : ∀ C, IsProperCluster wall C → ∑ i, ‖z.2 C i‖ ^ 2 = 1
  /-- Shapes restrict to one another up to factors. -/
  restrict : ∀ C, IsProperCluster wall C → ∀ E, IsLevel wall E →
    (C : WithTop (PointCluster P)) ≤ E →
      relativePositions C (shapeAt z E) = shapeFactor z C (shapeAt z E) • z.2 C
  /-- Points of the wall are on the hyperplane. -/
  height_eq_zero : ∀ E, IsLevel wall E → ∀ i ∈ wall, shapeAt z E i 0 = 0
  /-- No point is below the hyperplane. -/
  height_nonneg : ∀ E, IsLevel wall E → (∀ C : PointCluster P, E = C → C.2 = true) →
    ∀ i, 0 ≤ shapeAt z E i 0

omit [DecidableEq P] in
theorem contDiff_clusterCentre (C : PointCluster P) :
    ContDiff ℝ ∞ (clusterCentre (n := n) C) := by
  unfold clusterCentre
  refine (ContDiff.sum fun i _ => ?_).const_smul _
  cases C.2
  all_goals simp only [Bool.false_eq_true, if_false, if_true]
  all_goals fun_prop

theorem contDiff_relativePositions (C : PointCluster P) :
    ContDiff ℝ ∞ (relativePositions (n := n) C) := by
  refine contDiff_pi.2 fun i => ?_
  unfold relativePositions
  split_ifs
  · exact (contDiff_apply ℝ _ i).sub (contDiff_clusterCentre C)
  · exact contDiff_const

omit [DecidableEq P] in
theorem contDiff_shapeAt (E : WithTop (PointCluster P)) :
    ContDiff ℝ ∞ fun z : HalfBlowup P n => shapeAt z E := by
  cases E
  · exact contDiff_fst
  · exact (contDiff_apply ℝ _ _).comp contDiff_snd

theorem contDiff_shapeFactor (C : PointCluster P) (E : WithTop (PointCluster P)) :
    ContDiff ℝ ∞ fun z : HalfBlowup P n => shapeFactor z C (shapeAt z E) :=
  ContDiff.sum fun i _ => ContDiff.inner ℝ
    ((contDiff_apply ℝ _ i).comp ((contDiff_relativePositions C).comp (contDiff_shapeAt E)))
    ((contDiff_apply ℝ _ i).comp ((contDiff_apply ℝ _ C).comp contDiff_snd))

omit [DecidableEq P] [Fintype P] in
theorem continuous_apply_zero_shapeAt [Fintype P] (E : WithTop (PointCluster P)) (i : P) :
    Continuous fun z : HalfBlowup P n => shapeAt z E i 0 :=
  (EuclideanSpace.proj (0 : Fin (n + 1)) :
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).continuous.comp
    ((continuous_apply i).comp (contDiff_shapeAt E).continuous)

/-- The compatible shapes form a closed set. -/
theorem isClosed_isShapeSystem (wall : Finset P) :
    IsClosed {z : HalfBlowup P n | IsShapeSystem wall z} := by
  have e : {z : HalfBlowup P n | IsShapeSystem wall z} =
      (⋂ C ∈ {C | IsProperCluster wall C}, {z | relativePositions C (z.2 C) = z.2 C}) ∩
      (⋂ C ∈ {C | IsProperCluster wall C}, {z | ∑ i, ‖z.2 C i‖ ^ 2 = 1}) ∩
      (⋂ p ∈ {p : PointCluster P × WithTop (PointCluster P) | IsProperCluster wall p.1 ∧
          IsLevel wall p.2 ∧ (p.1 : WithTop (PointCluster P)) ≤ p.2},
        {z | relativePositions p.1 (shapeAt z p.2) =
          shapeFactor z p.1 (shapeAt z p.2) • z.2 p.1}) ∩
      (⋂ p ∈ {p : WithTop (PointCluster P) × P | IsLevel wall p.1 ∧ p.2 ∈ wall},
        {z | shapeAt z p.1 p.2 0 = 0}) ∩
      (⋂ p ∈ {p : WithTop (PointCluster P) × P | IsLevel wall p.1 ∧
          ∀ C : PointCluster P, p.1 = C → C.2 = true}, {z | 0 ≤ shapeAt z p.1 p.2 0}) := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, and_imp]
    exact ⟨fun h => ⟨⟨⟨⟨h.centred, h.normalised⟩, fun p hC => h.restrict p.1 hC p.2⟩,
        fun p hE => h.height_eq_zero p.1 hE p.2⟩, fun p hE hE' => h.height_nonneg p.1 hE hE' p.2⟩,
      fun ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ => ⟨h1, h2, fun C hC E => h3 (C, E) hC,
        fun E hE i => h4 (E, i) hE, fun E hE hE' i => h5 (E, i) hE hE'⟩⟩
  have hsnd : ∀ C, Continuous fun z : HalfBlowup P n => z.2 C := fun C =>
    (continuous_apply C).comp continuous_snd
  rw [e]
  refine ((((isClosed_biInter fun C _ => ?_).inter (isClosed_biInter fun C _ => ?_)).inter
    (isClosed_biInter fun p _ => ?_)).inter (isClosed_biInter fun p _ => ?_)).inter
      (isClosed_biInter fun p _ => ?_)
  · exact isClosed_eq ((contDiff_relativePositions C).continuous.comp (hsnd C)) (hsnd C)
  · exact isClosed_eq (continuous_finsetSum _ fun i _ =>
      (((continuous_apply i).comp (hsnd C)).norm.pow 2)) continuous_const
  · exact isClosed_eq ((contDiff_relativePositions p.1).continuous.comp
      (contDiff_shapeAt p.2).continuous)
      ((contDiff_shapeFactor p.1 p.2).continuous.smul (hsnd p.1))
  · exact isClosed_eq (continuous_apply_zero_shapeAt p.1 p.2) continuous_const
  · exact isClosed_le continuous_const (continuous_apply_zero_shapeAt p.1 p.2)

theorem sum_norm_sq_relativePositions (C : PointCluster P)
    (x : P → EuclideanSpace ℝ (Fin (n + 1))) :
    ∑ i, ‖relativePositions C x i‖ ^ 2 = clusterRadius C x ^ 2 :=
  (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm

/-- A proper cluster of a configuration has positive radius. -/
theorem clusterRadius_pos {C : PointCluster P} (hC : IsProperCluster wall C)
    {x : P → EuclideanSpace ℝ (Fin (n + 1))} (hx : IsHalfConfiguration wall x) :
    0 < clusterRadius C x := by
  refine (Real.sqrt_nonneg _).lt_of_ne' fun h0 => ?_
  have h1 : relativePositions C x = 0 := funext fun i => by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1
      ((sum_norm_sq_relativePositions C x).trans (by rw [clusterRadius, h0]; simp)) i
      (Finset.mem_univ i)
    simpa using this
  obtain ⟨a, ha, hxa⟩ := (relativePositions_eq_zero_iff hC.1).1 h1
  obtain ⟨i, hi⟩ := hC.1
  have hone : C.1 = {i} := Finset.eq_singleton_iff_unique_mem.2
    ⟨hi, fun j hj => hx.1 ((hxa j hj).trans (hxa i hi).symm)⟩
  refine hC.2.2 i (Prod.ext hone.symm ?_)
  cases hf : C.2 with
  | false => simpa [leafCluster] using Finset.disjoint_left.1 (hC.2.1 hf) hi
  | true =>
    by_contra hw
    have := hx.2.2 i (by simpa [leafCluster] using hw)
    rw [hxa i hi, ha hf] at this
    exact lt_irrefl _ this

/-- On a configuration a factor is the quotient of the radii. -/
theorem shapeFactor_halfBlowupMap {C : PointCluster P} (x : P → EuclideanSpace ℝ (Fin (n + 1)))
    {v : P → EuclideanSpace ℝ (Fin (n + 1))} {a : ℝ}
    (h : relativePositions C v = a • relativePositions C x) :
    shapeFactor (halfBlowupMap x) C v = a * clusterRadius C x := by
  simp only [shapeFactor, halfBlowupMap, h, Pi.smul_apply, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, ← Finset.mul_sum,
    sum_norm_sq_relativePositions]
  rcases eq_or_ne (clusterRadius C x) 0 with h0 | h0
  · simp [h0]
  · field_simp

/-- The shapes of a configuration are compatible. -/
theorem isShapeSystem_halfBlowupMap {x : P → EuclideanSpace ℝ (Fin (n + 1))}
    (hx : IsHalfConfiguration wall x) : IsShapeSystem wall (halfBlowupMap x) := by
  refine ⟨fun C hC => ?_, fun C hC => ?_, fun C hC E hE hle => ?_, fun E hE i hi => ?_,
    fun E hE hE2 i => ?_⟩
  · change relativePositions C ((clusterRadius C x)⁻¹ • relativePositions C x) = _
    rw [relativePositions_smul, relativePositions_relativePositions hC.1 le_rfl]
    rfl
  · simp only [halfBlowupMap, Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      ← Finset.mul_sum, sum_norm_sq_relativePositions]
    rw [← mul_pow, inv_mul_cancel₀ (clusterRadius_pos hC hx).ne', one_pow]
  · obtain ⟨a, ha⟩ : ∃ a : ℝ,
        relativePositions C (shapeAt (halfBlowupMap x) E) = a • relativePositions C x := by
      cases E with
      | top => exact ⟨1, (one_smul ℝ _).symm⟩
      | coe E =>
        refine ⟨(clusterRadius E x)⁻¹, ?_⟩
        change relativePositions C ((clusterRadius E x)⁻¹ • relativePositions E x) = _
        rw [relativePositions_smul, relativePositions_relativePositions hC.1
          (WithTop.coe_le_coe.1 hle)]
    rw [shapeFactor_halfBlowupMap x ha, ha]
    change _ = _ • (clusterRadius C x)⁻¹ • relativePositions C x
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ (clusterRadius_pos hC hx).ne', mul_one]
  · cases E with
    | top => exact hx.2.1 i hi
    | coe E =>
      by_cases hiE : i ∈ E.1
      · have hE2 : E.2 = true := by
          by_contra hf
          exact Finset.disjoint_left.1 ((hE E rfl).2.1 (by simpa using hf)) hiE hi
        change ((clusterRadius E x)⁻¹ • relativePositions E x i) 0 = 0
        simp [relativePositions, hiE, clusterCentre_apply_zero hE2, hx.2.1 i hi]
      · change ((clusterRadius E x)⁻¹ • relativePositions E x i) 0 = 0
        simp [relativePositions, hiE]
  · have hx0 : 0 ≤ x i 0 := by
      by_cases hi : i ∈ wall
      exacts [(hx.2.1 i hi).ge, (hx.2.2 i hi).le]
    cases E with
    | top => exact hx0
    | coe E =>
      change 0 ≤ ((clusterRadius E x)⁻¹ • relativePositions E x i) 0
      by_cases hiE : i ∈ E.1
      · simp only [relativePositions, if_pos hiE, PiLp.smul_apply, PiLp.sub_apply,
          clusterCentre_apply_zero (hE2 E rfl), sub_zero, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) hx0
      · simp [relativePositions, hiE]

/-- **Shapes are compatible on the closure of the configurations.** -/
theorem IsShapeSystem.of_mem_closure {z : HalfBlowup P n}
    (h : z ∈ closure (halfBlowupMap '' {x | IsHalfConfiguration wall x})) :
    IsShapeSystem wall z :=
  closure_minimal (by rintro _ ⟨x, hx, rfl⟩; exact isShapeSystem_halfBlowupMap hx)
    (isClosed_isShapeSystem wall) h

end QuantisationTheory.BVBFV

end
