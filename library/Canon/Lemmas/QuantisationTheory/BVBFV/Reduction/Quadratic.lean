/-
The residual action as a quadratic functional and its restriction to a frame.
-/
import Canon.FieldTheoryResults.BVBFV.FibreIntegral
import Canon.Lemmas.FieldTheory.BVBFV.Closure
import Canon.Lemmas.FieldTheory.BVBFV.VectorField
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Frame

/-!
# Quadratic exponents

The residual action and the quadratic exponent on lines are even formal functionals.  Along the
image of a reduction and lines that it does not couple to the image, the action is the action of
the smaller space plus the quadratic exponent of the lines.

## Main results

* `QuantisationTheory.BVBFV.residualAction_mem`: the action is a formal functional.
* `QuantisationTheory.BVBFV.comap_residualAction`: its restriction.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- The coefficient `(i/ħ) t` as a linear function of `t`. -/
def actionCoeff : ℝ →ₗ[ℝ] StateRing :=
  LinearMap.mulRight ℝ (constantCoefficient Complex.I (-1)) ∘ₗ Algebra.linearMap ℝ StateRing

theorem actionCoeff_apply (t : ℝ) :
    actionCoeff t = constantCoefficient (Complex.I * (t : ℂ)) (-1) := by
  have h : algebraMap ℝ StateRing t = PowerSeries.C (LaurentPolynomial.C (t : ℂ)) := by
    rw [IsScalarTower.algebraMap_apply ℝ ℂ StateRing, PowerSeries.algebraMap_apply]
    rfl
  simp only [actionCoeff, LinearMap.comp_apply, LinearMap.mulRight_apply, Algebra.linearMap_apply,
    h, constantCoefficient, hbarMonomial]
  rw [← map_mul, ← mul_assoc, ← map_mul, mul_comm (t : ℂ)]

section Pairs

variable {G : GradedSpace.{0}} {R : Type} [CommRing R] {F : List G.Point → R}

/-- **A graded symmetric bilinear function of two vectors is a formal functional.** -/
theorem mem_formalFunctionals_of_pairs [Algebra ℝ R] (h2 : ∀ l, l.length ≠ 2 → F l = 0)
    (hadd : ∀ i v v' (z : G.Point),
      F [⟨i, v + v'⟩, z] = F [⟨i, v⟩, z] + F [⟨i, v'⟩, z])
    (hsmul : ∀ i (c : ℝ) v (z : G.Point), F [⟨i, c • v⟩, z] = c • F [⟨i, v⟩, z])
    (hswap : ∀ x y : G.Point,
      F [x, y] = koszulSign R (G.degree x.1) (G.degree y.1) * F [y, x]) :
    F ∈ formalFunctionals G R := by
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩
  · by_cases hl : pre.length + (post.length + 1) = 2
    · match pre, post with
      | [], [z] => exact hadd i v v' z
      | [z], [] =>
        show F [z, ⟨i, v + v'⟩] = F [z, ⟨i, v⟩] + F [z, ⟨i, v'⟩]
        rw [hswap z, hswap z ⟨i, v⟩, hswap z ⟨i, v'⟩, hadd, mul_add]
      | [], [] | [], _ :: _ :: _ | [_], _ :: _ | _ :: _ :: _, _ =>
        simp only [List.length_cons, List.length_nil] at hl; omega
    · rw [h2 _ (by simpa using hl), h2 _ (by simpa using hl), h2 _ (by simpa using hl), add_zero]
  · by_cases hl : pre.length + (post.length + 1) = 2
    · match pre, post with
      | [], [z] => exact hsmul i c v z
      | [z], [] =>
        show F [z, ⟨i, c • v⟩] = c • F [z, ⟨i, v⟩]
        rw [hswap z, hswap z ⟨i, v⟩, hsmul, Algebra.mul_smul_comm]
      | [], [] | [], _ :: _ :: _ | [_], _ :: _ | _ :: _ :: _, _ =>
        simp only [List.length_cons, List.length_nil] at hl; omega
    · rw [h2 _ (by simpa using hl), h2 _ (by simpa using hl), smul_zero]
  · by_cases hl : pre.length + (post.length + 2) = 2
    · obtain ⟨rfl, rfl⟩ : pre = [] ∧ post = [] :=
        ⟨List.length_eq_zero_iff.1 (by omega), List.length_eq_zero_iff.1 (by omega)⟩
      exact hswap x y
    · rw [h2 _ (by simpa using hl), h2 _ (by simpa using hl), mul_zero]

/-- A function of pairs of vectors of opposite degrees is even. -/
theorem hasDegree_zero_of_pairs (h2 : ∀ l, l.length ≠ 2 → F l = 0)
    (h : ∀ x y : G.Point, G.degree x.1 + G.degree y.1 ≠ 0 → F [x, y] = 0) : HasDegree 0 F :=
  fun l hl => by
    by_cases h' : l.length = 2
    · obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 h'
      exact h x y (by simpa [GradedSpace.listDegree] using hl)
    · exact h2 l h'

/-- A functional of degree zero is unchanged by twists. -/
theorem twist_eq_self_of_hasDegree (h : HasDegree 0 F) (b : ℤ) : twist b F = F := by
  rw [twist_of_hasDegree h, koszulSign_zero_right, one_smul]

/-- A substitution keeps the vanishing on lists of other lengths. -/
theorem comap_eq_zero_of_length {G' : GradedSpace.{0}} (L : GradedMap G' G 0)
    (h2 : ∀ l, l.length ≠ 2 → F l = 0) (l : List G'.Point) (hl : l.length ≠ 2) :
    comap L F l = 0 := by
  have hlen : ∀ (l : List G'.Point), ∀ k ∈ L.choices l, k.length = l.length := by
    intro l
    induction l with
    | nil => simp [GradedMap.choices]
    | cons x l ih =>
      intro k hk
      simp only [GradedMap.choices, List.mem_flatMap, List.mem_map] at hk
      obtain ⟨y, -, k', hk', rfl⟩ := hk
      simp [ih k' hk']
  refine List.sum_eq_zero fun v hv => ?_
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hv
  exact h2 k (by rw [hlen l k hk]; exact hl)

/-- The value of a substituted functional on two vectors. -/
theorem comap_pair {G' : GradedSpace.{0}} (L : GradedMap G' G 0) (x y : G'.Point) :
    comap L F [x, y] =
      ((L.apply x).map fun a => ((L.apply y).map fun b => F [a, b]).sum).sum := by
  simp only [comap_cons, comap_nil, insertion]

end Pairs

section Exponents

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [DecidableEq ι] (W : ResidualSpace P)

theorem residualAction_eq_zero (l : List (W.gaugeData.variables ι).Point) (h : l.length ≠ 2) :
    W.residualAction l = 0 := by
  match l with
  | [] | [⟨Sum.inl _, _⟩] | ⟨Sum.inr _, _⟩ :: _ => rfl
  | ⟨Sum.inl _, _⟩ :: ⟨Sum.inl _, _⟩ :: _ :: _ | ⟨Sum.inl _, _⟩ :: ⟨Sum.inr _, _⟩ :: _ :: _ => rfl
  | [_, _] => simp at h

/-- The residual action on two coordinates. -/
theorem residualAction_pair (y z : Bool × ι × W.Res) (u v : ℝ) :
    W.residualAction [(⟨Sum.inl y, u⟩ : (W.gaugeData.variables ι).Point), ⟨Sum.inl z, v⟩] =
      actionCoeff (u * v * W.actionCoefficient y z) :=
  (actionCoeff_apply _).symm

/-- The residual action on a composite field vanishes. -/
theorem residualAction_inr (a : Bool × {I : List ι // I ≠ []} × ℕ)
    (α : (W.gaugeData.variables ι).space (Sum.inr a))
    (z : (W.gaugeData.variables ι).Point) :
    W.residualAction [(⟨Sum.inr a, α⟩ : (W.gaugeData.variables ι).Point), z] = 0 ∧
      W.residualAction [z, ⟨Sum.inr a, α⟩] = 0 := by
  obtain ⟨_ | _, _⟩ := z <;> exact ⟨rfl, rfl⟩

theorem koszulSign_smul_actionCoeff (a b : ℤ) (t : ℝ) :
    actionCoeff (koszulSign ℝ a b * t) = koszulSign StateRing a b * actionCoeff t := by
  rw [← smul_eq_mul, map_smul, Algebra.smul_def, koszulSign, koszulSign, map_intCast]

theorem residualAction_pair_laws (y z : Bool × ι × W.Res) (c u u' v : ℝ) :
    (W.residualAction [(⟨Sum.inl y, u + u'⟩ : (W.gaugeData.variables ι).Point), ⟨Sum.inl z, v⟩] =
      W.residualAction [(⟨Sum.inl y, u⟩ : (W.gaugeData.variables ι).Point), ⟨Sum.inl z, v⟩] +
        W.residualAction [(⟨Sum.inl y, u'⟩ : (W.gaugeData.variables ι).Point), ⟨Sum.inl z, v⟩]) ∧
      W.residualAction [(⟨Sum.inl y, c * u⟩ : (W.gaugeData.variables ι).Point), ⟨Sum.inl z, v⟩] =
        c • W.residualAction [(⟨Sum.inl y, u⟩ : (W.gaugeData.variables ι).Point), ⟨Sum.inl z, v⟩] ∧
      W.residualAction [(⟨Sum.inl y, u⟩ : (W.gaugeData.variables ι).Point), ⟨Sum.inl z, v⟩] =
        koszulSign StateRing (coordinateDegree W.deg y) (coordinateDegree W.deg z) *
          W.residualAction [(⟨Sum.inl z, v⟩ : (W.gaugeData.variables ι).Point), ⟨Sum.inl y, u⟩] := by
  have e := residualAction_pair W y z
  refine ⟨(e _ v).trans (Eq.trans ?_ (congrArg₂ (· + ·) (e u v) (e u' v)).symm),
    (e _ v).trans (Eq.trans ?_ (congrArg (c • ·) (e u v)).symm),
    (e u v).trans (Eq.trans ?_
      (congrArg (koszulSign StateRing _ _ * ·) (residualAction_pair W z y v u)).symm)⟩
  · rw [← map_add]; exact congrArg _ (by ring)
  · show _ = c • actionCoeff _
    rw [← map_smul, smul_eq_mul]; exact congrArg _ (by ring)
  · rw [← koszulSign_smul_actionCoeff, actionCoefficient_symm W y z]
    exact congrArg _ (by ring)

/-- **The residual action is a formal functional.** -/
theorem residualAction_mem :
    W.residualAction ∈ formalFunctionals (W.gaugeData.variables ι) StateRing := by
  refine mem_formalFunctionals_of_pairs (residualAction_eq_zero W) ?_ ?_ ?_
  · rintro (y | a) v v' ⟨z | b, w⟩
    · exact (residualAction_pair_laws W y z 1 v v' w).1
    all_goals simp [ResidualSpace.residualAction]
  · rintro (y | a) c v ⟨z | b, w⟩
    · exact (residualAction_pair_laws W y z c v v w).2.1
    all_goals simp [ResidualSpace.residualAction]
  · rintro ⟨y | a, v⟩ ⟨z | b, w⟩
    · exact (residualAction_pair_laws W y z 1 v v w).2.2
    all_goals simp [ResidualSpace.residualAction]

/-- The residual action has degree zero. -/
theorem hasDegree_residualAction :
    HasDegree 0 (W.residualAction : List (W.gaugeData.variables ι).Point → StateRing) := by
  refine hasDegree_zero_of_pairs (residualAction_eq_zero W) ?_
  rintro ⟨y | a, v⟩ ⟨z | b, w⟩ h
  · refine (residualAction_pair W y z v w).trans ?_
    rw [actionCoefficient_eq_zero W y z h, mul_zero, map_zero]
  all_goals simp [ResidualSpace.residualAction]

/-- The residual action is even. -/
theorem twist_residualAction (b : ℤ) :
    twist b (W.residualAction : List (W.gaugeData.variables ι).Point → StateRing) =
      W.residualAction :=
  twist_eq_self_of_hasDegree (hasDegree_residualAction W) b

end Exponents

section Lines

variable {m : ℕ} (de : Fin m → ℤ) (G : GradedSpace.{0})

/-- The map that forgets the lines. -/
def forgetLines : GradedMap (G.prod (lineSpace de)) G 0 where
  components
    | Sum.inl i => [⟨i, LinearMap.id (R := ℝ) (M := G.space i)⟩]
    | Sum.inr _ => []
  degree_eq
    | Sum.inl _, _, h => by obtain rfl := List.mem_singleton.1 h; exact (add_zero _).symm
    | Sum.inr _, _, h => by simp at h

/-- A functional of the parameters alone vanishes on lists with a line. -/
theorem comap_forgetLines_eq_zero (F : List G.Point → StateRing) :
    ∀ (l : List (G.prod (lineSpace de)).Point),
      (∃ x ∈ l, Sum.isRight x.1 = true) → comap (forgetLines de G) F l = 0
  | [], h => by simp at h
  | x :: l, h => by
    rw [comap_cons]
    obtain ⟨i | r, v⟩ := x
    · show List.sum [comap (forgetLines de G) (insertion ⟨i, v⟩ F) l] = 0
      rw [List.sum_singleton]
      refine comap_forgetLines_eq_zero _ l ?_
      obtain ⟨y, hy, hy'⟩ := h
      rcases List.mem_cons.1 hy with rfl | hy
      · simp at hy'
      · exact ⟨y, hy, hy'⟩
    · rfl

variable (q : Matrix (Fin m) (Fin m) ℝ)

theorem seriesQuadratic_eq_zero (l : List (G.prod (lineSpace de)).Point) (h : l.length ≠ 2) :
    seriesQuadratic de q G l = 0 := by
  match l with
  | [] | [⟨Sum.inr _, _⟩] | ⟨Sum.inl _, _⟩ :: _ => rfl
  | ⟨Sum.inr _, _⟩ :: ⟨Sum.inl _, _⟩ :: _ :: _ | ⟨Sum.inr _, _⟩ :: ⟨Sum.inr _, _⟩ :: _ :: _ => rfl
  | [_, _] => simp at h

/-- The quadratic exponent of a graded matrix is even. -/
theorem twist_seriesQuadratic (hq : ∀ r s, de r + de s ≠ 0 → q r s = 0) (b : ℤ) :
    twist b (seriesQuadratic de q G) = seriesQuadratic de q G := by
  refine twist_eq_self_of_hasDegree (hasDegree_zero_of_pairs (seriesQuadratic_eq_zero de G q) ?_) b
  rintro ⟨i | r, v⟩ ⟨j | s, w⟩ h
  rotate_right
  · show constantCoefficient (Complex.I * ((show ℝ from v) * (show ℝ from w) * q r s : ℝ)) (-1) = 0
    simp [hq r s h, constantCoefficient, hbarMonomial]
  all_goals rfl

end Lines

section Restriction

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] [DecidableEq ι]
  {W W' : ResidualSpace P} {M : Bool → W'.Res → W.Res → ℝ} {m : ℕ} {de : Fin m → ℤ}
  {e : Fin m → Bool × ι × W.Res → ℝ}

/-- The restriction on two images of unit vectors. -/
theorem sum_residualAction (v w : Bool × ι × W.Res → ℝ) {c d : ℤ}
    (hv : ∀ y, coordinateDegree W.deg y ≠ c → v y = 0)
    (hw : ∀ y, coordinateDegree W.deg y ≠ d → w y = 0) (t u : ℝ) :
    (∑ y ∈ Finset.univ.filter (fun y => coordinateDegree W.deg y = c),
      ∑ z ∈ Finset.univ.filter (fun z => coordinateDegree W.deg z = d),
        W.residualAction [(⟨Sum.inl y, (v y * t : ℝ)⟩ : (W.gaugeData.variables ι).Point),
          ⟨Sum.inl z, (w z * u : ℝ)⟩]) = actionCoeff (t * u * actionValue W v w) := by
  refine Eq.trans (Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ =>
    residualAction_pair W y z (v y * t) (w z * u)) ?_
  simp only [actionValue, Finset.mul_sum, map_sum]
  rw [Finset.sum_filter_of_ne fun y _ hy => by_contra fun h => hy (by simp [hv y h])]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_filter_of_ne fun z _ hz => by_contra fun h => hz (by simp [hw z h])]
  exact Finset.sum_congr rfl fun z _ => congrArg _ (by ring)

variable (hM : IsResidualReduction W W' M)
  (he : ∀ r y, coordinateDegree W.deg y ≠ de r → e r y = 0)
  (hrad : ∀ r x, actionValue W (componentMatrix ι M x) (e r) = 0 ∧
    actionValue W (e r) (componentMatrix ι M x) = 0)

include hM he hrad

/-- **The restriction of the residual action** to the image of a reduction and lines. -/
theorem comap_residualAction :
    comap (fibreMap n P.aPart W.deg W'.deg de e (componentMatrix ι M)) W.residualAction =
      seriesQuadratic de (Matrix.of fun r s => actionValue W (e r) (e s)) _ +
        comap (forgetLines de _) (W'.residualAction :
          List (W'.gaugeData.variables ι).Point → StateRing) := by
  funext l
  by_cases hl : l.length = 2
  swap
  · rw [comap_eq_zero_of_length _ (residualAction_eq_zero W) l hl, Pi.add_apply,
      seriesQuadratic_eq_zero de _ _ l hl,
      comap_eq_zero_of_length _ (residualAction_eq_zero W') l hl, add_zero]
  obtain ⟨⟨i, v⟩, ⟨j, v'⟩, rfl⟩ := List.length_eq_two.1 hl
  have hrow : ∀ (x : Bool × ι × W'.Res) y,
      coordinateDegree W.deg y ≠ coordinateDegree W'.deg x → componentMatrix ι M x y = 0 := by
    intro x y hy
    rw [componentMatrix_eq]
    exact componentVector_eq_zero x.1 x.2.1 (fun r hr => hM.1 x.1 x.2.2 r hr) y hy
  rw [Pi.add_apply, comap_pair, comap_pair]
  rcases i with (a | c) | r <;> rcases j with (a' | c') | s <;>
    simp only [GradedMap.apply, fibreMap, forgetLines, List.map_map, Function.comp_def,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add,
      Finset.sum_map_toList, seriesQuadratic, (residualAction_inr W _ _ _).1,
      (residualAction_inr W _ _ _).2, (residualAction_inr W' _ _ _).1,
      (residualAction_inr W' _ _ _).2, Finset.sum_const_zero]
  · refine (sum_residualAction _ _ (hrow a) (hrow a') v v').trans ?_
    rw [actionValue_matrix hM]
    exact (residualAction_pair W' a a' v v').symm
  · refine (sum_residualAction _ _ (hrow a) (he s) v v').trans ?_
    rw [(hrad s a).1, mul_zero, map_zero]
  · refine (sum_residualAction _ _ (he r) (hrow a') v v').trans ?_
    rw [(hrad r a').2, mul_zero, map_zero]
  · exact (sum_residualAction _ _ (he r) (he s) v v').trans (actionCoeff_apply _)

end Restriction

end QuantisationTheory.BVBFV
