/-
One-point compactifications of algebraic sets as compact algebraic sets.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Algebraic
import Canon.Lemmas.SkeinStructure.PlaneCurve.EulerProduct
import Canon.Lemmas.SingularHomology.EulerUniverse

/-!
# The values of closed algebraic sets

The inverse of the stereographic projection carries an algebraic set of `σ → ℝ`, with the north
pole added, to a compact algebraic set of `Option σ → ℝ`, which is its one-point compactification.
So the compactly supported Euler characteristic of closed algebraic sets satisfies inclusion and
exclusion and is `χ` on compact sets.

## Main results

* `SkeinStructure.Constructible.exists_sphereModel`
* `SkeinStructure.Constructible.closedValue_union_add_inter`
* `SkeinStructure.Constructible.closedValue_of_isCompact`,
  `SkeinStructure.Constructible.closedValue_empty`
-/

open Set Topology AlgebraicTopology MvPolynomial RealAlgebraic
open SkeinStructure.PlaneCurve (eulerCharacteristic_eq_one)

noncomputable section

namespace SkeinStructure.Constructible

variable {σ : Type} [Fintype σ]

/-- The inverse of the stereographic projection from the north pole, in coordinates. -/
def stereoPoint (x : σ → ℝ) : Option σ → ℝ
  | none => (∑ i, x i ^ 2 - 1) / (1 + ∑ i, x i ^ 2)
  | some i => 2 * x i / (1 + ∑ j, x j ^ 2)

/-- The stereographic projection from the north pole, in coordinates. -/
def stereoCoord (y : Option σ → ℝ) (i : σ) : ℝ :=
  y (some i) / (1 - y none)

omit [Fintype σ] in
/-- The north pole: the point added to the image of the coordinates. -/
def northPole : Option σ → ℝ
  | none => 1
  | some _ => 0

/-- The inverse projection misses the plane of the north pole. -/
theorem one_sub_stereoPoint_none (x : σ → ℝ) :
    1 - stereoPoint x none = 2 / (1 + ∑ i, x i ^ 2) := by
  have h : (0 : ℝ) < 1 + ∑ i, x i ^ 2 := by positivity
  simp only [stereoPoint]
  field_simp
  ring

/-- The projection is a left inverse of its inverse. -/
theorem stereoCoord_stereoPoint (x : σ → ℝ) : stereoCoord (stereoPoint x) = x := by
  funext i
  have h : (0 : ℝ) < 1 + ∑ i, x i ^ 2 := by positivity
  rw [stereoCoord, one_sub_stereoPoint_none]
  simp only [stereoPoint]
  field_simp

/-- The inverse projection lands on the sphere. -/
theorem sum_sq_stereoPoint (x : σ → ℝ) : ∑ j, stereoPoint x j ^ 2 = 1 := by
  have h : (0 : ℝ) < 1 + ∑ i, x i ^ 2 := by positivity
  rw [Fintype.sum_option]
  simp only [stereoPoint, div_pow, mul_pow, ← Finset.sum_div, ← Finset.mul_sum]
  field_simp
  ring

/-- The inverse projection does not reach the north pole. -/
theorem stereoPoint_ne_northPole (x : σ → ℝ) : stereoPoint x ≠ northPole := fun h => by
  have h' := one_sub_stereoPoint_none x
  rw [h, northPole, sub_self, eq_comm, div_eq_zero_iff] at h'
  have h0 : (0 : ℝ) < 1 + ∑ i, x i ^ 2 := by positivity
  rcases h' with h' | h' <;> linarith

/-- Off the north pole the inverse projection reaches every point of the sphere. -/
theorem stereoPoint_stereoCoord {y : Option σ → ℝ} (hy : ∑ j, y j ^ 2 = 1)
    (hne : y ≠ northPole) : y none ≠ 1 ∧ stereoPoint (stereoCoord y) = y := by
  rw [Fintype.sum_option] at hy
  have ht : y none ≠ 1 := fun ht => hne <| funext fun j => by
    rcases j with - | i
    · exact ht
    · have h0 : ∑ i, y (some i) ^ 2 = 0 := by rw [ht] at hy; linarith
      exact pow_eq_zero_iff two_ne_zero |>.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (y (some i))).1 h0 i
          (Finset.mem_univ i))
  have h1 : 1 - y none ≠ 0 := sub_ne_zero.2 (Ne.symm ht)
  have hs : ∑ i, stereoCoord y i ^ 2 = (1 + y none) / (1 - y none) := by
    simp only [stereoCoord, div_pow, ← Finset.sum_div]
    rw [eq_sub_of_add_eq' hy, div_eq_div_iff (pow_ne_zero 2 h1) h1]
    ring
  refine ⟨ht, funext fun j => ?_⟩
  rcases j with - | i <;> simp only [stereoPoint, hs]
  · field_simp
    ring
  · rw [stereoCoord]
    field_simp
    ring

/-- The inverse projection is an embedding. -/
theorem isEmbedding_stereoPoint : IsEmbedding (stereoPoint (σ := σ)) := by
  have hcont : Continuous (stereoPoint (σ := σ)) := by
    refine continuous_pi fun j => ?_
    have h : ∀ x : σ → ℝ, (1 + ∑ i, x i ^ 2) ≠ 0 := fun x => by positivity
    rcases j with - | i <;> exact Continuous.div (by fun_prop) (by fun_prop) h
  let U : Set (Option σ → ℝ) := {y | 1 - y none ≠ 0}
  have hmem : ∀ x : σ → ℝ, stereoPoint x ∈ U := fun x => by
    show 1 - stereoPoint x none ≠ 0
    rw [one_sub_stereoPoint_none]
    positivity
  have hg : Continuous fun y : U => stereoCoord (y : Option σ → ℝ) :=
    continuous_pi fun i => Continuous.div ((continuous_apply (some i)).comp continuous_subtype_val)
      (continuous_const.sub ((continuous_apply none).comp continuous_subtype_val)) fun y => y.2
  exact IsEmbedding.subtypeVal.comp (Function.LeftInverse.isEmbedding
    (f := fun y : U => stereoCoord (y : Option σ → ℝ)) (g := fun x => ⟨stereoPoint x, hmem x⟩)
    stereoCoord_stereoPoint hg (hcont.subtype_mk _))

/-- The equation of an algebraic set in the coordinates of the sphere: it vanishes at the north
pole, and at the inverse projection of a point where the first one does. -/
theorem exists_sphereEquation (p : MvPolynomial σ ℝ) :
    ∃ P : MvPolynomial (Option σ) ℝ, eval northPole P = 0 ∧
      ∀ x, eval (stereoPoint x) P = 0 ↔ eval x p = 0 := by
  refine ⟨∑ m ∈ p.support, C (coeff m p) * (∏ i, X (some i) ^ m i) *
    (1 - X none) ^ (p.totalDegree + 1 - ∑ i, m i), ?_, fun x => ?_⟩
  · simp only [map_sum, map_mul, map_pow, map_sub, map_one, eval_X]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hle : ∑ i, m i ≤ p.totalDegree := by
      simpa [Finsupp.sum_fintype] using le_totalDegree hm
    simp [northPole, zero_pow (by omega : p.totalDegree + 1 - ∑ i, m i ≠ 0)]
  · set w := 1 - stereoPoint x none with hw
    have hw0 : w ≠ 0 := by
      rw [hw, one_sub_stereoPoint_none]
      positivity
    have hy : ∀ i, stereoPoint x (some i) = x i * w := fun i => by
      rw [hw, one_sub_stereoPoint_none]
      simp only [stereoPoint]
      ring
    have key : eval (stereoPoint x) (∑ m ∈ p.support, C (coeff m p) * (∏ i, X (some i) ^ m i) *
        (1 - X none) ^ (p.totalDegree + 1 - ∑ i, m i)) =
          w ^ (p.totalDegree + 1) * eval x p := by
      rw [eval_eq' x p, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hle : ∑ i, m i ≤ p.totalDegree := by
        simpa [Finsupp.sum_fintype] using le_totalDegree hm
      simp only [map_mul, map_prod, map_pow, map_sub, map_one, eval_X, eval_C, hy, ← hw,
        mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      rw [← pow_sub_mul_pow w (show ∑ i, m i ≤ p.totalDegree + 1 by omega)]
      ring
    rw [key]
    simp [pow_ne_zero _ hw0]

/-- Algebraic sets have compact algebraic models of their one-point compactifications, by one
embedding of the coordinates and one added point. -/
theorem exists_sphereModel (σ : Type) [Fintype σ] :
    ∃ (e : (σ → ℝ) → Option σ → ℝ) (N : Option σ → ℝ), IsEmbedding e ∧ (∀ x, e x ≠ N) ∧
      ∀ A : Set (σ → ℝ), IsAlgebraic A →
        IsAlgebraic (insert N (e '' A)) ∧ IsCompact (insert N (e '' A)) ∧
          Nonempty (OnePoint A ≃ₜ ↥(insert N (e '' A))) := by
  refine ⟨stereoPoint, northPole, isEmbedding_stereoPoint, stereoPoint_ne_northPole,
    fun A hA => ?_⟩
  set K := insert (northPole (σ := σ)) (stereoPoint '' A) with hKdef
  obtain ⟨p, hp⟩ := hA
  obtain ⟨P, hP0, hP⟩ := exists_sphereEquation p
  have halg : IsAlgebraic K := by
    refine ⟨(∑ j, X j ^ 2 - 1) ^ 2 + P ^ 2, Set.ext fun y => ?_⟩
    simp only [hKdef, mem_insert_iff, mem_ofPred_eq, map_add, map_pow, map_sub, map_sum, map_one,
      eval_X]
    rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)]
    simp only [pow_eq_zero_iff two_ne_zero, sub_eq_zero]
    constructor
    · rintro (rfl | ⟨x, hx, rfl⟩)
      · exact ⟨by simp [Fintype.sum_option, northPole], hP0⟩
      · exact ⟨sum_sq_stereoPoint x, (hP x).2 (hp.subset hx)⟩
    · rintro ⟨hs, hPy⟩
      by_cases hy : y = northPole
      · exact Or.inl hy
      obtain ⟨-, e⟩ := stereoPoint_stereoCoord hs hy
      refine Or.inr ⟨stereoCoord y, hp.symm.subset ((hP _).1 ?_), e⟩
      rwa [e]
  have hcompact : IsCompact K := by
    refine (isCompact_univ_pi fun _ : Option σ => isCompact_Icc (a := (-1 : ℝ)) (b := 1))
      |>.of_isClosed_subset halg.isClosed ?_
    intro y hy j _
    have h : y j ^ 2 ≤ 1 := by
      rcases hy with rfl | ⟨x, -, rfl⟩
      · rcases j with - | i <;> simp [northPole]
      · rw [← sum_sq_stereoPoint x]
        exact Finset.single_le_sum (f := fun j => stereoPoint x j ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ j)
    exact abs_le.1 (abs_le_of_sq_le_sq' (by linarith) zero_le_one |> abs_le.2)
  refine ⟨halg, hcompact, ⟨?_⟩⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 hcompact
  refine OnePoint.equivOfIsEmbeddingOfRangeEq ⟨northPole, mem_insert _ _⟩
    (fun a : A => ⟨stereoPoint a, mem_insert_of_mem _ (mem_image_of_mem _ a.2)⟩)
    ((isEmbedding_stereoPoint.comp IsEmbedding.subtypeVal).codRestrict K
      fun a => mem_insert_of_mem _ (mem_image_of_mem _ a.2)) ?_
  ext ⟨y, hy⟩
  simp only [mem_range, mem_compl_iff, mem_singleton_iff, Subtype.mk.injEq]
  constructor
  · rintro ⟨a, rfl⟩
    exact stereoPoint_ne_northPole (a : σ → ℝ)
  · intro hne
    obtain ⟨a, ha, rfl⟩ := hy.resolve_left hne
    exact ⟨⟨a, ha⟩, rfl⟩

/-- A single point is a neighbourhood retract. -/
theorem isNbhdRetract_singleton (v : Option σ → ℝ) : IsNbhdRetract ({v} : Set (Option σ → ℝ)) :=
  ⟨univ, isOpen_univ, subset_univ _, fun _ => v, continuousOn_const, fun _ _ => rfl,
    fun _ hx => (eq_of_mem_singleton hx).symm⟩

/-- **Inclusion and exclusion** for the values of closed algebraic sets. -/
theorem closedValue_union_add_inter {A B : Set (σ → ℝ)} (hA : IsAlgebraic A)
    (hB : IsAlgebraic B) :
    closedValue (A ∪ B) + closedValue (A ∩ B) = closedValue A + closedValue B := by
  obtain ⟨e, N, he, hN, h⟩ := exists_sphereModel σ
  obtain ⟨hAa, hAc, ⟨fA⟩⟩ := h A hA
  obtain ⟨hBa, hBc, ⟨fB⟩⟩ := h B hB
  obtain ⟨-, -, ⟨fU⟩⟩ := h _ (hA.union hB)
  obtain ⟨hIa, -, ⟨fI⟩⟩ := h _ (hA.inter hB)
  have hu : insert N (e '' (A ∪ B)) = insert N (e '' A) ∪ insert N (e '' B) := by
    rw [image_union, insert_union_distrib]
  have hi : insert N (e '' (A ∩ B)) = insert N (e '' A) ∩ insert N (e '' B) := by
    rw [image_inter he.injective, insert_inter_distrib]
  have h' := (PlaneCurve.eulerCharacteristic_union_add_inter hAc hBc hAa.isNbhdRetract
    hBa.isNbhdRetract (hi ▸ hIa.isNbhdRetract)).2
  rw [← hu, ← hi] at h'
  simp only [closedValue, eulerCharacteristic_congr fA, eulerCharacteristic_congr fB,
    eulerCharacteristic_congr fU, eulerCharacteristic_congr fI]
  linarith

/-- The value of the empty set is `0`. -/
theorem closedValue_empty : closedValue (∅ : Set (σ → ℝ)) = 0 := by
  obtain ⟨e, N, -, -, h⟩ := exists_sphereModel σ
  obtain ⟨-, -, ⟨f⟩⟩ := h ∅ isAlgebraic_empty
  have : ContractibleSpace ↥(insert N (e '' ∅)) := by
    rw [image_empty, insert_empty_eq]
    infer_instance
  rw [closedValue, eulerCharacteristic_congr f, eulerCharacteristic_eq_one _, sub_self]

/-- On a compact algebraic set the value is the Euler characteristic. -/
theorem closedValue_of_isCompact {A : Set (σ → ℝ)} (hA : IsAlgebraic A) (hc : IsCompact A) :
    closedValue A = eulerCharacteristic A := by
  obtain ⟨e, N, he, hN, h⟩ := exists_sphereModel σ
  obtain ⟨hKa, -, ⟨f⟩⟩ := h A hA
  have hr : IsNbhdRetract (e '' A) := by
    obtain ⟨U, hU, hKU, r, hr, hrm, hrid⟩ := hKa.isNbhdRetract
    refine ⟨U ∩ r ⁻¹' {N}ᶜ, hr.isOpen_inter_preimage hU isOpen_compl_singleton, fun y hy =>
      ⟨hKU (mem_insert_of_mem _ hy), ?_⟩, r, hr.mono inter_subset_left,
      fun y hy => (hrm hy.1).resolve_left hy.2, hrid.mono (subset_insert _ _)⟩
    obtain ⟨a, ha, rfl⟩ := hy
    show r (e a) ∉ ({N} : Set (Option σ → ℝ))
    rw [hrid (mem_insert_of_mem _ (mem_image_of_mem e ha))]
    exact hN a
  have hdis : ({N} : Set (Option σ → ℝ)) ∩ e '' A = ∅ := by
    rw [singleton_inter_eq_empty]
    rintro ⟨a, -, ha⟩
    exact hN a ha
  have h' := (PlaneCurve.eulerCharacteristic_union_add_inter isCompact_singleton
    (hc.image he.continuous) (isNbhdRetract_singleton N) hr
    (hdis ▸ isAlgebraic_empty.isNbhdRetract)).2
  have : IsEmpty ↥(({N} : Set (Option σ → ℝ)) ∩ e '' A) := by
    rw [hdis]
    infer_instance
  rw [singleton_union, eulerCharacteristic_of_isEmpty (X := ↥({N} ∩ e '' A)),
    eulerCharacteristic_eq_one ↥({N} : Set (Option σ → ℝ)),
    ← eulerCharacteristic_congr (he.homeomorphImage A)] at h'
  rw [closedValue, eulerCharacteristic_congr f]
  linarith

end SkeinStructure.Constructible

end
