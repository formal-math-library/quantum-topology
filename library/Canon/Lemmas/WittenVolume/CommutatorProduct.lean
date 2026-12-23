/-
Averages of irreducible representations over products of commutators.
-/
import Canon.Lemmas.WittenVolume.MatrixAverage
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Averages over products of commutators

For a compact group `G` with invariant probability measure `μ` and an irreducible representation
`π` of degree `d`, the average of `π` over the products of `g` commutators of independent uniform
elements is `d ^ (-2 g) • 1`, so that the character has average `d ^ (1 - 2 g)`.

* `WittenVolume.commutatorMap g`: the product of the commutators of `g` pairs.
* `WittenVolume.pairMeasure μ g`: the product measure on `g` pairs.
* `WittenVolume.MatrixIrrep.integral_trace_commutatorMap`: the average of the character.
-/

open Matrix MeasureTheory

noncomputable section

namespace WittenVolume

variable {G : Type*} [Group G] {d : ℕ}

/-- The product of the commutators `a b a⁻¹ b⁻¹` of `g` pairs `(a, b)`, in increasing order of
the index. -/
def commutatorMap (g : ℕ) (x : Fin g → G × G) : G :=
  (List.ofFn fun j => (x j).1 * (x j).2 * (x j).1⁻¹ * (x j).2⁻¹).prod

/-- The product of no commutators is `1`. -/
@[simp] theorem commutatorMap_zero (x : Fin 0 → G × G) : commutatorMap 0 x = 1 := by
  simp [commutatorMap]

/-- The first commutator splits off from the product. -/
theorem commutatorMap_succ {g : ℕ} (x : Fin (g + 1) → G × G) :
    commutatorMap (g + 1) x =
      (x 0).1 * (x 0).2 * (x 0).1⁻¹ * (x 0).2⁻¹ * commutatorMap g (Fin.tail x) := by
  simp [commutatorMap, List.ofFn_succ, Fin.tail]

/-- Simultaneous conjugation conjugates the product of the commutators. -/
theorem commutatorMap_conj {g : ℕ} (c : G) (x : Fin g → G × G) :
    commutatorMap g (fun j => (c * (x j).1 * c⁻¹, c * (x j).2 * c⁻¹)) =
      c * commutatorMap g x * c⁻¹ := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [commutatorMap_succ, commutatorMap_succ]
    unfold Fin.tail
    rw [ih fun j => x j.succ]
    simp [mul_assoc]

section Topology

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- The product of the commutators is continuous. -/
theorem continuous_commutatorMap (g : ℕ) : Continuous (commutatorMap (G := G) g) := by
  induction g with
  | zero =>
    rw [show commutatorMap (G := G) 0 = fun _ => 1 from funext commutatorMap_zero]
    exact continuous_const
  | succ g ih =>
    rw [show commutatorMap (G := G) (g + 1) = _ from funext commutatorMap_succ]
    refine Continuous.mul (by fun_prop) (ih.comp ?_)
    exact continuous_pi fun j => continuous_apply j.succ

end Topology

section Measure

variable [MeasurableSpace G] (μ : Measure G)

/-- The product of `μ × μ` over `g` pairs. -/
def pairMeasure (g : ℕ) : Measure (Fin g → G × G) :=
  Measure.pi fun _ => μ.prod μ

instance (g : ℕ) [IsProbabilityMeasure μ] : IsProbabilityMeasure (pairMeasure μ g) := by
  unfold pairMeasure
  infer_instance

omit [Group G] in
/-- An integral over `g + 1` pairs is the iterated integral over the first pair and the others. -/
theorem integral_pairMeasure_succ [IsProbabilityMeasure μ] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : ℕ} (f : (Fin (g + 1) → G × G) → F)
    (hf : Integrable f (pairMeasure μ (g + 1))) :
    ∫ x, f x ∂pairMeasure μ (g + 1) =
      ∫ p, ∫ y, f (Fin.cons p y) ∂pairMeasure μ g ∂μ.prod μ := by
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (g + 1) => μ.prod μ) 0).symm
  have key := hmp.integral_comp' f
  have hint : Integrable (fun z => f ((MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (g + 1) => G × G) 0).symm z)) ((μ.prod μ).prod (pairMeasure μ g)) :=
    (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hf
  rw [pairMeasure, ← key]
  exact integral_prod _ hint |>.trans (by simp [pairMeasure, MeasurableEquiv.piFinSuccAbove]; rfl)

end Measure

section Average

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] {π : G →* Matrix (Fin d) (Fin d) ℂ}

omit [Group G] [IsTopologicalGroup G] [μ.IsMulLeftInvariant] in
/-- A continuous function of `g` pairs is integrable. -/
theorem integrable_pairMeasure {E : Type*} [NormedAddCommGroup E] {g : ℕ}
    {f : (Fin g → G × G) → E} (hf : Continuous f) : Integrable f (pairMeasure μ g) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The average of an irreducible representation over products of `g` commutators is
`d ^ (-2 g) • 1`. -/
theorem MatrixIrrep.integral_commutatorMap (h : MatrixIrrep π) (g : ℕ) (i j : Fin d) :
    ∫ x, π (commutatorMap g x) i j ∂pairMeasure μ g =
      (((d : ℂ) ^ 2)⁻¹) ^ g * (1 : Matrix _ _ ℂ) i j := by
  induction g generalizing i j with
  | zero => simp
  | succ g ih =>
    have hc : Continuous fun x : Fin (g + 1) → G × G => π (commutatorMap (g + 1) x) i j :=
      (h.continuous.matrix_elem i j).comp (continuous_commutatorMap _)
    rw [integral_pairMeasure_succ μ _ (integrable_pairMeasure μ hc)]
    simp only [commutatorMap_succ, Fin.cons_zero, Fin.tail_cons, map_mul π _ (commutatorMap g _),
      Matrix.mul_apply]
    have hk : ∀ (a : ℂ) (k : Fin d),
        Integrable (fun y => a * π (commutatorMap g y) k j) (pairMeasure μ g) := fun a k =>
      integrable_pairMeasure μ (continuous_const.mul
        ((h.continuous.matrix_elem k j).comp (continuous_commutatorMap g)))
    simp only [integral_finsetSum _ fun k _ => hk _ k, integral_const_mul, ih]
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rw [integral_mul_const]
    have hcc : Continuous fun p : G × G => π (p.1 * p.2 * p.1⁻¹ * p.2⁻¹) i j :=
      (h.continuous.matrix_elem i j).comp (by fun_prop)
    rw [integral_prod_symm _ (hcc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)), h.integral_integral_commutator μ i j]
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, pow_succ]
    split_ifs <;> ring

/-- The average of an irreducible character of degree `d` over products of `g` commutators is
`d ^ (1 - 2 g)`. -/
theorem MatrixIrrep.integral_trace_commutatorMap (h : MatrixIrrep π) (g : ℕ) :
    ∫ x, (π (commutatorMap g x)).trace ∂pairMeasure μ g = (d : ℂ) / (d : ℂ) ^ (2 * g) := by
  simp only [Matrix.trace, Matrix.diag]
  have hi : ∀ i, Integrable (fun x => π (commutatorMap g x) i i) (pairMeasure μ g) := fun i =>
    integrable_pairMeasure μ ((h.continuous.matrix_elem i i).comp (continuous_commutatorMap g))
  rw [integral_finsetSum _ fun i _ => hi i]
  simp only [h.integral_commutatorMap μ g, Matrix.one_apply_eq, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [inv_pow, ← pow_mul, div_eq_mul_inv]

end Average

end WittenVolume
