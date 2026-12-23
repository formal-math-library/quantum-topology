import Canon.Other.Proofs.CharacterVariety.GoldmanForm
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Group

/-!
# Goldman's form on cocycles

The fundamental chain is a cycle of the normalised bar complex. So on cocycles of a surface group
Goldman's form is bilinear, skew and blind to coboundaries on either side, and it does not change
when the representation and the cocycles are conjugated.
-/

noncomputable section

open Matrix
open scoped commutatorElement

namespace Canon.CharacterVariety

variable {π : Type*} [Group π] {g : ℕ} {a b : Fin g → π}
  {ρ : π →* specialUnitaryGroup (Fin 2) ℂ}

/-- The adjoint action of `ρ x` on a matrix. -/
def adjointMap (ρ : π →* specialUnitaryGroup (Fin 2) ℂ) (x : π) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (ρ x : Matrix (Fin 2) (Fin 2) ℂ) * X * star (ρ x : Matrix (Fin 2) (Fin 2) ℂ)

/-- A matrix-valued adjoint cocycle. -/
def IsAdjointCocycle (ρ : π →* specialUnitaryGroup (Fin 2) ℂ)
    (u : π → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ x y, u (x * y) = u x + adjointMap ρ x (u y)

/-- The adjoint coboundary of a matrix. -/
def adjointCoboundary (ρ : π →* specialUnitaryGroup (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ)
    (x : π) : Matrix (Fin 2) (Fin 2) ℂ :=
  adjointMap ρ x X - X

/-- The invariant form `-Re tr (X Y)`. -/
def traceForm (X Y : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  -(Matrix.trace (X * Y)).re

theorem adjointCup_eq (u v : π → Matrix (Fin 2) (Fin 2) ℂ) (q : π × π) :
    adjointCup ρ u v q = traceForm (u q.1) (adjointMap ρ q.1 (v q.2)) := rfl

theorem star_mul_self_suTwo (k : specialUnitaryGroup (Fin 2) ℂ) :
    star (k : Matrix (Fin 2) (Fin 2) ℂ) * (k : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
  mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1 k.2).1

theorem self_mul_star_suTwo (k : specialUnitaryGroup (Fin 2) ℂ) :
    (k : Matrix (Fin 2) (Fin 2) ℂ) * star (k : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
  mem_unitaryGroup_iff.1 (mem_specialUnitaryGroup_iff.1 k.2).1

theorem adjointMap_mul (x y : π) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    adjointMap ρ (x * y) X = adjointMap ρ x (adjointMap ρ y X) := by
  simp [adjointMap, map_mul, star_mul, mul_assoc]

theorem adjointMap_one (X : Matrix (Fin 2) (Fin 2) ℂ) : adjointMap ρ 1 X = X := by
  simp [adjointMap]

theorem adjointMap_add (x : π) (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    adjointMap ρ x (X + Y) = adjointMap ρ x X + adjointMap ρ x Y := by
  simp [adjointMap, mul_add, add_mul]

theorem adjointMap_sub (x : π) (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    adjointMap ρ x (X - Y) = adjointMap ρ x X - adjointMap ρ x Y := by
  simp [adjointMap, mul_sub, sub_mul]

theorem traceForm_comm (X Y : Matrix (Fin 2) (Fin 2) ℂ) : traceForm X Y = traceForm Y X := by
  rw [traceForm, traceForm, trace_mul_comm]

theorem traceForm_add_left (X Y Z : Matrix (Fin 2) (Fin 2) ℂ) :
    traceForm (X + Y) Z = traceForm X Z + traceForm Y Z := by
  simp [traceForm, add_mul, trace_add]; ring

theorem traceForm_sub_left (X Y Z : Matrix (Fin 2) (Fin 2) ℂ) :
    traceForm (X - Y) Z = traceForm X Z - traceForm Y Z := by
  simp [traceForm, sub_mul, trace_sub]; ring

theorem traceForm_add_right (X Y Z : Matrix (Fin 2) (Fin 2) ℂ) :
    traceForm X (Y + Z) = traceForm X Y + traceForm X Z := by
  simp [traceForm, mul_add, trace_add]; ring

theorem traceForm_sub_right (X Y Z : Matrix (Fin 2) (Fin 2) ℂ) :
    traceForm X (Y - Z) = traceForm X Y - traceForm X Z := by
  simp [traceForm, mul_sub, trace_sub]; ring

theorem traceForm_adjointMap (x : π) (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    traceForm (adjointMap ρ x X) (adjointMap ρ x Y) = traceForm X Y := by
  have h := star_mul_self_suTwo (ρ x)
  rw [traceForm, traceForm, adjointMap, adjointMap]
  set R := (ρ x : Matrix (Fin 2) (Fin 2) ℂ)
  have e : R * X * star R * (R * Y * star R) = R * (X * Y) * star R := by
    rw [show R * X * star R * (R * Y * star R) = R * X * (star R * R) * Y * star R by
      simp only [mul_assoc], h, mul_one]
    simp only [mul_assoc]
  rw [e, trace_mul_cycle, h, one_mul]

theorem IsAdjointCocycle.map_one {u : π → Matrix (Fin 2) (Fin 2) ℂ} (hu : IsAdjointCocycle ρ u) :
    u 1 = 0 := by
  simpa [adjointMap_one] using hu 1 1

theorem isAdjointCocycle_adjointCoboundary (X : Matrix (Fin 2) (Fin 2) ℂ) :
    IsAdjointCocycle ρ (adjointCoboundary ρ X) := fun x y => by
  simp only [adjointCoboundary, adjointMap_sub, adjointMap_mul]
  abel

/-- The commutator prefixes telescope. -/
theorem commutatorPrefix_mul (i : Fin g) :
    commutatorPrefix a b i * ⁅a i, b i⁆ = commutatorPrefix a b (i + 1) := by
  rw [commutatorPrefix, commutatorPrefix, List.prod_take_succ _ _ (by simp)]
  simp

/-- The product of the commutators of standard generators is one. -/
theorem IsStandardSurfaceGenerators.commutatorPrefix_eq_one
    (h : IsStandardSurfaceGenerators a b) : commutatorPrefix a b g = 1 := by
  have hw : SurfaceWord.orientableWord g ∈
      (FreeGroup.lift fun p : Fin g × Fin 2 => ![a p.1, b p.1] p.2).ker := by
    rw [h.ker_eq]; exact Subgroup.subset_normalClosure rfl
  rw [MonoidHom.mem_ker, SurfaceWord.orientableWord, map_list_prod, List.map_ofFn] at hw
  rw [commutatorPrefix, List.take_of_length_le (by simp), ← hw]
  refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
  simp [map_commutatorElement]

/-- An isomorphism takes standard generators to standard generators. -/
theorem IsStandardSurfaceGenerators.map (h : IsStandardSurfaceGenerators a b) {π' : Type*}
    [Group π'] {f : π →* π'} (hf : Function.Bijective f) :
    IsStandardSurfaceGenerators (f ∘ a) (f ∘ b) := by
  have e : (FreeGroup.lift fun p : Fin g × Fin 2 => ![(f ∘ a) p.1, (f ∘ b) p.1] p.2) =
      f.comp (FreeGroup.lift fun p : Fin g × Fin 2 => ![a p.1, b p.1] p.2) :=
    FreeGroup.ext_hom _ _ fun ⟨i, j⟩ => by fin_cases j <;> simp
  constructor
  · rw [e, MonoidHom.coe_comp]
    exact hf.2.comp h.surjective
  · rw [e, ← h.ker_eq]
    ext w
    exact map_eq_one_iff f hf.1

/-- The boundary of the fundamental chain is a multiple of the neutral chain less the chain of
the product of all the commutators. -/
theorem sum_boundary_fundamentalChain_eq (f : π → ℝ) :
    ((fundamentalChain a b).sum fun q n => (n : ℝ) * (f q.2 - f (q.1 * q.2) + f q.1)) =
      (2 * g + 1) * f 1 - f (commutatorPrefix a b g) := by
  set T : π × π → ℝ := fun q => f q.2 - f (q.1 * q.2) + f q.1
  let F : (π × π →₀ ℤ) →+ ℝ :=
    Finsupp.liftAddHom fun q => AddMonoidHom.mk' (fun n : ℤ => (n : ℝ) * T q) fun m n => by
      push_cast; ring
  have hF : ∀ c, F c = c.sum fun q n => (n : ℝ) * T q := fun c => rfl
  have hs : ∀ q, F (Finsupp.single q 1) = T q := fun q => by simp [hF]
  change ((fundamentalChain a b).sum fun q n => (n : ℝ) * T q) = _
  rw [← hF, fundamentalChain, map_sum]
  have hi : ∀ i : Fin g, F (Finsupp.single (a i, b i) 1 + Finsupp.single (a i * b i, (a i)⁻¹) 1
      - Finsupp.single (a i, (a i)⁻¹) 1 + Finsupp.single (a i * b i * (a i)⁻¹, (b i)⁻¹) 1
      - Finsupp.single (b i, (b i)⁻¹) 1
      + Finsupp.single (commutatorPrefix a b i, ⁅a i, b i⁆) 1) =
      2 * f 1 + f (commutatorPrefix a b i) - f (commutatorPrefix a b ((i : ℕ) + 1)) := fun i => by
    simp only [map_add, map_sub, hs, T]
    rw [← commutatorPrefix_mul i, mul_inv_cancel, mul_inv_cancel, commutatorElement_def]
    ring
  rw [Finset.sum_congr rfl fun i _ => hi i, Fin.sum_univ_eq_sum_range
    (fun i => 2 * f 1 + f (commutatorPrefix a b i) - f (commutatorPrefix a b (i + 1)))]
  simp only [add_sub_assoc, Finset.sum_add_distrib, Finset.sum_range_sub'
    (fun i => f (commutatorPrefix a b i))]
  simp [commutatorPrefix, nsmul_eq_mul]
  ring

/-- The fundamental chain is a cycle modulo the chain of the neutral element. -/
theorem sum_boundary_fundamentalChain (h : commutatorPrefix a b g = 1) (f : π → ℝ) :
    ((fundamentalChain a b).sum fun q n => (n : ℝ) * (f q.2 - f (q.1 * q.2) + f q.1)) =
      2 * g * f 1 := by
  rw [sum_boundary_fundamentalChain_eq, h]
  ring

/-- A cup product which is a coboundary evaluates to zero. -/
theorem goldmanForm_eq_zero_of_cup_eq (h : commutatorPrefix a b g = 1)
    {u v : π → Matrix (Fin 2) (Fin 2) ℂ} {f : π → ℝ} (h0 : f 1 = 0)
    (hc : ∀ x y, adjointCup ρ u v (x, y) = f y - f (x * y) + f x) : goldmanForm a b ρ u v = 0 := by
  have e := sum_boundary_fundamentalChain h f
  rw [h0, mul_zero] at e
  exact (Finsupp.sum_congr fun q _ => by rw [hc q.1 q.2]).trans e

/-- A coboundary on the left pairs to zero with every cocycle. -/
theorem goldmanForm_coboundary_left (h : commutatorPrefix a b g = 1)
    {v : π → Matrix (Fin 2) (Fin 2) ℂ} (hv : IsAdjointCocycle ρ v)
    (X : Matrix (Fin 2) (Fin 2) ℂ) : goldmanForm a b ρ (adjointCoboundary ρ X) v = 0 := by
  refine goldmanForm_eq_zero_of_cup_eq h (f := fun x => traceForm X (v x))
    (by simp [hv.map_one, traceForm]) fun x y => ?_
  rw [adjointCup_eq, adjointCoboundary, traceForm_sub_left, traceForm_adjointMap]
  simp only [hv x y, traceForm_add_right]
  ring

/-- A coboundary on the right pairs to zero with every cocycle. -/
theorem goldmanForm_coboundary_right (h : commutatorPrefix a b g = 1)
    {u : π → Matrix (Fin 2) (Fin 2) ℂ} (hu : IsAdjointCocycle ρ u)
    (X : Matrix (Fin 2) (Fin 2) ℂ) : goldmanForm a b ρ u (adjointCoboundary ρ X) = 0 := by
  refine goldmanForm_eq_zero_of_cup_eq h (f := fun x => -traceForm (u x) (adjointMap ρ x X))
    (by simp [hu.map_one, traceForm]) fun x y => ?_
  rw [adjointCup_eq, adjointCoboundary, adjointMap_sub, traceForm_sub_right, ← adjointMap_mul]
  simp only [hu x y, traceForm_add_left]
  rw [adjointMap_mul x y X, traceForm_adjointMap]
  ring

/-- Goldman's form is skew on cocycles. -/
theorem goldmanForm_skew (h : commutatorPrefix a b g = 1)
    {u v : π → Matrix (Fin 2) (Fin 2) ℂ} (hu : IsAdjointCocycle ρ u) (hv : IsAdjointCocycle ρ v) :
    goldmanForm a b ρ v u = -goldmanForm a b ρ u v := by
  rw [eq_neg_iff_add_eq_zero]
  have hz := sum_boundary_fundamentalChain h fun x => -traceForm (u x) (v x)
  simp only [hu.map_one, hv.map_one] at hz
  rw [show traceForm (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 = 0 by simp [traceForm], neg_zero,
    mul_zero] at hz
  rw [goldmanForm, goldmanForm, ← Finsupp.sum_add, ← hz]
  refine Finsupp.sum_congr fun q _ => ?_
  rw [adjointCup_eq, adjointCup_eq, ← mul_add]
  congr 1
  simp only [hu q.1 q.2, hv q.1 q.2, traceForm_add_left, traceForm_add_right,
    traceForm_adjointMap, traceForm_comm (v q.1)]
  ring

/-- Goldman's form is linear in its first argument. -/
theorem goldmanForm_sum_smul_left {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (u : ι → π → Matrix (Fin 2) (Fin 2) ℂ) (v : π → Matrix (Fin 2) (Fin 2) ℂ) :
    goldmanForm a b ρ (fun x => ∑ i ∈ s, c i • u i x) v =
      ∑ i ∈ s, c i * goldmanForm a b ρ (u i) v := by
  simp only [goldmanForm, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  have : adjointCup ρ (fun x => ∑ i ∈ s, c i • u i x) v q =
      ∑ i ∈ s, c i * adjointCup ρ (u i) v q := by
    simp [adjointCup, Finset.sum_mul, trace_sum, Complex.re_sum, trace_smul]
  rw [this, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Goldman's form is linear in its second argument. -/
theorem goldmanForm_sum_smul_right {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (u : π → Matrix (Fin 2) (Fin 2) ℂ) (v : ι → π → Matrix (Fin 2) (Fin 2) ℂ) :
    goldmanForm a b ρ u (fun x => ∑ i ∈ s, c i • v i x) =
      ∑ i ∈ s, c i * goldmanForm a b ρ u (v i) := by
  simp only [goldmanForm, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  have : adjointCup ρ u (fun x => ∑ i ∈ s, c i • v i x) q =
      ∑ i ∈ s, c i * adjointCup ρ u (v i) q := by
    simp [adjointCup, Finset.mul_sum, Finset.sum_mul, trace_sum, Complex.re_sum, trace_smul]
  rw [this, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Conjugating the representation and both cocycles leaves the form unchanged. -/
theorem goldmanForm_conj (k : specialUnitaryGroup (Fin 2) ℂ)
    {σ : π →* specialUnitaryGroup (Fin 2) ℂ} (hσ : ∀ x, σ x = k * ρ x * k⁻¹)
    (u v : π → Matrix (Fin 2) (Fin 2) ℂ) :
    goldmanForm a b σ (fun x => (k : Matrix (Fin 2) (Fin 2) ℂ) * u x * star (k : Matrix _ _ ℂ))
        (fun x => (k : Matrix (Fin 2) (Fin 2) ℂ) * v x * star (k : Matrix _ _ ℂ)) =
      goldmanForm a b ρ u v := by
  refine Finsupp.sum_congr fun q _ => ?_
  have hk := star_mul_self_suTwo k
  have hs : (σ q.1 : Matrix (Fin 2) (Fin 2) ℂ) =
      (k : Matrix (Fin 2) (Fin 2) ℂ) * (ρ q.1 : Matrix (Fin 2) (Fin 2) ℂ) * star (k : Matrix _ _ ℂ)
          := by
    rw [hσ]
    rfl
  simp only [adjointCup, hs]
  set K := (k : Matrix (Fin 2) (Fin 2) ℂ)
  set R := (ρ q.1 : Matrix (Fin 2) (Fin 2) ℂ)
  have e : K * u q.1 * star K * (K * R * star K * (K * v q.2 * star K) * star (K * R * star K)) =
      K * (u q.1 * (R * v q.2 * star R)) * star K := by
    simp only [star_mul, star_star]
    simp only [mul_assoc]
    simp only [← mul_assoc (star K) K, hk, one_mul]
  rw [e, trace_mul_cycle, hk, one_mul]

end Canon.CharacterVariety

end
