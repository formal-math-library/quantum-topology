import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.JonesWenzlSlide
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.WeightMap
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ChebyshevTopTerm
import Canon.Other.Proofs.Lemmas.KnotPolynomial.WhiteheadDouble.ClaspPairing

/-!
# Functionals that let a cup slide round

A family of functionals on the endomorphisms of the Temperley–Lieb category that lets a cup slide
round is determined by its values on the Jones–Wenzl idempotents. In the two-letter model the
difference of the traces on the weights `k` and `k + 2` is such a family, one on the idempotent
with `k` strands and zero on the others, so every family is the combination of these.

## Main results

* `Canon.WhiteheadDouble.eq_sum_multiplicityTrace`
-/

noncomputable section

namespace Canon

open CategoryTheory Polynomial

namespace TL

variable {R : Type*} [CommRing R] {δ : R}

/-- A family that lets a cup slide round and vanishes on all Jones–Wenzl idempotents up to `N`
strands vanishes up to `N` strands. -/
theorem eq_zero_of_slide (F : ∀ n, (TLCat.of δ n ⟶ TLCat.of δ n) →ₗ[R] R)
    (hF : ∀ n (p : Fin (n + 1)) (u : TLCat.of δ (n + 2) ⟶ TLCat.of δ n),
      F (n + 2) (u ≫ diagram δ (PlanarMatching.cupAt p)) =
        F n (diagram δ (PlanarMatching.cupAt p) ≫ u))
    {N : ℕ} (hu : ∀ k : ℕ, 1 ≤ k → k < N → IsUnit ((Chebyshev.S R k).eval δ))
    (h : ∀ n ≤ N, F n (jonesWenzl δ n).asHom = 0) : ∀ n ≤ N, F n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro hn
  have hne : ∀ D, D ≠ PlanarMatching.id n → F n (diagram δ D) = 0 := fun D hD => by
    obtain ⟨i, i', hii, hi⟩ := D.exists_adjacent_top_of_ne_id hD
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    obtain ⟨p, D', hD'⟩ := exists_diagram_eq_comp_cupAt (δ := δ) D hi
    rw [hD', hF, ih m (by omega) (by omega), LinearMap.zero_apply]
  have hid : F n (𝟙 _) = 0 := by
    have hs := slide_jonesWenzl F hF fun k h1 h2 => hu k h1 (lt_of_lt_of_le h2 hn)
    rw [h n hn, Polynomial.sum_over_range' _ (fun m => by simp) (n + 1) ?_,
      Finset.sum_range_succ, Finset.sum_eq_zero fun m hm => by
        rw [ih m (Finset.mem_range.1 hm) (by have := Finset.mem_range.1 hm; omega),
          LinearMap.zero_apply, mul_zero], zero_add] at hs
    · have hc : (Chebyshev.S R (n : ℤ)).coeff n = 1 := by
        rw [← Chebyshev.map_S (Int.castRingHom R), coeff_map]
        have := (chebyshevS_monic_and_natDegree ℤ n).1.coeff_natDegree
        rw [(chebyshevS_monic_and_natDegree ℤ n).2] at this
        rw [this, map_one]
      rw [hc, one_mul] at hs
      exact hs.symm
    · rw [← Chebyshev.map_S (Int.castRingHom R)]
      exact Nat.lt_succ_of_le (natDegree_map_le.trans (chebyshevS_monic_and_natDegree ℤ n).2.le)
  refine (basis δ n n).ext fun D => ?_
  rw [basis_apply, LinearMap.zero_apply]
  by_cases hD : D = PlanarMatching.id n
  · rw [hD, diagram_id, hid]
  · exact hne D hD

end TL

namespace WhiteheadDouble

open Finset Matrix QHolonomicity QHolonomicity.WeightModule PlanarMatching

variable {K : Type*} [Field K] (A : Kˣ)

theorem isSnakePair_forms : IsSnakePair (aboveForm A) (belowForm A) := by
  constructor <;> intro x y <;> cases x <;> cases y <;>
    simp [aboveForm, belowForm]

theorem loopValue_forms :
    loopValue (aboveForm A) (belowForm A) = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2 := by
  simp [loopValue, aboveForm, belowForm]
  ring

/-- The loop value of the two-letter model. -/
abbrev modelLoop : K := loopValue (aboveForm A) (belowForm A)

/-- A matching in the two-letter model keeps the weight. -/
theorem preservesWeight_weightMatrix {n m : ℕ} (D : PlanarMatching n m) {s : Fin n → Bool}
    {t : Fin m → Bool} (h : weightMatrix (aboveForm A) (belowForm A) D s t ≠ 0) :
    wordWeight s = wordWeight t := by
  let f : Fin n ⊕ Fin m → ℤ := Sum.elim (fun i => letterSign (s i)) fun i => -letterSign (t i)
  have key : ∀ x y, D.partner x = y → boundaryPosition x < boundaryPosition y →
      f x + f y = 0 := by
    intro x y hxy hlt
    rw [weightMatrix_apply] at h
    have hx := Finset.prod_ne_zero_iff.1 h x (mem_univ x)
    rw [pointFactor, hxy, if_pos hlt] at hx
    rcases x with i | i <;> rcases y with j | j <;>
      simp only [arcWeight, Sum.elim_inl, Sum.elim_inr] at hx
    · revert hx
      rcases Bool.eq_false_or_eq_true (s i) with hi | hi <;>
        rcases Bool.eq_false_or_eq_true (s j) with hj | hj <;> simp [f, hi, hj, belowForm,
            letterSign]
    · revert hx
      rcases Bool.eq_false_or_eq_true (s i) with hi | hi <;>
        rcases Bool.eq_false_or_eq_true (t j) with hj | hj <;> simp [f, hi, hj]
    · revert hx
      rcases Bool.eq_false_or_eq_true (t i) with hi | hi <;>
        rcases Bool.eq_false_or_eq_true (s j) with hj | hj <;> simp [f, hi, hj]
    · revert hx
      rcases Bool.eq_false_or_eq_true (t i) with hi | hi <;>
        rcases Bool.eq_false_or_eq_true (t j) with hj | hj <;> simp [f, hi, hj, aboveForm,
            letterSign]
  have hsum : ∑ x, f x = 0 := by
    refine Finset.sum_involution (fun x _ => D.partner x) (fun x _ => ?_)
      (fun x _ _ => D.partner_ne x) (fun x _ => mem_univ _) fun x _ => D.partner_partner x
    rcases lt_trichotomy (boundaryPosition x) (boundaryPosition (D.partner x)) with hlt | heq | hgt
    · exact key x _ rfl hlt
    · exact absurd (boundaryPosition_injective heq).symm (D.partner_ne x)
    · rw [add_comm]; exact key _ x (D.partner_partner x) hgt
  rw [Fintype.sum_sum_type] at hsum
  simp only [f, Sum.elim_inl, Sum.elim_inr, sum_neg_distrib, add_neg_eq_zero] at hsum
  exact hsum

/-- A morphism in the two-letter model keeps the weight. -/
theorem preservesWeight_weightMap {n m : ℕ}
    (x : TLCat.of (modelLoop A) n ⟶ TLCat.of (modelLoop A) m) {s : Fin n → Bool}
    {t : Fin m → Bool} (h : TL.weightMap (aboveForm A) (belowForm A) x s t ≠ 0) :
    wordWeight s = wordWeight t := by
  revert h
  induction (TL.basis (modelLoop A) n m).mem_span x using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨D, rfl⟩ := hx
    rw [TL.basis_apply, TL.weightMap_diagram]
    exact preservesWeight_weightMatrix A D
  | zero => simp
  | add x y _ _ hx hy =>
    intro h
    rw [map_add, Matrix.add_apply] at h
    by_contra hne
    exact h (by rw [not_not.1 (mt hx hne), not_not.1 (mt hy hne), add_zero])
  | smul r x _ hx =>
    intro h
    rw [map_smul, Matrix.smul_apply, smul_eq_mul] at h
    exact hx (right_ne_zero_of_mul h)

/-- The difference of the traces on the weights `k` and `k + 2` in the two-letter model. -/
def multiplicityTrace (n : ℕ) (k : ℤ) :
    (TLCat.of (modelLoop A) n ⟶ TLCat.of (modelLoop A) n) →ₗ[K] K where
  toFun x := (∑ s with wordWeight s = k, TL.weightMap (aboveForm A) (belowForm A) x s s) -
    ∑ s with wordWeight s = k + 2, TL.weightMap (aboveForm A) (belowForm A) x s s
  map_add' x y := by simp only [map_add, Matrix.add_apply, sum_add_distrib]; ring
  map_smul' r x := by
    simp only [map_smul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_sum, mul_sub]

theorem multiplicityTrace_apply (n : ℕ) (k : ℤ)
    (x : TLCat.of (modelLoop A) n ⟶ TLCat.of (modelLoop A) n) :
    multiplicityTrace A n k x =
      (∑ s with wordWeight s = k, TL.weightMap (aboveForm A) (belowForm A) x s s) -
        ∑ s with wordWeight s = k + 2, TL.weightMap (aboveForm A) (belowForm A) x s s :=
  rfl

/-- The multiplicity traces let any morphism slide round. -/
theorem multiplicityTrace_comp_comm {n m : ℕ} (k : ℤ)
    (u : TLCat.of (modelLoop A) n ⟶ TLCat.of (modelLoop A) m)
    (v : TLCat.of (modelLoop A) m ⟶ TLCat.of (modelLoop A) n) :
    multiplicityTrace A n k (u ≫ v) = multiplicityTrace A m k (v ≫ u) := by
  have key : ∀ μ : ℤ,
      (∑ s with wordWeight s = μ, TL.weightMap (aboveForm A) (belowForm A) (u ≫ v) s s) =
        ∑ t with wordWeight t = μ, TL.weightMap (aboveForm A) (belowForm A) (v ≫ u) t t := by
    intro μ
    simp only [TL.weightMap_comp (isSnakePair_forms A), Matrix.mul_apply, sum_filter]
    simp only [← sum_filter]
    rw [sum_filter, sum_filter]
    simp only [ite_sum_zero]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun t _ => sum_congr rfl fun s _ => ?_
    by_cases h0 : TL.weightMap (aboveForm A) (belowForm A) u s t = 0
    · simp [h0]
    · rw [preservesWeight_weightMap A u h0, mul_comm]
  rw [multiplicityTrace_apply, multiplicityTrace_apply, key, key]

omit [Field K] in
theorem wordWeight_mem_Icc {n : ℕ} (s : Fin n → Bool) :
    -(n : ℤ) ≤ wordWeight s ∧ wordWeight s ≤ n := by
  refine ⟨?_, ?_⟩
  · refine le_trans ?_ (Finset.sum_le_sum fun i _ => (?_ : (-1 : ℤ) ≤ if s i then 1 else -1))
    · simp
    · split_ifs <;> simp
  · refine le_trans (Finset.sum_le_sum fun i _ => (?_ : (if s i then (1 : ℤ) else -1) ≤ 1)) ?_
    · split_ifs <;> simp
    · simp

theorem multiplicityTrace_eq_zero {n : ℕ} {k : ℤ} (hk : (n : ℤ) < k) :
    multiplicityTrace A n k = 0 := by
  refine LinearMap.ext fun x => ?_
  rw [multiplicityTrace_apply, LinearMap.zero_apply, filter_false_of_mem fun s _ h => ?_,
    filter_false_of_mem fun s _ h => ?_, sum_empty, sub_zero]
  all_goals have := (wordWeight_mem_Icc s).2; omega

/-- A sum over the basis of a function of the weight depends on the module up to isomorphism. -/
theorem sum_wt_eq_of_isomorphic {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {M : WeightModule K ι} {N : WeightModule K κ} (h : Isomorphic N M)
    (φ : ℤ → K) : ∑ i, φ (M.wt i) = ∑ j, φ (N.wt j) := by
  obtain ⟨g, f, ⟨hw, -, -⟩, hgf, hfg⟩ := h
  calc ∑ i, φ (M.wt i) = ∑ i, ∑ j, g i j * f j i * φ (N.wt j) := by
        refine sum_congr rfl fun i _ => ?_
        rw [← one_mul (φ (M.wt i)), show (1 : K) = (g * f) i i by rw [hgf, one_apply_eq],
          Matrix.mul_apply, sum_mul]
        refine sum_congr rfl fun j _ => ?_
        by_cases h0 : g i j = 0
        · simp [h0]
        · rw [hw i j h0]
    _ = ∑ j, (f * g) j j * φ (N.wt j) := by
        rw [Finset.sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [Matrix.mul_apply, sum_mul]
        exact sum_congr rfl fun i _ => by ring
    _ = _ := by simp [hfg]

/-- The multiplicity traces of the identity are the multiplicities of the irreducible modules,
so those of a Jones–Wenzl idempotent select it. -/
theorem multiplicityTrace_jonesWenzl (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) {n : ℕ} (k : ℕ)
    (hu : ∀ i : ℕ, 1 ≤ i → i < n → IsUnit ((Chebyshev.S K i).eval (modelLoop A))) :
    multiplicityTrace A n k (TL.jonesWenzl (modelLoop A) n).asHom = if n = k then 1 else 0 := by
  rw [TL.slide_jonesWenzl (fun m => multiplicityTrace A m k)
    (fun m p u => multiplicityTrace_comp_comm A k u _) hu]
  let δ : ℤ → K := fun z => (if z = (k : ℤ) then 1 else 0) - if z = (k : ℤ) + 2 then 1 else 0
  have hid : ∀ m, multiplicityTrace A m k (𝟙 _) = ∑ s, δ ((tensorPower A m).wt s) := by
    intro m
    rw [multiplicityTrace_apply, sum_filter, sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [← TL.diagram_id, TL.weightMap_diagram, weightMatrix_id, one_apply_eq, wt_tensorPower]
  have hirr : ∀ d : ℕ, ∑ i, δ ((irreducible A d).wt i) = if d = k + 1 then 1 else 0 := by
    intro d
    have hcount : ∀ z : ℕ, (∑ i : Fin d, if (irreducible A d).wt i = (z : ℤ) then (1 : K) else 0) =
        if z < d ∧ (d - 1 - z) % 2 = 0 then 1 else 0 := by
      intro z
      have hw : ∀ i : Fin d, (irreducible A d).wt i = (d : ℤ) - 1 - 2 * (i : ℕ) := fun i => rfl
      simp only [hw]
      split_ifs with h
      · rw [sum_eq_single ⟨(d - 1 - z) / 2, by omega⟩ (fun i _ hi => if_neg fun e => hi
          (Fin.ext (show (i : ℕ) = (d - 1 - z) / 2 by omega))) (by simp), if_pos]
        push_cast
        omega
      · exact sum_eq_zero fun i _ => if_neg fun e => h ⟨by omega, by omega⟩
    have h2 : ((k : ℤ) + 2) = ((k + 2 : ℕ) : ℤ) := by push_cast; rfl
    simp only [δ, h2, sum_sub_distrib, hcount]
    split_ifs <;> first | omega | simp
  rw [← Chebyshev.map_S (Int.castRingHom K)]
  have h := sum_coeff_chebyshev_mul (A := A) hA (f := fun d => if d = k + 1 then (1 : K) else 0)
    (g := fun m => multiplicityTrace A m k (𝟙 _)) (by simp) (fun m S _ _ d hiso => by
      rw [hid, sum_wt_eq_of_isomorphic hiso δ, Fintype.sum_sigma]
      exact sum_congr rfl fun s _ => hirr (d s)) n
  simp only [Nat.add_right_cancel_iff] at h
  rw [← h, Polynomial.sum_def, Polynomial.sum_def]
  refine Finset.sum_subset_zero_on_sdiff (Polynomial.support_map_subset _ _) (fun m hm => ?_)
    fun m _ => by rw [coeff_map]; rfl
  have := (Finset.mem_sdiff.1 hm).2
  rw [notMem_support_iff, coeff_map] at this
  rw [show ((((Chebyshev.S ℤ (n : ℤ)).coeff m : ℤ)) : K) = 0 from this, zero_mul]

/-- A family that lets a cup slide round is the combination of the multiplicity traces by its
values on the Jones–Wenzl idempotents. -/
theorem eq_sum_multiplicityTrace (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1)
    (F : ∀ n, (TLCat.of (modelLoop A) n ⟶ TLCat.of (modelLoop A) n) →ₗ[K] K)
    (hF : ∀ n (p : Fin (n + 1)) (u : TLCat.of (modelLoop A) (n + 2) ⟶ TLCat.of (modelLoop A) n),
      F (n + 2) (u ≫ TL.diagram (modelLoop A) (PlanarMatching.cupAt p)) =
        F n (TL.diagram (modelLoop A) (PlanarMatching.cupAt p) ≫ u))
    {n : ℕ} (hu : ∀ k : ℕ, 1 ≤ k → k < n → IsUnit ((Chebyshev.S K k).eval (modelLoop A)))
    (x : TLCat.of (modelLoop A) n ⟶ TLCat.of (modelLoop A) n) :
    F n x = ∑ k ∈ Finset.range (n + 1),
      multiplicityTrace A n k x * F k (TL.jonesWenzl (modelLoop A) k).asHom := by
  let G : ∀ m, (TLCat.of (modelLoop A) m ⟶ TLCat.of (modelLoop A) m) →ₗ[K] K := fun m =>
    F m - ∑ k ∈ Finset.range (n + 1),
      F k (TL.jonesWenzl (modelLoop A) k).asHom • multiplicityTrace A m k
  have hG := TL.eq_zero_of_slide G (fun m p u => by
    simp only [G, LinearMap.sub_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
      hF, multiplicityTrace_comp_comm A _ u]) hu (fun m hm => by
    simp only [G, LinearMap.sub_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single m (fun k _ hk => ?_) fun h => absurd (Finset.mem_range.2 (by omega)) h,
      multiplicityTrace_jonesWenzl A hA m fun i h1 h2 => hu i h1 (lt_of_lt_of_le h2 hm),
      if_pos rfl, mul_one, sub_self]
    rw [multiplicityTrace_jonesWenzl A hA k fun i h1 h2 => hu i h1 (lt_of_lt_of_le h2 hm),
      if_neg fun e => hk e.symm, mul_zero]) n le_rfl
  have := LinearMap.congr_fun hG x
  simp only [G, LinearMap.sub_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, LinearMap.zero_apply, sub_eq_zero] at this
  rw [this]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

end WhiteheadDouble

end Canon
