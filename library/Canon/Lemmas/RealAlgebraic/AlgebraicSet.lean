/-
Real algebraic sets are neighbourhood retracts.
-/
import Canon.Lemmas.RealAlgebraic.CellDecomposition
import Canon.Lemmas.RealAlgebraic.RootCount
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.TietzeExtension

/-!
# Real algebraic sets

For finitely many polynomials on `ℝⁿ` there is a cell decomposition on whose cells each of them
vanishes everywhere or nowhere: after a linear change of coordinates they are monic in the first
coordinate, and one cuts the cylinders over a decomposition adapted to the polynomials in the
other coordinates that fix the numbers of roots.  Hence a real algebraic set is a neighbourhood
retract.

## Main results

* `RealAlgebraic.exists_cellDecomposition`: the decomposition.
* `RealAlgebraic.isNbhdRetract_zeroSet`: zero sets of finitely many polynomials.
-/

open Set Topology Polynomial

namespace RealAlgebraic

variable {n : ℕ}

/-- A polynomial function on `ℝⁿ` is continuous. -/
theorem continuous_mvEval (p : MvPolynomial (Fin n) ℝ) :
    Continuous fun x : Fin n → ℝ => MvPolynomial.eval x p := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q hp hq => simpa using hp.fun_add hq
  | mul_X p i hp => simpa using hp.fun_mul (continuous_apply i)

section Shear

variable {R : Type*} [CommRing R]

/-- The substitution `xᵢ = T vᵢ + (0, s)ᵢ` of a polynomial, as a polynomial in `T` with
coefficients polynomials in `s`. -/
noncomputable def sheared (v : Fin (n + 1) → R) :
    MvPolynomial (Fin (n + 1)) R →+* (MvPolynomial (Fin n) R)[X] :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C) fun i =>
    Polynomial.C (MvPolynomial.C (v i)) * Polynomial.X +
      Polynomial.C (Fin.cons (α := fun _ => MvPolynomial (Fin n) R) 0 MvPolynomial.X i)

/-- Evaluating the sheared polynomial is evaluating at `u • v + (0, s)`. -/
theorem eval_sheared (v : Fin (n + 1) → R) (p : MvPolynomial (Fin (n + 1)) R) (u : R)
    (s : Fin n → R) :
    ((sheared v p).map (MvPolynomial.eval s)).eval u =
      MvPolynomial.eval (u • v + Fin.cons (α := fun _ => R) 0 s) p := by
  have h : ((Polynomial.evalRingHom u).comp
      (Polynomial.mapRingHom (MvPolynomial.eval s))).comp (sheared v) =
        MvPolynomial.eval (u • v + Fin.cons (α := fun _ => R) 0 s) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
    · simp [sheared]
    · refine Fin.cases ?_ (fun j => ?_) i <;> simp [sheared] <;> ring
  exact RingHom.congr_fun h p

/-- The sheared polynomial has degree at most the total degree, and the coefficient there is the
value at `v` of the top homogeneous part. -/
theorem natDegree_sheared_le (v : Fin (n + 1) → R) (p : MvPolynomial (Fin (n + 1)) R) :
    (sheared v p).natDegree ≤ p.totalDegree ∧
      (sheared v p).coeff p.totalDegree =
        MvPolynomial.C (MvPolynomial.eval v
          (MvPolynomial.homogeneousComponent p.totalDegree p)) := by
  classical
  set t : Fin (n + 1) → (MvPolynomial (Fin n) R)[X] := fun i =>
    Polynomial.C (MvPolynomial.C (v i)) * Polynomial.X +
      Polynomial.C (Fin.cons (α := fun _ => MvPolynomial (Fin n) R) 0 MvPolynomial.X i) with ht
  have ht1 : ∀ i, (t i).natDegree ≤ 1 := fun i => natDegree_linear_le
  have ht2 : ∀ i, (t i).coeff 1 = MvPolynomial.C (v i) := fun i => by simp [ht]
  have hpow : ∀ i (a : ℕ), (t i ^ a).natDegree ≤ a := fun i a =>
    natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left a (ht1 i))
  have hmon : ∀ (d : Fin (n + 1) →₀ ℕ) (s : Finset (Fin (n + 1))),
      (∏ i ∈ s, t i ^ d i).natDegree ≤ ∑ i ∈ s, d i ∧
        (∏ i ∈ s, t i ^ d i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, MvPolynomial.C (v i) ^ d i := by
    intro d s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
      refine ⟨natDegree_mul_le.trans (Nat.add_le_add (hpow a (d a)) ih.1), ?_⟩
      rw [coeff_mul_add_eq_of_natDegree_le (hpow a (d a)) ih.1, ih.2]
      congr 1
      have h := coeff_pow_of_natDegree_le (m := d a) (ht1 a)
      rwa [mul_one, ht2] at h
  have hsum : sheared v p =
      ∑ d ∈ p.support, Polynomial.C (MvPolynomial.C (MvPolynomial.coeff d p)) *
        ∏ i, t i ^ d i := by
    rw [sheared, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
    rfl
  have hdeg : ∀ d ∈ p.support, ∑ i, d i ≤ p.totalDegree := fun d hd => by
    refine le_trans (le_of_eq ?_) (MvPolynomial.le_totalDegree hd)
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
  refine ⟨?_, ?_⟩
  · rw [hsum]
    exact natDegree_sum_le_of_forall_le _ _ fun d hd =>
      natDegree_C_mul_le _ _ |>.trans ((hmon d Finset.univ).1.trans (hdeg d hd))
  · rw [hsum, finsetSum_coeff, MvPolynomial.eval_eq', map_sum]
    refine Finset.sum_congr_of_eq_on_inter ?_ ?_ ?_ <;> intro d hd hd'
    · rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt, mul_zero]
      refine lt_of_le_of_lt (hmon d Finset.univ).1 (lt_of_le_of_ne (hdeg d hd) fun he => ?_)
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent,
        if_pos (by rw [Finsupp.degree_eq_sum]; exact he)] at hd'
      exact hd' (MvPolynomial.mem_support_iff.1 hd)
    · exfalso
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hd
      split_ifs at hd with h
      · exact hd' (MvPolynomial.mem_support_iff.2 hd)
      · exact hd rfl
    · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hd'
      split_ifs at hd' with h
      · rw [MvPolynomial.coeff_homogeneousComponent, if_pos h, coeff_C_mul, map_mul, map_prod]
        congr 1
        rw [← h, Finsupp.degree_eq_sum, (hmon d Finset.univ).2]
        simp
      · exact absurd rfl hd'

/-- The top homogeneous part of a nonzero polynomial is not zero. -/
theorem homogeneousComponent_totalDegree_ne_zero {σ : Type*} {p : MvPolynomial σ R} (hp : p ≠ 0) :
    MvPolynomial.homogeneousComponent p.totalDegree p ≠ 0 := by
  classical
  obtain ⟨d, hd, hdmax⟩ := p.support.exists_mem_eq_sup (MvPolynomial.support_nonempty.2 hp)
    fun s => s.sum fun _ e => e
  intro h
  have hc := congrArg (MvPolynomial.coeff d) h
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero, if_pos] at hc
  · exact MvPolynomial.mem_support_iff.1 hd hc
  · rw [MvPolynomial.totalDegree, hdmax]
    rfl

end Shear

/-- **The cell decomposition adapted to finitely many polynomials.** -/
theorem exists_cellDecomposition (n : ℕ) (P : Finset (MvPolynomial (Fin n) ℝ)) :
    ∃ 𝒞 : Finset (Set (Fin n → ℝ)), IsCellDecomposition 𝒞 ∧
      ∀ p ∈ P, ∀ C ∈ 𝒞, IsZeroOrNeZeroOn (fun x => MvPolynomial.eval x p) C := by
  classical
  induction n with
  | zero =>
    refine ⟨{univ}, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun p _ C _ => ?_⟩
    · simp
    · simpa using isPreconnected_univ
    · simp
    · simp
    · simp
    · simp
    · simp only [Finset.mem_singleton, forall_eq, closure_univ]
      exact ⟨id, continuous_id, fun _ => trivial, eqOn_refl _ _⟩
    · simp only [Finset.mem_singleton, forall_eq]
      intro x _ U hU
      exact ⟨U, hU, subset_rfl, (Subsingleton.intro fun a b => funext fun i => i.elim0 :
        Subsingleton (Fin 0 → ℝ)).allEq |> fun h =>
          (Set.Subsingleton.isPreconnected fun a _ b _ => h a b)⟩
    · by_cases h : MvPolynomial.eval (fun i : Fin 0 => i.elim0) p = 0
      · exact Or.inl fun x _ => by
          show MvPolynomial.eval x p = 0
          rwa [show x = fun i : Fin 0 => i.elim0 from funext fun i => i.elim0]
      · exact Or.inr fun x _ => by
          show MvPolynomial.eval x p ≠ 0
          rwa [show x = fun i : Fin 0 => i.elim0 from funext fun i => i.elim0]
  | succ n ih =>
    set P' := P.filter fun p => p ≠ 0 with hP'
    have hne : (MvPolynomial.X 0 *
        ∏ p ∈ P', MvPolynomial.homogeneousComponent p.totalDegree p :
          MvPolynomial (Fin (n + 1)) ℝ) ≠ 0 :=
      mul_ne_zero (MvPolynomial.X_ne_zero _) (Finset.prod_ne_zero_iff.2 fun p hp =>
        homogeneousComponent_totalDegree_ne_zero (Finset.mem_filter.1 hp).2)
    obtain ⟨v, hv⟩ : ∃ v : Fin (n + 1) → ℝ, MvPolynomial.eval v (MvPolynomial.X 0 *
        ∏ p ∈ P', MvPolynomial.homogeneousComponent p.totalDegree p) ≠ 0 := by
      by_contra! h
      exact hne (MvPolynomial.funext fun x => by rw [h x, map_zero])
    rw [map_mul, MvPolynomial.eval_X, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hv
    obtain ⟨hv0, hvP⟩ := hv
    set c : MvPolynomial (Fin (n + 1)) ℝ → ℝ := fun p =>
      MvPolynomial.eval v (MvPolynomial.homogeneousComponent p.totalDegree p) with hc
    set M : MvPolynomial (Fin (n + 1)) ℝ → (MvPolynomial (Fin n) ℝ)[X] := fun p =>
      Polynomial.C (MvPolynomial.C (c p)⁻¹) * sheared v p with hM
    have hMm : ∀ p ∈ P', (M p).Monic := fun p hp => by
      obtain ⟨h1, h2⟩ := natDegree_sheared_le v p
      refine monic_of_natDegree_le_of_coeff_eq_one _ ((natDegree_C_mul_le _ _).trans h1) ?_
      rw [hM, coeff_C_mul, h2, ← map_mul, inv_mul_cancel₀ (hvP p hp), map_one]
    have hall : ∀ p : P', (M p.1).Monic := fun p => hMm p.1 p.2
    choose T hT using fun p : P' => exists_rootCount_polynomials (hall p)
    obtain ⟨TQ, hTQ⟩ := exists_rootCount_polynomials
      (monic_prod_of_monic P'.attach (fun p => M p.1) fun p _ => hall p)
    obtain ⟨𝒞, h𝒞, hsign⟩ := ih (TQ ∪ P'.attach.biUnion T)
    have hcnt : ∀ {R : (MvPolynomial (Fin n) ℝ)[X]} {S : Finset (MvPolynomial (Fin n) ℝ)},
        S ⊆ TQ ∪ P'.attach.biUnion T →
        (∀ x y : Fin n → ℝ, (∀ q ∈ S, MvPolynomial.eval x q = 0 ↔ MvPolynomial.eval y q = 0) →
          rootCount (R.map (MvPolynomial.eval x)) = rootCount (R.map (MvPolynomial.eval y))) →
        ∀ C ∈ 𝒞, ∃ r, ∀ x ∈ C, rootCount (R.map (MvPolynomial.eval x)) = r := by
      intro R S hS hR C hC
      obtain ⟨x₀, hx₀⟩ := h𝒞.nonempty C hC
      refine ⟨_, fun x hx => hR x x₀ fun q hq => ?_⟩
      rcases hsign q (hS hq) C hC with h | h
      · exact ⟨fun _ => h x₀ hx₀, fun _ => h x hx⟩
      · exact ⟨fun h' => absurd h' (h x hx), fun h' => absurd h' (h x₀ hx₀)⟩
    obtain ⟨𝒟, h𝒟, hzero⟩ := exists_cellDecomposition_cylinder h𝒞 P'.attach
      (fun p x => (M p.1).map (MvPolynomial.eval x)) (fun p => (M p.1).natDegree)
      (fun p x => (hall p).map _) (fun p x => (hall p).natDegree_map _)
      (fun p m => by simp only [coeff_map]; exact continuous_mvEval _)
      (fun p _ C hC => hcnt ((Finset.subset_biUnion_of_mem T (Finset.mem_attach _ p)).trans
        Finset.subset_union_right) (hT p) C hC)
      (fun C hC => by
        simp only [← Polynomial.map_prod]
        exact hcnt Finset.subset_union_left hTQ C hC)
    let e : ℝ × (Fin n → ℝ) ≃ₜ (Fin (n + 1) → ℝ) :=
      { toFun := fun q => q.1 • v + Fin.cons (α := fun _ => ℝ) 0 q.2
        invFun := fun x => (x 0 / v 0, fun i => x i.succ - x 0 / v 0 * v i.succ)
        left_inv := fun q => by
          refine Prod.ext ?_ (funext fun i => ?_) <;> simp [hv0]
        right_inv := fun x => by
          refine funext fun i => Fin.cases ?_ (fun j => ?_) i <;> simp [hv0]
        continuous_toFun := by
          refine (continuous_fst.smul continuous_const).add (continuous_pi fun i => ?_)
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa using continuous_const
          · simp only [Fin.cons_succ]
            exact (continuous_apply j).comp continuous_snd
        continuous_invFun := by fun_prop }
    refine ⟨𝒟.image fun A => e '' A, h𝒟.image e, fun p hp => ?_⟩
    simp only [Finset.forall_mem_image]
    intro A hA
    by_cases hp0 : p = 0
    · subst hp0
      exact Or.inl fun x _ => map_zero _
    have hp' : p ∈ P' := Finset.mem_filter.2 ⟨hp, hp0⟩
    have key : ∀ q : ℝ × (Fin n → ℝ), ((M p).map (MvPolynomial.eval q.2)).eval q.1 =
        (c p)⁻¹ * MvPolynomial.eval (e q) p := fun q => by
      rw [hM, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C,
        MvPolynomial.eval_C, eval_sheared]
      rfl
    rcases hzero ⟨p, hp'⟩ (Finset.mem_attach _ _) A hA with h | h
    · refine Or.inl fun x hx => ?_
      obtain ⟨q, hq, rfl⟩ := hx
      have := h q hq
      simp only [key] at this
      exact (mul_eq_zero.1 this).resolve_left (inv_ne_zero (hvP p hp'))
    · refine Or.inr fun x hx h0 => ?_
      obtain ⟨q, hq, rfl⟩ := hx
      have h1 := h q hq
      simp only [key] at h1
      exact h1 (mul_eq_zero_of_right _ h0)

/-- **Real algebraic sets are neighbourhood retracts.** -/
theorem isNbhdRetract_zeroSet {n : ℕ} (P : Finset (MvPolynomial (Fin n) ℝ)) :
    IsNbhdRetract {x : Fin n → ℝ | ∀ p ∈ P, MvPolynomial.eval x p = 0} := by
  classical
  obtain ⟨𝒞, h𝒞, hP⟩ := exists_cellDecomposition n P
  have hZ : ∀ C ∈ 𝒞, (C ∩ {x : Fin n → ℝ | ∀ p ∈ P, MvPolynomial.eval x p = 0}).Nonempty →
      C ⊆ {x : Fin n → ℝ | ∀ p ∈ P, MvPolynomial.eval x p = 0} := by
    rintro C hC ⟨x, hxC, hx⟩ y hy p hp
    rcases hP p hp C hC with h | h
    · exact h y hy
    · exact absurd (hx p hp) (h x hxC)
  have hclosed : IsClosed {x : Fin n → ℝ | ∀ p ∈ P, MvPolynomial.eval x p = 0} := by
    simp only [ofPred_forall]
    exact isClosed_biInter fun p _ =>
      isClosed_eq (continuous_mvEval p) continuous_const
  rw [h𝒞.eq_biUnion hZ] at hclosed ⊢
  exact h𝒞.isNbhdRetract_biUnion _ (Finset.filter_subset _ _) hclosed

end RealAlgebraic
