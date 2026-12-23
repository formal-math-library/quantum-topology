/-
Descent of the SL3 torus from a square root of ω to ω.
-/
import Canon.Lemmas.QuantumTrace.BaseChange.Torus
import Canon.Lemmas.QuantumTrace.SLn.SideParity
import Mathlib.Algebra.Polynomial.Laurent

/-!
# From `ℤ[t, t⁻¹]` to `ℤ[ω, ω⁻¹]`, `ω = t²`

A quantum torus at `p` for the form `ω'` embeds in that at `q` for the form `2 ω'` when a
homomorphism of the coefficients sends `p` to `q²`; its image consists of the elements with
coefficients in the image.  A Laurent polynomial over `ℤ` fixed by `t ↦ -t` is one in `t²`.
On a surface without boundary the form of the `n`-triangulation is twice the exchange form.
-/

open scoped Manifold

noncomputable section

namespace Skein.QuantumTorus

variable {R R' : Type*} [CommRing R] [CommRing R'] {Λ : Type*} [AddCommGroup Λ]
  {ω ω' : Λ →+ Λ →+ ℤ}

/-- The embedding of the torus at `p` for `ω'` in that at `q` for `2 ω'`, when `d p = q²`. -/
theorem exists_halvingEmbedding (d : R' →+* R) (hd : Function.Injective d) {p : R'ˣ} {q : Rˣ}
    (hpq : d (p : R') = ((q ^ 2 : Rˣ) : R)) (hω : ∀ a b, ω a b = 2 * ω' a b) :
    ∃ ι : QuantumTorus R' p ω' →+* QuantumTorus R q ω, Function.Injective ι ∧
      (∀ r x, ι (r • x) = d r • ι x) ∧ (∀ a, ι (e p ω' a) = e q ω a) ∧
      ∀ x, (∀ a, coeff q ω x a ∈ d.range) → x ∈ ι.range := by
  let g : QuantumTorus R (q ^ 2) ω' →ₐ[R] QuantumTorus R q ω :=
    lift (e q ω) (fun a b => by
      rw [e_mul_e, hω, zpow_mul]
      norm_cast) e_zero
  let ι : QuantumTorus R' p ω' →+* QuantumTorus R q ω := g.toRingHom.comp (baseChange d hpq)
  have hs : ∀ r x, ι (r • x) = d r • ι x := fun r x => by simp [ι, baseChange_smul]
  have he : ∀ a, ι (e p ω' a) = e q ω a := fun a => by simp [ι, baseChange_e, g, lift_e]
  have hcoeff : ∀ x, coeff q ω (ι x) = (coeff p ω' x).mapRange d (map_zero d) := by
    intro x
    have hx : x ∈ Submodule.span R' (Set.range (e p ω')) := by rw [span_e]; trivial
    induction hx using Submodule.span_induction with
    | mem z hz => obtain ⟨a, rfl⟩ := hz; simp [he, coeff_e]
    | zero => simp
    | add z z' _ _ h h' => rw [map_add, map_add, map_add, h, h', Finsupp.mapRange_add (map_add d)]
    | smul r z _ h =>
      rw [hs, map_smul, map_smul, h]
      ext c
      simp
  have hbasis : ∀ x, x = Finsupp.linearCombination R' (e p ω') (coeff p ω' x) := by
    intro x
    have h : (Finsupp.linearCombination R' (e p ω')).comp (coeff p ω') = LinearMap.id :=
      linearMap_ext fun a => by simp [coeff_e]
    exact (LinearMap.congr_fun h x).symm
  refine ⟨ι, fun x y hxy => ?_, hs, he, fun x hx => ?_⟩
  · have h := congrArg (coeff q ω) hxy
    rw [hcoeff, hcoeff] at h
    rw [hbasis x, hbasis y, Finsupp.mapRange_injective d (map_zero d) hd h]
  · have h : (Finsupp.linearCombination R (e q ω)).comp (coeff q ω) = LinearMap.id :=
      linearMap_ext fun a => by simp [coeff_e]
    rw [show x = Finsupp.linearCombination R (e q ω) (coeff q ω x) from
      (LinearMap.congr_fun h x).symm, Finsupp.linearCombination_apply]
    refine Subring.sum_mem _ fun a _ => ?_
    obtain ⟨r, hr⟩ := hx a
    exact ⟨r • e p ω' a, by rw [hs, he, hr]⟩

end Skein.QuantumTorus

namespace LaurentPolynomial

/-- The substitution `t ↦ -t`. -/
def negVariable : LaurentPolynomial ℤ →+* LaurentPolynomial ℤ :=
  eval₂ C (-((isUnit_T (1 : ℤ)).unit : (LaurentPolynomial ℤ)ˣ))

/-- The substitution `t ↦ t²`. -/
def squareVariable : LaurentPolynomial ℤ →+* LaurentPolynomial ℤ :=
  eval₂ C ((isUnit_T (1 : ℤ)).unit ^ 2)

/-- Negating the variable on a monomial. -/
theorem negVariable_C_mul_T (a m : ℤ) :
    negVariable (C a * T m) = C (a * (-1) ^ m.natAbs) * T m := by
  have hT : ((((isUnit_T (1 : ℤ)).unit : (LaurentPolynomial ℤ)ˣ) ^ m : (LaurentPolynomial ℤ)ˣ) :
      LaurentPolynomial ℤ) = T m := by
    induction m using Int.induction_on with
    | zero => simp
    | succ i ih => rw [zpow_add_one, Units.val_mul, ih, IsUnit.unit_spec, ← T_add]
    | pred i ih =>
      rw [zpow_sub_one, Units.val_mul, ih, Units.inv_eq_of_mul_eq_one_right (a := T (-1)), ← T_add]
      · rfl
      · rw [IsUnit.unit_spec, ← T_add]; simp
  rw [negVariable, eval₂_C_mul_T,
    neg_eq_neg_one_mul ((isUnit_T (1 : ℤ)).unit : (LaurentPolynomial ℤ)ˣ), mul_zpow,
    Units.val_mul, hT]
  rw [map_mul, mul_assoc]
  congr 2
  rcases Int.even_or_odd m with h | h
  · rw [h.neg_one_zpow, (Int.natAbs_even.2 h).neg_one_pow]; simp
  · obtain ⟨k, rfl⟩ := h
    rw [(odd_two_mul_add_one k).neg_one_zpow,
      (Int.natAbs_odd.2 (odd_two_mul_add_one k)).neg_one_pow]
    simp

/-- Squaring the variable on a monomial. -/
theorem squareVariable_C_mul_T (a m : ℤ) : squareVariable (C a * T m) = C a * T (2 * m) := by
  have hsq : ((isUnit_T (1 : ℤ)).unit ^ 2 : (LaurentPolynomial ℤ)ˣ) = (isUnit_T (2 : ℤ)).unit :=
    Units.ext (by simp)
  rw [squareVariable, eval₂_C_mul_T, hsq]
  congr 1
  induction m using Int.induction_on with
  | zero => simp
  | succ i ih => rw [zpow_add_one, Units.val_mul, ih, IsUnit.unit_spec, ← T_add]; ring_nf
  | pred i ih =>
    rw [zpow_sub_one, Units.val_mul, ih, Units.inv_eq_of_mul_eq_one_right (a := T (-2)), ← T_add]
    · ring_nf
    · rw [IsUnit.unit_spec, ← T_add]; simp

/-- The coefficients after squaring the variable. -/
theorem squareVariable_coeff (p : LaurentPolynomial ℤ) (m : ℤ) :
    (squareVariable p).coeff (2 * m) = p.coeff m := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | C_mul_T n a =>
    rw [squareVariable_C_mul_T, ← single_eq_C_mul_T, ← single_eq_C_mul_T]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> omega

/-- Squaring the variable is injective. -/
theorem squareVariable_injective : Function.Injective squareVariable := fun p q h =>
  LaurentPolynomial.ext fun m => by rw [← squareVariable_coeff, h, squareVariable_coeff]

/-- Negating the variable twice gives the polynomial back. -/
theorem negVariable_negVariable (p : LaurentPolynomial ℤ) :
    negVariable (negVariable p) = p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | C_mul_T n a =>
    rw [negVariable_C_mul_T, negVariable_C_mul_T, mul_assoc, ← mul_pow]
    simp

/-- A Laurent polynomial fixed by `t ↦ -t` is one in `t²`. -/
theorem mem_range_squareVariable {p : LaurentPolynomial ℤ} (h : negVariable p = p) :
    p ∈ squareVariable.range := by
  have hsum : ∀ p : LaurentPolynomial ℤ,
      ∃ r, p + negVariable p = squareVariable r + squareVariable r := by
    intro p
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨r, hr⟩ := hp
      obtain ⟨s, hs⟩ := hq
      exact ⟨r + s, by rw [map_add, map_add, add_add_add_comm, hr, hs]; abel⟩
    | C_mul_T n a =>
      rcases Int.even_or_odd n with ⟨k, rfl⟩ | hn
      · refine ⟨C a * T k, ?_⟩
        rw [negVariable_C_mul_T, squareVariable_C_mul_T, two_mul,
          (Int.natAbs_even.2 ⟨k, rfl⟩).neg_one_pow]
        simp
      · refine ⟨0, ?_⟩
        rw [negVariable_C_mul_T, (Int.natAbs_odd.2 hn).neg_one_pow]
        simp
  obtain ⟨r, hr⟩ := hsum p
  rw [h] at hr
  refine ⟨r, LaurentPolynomial.ext fun m => ?_⟩
  have := congrArg (fun z : LaurentPolynomial ℤ => z.coeff m) hr
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at this
  omega

end LaurentPolynomial

namespace Surface

variable {n : ℕ}

/-- The quiver of a triangle is twice its exchange matrix and one arrow for each arrow along a
side. -/
theorem triangleQuiver_eq_two_mul_triangleExchange (v w : SmallVertex n) :
    triangleQuiver v w = 2 * triangleExchange v w +
      ∑ k : Fin 3, ((if v.IsArrow k w ∧ (v.1 (k + 2) : ℕ) = 0 then (1 : ℤ) else 0) -
        if w.IsArrow k v ∧ (w.1 (k + 2) : ℕ) = 0 then 1 else 0) := by
  have h (v w : SmallVertex n) (k : Fin 3) : (if v.IsArrow k w then v.weight k else 0) =
      2 * (if v.IsArrow k w ∧ (v.1 (k + 2) : ℕ) ≠ 0 then 1 else 0) +
        if v.IsArrow k w ∧ (v.1 (k + 2) : ℕ) = 0 then 1 else 0 := by
    unfold SmallVertex.weight
    split_ifs <;> simp_all
  simp only [triangleQuiver, triangleExchange, h, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The small vertex with the coordinates of `v` in the order `c`, `c - 1`, `c - 2`. -/
def SmallVertex.flip (c : Fin 3) (v : SmallVertex n) : SmallVertex n :=
  ⟨fun j => v.1 (c - j), by
    have h : (v.1 0 : ℕ) + v.1 1 + v.1 2 = n := v.2
    match c with
    | 0 => change (v.1 0 : ℕ) + v.1 2 + v.1 1 = n; omega
    | 1 => change (v.1 1 : ℕ) + v.1 0 + v.1 2 = n; omega
    | 2 => change (v.1 2 : ℕ) + v.1 1 + v.1 0 = n; omega⟩

theorem SmallVertex.flip_flip (c : Fin 3) (v : SmallVertex n) : (v.flip c).flip c = v :=
  Subtype.ext (funext fun j => congrArg v.1 (sub_sub_cancel c j))

/-- An order of the coordinates that exchanges the ends of two sides. -/
theorem SmallVertex.flip_apply (k l : Fin 3) (v : SmallVertex n) :
    (v.flip (k + l + 1)).1 l = v.1 (k + 1) ∧ (v.flip (k + l + 1)).1 (l + 1) = v.1 k ∧
      (v.flip (k + l + 1)).1 (l + 2) = v.1 (k + 2) := by
  refine ⟨congrArg v.1 ?_, congrArg v.1 ?_, congrArg v.1 ?_⟩ <;> revert k l <;> decide

/-- An order of the coordinates that exchanges the ends of two sides turns the arrows round. -/
theorem SmallVertex.isArrow_flip (k l : Fin 3) (v w : SmallVertex n) :
    (v.flip (k + l + 1)).IsArrow l (w.flip (k + l + 1)) ↔ w.IsArrow k v := by
  simp only [IsArrow, flip_apply]
  constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨by omega, by omega, by omega⟩

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} (lam : IdealTriangulation S F E)

/-- The small vertices of two glued sides. -/
theorem smallVertex_flip {f f' : F} {k l : Fin 3} (hne : (f, k) ≠ (f', l))
    (h : lam.side f k = lam.side f' l) {v : SmallVertex n} (hv : (v.1 (k + 2) : ℕ) = 0) :
    lam.smallVertex f' (v.flip (k + l + 1)) = lam.smallVertex f v := by
  refine (Subtype.ext (lam.faceMap_eq_faceMap_iff.2 (Or.inr ⟨k, l, hne, h, ?_, ?_, ?_, ?_⟩))).symm
  all_goals simp [SmallVertex.point, SmallVertex.flip_apply, hv]

/-- Without boundary the form of the `n`-triangulation is twice the exchange form. -/
theorem nForm_eq_two_mul_exchangeForm [Fintype F] [ChartedSpace (EuclideanHalfSpace 2) S]
    (hb : (𝓡∂ 2).boundary S = ∅) (a b : lam.smallVertices n → ℤ) :
    lam.nForm n a b = 2 * lam.exchangeForm n a b := by
  let t : F × Fin 3 → ℤ := fun p => ∑ v : SmallVertex n, ∑ w : SmallVertex n,
    ((if v.IsArrow p.2 w ∧ (v.1 (p.2 + 2) : ℕ) = 0 then (1 : ℤ) else 0) -
        if w.IsArrow p.2 v ∧ (w.1 (p.2 + 2) : ℕ) = 0 then 1 else 0) *
      a (lam.smallVertex p.1 v) * b (lam.smallVertex p.1 w)
  have hsplit : lam.nForm n a b = 2 * lam.exchangeForm n a b + ∑ p, t p := by
    simp only [nForm, exchangeForm, AddMonoidHom.mk'_apply, Fintype.sum_prod_type, t,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [triangleQuiver_eq_two_mul_triangleExchange, add_mul, Finset.sum_add_distrib,
      Finset.sum_mul, mul_assoc]
    congr 1
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3)))]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_comm
  obtain ⟨g, hg, hgg⟩ := lam.exists_partner hb
  rw [hsplit, add_eq_left]
  refine Finset.sum_involution (fun p _ => g p) (fun p _ => ?_) (fun p _ _ => (hg p).1)
    (fun p _ => Finset.mem_univ _) fun p _ => hgg p
  let e : SmallVertex n ≃ SmallVertex n :=
    Function.Involutive.toPerm _ (SmallVertex.flip_flip (p.2 + (g p).2 + 1))
  have hs : t (g p) = ∑ v, ∑ w,
      ((if w.IsArrow p.2 v ∧ (w.1 (p.2 + 2) : ℕ) = 0 then (1 : ℤ) else 0) -
        if v.IsArrow p.2 w ∧ (v.1 (p.2 + 2) : ℕ) = 0 then 1 else 0) *
      a (lam.smallVertex p.1 v) * b (lam.smallVertex p.1 w) := by
    refine (Equiv.sum_comp e _).symm.trans (Finset.sum_congr rfl fun v _ =>
      (Equiv.sum_comp e _).symm.trans (Finset.sum_congr rfl fun w _ => ?_))
    have hc (v : SmallVertex n) : (e v).1 ((g p).2 + 2) = v.1 (p.2 + 2) :=
      (SmallVertex.flip_apply _ _ v).2.2
    have h₁ : (e v).IsArrow (g p).2 (e w) ↔ w.IsArrow p.2 v := SmallVertex.isArrow_flip _ _ v w
    have h₂ : (e w).IsArrow (g p).2 (e v) ↔ v.IsArrow p.2 w := SmallVertex.isArrow_flip _ _ w v
    simp only [hc, h₁, h₂]
    by_cases h : (v.1 (p.2 + 2) : ℕ) = 0 ∧ (w.1 (p.2 + 2) : ℕ) = 0
    · rw [show lam.smallVertex (g p).1 (e v) = _ from
          lam.smallVertex_flip (hg p).1.symm (hg p).2.symm h.1,
        show lam.smallVertex (g p).1 (e w) = _ from
          lam.smallVertex_flip (hg p).1.symm (hg p).2.symm h.2]
      simp [h.1, h.2]
    · have hv : w.IsArrow p.2 v → (v.1 (p.2 + 2) : ℕ) = w.1 (p.2 + 2) := fun h => h.2.2
      have hw : v.IsArrow p.2 w → (w.1 (p.2 + 2) : ℕ) = v.1 (p.2 + 2) := fun h => h.2.2
      grind
  rw [hs, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun w _ => by ring

end IdealTriangulation

end Surface
