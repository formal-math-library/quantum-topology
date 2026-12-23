import Canon.Lemmas.QHolonomic.Orthant.SkewSpecialize
import Canon.Lemmas.QHolonomic.Orthant.LemmaN
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Elimination with specialisation (Theorem T)

Let `N` be a module over the polynomial ring `𝒪 = K₀[X_l : l ∈ ι]` with commuting injective
`K₀`-linear maps `E i` such that `E i (c • x) = (scaleVar w i c) • E i x`, where `w` is not a root
of unity, and with an increasing family of finite-dimensional subspaces `Mf m` of dimension at
most `C * (m + 1) ^ card ι`, each carried into the next by the variables and by the `E i`.

`QHolonomic.Orthant.exists_polynomial_sum_smul_eq_zero` : for `x` in some `Mf d`, a set `G` of
variables and `i₀ ∉ G` there is a relation `∑ c_k • (E i₀) ^ k x = 0` with coefficients in `𝒪`
that does not vanish identically when `1` is substituted for the variables in `G`.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

open MvPolynomial Module

noncomputable section

namespace QHolonomic.Orthant

variable {K₀ : Type*} [Field K₀] {ι : Type*} [DecidableEq ι]
variable {N : Type*} [AddCommGroup N] [Module K₀ N] [Module (MvPolynomial ι K₀) N]

/-! ### Translation -/

/-- One translation step: if the annihilator of `y` lies in the kernel of the specialisation at
`a`, then the annihilator of `E j y`, `j ∈ G`, lies in the kernel of the specialisation at the
point `a` with the coordinate `j` multiplied by `w⁻¹`. -/
theorem mem_ker_of_smul_apply_eq_zero (w : K₀ˣ) (E : ι → N →ₗ[K₀] N)
    (hEinj : ∀ i, Function.Injective (E i)) (hEc : ∀ i j x, E i (E j x) = E j (E i x))
    (hEsmul : ∀ i (c : MvPolynomial ι K₀) x, E i (c • x) = scaleVar (w : K₀) i c • E i x)
    {G : Finset ι} {i₀ : ι} (hi₀ : i₀ ∉ G)
    [Module (SkewPoly (MvPolynomial ι K₀) (scaleVar (w : K₀) i₀).toRingHom) N]
    (hact : ∀ (p : SkewPoly (MvPolynomial ι K₀) (scaleVar (w : K₀) i₀).toRingHom) (u : N),
      p • u = SkewPoly.act (E i₀).toAddMonoidHom p.toPoly u)
    (a : ι → K₀) (y : N)
    (hy : ∀ p : SkewPoly (MvPolynomial ι K₀) (scaleVar (w : K₀) i₀).toRingHom, p • y = 0 →
      p ∈ RingHom.ker (skewSpecialize (w : K₀) hi₀ a))
    {j : ι} (hj : j ∈ G) (p : SkewPoly (MvPolynomial ι K₀) (scaleVar (w : K₀) i₀).toRingHom)
    (hp : p • E j y = 0) :
    p ∈ RingHom.ker (skewSpecialize (w : K₀) hi₀
      (Function.update a j (((w⁻¹ : K₀ˣ) : K₀) * a j))) := by
  -- the skew polynomial with the variable `j` of the coefficients scaled back
  set q : SkewPoly (MvPolynomial ι K₀) (scaleVar (w : K₀) i₀).toRingHom :=
    ⟨p.toPoly.map (scaleVar ((w⁻¹ : K₀ˣ) : K₀) j).toRingHom⟩ with hq
  have h1 : (E j).toAddMonoidHom (SkewPoly.act (E i₀).toAddMonoidHom q.toPoly y) =
      SkewPoly.act (E i₀).toAddMonoidHom (q.toPoly.map (scaleVar (w : K₀) j).toRingHom)
        ((E j).toAddMonoidHom y) :=
    SkewPoly.map_act (fun c u => hEsmul j c u) (fun u => hEc j i₀ u) q.toPoly y
  have h2 : q.toPoly.map (scaleVar (w : K₀) j).toRingHom = p.toPoly := by
    rw [hq, Polynomial.map_map]
    have h3 : (scaleVar (w : K₀) j).toRingHom.comp (scaleVar ((w⁻¹ : K₀ˣ) : K₀) j).toRingHom =
        RingHom.id (MvPolynomial ι K₀) :=
      RingHom.ext fun c => by
        change scaleVar (w : K₀) j (scaleVar ((w⁻¹ : K₀ˣ) : K₀) j c) = c
        rw [scaleVar_scaleVar_self, Units.mul_inv, scaleVar_one]
    rw [h3, Polynomial.map_id]
  rw [h2, ← hact, ← hact] at h1
  have h4 : q • y = 0 := by
    apply hEinj j
    rw [map_zero]
    exact h1.trans hp
  have h5 := (mem_ker_skewSpecialize_iff (w : K₀) hi₀ a q).1 (hy q h4)
  rw [mem_ker_skewSpecialize_iff]
  rw [hq, Polynomial.map_map] at h5
  have h6 : (specializeAt G a).toRingHom.comp (scaleVar ((w⁻¹ : K₀ˣ) : K₀) j).toRingHom =
      (specializeAt G (Function.update a j (((w⁻¹ : K₀ˣ) : K₀) * a j))).toRingHom :=
    RingHom.ext fun c => specializeAt_scaleVar_of_mem a _ hj c
  rw [← h6]
  exact h5

/-- Translation: if the annihilator of `x ∈ Mf d` lies in the kernel of the specialisation at
`1`, then for every vector of exponents `γ` there is an element of `Mf (d + ∑ j ∈ G, γ j)` whose
annihilator lies in the kernel of the specialisation at the point `w ^ (-γ)`. -/
theorem exists_mem_forall_smul_eq_zero_imp_mem_ker (w : K₀ˣ) (E : ι → N →ₗ[K₀] N)
    (hEinj : ∀ i, Function.Injective (E i)) (hEc : ∀ i j x, E i (E j x) = E j (E i x))
    (hEsmul : ∀ i (c : MvPolynomial ι K₀) x, E i (c • x) = scaleVar (w : K₀) i c • E i x)
    (Mf : ℕ → Submodule K₀ N) (hEM : ∀ i m x, x ∈ Mf m → E i x ∈ Mf (m + 1))
    {G : Finset ι} {i₀ : ι} (hi₀ : i₀ ∉ G)
    [Module (SkewPoly (MvPolynomial ι K₀) (scaleVar (w : K₀) i₀).toRingHom) N]
    (hact : ∀ (p : SkewPoly (MvPolynomial ι K₀) (scaleVar (w : K₀) i₀).toRingHom) (u : N),
      p • u = SkewPoly.act (E i₀).toAddMonoidHom p.toPoly u)
    (x : N) (d : ℕ) (hx : x ∈ Mf d)
    (hann : ∀ p : SkewPoly (MvPolynomial ι K₀) (scaleVar (w : K₀) i₀).toRingHom, p • x = 0 →
      p ∈ RingHom.ker (skewSpecialize (w : K₀) hi₀ fun _ => 1))
    (γ : ι → ℕ) :
    ∃ y ∈ Mf (d + ∑ j ∈ G, γ j),
      ∀ p : SkewPoly (MvPolynomial ι K₀) (scaleVar (w : K₀) i₀).toRingHom, p • y = 0 →
        p ∈ RingHom.ker (skewSpecialize (w : K₀) hi₀ fun l => ((w⁻¹ : K₀ˣ) : K₀) ^ γ l) := by
  obtain ⟨e, he⟩ : ∃ e, ∑ j ∈ G, γ j = e := ⟨_, rfl⟩
  induction e generalizing γ with
  | zero =>
    refine ⟨x, by rw [he, add_zero]; exact hx, fun p hp => ?_⟩
    have h1 := hann p hp
    rw [mem_ker_skewSpecialize_iff] at h1 ⊢
    have h2 : specializeAt G (fun l => ((w⁻¹ : K₀ˣ) : K₀) ^ γ l) =
        specializeAt G (fun _ => (1 : K₀)) := by
      refine specializeAt_congr fun l hl => ?_
      rw [(Finset.sum_eq_zero_iff.1 he) l hl, pow_zero]
    rw [h2]
    exact h1
  | succ e ih =>
    obtain ⟨j, hj, hγj⟩ : ∃ j ∈ G, γ j ≠ 0 := by
      by_contra hcon
      push Not at hcon
      rw [Finset.sum_eq_zero hcon] at he
      exact absurd he (Nat.succ_ne_zero e).symm
    have hsum : ∑ l ∈ G, Function.update γ j (γ j - 1) l = e := by
      rw [Finset.sum_update_of_mem hj]
      have h1 := Finset.add_sum_erase G γ hj
      rw [← Finset.sdiff_singleton_eq_erase] at h1
      omega
    obtain ⟨y', hy'M, hy'⟩ := ih (Function.update γ j (γ j - 1)) hsum
    refine ⟨E j y', ?_, fun p hp => ?_⟩
    · rw [he]
      have h1 := hEM j _ _ hy'M
      rwa [hsum] at h1
    · have h1 := mem_ker_of_smul_apply_eq_zero w E hEinj hEc hEsmul hi₀ hact _ y' hy' hj p hp
      have h2 : Function.update (fun l => ((w⁻¹ : K₀ˣ) : K₀) ^ Function.update γ j (γ j - 1) l) j
          (((w⁻¹ : K₀ˣ) : K₀) * ((w⁻¹ : K₀ˣ) : K₀) ^ Function.update γ j (γ j - 1) j) =
          fun l => ((w⁻¹ : K₀ˣ) : K₀) ^ γ l := by
        funext l
        by_cases hl : l = j
        · subst hl
          rw [Function.update_self, Function.update_self, ← pow_succ']
          congr 1
          omega
        · rw [Function.update_of_ne hl, Function.update_of_ne hl]
      rw [h2] at h1
      exact h1

/-! ### The filtration -/

section Filtration

variable [IsScalarTower K₀ (MvPolynomial ι K₀) N] (Mf : ℕ → Submodule K₀ N)

omit [DecidableEq ι] in
/-- The constants of the polynomial ring preserve the subspaces of the filtration. -/
theorem C_smul_mem (r : K₀) {e : ℕ} {u : N} (hu : u ∈ Mf e) :
    (C r : MvPolynomial ι K₀) • u ∈ Mf e := by
  have h : (C r : MvPolynomial ι K₀) • u = r • u := by
    rw [← algebraMap_eq, algebraMap_smul]
  rw [h]
  exact (Mf e).smul_mem r hu

omit [DecidableEq ι] in
/-- A variable minus a constant raises the filtration by one. -/
theorem X_sub_C_smul_mem (hmono : Monotone Mf)
    (hQM : ∀ i m x, x ∈ Mf m → (X i : MvPolynomial ι K₀) • x ∈ Mf (m + 1)) (i : ι) (r : K₀)
    (e : ℕ) (u : N) (hu : u ∈ Mf e) : (X i - C r : MvPolynomial ι K₀) • u ∈ Mf (e + 1) := by
  rw [sub_smul]
  exact (Mf (e + 1)).sub_mem (hQM i e u hu) (hmono (Nat.le_succ e) (C_smul_mem Mf r hu))

omit [DecidableEq ι] [IsScalarTower K₀ (MvPolynomial ι K₀) N] in
/-- A product of polynomials raises the filtration by the sum of what its factors raise it
by. -/
theorem prod_smul_mem {α : Type*} (S : Finset α) (f : α → MvPolynomial ι K₀) (n : α → ℕ)
    (hf : ∀ i ∈ S, ∀ (e : ℕ) (u : N), u ∈ Mf e → f i • u ∈ Mf (e + n i)) (e : ℕ) (u : N)
    (hu : u ∈ Mf e) : (∏ i ∈ S, f i) • u ∈ Mf (e + ∑ i ∈ S, n i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hu
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, mul_smul]
    have h1 := ih fun k hk => hf k (Finset.mem_insert_of_mem hk)
    have h2 := hf i (Finset.mem_insert_self i S) _ _ h1
    have h3 : e + ∑ i ∈ S, n i + n i = e + (n i + ∑ i ∈ S, n i) := by omega
    rwa [h3] at h2

/-- The iterates of a map raising the filtration by one. -/
theorem iterate_mem (ε : N → N) (hε : ∀ m x, x ∈ Mf m → ε x ∈ Mf (m + 1)) (k : ℕ) (e : ℕ)
    (u : N) (hu : u ∈ Mf e) : ε^[k] u ∈ Mf (e + k) := by
  induction k with
  | zero => exact hu
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact hε _ _ ih

end Filtration

/-! ### Lagrange polynomials in the variables of `G` -/

/-- The vector of exponents on `ι` of a pattern on `G`, zero outside `G`. -/
def patternExp (G : Finset ι) (m : ℕ) (γ : {l // l ∈ G} → Fin (m + 1)) : ι → ℕ :=
  fun l => if h : l ∈ G then (γ ⟨l, h⟩ : ℕ) else 0

/-- The exponent of a pattern at an element of `G`. -/
theorem patternExp_coe (G : Finset ι) (m : ℕ) (γ : {l // l ∈ G} → Fin (m + 1))
    (j : {l // l ∈ G}) : patternExp G m γ j = γ j := by
  unfold patternExp
  rw [dif_pos j.2]

/-- The exponents of a pattern add up to at most `card G * m`. -/
theorem sum_patternExp_le (G : Finset ι) (m : ℕ) (γ : {l // l ∈ G} → Fin (m + 1)) :
    ∑ j ∈ G, patternExp G m γ j ≤ G.card * m := by
  calc ∑ j ∈ G, patternExp G m γ j ≤ ∑ _j ∈ G, m := by
        refine Finset.sum_le_sum fun j hj => ?_
        unfold patternExp
        rw [dif_pos hj]
        exact Fin.is_le _
    _ = G.card * m := by rw [Finset.sum_const, smul_eq_mul]

/-- The product of the `X j - v ^ e` over `j ∈ G` and the exponents `e ≤ m` other than the
exponent of the pattern `γ` at `j`: the numerator of the Lagrange polynomial of the point
`v ^ γ` among the points `v ^ γ'`. -/
def lagrangeNum (v : K₀) (G : Finset ι) (m : ℕ) (γ : {l // l ∈ G} → Fin (m + 1)) :
    MvPolynomial ι K₀ :=
  ∏ j : {l // l ∈ G}, ∏ e ∈ (Finset.range (m + 1)).erase (γ j : ℕ), (X (j : ι) - C (v ^ e))

/-- The value of `lagrangeNum v G m γ` at the point `v ^ γ'`. -/
def lagrangeConst (v : K₀) (G : Finset ι) (m : ℕ) (γ γ' : {l // l ∈ G} → Fin (m + 1)) : K₀ :=
  ∏ j : {l // l ∈ G}, ∏ e ∈ (Finset.range (m + 1)).erase (γ j : ℕ), (v ^ (γ' j : ℕ) - v ^ e)

/-- The specialisation of `lagrangeNum v G m γ` at the point `v ^ γ'`. -/
theorem specializeAt_lagrangeNum (v : K₀) (G : Finset ι) (m : ℕ)
    (γ γ' : {l // l ∈ G} → Fin (m + 1)) :
    specializeAt G (fun l => v ^ patternExp G m γ' l) (lagrangeNum v G m γ) =
      C (lagrangeConst v G m γ γ') := by
  unfold lagrangeNum lagrangeConst
  rw [map_prod, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_prod, map_prod]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [map_sub, specializeAt_X_of_mem _ j.2, specializeAt_C, patternExp_coe, C_sub]

omit [DecidableEq ι] in
/-- The Lagrange numerator of a pattern vanishes at the points of the other patterns. -/
theorem lagrangeConst_eq_zero (v : K₀) (G : Finset ι) (m : ℕ)
    {γ γ' : {l // l ∈ G} → Fin (m + 1)} (h : γ ≠ γ') : lagrangeConst v G m γ γ' = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  unfold lagrangeConst
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  refine Finset.prod_eq_zero (i := (γ' j : ℕ)) ?_ (sub_self _)
  rw [Finset.mem_erase, Finset.mem_range]
  exact ⟨fun h' => hj (Fin.ext h'.symm), (γ' j).2⟩

omit [DecidableEq ι] in
/-- The Lagrange numerator of a pattern does not vanish at its own point, the powers of `v` being
distinct. -/
theorem lagrangeConst_self_ne_zero (v : K₀) (hv : ∀ a b : ℕ, v ^ a = v ^ b → a = b)
    (G : Finset ι) (m : ℕ) (γ : {l // l ∈ G} → Fin (m + 1)) : lagrangeConst v G m γ γ ≠ 0 := by
  unfold lagrangeConst
  refine Finset.prod_ne_zero_iff.2 fun j _ => Finset.prod_ne_zero_iff.2 fun e he => ?_
  rw [Finset.mem_erase] at he
  intro h
  exact he.1 (hv _ _ (sub_eq_zero.1 h)).symm

omit [DecidableEq ι] in
/-- The Lagrange numerators raise the filtration by `card G * m`. -/
theorem lagrangeNum_smul_mem [IsScalarTower K₀ (MvPolynomial ι K₀) N] (Mf : ℕ → Submodule K₀ N)
    (hmono : Monotone Mf)
    (hQM : ∀ i m x, x ∈ Mf m → (X i : MvPolynomial ι K₀) • x ∈ Mf (m + 1)) (v : K₀)
    (G : Finset ι) (m : ℕ) (γ : {l // l ∈ G} → Fin (m + 1)) (e : ℕ) (u : N) (hu : u ∈ Mf e) :
    lagrangeNum v G m γ • u ∈ Mf (e + G.card * m) := by
  have h1 := prod_smul_mem Mf (Finset.univ : Finset {l // l ∈ G})
    (fun j => ∏ e ∈ (Finset.range (m + 1)).erase (γ j : ℕ),
      (X (j : ι) - C (v ^ e) : MvPolynomial ι K₀)) (fun _ => m) (fun j _ e u hu => ?_) e u hu
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul] at h1
    exact h1
  · have h2 := prod_smul_mem Mf ((Finset.range (m + 1)).erase (γ j : ℕ))
      (fun e => (X (j : ι) - C (v ^ e) : MvPolynomial ι K₀)) (fun _ => 1)
      (fun e' _ e u hu => X_sub_C_smul_mem Mf hmono hQM _ _ e u hu) e u hu
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_range.2 (γ j).2),
      Finset.card_range, smul_eq_mul, mul_one, Nat.add_sub_cancel] at h2
    exact h2

/-- The monomial `∏ X l ^ β l` in the variables outside `G`. -/
def offMonomial [Fintype ι] (G : Finset ι) (m : ℕ) (β : {l // l ∉ G} → Fin (m + 1)) :
    MvPolynomial ι K₀ :=
  ∏ l : {l // l ∉ G}, X (l : ι) ^ (β l : ℕ)

/-- The specialisation of a monomial in the variables outside `G`. -/
theorem specializeAt_offMonomial [Fintype ι] (G : Finset ι) (a : ι → K₀) (m : ℕ)
    (β : {l // l ∉ G} → Fin (m + 1)) :
    specializeAt G a (offMonomial G m β) =
      monomial (Finsupp.equivFunOnFinite.symm fun l => (β l : ℕ)) 1 := by
  unfold offMonomial
  rw [map_prod, monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [map_pow, specializeAt_X_of_notMem a l.2]
  rfl

/-- The monomials in the variables outside `G` raise the filtration by at most `card ι * m`. -/
theorem offMonomial_smul_mem [Fintype ι] [IsScalarTower K₀ (MvPolynomial ι K₀) N]
    (Mf : ℕ → Submodule K₀ N) (hmono : Monotone Mf)
    (hQM : ∀ i m x, x ∈ Mf m → (X i : MvPolynomial ι K₀) • x ∈ Mf (m + 1))
    (G : Finset ι) (m : ℕ) (β : {l // l ∉ G} → Fin (m + 1)) (e : ℕ) (u : N) (hu : u ∈ Mf e) :
    offMonomial (K₀ := K₀) G m β • u ∈ Mf (e + Fintype.card ι * m) := by
  have h1 := prod_smul_mem Mf (Finset.univ : Finset {l // l ∉ G})
    (fun l => (X (l : ι) : MvPolynomial ι K₀) ^ (β l : ℕ)) (fun l => (β l : ℕ))
    (fun l _ e u hu => ?_) e u hu
  · refine hmono (Nat.add_le_add_left ?_ e) h1
    calc ∑ l : {l // l ∉ G}, (β l : ℕ) ≤ ∑ _l : {l // l ∉ G}, m :=
          Finset.sum_le_sum fun l _ => Fin.is_le _
      _ = Fintype.card {l // l ∉ G} * m := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ Fintype.card ι * m := Nat.mul_le_mul_right m (Fintype.card_subtype_le _)
  · have h2 := prod_smul_mem Mf (Finset.range (β l : ℕ))
      (fun _ => (X (l : ι) : MvPolynomial ι K₀)) (fun _ => 1)
      (fun _ _ e u hu => hQM _ e u hu) e u hu
    rw [Finset.prod_const, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h2
    exact h2

/-! ### Linear independence -/

/-- The powers of the inverse of a unit that is not a root of unity are distinct. -/
theorem eq_of_inv_pow_eq_inv_pow (w : K₀ˣ) (hw : ∀ n : ℤ, n ≠ 0 → w ^ n ≠ 1) (a b : ℕ)
    (h : ((w⁻¹ : K₀ˣ) : K₀) ^ a = ((w⁻¹ : K₀ˣ) : K₀) ^ b) : a = b := by
  by_contra hne
  have h1 : ((w⁻¹ ^ a : K₀ˣ) : K₀) = ((w⁻¹ ^ b : K₀ˣ) : K₀) := by
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    exact h
  have h2 : w ^ a = w ^ b := by
    have h3 := Units.ext h1
    rwa [inv_pow, inv_pow, inv_inj] at h3
  refine hw ((a : ℤ) - b) (sub_ne_zero.2 (by exact_mod_cast hne)) ?_
  rw [zpow_sub, zpow_natCast, zpow_natCast, h2, mul_inv_cancel]

/-- Linear independence of the vectors `ℓ_γ • X ^ β • ε ^ k (y γ)`, where `ℓ_γ` are the Lagrange
numerators in the variables of `G`, `X ^ β` the monomials of degrees at most `m` in the other
variables and `k ≤ m`, when each `y γ` lies in a submodule `U` over the skew polynomial ring and
every skew polynomial carrying `y γ` into `∑ (X l - w ^ (-γ l)) U` has all its coefficients zero
at the point `w ^ (-γ)`. -/
theorem linearIndependent_lagrangeNum_smul [Fintype ι] [IsScalarTower K₀ (MvPolynomial ι K₀) N]
    (w : K₀ˣ) (hw : ∀ n : ℤ, n ≠ 0 → w ^ n ≠ 1) {G : Finset ι} {i₀ : ι} (hi₀ : i₀ ∉ G)
    (ε : N →+ N) [Module (SkewPoly (MvPolynomial ι K₀) (scaleVar (w : K₀) i₀).toRingHom) N]
    (hact : ∀ (p : SkewPoly (MvPolynomial ι K₀) (scaleVar (w : K₀) i₀).toRingHom) (u : N),
      p • u = SkewPoly.act ε p.toPoly u)
    (m : ℕ) (U : Submodule (SkewPoly (MvPolynomial ι K₀) (scaleVar (w : K₀) i₀).toRingHom) N)
    (y : ({l // l ∈ G} → Fin (m + 1)) → N) (hyU : ∀ γ, y γ ∈ U)
    (hy : ∀ γ, ∀ p : SkewPoly (MvPolynomial ι K₀) (scaleVar (w : K₀) i₀).toRingHom,
      p • y γ ∈ Submodule.span (SkewPoly (MvPolynomial ι K₀) (scaleVar (w : K₀) i₀).toRingHom)
        {z | ∃ l ∈ G, ∃ u ∈ U, z = SkewPoly.C (scaleVar (w : K₀) i₀).toRingHom
          (X l - C (((w⁻¹ : K₀ˣ) : K₀) ^ patternExp G m γ l)) • u} →
      p ∈ RingHom.ker (skewSpecialize (w : K₀) hi₀
        fun l => ((w⁻¹ : K₀ˣ) : K₀) ^ patternExp G m γ l)) :
    LinearIndependent K₀ fun i : ({l // l ∈ G} → Fin (m + 1)) ×
        ({l // l ∉ G} → Fin (m + 1)) × Fin (m + 1) =>
      lagrangeNum ((w⁻¹ : K₀ˣ) : K₀) G m i.1 • offMonomial (K₀ := K₀) G m i.2.1 •
        ε^[(i.2.2 : ℕ)] (y i.1) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro lam hlam
  rintro ⟨γ', β', k'⟩
  set v : K₀ := ((w⁻¹ : K₀ˣ) : K₀) with hv
  set a' : ι → K₀ := fun l => v ^ patternExp G m γ' l with ha'
  set tU := Submodule.span (SkewPoly (MvPolynomial ι K₀) (scaleVar (w : K₀) i₀).toRingHom)
    {z | ∃ l ∈ G, ∃ u ∈ U, z = SkewPoly.C (scaleVar (w : K₀) i₀).toRingHom
      (X l - C (a' l)) • u} with htU
  have hC : ∀ (c : MvPolynomial ι K₀) (u : N),
      SkewPoly.C (scaleVar (w : K₀) i₀).toRingHom c • u = c • u := SkewPoly.C_smul_of_act hact
  have hX : ∀ (k : ℕ) (u : N),
      SkewPoly.X (scaleVar (w : K₀) i₀).toRingHom ^ k • u = ε^[k] u :=
    SkewPoly.X_pow_smul_of_act hact
  have hUc : ∀ (c : MvPolynomial ι K₀) (u : N), u ∈ U → c • u ∈ U := fun c u hu => by
    rw [← hC]
    exact U.smul_mem _ hu
  have hUε : ∀ (k : ℕ) (u : N), u ∈ U → ε^[k] u ∈ U := fun k u hu => by
    rw [← hX]
    exact U.smul_mem _ hu
  -- polynomials vanishing at the point carry `U` into `tU`
  have hF2' : ∀ c ∈ Ideal.span ((fun l => (X l - C (a' l) : MvPolynomial ι K₀)) '' (G : Set ι)),
      ∀ u ∈ U, c • u ∈ tU := by
    intro c hmem u hu
    induction hmem using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨l, hl, rfl⟩ := hc
      exact Submodule.subset_span ⟨l, hl, u, hu, (hC _ _).symm⟩
    | zero =>
      rw [zero_smul]
      exact tU.zero_mem
    | add c c' _ _ h h' =>
      rw [add_smul]
      exact tU.add_mem h h'
    | smul r c _ h =>
      rw [smul_eq_mul, mul_smul, ← hC]
      exact tU.smul_mem _ h
  have hF2 : ∀ c : MvPolynomial ι K₀, specializeAt G a' c = 0 → ∀ u ∈ U, c • u ∈ tU :=
    fun c hc => hF2' c (mem_span_of_specializeAt_eq_zero a' c hc)
  -- the vectors without the Lagrange numerators
  set uvec : ({l // l ∈ G} → Fin (m + 1)) × ({l // l ∉ G} → Fin (m + 1)) × Fin (m + 1) → N :=
    fun i => offMonomial (K₀ := K₀) G m i.2.1 • ε^[(i.2.2 : ℕ)] (y i.1) with huvec
  have huU : ∀ i, uvec i ∈ U := fun i => hUc _ _ (hUε _ _ (hyU _))
  -- the combination with the values of the Lagrange numerators lies in `tU`
  have hz : ∑ i, (C (lam i) * C (lagrangeConst v G m i.1 γ') : MvPolynomial ι K₀) • uvec i ∈ tU := by
    have h1 : ∑ i, (C (lam i) * C (lagrangeConst v G m i.1 γ') : MvPolynomial ι K₀) • uvec i =
        -∑ i, (C (lam i) * (lagrangeNum v G m i.1 - C (lagrangeConst v G m i.1 γ')) :
          MvPolynomial ι K₀) • uvec i := by
      rw [eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib, ← hlam]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← add_smul, mul_sub, add_sub_cancel, mul_smul, ← algebraMap_eq, algebraMap_smul]
    rw [h1]
    refine tU.neg_mem (tU.sum_mem fun i _ => hF2 _ ?_ _ (huU i))
    rw [map_mul, map_sub, specializeAt_lagrangeNum, specializeAt_C, specializeAt_C, sub_self,
      mul_zero]
  -- only the pattern `γ'` contributes
  set κ : K₀ := lagrangeConst v G m γ' γ' with hκ
  have hκ0 : κ ≠ 0 :=
    lagrangeConst_self_ne_zero v (eq_of_inv_pow_eq_inv_pow w hw) G m γ'
  set q : SkewPoly (MvPolynomial ι K₀) (scaleVar (w : K₀) i₀).toRingHom :=
    ∑ k : Fin (m + 1), SkewPoly.C (scaleVar (w : K₀) i₀).toRingHom
      (∑ β : {l // l ∉ G} → Fin (m + 1), C (lam (γ', β, k) * κ) * offMonomial G m β) *
        SkewPoly.X (scaleVar (w : K₀) i₀).toRingHom ^ (k : ℕ) with hq
  have hqy : q • y γ' = ∑ i, (C (lam i) * C (lagrangeConst v G m i.1 γ') : MvPolynomial ι K₀) • uvec i := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single γ']
    · rw [Fintype.sum_prod_type, Finset.sum_comm, hq, Finset.sum_smul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_smul, hC, hX, Finset.sum_smul]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [mul_smul, C_mul, mul_smul]
    · intro γ _ hγ
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [lagrangeConst_eq_zero v G m hγ, C_0, mul_zero, zero_smul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hqker := hy γ' q (by rw [hqy]; exact hz)
  rw [mem_ker_skewSpecialize_iff] at hqker
  -- the coefficient of degree `k'`
  have hcoeff : specializeAt G a'
      (∑ β : {l // l ∉ G} → Fin (m + 1), C (lam (γ', β, k') * κ) * offMonomial G m β) = 0 := by
    have h1 := congrArg (fun f => f.coeff (k' : ℕ)) hqker
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at h1
    have h2 : q.toPoly.coeff (k' : ℕ) =
        ∑ β : {l // l ∉ G} → Fin (m + 1), C (lam (γ', β, k') * κ) * offMonomial G m β := by
      rw [hq, SkewPoly.toPoly_sum, Polynomial.finsetSum_coeff, Finset.sum_eq_single k']
      · rw [SkewPoly.toPoly_C_mul_X_pow, Polynomial.coeff_monomial, if_pos rfl]
      · intro k _ hk
        rw [SkewPoly.toPoly_C_mul_X_pow, Polynomial.coeff_monomial,
          if_neg fun h => hk (Fin.ext h)]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [h2] at h1
    exact h1
  rw [map_sum] at hcoeff
  have h3 : ∀ β : {l // l ∉ G} → Fin (m + 1),
      specializeAt G a' (C (lam (γ', β, k') * κ) * offMonomial G m β) =
        monomial (Finsupp.equivFunOnFinite.symm fun l => (β l : ℕ)) (lam (γ', β, k') * κ) := by
    intro β
    rw [map_mul, specializeAt_C, specializeAt_offMonomial, C_mul_monomial, mul_one]
  rw [Finset.sum_congr rfl fun β _ => h3 β] at hcoeff
  have h4 := congrArg (coeff (Finsupp.equivFunOnFinite.symm fun l => (β' l : ℕ))) hcoeff
  rw [coeff_sum, coeff_zero, Finset.sum_eq_single β'] at h4
  · rw [coeff_monomial, if_pos rfl] at h4
    exact (mul_eq_zero.1 h4).resolve_right hκ0
  · intro β _ hβ
    rw [coeff_monomial, if_neg]
    intro h
    apply hβ
    have h5 := Finsupp.equivFunOnFinite.symm.injective h
    funext l
    exact Fin.ext (congrFun h5 l)
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ### The Nakayama step for the kernel of a specialisation -/

omit [Module K₀ N] [Module (MvPolynomial ι K₀) N] in
/-- Lemma N for the kernel of the specialisation at `a`: if the annihilator of some `x` in the
finite set `s` lies in the kernel, then some `y ∈ s` is carried into `∑ (X l - a l) U`, `U` the
submodule generated by `s`, only by skew polynomials of the kernel. -/
theorem exists_mem_forall_smul_mem_span_imp_mem_ker [Finite ι] (w : K₀ˣ) {G : Finset ι} {i₀ : ι}
    (hi₀ : i₀ ∉ G) [Module (SkewPoly (MvPolynomial ι K₀) (scaleVar (w : K₀) i₀).toRingHom) N]
    (a : ι → K₀) (s : Finset N) (x : N) (hx : x ∈ s)
    (hann : ∀ p : SkewPoly (MvPolynomial ι K₀) (scaleVar (w : K₀) i₀).toRingHom, p • x = 0 →
      p ∈ RingHom.ker (skewSpecialize (w : K₀) hi₀ a)) :
    ∃ y ∈ s, ∀ p : SkewPoly (MvPolynomial ι K₀) (scaleVar (w : K₀) i₀).toRingHom,
      p • y ∈ Submodule.span (SkewPoly (MvPolynomial ι K₀) (scaleVar (w : K₀) i₀).toRingHom)
        {z | ∃ l ∈ G, ∃ u ∈ Submodule.span
          (SkewPoly (MvPolynomial ι K₀) (scaleVar (w : K₀) i₀).toRingHom) (s : Set N),
          z = SkewPoly.C (scaleVar (w : K₀) i₀).toRingHom (X l - C (a l)) • u} →
      p ∈ RingHom.ker (skewSpecialize (w : K₀) hi₀ a) := by
  classical
  have hnoeth : IsNoetherianRing
      (SkewPoly (MvPolynomial ι K₀) (scaleVar (w : K₀) i₀).toRingHom) :=
    SkewPoly.isNoetherianRing (scaleVar_bijective w i₀)
  have hcentral : ∀ c ∈ G.image fun l => SkewPoly.C (scaleVar (w : K₀) i₀).toRingHom
      (X l - C (a l)), ∀ p : SkewPoly (MvPolynomial ι K₀) (scaleVar (w : K₀) i₀).toRingHom,
      c * p = p * c := by
    intro c hc p
    rw [Finset.mem_image] at hc
    obtain ⟨l, hl, rfl⟩ := hc
    exact C_X_sub_C_mul_comm (w : K₀) hi₀ a hl p
  have hspan : Ideal.span ((G.image fun l => SkewPoly.C (scaleVar (w : K₀) i₀).toRingHom
      (X l - C (a l)) : Finset _) : Set _) = RingHom.ker (skewSpecialize (w : K₀) hi₀ a) := by
    rw [Finset.coe_image]
    exact span_image_eq_ker (w : K₀) hi₀ a
  obtain ⟨y, hys, hy⟩ := exists_mem_forall_smul_mem_imp
    (RingHom.ker (skewSpecialize (w : K₀) hi₀ a))
    (fun p q h => mem_ker_or_mem_ker_of_mul_mem_ker w hi₀ a p q h)
    (fun p q hq => exists_mul_sub_mul_mem_ker w hi₀ a p q hq)
    (G.image fun l => SkewPoly.C (scaleVar (w : K₀) i₀).toRingHom (X l - C (a l)))
    hcentral hspan s (isNoetherian_span_of_finite _ s.finite_toSet) x hx hann
  refine ⟨y, hys, fun p hp => hy p (Submodule.span_mono ?_ hp)⟩
  rintro z ⟨l, hl, u, hu, rfl⟩
  exact ⟨_, Finset.mem_image_of_mem _ hl, u, hu, rfl⟩

/-! ### The theorem -/

/-- Elimination with specialisation.  In a module `N` over the polynomial ring with commuting
injective operators `E i` that scale the variables by a unit `w`, not a root of unity, and with a
filtration of growth `(m + 1) ^ card ι`, every `x` of the filtration satisfies, for a set `G` of
variables and `i₀ ∉ G`, a relation `∑ c_k • (E i₀) ^ k x = 0` whose coefficients do not all
vanish when `1` is substituted for the variables in `G`. -/
theorem exists_polynomial_sum_smul_eq_zero [Fintype ι] [IsScalarTower K₀ (MvPolynomial ι K₀) N]
    (w : K₀ˣ) (hw : ∀ n : ℤ, n ≠ 0 → w ^ n ≠ 1)
    (E : ι → N →ₗ[K₀] N) (hEinj : ∀ i, Function.Injective (E i))
    (hEc : ∀ i j x, E i (E j x) = E j (E i x))
    (hEsmul : ∀ i (c : MvPolynomial ι K₀) x, E i (c • x) = scaleVar (w : K₀) i c • E i x)
    (Mf : ℕ → Submodule K₀ N) (hmono : Monotone Mf) (hfin : ∀ m, FiniteDimensional K₀ (Mf m))
    (hQM : ∀ i m x, x ∈ Mf m → (MvPolynomial.X i : MvPolynomial ι K₀) • x ∈ Mf (m + 1))
    (hEM : ∀ i m x, x ∈ Mf m → E i x ∈ Mf (m + 1))
    (C : ℕ) (hC : ∀ m, finrank K₀ (Mf m) ≤ C * (m + 1) ^ Fintype.card ι)
    (G : Finset ι) (i₀ : ι) (hi₀ : i₀ ∉ G) (x : N) (d : ℕ) (hx : x ∈ Mf d) :
    ∃ p : Polynomial (MvPolynomial ι K₀),
      (p.sum fun k c => c • (E i₀ ^ k) x) = 0 ∧
      p.map (specializeOff (K₀ := K₀) G).toRingHom ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  -- the module over the skew polynomial ring
  have hε : ∀ (c : MvPolynomial ι K₀) (u : N), (E i₀).toAddMonoidHom (c • u) =
      (scaleVar (w : K₀) i₀).toRingHom c • (E i₀).toAddMonoidHom u := fun c u => hEsmul i₀ c u
  let modT : Module (SkewPoly (MvPolynomial ι K₀) (scaleVar (w : K₀) i₀).toRingHom) N :=
    SkewPoly.moduleOfSemilinear (E i₀).toAddMonoidHom hε
  have hact : ∀ (p : SkewPoly (MvPolynomial ι K₀) (scaleVar (w : K₀) i₀).toRingHom) (u : N),
      p • u = SkewPoly.act (E i₀).toAddMonoidHom p.toPoly u := fun _ _ => rfl
  have hann : ∀ p : SkewPoly (MvPolynomial ι K₀) (scaleVar (w : K₀) i₀).toRingHom, p • x = 0 →
      p ∈ RingHom.ker (skewSpecialize (w : K₀) hi₀ fun _ => 1) := by
    intro p hp
    rw [mem_ker_skewSpecialize_iff, specializeAt_one]
    refine hcon p.toPoly ?_
    have h : (p.toPoly.sum fun k c => c • (E i₀ ^ k) x) =
        SkewPoly.act (E i₀).toAddMonoidHom p.toPoly x := by
      unfold SkewPoly.act
      refine congrArg (Polynomial.sum p.toPoly) ?_
      funext k c
      rw [Module.End.pow_apply]
      rfl
    rw [h, ← hact]
    exact hp
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = C * (d + 3 * Fintype.card ι + 1) ^ Fintype.card ι := ⟨_, rfl⟩
  -- the translates of `x`
  choose xs hxsM hxs using exists_mem_forall_smul_eq_zero_imp_mem_ker w E hEinj hEc hEsmul Mf hEM
    hi₀ hact x d hx hann
  obtain ⟨s, hs⟩ : ∃ s : Finset N, s =
      Finset.univ.image fun γ : {l // l ∈ G} → Fin (m + 1) => xs (patternExp G m γ) := ⟨_, rfl⟩
  have hsM : ∀ z ∈ s, z ∈ Mf (d + Fintype.card ι * m) := by
    intro z hz
    rw [hs, Finset.mem_image] at hz
    obtain ⟨γ, -, rfl⟩ := hz
    refine hmono ?_ (hxsM (patternExp G m γ))
    exact Nat.add_le_add_left ((sum_patternExp_le G m γ).trans
      (Nat.mul_le_mul_right m (Finset.card_le_univ G))) d
  -- Lemma N for each pattern
  have hN : ∀ γ : {l // l ∈ G} → Fin (m + 1), ∃ y ∈ s,
      ∀ p : SkewPoly (MvPolynomial ι K₀) (scaleVar (w : K₀) i₀).toRingHom,
        p • y ∈ Submodule.span (SkewPoly (MvPolynomial ι K₀) (scaleVar (w : K₀) i₀).toRingHom)
          {z | ∃ l ∈ G, ∃ u ∈ Submodule.span
            (SkewPoly (MvPolynomial ι K₀) (scaleVar (w : K₀) i₀).toRingHom) (s : Set N),
            z = SkewPoly.C (scaleVar (w : K₀) i₀).toRingHom
              (X l - MvPolynomial.C (((w⁻¹ : K₀ˣ) : K₀) ^ patternExp G m γ l)) • u} →
        p ∈ RingHom.ker (skewSpecialize (w : K₀) hi₀
          fun l => ((w⁻¹ : K₀ˣ) : K₀) ^ patternExp G m γ l) := by
    intro γ
    refine exists_mem_forall_smul_mem_span_imp_mem_ker w hi₀ _ s (xs (patternExp G m γ)) ?_
      (hxs (patternExp G m γ))
    rw [hs]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ γ)
  choose y hys hy using hN
  have hli := linearIndependent_lagrangeNum_smul w hw hi₀ (E i₀).toAddMonoidHom hact m
    (Submodule.span (SkewPoly (MvPolynomial ι K₀) (scaleVar (w : K₀) i₀).toRingHom) (s : Set N))
    y (fun γ => Submodule.subset_span (hys γ)) hy
  -- the vectors lie in one subspace of the filtration
  have hmem : ∀ i : ({l // l ∈ G} → Fin (m + 1)) × ({l // l ∉ G} → Fin (m + 1)) × Fin (m + 1),
      lagrangeNum ((w⁻¹ : K₀ˣ) : K₀) G m i.1 • offMonomial (K₀ := K₀) G m i.2.1 •
        (E i₀).toAddMonoidHom^[(i.2.2 : ℕ)] (y i.1) ∈
          Mf (d + (3 * Fintype.card ι + 1) * m) := by
    intro i
    have h1 := hsM _ (hys i.1)
    have h2 := iterate_mem Mf (E i₀).toAddMonoidHom (fun m x hx => hEM i₀ m x hx) (i.2.2 : ℕ)
      _ _ h1
    have h3 := offMonomial_smul_mem Mf hmono hQM G m i.2.1 _ _ h2
    have h4 := lagrangeNum_smul_mem Mf hmono hQM ((w⁻¹ : K₀ˣ) : K₀) G m i.1 _ _ h3
    refine hmono ?_ h4
    have hk : (i.2.2 : ℕ) ≤ m := Fin.is_le _
    have hG : G.card * m ≤ Fintype.card ι * m :=
      Nat.mul_le_mul_right m (Finset.card_le_univ G)
    have h5 : (3 * Fintype.card ι + 1) * m =
        Fintype.card ι * m + m + Fintype.card ι * m + Fintype.card ι * m := by ring
    omega
  -- the count
  have hcard : Fintype.card (({l // l ∈ G} → Fin (m + 1)) × ({l // l ∉ G} → Fin (m + 1)) ×
      Fin (m + 1)) = (m + 1) ^ (Fintype.card ι + 1) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_coe, Fintype.card_subtype_compl, Fintype.card_coe,
      ← pow_succ, ← pow_add]
    congr 1
    have := Finset.card_le_univ G
    omega
  have h1 := finrank_span_eq_card hli
  have h2 : Submodule.span K₀ (Set.range fun i : ({l // l ∈ G} → Fin (m + 1)) ×
      ({l // l ∉ G} → Fin (m + 1)) × Fin (m + 1) =>
      lagrangeNum ((w⁻¹ : K₀ˣ) : K₀) G m i.1 • offMonomial (K₀ := K₀) G m i.2.1 •
        (E i₀).toAddMonoidHom^[(i.2.2 : ℕ)] (y i.1)) ≤
          Mf (d + (3 * Fintype.card ι + 1) * m) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    exact hmem i
  have := hfin (d + (3 * Fintype.card ι + 1) * m)
  have h3 := Submodule.finrank_mono h2
  have h4 := hC (d + (3 * Fintype.card ι + 1) * m)
  have h5 : (d + (3 * Fintype.card ι + 1) * m + 1) ^ Fintype.card ι ≤
      ((d + 3 * Fintype.card ι + 1) * (m + 1)) ^ Fintype.card ι :=
    Nat.pow_le_pow_left (by nlinarith) _
  have h6 : (m + 1) ^ (Fintype.card ι + 1) ≤ m * (m + 1) ^ Fintype.card ι := by
    calc (m + 1) ^ (Fintype.card ι + 1)
        ≤ C * (d + (3 * Fintype.card ι + 1) * m + 1) ^ Fintype.card ι := by
          rw [← hcard, ← h1]
          exact h3.trans h4
      _ ≤ C * ((d + 3 * Fintype.card ι + 1) * (m + 1)) ^ Fintype.card ι :=
          Nat.mul_le_mul_left C h5
      _ = m * (m + 1) ^ Fintype.card ι := by rw [mul_pow, hm, mul_assoc]
  rw [pow_succ] at h6
  have h7 : 0 < (m + 1) ^ Fintype.card ι := pow_pos (Nat.succ_pos m) _
  nlinarith

end QHolonomic.Orthant

end
