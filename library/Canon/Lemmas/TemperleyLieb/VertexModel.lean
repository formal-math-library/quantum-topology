import Canon.Lemmas.TemperleyLieb.Models
import Canon.Skein.Braid.Representation
import Mathlib.Algebra.Module.Pi
import Mathlib.Logic.Equiv.Basic

/-!
# The vertex model of the Temperley–Lieb algebra and its standard modules

Functions of spin states `ℕ → Bool` carry, for `u * v = 1`, operators `T i` which act on the two
spins at `i`, `i + 1` by the matrix `[[u, 1], [1, v]]` in the basis (up down, down up) and kill
equal spins.  They satisfy the Temperley–Lieb relations with loop value `u + v`.  Functions
supported on the states with `k` ups among the first `n` spins form an invariant subspace on
which `f_{k+1}` vanishes and `f_k` does not, so the class of the identity in the standard module
`V^n_{n-2k}` is not zero (`TemperleyLieb.VertexModel.mk_one_ne_zero`).

Over any ring and for any loop value, `e_{2j+1}` multiplies that class by the loop value for
`j < k` and kills it for `j = k`, the diagram then having a turn at the bottom
(`TemperleyLieb.e_smul_mk_one_of_lt`, `TemperleyLieb.e_smul_mk_one_eq_zero`).
-/

noncomputable section

namespace TemperleyLieb

variable {R : Type*} [CommRing R]

/-- The generators at the pairs `2j, 2j + 1` commute. -/
theorem commute_e_even (δ : R) (n : ℕ) {a b : Fin (n - 1)} {i j : ℕ} (ha : (a : ℕ) = 2 * i)
    (hb : (b : ℕ) = 2 * j) : Commute (e R δ n a) (e R δ n b) := by
  rcases lt_trichotomy i j with h | h | h
  · exact e_comm δ n (by omega)
  · rw [show a = b from Fin.ext (by omega)]
  · exact (e_comm δ n (by omega)).symm

/-- `f_{k+1} = f_k e_{2k+1}`. -/
theorem cupCap_succ (δ : R) (n : ℕ) {k : ℕ} (h : 2 * (k + 1) ≤ n) :
    cupCap R δ n (k + 1) = cupCap R δ n k * e R δ n ⟨2 * k, by omega⟩ := by
  rw [cupCap, cupCap, dif_pos h, dif_pos (by omega), List.ofFn_succ', List.prod_concat]
  rfl

/-- The generators at even pairs commute with `f_k`. -/
theorem commute_e_cupCap (δ : R) (n k : ℕ) {a : Fin (n - 1)} {i : ℕ} (ha : (a : ℕ) = 2 * i) :
    Commute (e R δ n a) (cupCap R δ n k) := by
  unfold cupCap
  split_ifs with h
  · refine Commute.list_prod_right _ _ fun x hx => ?_
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
    exact commute_e_even δ n ha rfl
  · exact Commute.zero_right _

/-- `e_{2j+1}`, `j < k`, multiplies the class of the identity in `V^n_{n-2k}` by the loop value. -/
theorem e_smul_mk_one_of_lt (δ : R) {n k j : ℕ} (hj : j < k) (hk : 2 * k ≤ n) :
    e R δ n ⟨2 * j, by omega⟩ • (Submodule.Quotient.mk 1 : StandardModule R δ n k) =
      δ • (Submodule.Quotient.mk 1 : StandardModule R δ n k) := by
  have h : e R δ n ⟨2 * j, by omega⟩ * cupCap R δ n k = δ • cupCap R δ n k := by
    induction k with
    | zero => omega
    | succ k ih =>
      rw [cupCap_succ δ n hk]
      by_cases hjk : j = k
      · subst hjk
        rw [← mul_assoc, (commute_e_cupCap δ n j rfl).eq, mul_assoc, Model.e_mul_self,
          mul_smul_comm]
      · rw [← mul_assoc, ih (by omega) (by omega), smul_mul_assoc]
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
    standardIdeal, Submodule.mem_comap, LinearMap.toSpanSingleton_apply, smul_eq_mul, smul_eq_mul,
    mul_one, sub_mul, h, smul_mul_assoc, one_mul, sub_self]
  exact Submodule.zero_mem _

/-- A turn at the bottom is zero: `e_{2k+1}` kills the class of the identity in `V^n_{n-2k}`. -/
theorem e_smul_mk_one_eq_zero (δ : R) {n k : ℕ} (h : 2 * (k + 1) ≤ n) :
    e R δ n ⟨2 * k, by omega⟩ • (Submodule.Quotient.mk 1 : StandardModule R δ n k) = 0 := by
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, standardIdeal,
    Submodule.mem_comap, LinearMap.toSpanSingleton_apply, smul_eq_mul, smul_eq_mul, mul_one,
    (commute_e_cupCap δ n k rfl).eq, ← cupCap_succ δ n h]
  exact Submodule.subset_span ⟨1, mul_one _⟩

namespace VertexModel

/-- The state with the spins at `i` and `i + 1` exchanged. -/
def flip (s : ℕ → Bool) (i : ℕ) : ℕ → Bool :=
  s ∘ Equiv.swap i (i + 1)

/-- The first exchanged spin. -/
theorem flip_left (s : ℕ → Bool) (i : ℕ) : flip s i i = s (i + 1) := by
  simp [flip]

/-- The second exchanged spin. -/
theorem flip_right (s : ℕ → Bool) (i : ℕ) : flip s i (i + 1) = s i := by
  simp [flip]

/-- The other spins stay. -/
theorem flip_of_ne (s : ℕ → Bool) {i x : ℕ} (h : x ≠ i) (h' : x ≠ i + 1) : flip s i x = s x := by
  simp [flip, Equiv.swap_apply_of_ne_of_ne h h']

/-- Exchanging twice gives the state back. -/
theorem flip_flip (s : ℕ → Bool) (i : ℕ) : flip (flip s i) i = s := by
  funext x
  simp [flip]

/-- Exchanges of disjoint pairs commute. -/
theorem flip_comm (s : ℕ → Bool) {i j : ℕ} (h : i + 2 ≤ j) :
    flip (flip s i) j = flip (flip s j) i := by
  funext x
  simp only [flip, Function.comp_apply]
  congr 1
  simp only [Equiv.swap_apply_def]
  split_ifs <;> omega

variable (u v : R)

/-- The operator of the pair `i`, `i + 1`. -/
def T (i : ℕ) : Module.End R ((ℕ → Bool) → R) where
  toFun f s := if s i = s (i + 1) then 0 else (if s i then u else v) * f s + f (flip s i)
  map_add' f g := by
    funext s
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' r f := by
    funext s
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- The formula for `T`. -/
theorem T_apply (i : ℕ) (f : (ℕ → Bool) → R) (s : ℕ → Bool) :
    T u v i f s = if s i = s (i + 1) then 0 else (if s i then u else v) * f s + f (flip s i) :=
  rfl

/-- `T i` squares to `u + v` times itself. -/
theorem T_mul_self (huv : u * v = 1) (i : ℕ) : T u v i * T u v i = (u + v) • T u v i := by
  refine LinearMap.ext fun f => funext fun s => ?_
  simp only [Module.End.mul_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, T_apply,
    flip_left, flip_right, flip_flip]
  cases s i <;> cases s (i + 1) <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mul_zero] <;>
    linear_combination (-f s) * huv

/-- Neighbouring operators absorb one another, the upper one in the middle. -/
theorem T_braid (huv : u * v = 1) (i : ℕ) : T u v i * T u v (i + 1) * T u v i = T u v i := by
  refine LinearMap.ext fun f => funext fun s => ?_
  have h1 : ∀ t, flip t i (i + 2) = t (i + 2) := fun t => flip_of_ne t (by omega) (by omega)
  have h2 : ∀ t, flip t (i + 1) i = t i := fun t => flip_of_ne t (by omega) (by omega)
  simp only [Module.End.mul_apply, T_apply, show i + 1 + 1 = i + 2 from rfl, flip_left,
    flip_right, flip_flip, h1, h2]
  cases s i <;> cases s (i + 1) <;> cases s (i + 2) <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mul_zero, zero_add,
      add_zero] <;>
    first
    | linear_combination (f (flip s i)) * huv
    | linear_combination (u * f s) * huv
    | linear_combination (v * f s) * huv
    | linear_combination (f (flip s i) + u * f s) * huv
    | linear_combination (f (flip s i) + v * f s) * huv

/-- Neighbouring operators absorb one another, the lower one in the middle. -/
theorem T_braid' (huv : u * v = 1) (i : ℕ) :
    T u v (i + 1) * T u v i * T u v (i + 1) = T u v (i + 1) := by
  refine LinearMap.ext fun f => funext fun s => ?_
  have h1 : ∀ t, flip t i (i + 2) = t (i + 2) := fun t => flip_of_ne t (by omega) (by omega)
  have h2 : ∀ t, flip t (i + 1) i = t i := fun t => flip_of_ne t (by omega) (by omega)
  simp only [Module.End.mul_apply, T_apply, show i + 1 + 1 = i + 2 from rfl, flip_left,
    flip_right, flip_flip, h1, h2]
  cases s i <;> cases s (i + 1) <;> cases s (i + 2) <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mul_zero, zero_add,
      add_zero] <;>
    first
    | linear_combination (f (flip s (i + 1))) * huv
    | linear_combination (u * f s) * huv
    | linear_combination (v * f s) * huv
    | linear_combination (f (flip s (i + 1)) + u * f s) * huv
    | linear_combination (f (flip s (i + 1)) + v * f s) * huv

/-- Distant operators commute. -/
theorem T_comm {i j : ℕ} (h : i + 2 ≤ j) : T u v i * T u v j = T u v j * T u v i := by
  refine LinearMap.ext fun f => funext fun s => ?_
  simp only [Module.End.mul_apply, T_apply, flip_of_ne (i := i) s (x := j) (by omega) (by omega),
    flip_of_ne (i := i) s (x := j + 1) (by omega) (by omega),
    flip_of_ne (i := j) s (x := i) (by omega) (by omega),
    flip_of_ne (i := j) s (x := i + 1) (by omega) (by omega), flip_comm s h]
  split_ifs <;> ring

/-- The representation of `TL_n(u + v)` by the operators `T i`. -/
def rep (huv : u * v = 1) (n : ℕ) :
    TemperleyLieb R (u + v) n →ₐ[R] Module.End R ((ℕ → Bool) → R) :=
  Model.lift (u + v) n (fun i => T u v i) (fun i => T_mul_self u v huv i)
    (fun i j hij => by
      show T u v i * T u v j * T u v i = T u v i
      rcases hij with h | h
      · rw [← h]; exact T_braid u v huv i
      · rw [← h]; exact T_braid' u v huv j)
    (fun _ _ h => T_comm u v h)

/-- The representation sends `e_i` to `T i`. -/
theorem rep_e (huv : u * v = 1) (n : ℕ) (i : Fin (n - 1)) :
    rep u v huv n (e R (u + v) n i) = T u v i :=
  Model.lift_e ..

/-- The number of ups among the first `n` spins. -/
def ups (n : ℕ) (s : ℕ → Bool) : ℕ :=
  ((Finset.range n).filter fun x => s x = true).card

/-- The functions supported on the states with `k` ups among the first `n` spins. -/
def weightSpace (R : Type*) [CommRing R] (n k : ℕ) : Submodule R ((ℕ → Bool) → R) where
  carrier := {f | ∀ s, ups n s ≠ k → f s = 0}
  add_mem' hf hg s hs := by simp [hf s hs, hg s hs]
  zero_mem' _ _ := rfl
  smul_mem' r f hf s hs := by simp [hf s hs]

/-- An exchange inside the first `n` spins keeps the number of ups. -/
theorem ups_flip {n i : ℕ} (s : ℕ → Bool) (h : i + 1 < n) : ups n (flip s i) = ups n s := by
  refine Finset.card_equiv (Equiv.swap i (i + 1)) fun x => ?_
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_range, flip, Function.comp_apply]
  refine and_congr_left fun _ => ?_
  rw [Equiv.swap_apply_def]
  split_ifs <;> omega

/-- The weight spaces are invariant. -/
theorem rep_mem_weightSpace (huv : u * v = 1) {n k : ℕ} (x : TemperleyLieb R (u + v) n) :
    ∀ f ∈ weightSpace R n k, rep u v huv n x f ∈ weightSpace R n k := by
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective R (Rel R (u + v) n) x
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    intro f hf
    rw [AlgHom.commutes, AlgHom.commutes]
    exact Submodule.smul_mem _ r hf
  | grade1 i =>
    intro f hf s hs
    show rep u v huv n (e R (u + v) n i) f s = 0
    rw [rep_e, T_apply, hf s hs,
      hf _ (by rwa [ups_flip s (by have := i.isLt; omega)]), mul_zero, add_zero, ite_self]
  | mul a b ha hb =>
    intro f hf
    rw [map_mul, map_mul, Module.End.mul_apply]
    exact ha _ (hb f hf)
  | add a b ha hb =>
    intro f hf
    rw [map_add, map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ (ha f hf) (hb f hf)

/-- The product of the operators at the first `m` even pairs vanishes at a state with two equal
spins in one of these pairs. -/
theorem rep_cupCap_of_eq (huv : u * v = 1) {n m j : ℕ} (hm : 2 * m ≤ n) (hj : j < m)
    (f : (ℕ → Bool) → R) (s : ℕ → Bool) (hs : s (2 * j) = s (2 * j + 1)) :
    rep u v huv n (cupCap R (u + v) n m) f s = 0 := by
  induction m generalizing f s with
  | zero => omega
  | succ m ih =>
    by_cases h : j = m
    · subst h
      rw [cupCap_succ _ n hm, ← (commute_e_cupCap _ n j rfl).eq, map_mul, Module.End.mul_apply,
        rep_e, T_apply, if_pos hs]
    · rw [cupCap_succ _ n hm, map_mul, Module.End.mul_apply]
      exact ih (by omega) (by omega) _ s hs

/-- The state with ups at the places `2j`, `j < m`. -/
def comb (m : ℕ) (x : ℕ) : Bool :=
  decide (x < 2 * m ∧ x % 2 = 0)

/-- A state differing in each of `m` disjoint pairs has at least `m` ups. -/
theorem le_ups {n m : ℕ} (hm : 2 * m ≤ n) {s : ℕ → Bool}
    (h : ∀ j < m, s (2 * j) ≠ s (2 * j + 1)) : m ≤ ups n s := by
  have key : ∀ j < m, s (if s (2 * j) then 2 * j else 2 * j + 1) = true := by
    intro j hj
    split_ifs with h'
    · exact h'
    · have := h j hj
      cases hs : s (2 * j + 1) <;> simp_all
  refine le_trans (Finset.card_range m).ge
    (Finset.card_le_card_of_injOn (fun j => if s (2 * j) then 2 * j else 2 * j + 1) ?_ ?_)
  · intro j hj
    simp only [Finset.coe_range, Set.mem_Iio] at hj
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    exact ⟨by split_ifs <;> omega, key j hj⟩
  · intro a _ b _ hab
    simp only at hab
    split_ifs at hab <;> omega

/-- `f_{k+1}` kills the states with `k` ups. -/
theorem rep_cupCap_succ_eq_zero (huv : u * v = 1) {n k : ℕ} (f : (ℕ → Bool) → R)
    (hf : f ∈ weightSpace R n k) : rep u v huv n (cupCap R (u + v) n (k + 1)) f = 0 := by
  by_cases hk : 2 * (k + 1) ≤ n
  · funext s
    by_cases h : ∃ j, j < k + 1 ∧ s (2 * j) = s (2 * j + 1)
    · obtain ⟨j, hj, hs⟩ := h
      exact rep_cupCap_of_eq u v huv hk hj f s hs
    · push Not at h
      exact rep_mem_weightSpace u v huv _ f hf s (by have := le_ups hk h; omega)
  · rw [cupCap, dif_neg hk, map_zero]
    rfl

/-- A product of operators at the first `m` even pairs moves only those spins. -/
theorem rep_cupCap_eq_zero (huv : u * v = 1) {n m : ℕ} (hm : 2 * m ≤ n) {f : (ℕ → Bool) → R}
    {t : ℕ → Bool} (hf : ∀ s, s ≠ t → f s = 0) {s : ℕ → Bool} {x : ℕ} (hx : 2 * m ≤ x)
    (hs : s x ≠ t x) : rep u v huv n (cupCap R (u + v) n m) f s = 0 := by
  induction m generalizing s with
  | zero =>
    rw [cupCap, dif_pos hm, List.ofFn_zero, List.prod_nil, map_one]
    exact hf s fun h => hs (congrFun h x)
  | succ m ih =>
    rw [cupCap_succ _ n hm, ← (commute_e_cupCap _ n m rfl).eq, map_mul, Module.End.mul_apply, rep_e,
      T_apply, ih (by omega) (by omega) hs]
    rw [ih (by omega) (by omega) (by rwa [flip_of_ne s (i := 2 * m) (by omega) (by omega)]),
      mul_zero, add_zero, ite_self]

/-- The coefficient of `f_k` at the state `comb k` is `u ^ m`. -/
theorem rep_cupCap_comb (huv : u * v = 1) {n k : ℕ} (hk : 2 * k ≤ n) :
    ∀ m ≤ k, rep u v huv n (cupCap R (u + v) n m)
      (Set.indicator {comb k} 1) (comb k) = u ^ m := by
  intro m hm
  have hf : ∀ s, s ≠ comb k → Set.indicator {comb k} (1 : (ℕ → Bool) → R) s = 0 :=
    fun s hs => Set.indicator_of_notMem (s := {comb k}) hs _
  induction m with
  | zero =>
    rw [cupCap, dif_pos (by omega), List.ofFn_zero, List.prod_nil, map_one, pow_zero]
    exact Set.indicator_of_mem rfl _
  | succ m ih =>
    have h0 : comb k (2 * m) = true := by simp [comb]; omega
    have h1 : comb k (2 * m + 1) = false := by simp [comb]
    rw [cupCap_succ _ n (by omega), ← (commute_e_cupCap _ n m rfl).eq, map_mul,
      Module.End.mul_apply, rep_e, T_apply]
    rw [if_neg (by simp [h0, h1]), if_pos h0, ih (by omega),
      rep_cupCap_eq_zero u v huv (by omega) hf (s := flip (comb k) (2 * m)) (x := 2 * m) le_rfl
        (by rw [flip_left, h1, h0]; decide),
      add_zero, pow_succ']

/-- The class of the identity is not zero in `V^n_{n-2k}`, for every `2k ≤ n`. -/
theorem mk_one_ne_zero [Nontrivial R] (huv : u * v = 1) {n k : ℕ} (hk : 2 * k ≤ n) :
    (Submodule.Quotient.mk 1 : StandardModule R (u + v) n k) ≠ 0 := by
  intro h
  rw [Submodule.Quotient.mk_eq_zero, standardIdeal, Submodule.mem_comap,
    LinearMap.toSpanSingleton_apply, one_smul] at h
  have hw : ∀ x ∈ Submodule.span (TemperleyLieb R (u + v) n)
      (Set.range fun y => cupCap R (u + v) n (k + 1) * y),
      ∀ f ∈ weightSpace R n k, rep u v huv n x f = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, rfl⟩ := hx
      intro f hf
      rw [map_mul, Module.End.mul_apply]
      exact rep_cupCap_succ_eq_zero u v huv _ (rep_mem_weightSpace u v huv y f hf)
    | zero => intro f _; rw [map_zero]; rfl
    | add a b _ _ ha hb =>
      intro f hf
      rw [map_add, LinearMap.add_apply, ha f hf, hb f hf, add_zero]
    | smul a x _ hx =>
      intro f hf
      rw [smul_eq_mul, map_mul, Module.End.mul_apply, hx f hf, map_zero]
  have hmem : Set.indicator {comb k} (1 : (ℕ → Bool) → R) ∈ weightSpace R n k := by
    intro s hs
    refine Set.indicator_of_notMem (fun h => hs ?_) _
    obtain rfl : s = comb k := h
    refine Finset.card_eq_of_bijective (fun j _ => 2 * j) ?_ ?_ ?_
    · intro x hx
      simp [comb] at hx
      exact ⟨x / 2, by omega, by omega⟩
    · intro j hj
      simp [comb]
      omega
    · intro a b _ _ hab
      omega
  have h' := congrFun (hw _ h _ hmem) (comb k)
  rw [rep_cupCap_comb u v huv hk k le_rfl] at h'
  exact ((IsUnit.of_mul_eq_one v huv : IsUnit u).pow k).ne_zero h'

end VertexModel

end TemperleyLieb
