import Canon.Other.Proofs.Lemmas.Algebra.ComparisonLattice.Degree
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# The lattice of a comparison map

A comparison datum consists of maps `σ : P → Q`, `ε : P → M`, `η : M → Q` and endomorphisms `x` of
`P` and `y` of `Q` with `σ x = y σ - η ε`. It abstracts the sideways crossing, counit, unit and
dots of `E F` and `F E` in a 2-representation of `sl₂`. When a monic polynomial `Z` kills `x`
and `y`, the elements `a` with `σ a = p (y) η` for a polynomial `p` give a `k[X]`-submodule of
`M[X]`; if the comparison map of index `n` is bijective, this submodule is free on a map that is
monic of degree `deg Z - n`. It plays the part of the series of dotted bubbles, without
computing any.

## Main statements

* `Canon.ComparisonLattice.Datum.range_frame`: the submodule is the range of the frame.
* `Canon.ComparisonLattice.Datum.frame_natural`: the frame commutes with intertwiners.
-/

noncomputable section

namespace Canon.ComparisonLattice

open Polynomial PolynomialModule

variable (k P Q M : Type*) [Field k] [AddCommGroup P] [Module k P] [AddCommGroup Q] [Module k Q]
  [AddCommGroup M] [Module k M]

/-- The maps `σ`, `ε`, `η`, `x`, `y` of a comparison, with the nilHecke relation between them. -/
structure Datum where
  /-- The comparison map `σ`. -/
  sigma : P →ₗ[k] Q
  /-- The counit `ε`. -/
  counit : P →ₗ[k] M
  /-- The unit `η`. -/
  unit : M →ₗ[k] Q
  /-- The dot on `P`. -/
  x : Module.End k P
  /-- The dot on `Q`. -/
  y : Module.End k Q
  sigma_x : ∀ a, sigma (x a) = y (sigma a) - unit (counit a)

variable {k P Q M}

namespace Datum

variable (D : Datum k P Q M)

/-- `p ↦ p (y) η`. -/
def delta : PolynomialModule k M →ₗ[k] Q :=
  (Finsupp.lsum k fun l => (D.y ^ l : Module.End k Q) ∘ₗ D.unit) ∘ₗ
    (coeffLinearEquiv k k).toLinearMap

@[simp] lemma delta_single (l : ℕ) (m : M) : D.delta (single k l m) = (D.y ^ l) (D.unit m) := by
  simp [delta]

lemma delta_smul (r : k[X]) (p : PolynomialModule k M) :
    D.delta (r • p) = aeval D.y r (D.delta p) := by
  induction p using PolynomialModule.induction_linear with
  | zero => simp
  | add p q hp hq => rw [smul_add, map_add, hp, hq, map_add, map_add]
  | single n m =>
    induction r using Polynomial.induction_on' with
    | add p q hp hq => rw [add_smul, map_add, hp, hq, map_add, LinearMap.add_apply]
    | monomial i a =>
      rw [monomial_smul_single, delta_single, delta_single, aeval_monomial, Module.End.mul_apply,
        Module.algebraMap_end_apply, _root_.map_smul, _root_.map_smul, pow_add]
      rfl

/-- `Σ_{l < n} X ^ (n - 1 - l) ε (x ^ l a)`: the part of the series above degree `-n - 1`. -/
def principal : ℕ → P →ₗ[k] PolynomialModule k M
  | 0 => 0
  | n + 1 => (DistribSMul.toLinearMap k (PolynomialModule k M) (X : k[X])) ∘ₗ principal n +
      (lsingle k 0 ∘ₗ D.counit ∘ₗ (D.x ^ n : Module.End k P))

lemma principal_succ (n : ℕ) (a : P) :
    D.principal (n + 1) a = (X : k[X]) • D.principal n a + const (D.counit ((D.x ^ n) a)) :=
  rfl

lemma coeff_X_smul (f : PolynomialModule k M) (j : ℕ) :
    ((X : k[X]) • f).coeff j = if 1 ≤ j then f.coeff (j - 1) else 0 := by
  rw [← monomial_one_one_eq_X, monomial_smul_apply]
  simp

/-- The coefficients of the principal part are the dotted counits. -/
lemma coeff_principal (n : ℕ) (a : P) (j : ℕ) :
    (D.principal n a).coeff j = if j < n then D.counit ((D.x ^ (n - 1 - j)) a) else 0 := by
  induction n generalizing j with
  | zero => simp [principal]
  | succ n ih =>
    rw [principal_succ, PolynomialModule.coeff_add, Finsupp.add_apply, coeff_X_smul, coeff_single,
      Finsupp.single_apply]
    rcases j with _ | j
    · simp
    · simp only [Nat.le_add_left, if_true, Nat.add_sub_cancel, ih,
        if_neg (Nat.succ_ne_zero j).symm, add_zero, Nat.add_lt_add_iff_right]
      split_ifs
      · congr 3; omega
      · rfl

lemma principal_eq_zero_iff (n : ℕ) (a : P) :
    D.principal n a = 0 ↔ ∀ l < n, D.counit ((D.x ^ l) a) = 0 := by
  constructor
  · intro h l hl
    have h' := D.coeff_principal n a (n - 1 - l)
    rw [h, if_pos (by omega), show n - 1 - (n - 1 - l) = l by omega] at h'
    simpa using h'.symm
  · intro h
    refine PolynomialModule.ext (Finsupp.ext fun j => ?_)
    rw [coeff_principal]
    split_ifs
    · exact h _ (by omega)
    · rfl

lemma principal_mem_degreeLT (n : ℕ) (a : P) : D.principal n a ∈ degreeLT k M n := fun j hj => by
  rw [coeff_principal, if_neg (by omega)]

lemma principal_x (n : ℕ) (a : P) :
    D.principal n (D.x a) = (X : k[X]) • D.principal n a - (X : k[X]) ^ n • const (D.counit a) +
      const (D.counit ((D.x ^ n) a)) := by
  induction n with
  | zero => simp [principal]
  | succ n ih =>
    rw [principal_succ, principal_succ, ih, pow_succ' (X : k[X]), mul_smul, smul_add, smul_sub,
      pow_succ (D.x), Module.End.mul_apply]
    simp only [smul_add]
    abel

/-- `Σ_j Z_j principal j`: the numerator over `Z` of the series `Σ_l ε (x ^ l a) z ^ (-l-1)`. -/
def numerator (Z : k[X]) : P →ₗ[k] PolynomialModule k M :=
  Z.sum fun j z => z • D.principal j

lemma numerator_apply (Z : k[X]) (a : P) :
    D.numerator Z a = Z.sum fun j z => z • D.principal j a := by
  simp [numerator, Polynomial.sum_def]

lemma numerator_mem_degreeLT (Z : k[X]) (a : P) :
    D.numerator Z a ∈ degreeLT k M Z.natDegree := by
  rw [numerator_apply, Polynomial.sum_def]
  refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
  exact degreeLT_mono (le_natDegree_of_mem_supp j hj) (D.principal_mem_degreeLT j a)

/-- When `Z (x) = 0`, the numerator of `x a` is `X` times that of `a`, corrected by the counit. -/
lemma numerator_x {Z : k[X]} (hx : aeval D.x Z = 0) (a : P) :
    D.numerator Z (D.x a) = (X : k[X]) • D.numerator Z a - Z • const (D.counit a) := by
  have hZ : ∑ j ∈ Z.support, Z.coeff j • D.counit ((D.x ^ j) a) = 0 := by
    have h := congrArg D.counit (LinearMap.congr_fun hx a)
    rw [aeval_endomorphism, Polynomial.sum_def, map_sum, LinearMap.zero_apply, map_zero] at h
    simpa only [_root_.map_smul] using h
  rw [numerator_apply, numerator_apply, Polynomial.sum_def, Polynomial.sum_def, Finset.smul_sum]
  conv_rhs => arg 2; rw [Z.as_sum_support, Finset.sum_smul]
  have h0 : ∑ j ∈ Z.support, Z.coeff j • const (k := k) (D.counit ((D.x ^ j) a)) = 0 := by
    simp only [← PolynomialModule.single_smul]
    exact (map_sum (lsingle k 0 : M →ₗ[k] _) _ _).symm.trans (by rw [hZ, map_zero])
  rw [← add_zero (Finset.sum _ _ - _), ← h0, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [principal_x, smul_add, smul_sub, smul_comm (X : k[X]), ← smul_X_eq_monomial,
    ← smul_assoc, ← smul_assoc (Z.coeff j) (X ^ j)]

/-- The series of `a` times `X ^ n` splits into its principal part and the series of `x ^ n a`. -/
lemma X_pow_smul_numerator {Z : k[X]} (hx : aeval D.x Z = 0) (n : ℕ) (a : P) :
    (X : k[X]) ^ n • D.numerator Z a =
      D.numerator Z ((D.x ^ n) a) + Z • D.principal n a := by
  induction n with
  | zero => simp [principal]
  | succ n ih =>
    rw [pow_succ', mul_smul, ih, smul_add, principal_succ, smul_add, pow_succ' D.x,
      Module.End.mul_apply, D.numerator_x hx, smul_comm (X : k[X])]
    abel

/-- The hypotheses under which the lattice has a frame: a monic polynomial `Z` that kills both dots
and a bijective comparison of index `n`, with `|n|` at most the degree of `Z`. -/
structure IsComparison (Z : k[X]) (n : ℤ) : Prop where
  monic : Z.Monic
  x_annihilated : aeval D.x Z = 0
  y_annihilated : aeval D.y Z = 0
  natAbs_le : n.natAbs ≤ Z.natDegree
  eq_zero : ∀ a (p : PolynomialModule k M), p ∈ degreeLT k M (-n).toNat →
    D.sigma a + D.delta p = 0 → (∀ l < n.toNat, D.counit ((D.x ^ l) a) = 0) → a = 0 ∧ p = 0
  exists_eq : ∀ (q : Q) (t : ℕ → M), ∃ a, ∃ p ∈ degreeLT k M (-n).toNat,
    D.sigma a + D.delta p = q ∧ ∀ l < n.toNat, D.counit ((D.x ^ l) a) = t l

/-- The element of `M[X]` of a pair of an element of `P` and a polynomial. -/
def value (Z : k[X]) (a : P) (p : PolynomialModule k M) : PolynomialModule k M :=
  D.numerator Z a - Z • p

variable {D} {Z : k[X]} {n : ℤ} (h : D.IsComparison Z n)

include h in
lemma delta_annihilator_smul (p : PolynomialModule k M) : D.delta (Z • p) = 0 := by
  rw [delta_smul, h.y_annihilated, LinearMap.zero_apply]

/-- The degree of the frame. -/
def frameDegree (Z : k[X]) (n : ℤ) : ℕ := ((Z.natDegree : ℤ) - n).toNat

include h in
/-- The lattice meets the elements of small degree in zero. -/
lemma value_eq_zero {a : P} {p : PolynomialModule k M} (hs : D.sigma a = D.delta p)
    (hd : D.value Z a p ∈ degreeLT k M (frameDegree Z n)) : a = 0 ∧ p = 0 := by
  have hmono := h.monic
  have hn : n.natAbs ≤ Z.natDegree := h.natAbs_le
  have hA := D.numerator_mem_degreeLT Z a
  obtain ⟨e, he⟩ : ∃ e, frameDegree Z n ≤ e ∧ Z.natDegree ≤ e ∧ e = Z.natDegree + (-n).toNat :=
    ⟨_, by unfold frameDegree; omega, by omega, rfl⟩
  have hp : p ∈ degreeLT k M (-n).toNat := by
    refine mem_degreeLT_of_monic_smul hmono ?_
    have : Z • p = D.numerator Z a - D.value Z a p := by simp [value]
    rw [this, ← he.2.2]
    exact sub_mem (degreeLT_mono he.2.1 hA) (degreeLT_mono he.1 hd)
  have hrows : ∀ l < n.toNat, D.counit ((D.x ^ l) a) = 0 := by
    rw [← principal_eq_zero_iff]
    by_cases hn0 : n ≤ 0
    · rw [Int.toNat_of_nonpos hn0]; rfl
    have hp0 : p = 0 := degreeLT_zero (by rwa [Int.toNat_of_nonpos (by omega)] at hp)
    rw [value, hp0, smul_zero, sub_zero] at hd
    refine eq_zero_of_monic_smul hmono ?_
    rw [eq_sub_of_add_eq' (D.X_pow_smul_numerator h.x_annihilated n.toNat a).symm]
    refine sub_mem ?_ (D.numerator_mem_degreeLT Z _)
    have := smul_mem_degreeLT (natDegree_X_pow_le n.toNat) hd
    exact degreeLT_mono (by unfold frameDegree; omega) this
  obtain ⟨ha, hp'⟩ := h.eq_zero a (-p) (neg_mem hp) (by rw [map_neg, hs, add_neg_cancel]) hrows
  exact ⟨ha, neg_eq_zero.1 hp'⟩

/-- The set of values: the lattice. -/
def lattice : Submodule k (PolynomialModule k M) where
  carrier := {f | ∃ a p, D.sigma a = D.delta p ∧ D.value Z a p = f}
  add_mem' := by
    rintro f g ⟨a, p, hs, rfl⟩ ⟨b, q, hs', rfl⟩
    exact ⟨a + b, p + q, by rw [map_add, map_add, hs, hs'],
      by simp only [value, map_add, smul_add]; abel⟩
  zero_mem' := ⟨0, 0, by simp, by simp [value]⟩
  smul_mem' r f := by
    rintro ⟨a, p, hs, rfl⟩
    exact ⟨r • a, r • p, by rw [_root_.map_smul, _root_.map_smul, hs],
      by simp only [value, _root_.map_smul, smul_sub, smul_comm r]⟩

include h in
lemma X_smul_mem_lattice {f : PolynomialModule k M}
    (hf : f ∈ lattice (D := D) (Z := Z)) :
    (X : k[X]) • f ∈ lattice (D := D) (Z := Z) := by
  obtain ⟨a, p, hs, rfl⟩ := hf
  refine ⟨D.x a, (X : k[X]) • p - const (D.counit a), ?_, ?_⟩
  · rw [D.sigma_x, hs, map_sub, delta_smul, aeval_X, delta_single, pow_zero, Module.End.one_apply]
  · rw [value, value, D.numerator_x h.x_annihilated, smul_sub, smul_sub,
      smul_comm (X : k[X]) (Z)]
    abel

include h in
lemma smul_mem_lattice (r : k[X]) {f : PolynomialModule k M}
    (hf : f ∈ lattice (D := D) (Z := Z)) :
    r • f ∈ lattice (D := D) (Z := Z) := by
  induction r using Polynomial.induction_on with
  | C a =>
    rw [← Polynomial.algebraMap_eq, IsScalarTower.algebraMap_smul]
    exact Submodule.smul_mem _ _ hf
  | add p q hp hq => rw [add_smul]; exact add_mem hp hq
  | monomial i a hi => rw [pow_succ', mul_left_comm, mul_smul]; exact X_smul_mem_lattice h hi

include h in
/-- Multiples of the square of the annihilator lie in the lattice. -/
lemma sq_smul_mem_lattice (q : PolynomialModule k M) :
    (Z * Z) • q ∈ lattice (D := D) (Z := Z) := by
  refine ⟨0, -(Z • q), by simp [delta_annihilator_smul h], ?_⟩
  simp [value, smul_smul]

include h in
lemma eq_zero_of_mem_lattice {f : PolynomialModule k M}
    (hf : f ∈ lattice (D := D) (Z := Z))
    (hd : f ∈ degreeLT k M (frameDegree Z n)) : f = 0 := by
  obtain ⟨a, p, hs, rfl⟩ := hf
  obtain ⟨rfl, rfl⟩ := value_eq_zero h hs hd
  simp [value]

include h in
/-- For each element of `M` the lattice has one element of degree `N - n` with that top
coefficient. -/
lemma exists_mem_lattice_top (m : M) : ∃ f ∈ lattice (D := D) (Z := Z),
    f ∈ degreeLT k M (frameDegree Z n + 1) ∧ f.coeff (frameDegree Z n) = m := by
  have hmono := h.monic
  have hn : n.natAbs ≤ Z.natDegree := h.natAbs_le
  by_cases hpos : 0 < n
  · obtain ⟨a, p, hp, hs, ht⟩ := h.exists_eq 0 (fun l => if l + 1 = n.toNat then m else 0)
    obtain rfl : p = 0 := degreeLT_zero (by rwa [Int.toNat_of_nonpos (by omega)] at hp)
    rw [map_zero, add_zero] at hs
    have hQ : D.principal n.toNat a = const m := by
      refine PolynomialModule.ext (Finsupp.ext fun j => ?_)
      rw [coeff_principal, coeff_single, Finsupp.single_apply]
      by_cases hj : j < n.toNat
      · rw [if_pos hj, ht _ (by omega)]
        exact if_congr (by omega) rfl rfl
      · rw [if_neg hj, if_neg (by omega)]
    have hkey := D.X_pow_smul_numerator h.x_annihilated n.toNat a
    rw [hQ] at hkey
    have hmem : (X : k[X]) ^ n.toNat • D.numerator Z a ∈
        degreeLT k M (n.toNat + (frameDegree Z n + 1)) := by
      rw [hkey]
      refine add_mem (degreeLT_mono (by unfold frameDegree; omega)
        (D.numerator_mem_degreeLT Z _)) ?_
      exact degreeLT_mono (by unfold frameDegree; omega)
        (smul_mem_degreeLT (e := Z.natDegree) le_rfl (single_mem_degreeLT Nat.zero_lt_one m))
    have hlow : D.numerator Z a ∈ degreeLT k M (frameDegree Z n + 1) :=
      mem_degreeLT_of_monic_smul (monic_X_pow n.toNat) (by rwa [natDegree_X_pow])
    refine ⟨_, ⟨a, 0, by rw [hs, map_zero], rfl⟩, ?_⟩
    simp only [value, smul_zero, sub_zero]
    refine ⟨hlow, ?_⟩
    have htop := coeff_monic_smul (monic_X_pow n.toNat) hlow
    rw [natDegree_X_pow, hkey, PolynomialModule.coeff_add, Finsupp.add_apply,
      D.numerator_mem_degreeLT Z _ _ (by unfold frameDegree; omega), zero_add,
      show n.toNat + frameDegree Z n = (Z).natDegree + 0 by
        unfold frameDegree; omega,
      coeff_monic_smul hmono (single_mem_degreeLT Nat.zero_lt_one m), coeff_single,
      Finsupp.single_eq_same] at htop
    exact htop.symm
  · obtain ⟨a, p, hp, hs, -⟩ := h.exists_eq (-D.delta (single k (-n).toNat m)) (fun _ => 0)
    set r : PolynomialModule k M := -(p + single k (-n).toNat m) with hr
    have hr' : D.sigma a = D.delta r := by
      rw [hr, map_neg, map_add, eq_sub_of_add_eq hs]; abel
    have hp' : r ∈ degreeLT k M ((-n).toNat + 1) :=
      neg_mem (add_mem (degreeLT_mono (Nat.le_succ _) hp)
        (single_mem_degreeLT (Nat.lt_succ_self _) m))
    have he : frameDegree Z n = Z.natDegree + (-n).toNat := by unfold frameDegree; omega
    refine ⟨_, ⟨a, r, hr', rfl⟩, ?_⟩
    refine ⟨sub_mem (degreeLT_mono (by omega) (D.numerator_mem_degreeLT Z a))
      (degreeLT_mono (by omega) (smul_mem_degreeLT (e := Z.natDegree) le_rfl hp')), ?_⟩
    have htop := coeff_monic_smul hmono hp'
    rw [value, he, show (D.numerator Z a - Z • r).coeff (Z.natDegree + (-n).toNat) =
      (D.numerator Z a).coeff (Z.natDegree + (-n).toNat) -
        (Z • r).coeff (Z.natDegree + (-n).toNat) from rfl,
      htop, D.numerator_mem_degreeLT Z a _ (by omega), hr]
    show 0 - (-(p.coeff + (single k (-n).toNat m).coeff)) (-n).toNat = m
    rw [Finsupp.neg_apply, Finsupp.add_apply, hp _ le_rfl, coeff_single, Finsupp.single_eq_same]
    simp

include h in
lemma top_unique {f g : PolynomialModule k M} (hf : f ∈ lattice (D := D) (Z := Z))
    (hg : g ∈ lattice (D := D) (Z := Z))
    (hf' : f ∈ degreeLT k M (frameDegree Z n + 1)) (hg' : g ∈ degreeLT k M (frameDegree Z n + 1))
    (he : f.coeff (frameDegree Z n) = g.coeff (frameDegree Z n)) : f = g := by
  refine sub_eq_zero.1 (eq_zero_of_mem_lattice h (sub_mem hf hg) fun j hj => ?_)
  show f.coeff j - g.coeff j = 0
  rcases Nat.eq_or_lt_of_le hj with rfl | hj
  · rw [he, sub_self]
  · rw [hf' j hj, hg' j hj, sub_self]

/-- The monic generator of the lattice as a map of the constants. -/
def frameMap : M →ₗ[k] PolynomialModule k M where
  toFun m := (exists_mem_lattice_top h m).choose
  map_add' m m' := by
    have s := fun m => (exists_mem_lattice_top h m).choose_spec
    refine top_unique h (s _).1 (add_mem (s _).1 (s _).1) (s _).2.1 (add_mem (s _).2.1 (s _).2.1) ?_
    rw [(s _).2.2, PolynomialModule.coeff_add, Finsupp.add_apply, (s _).2.2, (s _).2.2]
  map_smul' r m := by
    have s := fun m => (exists_mem_lattice_top h m).choose_spec
    refine top_unique h (s _).1 (Submodule.smul_mem _ r (s m).1) (s _).2.1
      (Submodule.smul_mem _ r (s m).2.1) ?_
    show _ = r • (exists_mem_lattice_top h m).choose.coeff (frameDegree Z n)
    rw [(s _).2.2, (s _).2.2]

lemma frameMap_mem (m : M) : frameMap h m ∈ lattice (D := D) (Z := Z) :=
  (exists_mem_lattice_top h m).choose_spec.1

lemma frameMap_top (m : M) : frameMap h m ∈ degreeLT k M (frameDegree Z n + 1) ∧
    (frameMap h m).coeff (frameDegree Z n) = m :=
  (exists_mem_lattice_top h m).choose_spec.2

/-- The frame as an endomorphism of `M[X]` over `k[X]`. -/
def frame : PolynomialModule k M →ₗ[k[X]] PolynomialModule k M := extend (frameMap h)

lemma frame_mem (f : PolynomialModule k M) : frame h f ∈ lattice (D := D) (Z := Z) := by
  induction f using PolynomialModule.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add]; exact add_mem hf hg
  | single l m => rw [frame, extend_single]; exact smul_mem_lattice h _ (frameMap_mem h m)

lemma frame_top {e : ℕ} {f : PolynomialModule k M} (hf : f ∈ degreeLT k M (e + 1)) :
    frame h f ∈ degreeLT k M (frameDegree Z n + e + 1) ∧
      (frame h f).coeff (frameDegree Z n + e) = f.coeff e :=
  extend_top (frameMap_top h) hf

/-- The frame raises degrees by `deg Z - n`. -/
lemma mem_degreeLT_of_frame {d : ℕ} {f : PolynomialModule k M}
    (hf : frame h f ∈ degreeLT k M (frameDegree Z n + d)) : f ∈ degreeLT k M d := by
  obtain ⟨e, he⟩ := exists_mem_degreeLT f
  induction e with
  | zero => rw [degreeLT_zero he]; exact zero_mem _
  | succ e ih =>
    by_cases hde : e < d
    · exact degreeLT_mono hde he
    · refine ih fun j hj => ?_
      rcases Nat.eq_or_lt_of_le hj with rfl | hj
      · rw [← (frame_top h he).2]
        exact hf _ (by omega)
      · exact he j hj

lemma frame_injective : Function.Injective (frame h) :=
  (injective_iff_map_eq_zero _).2 fun _ hf => degreeLT_zero
    (mem_degreeLT_of_frame h (by rw [hf]; exact zero_mem _))

/-- The lattice is the range of its frame. -/
lemma range_frame (f : PolynomialModule k M) :
    f ∈ lattice (D := D) (Z := Z) ↔ ∃ g, frame h g = f := by
  refine ⟨fun hf => ?_, fun ⟨g, hg⟩ => hg ▸ frame_mem h g⟩
  obtain ⟨e, he⟩ := exists_mem_degreeLT f
  induction e generalizing f with
  | zero => exact ⟨0, by rw [map_zero, degreeLT_zero he]⟩
  | succ e ih =>
    by_cases hd : e < frameDegree Z n
    · exact ⟨0, by rw [map_zero, eq_zero_of_mem_lattice h hf (degreeLT_mono hd he)]⟩
    · obtain ⟨e', rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hd)
      have ht := frame_top h (single_mem_degreeLT (Nat.lt_succ_self e')
        (f.coeff (frameDegree Z n + e')))
      obtain ⟨g, hg⟩ := ih _ (sub_mem hf
          (frame_mem h (single k e' (f.coeff (frameDegree Z n + e'))))) fun j hj => by
        show f.coeff j - (frame h _).coeff j = 0
        rcases Nat.eq_or_lt_of_le hj with rfl | hj
        · rw [ht.2, coeff_single, Finsupp.single_eq_same, sub_self]
        · rw [he j hj, ht.1 j hj, sub_self]
      exact ⟨g + single k e' (f.coeff (frameDegree Z n + e')),
        by rw [map_add, hg, sub_add_cancel]⟩

/-- The coefficient maps of the frame. -/
def frameCoeff (j : ℕ) : M →ₗ[k] M :=
  Finsupp.lapply j ∘ₗ (coeffLinearEquiv k k).toLinearMap ∘ₗ frameMap h

lemma frameCoeff_apply (j : ℕ) (m : M) : frameCoeff h j m = (frameMap h m).coeff j := rfl

/-- Maps that intertwine the comparison commute with the coefficients of the frame. -/
lemma frame_natural {P' Q' M' : Type*} [AddCommGroup P'] [Module k P'] [AddCommGroup Q']
    [Module k Q'] [AddCommGroup M'] [Module k M'] {D' : Datum k P' Q' M'}
    (h' : D'.IsComparison Z n) (fP : P →ₗ[k] P') (fQ : Q →ₗ[k] Q') (f : M →ₗ[k] M')
    (hs : ∀ a, D'.sigma (fP a) = fQ (D.sigma a)) (he : ∀ a, D'.counit (fP a) = f (D.counit a))
    (hu : ∀ m, D'.unit (f m) = fQ (D.unit m)) (hx : ∀ a, D'.x (fP a) = fP (D.x a))
    (hy : ∀ q, D'.y (fQ q) = fQ (D.y q)) (j : ℕ) (m : M) :
    frameCoeff h' j (f m) = f (frameCoeff h j m) := by
  set F : PolynomialModule k M →ₗ[k] PolynomialModule k M' :=
    (coeffLinearEquiv k k).symm.toLinearMap ∘ₗ Finsupp.mapRange.linearMap f ∘ₗ
      (coeffLinearEquiv k k).toLinearMap with hF
  have hFcoeff : ∀ (g : PolynomialModule k M) i, (F g).coeff i = f (g.coeff i) := fun g i => rfl
  have hFdeg : ∀ {d : ℕ} {g : PolynomialModule k M}, g ∈ degreeLT k M d →
      F g ∈ degreeLT k M' d := fun hg i hi => by
    rw [hFcoeff, hg i hi, map_zero]
  have hFsmul : ∀ (r : k[X]) (g : PolynomialModule k M), F (r • g) = r • F g := fun r g =>
    PolynomialModule.ext (Finsupp.ext fun i => by
      simp only [hFcoeff, PolynomialModule.smul_apply, map_sum, _root_.map_smul])
  have hFsingle : ∀ l m, F (single k l m) = single k l (f m) := fun l m =>
    PolynomialModule.ext (Finsupp.ext fun i => by
      rw [hFcoeff, coeff_single, coeff_single, Finsupp.single_apply, Finsupp.single_apply,
        apply_ite f, map_zero])
  have hxpow : ∀ l (a : P), (D'.x ^ l) (fP a) = fP ((D.x ^ l) a) := by
    intro l
    induction l with
    | zero => intro a; rfl
    | succ l ih =>
      intro a
      rw [pow_succ, Module.End.mul_apply, hx, ih, pow_succ, Module.End.mul_apply]
  have hnum : ∀ a : P, D'.numerator Z (fP a) = F (D.numerator Z a) := by
    intro a
    refine PolynomialModule.ext (Finsupp.ext fun i => ?_)
    rw [hFcoeff, numerator_apply, numerator_apply, Polynomial.sum_def, Polynomial.sum_def,
      PolynomialModule.coeff_sum, PolynomialModule.coeff_sum, Finsupp.finsetSum_apply,
      Finsupp.finsetSum_apply, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    show (Z.coeff l • (D'.principal l (fP a)).coeff) i = f ((Z.coeff l • (D.principal l a).coeff) i)
    rw [Finsupp.smul_apply, Finsupp.smul_apply, coeff_principal, coeff_principal, _root_.map_smul,
      apply_ite f, map_zero, hxpow, he]
  have hdelta : ∀ p, D'.delta (F p) = fQ (D.delta p) := by
    intro p
    induction p using PolynomialModule.induction_linear with
    | zero => simp
    | add p q hp hq => simp [hp, hq]
    | single l m =>
      rw [hFsingle, delta_single, delta_single, hu]
      induction l with
      | zero => rfl
      | succ l ih => rw [pow_succ', Module.End.mul_apply, ih, hy, pow_succ', Module.End.mul_apply]
  rw [frameCoeff_apply, frameCoeff_apply, ← hFcoeff]
  congr 2
  refine top_unique h' (frameMap_mem h' _) ?_ (frameMap_top h' _).1 (hFdeg (frameMap_top h m).1) ?_
  · obtain ⟨a, p, hsa, hv⟩ := frameMap_mem h m
    refine ⟨fP a, F p, by rw [hs, hsa, hdelta], ?_⟩
    rw [← hv, value, value, hnum, map_sub, hFsmul]
  · rw [(frameMap_top h' _).2, hFcoeff, (frameMap_top h _).2]

end Datum

end Canon.ComparisonLattice
