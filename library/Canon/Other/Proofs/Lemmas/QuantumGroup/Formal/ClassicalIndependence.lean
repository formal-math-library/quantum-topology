import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Algebra.Basic

/-!
# Independence of ordered monomials from tensor products of representations

Let `f`, `e` and `h` be families in an algebra that act on tensor products `U ⊗ V` as derivations
(a primitive coproduct), and let `v ∈ V` be killed by the `e r` and `v`, `u ∈ U` be weight vectors.
If the monomials `f ^ m` on `v` and `e ^ n` on `u` are independent for finitely many prescribed
exponents and the weights occurring are Zariski dense, then the monomials `f ^ m h ^ κ e ^ n` are
linearly independent as operators on the family of tensor products. This is the classical step in
the proof of the Poincaré–Birkhoff–Witt theorem by representations.

Ordered products are taken in decreasing order, as in the PBW monomials.
-/

noncomputable section

open scoped TensorProduct

namespace Canon.FormalQuantumGroup

variable {k : Type*} [Field k] {A : Type*} [Semiring A] [Algebra k A]
  {U V : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  {ρ₁ : A →ₐ[k] Module.End k U} {ρ₂ : A →ₐ[k] Module.End k V}
  {π : A →ₐ[k] Module.End k (U ⊗[k] V)}

/-- An element acting as a derivation of a tensor product and killing `v` on the right factor
acts through its powers on the left factor alone. -/
theorem pow_tmul_of_annihilates {x : A}
    (hπ : ∀ a b, π x (a ⊗ₜ[k] b) = ρ₁ x a ⊗ₜ[k] b + a ⊗ₜ[k] ρ₂ x b) {v : V} (hv : ρ₂ x v = 0)
    (t : ℕ) (a : U) : π (x ^ t) (a ⊗ₜ[k] v) = ρ₁ (x ^ t) a ⊗ₜ[k] v := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ih, hπ, hv,
      TensorProduct.tmul_zero, add_zero]

/-- An ordered monomial in elements acting as derivations and killing `v` on the right factor acts
on `a ⊗ v` through the left factor alone. -/
theorem powProd_tmul_of_annihilates {n : ℕ} {e : Fin n → A}
    (hπ : ∀ r a b, π (e r) (a ⊗ₜ[k] b) = ρ₁ (e r) a ⊗ₜ[k] b + a ⊗ₜ[k] ρ₂ (e r) b) {v : V}
    (hv : ∀ r, ρ₂ (e r) v = 0) (m : Fin n → ℕ) (a : U) :
    π (List.ofFn fun r => e r ^ m r).reverse.prod (a ⊗ₜ[k] v) =
      ρ₁ (List.ofFn fun r => e r ^ m r).reverse.prod a ⊗ₜ[k] v := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.reverse_cons, List.prod_append]
    simp only [List.prod_singleton, map_mul, Module.End.mul_apply]
    rw [pow_tmul_of_annihilates (hπ 0) (hv 0),
      ih (fun r => hπ r.succ) (fun r => hv r.succ)]

/-- A power of an element acting as a derivation of a tensor product is the power on the right
factor, up to tensors with lower powers on the right. -/
theorem pow_tmul_sub_mem_span {x : A}
    (hπ : ∀ a b, π x (a ⊗ₜ[k] b) = ρ₁ x a ⊗ₜ[k] b + a ⊗ₜ[k] ρ₂ x b) (t : ℕ) (a : U) (b : V) :
    π (x ^ t) (a ⊗ₜ[k] b) - a ⊗ₜ[k] ρ₂ (x ^ t) b ∈
      Submodule.span k {z | ∃ a' s, s < t ∧ z = a' ⊗ₜ[k] ρ₂ (x ^ s) b} := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h : π (x ^ (t + 1)) (a ⊗ₜ[k] b) - a ⊗ₜ[k] ρ₂ (x ^ (t + 1)) b =
        π x (π (x ^ t) (a ⊗ₜ[k] b) - a ⊗ₜ[k] ρ₂ (x ^ t) b) + ρ₁ x a ⊗ₜ[k] ρ₂ (x ^ t) b := by
      rw [pow_succ', map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, map_sub, hπ]
      abel
    rw [h]
    have hle : Submodule.span k {z | ∃ a' s, s < t ∧ z = a' ⊗ₜ[k] ρ₂ (x ^ s) b} ≤
        (Submodule.span k {z | ∃ a' s, s < t + 1 ∧ z = a' ⊗ₜ[k] ρ₂ (x ^ s) b}).comap (π x) := ?_
    exact add_mem (hle ih) (Submodule.subset_span ⟨_, t, t.lt_succ_self, rfl⟩)
    rw [Submodule.span_le]
    rintro _ ⟨a', s, hs, rfl⟩
    simp only [Submodule.comap_coe, Set.mem_preimage, SetLike.mem_coe, hπ]
    refine add_mem (Submodule.subset_span ⟨_, s, hs.trans t.lt_succ_self, rfl⟩)
      (Submodule.subset_span ⟨a', s + 1, by omega, ?_⟩)
    rw [pow_succ', map_mul, Module.End.mul_apply]

/-- An ordered monomial in elements acting as derivations of a tensor product is the monomial on
the right factor, up to tensors with monomials of smaller total exponent on the right. -/
theorem powProd_tmul_sub_mem_span {n : ℕ} {f : Fin n → A}
    (hπ : ∀ r a b, π (f r) (a ⊗ₜ[k] b) = ρ₁ (f r) a ⊗ₜ[k] b + a ⊗ₜ[k] ρ₂ (f r) b)
    (m : Fin n → ℕ) (a : U) (b : V) :
    π (List.ofFn fun r => f r ^ m r).reverse.prod (a ⊗ₜ[k] b) -
        a ⊗ₜ[k] ρ₂ (List.ofFn fun r => f r ^ m r).reverse.prod b ∈
      Submodule.span k {z | ∃ (a' : U) (p : Fin n → ℕ), ∑ r, p r < ∑ r, m r ∧
        z = a' ⊗ₜ[k] ρ₂ (List.ofFn fun r => f r ^ p r).reverse.prod b} := by
  induction n generalizing a b with
  | zero => simp
  | succ n ih =>
    set S := Submodule.span k {z | ∃ (a' : U) (p : Fin (n + 1) → ℕ), ∑ r, p r < ∑ r, m r ∧
      z = a' ⊗ₜ[k] ρ₂ (List.ofFn fun r => f r ^ p r).reverse.prod b}
    -- the monomial of `Fin.cons s p` is the tail monomial of `p` times `f 0 ^ s`
    have key : ∀ (a' : U) (s : ℕ) (p : Fin n → ℕ), s + ∑ r, p r < ∑ r, m r →
        a' ⊗ₜ[k] ρ₂ (List.ofFn fun r => f r.succ ^ p r).reverse.prod (ρ₂ (f 0 ^ s) b) ∈ S := by
      intro a' s p hp
      refine Submodule.subset_span ⟨a', Fin.cons s p, by simpa [Fin.sum_univ_succ] using hp, ?_⟩
      simp [List.ofFn_succ, List.prod_append]
    -- the tail monomial maps tensors of lower degree in `f 0` into the span
    have low : ∀ (a' : U) (s : ℕ), s ≤ m 0 →
        π (List.ofFn fun r => f r.succ ^ m r.succ).reverse.prod (a' ⊗ₜ[k] ρ₂ (f 0 ^ s) b) -
          a' ⊗ₜ[k] ρ₂ (List.ofFn fun r => f r.succ ^ m r.succ).reverse.prod (ρ₂ (f 0 ^ s) b)
            ∈ S := by
      intro a' s hs
      refine Submodule.span_le.mpr ?_
        (ih (fun r => hπ r.succ) (fun r => m r.succ) a' (ρ₂ (f 0 ^ s) b))
      rintro _ ⟨a'', p, hp, rfl⟩
      exact key a'' s p (by rw [Fin.sum_univ_succ]; omega)
    rw [List.ofFn_succ, List.reverse_cons, List.prod_append]
    simp only [List.prod_singleton, map_mul, Module.End.mul_apply]
    set G := π (List.ofFn fun r => f r.succ ^ m r.succ).reverse.prod
    have hlow : Submodule.span k {z | ∃ a' s, s < m 0 ∧ z = a' ⊗ₜ[k] ρ₂ (f 0 ^ s) b} ≤
        S.comap G := by
      rw [Submodule.span_le]
      rintro _ ⟨a', s, hs, rfl⟩
      have := add_mem (low a' s hs.le)
        (key a' s (fun r => m r.succ) (by rw [Fin.sum_univ_succ]; omega))
      simpa using this
    have h1 : G (π (f 0 ^ m 0) (a ⊗ₜ[k] b) - a ⊗ₜ[k] ρ₂ (f 0 ^ m 0) b) ∈ S :=
      hlow (pow_tmul_sub_mem_span (hπ 0) (m 0) a b)
    have := add_mem h1 (low a (m 0) le_rfl)
    rwa [map_sub, sub_add_sub_cancel] at this

/-- Raising operators shift an eigenvalue: if
`[h, e r] = c r • e r` and `h u = x • u` in a representation, then the monomial of exponents `m`
sends `u` to an eigenvector of eigenvalue `x + ∑ m r c r`. -/
theorem apply_powProd_of_eigen {n : ℕ} {e : Fin n → A} {h : A} {c : Fin n → k}
    (hc : ∀ r a, ρ₁ h (ρ₁ (e r) a) = ρ₁ (e r) (ρ₁ h a) + c r • ρ₁ (e r) a) {u : U} {x : k}
    (hu : ρ₁ h u = x • u) (m : Fin n → ℕ) :
    ρ₁ h (ρ₁ (List.ofFn fun r => e r ^ m r).reverse.prod u) =
      (x + ∑ r, (m r : k) * c r) • ρ₁ (List.ofFn fun r => e r ^ m r).reverse.prod u := by
  induction n generalizing u x with
  | zero => simpa using hu
  | succ n ih =>
    have h0 : ∀ t : ℕ, ρ₁ h (ρ₁ (e 0 ^ t) u) = (x + (t : k) * c 0) • ρ₁ (e 0 ^ t) u := by
      intro t
      induction t with
      | zero => simpa using hu
      | succ t iht =>
        rw [pow_succ', map_mul, Module.End.mul_apply, hc, iht, map_smul, ← add_smul]
        congr 1
        push_cast
        ring
    rw [List.ofFn_succ, List.reverse_cons, List.prod_append]
    simp only [List.prod_singleton, map_mul, Module.End.mul_apply]
    rw [ih (fun r => hc r.succ) (h0 (m 0)), Fin.sum_univ_succ, add_assoc]

/-- A product of powers of elements with the eigenvector `w` acts on `w` by the product of the
powers of the eigenvalues. -/
theorem prod_map_pow_apply_of_eigen {I : Type*} {W : Type*} [AddCommGroup W] [Module k W]
    (ρ : A →ₐ[k] Module.End k W) {h : I → A} {x : I → k} {w : W}
    (hw : ∀ i, ρ (h i) w = x i • w) (κ : I → ℕ) (l : List I) :
    ρ (l.map fun i => h i ^ κ i).prod w = (l.map fun i => x i ^ κ i).prod • w := by
  have hp : ∀ i (t : ℕ), ρ (h i ^ t) w = x i ^ t • w := by
    intro i t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ', map_mul, Module.End.mul_apply, ih, map_smul, hw, smul_smul, ← pow_succ]
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply, ih, map_smul, hp,
      smul_smul, List.map_cons, List.prod_cons, mul_comm]

/-- The ordered monomial `κ` in elements `h i` acting as derivations acts on
`a ⊗ v`, for eigenvectors `a` and `v`, by the monomial `κ` in the sum of their weights. -/
theorem prod_map_pow_tmul_of_eigen {I : Type*} [Fintype I] {h : I → A}
    (hπ : ∀ i a b, π (h i) (a ⊗ₜ[k] b) = ρ₁ (h i) a ⊗ₜ[k] b + a ⊗ₜ[k] ρ₂ (h i) b) {a : U} {v : V}
    {x y : I → k} (ha : ∀ i, ρ₁ (h i) a = x i • a) (hv : ∀ i, ρ₂ (h i) v = y i • v) (κ : I →₀ ℕ) :
    π (Finset.univ.toList.map fun i => h i ^ κ i).prod (a ⊗ₜ[k] v) =
      (κ.prod fun i t => (x i + y i) ^ t) • (a ⊗ₜ[k] v) := by
  have hw : ∀ i, π (h i) (a ⊗ₜ[k] v) = (x i + y i) • (a ⊗ₜ[k] v) := by
    intro i
    rw [hπ, ha, hv, add_smul, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  rw [prod_map_pow_apply_of_eigen π hw, Finset.prod_map_toList,
    Finsupp.prod_fintype _ _ fun i => pow_zero _]

/-- Independence of the monomials `f ^ m h ^ κ e ^ n` as operators on a family of tensor products
`U s ⊗ V s` on which the `f r`, `e r` act as derivations: `v s` is killed by the `e r`, the
monomial `hpow κ` acts on `e ^ n u ⊗ v` by the monomial `κ` in the weight `x s + wt n`, and for
finitely many exponents the `f ^ p v` and the `e ^ p u` are independent for weights filling a
product of infinite sets. -/
theorem linearIndependent_tensor_monomials {I S : Type*} {nf ne : ℕ} {f : Fin nf → A}
    {e : Fin ne → A} {hpow : (I →₀ ℕ) → A} {U V : S → Type*} [∀ s, AddCommGroup (U s)]
    [∀ s, Module k (U s)] [∀ s, AddCommGroup (V s)] [∀ s, Module k (V s)]
    {ρ₁ : ∀ s, A →ₐ[k] Module.End k (U s)} {ρ₂ : ∀ s, A →ₐ[k] Module.End k (V s)}
    {π : ∀ s, A →ₐ[k] Module.End k (U s ⊗[k] V s)} {u : ∀ s, U s} {v : ∀ s, V s}
    {x : S → I → k} {wt : (Fin ne → ℕ) → I → k}
    (hf : ∀ s r a b, π s (f r) (a ⊗ₜ[k] b) = ρ₁ s (f r) a ⊗ₜ[k] b + a ⊗ₜ[k] ρ₂ s (f r) b)
    (he : ∀ s r a b, π s (e r) (a ⊗ₜ[k] b) = ρ₁ s (e r) a ⊗ₜ[k] b + a ⊗ₜ[k] ρ₂ s (e r) b)
    (hev : ∀ s r, ρ₂ s (e r) (v s) = 0)
    (hh : ∀ s n (κ : I →₀ ℕ),
      π s (hpow κ) (ρ₁ s (List.ofFn fun r => e r ^ n r).reverse.prod (u s) ⊗ₜ[k] v s) =
        (κ.prod fun i t => (x s i + wt n i) ^ t) •
          (ρ₁ s (List.ofFn fun r => e r ^ n r).reverse.prod (u s) ⊗ₜ[k] v s))
    (hfam : ∀ (P : Finset (Fin nf → ℕ)) (Q : Finset (Fin ne → ℕ)),
      ∃ Z : I → Set k, (∀ i, (Z i).Infinite) ∧ ∀ y ∈ Set.pi Set.univ Z, ∃ s, x s = y ∧
        LinearIndependent k
          (fun p : P => ρ₂ s (List.ofFn fun r => f r ^ p.1 r).reverse.prod (v s)) ∧
        LinearIndependent k
          (fun p : Q => ρ₁ s (List.ofFn fun r => e r ^ p.1 r).reverse.prod (u s))) :
    LinearIndependent k
      fun (σ : (Fin nf → ℕ) × (I →₀ ℕ) × (Fin ne → ℕ)) (s : S) =>
        π s ((List.ofFn fun r => f r ^ σ.1 r).reverse.prod * hpow σ.2.1 *
          (List.ofFn fun r => e r ^ σ.2.2 r).reverse.prod) (u s ⊗ₜ[k] v s) := by
  classical
  rw [linearIndependent_iff']
  intro T g hg σ₁ hσ₁
  by_contra hne
  obtain ⟨σ₀, hσ₀, hmax⟩ := (T.filter fun σ => g σ ≠ 0).exists_max_image
    (fun σ => ∑ r, σ.1 r) ⟨σ₁, Finset.mem_filter.mpr ⟨hσ₁, hne⟩⟩
  rw [Finset.mem_filter] at hσ₀
  let P : Finset (Fin nf → ℕ) :=
    Fintype.piFinset fun _ => Finset.range ((∑ r, σ₀.1 r) + 1)
  have hP : ∀ p : Fin nf → ℕ, ∑ r, p r ≤ ∑ r, σ₀.1 r → p ∈ P := by
    intro p hp
    refine Fintype.mem_piFinset.mpr fun r => Finset.mem_range.mpr ?_
    have := Finset.single_le_sum (f := p) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    omega
  obtain ⟨Z, hZ, hs⟩ := hfam P (T.image fun σ => σ.2.2)
  let T₀ := T.filter fun σ => σ.1 = σ₀.1 ∧ σ.2.2 = σ₀.2.2
  let poly : MvPolynomial I k := ∑ σ ∈ T₀, MvPolynomial.monomial σ.2.1 (g σ)
  -- the polynomial of the top exponents vanishes on the shifted weights
  have hzero : poly = 0 := by
    refine MvPolynomial.funext_set (fun i => (fun z => z + wt σ₀.2.2 i) '' Z i)
      (fun i => (hZ i).image (add_left_injective _).injOn) fun y hy => ?_
    choose z hz hzy using fun i => hy i (Set.mem_univ i)
    obtain ⟨s, hxs, hiP, hiQ⟩ := hs z fun i _ => hz i
    -- a functional reading off the coefficient of the top monomial
    obtain ⟨φ, hφ⟩ := LinearMap.exists_extend
      ((Finsupp.lapply ⟨σ₀.1, hP _ le_rfl⟩).comp hiP.repr)
    have hφp : ∀ (p : Fin nf → ℕ), ∑ r, p r ≤ ∑ r, σ₀.1 r →
        φ (ρ₂ s (List.ofFn fun r => f r ^ p r).reverse.prod (v s)) =
          if p = σ₀.1 then 1 else 0 := by
      intro p hp
      have h := LinearMap.congr_fun hφ ⟨_, Submodule.subset_span ⟨⟨p, hP p hp⟩, rfl⟩⟩
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hiP.repr_eq_single ⟨p, hP p hp⟩ _ rfl,
        Finsupp.lapply_apply, Finsupp.single_apply, Submodule.subtype_apply] at h
      simpa using h
    let Φ : U s ⊗[k] V s →ₗ[k] U s :=
      (TensorProduct.rid k (U s)).toLinearMap.comp (LinearMap.lTensor (U s) φ)
    have hterm : ∀ σ ∈ T, g σ • Φ (π s ((List.ofFn fun r => f r ^ σ.1 r).reverse.prod *
          hpow σ.2.1 * (List.ofFn fun r => e r ^ σ.2.2 r).reverse.prod) (u s ⊗ₜ[k] v s)) =
        if σ.1 = σ₀.1 then
          (g σ * σ.2.1.prod fun i t => (z i + wt σ.2.2 i) ^ t) •
            ρ₁ s (List.ofFn fun r => e r ^ σ.2.2 r).reverse.prod (u s)
        else 0 := by
      intro σ hσ
      by_cases hgσ : g σ = 0
      · simp [hgσ]
      have hdeg := hmax σ (Finset.mem_filter.mpr ⟨hσ, hgσ⟩)
      set X := ρ₁ s (List.ofFn fun r => e r ^ σ.2.2 r).reverse.prod (u s)
      have hker : Submodule.span k {w | ∃ (a' : U s) (p : Fin nf → ℕ),
          ∑ r, p r < ∑ r, σ.1 r ∧
            w = a' ⊗ₜ[k] ρ₂ s (List.ofFn fun r => f r ^ p r).reverse.prod (v s)} ≤
          LinearMap.ker Φ := by
        rw [Submodule.span_le]
        rintro _ ⟨a', p, hp, rfl⟩
        have hp0 : p ≠ σ₀.1 := by rintro rfl; omega
        simp [Φ, hφp p (by omega), hp0]
      have hΦ := LinearMap.mem_ker.mp (hker (powProd_tmul_sub_mem_span (hf s) σ.1 X (v s)))
      rw [map_sub, sub_eq_zero] at hΦ
      rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
        powProd_tmul_of_annihilates (he s) (hev s), hh, map_smul, map_smul, hΦ, hxs]
      have hval := hφp σ.1 hdeg
      split_ifs at hval ⊢ <;> simp [Φ, hval, X, smul_smul]
    have h0 : ∑ σ ∈ T with σ.1 = σ₀.1,
        (g σ * σ.2.1.prod fun i t => (z i + wt σ.2.2 i) ^ t) •
          ρ₁ s (List.ofFn fun r => e r ^ σ.2.2 r).reverse.prod (u s) = 0 := by
      rw [Finset.sum_filter, ← Finset.sum_congr rfl hterm]
      have := congrArg Φ (congrFun hg s)
      simpa [map_sum, map_smul] using this
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ => σ.2.2)
      (t := T.image fun σ => σ.2.2)
      (fun σ hσ => Finset.mem_image_of_mem _ (Finset.mem_filter.mp hσ).1)] at h0
    have h1 : ∀ n ∈ T.image (fun σ => σ.2.2),
        ∑ σ ∈ (T.filter fun σ => σ.1 = σ₀.1) with σ.2.2 = n,
          (g σ * σ.2.1.prod fun i t => (z i + wt σ.2.2 i) ^ t) •
            ρ₁ s (List.ofFn fun r => e r ^ σ.2.2 r).reverse.prod (u s) =
        (∑ σ ∈ T with σ.1 = σ₀.1 ∧ σ.2.2 = n,
          g σ * σ.2.1.prod fun i t => (z i + wt n i) ^ t) •
            ρ₁ s (List.ofFn fun r => e r ^ n r).reverse.prod (u s) := by
      intro n _
      rw [Finset.sum_smul, Finset.filter_filter]
      exact Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2.2]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_coe_sort] at h0
    have h2 := Fintype.linearIndependent_iff.mp hiQ _ h0
      ⟨σ₀.2.2, Finset.mem_image_of_mem _ hσ₀.1⟩
    simpa [poly, T₀, map_sum, MvPolynomial.eval_monomial, ← hzy] using h2
  have hcoeff : poly.coeff σ₀.2.1 = g σ₀ := by
    simp only [poly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single σ₀, if_pos rfl]
    · intro σ hσ hσne
      refine if_neg fun h => hσne ?_
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hσ
      exact Prod.ext h1 (Prod.ext h h2)
    · exact fun h => absurd (Finset.mem_filter.mpr ⟨hσ₀.1, rfl, rfl⟩) h
  exact hσ₀.2 (by simpa [hzero] using hcoeff.symm)

end Canon.FormalQuantumGroup

end
