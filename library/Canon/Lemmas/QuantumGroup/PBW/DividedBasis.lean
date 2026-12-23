/-
The PBW bases in divided powers of a quantized enveloping algebra and of its even part.
-/
import Canon.Lemmas.QuantumGroup.GenericParameter
import Canon.Lemmas.QuantumGroup.PBW.Assembly
import Canon.Lemmas.QuantumGroup.PBW.Rescaling
import Canon.QuantumGroup.EvenPart
import Canon.QuantumGroup.RootLattice
import Canon.RootSystem.ReducedWord

/-!
# PBW bases in divided powers, and the even part

Let `(f_n)` be a basis of the negative part `U⁻` of a quantized enveloping algebra `U` made of
homogeneous elements, `f_n` of degree `-wt n`, and let `(e_m)` be a basis of the positive part
`U⁺`.  By the triangular decomposition the products `f_n K_μ e_m` form a basis of `U`; shifting
`μ` by `wt n` the products `f_n K_(wt n) K_γ e_m` form a basis too
(`Uq.exists_basis_mul_K_mul_K_mul`), and those with `K_γ ^ 2` in place of `K_γ` form a basis of
the even part of `U` (`Uq.exists_basis_evenPart`), for the root lattice and `2 ≠ 0`.

For the even part two facts are used.  A homogeneous element `x` of `U⁻` of degree `-μ` is a
combination of products of the `F i` with degrees adding up to `-μ`, so `x K_μ` is, up to powers
of `q`, a combination of products of the `F i K_i` (`Uq.mul_K_mem_evenPart`).  And for every
additive map `s` from the lattice to `ℤ` there is an algebra endomorphism of `U` fixing the
`E i` and multiplying `F i` and `K μ` by the signs `(-1) ^ s α_i` and `(-1) ^ s μ`
(`Uq.exists_algHom_sign`); it fixes the even part and multiplies `f_n K_(wt n) K_γ e_m` by
`(-1) ^ s γ`, so an element of the even part has no coordinate at a `γ` outside `2Λ`.

The ordered monomials in the divided powers of the root vectors of a word differ from the
ordered monomials in their powers by products of inverse quantum factorials
(`pbwDividedE_eq_smul`, `pbwDividedF_eq_smul`), which are units when `q` is not a root of unity;
so bases of ordered monomials give the bases of Habiro and Lê in divided powers
(`Uq.pbw_basis_dividedPowers_of_linearIndependent`).
-/

namespace QuantumGroup

section monomials

variable {I : Type*} [DecidableEq I] {k : Type*} [CommRing k] {B : Type*} [Ring B] [Algebra k B]

/-- A product, in decreasing order, of multiples `a r • x r` is the product of the scalars times
the product of the `x r`. -/
theorem prod_reverse_ofFn_smul {t : ℕ} (a : Fin t → k) (x : Fin t → B) :
    (List.ofFn fun r => a r • x r).reverse.prod = (∏ r, a r) • (List.ofFn x).reverse.prod := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton, ih,
      List.ofFn_succ (f := x), List.reverse_cons, List.prod_append, List.prod_singleton,
      Fin.prod_univ_succ, smul_mul_smul_comm, mul_comm]

/-- The ordered monomial in the divided powers of the root vectors `f_r` of a word is the
ordered monomial in their powers, divided by the quantum factorials. -/
theorem pbwDividedF_eq_smul (v : kˣ) (C : CartanDatum I) (e f g ginv : I → B) (w : List I)
    (m : Fin w.length → ℕ) :
    pbwDividedF v C e f g ginv w m =
      (∏ r, Ring.inverse (qFactorial (v ^ C.d (w.get r)) (m r))) •
        pbwMonomialF v C e f g ginv w m :=
  prod_reverse_ofFn_smul _ _

/-- The ordered monomial in the divided powers of the root vectors `e_r` of a word is the
monomial in their powers, in decreasing order, divided by the quantum factorials. -/
theorem pbwDividedE_eq_smul (v : kˣ) (C : CartanDatum I) (e f g ginv : I → B) (w : List I)
    (n : Fin w.length → ℕ) :
    pbwDividedE v C e f g ginv w n =
      (∏ r, Ring.inverse (qFactorial (v ^ C.d (w.get r)) (n r))) •
        (List.ofFn fun r => rootVectorE v C (e := e) (f := f) (g := g) (ginv := ginv) w r ^
          n r).reverse.prod :=
  prod_reverse_ofFn_smul _ _

end monomials

section units

variable {k : Type*} [Field k] {M : Type*} [AddCommGroup M] [Module k M]

/-- Rescaling the members of a family by nonzero scalars changes neither its linear independence
nor its span. -/
theorem linearIndependent_and_span_of_eq_smul {ι : Type*} {x y : ι → M} (c : ι → k)
    (hc : ∀ i, c i ≠ 0) (h : ∀ i, y i = c i • x i) (hx : LinearIndependent k x) :
    LinearIndependent k y ∧
      Submodule.span k (Set.range y) = Submodule.span k (Set.range x) := by
  refine ⟨?_, le_antisymm ?_ ?_⟩
  · have h1 := hx.units_smul fun i => Units.mk0 (c i) (hc i)
    have h2 : ((fun i => Units.mk0 (c i) (hc i)) • x) = y := funext fun i => (h i).symm
    rwa [h2] at h1
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [h i]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have h3 : x i = (c i)⁻¹ • y i := by rw [h i, smul_smul, inv_mul_cancel₀ (hc i), one_smul]
    rw [h3]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end units

namespace Uq

section sign

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]
variable {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I} {R : LatticeDatum C Λ}

/-- The square of a sign `(-1) ^ n` is `1`. -/
theorem neg_one_zpow_mul_self (n : ℤ) :
    (((-1 : kˣ) ^ n : kˣ) : k) * (((-1 : kˣ) ^ n : kˣ) : k) = 1 := by
  rw [← Units.val_mul, ← mul_zpow, neg_mul_neg, one_mul, one_zpow, Units.val_one]

/-- For every additive map `s` from the lattice to the integers there is an algebra endomorphism
of `U_q(𝔤)` with `E_j ↦ E_j`, `F_j ↦ (-1) ^ s α_j F_j` and `K_μ ↦ (-1) ^ s μ K_μ`. -/
theorem exists_algHom_sign (s : Λ →+ ℤ) :
    ∃ Ψ : Uq k q R →ₐ[k] Uq k q R, (∀ j, Ψ (E k q R j) = E k q R j) ∧
      (∀ j, Ψ (F k q R j) = (((-1 : kˣ) ^ s (R.root j) : kˣ) : k) • F k q R j) ∧
      ∀ μ, Ψ (K k q R μ) = (((-1 : kˣ) ^ s μ : kˣ) : k) • K k q R μ := by
  refine ⟨lift (E k q R) (fun j => (((-1 : kˣ) ^ s (R.root j) : kˣ) : k) • F k q R j)
    (fun μ => (((-1 : kˣ) ^ s μ : kˣ) : k) • K k q R μ) ?_ (fun μ ν => ?_) (fun μ i => ?_)
    (fun μ i => ?_) (fun i => ?_) (fun i j hij => ?_) (fun i j hij => ?_) (fun i j hij => ?_),
    fun j => lift_E .., fun j => lift_F .., fun μ => lift_K ..⟩
  · rw [map_zero, zpow_zero, Units.val_one, one_smul, K_zero]
  · rw [smul_mul_smul_comm, K_mul_K, map_add, zpow_add, Units.val_mul]
  · rw [smul_mul_assoc, K_mul_E, mul_smul_comm, smul_comm]
  · rw [smul_mul_smul_comm, K_mul_F, smul_mul_smul_comm, smul_comm, mul_comm]
  · rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, E_mul_F_sub, map_neg, zpow_neg, ← inv_zpow,
      inv_neg_one, ← smul_sub, smul_comm]
  · rw [mul_smul_comm, smul_mul_assoc, E_mul_F_comm hij]
  · exact qSerre_E hij
  · rw [qSerre_smul_smul, qSerre_F hij, smul_zero]

/-- A product of generators `F i` is homogeneous, of degree minus the sum of the simple roots of
its factors. -/
theorem prod_F_mem_gradedPart (l : List I) :
    (l.map (F k q R)).prod ∈ gradedPart k q R (-(l.map R.root).sum) := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.sum_nil, neg_zero]
    exact SetLike.GradedOne.one_mem
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, neg_add]
    exact SetLike.mul_mem_graded (F_mem_gradedPart k q R i) ih

/-- The negative part is spanned by the products of the generators `F i`. -/
theorem negPart_le_span_prod_F :
    Subalgebra.toSubmodule (negPart k q R) ≤
      Submodule.span k (Set.range fun l : List I => (l.map (F k q R)).prod) := by
  unfold negPart
  rw [Algebra.adjoin_eq_span]
  refine Submodule.span_mono fun x hx => ?_
  obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hx
  have key : ∀ l : List (Uq k q R), (∀ y ∈ l, y ∈ Set.range (F k q R)) →
      ∃ l' : List I, l'.map (F k q R) = l := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨[], rfl⟩
    | cons a l ih =>
      intro h
      obtain ⟨i, rfl⟩ := h a List.mem_cons_self
      obtain ⟨l', rfl⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
      exact ⟨i :: l', rfl⟩
  obtain ⟨l', rfl⟩ := key l hl
  exact ⟨l', rfl⟩

/-- A homogeneous element of the negative part of degree `-μ` is a combination of products of
generators `F i` whose simple roots add up to `μ`. -/
theorem mem_span_prod_F_of_mem_gradedPart {μ : Λ} {x : Uq k q R} (hx : x ∈ negPart k q R)
    (hμ : x ∈ gradedPart k q R (-μ)) :
    x ∈ Submodule.span k
      {y | ∃ l : List I, (l.map R.root).sum = μ ∧ y = (l.map (F k q R)).prod} := by
  classical
  have key : ∀ z ∈ Submodule.span k (Set.range fun l : List I => (l.map (F k q R)).prod),
      degreeProj k q R (-μ) z ∈ Submodule.span k
        {y | ∃ l : List I, (l.map R.root).sum = μ ∧ y = (l.map (F k q R)).prod} := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨l, rfl⟩ := hy
      rw [degreeProj_of_mem k q R (prod_F_mem_gradedPart l)]
      split_ifs with h
      · exact Submodule.subset_span ⟨l, neg_injective h, rfl⟩
      · exact zero_mem _
    | zero => rw [map_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | smul a y _ hy => rw [map_smul]; exact Submodule.smul_mem _ _ hy
  have h1 := key x (negPart_le_span_prod_F (k := k) (q := q) (R := R) hx)
  rwa [degreeProj_of_mem k q R hμ, if_pos rfl] at h1

/-- The product of generators `F i` along a list, times the `K` of the sum of their simple
roots, lies in the even part: it is a power of `q` times the product of the `F i * K_i`. -/
theorem prod_F_mul_K_mem_evenPart (l : List I) :
    (l.map (F k q R)).prod * K k q R (l.map R.root).sum ∈ evenPart k q R := by
  induction l using List.reverseRecOn with
  | nil =>
    rw [List.map_nil, List.prod_nil, List.map_nil, List.sum_nil, K_zero, one_mul]
    exact one_mem _
  | append_singleton l i ih =>
    have h : F k q R i * K k q R (l.map R.root).sum =
        ((q ^ R.pairing i (l.map R.root).sum : kˣ) : k) •
          (K k q R (l.map R.root).sum * F k q R i) := by
      rw [K_mul_F, smul_smul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
        Units.val_one, one_smul]
    have h3 : (l.map (F k q R)).prod * F k q R i *
        (K k q R (l.map R.root).sum * K k q R (R.root i)) =
        ((q ^ R.pairing i (l.map R.root).sum : kˣ) : k) •
          ((l.map (F k q R)).prod * K k q R (l.map R.root).sum *
            (F k q R i * K k q R (R.root i))) := by
      rw [mul_assoc, ← mul_assoc (F k q R i), h, smul_mul_assoc, mul_smul_comm, mul_assoc,
        mul_assoc]
    rw [List.map_append, List.prod_append, List.map_append, List.sum_append, List.map_singleton,
      List.prod_singleton, List.map_singleton, List.sum_singleton, ← K_mul_K, h3]
    exact Subalgebra.smul_mem _ (mul_mem ih (Algebra.subset_adjoin
      (Or.inl (Or.inr ⟨i, rfl⟩)))) _

/-- For a homogeneous element `x` of the negative part of degree `-μ`, the product `x K_μ` lies
in the even part. -/
theorem mul_K_mem_evenPart {μ : Λ} {x : Uq k q R} (hx : x ∈ negPart k q R)
    (hμ : x ∈ gradedPart k q R (-μ)) : x * K k q R μ ∈ evenPart k q R := by
  have key : ∀ z ∈ Submodule.span k
      {y | ∃ l : List I, (l.map R.root).sum = μ ∧ y = (l.map (F k q R)).prod},
      z * K k q R μ ∈ evenPart k q R := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨l, rfl, rfl⟩ := hy
      exact prod_F_mul_K_mem_evenPart l
    | zero => rw [zero_mul]; exact zero_mem _
    | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
    | smul a y _ hy => rw [smul_mul_assoc]; exact Subalgebra.smul_mem _ hy _
  exact key x (mem_span_prod_F_of_mem_gradedPart hx hμ)

/-- The positive part lies in the even part. -/
theorem posPart_le_evenPart : posPart k q R ≤ evenPart k q R :=
  Algebra.adjoin_mono fun _ hx => Or.inl (Or.inl hx)

variable (Ψ : Uq k q R →ₐ[k] Uq k q R) (s : Λ →+ ℤ)

/-- An algebra endomorphism multiplying every `F i` by the sign `(-1) ^ s α_i` multiplies a
homogeneous element of the negative part of degree `-μ` by `(-1) ^ s μ`. -/
theorem map_eq_sign_smul_of_mem_negPart
    (hF : ∀ j, Ψ (F k q R j) = (((-1 : kˣ) ^ s (R.root j) : kˣ) : k) • F k q R j) {μ : Λ}
    {x : Uq k q R} (hx : x ∈ negPart k q R) (hμ : x ∈ gradedPart k q R (-μ)) :
    Ψ x = (((-1 : kˣ) ^ s μ : kˣ) : k) • x := by
  have key : ∀ l : List I, Ψ (l.map (F k q R)).prod =
      (((-1 : kˣ) ^ s (l.map R.root).sum : kˣ) : k) • (l.map (F k q R)).prod := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, map_mul, hF, ih, smul_mul_smul_comm, List.map_cons,
        List.sum_cons, map_add, zpow_add, Units.val_mul]
  have key' : ∀ z ∈ Submodule.span k
      {y | ∃ l : List I, (l.map R.root).sum = μ ∧ y = (l.map (F k q R)).prod},
      Ψ z = (((-1 : kˣ) ^ s μ : kˣ) : k) • z := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨l, rfl, rfl⟩ := hy
      exact key l
    | zero => rw [map_zero, smul_zero]
    | add y z _ _ hy hz => rw [map_add, hy, hz, smul_add]
    | smul a y _ hy => rw [map_smul, hy, smul_comm]
  exact key' x (mem_span_prod_F_of_mem_gradedPart hx hμ)

/-- An algebra endomorphism fixing every `E i` fixes the positive part. -/
theorem map_eq_self_of_mem_posPart (hE : ∀ j, Ψ (E k q R j) = E k q R j) {x : Uq k q R}
    (hx : x ∈ posPart k q R) : Ψ x = x := by
  have h : posPart k q R ≤ AlgHom.equalizer Ψ (AlgHom.id k (Uq k q R)) :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hE i)
  exact h hx

/-- An algebra endomorphism fixing the `E i` and multiplying `F i` and `K μ` by the signs
`(-1) ^ s α_i` and `(-1) ^ s μ` fixes the even part. -/
theorem map_eq_self_of_mem_evenPart (hE : ∀ j, Ψ (E k q R j) = E k q R j)
    (hF : ∀ j, Ψ (F k q R j) = (((-1 : kˣ) ^ s (R.root j) : kˣ) : k) • F k q R j)
    (hK : ∀ μ, Ψ (K k q R μ) = (((-1 : kˣ) ^ s μ : kˣ) : k) • K k q R μ) {x : Uq k q R}
    (hx : x ∈ evenPart k q R) : Ψ x = x := by
  have h : evenPart k q R ≤ AlgHom.equalizer Ψ (AlgHom.id k (Uq k q R)) := by
    refine Algebra.adjoin_le ?_
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩)
    · exact hE i
    · show Ψ (F k q R i * K k q R (R.root i)) = F k q R i * K k q R (R.root i)
      rw [map_mul, hF, hK, smul_mul_smul_comm, neg_one_zpow_mul_self, one_smul]
    · show Ψ (K k q R μ ^ 2) = K k q R μ ^ 2
      rw [map_pow, hK, sq, sq, smul_mul_smul_comm, neg_one_zpow_mul_self, one_smul]
  exact h hx

end sign

section bases

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]
variable {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I} {R : LatticeDatum C Λ}

/-- **A basis of `U_q(𝔤)` with shifted torus part.**  If `(f_n)` is a basis of the negative part
and `(e_m)` a basis of the positive part, then for every family `wt n` of elements of the
lattice the products `f_n K_(wt n) K_γ e_m` form a basis of `U_q(𝔤)`. -/
theorem exists_basis_mul_K_mul_K_mul {ι κ : Type*} (e : ι → Uq k q R) (f : κ → Uq k q R)
    (wt : κ → Λ) (he : LinearIndependent k e)
    (hes : Submodule.span k (Set.range e) = Subalgebra.toSubmodule (posPart k q R))
    (hf : LinearIndependent k f)
    (hfs : Submodule.span k (Set.range f) = Subalgebra.toSubmodule (negPart k q R)) :
    ∃ b : Module.Basis (κ × ι × Λ) k (Uq k q R),
      ∀ n m γ, b (n, m, γ) = f n * K k q R (wt n) * K k q R γ * e m := by
  obtain ⟨-, -, b, hb⟩ := exists_basis_of_span_eq k q R e f he hes hf hfs
  let σ : κ × Λ × ι ≃ κ × ι × Λ :=
    { toFun := fun p => (p.1, p.2.2, p.2.1 - wt p.1)
      invFun := fun p => (p.1, wt p.1 + p.2.2, p.2.1)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  refine ⟨b.reindex σ, fun n m γ => ?_⟩
  rw [Module.Basis.reindex_apply]
  show b (n, wt n + γ, m) = _
  rw [hb, ← K_mul_K, ← mul_assoc (f n)]

end bases

section even

variable {I : Type*} {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}

/-- **A basis of the even part.**  Let `2 ≠ 0` in `k`, let `(f_n)` be a basis of the negative
part of the quantum group of the root lattice made of homogeneous elements, `f_n` of degree
`-wt n`, and let `(e_m)` be a basis of the positive part.  Then the products
`f_n K_(wt n) K_γ ^ 2 e_m` form a basis of the even part. -/
theorem exists_basis_evenPart {ι κ : Type*} (h2 : (2 : k) ≠ 0)
    (e : ι → Uq k q (RootDatum.rootLattice C)) (f : κ → Uq k q (RootDatum.rootLattice C))
    (wt : κ → I →₀ ℤ) (he : LinearIndependent k e)
    (hes : Submodule.span k (Set.range e) =
      Subalgebra.toSubmodule (posPart k q (RootDatum.rootLattice C)))
    (hf : LinearIndependent k f)
    (hfs : Submodule.span k (Set.range f) =
      Subalgebra.toSubmodule (negPart k q (RootDatum.rootLattice C)))
    (hfg : ∀ n, f n ∈ gradedPart k q (RootDatum.rootLattice C) (-wt n)) :
    ∃ b : Module.Basis (κ × ι × (I →₀ ℤ)) k (evenPart k q (RootDatum.rootLattice C)),
      ∀ n m γ, (b (n, m, γ) : Uq k q (RootDatum.rootLattice C)) =
        f n * K k q (RootDatum.rootLattice C) (wt n) *
          K k q (RootDatum.rootLattice C) γ ^ 2 * e m := by
  classical
  obtain ⟨B, hB⟩ := exists_basis_mul_K_mul_K_mul e f wt he hes hf hfs
  have hfn : ∀ n, f n ∈ negPart k q (RootDatum.rootLattice C) := fun n => by
    have h : f n ∈ Subalgebra.toSubmodule (negPart k q (RootDatum.rootLattice C)) :=
      hfs ▸ Submodule.subset_span ⟨n, rfl⟩
    exact h
  have hem : ∀ m, e m ∈ posPart k q (RootDatum.rootLattice C) := fun m => by
    have h : e m ∈ Subalgebra.toSubmodule (posPart k q (RootDatum.rootLattice C)) :=
      hes ▸ Submodule.subset_span ⟨m, rfl⟩
    exact h
  let dbl : κ × ι × (I →₀ ℤ) → κ × ι × (I →₀ ℤ) := fun p => (p.1, p.2.1, p.2.2 + p.2.2)
  have hdbl : Function.Injective dbl := by
    rintro ⟨n, m, γ⟩ ⟨n', m', γ'⟩ h
    simp only [dbl, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, h3⟩ := h
    have h4 : γ = γ' := by
      ext i
      have h5 := DFunLike.congr_fun h3 i
      simp only [Finsupp.add_apply] at h5
      omega
    rw [h4]
  let v : κ × ι × (I →₀ ℤ) → Uq k q (RootDatum.rootLattice C) := fun p =>
    f p.1 * K k q (RootDatum.rootLattice C) (wt p.1) *
      K k q (RootDatum.rootLattice C) p.2.2 ^ 2 * e p.2.1
  have hv : v = B ∘ dbl := by
    funext ⟨n, m, γ⟩
    show _ = B (n, m, γ + γ)
    rw [hB, ← K_mul_K, ← sq]
  have hli : LinearIndependent k v := hv ▸ B.linearIndependent.comp dbl hdbl
  -- the sign endomorphisms act diagonally on the basis `B`
  have hsign : ∀ (i₀ : I) (z : Uq k q (RootDatum.rootLattice C)),
      z ∈ evenPart k q (RootDatum.rootLattice C) → ∀ p : κ × ι × (I →₀ ℤ),
        B.repr z p = (((-1 : kˣ) ^ p.2.2 i₀ : kˣ) : k) * B.repr z p := by
    intro i₀ z hz p
    obtain ⟨Ψ, hE, hF, hK⟩ := exists_algHom_sign (k := k) (q := q)
      (R := RootDatum.rootLattice C) (Finsupp.applyAddHom i₀)
    have hΨB : ∀ p' : κ × ι × (I →₀ ℤ),
        Ψ (B p') = (((-1 : kˣ) ^ p'.2.2 i₀ : kˣ) : k) • B p' := by
      rintro ⟨n, m, γ⟩
      rw [hB, map_mul, map_mul, map_mul, hK, hK,
        map_eq_sign_smul_of_mem_negPart Ψ (Finsupp.applyAddHom i₀) hF (hfn n) (hfg n),
        map_eq_self_of_mem_posPart Ψ hE (hem m), smul_mul_smul_comm, neg_one_zpow_mul_self,
        one_smul, mul_smul_comm, smul_mul_assoc]
      rfl
    have hlin : (Finsupp.lapply p ∘ₗ B.repr.toLinearMap) ∘ₗ Ψ.toLinearMap =
        (((-1 : kˣ) ^ p.2.2 i₀ : kˣ) : k) • (Finsupp.lapply p ∘ₗ B.repr.toLinearMap) := by
      refine B.ext fun p' => ?_
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearEquiv.coe_coe,
        Finsupp.lapply_apply, LinearMap.smul_apply, hΨB, map_smul, Module.Basis.repr_self,
        Finsupp.single_apply, smul_eq_mul]
      split_ifs with h
      · rw [h]
      · rw [mul_zero, mul_zero]
    have h3 := DFunLike.congr_fun hlin z
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearEquiv.coe_coe,
      Finsupp.lapply_apply, LinearMap.smul_apply, smul_eq_mul] at h3
    rw [map_eq_self_of_mem_evenPart Ψ (Finsupp.applyAddHom i₀) hE hF hK hz] at h3
    exact h3
  have hspan : Submodule.span k (Set.range v) =
      Subalgebra.toSubmodule (evenPart k q (RootDatum.rootLattice C)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨⟨n, m, γ⟩, rfl⟩
      show _ ∈ evenPart k q (RootDatum.rootLattice C)
      exact mul_mem (mul_mem (mul_K_mem_evenPart (hfn n) (hfg n))
        (Algebra.subset_adjoin (Or.inr ⟨γ, rfl⟩))) (posPart_le_evenPart (hem m))
    · intro z hz
      have hev : ∀ p : κ × ι × (I →₀ ℤ), B.repr z p ≠ 0 → ∀ i, Even (p.2.2 i) := by
        intro p hp i
        by_contra hodd
        rw [Int.not_even_iff_odd] at hodd
        have h3 := hsign i z hz p
        rw [hodd.neg_one_zpow, Units.val_neg, Units.val_one, neg_one_mul] at h3
        have h4 : (2 : k) * B.repr z p = 0 := by
          rw [two_mul]
          nth_rewrite 1 [h3]
          exact neg_add_cancel _
        exact hp ((mul_eq_zero.mp h4).resolve_left h2)
      rw [← B.linearCombination_repr z, Finsupp.linearCombination_apply]
      refine Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _ ?_
      have hp' := hev p (Finsupp.mem_support_iff.mp hp)
      refine Submodule.subset_span
        ⟨(p.1, p.2.1, Finsupp.mapRange (fun a : ℤ => a / 2) (by simp) p.2.2), ?_⟩
      rw [hv]
      show B (dbl _) = B p
      congr 1
      refine Prod.ext rfl (Prod.ext rfl ?_)
      ext i
      obtain ⟨r, hr⟩ := hp' i
      simp only [dbl, Finsupp.add_apply, Finsupp.mapRange_apply]
      omega
  obtain ⟨b, hb⟩ := exists_basis_subalgebra k (evenPart k q (RootDatum.rootLattice C)) v hli hspan
  exact ⟨b, fun n m γ => hb (n, m, γ)⟩

end even

section dividedPowers

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]
variable {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I} {R : LatticeDatum C Λ}

/-- A product, in decreasing order, of homogeneous elements is homogeneous of the sum of their
degrees. -/
theorem prod_reverse_ofFn_mem_gradedPart {t : ℕ} (x : Fin t → Uq k q R) (d : Fin t → Λ)
    (h : ∀ r, x r ∈ gradedPart k q R (d r)) :
    (List.ofFn x).reverse.prod ∈ gradedPart k q R (∑ r, d r) := by
  induction t with
  | zero =>
    simp only [List.ofFn_zero, List.reverse_nil, List.prod_nil, Finset.univ_eq_empty,
      Finset.sum_empty]
    exact SetLike.GradedOne.one_mem
  | succ t ih =>
    rw [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton,
      Fin.sum_univ_succ, add_comm]
    exact SetLike.mul_mem_graded (ih _ _ fun r => h r.succ) (h 0)

/-- If `q` is not a root of unity, no power `q ^ d` with `d ≠ 0` has an integer power equal to
`1` other than the trivial one. -/
theorem zpow_eq_one_of_pow_ne_one (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {d : ℕ} (hd : d ≠ 0)
    (n : ℤ) (h : (q ^ d) ^ n = 1) : n = 0 := by
  refine pow_zpow_eq_one q (fun n hn => ?_) hd n h
  by_contra hn0
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast] at hn
    exact hq m (by omega) hn
  · rw [zpow_neg, zpow_natCast, inv_eq_one] at hn
    exact hq m (by omega) hn

variable [DecidableEq I]

/-- If the root vectors `f_r` of a word are homogeneous of degrees `-γ_r`, the ordered monomial
`F^(m)` in their divided powers is homogeneous of degree `-∑ r, m r • γ_r`. -/
theorem pbwDividedF_mem_gradedPart (w : List I)
    (hFg : ∀ r : Fin w.length,
      rootVectorF q C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
          (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
          (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w r ∈
        gradedPart k q (RootDatum.rootLattice C) (-C.wordRoot w r))
    (m : Fin w.length → ℕ) :
    pbwDividedF q C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
        (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
        (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w m ∈
      gradedPart k q (RootDatum.rootLattice C) (-∑ r, m r • C.wordRoot w r) := by
  rw [pbwDividedF_eq_smul]
  refine Submodule.smul_mem _ _ ?_
  have h := prod_reverse_ofFn_mem_gradedPart (R := RootDatum.rootLattice C) _ _
    fun r => SetLike.pow_mem_graded (m r) (hFg r)
  simp only [smul_neg, Finset.sum_neg_distrib] at h
  exact h

/-- **The PBW bases in divided powers, from the PBW bases.**  Let `q` be not a root of unity and
`2 ≠ 0` in `k`, and let `w` be a word whose root vectors `f_r` are homogeneous of degrees
`-γ_r`, whose ordered monomials in the `f_r` are linearly independent and span `U⁻`, and whose
monomials in the `e_r`, in decreasing order, are linearly independent and span `U⁺`.  Then the
ordered monomial `F^(m)` in the divided powers of the `f_r` is homogeneous of degree
`-∑ r, m r • γ_r`, the elements `F^(m) K_m K_γ E^(n)` with `K_m = K (∑ r, m r • γ_r)` form a
basis of `U_q(𝔤)`, and the elements `F^(m) K_m K_γ ^ 2 E^(n)` form a basis of its even part. -/
theorem pbw_basis_dividedPowers_of_linearIndependent (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (h2 : (2 : k) ≠ 0) (w : List I)
    (hFg : ∀ r : Fin w.length,
      rootVectorF q C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
          (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
          (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w r ∈
        gradedPart k q (RootDatum.rootLattice C) (-C.wordRoot w r))
    (hE : LinearIndependent k (fun n : Fin w.length → ℕ =>
      (List.ofFn fun r => rootVectorE q C (E k q (RootDatum.rootLattice C))
        (F k q (RootDatum.rootLattice C))
        (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
        (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w r ^
          n r).reverse.prod))
    (hEs : Submodule.span k (Set.range fun n : Fin w.length → ℕ =>
      (List.ofFn fun r => rootVectorE q C (E k q (RootDatum.rootLattice C))
        (F k q (RootDatum.rootLattice C))
        (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
        (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w r ^
          n r).reverse.prod) =
      Subalgebra.toSubmodule (posPart k q (RootDatum.rootLattice C)))
    (hF : LinearIndependent k (pbwMonomialF q C (E k q (RootDatum.rootLattice C))
      (F k q (RootDatum.rootLattice C))
      (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
      (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w))
    (hFs : Submodule.span k (Set.range (pbwMonomialF q C (E k q (RootDatum.rootLattice C))
      (F k q (RootDatum.rootLattice C))
      (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
      (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w)) =
      Subalgebra.toSubmodule (negPart k q (RootDatum.rootLattice C))) :
    (∀ m : Fin w.length → ℕ,
      pbwDividedF q C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
          (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
          (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w m ∈
        gradedPart k q (RootDatum.rootLattice C) (-∑ r, m r • C.wordRoot w r)) ∧
    (∃ b : Module.Basis ((Fin w.length → ℕ) × (Fin w.length → ℕ) × (I →₀ ℤ)) k
        (Uq k q (RootDatum.rootLattice C)),
      ∀ (m n : Fin w.length → ℕ) (γ : I →₀ ℤ), b (m, n, γ) =
        pbwDividedF q C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
          (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
          (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w m *
        K k q (RootDatum.rootLattice C) (∑ r, m r • C.wordRoot w r) *
        K k q (RootDatum.rootLattice C) γ *
        pbwDividedE q C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
          (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
          (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w n) ∧
    ∃ b : Module.Basis ((Fin w.length → ℕ) × (Fin w.length → ℕ) × (I →₀ ℤ)) k
        (evenPart k q (RootDatum.rootLattice C)),
      ∀ (m n : Fin w.length → ℕ) (γ : I →₀ ℤ),
        (b (m, n, γ) : Uq k q (RootDatum.rootLattice C)) =
        pbwDividedF q C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
          (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
          (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w m *
        K k q (RootDatum.rootLattice C) (∑ r, m r • C.wordRoot w r) *
        K k q (RootDatum.rootLattice C) γ ^ 2 *
        pbwDividedE q C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
          (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
          (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w n := by
  let c : (Fin w.length → ℕ) → k := fun m =>
    ∏ r, Ring.inverse (qFactorial (q ^ C.d (w.get r)) (m r))
  have hc : ∀ m, c m ≠ 0 := fun m => by
    refine Finset.prod_ne_zero_iff.mpr fun r _ => ?_
    rw [Ring.inverse_eq_inv']
    exact inv_ne_zero (qFactorial_ne_zero _
      (zpow_eq_one_of_pow_ne_one hq (C.d_pos _).ne') _)
  let fD : (Fin w.length → ℕ) → Uq k q (RootDatum.rootLattice C) :=
    pbwDividedF q C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
      (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
      (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w
  let eD : (Fin w.length → ℕ) → Uq k q (RootDatum.rootLattice C) :=
    pbwDividedE q C (E k q (RootDatum.rootLattice C)) (F k q (RootDatum.rootLattice C))
      (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
      (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w
  obtain ⟨hF', hFs'⟩ := linearIndependent_and_span_of_eq_smul (y := fD) c hc
    (fun m => pbwDividedF_eq_smul q C _ _ _ _ w m) hF
  obtain ⟨hE', hEs'⟩ := linearIndependent_and_span_of_eq_smul (y := eD) c hc
    (fun n => pbwDividedE_eq_smul q C _ _ _ _ w n) hE
  have hg : ∀ m, fD m ∈ gradedPart k q (RootDatum.rootLattice C)
      (-∑ r, m r • C.wordRoot w r) := pbwDividedF_mem_gradedPart w hFg
  exact ⟨hg,
    exists_basis_mul_K_mul_K_mul eD fD (fun m => ∑ r, m r • C.wordRoot w r) hE'
      (hEs'.trans hEs) hF' (hFs'.trans hFs),
    exists_basis_evenPart h2 eD fD (fun m => ∑ r, m r • C.wordRoot w r) hE' (hEs'.trans hEs)
      hF' (hFs'.trans hFs) hg⟩

end dividedPowers

end Uq

end QuantumGroup
