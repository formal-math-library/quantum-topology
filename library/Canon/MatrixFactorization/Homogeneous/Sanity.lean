import Canon.MatrixFactorization.Homogeneous
import Canon.MatrixFactorization.Basic
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Tests for graded factorizations over a graded polynomial ring

Homogeneous maps: a map is homogeneous of degree `j` exactly when it raises the degrees of
elements by `j`; the identity has degree `0`, the multiplication by a variable has the degree of
the variable, degrees add under composition, and a nonzero matrix entry fixes the degree.

Graded factorizations: the rank one factorization `{a, b}` with maps the multiplications by `a`
and by `b`, with its middle term `R{n + 1 - deg a}`; the factorization `{x, xⁿ}` of `xⁿ⁺¹`; the
zero factorization; a potential of the wrong degree has no factorization; for a nonzero potential
the two maps are injective and the two modules have the same rank; the contraction of `{1, w}`
has degree `-(n + 1)`.

Over the rationals and for a natural number `n`, a pair `M⁰ ⇄ M¹` is the same as a graded
factorization `MatrixFactorization.GradedFactorization` of the library of Khovanov and Rozansky's
theorems, which keeps one module `M⁰ ⊕ M¹` with a parity on its basis: each gives the other, and
going there and back is an isomorphism.
-/

namespace MatrixFactorization

open MvPolynomial

section Maps

variable {k ι : Type} [Field k] {wt : ι → ℤ} {M N : Type} [AddCommGroup M]
  [Module (MvPolynomial ι k) M] [AddCommGroup N] [Module (MvPolynomial ι k) N] {G H : Type}
  {b : Module.Basis G (MvPolynomial ι k) M} {db : G → ℤ}
  {c : Module.Basis H (MvPolynomial ι k) N} {dc : H → ℤ}

/-- Property. A map is homogeneous of degree `j` exactly when it sends every element of degree
`m` to an element of degree `m + j`; an element `x` has degree `m` when its coefficient at each
basis element `b g` is a homogeneous polynomial of degree `m - db g`. -/
theorem isHomogeneousMap_iff_forall_element (f : M →ₗ[MvPolynomial ι k] N) (j : ℤ) :
    IsHomogeneousMap wt b db c dc f j ↔
      ∀ (x : M) (m : ℤ), (∀ g, IsWeightedHomogeneous wt (b.repr x g) (m - db g)) →
        ∀ h, IsWeightedHomogeneous wt (c.repr (f x) h) (m + j - dc h) := by
  classical
  constructor
  · intro hf x m hx h
    have key : c.repr (f x) h = (b.repr x).sum fun g a => a * c.repr (f (b g)) h := by
      conv_lhs => rw [← b.linearCombination_repr x]
      rw [Finsupp.linearCombination_apply, map_finsuppSum, map_finsuppSum, Finsupp.sum_apply]
      simp
    rw [key]
    unfold Finsupp.sum
    refine IsWeightedHomogeneous.sum _ _ _ fun g _ => ?_
    have := (hx g).mul (hf g h)
    convert this using 1
    ring
  · intro hf g h
    refine hf (b g) (db g) (fun g' => ?_) h
    rw [b.repr_self, Finsupp.single_apply]
    split_ifs with e
    · subst e
      simpa using isWeightedHomogeneous_one k wt
    · exact isWeightedHomogeneous_zero k wt _

/-- Value. The identity map is homogeneous of degree `0`. -/
theorem isHomogeneousMap_id :
    IsHomogeneousMap wt b db b db (LinearMap.id : M →ₗ[MvPolynomial ι k] M) 0 := by
  refine (isHomogeneousMap_iff_forall_element _ _).2 fun x m hx h => ?_
  simpa using hx h

/-- Value. The multiplication by a variable `x_i` is homogeneous of degree `wt i`. -/
theorem isHomogeneousMap_X_smul_id (i : ι) :
    IsHomogeneousMap wt b db b db
      ((X i : MvPolynomial ι k) • (LinearMap.id : M →ₗ[MvPolynomial ι k] M)) (wt i) := by
  refine (isHomogeneousMap_iff_forall_element _ _).2 fun x m hx h => ?_
  have := (isWeightedHomogeneous_X k wt i).mul (hx h)
  simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq, map_smul, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  convert this using 1
  ring

/-- Property. Degrees add under composition of homogeneous maps. -/
theorem IsHomogeneousMap.comp {P K : Type} [AddCommGroup P] [Module (MvPolynomial ι k) P]
    {e : Module.Basis K (MvPolynomial ι k) P} {de : K → ℤ} {f : M →ₗ[MvPolynomial ι k] N}
    {f' : N →ₗ[MvPolynomial ι k] P} {j j' : ℤ} (hf : IsHomogeneousMap wt b db c dc f j)
    (hf' : IsHomogeneousMap wt c dc e de f' j') :
    IsHomogeneousMap wt b db e de (f' ∘ₗ f) (j + j') := by
  refine (isHomogeneousMap_iff_forall_element _ _).2 fun x m hx h => ?_
  have h1 := (isHomogeneousMap_iff_forall_element _ _).1 hf x m hx
  have h2 := (isHomogeneousMap_iff_forall_element _ _).1 hf' (f x) (m + j) h1 h
  rw [add_assoc] at h2
  exact h2

/-- Property. A nonzero coefficient of a homogeneous map fixes the degree of the map: if the
coefficient of `c h` in `f (b g)` is nonzero and homogeneous of degree `α`, and `f` is
homogeneous of degree `j`, then `dc h = db g + j - α`. -/
theorem IsHomogeneousMap.deg_eq {f : M →ₗ[MvPolynomial ι k] N} {j : ℤ}
    (hf : IsHomogeneousMap wt b db c dc f j) (g : G) (h : H) {α : ℤ}
    (h0 : c.repr (f (b g)) h ≠ 0) (hα : IsWeightedHomogeneous wt (c.repr (f (b g)) h) α) :
    dc h = db g + j - α := by
  have := IsWeightedHomogeneous.inj_right h0 hα (hf g h)
  omega

end Maps

namespace HomogeneousFactorization

section Koszul

variable {k ι : Type} [Field k] {wt : ι → ℤ} {n : ℤ}

/-- The factorization `{a, b}` of the potential `a b`, for homogeneous polynomials `a` of degree
`α` and `b` of degree `2 (n + 1) - α`: the modules are `R` and `R` with its generator in degree
`n + 1 - α`, the maps are the multiplications by `a` and by `b`:
`R --a--> R{n + 1 - α} --b--> R`. -/
noncomputable def koszulPair (wt : ι → ℤ) (n : ℤ) {a b : MvPolynomial ι k} {α : ℤ}
    (ha : IsWeightedHomogeneous wt a α) (hb : IsWeightedHomogeneous wt b (2 * (n + 1) - α)) :
    HomogeneousFactorization k ι wt n (a * b) where
  potential_homogeneous := by
    have := ha.mul hb
    rwa [add_sub_cancel] at this
  M₀ := MvPolynomial ι k
  M₁ := MvPolynomial ι k
  G₀ := Unit
  G₁ := Unit
  basis₀ := Module.Basis.singleton Unit (MvPolynomial ι k)
  basis₁ := Module.Basis.singleton Unit (MvPolynomial ι k)
  deg₀ _ := 0
  deg₁ _ := n + 1 - α
  d₀ := a • LinearMap.id
  d₁ := b • LinearMap.id
  d₀_homogeneous _ _ := by
    simp only [Module.Basis.singleton_repr, Module.Basis.singleton_apply, LinearMap.smul_apply,
      LinearMap.id_coe, id_eq, smul_eq_mul, mul_one]
    convert ha using 1
    ring
  d₁_homogeneous _ _ := by
    simp only [Module.Basis.singleton_repr, Module.Basis.singleton_apply, LinearMap.smul_apply,
      LinearMap.id_coe, id_eq, smul_eq_mul, mul_one]
    convert hb using 1
    ring
  d₁_d₀ m := by
    simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul]
    ring
  d₀_d₁ m := by
    simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul]
    ring

variable {a b : MvPolynomial ι k} {α : ℤ} (ha : IsWeightedHomogeneous wt a α)
  (hb : IsWeightedHomogeneous wt b (2 * (n + 1) - α))

/-- Value. In `{a, b}` the map `d⁰` is the multiplication by `a` and `d¹` is the multiplication
by `b`. -/
theorem koszulPair_d (m : MvPolynomial ι k) :
    (koszulPair wt n ha hb).d₀ m = a * m ∧ (koszulPair wt n ha hb).d₁ m = b * m :=
  ⟨rfl, rfl⟩

/-- Value. In `{a, b}` the generator of `M⁰` has degree `0` and the generator of `M¹` has degree
`n + 1 - deg a`: the middle term is `R{n + 1 - deg a}`. -/
theorem koszulPair_deg :
    (koszulPair wt n ha hb).deg₀ () = 0 ∧ (koszulPair wt n ha hb).deg₁ () = n + 1 - α :=
  ⟨rfl, rfl⟩

end Koszul

section General

variable {k ι : Type} [Field k] {wt : ι → ℤ} {n : ℤ} {w : MvPolynomial ι k}

/-- Property. The map `d⁰` of a factorization of a nonzero potential is injective. -/
theorem d₀_injective (M : HomogeneousFactorization k ι wt n w) (hw : w ≠ 0) :
    Function.Injective M.d₀ := by
  refine (injective_iff_map_eq_zero M.d₀).2 fun m hm => ?_
  have h := M.d₁_d₀ m
  rw [hm, map_zero] at h
  exact (M.basis₀.smul_eq_zero.1 h.symm).resolve_left hw

/-- Property. The map `d¹` of a factorization of a nonzero potential is injective. -/
theorem d₁_injective (M : HomogeneousFactorization k ι wt n w) (hw : w ≠ 0) :
    Function.Injective M.d₁ := by
  refine (injective_iff_map_eq_zero M.d₁).2 fun m hm => ?_
  have h := M.d₀_d₁ m
  rw [hm, map_zero] at h
  exact (M.basis₁.smul_eq_zero.1 h.symm).resolve_left hw

/-- Property. The two modules of a factorization of a nonzero potential have the same rank: their
homogeneous bases have the same cardinality. -/
theorem mk_G₀_eq_mk_G₁ (M : HomogeneousFactorization k ι wt n w) (hw : w ≠ 0) :
    Cardinal.mk M.G₀ = Cardinal.mk M.G₁ := by
  rw [M.basis₀.mk_eq_rank'', M.basis₁.mk_eq_rank'']
  exact le_antisymm (LinearMap.rank_le_of_injective M.d₀ (M.d₀_injective hw))
    (LinearMap.rank_le_of_injective M.d₁ (M.d₁_injective hw))

/-- Property. For a nonzero potential, `M¹` is zero as soon as `M⁰` is zero: the two composites
`d¹ d⁰ = w` and `d⁰ d¹ = w` are both needed for this. -/
theorem isEmpty_G₁_of_isEmpty_G₀ (M : HomogeneousFactorization k ι wt n w) (hw : w ≠ 0)
    (h : IsEmpty M.G₀) : IsEmpty M.G₁ := by
  have e := M.mk_G₀_eq_mk_G₁ hw
  rw [Cardinal.mk_eq_zero_iff.2 h] at e
  exact Cardinal.mk_eq_zero_iff.1 e.symm

/-- Property. The degrees of the generators are tied to the degrees of the entries of `d⁰`: if
the coefficient of the basis element `g₁` of `M¹` in `d⁰` of the basis element `g₀` of `M⁰` is
nonzero and homogeneous of degree `α`, then `deg g₁ = deg g₀ + (n + 1) - α`. -/
theorem deg₁_eq (M : HomogeneousFactorization k ι wt n w) (g₀ : M.G₀) (g₁ : M.G₁) {α : ℤ}
    (h0 : M.basis₁.repr (M.d₀ (M.basis₀ g₀)) g₁ ≠ 0)
    (hα : IsWeightedHomogeneous wt (M.basis₁.repr (M.d₀ (M.basis₀ g₀)) g₁) α) :
    M.deg₁ g₁ = M.deg₀ g₀ + (n + 1) - α :=
  M.d₀_homogeneous.deg_eq g₀ g₁ h0 hα

/-- Property. The composite `d¹ ∘ d⁰` is homogeneous of degree `2 (n + 1)`, the degree of the
potential. -/
theorem isHomogeneousMap_d₁_comp_d₀ (M : HomogeneousFactorization k ι wt n w) :
    IsHomogeneousMap wt M.basis₀ M.deg₀ M.basis₀ M.deg₀ (M.d₁ ∘ₗ M.d₀) (2 * (n + 1)) := by
  have := M.d₀_homogeneous.comp M.d₁_homogeneous
  rwa [← two_mul] at this

end General

section Examples

variable {k ι : Type} [Field k] {wt : ι → ℤ} {n : ℤ} {w : MvPolynomial ι k}

/-- Non-example. A potential that is not homogeneous of degree `2 (n + 1)` has no graded
factorization at all, not even the zero one. -/
theorem isEmpty_of_not_isWeightedHomogeneous (h : ¬ IsWeightedHomogeneous wt w (2 * (n + 1))) :
    IsEmpty (HomogeneousFactorization k ι wt n w) :=
  ⟨fun M => h M.potential_homogeneous⟩

/-- Example. The zero factorization of a homogeneous potential of degree `2 (n + 1)`: both
modules are zero. -/
noncomputable def zero (hw : IsWeightedHomogeneous wt w (2 * (n + 1))) :
    HomogeneousFactorization k ι wt n w where
  potential_homogeneous := hw
  M₀ := PUnit
  M₁ := PUnit
  G₀ := Empty
  G₁ := Empty
  basis₀ := Module.Basis.empty PUnit
  basis₁ := Module.Basis.empty PUnit
  deg₀ := Empty.elim
  deg₁ := Empty.elim
  d₀ := 0
  d₁ := 0
  d₀_homogeneous g := g.elim
  d₁_homogeneous g := g.elim
  d₁_d₀ _ := rfl
  d₀_d₁ _ := rfl

/-- The power `xᵐ` of the variable of `k[x]`, where `x` has degree `2`, is homogeneous of degree
`2 m`. -/
theorem isWeightedHomogeneous_X_pow (k : Type) [Field k] (m : ℕ) :
    IsWeightedHomogeneous (fun _ : Unit => (2 : ℤ)) (X () ^ m : MvPolynomial Unit k) (2 * m) := by
  have h := (isWeightedHomogeneous_X k (fun _ : Unit => (2 : ℤ)) ()).pow m
  have e : m • (2 : ℤ) = 2 * m := by simp [mul_comm]
  rwa [e] at h

/-- Example. Over `k[x]` with `x` of degree `2`, the factorization `{x, xⁿ}` of the potential
`xⁿ⁺¹`, which has degree `2 (n + 1)`: `k[x] --x--> k[x]{n - 1} --xⁿ--> k[x]`. -/
noncomputable def xFactorization (k : Type) [Field k] (n : ℕ) :
    HomogeneousFactorization k Unit (fun _ => 2) n (X () * X () ^ n) :=
  koszulPair (fun _ => 2) n (α := 2) (isWeightedHomogeneous_X k _ ()) (by
    have h := isWeightedHomogeneous_X_pow k n
    have e : (2 : ℤ) * (n + 1) - 2 = 2 * n := by ring
    rwa [e])

/-- Example. The potential `xⁿ⁺¹` of `ℚ[x]`, with `x` of degree `2`, has a graded factorization
in which `d⁰` sends a basis element `e₀` of `M⁰` to `x e₁` for a basis element `e₁` of `M¹`, and
`d¹` sends `e₁` to `xⁿ e₀`. -/
theorem exists_d₀_eq_X_smul (n : ℕ) :
    ∃ (M : HomogeneousFactorization ℚ Unit (fun _ => 2) n (X () * X () ^ n)) (g₀ : M.G₀)
      (g₁ : M.G₁), M.d₀ (M.basis₀ g₀) = (X () : MvPolynomial Unit ℚ) • M.basis₁ g₁ ∧
        M.d₁ (M.basis₁ g₁) = (X () ^ n : MvPolynomial Unit ℚ) • M.basis₀ g₀ :=
  ⟨xFactorization ℚ n, (), (), rfl, rfl⟩

/-- Value. In `{x, xⁿ}` the generator of `M¹` has degree `n - 1`. -/
theorem xFactorization_deg₁ (k : Type) [Field k] (n : ℕ) :
    (xFactorization k n).deg₁ () = n - 1 := by
  show (n : ℤ) + 1 - 2 = n - 1
  ring

/-- Non-example. For `n = 1` and `x` of degree `2` the potential `x³`, of degree `6`, has no
graded factorization: the potential must have degree `4`. -/
theorem isEmpty_X_pow_three :
    IsEmpty (HomogeneousFactorization ℚ Unit (fun _ => 2) 1 (X () ^ 3)) := by
  refine isEmpty_of_not_isWeightedHomogeneous fun h => ?_
  have h3 := isWeightedHomogeneous_X_pow ℚ 3
  have := IsWeightedHomogeneous.inj_right (pow_ne_zero 3 (X_ne_zero ())) h h3
  norm_num at this

/-- Non-example. With `x` of degree `2` and `n = 1`, the multiplications by `1` and by `x²` on
`ℚ[x]` with both generators in degree `0` do not form a graded factorization of `x²`: the map
`1` does not have degree `2` between generators of the same degree. -/
theorem not_isHomogeneousMap_id_two :
    ¬ IsHomogeneousMap (fun _ : Unit => (2 : ℤ))
      (Module.Basis.singleton Unit (MvPolynomial Unit ℚ)) (fun _ => 0)
      (Module.Basis.singleton Unit (MvPolynomial Unit ℚ)) (fun _ => 0) LinearMap.id 2 := by
  intro h
  have h1 := (isHomogeneousMap_id (wt := fun _ : Unit => (2 : ℤ))
    (b := Module.Basis.singleton Unit (MvPolynomial Unit ℚ)) (db := fun _ => 0)).deg_eq () ()
    (α := 0) (by simp) (by simpa using isWeightedHomogeneous_one ℚ _)
  have h2 := h.deg_eq () () (α := 0) (by simp) (by simpa using isWeightedHomogeneous_one ℚ _)
  omega

end Examples

section Contraction

variable {k ι : Type} [Field k] {wt : ι → ℤ} {n : ℤ} {w : MvPolynomial ι k}

/-- Value. The factorization `{1, w}` is contractible by a homotopy of degree `-(n + 1)`: the
identity of `R`, read as a map `h : M¹ → M⁰`, is homogeneous of degree `-(n + 1)` and of no other
degree, and `d⁰` is the identity of `R`, so that `h d⁰` and `d⁰ h` are identity maps. -/
theorem koszulPair_one_contraction (hw : IsWeightedHomogeneous wt w (2 * (n + 1) - 0)) (j : ℤ) :
    (IsHomogeneousMap wt (koszulPair wt n (isWeightedHomogeneous_one k wt) hw).basis₁
        (koszulPair wt n (isWeightedHomogeneous_one k wt) hw).deg₁
        (koszulPair wt n (isWeightedHomogeneous_one k wt) hw).basis₀
        (koszulPair wt n (isWeightedHomogeneous_one k wt) hw).deg₀
        (LinearMap.id : MvPolynomial ι k →ₗ[MvPolynomial ι k] MvPolynomial ι k) j ↔
      j = -(n + 1)) ∧
    ∀ m : MvPolynomial ι k,
      (koszulPair wt n (isWeightedHomogeneous_one k wt) hw).d₀ m = m := by
  have key : IsHomogeneousMap wt (Module.Basis.singleton Unit (MvPolynomial ι k))
      (fun _ => n + 1 - 0) (Module.Basis.singleton Unit (MvPolynomial ι k)) (fun _ => 0)
      (LinearMap.id : MvPolynomial ι k →ₗ[MvPolynomial ι k] MvPolynomial ι k) (-(n + 1)) := by
    intro _ _
    simp only [Module.Basis.singleton_repr, Module.Basis.singleton_apply, LinearMap.id_coe, id_eq]
    convert isWeightedHomogeneous_one k wt using 1
    ring
  refine ⟨?_, fun m => ?_⟩
  · show IsHomogeneousMap wt (Module.Basis.singleton Unit (MvPolynomial ι k))
      (fun _ => n + 1 - 0) (Module.Basis.singleton Unit (MvPolynomial ι k)) (fun _ => 0)
      (LinearMap.id : MvPolynomial ι k →ₗ[MvPolynomial ι k] MvPolynomial ι k) j ↔ _
    refine ⟨fun h => ?_, fun h => h ▸ key⟩
    have h1 := h.deg_eq () () (α := 0) (by simp) (by simpa using isWeightedHomogeneous_one k wt)
    have h2 := key.deg_eq () () (α := 0) (by simp)
      (by simpa using isWeightedHomogeneous_one k wt)
    omega
  · show (1 : MvPolynomial ι k) • (LinearMap.id : MvPolynomial ι k →ₗ[MvPolynomial ι k] _) m = m
    simp

end Contraction

section Link

variable {ι : Type} {wt : ι → ℤ} {n : ℕ} {w : MvPolynomial ι ℚ}

/-- The graded factorization of the theorem library made from a pair `M⁰ ⇄ M¹` over the
rationals: the module is `M⁰ × M¹`, with the basis of `M⁰` in parity `0` followed by the basis of
`M¹` in parity `1`, and the differential is `(a, b) ↦ (d¹ b, d⁰ a)`. -/
noncomputable def toGradedFactorization (M : HomogeneousFactorization ℚ ι wt n w) :
    GradedFactorization ι n w wt where
  carrier := M.M₀ × M.M₁
  Gen := M.G₀ ⊕ M.G₁
  basis := M.basis₀.prod M.basis₁
  parity := Sum.elim (fun _ => 0) (fun _ => 1)
  deg := Sum.elim M.deg₀ M.deg₁
  d := (M.d₁ ∘ₗ LinearMap.snd _ _ _).prod (M.d₀ ∘ₗ LinearMap.fst _ _ _)
  d_graded := by
    rintro (g | g) (h | h)
    · refine ⟨fun _ => ?_, ?_⟩ <;>
        simp [Module.Basis.prod_apply, Module.Basis.prod_repr_inl, HasDegree.zero]
    · refine ⟨fun hne => absurd (show (1 : ZMod 2) = 0 + 1 by simp) hne, ?_⟩
      simpa [HasDegree, Module.Basis.prod_apply, Module.Basis.prod_repr_inr]
        using M.d₀_homogeneous g h
    · refine ⟨fun hne => absurd (show (0 : ZMod 2) = 1 + 1 by decide) hne, ?_⟩
      simpa [HasDegree, Module.Basis.prod_apply, Module.Basis.prod_repr_inl]
        using M.d₁_homogeneous g h
    · refine ⟨fun _ => ?_, ?_⟩ <;>
        simp [Module.Basis.prod_apply, Module.Basis.prod_repr_inr, HasDegree.zero]
  d_sq := by
    rintro ⟨a, b⟩
    simp [M.d₁_d₀, M.d₀_d₁]

/-- Value. The differential of the graded factorization of the theorem library made from a pair
`M⁰ ⇄ M¹` is `(a, b) ↦ (d¹ b, d⁰ a)`. -/
theorem toGradedFactorization_d (M : HomogeneousFactorization ℚ ι wt n w) (a : M.M₀) (b : M.M₁) :
    M.toGradedFactorization.d (a, b) = (M.d₁ b, M.d₀ a) :=
  rfl

/-- Value. In the graded factorization made from a pair, the basis elements of `M⁰` have parity
`0` and their own degrees. -/
theorem toGradedFactorization_inl (M : HomogeneousFactorization ℚ ι wt n w) (g : M.G₀) :
    M.toGradedFactorization.basis (Sum.inl g) = (M.basis₀ g, 0) ∧
      M.toGradedFactorization.parity (Sum.inl g) = 0 ∧
      M.toGradedFactorization.deg (Sum.inl g) = M.deg₀ g :=
  ⟨Prod.ext (Module.Basis.prod_apply_inl_fst _ _ g) (Module.Basis.prod_apply_inl_snd _ _ g), rfl,
    rfl⟩

/-- Value. In the graded factorization made from a pair, the basis elements of `M¹` have parity
`1` and their own degrees. -/
theorem toGradedFactorization_inr (M : HomogeneousFactorization ℚ ι wt n w) (g : M.G₁) :
    M.toGradedFactorization.basis (Sum.inr g) = (0, M.basis₁ g) ∧
      M.toGradedFactorization.parity (Sum.inr g) = 1 ∧
      M.toGradedFactorization.deg (Sum.inr g) = M.deg₁ g :=
  ⟨Prod.ext (Module.Basis.prod_apply_inr_fst _ _ g) (Module.Basis.prod_apply_inr_snd _ _ g), rfl,
    rfl⟩

variable (T : GradedFactorization ι n w wt)

/-- The inclusion into the module of `T` of the free module on its basis elements of parity
`i`. -/
noncomputable def parityInclusion (i : ZMod 2) :
    ({g : T.Gen | T.parity g = i} →₀ MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ] T.carrier :=
  Finsupp.linearCombination (MvPolynomial ι ℚ) fun g => T.basis g.1

/-- The inclusion of the part of parity `i` is injective. -/
theorem parityInclusion_injective (i : ZMod 2) : Function.Injective (parityInclusion T i) :=
  T.basis.linearIndependent.comp _ Subtype.val_injective

/-- An element whose coefficients vanish off the basis elements of parity `j` is the image of
its family of coefficients at these. -/
theorem parityInclusion_subtypeDomain (j : ZMod 2) (y : T.carrier)
    (hy : ∀ h, T.parity h ≠ j → T.basis.repr y h = 0) :
    parityInclusion T j ((T.basis.repr y).subtypeDomain fun g => g ∈ {g | T.parity g = j}) = y := by
  classical
  apply T.basis.repr.injective
  have e : parityInclusion T j
      ((T.basis.repr y).subtypeDomain fun g => g ∈ {g | T.parity g = j}) =
      Finsupp.linearCombination (MvPolynomial ι ℚ) T.basis
        (((T.basis.repr y).subtypeDomain fun g => g ∈ {g | T.parity g = j}).mapDomain
          Subtype.val) := by
    rw [Finsupp.linearCombination_mapDomain]
    rfl
  rw [e, T.basis.repr_linearCombination]
  ext h
  by_cases hh : T.parity h = j
  · have := Finsupp.mapDomain_apply (Subtype.val_injective (p := fun g => g ∈ {g | T.parity g = j}))
      ((T.basis.repr y).subtypeDomain fun g => g ∈ {g | T.parity g = j}) ⟨h, hh⟩
    rw [this, Finsupp.subtypeDomain_apply]
  · rw [Finsupp.mapDomain_of_notMem_range, hy h hh]
    rintro ⟨⟨h', hh'⟩, rfl⟩
    exact hh hh'

/-- The block of the differential of `T` from the basis elements of parity `i` to those of parity
`j`. -/
noncomputable def parityBlock (i j : ZMod 2) :
    ({g : T.Gen | T.parity g = i} →₀ MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ]
      ({g : T.Gen | T.parity g = j} →₀ MvPolynomial ι ℚ) :=
  Finsupp.lsubtypeDomain {g : T.Gen | T.parity g = j} ∘ₗ T.basis.repr.toLinearMap ∘ₗ T.d ∘ₗ
    parityInclusion T i

/-- The block from parity `i` to parity `i + 1` is the differential. -/
theorem parityInclusion_parityBlock (i j : ZMod 2) (hij : j = i + 1)
    (x : {g : T.Gen | T.parity g = i} →₀ MvPolynomial ι ℚ) :
    parityInclusion T j (parityBlock T i j x) = T.d (parityInclusion T i x) := by
  suffices h : parityInclusion T j ∘ₗ parityBlock T i j = T.d ∘ₗ parityInclusion T i from
    LinearMap.congr_fun h x
  refine Finsupp.lhom_ext fun g r => ?_
  have hy : ∀ h, T.parity h ≠ j →
      T.basis.repr (T.d (parityInclusion T i (Finsupp.single g r))) h = 0 := by
    intro h hh
    have h0 := (T.d_graded g.1 h).1 (by rw [g.2, ← hij]; exact hh)
    simp [parityInclusion, Finsupp.linearCombination_single, h0]
  exact parityInclusion_subtypeDomain T j _ hy

/-- The coefficients of a block are coefficients of the differential. -/
theorem parityBlock_single (i j : ZMod 2) (g : {g : T.Gen | T.parity g = i})
    (h : {g : T.Gen | T.parity g = j}) :
    parityBlock T i j (Finsupp.single g 1) h = T.basis.repr (T.d (T.basis g.1)) h.1 := by
  simp only [parityBlock, parityInclusion, LinearMap.comp_apply, Finsupp.linearCombination_single,
    one_smul]
  rfl

/-- The pair `M⁰ ⇄ M¹` made from a graded factorization `T` of the theorem library whose
potential is homogeneous of degree `2 (n + 1)`: `M⁰` and `M¹` are free on the basis elements of
parity `0` and of parity `1`, with their degrees, and `d⁰`, `d¹` are the two blocks of the
differential. -/
noncomputable def ofGradedFactorization
    (hw : IsWeightedHomogeneous wt w (2 * ((n : ℤ) + 1))) :
    HomogeneousFactorization ℚ ι wt n w where
  potential_homogeneous := hw
  M₀ := {g : T.Gen | T.parity g = 0} →₀ MvPolynomial ι ℚ
  M₁ := {g : T.Gen | T.parity g = 1} →₀ MvPolynomial ι ℚ
  G₀ := {g : T.Gen | T.parity g = 0}
  G₁ := {g : T.Gen | T.parity g = 1}
  basis₀ := Finsupp.basisSingleOne
  basis₁ := Finsupp.basisSingleOne
  deg₀ g := T.deg g.1
  deg₁ g := T.deg g.1
  d₀ := parityBlock T 0 1
  d₁ := parityBlock T 1 0
  d₀_homogeneous g h := by
    rw [Finsupp.basisSingleOne_repr, Finsupp.coe_basisSingleOne]
    exact (parityBlock_single T 0 1 g h).symm ▸ (T.d_graded g.1 h.1).2
  d₁_homogeneous g h := by
    rw [Finsupp.basisSingleOne_repr, Finsupp.coe_basisSingleOne]
    exact (parityBlock_single T 1 0 g h).symm ▸ (T.d_graded g.1 h.1).2
  d₁_d₀ m := parityInclusion_injective T 0 <| by
    rw [parityInclusion_parityBlock T 1 0 (by decide),
      parityInclusion_parityBlock T 0 1 (by decide), T.d_sq, map_smul]
  d₀_d₁ m := parityInclusion_injective T 1 <| by
    rw [parityInclusion_parityBlock T 0 1 (by decide),
      parityInclusion_parityBlock T 1 0 (by decide), T.d_sq, map_smul]

/-- The basis elements of a graded factorization of the theorem library, listed by parity. -/
def paritySumEquiv :
    {g : T.Gen | T.parity g = 0} ⊕ {g : T.Gen | T.parity g = 1} ≃ T.Gen where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun g := if h : T.parity g = 0 then Sum.inl ⟨g, h⟩ else
    Sum.inr ⟨g, by have := Fin.exists_fin_two.mp ⟨T.parity g, rfl⟩; tauto⟩
  left_inv := by
    rintro (⟨g, hg⟩ | ⟨g, hg⟩)
    · exact dif_pos hg
    · have hg' : T.parity g = 1 := hg
      exact dif_neg (by show ¬ T.parity g = 0; rw [hg']; decide)
  right_inv g := by
    by_cases h : T.parity g = 0 <;> simp [h]

/-- The isomorphism from the product of the free modules on the basis elements of parity `0`
and of parity `1` of a graded factorization `T` of the theorem library to the module of `T`,
which matches the bases. -/
noncomputable def parityEquiv :
    (({g : T.Gen | T.parity g = 0} →₀ MvPolynomial ι ℚ) ×
      ({g : T.Gen | T.parity g = 1} →₀ MvPolynomial ι ℚ)) ≃ₗ[MvPolynomial ι ℚ] T.carrier :=
  (Finsupp.basisSingleOne.prod Finsupp.basisSingleOne).equiv T.basis (paritySumEquiv T)

/-- The isomorphism `parityEquiv` is the sum of the two inclusions. -/
theorem parityEquiv_apply (a : {g : T.Gen | T.parity g = 0} →₀ MvPolynomial ι ℚ)
    (b : {g : T.Gen | T.parity g = 1} →₀ MvPolynomial ι ℚ) :
    parityEquiv T (a, b) = parityInclusion T 0 a + parityInclusion T 1 b := by
  have h1 : (parityEquiv T).toLinearMap =
      (parityInclusion T 0).coprod (parityInclusion T 1) := by
    refine (Finsupp.basisSingleOne.prod Finsupp.basisSingleOne).ext fun g => ?_
    rw [LinearEquiv.coe_coe, parityEquiv, Module.Basis.equiv_apply]
    rcases g with g | g
    · rw [show (Finsupp.basisSingleOne.prod Finsupp.basisSingleOne) (Sum.inl g) =
        ((Finsupp.single g 1 : {g : T.Gen | T.parity g = 0} →₀ MvPolynomial ι ℚ),
          (0 : {g : T.Gen | T.parity g = 1} →₀ MvPolynomial ι ℚ)) from
        Prod.ext (by simp) (by simp)]
      simp [parityInclusion, paritySumEquiv]
    · rw [show (Finsupp.basisSingleOne.prod Finsupp.basisSingleOne) (Sum.inr g) =
        ((0 : {g : T.Gen | T.parity g = 0} →₀ MvPolynomial ι ℚ),
          (Finsupp.single g 1 : {g : T.Gen | T.parity g = 1} →₀ MvPolynomial ι ℚ)) from
        Prod.ext (by simp) (by simp)]
      simp [parityInclusion, paritySumEquiv]
  exact LinearMap.congr_fun h1 (a, b)

/-- Under `parityEquiv` the differential of `T` is `(a, b) ↦ (d¹ b, d⁰ a)` for its two blocks. -/
theorem parityEquiv_parityBlock (a : {g : T.Gen | T.parity g = 0} →₀ MvPolynomial ι ℚ)
    (b : {g : T.Gen | T.parity g = 1} →₀ MvPolynomial ι ℚ) :
    parityEquiv T (parityBlock T 1 0 b, parityBlock T 0 1 a) = T.d (parityEquiv T (a, b)) := by
  rw [parityEquiv_apply, parityEquiv_apply, map_add,
    parityInclusion_parityBlock T 0 1 (by decide), parityInclusion_parityBlock T 1 0 (by decide),
    add_comm]

variable (hw : IsWeightedHomogeneous wt w (2 * ((n : ℤ) + 1)))

/-- Property. A graded factorization `T` of the theorem library whose potential is homogeneous of
degree `2 (n + 1)` is the pair `M⁰ ⇄ M¹` made from it: its module is isomorphic to `M⁰ × M¹` by an
isomorphism under which the differential is `(a, b) ↦ (d¹ b, d⁰ a)` and the bases of `M⁰` and `M¹`
are the basis elements of `T` of parity `0` and of parity `1`, with the same degrees. -/
theorem exists_linearEquiv_ofGradedFactorization :
    ∃ e : ((ofGradedFactorization T hw).M₀ × (ofGradedFactorization T hw).M₁) ≃ₗ[MvPolynomial ι ℚ]
        T.carrier,
      (∀ a b, e ((ofGradedFactorization T hw).d₁ b, (ofGradedFactorization T hw).d₀ a) =
        T.d (e (a, b))) ∧
      (∀ g, e ((ofGradedFactorization T hw).basis₀ g, 0) = T.basis g.1 ∧ T.parity g.1 = 0 ∧
        (ofGradedFactorization T hw).deg₀ g = T.deg g.1) ∧
      ∀ g, e (0, (ofGradedFactorization T hw).basis₁ g) = T.basis g.1 ∧ T.parity g.1 = 1 ∧
        (ofGradedFactorization T hw).deg₁ g = T.deg g.1 := by
  refine ⟨parityEquiv T, parityEquiv_parityBlock T, fun g => ⟨?_, g.2, rfl⟩,
    fun g => ⟨?_, g.2, rfl⟩⟩
  · refine (parityEquiv_apply T (Finsupp.basisSingleOne g) 0).trans ?_
    rw [map_zero, add_zero, Finsupp.coe_basisSingleOne]
    exact (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)
  · refine (parityEquiv_apply T 0 (Finsupp.basisSingleOne g)).trans ?_
    rw [map_zero, zero_add, Finsupp.coe_basisSingleOne]
    exact (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)

/-- Property. Every graded factorization `T` of the theorem library whose potential is homogeneous
of degree `2 (n + 1)` is the graded factorization made from a pair `M⁰ ⇄ M¹`, namely from
`ofGradedFactorization T hw`, up to an isomorphism of modules that commutes with the differentials
and sends basis elements to basis elements of the same parity and degree.  So over the rationals
and for a natural number `n` the pairs `M⁰ ⇄ M¹` are the graded factorizations of the theorem
library. -/
theorem exists_linearEquiv_toGradedFactorization :
    ∃ e : (ofGradedFactorization T hw).toGradedFactorization.carrier ≃ₗ[MvPolynomial ι ℚ]
        T.carrier,
      (∀ x, e ((ofGradedFactorization T hw).toGradedFactorization.d x) = T.d (e x)) ∧
      ∀ g, ∃ h, e ((ofGradedFactorization T hw).toGradedFactorization.basis g) = T.basis h ∧
        (ofGradedFactorization T hw).toGradedFactorization.parity g = T.parity h ∧
        (ofGradedFactorization T hw).toGradedFactorization.deg g = T.deg h := by
  obtain ⟨e, h1, h2, h3⟩ := exists_linearEquiv_ofGradedFactorization T hw
  refine ⟨e, fun x => h1 x.1 x.2, ?_⟩
  rintro (g | g)
  · exact ⟨g.1, ((toGradedFactorization_inl _ g).1 ▸ (h2 g).1 :), (h2 g).2.1.symm, (h2 g).2.2⟩
  · exact ⟨g.1, ((toGradedFactorization_inr _ g).1 ▸ (h3 g).1 :), (h3 g).2.1.symm, (h3 g).2.2⟩

end Link

end HomogeneousFactorization

end MatrixFactorization
