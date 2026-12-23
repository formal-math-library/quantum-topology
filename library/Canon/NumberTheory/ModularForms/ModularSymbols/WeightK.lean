import Canon.NumberTheory.ModularForms.ModularSymbols.WeightTwo
import Mathlib.RingTheory.MvPolynomial.Homogeneous

open Matrix MvPolynomial CongruenceSubgroup OnePoint
open scoped MatrixGroups TensorProduct

noncomputable section

/-- The left action of `SL(2, ℤ)` on `R[X,Y]_n`, the homogeneous polynomials of degree `n` in
`X, Y` over a commutative ring `R`: `(g P)(X, Y) = P(d X - b Y, -c X + a Y)` for
`g = (a b; c d)`, that is `(g P)(z) = P(g⁻¹ z)` for `z = (X, Y)` a column vector. The source has
`R = ℤ`, `n = k - 2` and `g` in a finite index subgroup `G`, which acts by restriction.
See more: Stein, *Modular Forms: A Computational Approach*, §8.1, unnumbered, p. 123.
Catalogue: nt-con-left-action-of-g-on-z-x-y-k-2. -/
def ModularSymbols.polyRep (R : Type*) [CommRing R] (n : ℕ) :
    Representation R SL(2, ℤ) (homogeneousSubmodule (Fin 2) R n) :=
  let ρ : Representation R SL(2, ℤ) (MvPolynomial (Fin 2) R) :=
    { toFun := fun g => (aeval ![C ((g 1 1 : ℤ) : R) * X 0 + C ((-g 0 1 : ℤ) : R) * X 1,
        C ((-g 1 0 : ℤ) : R) * X 0 + C ((g 0 0 : ℤ) : R) * X 1]).toLinearMap
      map_one' := LinearMap.ext fun p => by
        have hX : ![C (((1 : SL(2, ℤ)) 1 1 : ℤ) : R) * X 0
              + C ((-(1 : SL(2, ℤ)) 0 1 : ℤ) : R) * X 1,
            C ((-(1 : SL(2, ℤ)) 1 0 : ℤ) : R) * X 0 + C (((1 : SL(2, ℤ)) 0 0 : ℤ) : R) * X 1] = X :=
          funext fun i => by
            fin_cases i <;>
              simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue,
                Matrix.SpecialLinearGroup.coe_one, one_apply_eq, one_apply_ne, ne_eq, zero_ne_one,
                one_ne_zero, not_false_eq_true, Int.cast_one, Int.cast_zero, neg_zero, C_1, C_0,
                one_mul, zero_mul, add_zero, zero_add, Fin.zero_eta, Fin.mk_one, cons_val_zero,
                cons_val_one, cons_val_fin_one]
        exact (congrArg (fun f => aeval f p) hX).trans (aeval_X_left_apply p)
      map_mul' := fun g h => by
        change (aeval _).toLinearMap = (aeval _).toLinearMap * (aeval _).toLinearMap
        rw [Module.End.mul_eq_comp, ← AlgHom.comp_toLinearMap, comp_aeval]
        congr 2
        funext i
        fin_cases i <;>
          simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue,
            Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add,
            Int.cast_mul, Int.cast_neg, map_intCast, neg_add_rev, neg_mul,
            Fin.zero_eta, Fin.mk_one, cons_val_zero, cons_val_one, cons_val_fin_one,
            aeval_eq_bind₁, map_add, map_mul, map_neg, bind₁_X_right] <;>
          ring }
  ρ.subrepresentation _ fun g p hp => by
    rw [Submodule.mem_comap, mem_homogeneousSubmodule, ← one_mul n]
    exact ((mem_homogeneousSubmodule n p).1 hp).aeval _ fun i => by
      fin_cases i <;> exact (isHomogeneous_C_mul_X _ 0).add (isHomogeneous_C_mul_X _ 1)

/-- `M_k = ℤ[X,Y]_{k-2} ⊗_ℤ M₂`, the weight-`k` modular symbols before quotienting by a group: sums
of `P(X, Y) {α, β} = P ⊗ {α, β}` with `P` homogeneous of degree `k - 2` and `{α, β} ∈ M₂`.
See more: Stein, *Modular Forms: A Computational Approach*, §8.1, unnumbered, p. 122.
Catalogue: nt-def-weight-k-modular-symbols. -/
abbrev WeightModularSymbols (k : ℕ) : Type :=
  homogeneousSubmodule (Fin 2) ℤ (k - 2) ⊗[ℤ] ModularSymbols

/-- The left action of `SL(2, ℤ)` on `M_k`, `g (P ⊗ {α, β}) = (g P) ⊗ {g α, g β}`, with `g` acting
on `ℙ¹(ℚ)` by linear fractional transformations; a finite index `G` acts by restriction.
See more: Stein, *Modular Forms: A Computational Approach*, §8.1, unnumbered, p. 123.
Catalogue: nt-con-left-action-of-g-on-m-k. -/
def WeightModularSymbols.rep (k : ℕ) : Representation ℤ SL(2, ℤ) (WeightModularSymbols k) :=
  Representation.tprod (ModularSymbols.polyRep ℤ (k - 2))
    (ModularSymbols.glRep.comp (SpecialLinearGroup.mapGL ℚ))

/-- `M_k(G)`, the weight-`k` modular symbols for a subgroup `G ≤ SL(2, ℤ)`: the quotient of `M_k` by
the relations `g x - x` (`g ∈ G`, `x ∈ M_k`), i.e. the `G`-coinvariants, and then by its torsion.
See more: Stein, *Modular Forms: A Computational Approach*, Definition 8.2, p. 123.
Catalogue: nt-def-modular-symbols-3. -/
abbrev SubgroupModularSymbols (k : ℕ) (G : Subgroup SL(2, ℤ)) : Type :=
  Representation.Coinvariants ((WeightModularSymbols.rep k).comp G.subtype) ⧸
    Submodule.torsion ℤ (Representation.Coinvariants ((WeightModularSymbols.rep k).comp G.subtype))

namespace SubgroupModularSymbols

/-- The class in `M_k(G)` of a symbol `x ∈ M_k` (the source writes it `x`, with `G` understood).
See more: Stein, *Modular Forms: A Computational Approach*, Definition 8.2, p. 123.
Catalogue: nt-def-modular-symbols-3. -/
def mk (k : ℕ) (G : Subgroup SL(2, ℤ)) : WeightModularSymbols k →ₗ[ℤ] SubgroupModularSymbols k G :=
  Submodule.mkQ _ ∘ₗ Representation.Coinvariants.mk ((WeightModularSymbols.rep k).comp G.subtype)

/-- `M_k(G; R) = M_k(G) ⊗_ℤ R` for a commutative ring `R`, written `R ⊗[ℤ] M_k(G)` (an `R`-module).
See more: Stein, *Modular Forms: A Computational Approach*, §8.1, unnumbered, p. 124.
Catalogue: nt-def-modular-symbols-over-a-ring-m-k-g-r. -/
abbrev OverRing (k : ℕ) (G : Subgroup SL(2, ℤ)) (R : Type*) [CommRing R] : Type _ :=
  R ⊗[ℤ] SubgroupModularSymbols k G

/-- The Manin symbol `[P, g] = g (P {0, ∞}) ∈ M_k(G)` for `g ∈ SL(2, ℤ)`, as a linear map in
`P ∈ ℤ[X,Y]_{k-2}`; it depends only on the right coset `G g` (see `ManinSymbols.eval`).
See more: Stein, *Modular Forms: A Computational Approach*, §8.2, unnumbered, p. 124.
Catalogue: nt-def-manin-symbols-3. -/
def maninSymbol (k : ℕ) (G : Subgroup SL(2, ℤ)) (g : SL(2, ℤ)) :
    homogeneousSubmodule (Fin 2) ℤ (k - 2) →ₗ[ℤ] SubgroupModularSymbols k G :=
  (mk k G ∘ₗ WeightModularSymbols.rep k g) ∘ₗ
    (TensorProduct.mk ℤ _ _).flip (ModularSymbols.symbol ((0 : ℚ) : OnePoint ℚ) ∞)

/-- The weight-`k` Manin symbol `(i, c, d)` for `Γ₁(N)`, `0 ≤ i ≤ k - 2`: `[X^i Y^{k-2-i}, γ]` for a
`γ ∈ SL(2, ℤ)` whose bottom row is `(c, d)` mod `N`. The pair `(c, d) ∈ (ℤ/Nℤ)²` comes with such a
`γ` (so `gcd(c, d, N) = 1`; the converse is the source's Proposition 8.6); one is chosen.
See more: Stein, *Modular Forms: A Computational Approach*, §8.2.1, unnumbered, p. 127.
Catalogue: nt-def-manin-symbols-2. -/
def gamma1ManinSymbol (k N : ℕ) (i : Fin (k - 1)) (c d : ZMod N)
    (h : ∃ γ : SL(2, ℤ), ((γ 1 0 : ℤ) : ZMod N) = c ∧ ((γ 1 1 : ℤ) : ZMod N) = d) :
    SubgroupModularSymbols k (Gamma1 N) :=
  maninSymbol k (Gamma1 N) h.choose ⟨X 0 ^ (i : ℕ) * X 1 ^ (k - 2 - i), by
    have hi : (i : ℕ) + (k - 2 - i) = k - 2 := by have := i.isLt; omega
    exact (mem_homogeneousSubmodule _ _).2 (by
      simpa only [hi] using (isHomogeneous_X_pow (R := ℤ) (0 : Fin 2) i).mul
        (isHomogeneous_X_pow (1 : Fin 2) (k - 2 - i)))⟩

end SubgroupModularSymbols

/-- The formal weight-`k` Manin symbols `[P, G g]` for `G ≤ SL(2, ℤ)`: the abelian group generated
by pairs of `P ∈ ℤ[X,Y]_{k-2}` and a right coset `G g ∈ G \ SL(2, ℤ)`, linear in `P`, i.e.
`ℤ[X,Y]_{k-2} ⊗ ℤ[G \ SL(2, ℤ)]`, right cosets being `Quotient (QuotientGroup.rightRel G)`.
See more: Stein, *Modular Forms: A Computational Approach*, §8.2, unnumbered, p. 124.
Catalogue: nt-def-manin-symbols-3. -/
abbrev ManinSymbols (k : ℕ) (G : Subgroup SL(2, ℤ)) : Type :=
  homogeneousSubmodule (Fin 2) ℤ (k - 2) ⊗[ℤ] (Quotient (QuotientGroup.rightRel G) →₀ ℤ)

namespace ManinSymbols

/-- The value in `M_k(G)` of a formal Manin symbol, `[P, G g] ↦ g (P {0, ∞})`; well defined because
`(γ g)(P {0, ∞}) = g (P {0, ∞})` in `M_k(G)` for `γ ∈ G`.
See more: Stein, *Modular Forms: A Computational Approach*, §8.2, unnumbered, p. 124.
Catalogue: nt-def-manin-symbols-3. -/
def eval (k : ℕ) (G : Subgroup SL(2, ℤ)) : ManinSymbols k G →ₗ[ℤ] SubgroupModularSymbols k G :=
  TensorProduct.lift (Finsupp.linearCombination ℤ
    (Quotient.lift (SubgroupModularSymbols.maninSymbol k G) fun a b hab => by
      have h : b * a⁻¹ ∈ G := QuotientGroup.rightRel_apply.1 hab
      have hk : SubgroupModularSymbols.mk k G ∘ₗ WeightModularSymbols.rep k a =
          SubgroupModularSymbols.mk k G ∘ₗ WeightModularSymbols.rep k b := LinearMap.ext fun x => by
        have e : WeightModularSymbols.rep k b x =
            WeightModularSymbols.rep k (b * a⁻¹) (WeightModularSymbols.rep k a x) := by
          rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]
        exact (congrArg (Submodule.mkQ _) (Representation.Coinvariants.mk_self_apply
          ((WeightModularSymbols.rep k).comp G.subtype) ⟨b * a⁻¹, h⟩
          (WeightModularSymbols.rep k a x))).symm.trans
            (congrArg (SubgroupModularSymbols.mk k G) e).symm
      exact congrArg (· ∘ₗ (TensorProduct.mk ℤ _ _).flip
        (ModularSymbols.symbol ((0 : ℚ) : OnePoint ℚ) ∞)) hk)).flip

/-- The right action of `SL(2, ℤ)` on the formal Manin symbols, `[P, G g] h = [h⁻¹ P, G g h]`, as a
representation of `SL(2, ℤ)ᵐᵒᵖ` (both `P ↦ h⁻¹ P` and `G g ↦ G g h` are right actions).
See more: Stein, *Modular Forms: A Computational Approach*, §8.2, unnumbered, p. 125.
Catalogue: nt-con-right-action-on-manin-symbols. -/
def rightRep (k : ℕ) (G : Subgroup SL(2, ℤ)) :
    Representation ℤ SL(2, ℤ)ᵐᵒᵖ (ManinSymbols k G) :=
  Representation.tprod
    ((ModularSymbols.polyRep ℤ (k - 2)).comp (MulEquiv.inv' SL(2, ℤ)).symm.toMonoidHom)
    { toFun := fun h => Finsupp.lmapDomain ℤ ℤ (Quotient.map' (· * h.unop) fun a b hab =>
        (QuotientGroup.rightRel_apply (s := G)).2 (by
          simpa only [_root_.mul_inv_rev, mul_assoc, mul_inv_cancel_left] using
            (QuotientGroup.rightRel_apply (s := G) (x := a) (y := b)).1 hab))
      map_one' := Finsupp.lhom_ext fun q n => by
        obtain ⟨g, rfl⟩ := Quotient.mk''_surjective q
        simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Quotient.map'_mk'',
          MulOpposite.unop_one, mul_one, Module.End.one_apply]
      map_mul' := fun h₁ h₂ => Finsupp.lhom_ext fun q n => by
        obtain ⟨g, rfl⟩ := Quotient.mk''_surjective q
        simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Quotient.map'_mk'',
          MulOpposite.unop_mul, mul_assoc, Module.End.mul_apply] }

/-- The diamond operator `⟨d⟩` on the formal Manin symbols for `Γ₁(N)`, `d` an integer prime to `N`:
`⟨d⟩ [P, Γ₁(N) g] = [P, Γ₁(N) γ g]` with `γ = (x -y; N d) ∈ Γ₀(N)`, `x d + y N = 1`. If `g` has
bottom row `(u, v)`, `γ g` has bottom row `(d u, d v)` mod `N`: this is
`⟨d⟩[P, (u, v)] = [P, (du, dv)]`.
It is well defined since `Γ₁(N)` is normal in `Γ₀(N)`.
See more: Stein, *Modular Forms: A Computational Approach*, §8.2.2, unnumbered, p. 128.
Catalogue: nt-con-diamond-operator-2. -/
def diamond (k N : ℕ) (d : ℤ) (hd : IsCoprime d N) : Module.End ℤ (ManinSymbols k (Gamma1 N)) :=
  let γ : SL(2, ℤ) := ⟨!![hd.choose, -hd.choose_spec.choose; (N : ℤ), d], by
    rw [det_fin_two_of]; linear_combination hd.choose_spec.choose_spec⟩
  have hγ : γ ∈ Gamma0 N := Gamma0_mem.2 (by
    simp only [Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one,
      Int.cast_natCast, CharP.cast_eq_zero, γ])
  LinearMap.lTensor _ (Finsupp.lmapDomain ℤ ℤ (Quotient.map' (γ * ·) fun a b hab => by
    have h : b * a⁻¹ ∈ Gamma1 N := QuotientGroup.rightRel_apply.1 hab
    have h0 : b * a⁻¹ ∈ Gamma0 N := Gamma1_in_Gamma0 N h
    have hc : γ * (b * a⁻¹) * γ⁻¹ ∈ Gamma0 N := mul_mem (mul_mem hγ h0) (inv_mem hγ)
    have h1 : Gamma0Map N ⟨_, hc⟩ = 1 := by
      change Gamma0Map N (⟨γ, hγ⟩ * ⟨_, h0⟩ * ⟨γ, hγ⟩⁻¹) = 1
      rw [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]
      exact ((Gamma1_mem N _).1 h).2.1
    refine (QuotientGroup.rightRel_apply (s := Gamma1 N)).2 ?_
    simpa only [_root_.mul_inv_rev, mul_assoc] using (Gamma1_mem N (γ * (b * a⁻¹) * γ⁻¹)).2
      ((Gamma1_to_Gamma0_mem ⟨_, hc⟩).1 (Gamma1_mem'.2 h1))))

end ManinSymbols
