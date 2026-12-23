import Canon.NumberTheory.ModularForms.ModularSymbols.Pairing

open Matrix MvPolynomial CongruenceSubgroup
open scoped MatrixGroups TensorProduct

noncomputable section

namespace ZMod

/-- Algorithm 8.29, reduction in `ℙ¹(ℤ/Nℤ)` to canonical form: for `gcd(u, v, N) = 1` it returns
the pair `(u₀, v₀)` least, for `(u', v') ↦ u' N + v'` on least residues, among the `(s u, s v)`
(`s` a unit), i.e. Stein's `(g, v')` with `g = gcd(u, N)` and `v'` minimal, with the least unit
`s` (as `0 ≤ s ≤ N`) such that `(u, v) = (s u₀, s v₀)`; else `((0, 0), 0)`, and always for `N = 0`.
See more: Stein, *Modular Forms: A Computational Approach*, Algorithm 8.29, p. 145.
Catalogue: nt-con-reduction-in-p1-z-nz-to-canonical-form. -/
def p1Reduce (N : ℕ) (u v : ZMod N) : (ZMod N × ZMod N) × ZMod N :=
  let S := (List.range (N + 1)).filter (Nat.Coprime · N)
  let m := ((S.map fun s : ℕ => ((s : ZMod N) * u).val * N + ((s : ZMod N) * v).val).min?).getD 0
  let p : ZMod N × ZMod N := (((m / N : ℕ) : ZMod N), ((m % N : ℕ) : ZMod N))
  if (u.val.gcd v.val).gcd N = 1 then
    (p, ((S.find? fun s : ℕ => (s : ZMod N) * p.1 = u ∧ (s : ZMod N) * p.2 = v).getD 0 : ℕ))
  else ((0, 0), 0)

/-- Algorithm 8.32, the sorted list of the canonical representatives (`p1Reduce`) of the points of
`ℙ¹(ℤ/Nℤ)`, by increasing `u N + v`: `(0, 1)`, then `(1, 0), …, (1, N - 1)`, then those with
`u = gcd(u, N) > 1`. For `N = 1` it is `[(0, 0)]`, the one point of `ℙ¹(ℤ/1ℤ)`.
See more: Stein, *Modular Forms: A Computational Approach*, Algorithm 8.32, p. 146.
Catalogue: nt-con-listing-all-elements-of-p1-z-nz. -/
def p1List (N : ℕ) : List (ZMod N × ZMod N) :=
  ((List.range (N * N)).map fun m : ℕ => (((m / N : ℕ) : ZMod N), ((m % N : ℕ) : ZMod N))).filter
    fun p => (p.1.val.gcd p.2.val).gcd N = 1 ∧ (p1Reduce N p.1 p.2).1 = p

end ZMod

/-- The Manin symbol `(i, u, v) = [X^i Y^{k-2-i}, (u, v)] ∈ M_k(Γ₀(N))`, `0 ≤ i ≤ k - 2`: the symbol
`[X^i Y^{k-2-i}, γ]` of a `γ ∈ SL(2, ℤ)` with bottom row `(u, v)` mod `N` (one is chosen; `h` says
that `(u, v)` lifts, so `gcd(u, v, N) = 1`). The value depends on `(u, v)` up to units only.
See more: Stein, *Modular Forms: A Computational Approach*, §8.7, unnumbered, p. 144.
Catalogue: nt-not-manin-symbols. -/
def SubgroupModularSymbols.gamma0ManinSymbol (k N : ℕ) (i : Fin (k - 1)) (u v : ZMod N)
    (h : ∃ γ : SL(2, ℤ), ((γ 1 0 : ℤ) : ZMod N) = u ∧ ((γ 1 1 : ℤ) : ZMod N) = v) :
    SubgroupModularSymbols k (Gamma0 N) :=
  maninSymbol k (Gamma0 N) h.choose ⟨X 0 ^ (i : ℕ) * X 1 ^ (k - 2 - i), by
    have hi : (i : ℕ) + (k - 2 - i) = k - 2 := by have := i.isLt; omega
    exact (mem_homogeneousSubmodule _ _).2 (by
      simpa only [hi] using (isHomogeneous_X_pow (R := ℤ) (0 : Fin 2) i).mul
        (isHomogeneous_X_pow (1 : Fin 2) (k - 2 - i)))⟩

namespace ModularSymbols

/-- `η = (-1 0; 0 1) ∈ GL(2, R)`, with `η⁻¹ = η`; on `ℙ¹(ℚ)` it is `α ↦ -α`, and through the
adjugate (`glPolyRep`) it sends `P(X, Y)` to `P(X, -Y)`.
See more: Stein, *Modular Forms: A Computational Approach*, §8.5, (8.5.7)–(8.5.8), p. 141.
Catalogue: nt-def-star-involution. -/
def eta (R : Type*) [CommRing R] : GL (Fin 2) R :=
  ⟨!![-1, 0; 0, 1], !![-1, 0; 0, 1],
    by simp only [cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd, vecMul_cons, head_cons, neg_smul,
      one_smul, neg_cons, neg_neg, neg_zero, neg_empty, tail_cons, zero_smul, empty_vecMul,
      add_zero, zero_add, empty_mul, Equiv.symm_apply_apply, one_fin_two],
    by simp only [cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd, vecMul_cons, head_cons, neg_smul,
      one_smul, neg_cons, neg_neg, neg_zero, neg_empty, tail_cons, zero_smul, empty_vecMul,
      add_zero, zero_add, empty_mul, Equiv.symm_apply_apply, one_fin_two]⟩

/-- The plus-one quotient `V⁺ = V / (ι - 1) V` of a module with an involution `ι`; for `V` the
(cuspidal) modular symbols and `ι = ι*` it is `S_k(N, ε; ℂ)⁺` (`M_k(N, ε)⁺`); `V / (ι + 1) V` is
that of `-ι`.
See more: Stein, *Modular Forms: A Computational Approach*, §9.3, unnumbered, p. 165.
Catalogue: nt-def-plus-one-quotient-of-modular-symbols. -/
abbrev plusOneQuotient {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (ι : Module.End R V) : Type _ :=
  V ⧸ LinearMap.range (ι - 1)

end ModularSymbols

open ModularSymbols

/-- The star involution on `M_k`, `ι*(P(X, Y) {α, β}) = -P(X, -Y) {-α, -β}`, i.e. `-η`.
See more: Stein, *Modular Forms: A Computational Approach*, §8.5, (8.5.7)–(8.5.8), p. 141.
Catalogue: nt-def-star-involution. -/
def WeightModularSymbols.star (k : ℕ) : Module.End ℤ (WeightModularSymbols k) :=
  TensorProduct.map (-glPolyRep ℤ (k - 2) (eta ℤ)) (glRep (eta ℚ))

namespace SubgroupModularSymbols

/-- The star involution `ι* = -η` on `M_k(Γ; ℚ)`, `ι*(P(X, Y) {α, β}) = -P(X, -Y) {-α, -β}`, for
`η Γ η = Γ` (`hΓ`: `η Γ η ⊆ Γ` in `GL(2, ℚ)`, equivalent as `η² = 1`); well defined as
`η γ = (η γ η) η`.
See more: Stein, *Modular Forms: A Computational Approach*, §8.5, (8.5.7)–(8.5.8), p. 141.
Catalogue: nt-def-star-involution. -/
def ratStar (k : ℕ) (Γ : Subgroup SL(2, ℤ))
    (hΓ : ∀ g ∈ Γ.map (SpecialLinearGroup.mapGL ℚ),
      eta ℚ * g * eta ℚ ∈ Γ.map (SpecialLinearGroup.mapGL ℚ)) :
    Module.End ℚ (RatCoinvariants k Γ) :=
  let η := eta ℚ
  let ρ := WeightModularSymbols.ratRep k
  Representation.Coinvariants.lift _ (-(Representation.Coinvariants.mk _ ∘ₗ ρ η)) fun γ =>
    LinearMap.ext fun x => by
      have e := Representation.Coinvariants.mk_self_apply
        (ρ.comp (Γ.map (SpecialLinearGroup.mapGL ℚ)).subtype) ⟨η * γ * η, hΓ γ γ.2⟩ (ρ η x)
      change -Representation.Coinvariants.mk _ (ρ η (ρ γ x)) =
        -Representation.Coinvariants.mk _ (ρ η x)
      rw [← e, show ρ η (ρ γ x) = ρ (η * γ * η) (ρ η x) by
        rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul, mul_assoc _ η η,
          show η * η = 1 from Units.ext η.val_inv, mul_one]]
      rfl

/-- `S_k(Γ)^ε` (`ε = ±1`), the `ε`-eigenspace of `ι*` on the cuspidal symbols `S_k(Γ)`: the
`x ∈ S_k(Γ)` with `ι* x = ε x` (read in `M_k(Γ; ℚ)`, into which `M_k(Γ)` embeds).
See more: Stein, *Modular Forms: A Computational Approach*, §8.5, unnumbered, p. 141.
Catalogue: nt-def-plus-and-minus-eigenspaces-of-the-star-involution. -/
def cuspidalSign (k : ℕ) (Γ : Subgroup SL(2, ℤ))
    (hΓ : ∀ g ∈ Γ.map (SpecialLinearGroup.mapGL ℚ),
      eta ℚ * g * eta ℚ ∈ Γ.map (SpecialLinearGroup.mapGL ℚ)) (ε : ℤˣ) :
    Submodule ℤ (SubgroupModularSymbols k Γ) :=
  cuspidal k Γ ⊓ ((Module.End.eigenspace (ratStar k Γ hΓ) ((ε : ℤ) : ℚ)).restrictScalars ℤ).comap
    (toRatCoinvariants k Γ)

/-- The plus part `M_k(Γ₀(N); ℚ)⁺ = M_k(Γ₀(N); ℚ) / (x - ι* x)`, i.e. the relations
`x + x I = 0` added to the Manin presentation; `Γ₀(N)` is `η`-stable (`(a b; c d) ↦ (a -b; -c d)`).
See more: Stein, *Modular Forms: A Computational Approach*, Example 8.37, prose, p. 154.
Catalogue: nt-def-plus-part-1-eigenspace-of-the-star-involution-of-a-space-of. -/
abbrev gamma0PlusPart (k N : ℕ) : Type :=
  plusOneQuotient (ratStar k (Gamma0 N) (by
    intro g hg
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.1 hg
    refine Subgroup.mem_map.2 ⟨⟨!![γ 0 0, -γ 0 1; -γ 1 0, γ 1 1], by
      have h := γ.det_coe
      rw [det_fin_two] at h; rw [det_fin_two_of]; linear_combination h⟩, Gamma0_mem.2 ?_,
      Units.ext ?_⟩
    · simp only [Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one,
        Int.cast_neg, Gamma0_mem.1 hγ, neg_zero]
    · change Matrix.map !![γ 0 0, -γ 0 1; -γ 1 0, γ 1 1] (algebraMap ℤ ℚ) = _
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.isValue, algebraMap_int_eq, Int.coe_castRingHom, Fin.zero_eta, Fin.mk_one,
          map_apply, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one,
          Int.cast_neg, eta, Units.val_mul, SpecialLinearGroup.mapGL_coe_matrix,
          SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, cons_mul, Nat.succ_eq_add_one,
          Nat.reduceAdd, empty_mul, Equiv.symm_apply_apply, mul_apply, vecMul, dotProduct,
          Fin.sum_univ_two, neg_mul, one_mul, zero_mul, add_zero, zero_add, Finset.sum_neg_distrib,
          mul_neg, mul_one, mul_zero, neg_neg]))

/-- Algorithm 8.38 (the Manin presentation of `M_k(Γ₀(N); ℚ)` or of its sign quotient): the map
sending each formal Manin symbol to its class in `M_k(Γ; ℚ)` (sign `ε = 0`) or in
`M_k(Γ; ℚ) / (ι* - ε)` (`ε = ±1`), the quotient by `ε (ι* - ε)`; its matrix is the output `R`.
See more: Stein, *Modular Forms: A Computational Approach*, Algorithm 8.38, p. 154.
Catalogue: nt-con-refined-algorithm-for-the-modular-symbols-presentation. -/
def maninPresentation (k : ℕ) (Γ : Subgroup SL(2, ℤ))
    (hΓ : ∀ g ∈ Γ.map (SpecialLinearGroup.mapGL ℚ),
      eta ℚ * g * eta ℚ ∈ Γ.map (SpecialLinearGroup.mapGL ℚ)) (ε : SignType) :
    ManinSymbols k Γ →ₗ[ℤ]
      RatCoinvariants k Γ ⧸ LinearMap.range ((ε : ℚ) • (ratStar k Γ hΓ - (ε : ℚ) • 1)) :=
  (Submodule.mkQ _).restrictScalars ℤ ∘ₗ toRatCoinvariants k Γ ∘ₗ ManinSymbols.eval k Γ

end SubgroupModularSymbols

/-- The involution `ι` on `S_k(Γ) ⊕ S̄_k(Γ)` adjoint to `ι*` for the integration pairing:
`⟨ι F, x⟩ = ⟨F, ι* x⟩` for every `x ∈ M_k`, `ι² = 1`. The source gives no formula.
See more: Stein, *Modular Forms: A Computational Approach*, §8.5, unnumbered, p. 141.
Catalogue: nt-def-the-involution-on-modular-forms. -/
structure CuspForm.StarAdjoint (k : ℕ) (Γ : Subgroup SL(2, ℤ)) where
  /-- The map `ι` on pairs `(f₁, f̄₂)`. -/
  toLinearMap : Module.End ℂ
    (CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k × CuspForm.antiholomorphicSpace Γ k)
  /-- `ι ∘ ι = 1`. -/
  involutive : toLinearMap * toLinearMap = 1
  /-- `⟨ι F, x⟩ = ⟨F, ι* x⟩`. -/
  adjoint : ∀ F x, WeightModularSymbols.period k (toLinearMap F).1 (toLinearMap F).2 x =
    WeightModularSymbols.period k F.1 F.2 (WeightModularSymbols.star k x)
