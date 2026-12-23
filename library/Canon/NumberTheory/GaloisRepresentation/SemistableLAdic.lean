import Canon.AlgebraicGeometry.Perverse.WeilGroup
import Canon.NumberTheory.GaloisRepresentation.Purity
import Canon.NumberTheory.GaloisRepresentation.WeilDeligne
import Canon.NumberTheory.LocalField.Ramification
import Canon.NumberTheory.ModularForms.DeligneSerre.Geometric
import Canon.NumberTheory.PAdicHodge.PotentiallySemistable.Admissible
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.RingTheory.Polynomial.Basic

open Polynomial TensorProduct

namespace ValuationSubring

variable {K Ks : Type*} [Field K] [Field Ks] [Algebra K Ks] (A : ValuationSubring Ks)
  (ℓ : ℕ) (ϖ : K)

/-- `P_{K,ℓ}`: the elements of the inertia group `I_K` (of the valuation ring `A` of `K^s`) that
fix every `ℓ`-power root of the uniformiser `ϖ`, i.e. the inverse image in `I_K` of
`∏_{ℓ' ≠ p, ℓ} ℤ_{ℓ'}(1)` under `I_K/P_K ≅ ∏_{ℓ' ≠ p} ℤ_{ℓ'}(1)`. A subgroup of the decomposition
group `D_A`, which is `G_K` for `K` local.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, p. 10, unnumbered.
Catalogue: nt-con-the-groups-p-k-and-g-k. -/
noncomputable def ellInertiaKernel : Subgroup (A.decompositionSubgroup K) :=
  A.inertiaSubgroup K ⊓ (fixingSubgroup (Ks ≃ₐ[K] Ks)
    {x : Ks | ∃ n : ℕ, x ^ ℓ ^ n = algebraMap K Ks ϖ}).comap (A.decompositionSubgroup K).subtype

/-- `P_{K,ℓ}` is normal in the decomposition group `D_A` (`G_K` for `K` local): the inertia group
is a kernel, and `τ σ τ⁻¹` fixes `y` whenever `σ` fixes the `ℓ`-power root `τ⁻¹ y` of `ϖ`. This is
the instance that makes `G_{K,ℓ} = D_A / P_{K,ℓ}` a group.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, p. 10, unnumbered.
Catalogue: nt-con-the-groups-p-k-and-g-k. -/
instance ellInertiaKernel_normal : (A.ellInertiaKernel ℓ ϖ).Normal where
  conj_mem σ hσ τ := by
    refine ⟨(MonoidHom.normal_ker _).conj_mem σ hσ.1 τ, (mem_fixingSubgroup_iff _).2 ?_⟩
    rintro y ⟨n, hy⟩
    have h := (mem_fixingSubgroup_iff _).1 hσ.2 ((τ : Ks ≃ₐ[K] Ks)⁻¹ • y)
      ⟨n, by rw [AlgEquiv.smul_def, ← map_pow, hy, AlgEquiv.commutes]⟩
    exact (congrArg ((τ : Ks ≃ₐ[K] Ks) • ·) h).trans (smul_inv_smul _ _)

/-- `G_{K,ℓ} = G_K / P_{K,ℓ}` (with `D_A = G_K` for `K` local).
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, p. 10, unnumbered.
Catalogue: nt-con-the-groups-p-k-and-g-k. -/
abbrev ellTameQuotient : Type _ := A.decompositionSubgroup K ⧸ A.ellInertiaKernel ℓ ϖ

end ValuationSubring

namespace FDRep

variable (ℓ : ℕ) [Fact ℓ.Prime] {G : Type} [Group G] [TopologicalSpace G] (I : Subgroup G)

/-- An ℓ-adic representation `V` has potentially good reduction: it is continuous and
`ρ(I_K)` is finite.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 1.22(2).
Catalogue: nt-def-potentially-good-reduction. -/
def IsPotentiallyGoodReduction (V : FDRep ℚ_[ℓ] G) : Prop :=
  PAdicHodge.IsContinuousRep ℓ V ∧ (V.ρ '' (I : Set G)).Finite

/-- An ℓ-adic representation `V` is semi-stable: it is continuous and `I_K` acts unipotently,
`ρ(g) - 1` nilpotent for `g ∈ I_K`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 1.22(3).
Catalogue: nt-def-semi-stable-adic-representation. -/
def IsSemistable (V : FDRep ℚ_[ℓ] G) : Prop :=
  PAdicHodge.IsContinuousRep ℓ V ∧ ∀ g ∈ I, IsNilpotent (V.ρ g - 1)

end FDRep
variable {ℓ : ℕ} [Fact ℓ.Prime] {G : Type} [Group G]

namespace Representation

/-- `V_ℓ(E)` of the Tate curve: `ℚ_ℓ²` with `g e₁ = χ(g) e₁` (the line `ℚ_ℓ(1)`) and
`g e₂ = e₂ + κ(g) e₁` (quotient `ℚ_ℓ`), `κ` the extension class (a cocycle for `χ`).
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, p. 13, unnumbered.
Catalogue: nt-con-the-adic-representation-attached-to-the-tate-curve. -/
noncomputable def tateCurve (χ : G →* ℚ_[ℓ]ˣ) (κ : G → ℚ_[ℓ])
    (hκ : ∀ g h, κ (g * h) = κ g + χ g * κ h) : Representation ℚ_[ℓ] G (Fin 2 → ℚ_[ℓ]) where
  toFun g := Matrix.mulVecLin !![(χ g : ℚ_[ℓ]), κ g; 0, 1]
  map_one' := by
    have h1 : κ 1 = 0 := by
      have h := hκ 1 1
      rw [mul_one, map_one, Units.val_one, one_mul] at h
      calc κ 1 = κ 1 + κ 1 - κ 1 := (add_sub_cancel_right _ _).symm
        _ = 0 := by rw [← h, sub_self]
    rw [Module.End.one_eq_id, ← Matrix.mulVecLin_one]; congr 1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [map_one, Units.val_one, h1, Fin.zero_eta, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.one_apply_eq,
        Fin.mk_one, Matrix.cons_val_one, ne_eq, zero_ne_one, not_false_eq_true,
        Matrix.one_apply_ne, one_ne_zero]
  map_mul' g h := by
    show _ = Matrix.mulVecLin _ ∘ₗ Matrix.mulVecLin _
    rw [← Matrix.mulVecLin_mul]; congr 1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [map_mul, Units.val_mul, hκ, Fin.zero_eta, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_mul,
        Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.vecMul_cons, Matrix.head_cons,
        Matrix.smul_cons, smul_eq_mul, Matrix.smul_empty, Matrix.tail_cons, mul_zero, mul_one,
        Matrix.empty_vecMul, add_zero, add_comm, Matrix.add_cons, zero_add,
        Matrix.empty_add_empty, zero_smul, one_smul, Matrix.empty_mul,
        _root_.Equiv.symm_apply_apply, Fin.mk_one, Matrix.cons_val_one]

/-- The indecomposable semi-stable representation `V_n`: `G` acts through `t : G → ℤ_ℓ` (the
identification `G_{K,ℓ} ≅ ℤ_ℓ(1)`, `t ↦ 1`) on polynomials of degree `< n` by `p(u) ↦ p(u + a)`;
in the basis `binom(u, n-1), …, binom(u, 0)` the generator acts by the unipotent Jordan block.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, p. 12-13, unnumbered.
Catalogue: nt-con-the-indecomposable-semi-stable-representation-of-each-dimens. -/
noncomputable def indecomposableSemistable (t : G →* Multiplicative ℤ_[ℓ]) (n : ℕ) :
    Representation ℚ_[ℓ] G (degreeLT ℚ_[ℓ] n) where
  toFun g := (taylor ((Multiplicative.toAdd (t g) : ℤ_[ℓ]) : ℚ_[ℓ])).restrict fun p hp => by
    rw [mem_degreeLT, degree_taylor]; exact mem_degreeLT.1 hp
  map_one' := by
    ext p
    simp only [map_one, toAdd_one, PadicInt.coe_zero, taylor_zero', LinearMap.coe_restrict_apply,
      LinearMap.id_coe, id_eq, Module.End.one_apply]
  map_mul' g h := by
    ext p
    simp only [map_mul, toAdd_mul, PadicInt.coe_add, LinearMap.coe_restrict_apply,
      Module.End.mul_apply, taylor_taylor]

end Representation

namespace PerfectoidTilt.CompatibleRoots

variable {K Ks : Type*} [Field K] [Field Ks] [Algebra K Ks]

omit [Fact ℓ.Prime] in
/-- The `n`-th root in a compatible system of `ℓ`-power roots of `a` is an `ℓⁿ`-th root of `a`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, p. 13, unnumbered.
Catalogue: nt-con-the-adic-representation-attached-to-the-tate-curve. -/
theorem root_pow_pow {a : Ks} (x : CompatibleRoots Ks ℓ a) (n : ℕ) : x.root n ^ ℓ ^ n = a := by
  induction n with
  | zero => rw [pow_zero, pow_one]; exact x.2
  | succ n ih =>
    have h : x.root (n + 1) ^ ℓ = x.root n := x.1.2 n
    rw [pow_succ', pow_mul, h, ih]

variable {q : K} (hq : q ≠ 0) (c : CompatibleRoots Ks ℓ (algebraMap K Ks q))
  {ε : CompatibleRoots Ks ℓ 1} (hε : ∀ n, IsPrimitiveRoot (ε.root n) (ℓ ^ n))

omit [Fact ℓ.Prime] in
/-- The coordinates of the Kummer cocycle: `σ(q^{1/ℓⁿ}) · (q^{1/ℓⁿ})⁻¹`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, p. 13, unnumbered.
Catalogue: nt-con-the-adic-representation-attached-to-the-tate-curve. -/
theorem kummerCocycle_root (σ : Ks ≃ₐ[K] Ks) (n : ℕ) :
    (c.kummerCocycle hq σ).root n = σ (c.root n) * (c.root n)⁻¹ := rfl

/-- The level-`n` Kummer exponent `aₙ(σ) ∈ ℤ/ℓⁿ` of `q`, read against the generator `ε` of
`ℤ_ℓ(1)`: `σ(q^{1/ℓⁿ}) / q^{1/ℓⁿ} = ζ_{ℓⁿ}^{aₙ(σ)}`, through `IsPrimitiveRoot.zmodEquivZPowers`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, p. 13, unnumbered.
Catalogue: nt-con-the-adic-representation-attached-to-the-tate-curve. -/
noncomputable def kummerExponentMod (σ : Ks ≃ₐ[K] Ks) (n : ℕ) : ZMod (ℓ ^ n) :=
  ((hε n).isUnit_unit' (NeZero.ne _)).zmodEquivZPowers.symm
    (Additive.ofMul ⟨rootsOfUnity.mkOfPowEq _ ((c.kummerCocycle hq σ).root_pow_pow n), by
      rw [((hε n).isUnit_unit' (NeZero.ne _)).zpowers_eq]
      exact (rootsOfUnity.mkOfPowEq _ _).2⟩)

/-- `ζ_{ℓⁿ}^{aₙ(σ)} = σ(q^{1/ℓⁿ}) / q^{1/ℓⁿ}`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, p. 13, unnumbered.
Catalogue: nt-con-the-adic-representation-attached-to-the-tate-curve. -/
theorem pow_kummerExponentMod (σ : Ks ≃ₐ[K] Ks) (n : ℕ) :
    ε.root n ^ (kummerExponentMod hq c hε σ n).val = (c.kummerCocycle hq σ).root n := by
  have h := ((hε n).isUnit_unit' (NeZero.ne _)).zmodEquivZPowers.apply_symm_apply
    (Additive.ofMul ⟨rootsOfUnity.mkOfPowEq _ ((c.kummerCocycle hq σ).root_pow_pow n), by
      rw [((hε n).isUnit_unit' (NeZero.ne _)).zpowers_eq]
      exact (rootsOfUnity.mkOfPowEq _ _).2⟩)
  rw [← ZMod.natCast_zmod_val (((hε n).isUnit_unit' (NeZero.ne _)).zmodEquivZPowers.symm _),
    IsPrimitiveRoot.zmodEquivZPowers_apply_coe_nat] at h
  exact congrArg (fun x => ((Additive.toMul x : Subgroup.zpowers _) : Ksˣ) : _ → Ks) h

/-- Uniqueness of the level-`n` exponent: `ζ_{ℓⁿ}^m = σ(q^{1/ℓⁿ}) / q^{1/ℓⁿ}` forces
`m ≡ aₙ(σ) (mod ℓⁿ)`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, p. 13, unnumbered.
Catalogue: nt-con-the-adic-representation-attached-to-the-tate-curve. -/
theorem natCast_eq_kummerExponentMod {σ : Ks ≃ₐ[K] Ks} {n m : ℕ}
    (hm : ε.root n ^ m = (c.kummerCocycle hq σ).root n) :
    (m : ZMod (ℓ ^ n)) = kummerExponentMod hq c hε σ n := by
  have hmod : m % ℓ ^ n = (kummerExponentMod hq c hε σ n).val := by
    refine (hε n).pow_inj (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne _)))
      (ZMod.val_lt _) ?_
    have h := pow_mod_orderOf (ε.root n) m
    rw [← (hε n).eq_orderOf] at h
    rw [h, hm, pow_kummerExponentMod]
  rw [← ZMod.natCast_mod, hmod, ZMod.natCast_zmod_val]

/-- The exponents are compatible: `aₙ₊₁(σ) ≡ aₙ(σ) (mod ℓⁿ)`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, p. 13, unnumbered.
Catalogue: nt-con-the-adic-representation-attached-to-the-tate-curve. -/
theorem cast_kummerExponentMod_succ (σ : Ks ≃ₐ[K] Ks) (n : ℕ) :
    (((kummerExponentMod hq c hε σ (n + 1)).val : ℕ) : ZMod (ℓ ^ n)) =
      kummerExponentMod hq c hε σ n := by
  refine natCast_eq_kummerExponentMod hq c hε ?_
  have h1 : ε.root (n + 1) ^ ℓ = ε.root n := ε.1.2 n
  have h2 : (c.kummerCocycle hq σ).root (n + 1) ^ ℓ = (c.kummerCocycle hq σ).root n :=
    (c.kummerCocycle hq σ).1.2 n
  rw [← h1, ← pow_mul, mul_comm, pow_mul, pow_kummerExponentMod, h2]

/-- `ℓⁿ ∣ aₙ₊₁(σ) - aₙ(σ)` for the representatives in `[0, ℓⁿ)`, the Cauchy condition.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, p. 13, unnumbered.
Catalogue: nt-con-the-adic-representation-attached-to-the-tate-curve. -/
theorem pow_dvd_kummerExponentMod_sub (σ : Ks ≃ₐ[K] Ks) (n : ℕ) :
    (ℓ : ℤ) ^ n ∣ ((kummerExponentMod hq c hε σ (n + 1)).val : ℤ) -
      (kummerExponentMod hq c hε σ n).val := by
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
    Int.cast_natCast, cast_kummerExponentMod_succ, ZMod.natCast_zmod_val, sub_self]

/-- The `ℤ_ℓ`-valued Kummer cocycle `a(σ) = lim aₙ(σ) ∈ ℤ_ℓ` of `q` against the generator `ε` of
`ℤ_ℓ(1)`: `σ(q^{1/ℓⁿ}) = ζ_{ℓⁿ}^{a(σ)} q^{1/ℓⁿ}` for every `n`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, p. 13, unnumbered.
Catalogue: nt-con-the-adic-representation-attached-to-the-tate-curve. -/
noncomputable def kummerExponent (σ : Ks ≃ₐ[K] Ks) : ℤ_[ℓ] :=
  PadicInt.ofIntSeq _ (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub
    (fun n => ((kummerExponentMod hq c hε σ n).val : ℤ)) ℓ
    (pow_dvd_kummerExponentMod_sub hq c hε σ))

/-- `a(σ) mod ℓⁿ = aₙ(σ)`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, p. 13, unnumbered.
Catalogue: nt-con-the-adic-representation-attached-to-the-tate-curve. -/
theorem toZModPow_kummerExponent (σ : Ks ≃ₐ[K] Ks) (n : ℕ) :
    PadicInt.toZModPow n (kummerExponent hq c hε σ) = kummerExponentMod hq c hε σ n :=
  (PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub _ ℓ (pow_dvd_kummerExponentMod_sub hq c hε σ)
    n).trans (by rw [Int.cast_natCast, ZMod.natCast_zmod_val])

/-- The `ℚ_ℓ`-valued Kummer cocycle `κ_q(σ) = a(σ) ∈ ℤ_ℓ ⊂ ℚ_ℓ` of `q ∈ K^×`, read against the
generator `ε` of `ℤ_ℓ(1)`: the extension class of `V_ℓ(E_q)`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, p. 13, unnumbered.
Catalogue: nt-con-the-adic-representation-attached-to-the-tate-curve. -/
noncomputable def padicKummerCocycle (σ : Ks ≃ₐ[K] Ks) : ℚ_[ℓ] :=
  (kummerExponent hq c hε σ : ℚ_[ℓ])

end PerfectoidTilt.CompatibleRoots

/-- `V_ℓ(E_q)` of the Tate curve `E_q`, `q ∈ K^×`: `Representation.tateCurve` at the cyclotomic
character `χ = cyclotomicCharacterGal ℓ ℚ_[ℓ] K Ks` and the Kummer cocycle `κ_q` of `q` read against
the generator `ε` of `ℤ_ℓ(1)` (`e₁ = ε`, `e₂ = (q^{1/ℓⁿ})ₙ`).
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, p. 13, unnumbered.
Catalogue: nt-con-the-adic-representation-attached-to-the-tate-curve. -/
noncomputable def Representation.tateCurveKummer {K Ks : Type} [Field K] [Field Ks]
    [Algebra K Ks] {q : K} (hq : q ≠ 0)
    (c : PerfectoidTilt.CompatibleRoots Ks ℓ (algebraMap K Ks q))
    {ε : PerfectoidTilt.CompatibleRoots Ks ℓ 1} (hε : ∀ n, IsPrimitiveRoot (ε.root n) (ℓ ^ n)) :
    Representation ℚ_[ℓ] (Ks ≃ₐ[K] Ks) (Fin 2 → ℚ_[ℓ]) :=
  Representation.tateCurve (cyclotomicCharacterGal ℓ ℚ_[ℓ] K Ks) (c.padicKummerCocycle hq hε)
    (by
      open PerfectoidTilt.CompatibleRoots in
      intro σ τ
      have : ∀ i, HasEnoughRootsOfUnity Ks (ℓ ^ i) := fun i =>
        ⟨⟨_, hε i⟩, rootsOfUnity.isCyclic _ _⟩
      have ha : kummerExponent hq c hε (σ * τ) = kummerExponent hq c hε σ +
          (cyclotomicCharacter Ks ℓ (MulSemiringAction.toRingAut (Ks ≃ₐ[K] Ks) Ks σ) : ℤ_[ℓ]) *
            kummerExponent hq c hε τ := by
        refine PadicInt.ext_of_toZModPow.1 fun n => ?_
        rw [map_add, map_mul, toZModPow_kummerExponent, toZModPow_kummerExponent,
          toZModPow_kummerExponent, ← ZMod.natCast_zmod_val (PadicInt.toZModPow n _),
          ← ZMod.natCast_zmod_val (kummerExponentMod hq c hε τ n),
          ← ZMod.natCast_zmod_val (kummerExponentMod hq c hε σ n), ← Nat.cast_mul,
          ← Nat.cast_add]
        refine (natCast_eq_kummerExponentMod hq c hε ?_).symm
        have hτ : (ε.root n ^ (kummerExponentMod hq c hε τ n).val) ^ ℓ ^ n = 1 := by
          rw [← pow_mul, mul_comm, pow_mul, (hε n).pow_eq_one, one_pow]
        rw [pow_add, pow_kummerExponentMod, pow_mul', ← cyclotomicCharacter.spec ℓ _ _ hτ,
          MulSemiringAction.toRingAut_apply, MulSemiringAction.toRingEquiv_apply_apply,
          pow_kummerExponentMod, kummerCocycle_root, kummerCocycle_root, kummerCocycle_root,
          AlgEquiv.smul_def, AlgEquiv.mul_apply, map_mul, map_inv₀]
        rcases eq_or_ne (c.root n) 0 with h | h
        · rw [h, inv_zero, mul_zero, mul_zero, zero_mul]
        · rw [mul_comm, mul_assoc, inv_mul_cancel_left₀ ((_root_.map_ne_zero σ).2 h)]
      rw [padicKummerCocycle, padicKummerCocycle, padicKummerCocycle, ha, PadicInt.coe_add,
        PadicInt.coe_mul]
      rfl)

namespace Polynomial

/-- The ring `B_ℓ = ℚ_ℓ[u]` with `G_K` acting by `ℚ_ℓ`-algebra maps, `g u = χ(g)⁻¹ (u + κ(g))`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §1.3.2, p. 14.
Catalogue: nt-con-the-ring-b-attached-to-the-tate-curve. -/
noncomputable def tateCurveAction (χ : G →* ℚ_[ℓ]ˣ) (κ : G → ℚ_[ℓ]) (g : G) :
    ℚ_[ℓ][X] →ₐ[ℚ_[ℓ]] ℚ_[ℓ][X] :=
  aeval ((χ g : ℚ_[ℓ])⁻¹ • (X + C (κ g)))

/-- The monodromy operator `N : B_ℓ → B_ℓ(-1)`, `N(b) = -(db/du) ⊗ t⁻¹`, recorded as
`N_t = -d/du`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §1.3.2, p. 14.
Catalogue: nt-con-monodromy-operator-2. -/
noncomputable def tateCurveMonodromy : ℚ_[ℓ][X] →ₗ[ℚ_[ℓ]] ℚ_[ℓ][X] := -derivative

end Polynomial
variable [TopologicalSpace G] (I : Subgroup G)

/-- `D_ℓ(V) = colim_H (B_ℓ ⊗ V)^H` over the open normal subgroups `H` of `I_K`, as the union of
the `H`-invariants inside `B_ℓ ⊗_{ℚ_ℓ} V` (`g` acting by `g ⊗ ρ(g)`).
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §1.3.2, (1.11).
Catalogue: nt-con-the-functor-d. -/
noncomputable def FDRep.tateD (χ : G →* ℚ_[ℓ]ˣ) (κ : G → ℚ_[ℓ]) (V : FDRep ℚ_[ℓ] G) :
    Submodule ℚ_[ℓ] (ℚ_[ℓ][X] ⊗[ℚ_[ℓ]] V) :=
  ⨆ H : OpenNormalSubgroup I, ⨅ σ ∈ (H : Subgroup I), LinearMap.ker
    (TensorProduct.map (tateCurveAction χ κ (σ : G)).toLinearMap (V.ρ σ) - LinearMap.id)

variable (ℓ) in
/-- An object `(D, N)` of the category `C`: `D` an ℓ-adic representation with potentially good
reduction, `N = N_t ⊗ t⁻¹ : D → D(-1)` nilpotent and equivariant: `N_t ρ(g) = χ(g)⁻¹ ρ(g) N_t`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, p. 14, unnumbered.
Catalogue: nt-def-weil-deligne-representation-2. -/
structure DNPair (χ : G →* ℚ_[ℓ]ˣ) where
  /-- The underlying ℓ-adic representation. -/
  D : FDRep ℚ_[ℓ] G
  isPotentiallyGoodReduction : D.IsPotentiallyGoodReduction ℓ I
  /-- `N_t`, where `N = N_t ⊗ t⁻¹`. -/
  N : Module.End ℚ_[ℓ] D
  N_comp (g : G) : N ∘ₗ D.ρ g = (χ g : ℚ_[ℓ])⁻¹ • (D.ρ g ∘ₗ N)
  isNilpotent_N : IsNilpotent N

namespace DNPair

variable {I} {χ : G →* ℚ_[ℓ]ˣ}

/-- A morphism `(D, N) → (D', N')` of the category `C`: a morphism `f : D → D'` of ℓ-adic
representations (`G_K`-equivariant and `ℚ_ℓ`-linear) commuting with the monodromy,
`f ∘ N_t = N'_t ∘ f`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, p. 14, unnumbered.
Catalogue: nt-def-weil-deligne-representation-2. -/
@[ext]
structure Hom (P Q : DNPair ℓ I χ) where
  /-- The underlying morphism of ℓ-adic representations. -/
  hom : P.D ⟶ Q.D
  /-- `f` commutes with the monodromy: `f ∘ N_t = N'_t ∘ f`. -/
  comm : hom.hom.hom.hom ∘ₗ P.N = Q.N ∘ₗ hom.hom.hom.hom

/-- The category `C` of `(D, N)`-pairs: morphisms are the morphisms of ℓ-adic representations
commuting with `N`, composed as morphisms of representations.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, p. 14, unnumbered.
Catalogue: nt-def-weil-deligne-representation-2. -/
noncomputable instance : CategoryTheory.Category (DNPair ℓ I χ) where
  Hom := Hom
  id P := ⟨CategoryTheory.CategoryStruct.id P.D, rfl⟩
  comp f g := ⟨CategoryTheory.CategoryStruct.comp f.hom g.hom, by
    change (g.hom.hom.hom.hom ∘ₗ f.hom.hom.hom.hom) ∘ₗ _ = _ ∘ₗ (g.hom.hom.hom.hom ∘ₗ _)
    rw [LinearMap.comp_assoc, f.comm, ← LinearMap.comp_assoc, g.comm, LinearMap.comp_assoc]
    rfl⟩

/-- The monodromy `N : B_ℓ ⊗ D → (B_ℓ ⊗ D)(-1)`, `N(b ⊗ δ) = Nb ⊗ δ + b ⊗ Nδ`, recorded through
its `N_t` parts (`N = N_t ⊗ t⁻¹` on both factors).
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §1.3.2, unnumbered.
Catalogue: nt-con-the-functor-v-from-d-n-pairs-to-adic-representations. -/
noncomputable def tensorMonodromy (P : DNPair ℓ I χ) :
    ℚ_[ℓ][X] ⊗[ℚ_[ℓ]] P.D →ₗ[ℚ_[ℓ]] ℚ_[ℓ][X] ⊗[ℚ_[ℓ]] P.D :=
  TensorProduct.map tateCurveMonodromy LinearMap.id + TensorProduct.map LinearMap.id P.N

/-- `V_ℓ(D, N) = Ker(N : B_ℓ ⊗ D → (B_ℓ ⊗ D)(-1))`, `N(b ⊗ δ) = Nb ⊗ δ + b ⊗ Nδ`, as a
representation of `G_K`: `g` acts by the restriction of the diagonal action
`tateCurveAction χ κ g ⊗ ρ(g)`, `κ` the `χ`-cocycle of `B_ℓ` (for the source, the Kummer cocycle
of `q`).
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §1.3.2, unnumbered.
Catalogue: nt-con-the-functor-v-from-d-n-pairs-to-adic-representations. -/
noncomputable def tateV (P : DNPair ℓ I χ) (κ : G → ℚ_[ℓ])
    (hκ : ∀ g h, κ (g * h) = κ g + χ g * κ h) :
    Representation ℚ_[ℓ] G (LinearMap.ker P.tensorMonodromy) where
  toFun g := (TensorProduct.map (tateCurveAction χ κ g).toLinearMap (P.D.ρ g)).restrict
    fun x hx => by
      have hB (b : ℚ_[ℓ][X]) : tateCurveMonodromy (tateCurveAction χ κ g b) =
          (χ g : ℚ_[ℓ])⁻¹ • tateCurveAction χ κ g (tateCurveMonodromy b) := by
        simp only [tateCurveMonodromy, tateCurveAction, smul_add, smul_C, smul_eq_mul, map_mul,
          ← comp_eq_aeval, LinearMap.neg_apply, derivative_comp, derivative_add, map_smul,
          derivative_X, derivative_mul, derivative_C, zero_mul, mul_zero, add_zero,
          Algebra.smul_mul_assoc, one_mul, aeval_neg, smul_neg]
      have hT (y : ℚ_[ℓ][X] ⊗[ℚ_[ℓ]] P.D) :
          P.tensorMonodromy (TensorProduct.map (tateCurveAction χ κ g).toLinearMap (P.D.ρ g) y) =
            (χ g : ℚ_[ℓ])⁻¹ • TensorProduct.map (tateCurveAction χ κ g).toLinearMap (P.D.ρ g)
              (P.tensorMonodromy y) := by
        induction y using TensorProduct.induction_on with
        | zero => rw [map_zero, map_zero, map_zero, smul_zero]
        | tmul b d =>
          have hN : P.N (P.D.ρ g d) = (χ g : ℚ_[ℓ])⁻¹ • P.D.ρ g (P.N d) :=
            LinearMap.congr_fun (P.N_comp g) d
          simp only [tensorMonodromy, LinearMap.add_apply, TensorProduct.map_tmul,
            LinearMap.id_apply, AlgHom.toLinearMap_apply, hB, hN, map_add, smul_add,
            TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        | add y z hy hz => rw [map_add, map_add, hy, hz, map_add, map_add, smul_add]
      rw [LinearMap.mem_ker] at hx ⊢
      rw [hT, hx, map_zero, smul_zero]
  map_one' := by
    have h1 : κ 1 = 0 := by
      have h := hκ 1 1
      rw [mul_one, map_one, Units.val_one, one_mul] at h
      calc κ 1 = κ 1 + κ 1 - κ 1 := (add_sub_cancel_right _ _).symm
        _ = 0 := by rw [← h, sub_self]
    have hB : tateCurveAction χ κ 1 = AlgHom.id _ _ := by
      refine Polynomial.algHom_ext ?_
      rw [tateCurveAction, aeval_X, map_one, Units.val_one, inv_one, one_smul, h1, C_0, add_zero,
        AlgHom.id_apply]
    refine LinearMap.ext fun x => Subtype.ext ?_
    change TensorProduct.map (tateCurveAction χ κ 1).toLinearMap (P.D.ρ 1) x = x
    rw [hB, map_one, AlgHom.toLinearMap_id, Module.End.one_eq_id, TensorProduct.map_id,
      LinearMap.id_apply]
  map_mul' g h := by
    have hB : tateCurveAction χ κ (g * h) =
        (tateCurveAction χ κ g).comp (tateCurveAction χ κ h) := by
      have hC : C (χ g : ℚ_[ℓ])⁻¹ * C (χ g : ℚ_[ℓ]) = 1 := by
        rw [← C_mul, inv_mul_cancel₀ (Units.ne_zero _), C_1]
      refine Polynomial.algHom_ext ?_
      simp only [AlgHom.comp_apply, tateCurveAction, aeval_X, map_add, aeval_C,
        Polynomial.algebraMap_eq, map_mul, Units.val_mul, mul_inv, hκ, Polynomial.smul_eq_C_mul]
      linear_combination (C (χ h : ℚ_[ℓ])⁻¹ * C (κ h)) * hC
    refine LinearMap.ext fun x => Subtype.ext ?_
    change TensorProduct.map (tateCurveAction χ κ (g * h)).toLinearMap (P.D.ρ (g * h)) x =
      TensorProduct.map (tateCurveAction χ κ g).toLinearMap (P.D.ρ g)
        (TensorProduct.map (tateCurveAction χ κ h).toLinearMap (P.D.ρ h) x)
    rw [hB, map_mul, AlgHom.comp_toLinearMap, Module.End.mul_eq_comp, TensorProduct.map_comp,
      LinearMap.comp_apply]

end DNPair

namespace WeilDeligneRep

variable {k : Type*} [Field k] [Fintype k] {Ω : Type*} [Field Ω] [Algebra k Ω]
  [Algebra.IsAlgebraic k Ω] [IsAlgClosed Ω] {W : Type*} [Group W] [TopologicalSpace W]
  {π : W →* Gal(Ω/k)} {E : Type*} [Field E] [CharZero E] {V : Type*} [AddCommGroup V] [Module E V]

/-- The elementary WD representation `D = V ⊕ V(-1) ⊕ ⋯ ⊕ V(-r)` (`g` acts on `V(-i)` by
`q^{iν(g)} σ(g)`), `N(v₀, …, v_r) = (v₁, …, v_r, 0)`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §1.3.4, unnumbered.
Catalogue: nt-con-elementary-representation-of-the-weil-deligne-group-attached. -/
noncomputable def elementary [FiniteDimensional E V] (σ : Representation E π.weilGroup V)
    (hσ : σ.IsWeilContinuous π) (r : ℕ) : WeilDeligneRep π E (Fin (r + 1) → V) :=
  have hq : (Fintype.card k : E) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h1 : π.weilDegree (1 : π.weilGroup) = 1 := map_one π.weilDegree
  have h2 (g h : π.weilGroup) : π.weilDegree (g * h) = π.weilDegree g * π.weilDegree h :=
    map_mul π.weilDegree g h
  { ρ := { toFun := fun g => LinearMap.pi fun i => ((Fintype.card k : E) ^
              ((i : ℤ) * Multiplicative.toAdd (π.weilDegree g))) • (σ g ∘ₗ LinearMap.proj i)
           map_one' := LinearMap.ext fun v => funext fun i => by
             simp only [h1, toAdd_one, mul_zero, zpow_ofNat, pow_zero, map_one, one_smul,
               LinearMap.pi_apply, LinearMap.coe_comp, LinearMap.coe_proj, Function.comp_apply,
               Function.eval, Module.End.one_apply]
           map_mul' := fun g h => LinearMap.ext fun v => funext fun i => by
             simp only [h2, toAdd_mul, mul_add, zpow_add₀ hq, map_mul, LinearMap.pi_apply,
               LinearMap.smul_apply, LinearMap.coe_comp, LinearMap.coe_proj,
               Function.comp_apply, Function.eval, Module.End.mul_apply, map_smul, smul_smul] }
    finiteDimensional := inferInstance
    isWeilContinuous := by
      obtain ⟨U, hU, h1, hσU⟩ := hσ
      refine ⟨U, hU, h1, fun g hg hπ => LinearMap.ext fun v => funext fun i => ?_⟩
      have key (x : (zpowersHom Gal(Ω/k) (FiniteField.geomFrobenius k Ω)).range.comap π)
          (hx : π x = 1) : π.weilDegree x = 1 := by
        simp only [MonoidHom.weilDegree, MonoidHom.comp_apply, show π.subgroupComap _ x = 1 from
          Subtype.ext hx, map_one]
      simp only [MonoidHom.coe_mk, OneHom.coe_mk, key g hπ, toAdd_one, mul_zero, zpow_ofNat,
        pow_zero, hσU g hg hπ, one_smul, LinearMap.pi_apply, LinearMap.coe_comp,
        LinearMap.coe_proj, Function.comp_apply, Function.eval, Module.End.one_apply]
    N := LinearMap.pi fun i =>
      if h : (i : ℕ) + 1 < r + 1 then LinearMap.proj ⟨i + 1, h⟩ else 0
    N_comp := fun g => LinearMap.ext fun v => funext fun i => by
      by_cases h : (i : ℕ) + 1 < r + 1
      · simp only [LinearMap.comp_apply, LinearMap.pi_apply, dif_pos h, LinearMap.proj_apply,
          LinearMap.smul_apply, Pi.smul_apply, MonoidHom.coe_mk, OneHom.coe_mk, smul_smul,
          ← zpow_add₀ hq]
        congr 2; simp only [Nat.cast_add, Nat.cast_one]; ring
      · simp only [LinearMap.comp_apply, LinearMap.pi_apply, dif_neg h, LinearMap.zero_apply,
          LinearMap.smul_apply, Pi.smul_apply, MonoidHom.coe_mk, OneHom.coe_mk,
          LinearMap.proj_apply, map_zero, smul_zero] }

end WeilDeligneRep
