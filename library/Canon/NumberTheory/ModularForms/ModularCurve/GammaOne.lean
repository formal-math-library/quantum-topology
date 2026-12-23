import Canon.NumberTheory.ModularForms.ModularCurve.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.ModularForms.Basic

open Matrix CongruenceSubgroup ConjAct Pointwise
open scoped MatrixGroups ModularForm

noncomputable section

namespace ModularCurve

/-- A `Γ₀(N)`-structure on an elliptic curve over `ℂ`: a pair `(E, C)` of a complex torus
`E = ℂ/Λ`, `Λ` a lattice, and a cyclic subgroup `C ⊆ E` of order `N`. Points of `Y₀(N)` are the
isomorphism classes of such pairs; `Γ₀(N)τ` is `(ℂ/⟨1, τ⟩, ⟨1/N⟩)`.

See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 24, Moduli interpretations, bullet 1.
Catalogue: nt-def-elliptic-curve-with-cyclic-n-isogeny-0-n-level-structure. -/
structure GammaZeroStructure (N : ℕ) [NeZero N] where
  /-- The lattice `Λ`, so that `E = ℂ/Λ`. -/
  lattice : Submodule ℤ ℂ
  [discreteTopology : DiscreteTopology lattice]
  [isZLattice : IsZLattice ℝ lattice]
  /-- The subgroup `C ⊆ ℂ/Λ`. -/
  subgroup : AddSubgroup (ℂ ⧸ lattice)
  isAddCyclic : IsAddCyclic subgroup
  card_subgroup : Nat.card subgroup = N

/-- A `Γ₁(N)`-structure on an elliptic curve over `ℂ`: a pair `(E, P)` of a complex torus
`E = ℂ/Λ`, `Λ` a lattice, and a point `P ∈ E` of exact order `N`. Points of `Y₁(N)` are the
isomorphism classes of such pairs; `Γ₁(N)τ` is `(ℂ/⟨1, τ⟩, 1/N)`.

See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 24, Moduli interpretations, bullet 2.
Catalogue: nt-def-elliptic-curve-with-a-point-of-exact-order-n-1-n-level-struc. -/
structure GammaOneStructure (N : ℕ) [NeZero N] where
  /-- The lattice `Λ`, so that `E = ℂ/Λ`. -/
  lattice : Submodule ℤ ℂ
  [discreteTopology : DiscreteTopology lattice]
  [isZLattice : IsZLattice ℝ lattice]
  /-- The point `P ∈ ℂ/Λ`. -/
  point : ℂ ⧸ lattice
  addOrderOf_point : addOrderOf point = N

/-- An `n`-isogeny of `Γ₀(N)`-structures `(ℂ/Λ, C) → (ℂ/Λ', C')`: an isogeny `z ↦ αz` (`α ≠ 0`,
`αΛ ⊆ Λ'`) of degree `n = [Λ' : αΛ]` which carries `C` onto `C'`.

See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, Remark 1.11, prose.
Catalogue: nt-def-isogeny-of-structures. -/
structure GammaZeroStructure.Isogeny {N : ℕ} [NeZero N] (n : ℕ) (s t : GammaZeroStructure N) where
  /-- The multiplier `α` of the isogeny `z ↦ αz`. -/
  scalar : ℂ
  scalar_ne_zero : scalar ≠ 0
  map_le : s.lattice ≤ t.lattice.comap (DistribSMul.toLinearMap ℤ ℂ scalar)
  relIndex_eq :
    (s.lattice.map (DistribSMul.toLinearMap ℤ ℂ scalar)).toAddSubgroup.relIndex
      t.lattice.toAddSubgroup = n
  map_subgroup :
    s.subgroup.map (s.lattice.mapQ t.lattice (DistribSMul.toLinearMap ℤ ℂ scalar)
      map_le).toAddMonoidHom = t.subgroup

/-- An `n`-isogeny of `Γ₁(N)`-structures `(ℂ/Λ, P) → (ℂ/Λ', P')`: an isogeny `z ↦ αz` (`α ≠ 0`,
`αΛ ⊆ Λ'`) of degree `n = [Λ' : αΛ]` which sends `P` to `P'`.

See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, Remark 1.11, prose.
Catalogue: nt-def-isogeny-of-structures. -/
structure GammaOneStructure.Isogeny {N : ℕ} [NeZero N] (n : ℕ) (s t : GammaOneStructure N) where
  /-- The multiplier `α` of the isogeny `z ↦ αz`. -/
  scalar : ℂ
  scalar_ne_zero : scalar ≠ 0
  map_le : s.lattice ≤ t.lattice.comap (DistribSMul.toLinearMap ℤ ℂ scalar)
  relIndex_eq :
    (s.lattice.map (DistribSMul.toLinearMap ℤ ℂ scalar)).toAddSubgroup.relIndex
      t.lattice.toAddSubgroup = n
  map_point :
    s.lattice.mapQ t.lattice (DistribSMul.toLinearMap ℤ ℂ scalar) map_le s.point = t.point

/-- The diamond operator `⟨d⟩ (E, P) = (E, dP)` on `Γ₁(N)`-structures, `d ∈ (ℤ/Nℤ)ˣ`; `dP` is
computed with the representative `d.val ∈ [0, N)` and has exact order `N` as `d` is prime to `N`.

See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 26-27, prose.
Catalogue: nt-con-diamond-operator. -/
def GammaOneStructure.diamond {N : ℕ} [NeZero N] (d : (ZMod N)ˣ) (s : GammaOneStructure N) :
    GammaOneStructure N :=
  { s with
    point := (d : ZMod N).val • s.point
    addOrderOf_point := by
      have h : (addOrderOf s.point).Coprime (d : ZMod N).val := by
        rw [s.addOrderOf_point]; exact (ZMod.val_coe_unit_coprime d).symm
      exact (Nat.Coprime.addOrderOf_nsmul h).trans s.addOrderOf_point }

/-- The Bézout lift `γ_d = (a, -b; N, d̃) ∈ Γ₀(N)` of `d ∈ (ℤ/Nℤ)ˣ`: `d̃ = d.val ∈ [0, N)`,
`a = Int.gcdA d̃ N` and `b = Int.gcdB d̃ N`, so `a d̃ + b N = 1` is the determinant. Its lower-right
entry is `d̃ ≡ d mod N`. The level `N` is positive: at `N = 0`, `ZMod.val (-1) = 1`.

See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 26-27, prose.
Catalogue: nt-con-diamond-operator. -/
def diamondLift (N : ℕ) [NeZero N] (d : (ZMod N)ˣ) : Gamma0 N :=
  ⟨(⟨!![Int.gcdA (d : ZMod N).val N, -Int.gcdB (d : ZMod N).val N; N, (d : ZMod N).val], by
    have h := Int.gcd_eq_gcd_ab ((d : ZMod N).val) N
    rw [Int.gcd_natCast_natCast, ZMod.val_coe_unit_coprime d, Nat.cast_one] at h
    rw [Matrix.det_fin_two_of]
    linear_combination -h⟩ : SL(2, ℤ)), by
    show ((N : ℤ) : ZMod N) = 0
    rw [Int.cast_natCast, ZMod.natCast_self]⟩

/-- The diamond action of `γ = (a b; c d) ∈ Γ₀(N)` on `Y₁(N) = Γ₁(N)\ℍ`, `Γ₁(N)τ ↦ Γ₁(N)γτ`;
it is well defined as `Γ₁(N)` is normal in `Γ₀(N)`. The source's `⟨d⟩` on `Y₁(N)` is
`OpenCurve.diamondOfUnit d`.

See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 26-27, prose.
Catalogue: nt-con-diamond-operator. -/
def OpenCurve.diamond {N : ℕ} (γ : Gamma0 N) : OpenCurve (Gamma1 N) → OpenCurve (Gamma1 N) :=
  Quotient.map' ((γ : SL(2, ℤ)) • ·) fun τ τ' ⟨B, hB⟩ ↦ by
    have key : ∀ A ∈ Gamma1 N, (γ : SL(2, ℤ)) * A * (γ : SL(2, ℤ))⁻¹ ∈ Gamma1 N := by
      intro A hA
      rw [Gamma1, Subgroup.mem_map] at hA ⊢
      obtain ⟨A, -, rfl⟩ := hA
      exact ⟨⟨_, (Gamma0Map N).normal_ker.conj_mem _ A.2 γ⟩, trivial, rfl⟩
    refine ⟨⟨_, key B B.2⟩, ?_⟩
    change ((γ : SL(2, ℤ)) * B * (γ : SL(2, ℤ))⁻¹) • (γ : SL(2, ℤ)) • τ' = (γ : SL(2, ℤ)) • τ
    rw [← mul_smul, inv_mul_cancel_right, mul_smul]
    exact congrArg _ hB

/-- The diamond action of `γ = (a b; c d) ∈ Γ₀(N)` on `X₁(N) = Γ₁(N)\(ℍ ∪ ℙ¹(ℚ))`,
`Γ₁(N)τ ↦ Γ₁(N)γτ`, extending `OpenCurve.diamond γ`; it is well defined as `Γ₁(N)` is normal in
`Γ₀(N)`. The source's `⟨d⟩` on `X₁(N)` is `CompactCurve.diamondOfUnit d`.

See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 26-27, prose.
Catalogue: nt-con-diamond-operator. -/
def CompactCurve.diamond {N : ℕ} (γ : Gamma0 N) :
    CompactCurve (Gamma1 N) → CompactCurve (Gamma1 N) :=
  Quotient.map' ((γ : SL(2, ℤ)) • ·) fun τ τ' ⟨B, hB⟩ ↦ by
    have key : ∀ A ∈ Gamma1 N, (γ : SL(2, ℤ)) * A * (γ : SL(2, ℤ))⁻¹ ∈ Gamma1 N := by
      intro A hA
      rw [Gamma1, Subgroup.mem_map] at hA ⊢
      obtain ⟨A, -, rfl⟩ := hA
      exact ⟨⟨_, (Gamma0Map N).normal_ker.conj_mem _ A.2 γ⟩, trivial, rfl⟩
    refine ⟨⟨_, key B B.2⟩, ?_⟩
    change ((γ : SL(2, ℤ)) * B * (γ : SL(2, ℤ))⁻¹) • (γ : SL(2, ℤ)) • τ' = (γ : SL(2, ℤ)) • τ
    rw [← mul_smul, inv_mul_cancel_right, mul_smul]
    exact congrArg _ hB

/-- The diamond operator `⟨d⟩` on `Y₁(N)`, `d ∈ (ℤ/Nℤ)ˣ`: `Γ₁(N)τ ↦ Γ₁(N)γ_dτ` for the Bézout lift
`γ_d = diamondLift N d ∈ Γ₀(N)` of `d`.

See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 26-27, prose.
Catalogue: nt-con-diamond-operator. -/
def OpenCurve.diamondOfUnit {N : ℕ} [NeZero N] (d : (ZMod N)ˣ) :
    OpenCurve (Gamma1 N) → OpenCurve (Gamma1 N) :=
  OpenCurve.diamond (diamondLift N d)

/-- The diamond operator `⟨d⟩` on `X₁(N)`, `d ∈ (ℤ/Nℤ)ˣ`: `Γ₁(N)τ ↦ Γ₁(N)γ_dτ` for the Bézout lift
`γ_d = diamondLift N d ∈ Γ₀(N)` of `d`.

See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 26-27, prose.
Catalogue: nt-con-diamond-operator. -/
def CompactCurve.diamondOfUnit {N : ℕ} [NeZero N] (d : (ZMod N)ˣ) :
    CompactCurve (Gamma1 N) → CompactCurve (Gamma1 N) :=
  CompactCurve.diamond (diamondLift N d)

end ModularCurve

namespace CuspForm

/-- The diamond operator on `S_k(Γ₁(N))` of `γ = (a b; c d) ∈ Γ₀(N)`: `f ↦ f ∣[k] γ`, that is
`(⟨d⟩ f)(τ) = (cτ + d)^{-k} f(γτ)`; it preserves `S_k(Γ₁(N))` as `Γ₁(N)` is normal in `Γ₀(N)`.
The source's `⟨d⟩` on `S₂(Γ₁(N))` is `diamondOp 2 γ` for `γ ∈ Γ₀(N)` with `γ₁₁ ≡ d mod N`, for
instance `diamondOfUnit 2 d` at the Bézout lift `γ_d`.

See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 26-27, prose.
Catalogue: nt-con-diamond-operator. -/
def diamondOp {N : ℕ} (k : ℤ) (γ : Gamma0 N) :
    CuspForm (Gamma1 N) k →ₗ[ℂ] CuspForm (Gamma1 N) k where
  toFun f := mcast rfl (translate f (SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ)))) (by
    have key : ∀ δ ∈ Gamma0 N, ∀ B ∈ Gamma1 N, δ * B * δ⁻¹ ∈ Gamma1 N := by
      intro δ hδ B' hB'
      rw [Gamma1, Subgroup.mem_map] at hB' ⊢
      obtain ⟨B, -, rfl⟩ := hB'
      exact ⟨⟨_, (Gamma0Map N).normal_ker.conj_mem _ B.2 ⟨δ, hδ⟩⟩, trivial, rfl⟩
    ext A
    rw [map_inv, Subgroup.mem_inv_pointwise_smul_iff, toConjAct_smul, Subgroup.mem_map,
      Subgroup.mem_map]
    constructor
    · rintro ⟨B, hB, rfl⟩
      exact ⟨_, key _ γ.2 B hB, by rw [map_mul, map_mul, map_inv]⟩
    · rintro ⟨B, hB, hBA⟩
      refine ⟨(γ : SL(2, ℤ))⁻¹ * B * γ, by simpa only [inv_inv] using key _ (inv_mem γ.2) B hB, ?_⟩
      rw [map_mul, map_mul, hBA, map_inv]
      group)
  map_add' f g := CuspForm.ext fun τ ↦
    congrFun (SlashAction.add_slash k (SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ))) (⇑f) ⇑g) τ
  map_smul' c f := CuspForm.ext fun τ ↦
    congrFun (ModularForm.SL_smul_slash k (γ : SL(2, ℤ)) (⇑f) c) τ

/-- The source's diamond operator `⟨d⟩` on `S_k(Γ₁(N))`, `d ∈ (ℤ/Nℤ)ˣ`:
`⟨d⟩ f = diamondOp k γ_d f = f ∣[k] γ_d` for the Bézout lift `γ_d = diamondLift N d ∈ Γ₀(N)` of
`d`, that is `(⟨d⟩ f)(τ) = (Nτ + d̃)^{-k} f(γ_d τ)` with `d̃ = d.val`. The source takes `k = 2`.

See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 26-27, prose.
Catalogue: nt-con-diamond-operator. -/
def diamondOfUnit {N : ℕ} [NeZero N] (k : ℤ) (d : (ZMod N)ˣ) :
    CuspForm (Gamma1 N) k →ₗ[ℂ] CuspForm (Gamma1 N) k :=
  diamondOp k (ModularCurve.diamondLift N d)

/-- The space `S_k(N, χ)` of cusp forms of weight `k`, level `N` and character (nebentypus) `χ`:
the `χ`-eigenspace `{f ∈ S_k(Γ₁(N)) | ⟨d⟩ f = χ(d) f}` of the diamond operators, `γ ∈ Γ₀(N)`,
`d = γ₁₁ mod N`; equivalently `f(γτ) = χ(d) (cτ + d)^k f(τ)`. Any `χ` mod `N` is allowed (the
source: `χ` even, `k = 2`); the space is `0` unless `χ(-1) = (-1)^k`. `S_k(N, 1) = S_k(Γ₀(N))`.

See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 27, prose.
Catalogue: nt-def-cusp-forms-with-nebentypus. -/
def nebentypusSpace (N : ℕ) (k : ℤ) (χ : DirichletCharacter ℂ N) :
    Submodule ℂ (CuspForm (Gamma1 N) k) :=
  ⨅ γ : Gamma0 N, LinearMap.ker (diamondOp k γ - χ (Gamma0Map N γ) • LinearMap.id)

/-- `⟨γ⟩ f` is the slash `f ∣[k] γ`.

See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 26-27, prose.
Catalogue: nt-con-diamond-operator. -/
@[simp]
lemma coe_diamondOp {N : ℕ} (k : ℤ) (γ : Gamma0 N) (f : CuspForm (Gamma1 N) k) :
    ⇑(diamondOp k γ f) = ⇑f ∣[k] (γ : SL(2, ℤ)) :=
  rfl

end CuspForm
