import Canon.AlgebraicGeometry.Perverse.WeilGroup
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.SingleObj
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.RingTheory.Ideal.GoingUp

universe u

noncomputable section

open FiniteField

namespace FiniteField

variable (k : Type*) [Field k] [Fintype k] (Ω : Type*) [Field Ω] [Algebra k Ω]
  [Algebra.IsAlgebraic k Ω]

/-- The Weil group `W(k̄/k)` of the finite field `k`: the subgroup of `Gal(k̄/k)` of the integer
powers of the geometric Frobenius `F` (the inverse of `x ↦ x^q`), for `Ω = k̄` algebraic over `k`.
See more: Deligne, La conjecture de Weil II, (1.1.7), p. 150.
Catalogue: rt-def-weil-group-2. -/
def weilGroup : Subgroup Gal(Ω/k) :=
  Subgroup.zpowers (geomFrobenius k Ω)

end FiniteField

namespace Field

variable (k K Ks : Type*) [Field k] [Fintype k] [Field K] [Field Ks] [Algebra k K] [Algebra K Ks]
  [Algebra k Ks] [IsScalarTower k K Ks]

/-- The action of `Gal(Ks/K)` on the constants `k̄ = algebraicClosure k Ks`, the elements of `Ks`
algebraic over the finite field `k ⊆ K`: `σ ↦ σ|_{k̄}` (for `Ks ⊇ F̄`).
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §2.2.1, unnumbered.
Catalogue: rt-def-weil-group. -/
def constantFieldRestriction : Gal(Ks/K) →* Gal(algebraicClosure k Ks/k) :=
  MonoidHom.mk' (fun σ => (σ.restrictScalars k).algebraicClosure) fun _ _ =>
    AlgEquiv.ext fun _ => rfl

/-- The Weil group of a field `K` containing the finite field `k = F_q`, inside `Gal(Ks/K)`: the
preimage of `W(k̄/k) = ⟨F⟩` under `Gal(Ks/K) → Gal(k̄/k)`, `k̄` the constants of `Ks`. For `K` a
global function field over `F_q` it is `Γ_F`; for `K = F_q((t))` it is Frenkel's `W_F`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §2.2.1, unnumbered.
See more: Frenkel, Langlands correspondence for loop groups, §1.1.3, unnumbered.
Catalogue: rt-def-weil-group, rt-def-weil-group-5. -/
def weilGroup : Subgroup Gal(Ks/K) :=
  (constantFieldRestriction k K Ks).weilGroup

/-- Frenkel's `ν : W_F → ℤ`: `ν σ = n` when `σ` acts on `k̄` as `x ↦ x^{q^n}`, so the arithmetic
Frobenius has `ν = 1` (the negative of Deligne's `deg`); `k̄` algebraically closed, as for `Ks`
a separable closure.
See more: Frenkel, Langlands correspondence for loop groups, §1.1.3, unnumbered.
Catalogue: rt-def-weil-group-5. -/
def weilArithDegree [IsAlgClosed (algebraicClosure k Ks)] :
    weilGroup k K Ks →* Multiplicative ℤ :=
  ((constantFieldRestriction k K Ks).weilDegree)⁻¹

variable {k K Ks}

variable {Kv Kvs : Type*} [Field Kv] [Field Kvs] [Algebra K Kv] [Algebra Kv Kvs]
  [Algebra K Kvs] [IsScalarTower K Kv Kvs] [IsSepClosure K Ks]

/-- For an embedding `σ : Ks → K_v^s` over `K → K_v` (`K_v` the completion at a place `x`), the
homomorphism `Gal(K_v^s/K_v) → Gal(Ks/K)`, `τ ↦ σ⁻¹ τ σ` (`σ(Ks)` is normal over `K`, so stable
under `τ`); another `σ` changes it by an inner automorphism of `Gal(Ks/K)`.
See more: Frenkel, Langlands correspondence for loop groups, §10.5, unnumbered (p. 366, prose).
Catalogue: rt-con-embedding-local-weil-group-global-weil-group. -/
def galoisMapOfEmbedding (σ : Ks →ₐ[K] Kvs) : Gal(Kvs/Kv) →* Gal(Ks/K) :=
  letI : Algebra Ks Kvs := σ.toRingHom.toAlgebra
  haveI : IsScalarTower K Ks Kvs := IsScalarTower.of_algebraMap_eq fun x => (σ.commutes x).symm
  (AlgEquiv.restrictNormalHom Ks).comp (AlgEquiv.restrictScalarsHom (S := Kv) (A := Kvs) K)

variable [Algebra k Kv] [Algebra k Kvs] [IsScalarTower k Kv Kvs] [IsScalarTower k K Kvs]

/-- See more: Frenkel, Langlands correspondence for loop groups, §10.5, unnumbered (p. 366, prose).
Catalogue: rt-con-embedding-local-weil-group-global-weil-group. -/
def weilGroupMapOfEmbedding (σ : Ks →ₐ[K] Kvs) : weilGroup k Kv Kvs →* weilGroup k K Ks :=
  ((galoisMapOfEmbedding σ).comp (weilGroup k Kv Kvs).subtype).codRestrict _ fun ⟨τ, hτW⟩ => by
    show galoisMapOfEmbedding σ τ ∈ weilGroup k K Ks
    let ι : algebraicClosure k Ks → algebraicClosure k Kvs :=
      fun x => ⟨σ x, (map_mem_algebraicClosure_iff (σ.restrictScalars k)).2 x.2⟩
    have hφ : Function.Semiconj ι (frobeniusAlgEquivOfAlgebraic k (algebraicClosure k Ks))
        (frobeniusAlgEquivOfAlgebraic k (algebraicClosure k Kvs)) := fun x => Subtype.ext <| by
      simp only [coe_frobeniusAlgEquivOfAlgebraic, IntermediateField.coe_pow, ι, map_pow]
    have hF : Function.Semiconj ι (geomFrobenius k (algebraicClosure k Ks))
        (geomFrobenius k (algebraicClosure k Kvs)) :=
      hφ.inverses_right (AlgEquiv.apply_symm_apply _) (AlgEquiv.symm_apply_apply _)
    have hpow (j : ℕ) : Function.Semiconj ι ⇑(geomFrobenius k (algebraicClosure k Ks) ^ j)
        ⇑(geomFrobenius k (algebraicClosure k Kvs) ^ j) := by
      rw [AlgEquiv.coe_pow, AlgEquiv.coe_pow]
      exact hF.iterate_right j
    have key (x : Ks) : σ (galoisMapOfEmbedding σ τ x) = τ (σ x) := by
      let _ : Algebra Ks Kvs := σ.toRingHom.toAlgebra
      have : IsScalarTower K Ks Kvs := IsScalarTower.of_algebraMap_eq fun x => (σ.commutes x).symm
      exact AlgEquiv.restrictNormal_commutes
        (AlgEquiv.restrictScalarsHom (S := Kv) (A := Kvs) K τ) Ks x
    have hτ : Function.Semiconj ι
        (constantFieldRestriction k K Ks (galoisMapOfEmbedding σ τ))
        (constantFieldRestriction k Kv Kvs τ) := fun y => Subtype.ext (key y)
    obtain ⟨n, hn⟩ := MonoidHom.mem_range.mp (Subgroup.mem_comap.mp hτW)
    refine Subgroup.mem_comap.mpr (MonoidHom.mem_range.mpr ⟨n, AlgEquiv.ext fun x =>
      Subtype.ext (σ.toRingHom.injective (congrArg Subtype.val (?_ : ι _ = ι _)))⟩)
    rw [zpowersHom_apply] at hn ⊢
    rw [hτ x, ← hn]
    rcases Multiplicative.toAdd n with j | j
    · exact hpow j x
    · rw [zpow_negSucc, zpow_negSucc]
      exact (hpow (j + 1)).inverses_right (AlgEquiv.apply_symm_apply _)
        (AlgEquiv.symm_apply_apply _) x

end Field

namespace Ideal

open scoped Pointwise

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
  (p : Ideal A) [p.IsMaximal] [Fintype (A ⧸ p)] (P : Ideal B) [P.IsMaximal] [P.LiesOver p]
  (G : Type*) [Group G] [MulSemiringAction G B] [SMulCommClass G A B]

/-- The Weil group at `P`: the elements `g` of the decomposition group `{g | g P = P}` whose
action on the residue field `B/P` (algebraic over the finite field `A/p`) is an integer power of
the geometric Frobenius. For `A = R` a henselian DVR with finite residue field `k`, `B` the integral
closure of `R` in `K̄` and `G = Gal(K̄/K)` (then `P` is unique, `g P = P` for all `g`, `B/P = k̄`),
it is `W(K̄/K)`, the preimage of `W(k̄/k)` under `Gal(K̄/K) → Gal(k̄/k)`.
See more: Deligne, La conjecture de Weil II, §1.7.3, unnumbered.
Catalogue: rt-def-weil-group-3. -/
def weilGroup : Subgroup G :=
  letI := Ideal.Quotient.field p
  letI := Ideal.Quotient.field P
  ((Quotient.stabilizerHom P p G).weilGroup).map (MulAction.stabilizer G P).subtype

end Ideal

namespace MonoidHom

open CategoryTheory

variable {k : Type*} [Field k] [Fintype k] {Ω : Type*} [Field Ω] [Algebra k Ω]
  [Algebra.IsAlgebraic k Ω] {G : Type u} [Group G]

/-- `X^discr = B(Weil(X, x)^discr)`: the classifying space of the Weil group `W(X₀, x) = ρ⁻¹⟨F⟩`
as an abstract group (`G` standing for `π₁(X₀, x)`, `ρ` its map to `Gal(F̄_q/F_q)`), modelled
as the nerve of the one-object groupoid of `W(X₀, x)` (one vertex, an edge per element).
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation and geometric Langlands theory with nilpotent singular support, §24.2.2,
unnumbered.
Catalogue: rt-con-discrete-weil-group-weil-discr-classifying-space-x-discr. -/
def discreteWeilClassifyingSpace (ρ : G →* Gal(Ω/k)) : SSet.{u} :=
  nerve (SingleObj ρ.weilGroup)

end MonoidHom
