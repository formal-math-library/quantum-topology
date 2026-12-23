import Canon.Lemmas.FurtherNotions.OblomkovRozansky.TotalDifferential
import Canon.MatrixFactorization.Equivariant.Strict

/-!
# The derived invariants of an equivariant factorization

Let `B^ℓ` act on a space, with unipotent radicals `U^ℓ`, and let `F` be a function fixed by `U^ℓ`.
The Chevalley–Eilenberg complex of an equivariant factorization of `F` computes its derived
invariants.  It is a factorization of `F` over the functions fixed by `U^ℓ`.

## Main definitions

* `MatrixFactorization.BorelSpace.invariantRing S`: the functions fixed by `U^ℓ`.
* `OblomkovRozansky.derivedInvariants Q`: the Chevalley–Eilenberg complex of a factorization.
-/

noncomputable section

open MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

namespace MatrixFactorization

namespace BorelSpace

variable (S : BorelSpace G R₀ n ℓ)

/-- The regular functions fixed by the unipotent radicals, which the elements `1 + t E_{ij}` with
`i < j` generate: the functions on the quotient by the radicals. -/
def invariantRing : Subalgebra ℂ (S.Point → ℂ) where
  carrier := {a | a ∈ S.ring ∧ ∀ r t z, a ((rootSubgroup r t : EquivGroup G n ℓ) • z) = a z}
  algebraMap_mem' c := ⟨Subalgebra.algebraMap_mem _ c, fun _ _ _ => rfl⟩
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, fun r t z => congrArg₂ (· + ·) (ha.2 r t z) (hb.2 r t z)⟩
  mul_mem' ha hb := ⟨mul_mem ha.1 hb.1, fun r t z => congrArg₂ (· * ·) (ha.2 r t z) (hb.2 r t z)⟩

/-- The cochains of the unipotent radicals, as a module over the functions that these fix. -/
def cochainModule (W : Type*) [AddCommGroup W] [Module ℂ W] :
    Submodule S.invariantRing (Finset (Root n ℓ) → S.Point → W) :=
  { S.cochains W with smul_mem' := fun a _ hm T => smul_mem_regularMaps a.2.1 (hm T) }

instance (W : Type*) [AddCommGroup W] [Module ℂ W] :
    SMul S.invariantRing (S.cochainModule W) :=
  (S.cochainModule W).smul

end BorelSpace

/-- The parity of the cochains: that of the values, with odd generators. -/
def EquivariantFactorization.cochainParity {S : BorelSpace G R₀ n ℓ} {F : S.Point → ℂ}
    {graded : Bool} (Q : MixedFactorization S F graded) :
    Module.End S.invariantRing (S.cochainModule Q.carrier) where
  toFun m := ⟨Forms.totalSign Q.sign m.1, BorelSpace.totalSign_mem_cochains Q.sign m.2⟩
  map_add' _ _ := Subtype.ext (Forms.totalSign_add _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => funext fun _ =>
    (congrArg _ (map_smul Q.sign _ _)).trans (smul_comm _ _ _))

end MatrixFactorization

/-! ### Operators on the cochains -/

namespace FurtherNotions.DerivedInvariants

open BorelSpace

variable {S : BorelSpace G R₀ n ℓ} {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- The product with the odd generator `ξ_a` of the root `a`, from the left. -/
def generator (a : Root n ℓ) : Module.End S.invariantRing (S.cochainModule W) where
  toFun m := ⟨Forms.ext a m.1, ext_mem_cochains a m.2⟩
  map_add' _ _ := Subtype.ext (Forms.ext_add _ _ _)
  map_smul' f m := Subtype.ext (funext fun T => funext fun z => by
    show Forms.ext a (fun T z => f.1 z • m.1 T z) T z = f.1 z • Forms.ext a m.1 T z
    simp only [Forms.ext_apply]
    split_ifs
    exacts [smul_comm _ _ _, (smul_zero _).symm])

/-- The contraction `ι_a` with the root vector of `a`, which removes `ξ_a` from the left. -/
def contraction (a : Root n ℓ) : Module.End S.invariantRing (S.cochainModule W) where
  toFun m := ⟨Forms.int a m.1, int_mem_cochains a m.2⟩
  map_add' _ _ := Subtype.ext (Forms.int_add _ _ _)
  map_smul' f m := Subtype.ext (funext fun T => funext fun z => by
    show Forms.int a (fun T z => f.1 z • m.1 T z) T z = f.1 z • Forms.int a m.1 T z
    simp only [Forms.int]
    split_ifs
    exacts [(smul_zero _).symm, smul_comm _ _ _])

/-- The action `X_a` of the root vector of `a` on the coefficients of a cochain: the derivative of
the action of the group. -/
def rootVector {ρ : Representation ℂ (EquivGroup G n ℓ) W} (hρ : IsRationalRep R₀ ρ)
    (a : Root n ℓ) : Module.End S.invariantRing (S.cochainModule W) where
  toFun m := ⟨S.lieForm ρ a m.1, lieForm_mem_cochains hρ a m.2⟩
  map_add' m m' := Subtype.ext (funext fun T => lie_add hρ a (m.2 T) (m'.2 T))
  map_smul' f m := Subtype.ext (funext fun T => by
    let L : (S.Point → W) →ₗ[ℂ] (S.Point → W) := LinearMap.pi fun z => f.1 z • LinearMap.proj z
    refine Eq.trans (congrArg curveDeriv (funext fun t => funext fun z => ?_))
      (curveDeriv_linearMap L (curve_mem hρ a (m.2 T)))
    show ρ _ (f.1 ((rootSubgroup a t)⁻¹ • z) • m.1 T _) = f.1 z • ρ _ (m.1 T _)
    rw [rootSubgroup_inv, f.2.2, map_smul])

/-- The differential of a factorization with its corrections, on cochains. -/
def correctedDifferential {F : S.Point → ℂ} {graded : Bool}
    (Q : MixedFactorization S F graded) :
    Module.End S.invariantRing (S.cochainModule Q.carrier) where
  toFun m := ⟨S.act Q.sign Q.sign Q.diff m.1, act_mem_cochains Q.isTorusHomogeneous.1 m.2⟩
  map_add' _ _ := Subtype.ext (act_add _ _ _)
  map_smul' f m := Subtype.ext (funext fun T => funext fun z => by
    show S.act Q.sign Q.sign Q.diff (fun T z => f.1 z • m.1 T z) T z = f.1 z • S.act _ _ _ m.1 T z
    simp only [act, Forms.mul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun U _ => by rw [map_smul, smul_comm])

end FurtherNotions.DerivedInvariants

namespace OblomkovRozansky

open FurtherNotions.DerivedInvariants

/-- The derived invariants of the unipotent radicals in an equivariant factorization of a function
`F` that they fix: the Chevalley–Eilenberg complex, as a factorization of `F` over the functions on
the quotient.  The value is the pair of the sign of its grading and its differential, which is odd
and has square `F`.  The differential is the sum of `d_ce`, of the differential of the given
factorization and of the corrections of the latter.  Here `d_ce` is `∑_a ξ_a X_a`, over the roots
`a`, plus the term `∑ ξ_{jl} ξ_{ij} ι_{il}` of the brackets `[E_{ij}, E_{jl}] = E_{il}`.  The sum is
the total differential `Q.total`, on cochains.

See more: oblomkov-rozansky-knot-homology-sheaves p.38; the Chevalley–Eilenberg complex
See more: oblomkov-rozansky-knot-homology-sheaves p.47; the derived quotient
See more: oblomkov-rozansky-knot-homology-sheaves p.9; invariants of the diagonal copy
Convention: p.38 for `𝔥 = 𝔫^ℓ`, the Lie algebra of the unipotent radicals `H` of `ℓ` copies of `B`, and with corrections, which the differential contains, as on p.47 before the invariants of the torus are taken. `𝔫^ℓ` acts by the derivatives of the group action, which exist on regular cochains. -/
def derivedInvariants {S : BorelSpace G R₀ n ℓ} {F : S.invariantRing} {graded : Bool}
    (Q : MixedFactorization S F.1 graded) :
    Module.End S.invariantRing (S.cochainModule Q.carrier) ×
      Module.End S.invariantRing (S.cochainModule Q.carrier) :=
  let ξ : Root n ℓ → Module.End S.invariantRing (S.cochainModule Q.carrier) := generator
  (Q.cochainParity, LinearMap.copy (∑ a : Root n ℓ, (ξ a * rootVector Q.rational a +
    ∑ j : {j : Fin n // a.row < j ∧ j < a.col},
      ξ ⟨a.copy, j, a.col, j.2.2⟩ * ξ ⟨a.copy, a.row, j, j.2.1⟩ * contraction a) +
        correctedDifferential Q)
    (fun m => ⟨Q.total m.1, Q.total_mem_cochains m.2⟩) (funext fun m => Subtype.ext (by
      show S.ce Q.rep m.1 + S.act Q.sign Q.sign Q.diff m.1 = _
      rw [ce_eq_sum]
      simp only [LinearMap.add_apply, LinearMap.sum_apply, Submodule.coe_add,
        AddSubmonoidClass.coe_finsetSum]
      rfl)))

end OblomkovRozansky
