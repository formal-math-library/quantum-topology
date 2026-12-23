import Canon.NumberTheory.ModularForms.UpperHalfPlane
import Mathlib.GroupTheory.Complement
import Mathlib.NumberTheory.Modular

open Matrix
open scoped MatrixGroups UpperHalfPlane

noncomputable section

namespace Matrix.ProjectiveSpecialLinearGroup

variable {n R A : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing A]

/-- The map `PSL(n, R) → PSL(n, A)` induced by a ring homomorphism `f : R → A`: the class of `γ`
goes to the class of the matrix `f(γ)`. For `f : ℤ → ℝ` it realises `PSL(2, ℤ) ⊂ PSL(2, ℝ)`.

See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §1.2,
unnumbered (p. 5).
Catalogue: nt-def-psl-2. -/
def map (f : R →+* A) : ProjectiveSpecialLinearGroup n R →* ProjectiveSpecialLinearGroup n A :=
  QuotientGroup.map _ _ (SpecialLinearGroup.map f) fun γ hγ => by
    obtain ⟨r, hr, hγ⟩ := SpecialLinearGroup.mem_center_iff.mp hγ
    refine Subgroup.mem_comap.mpr (SpecialLinearGroup.mem_center_iff.mpr
      ⟨f r, by rw [← map_pow, hr, map_one], ?_⟩)
    rw [SpecialLinearGroup.map_apply_coe, ← hγ]
    ext i j
    simp only [scalar_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.diagonal_apply]
    split_ifs <;> simp
end Matrix.ProjectiveSpecialLinearGroup

namespace ModularGroup

/-- The action of `PSL(2, ℤ) = SL(2, ℤ) / {±1}` on the upper half-plane: the class `±γ` of
`γ = (a b; c d)` sends `z` to `(a z + b) / (c z + d)`. It is the restriction of the action of
`PSL(2, ℝ)` along `PSL(2, ℤ) → PSL(2, ℝ)`; it is well defined because `-1` fixes every point.

See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §1.2,
unnumbered (p. 5).
Catalogue: nt-def-psl-2. -/
instance pslAction : MulAction PSL(2, ℤ) ℍ :=
  MulAction.compHom ℍ (ProjectiveSpecialLinearGroup.map (algebraMap ℤ ℝ))

end ModularGroup

namespace OnePoint

/-- The action of `SL(2, R)` on `OnePoint K = K ∪ {∞}` (for `K` a field which is an `R`-algebra)
by Möbius transformations, through `SL(2, R) → GL(2, K)` and Mathlib's action of `GL(2, K)` on
`ℙ¹(K)`. For `R = ℤ`, `K = ℚ` this is the action of `SL(2, ℤ)` on the cusps `ℙ¹(ℚ) = ℚ ∪ {∞}`:
`γ • z = (a z + b) / (c z + d)`, read as `∞` when `c z + d = 0`, and `γ • ∞ = a / c`, read as `∞`
when `c = 0`.

See more: Stein, *Modular Forms: A Computational Approach*, p. 5, unnumbered, following
Definition 1.11.
Catalogue: nt-con-cusps-p1-q. -/
instance instSLAction {R K : Type*} [CommRing R] [Field K] [DecidableEq K] [Algebra R K] :
    MulAction SL(2, R) (OnePoint K) :=
  MulAction.compHom (OnePoint K) (SpecialLinearGroup.mapGL K)

end OnePoint

namespace UpperHalfPlane

/-- A fundamental domain for a group `G` acting on the upper half-plane `ℍ` (in the source a
discrete subgroup of `SL(2, ℝ)` such as `SL(2, ℤ)`): an open subset `F ⊆ ℍ` no two distinct points
of which are `G`-equivalent, such that every point of `ℍ` is `G`-equivalent to a point of the
closure of `F`.

See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §1.2,
unnumbered (p. 6).
Catalogue: nt-def-fundamental-domain-2. -/
structure IsFundamentalDomain (G : Type*) [Group G] [MulAction G ℍ] (F : Set ℍ) : Prop where
  /-- `F` is open in `ℍ`. -/
  isOpen : IsOpen F
  /-- Two points of `F` which are `G`-equivalent are equal. -/
  eq_of_smul_eq : ∀ z ∈ F, ∀ w ∈ F, ∀ g : G, g • z = w → z = w
  /-- Every point of `ℍ` is `G`-equivalent to a point of the closure of `F`. -/
  exists_smul_mem_closure : ∀ z : ℍ, ∃ g : G, g • z ∈ closure F

end UpperHalfPlane

namespace ModularGroup

variable {G : Subgroup SL(2, ℤ)} {R : Set SL(2, ℤ)}

/-- For a subgroup `G` of `SL(2, ℤ)` with a set `R` of right coset representatives (every
`γ ∈ SL(2, ℤ)` is uniquely `g r` with `g ∈ G`, `r ∈ R`), the map `s : R → G`,
`s(r) = r S α_r⁻¹`, where `α_r ∈ R` is the representative of the coset `G r S`.

See more: Stein, *Modular Forms: A Computational Approach*, p. 8, unnumbered, preceding
Proposition 1.17.
Catalogue: nt-con-generators-of-a-finite-index-subgroup-from-coset-representat. -/
def cosetGenS (hR : Subgroup.IsComplement (G : Set SL(2, ℤ)) R) (r : R) : G :=
  ⟨r * S * (hR.toRightFun (r * S) : SL(2, ℤ))⁻¹, hR.mul_inv_toRightFun_mem _⟩

/-- For a subgroup `G` of `SL(2, ℤ)` with a set `R` of right coset representatives, the map
`t : R → G`, `t(r) = r T β_r⁻¹`, where `β_r ∈ R` is the representative of the coset `G r T`.

See more: Stein, *Modular Forms: A Computational Approach*, p. 8, unnumbered, preceding
Proposition 1.17.
Catalogue: nt-con-generators-of-a-finite-index-subgroup-from-coset-representat. -/
def cosetGenT (hR : Subgroup.IsComplement (G : Set SL(2, ℤ)) R) (r : R) : G :=
  ⟨r * T * (hR.toRightFun (r * T) : SL(2, ℤ))⁻¹, hR.mul_inv_toRightFun_mem _⟩

/-- The candidate generating set `s(R) ∪ t(R)` of a subgroup `G` of `SL(2, ℤ)` built from a set
`R` of right coset representatives and the generators `S`, `T` of `SL(2, ℤ)`; it generates `G`
when `1 ∈ R` (Stein, Proposition 1.17).

See more: Stein, *Modular Forms: A Computational Approach*, p. 8, unnumbered, preceding
Proposition 1.17.
Catalogue: nt-con-generators-of-a-finite-index-subgroup-from-coset-representat. -/
def cosetGenerators (hR : Subgroup.IsComplement (G : Set SL(2, ℤ)) R) : Set G :=
  Set.range (cosetGenS hR) ∪ Set.range (cosetGenT hR)

end ModularGroup
