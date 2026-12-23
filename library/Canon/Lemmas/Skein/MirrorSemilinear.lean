/-
The change of coefficients of a skein module along an isomorphism of rings, and the skein module
of the manifold with the reversed orientation over the same ring.
-/
import Canon.Lemmas.Skein.Mirror
import Canon.Lemmas.Skein.ModuleCoeffChange
import Canon.Lemmas.Skein.ModuleLift

/-!
# The skein module of the reversed manifold, up to a twist of the coefficients

A homomorphism of commutative rings which sends the unit `A` to the unit `A'` induces a
semilinear map between the skein modules at `A` and at `A'` (`Skein.SkeinModule.coeffChange`).
For an isomorphism of rings this map is a semilinear equivalence.

Reversing the orientation of the manifold exchanges `A` and `A⁻¹` (`Skein.SkeinModule.negEquiv`).
Hence an isomorphism of rings `σ` with `σ A⁻¹ = A'` identifies the skein module at `A` of the
reversed manifold with the skein module at `A'` of the manifold.  For the automorphism
`t ↦ t⁻¹` of a ring of Laurent polynomials and `A = A' = t` the two skein modules are taken over
the same ring at the same unit, and they are identified by a semilinear equivalence which fixes
the classes of framed links.

## Main definitions and results

* `Skein.SkeinModule.coeffChangeEquiv`: the semilinear equivalence induced by an isomorphism of
  rings, given by two mutually inverse ring homomorphisms.
* `Skein.SkeinModule.mirrorEquiv`: the semilinear equivalence between the skein module at `A` of
  the reversed manifold and the skein module at `A'` of the manifold, for an isomorphism of rings
  `σ` with `σ A⁻¹ = A'`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.SkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (o : Manifold.Orientation I M) {R : Type*} [CommRing R] {R' : Type*}
  [CommRing R'] {A : Rˣ} {A' : R'ˣ}

/-- The change of coefficients of the skein module along an isomorphism of commutative rings
`σ : R → R'`, with inverse `σ'`, such that `σ A = A'`: a `σ`-semilinear equivalence between the
skein module over `R` at `A` and the skein module over `R'` at `A'`. -/
def coeffChangeEquiv (σ : R →+* R') {σ' : R' →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (hA : σ (A : R) = (A' : R')) : SkeinModule o R A ≃ₛₗ[σ] SkeinModule o R' A' :=
  LinearEquiv.ofLinearMap (coeffChange o σ hA)
    (coeffChange o σ' (by rw [← hA]; exact RingHomInvPair.comp_apply_eq))
    (hom_ext o R' A' fun L => by
      rw [LinearMap.comp_apply, coeffChange_mk, coeffChange_mk, LinearMap.id_apply])
    (hom_ext o R A fun L => by
      rw [LinearMap.comp_apply, coeffChange_mk, coeffChange_mk, LinearMap.id_apply])

variable {σ : R →+* R'} {σ' : R' →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]

/-- The change of coefficients along an isomorphism of rings sends the class of a framed link to
the class of the same framed link. -/
@[simp]
theorem coeffChangeEquiv_mk (hA : σ (A : R) = (A' : R')) (L : FramedLink I M) :
    coeffChangeEquiv o σ hA (mk o R A L) = mk o R' A' L :=
  coeffChange_mk o σ hA L

/-- The inverse of the change of coefficients along an isomorphism of rings sends the class of a
framed link to the class of the same framed link. -/
@[simp]
theorem coeffChangeEquiv_symm_mk (hA : σ (A : R) = (A' : R')) (L : FramedLink I M) :
    (coeffChangeEquiv o σ hA).symm (mk o R' A' L) = mk o R A L := by
  rw [LinearEquiv.symm_apply_eq, coeffChangeEquiv_mk]

/-- **The skein module of the reversed manifold.**  Let `σ : R → R'` be an isomorphism of
commutative rings, with inverse `σ'`, such that `σ A⁻¹ = A'`.  The skein module over `R` at `A`
of the manifold with the reversed orientation is identified with the skein module over `R'` at
`A'` of the manifold by a `σ`-semilinear equivalence: reversing the orientation exchanges the two
smoothings of a crossing, hence `A` and `A⁻¹`, and `σ` sends `A⁻¹` to `A'`. -/
def mirrorEquiv (σ : R →+* R') {σ' : R' →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (hA : σ ((A⁻¹ : Rˣ) : R) = (A' : R')) : SkeinModule (-o) R A ≃ₛₗ[σ] SkeinModule o R' A' :=
  (negEquiv o R A).trans (coeffChangeEquiv o σ hA)

/-- The mirror equivalence sends the class of a framed link to the class of the same framed
link. -/
@[simp]
theorem mirrorEquiv_mk (hA : σ ((A⁻¹ : Rˣ) : R) = (A' : R')) (L : FramedLink I M) :
    mirrorEquiv o σ hA (mk (-o) R A L) = mk o R' A' L := by
  unfold mirrorEquiv
  rw [LinearEquiv.trans_apply, negEquiv_mk, coeffChangeEquiv_mk]

/-- The inverse of the mirror equivalence sends the class of a framed link to the class of the
same framed link. -/
@[simp]
theorem mirrorEquiv_symm_mk (hA : σ ((A⁻¹ : Rˣ) : R) = (A' : R')) (L : FramedLink I M) :
    (mirrorEquiv o σ hA).symm (mk o R' A' L) = mk (-o) R A L := by
  rw [LinearEquiv.symm_apply_eq, mirrorEquiv_mk]

end Skein.SkeinModule
