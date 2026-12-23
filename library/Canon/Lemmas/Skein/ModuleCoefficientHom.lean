/-
The change of coefficients of the Kauffman bracket skein module along a ring homomorphism, as a
semilinear map.
-/
import Canon.Lemmas.Skein.ModuleLift
import Canon.Lemmas.Skein.MullerBaseChange

/-!
# The change of coefficients of the skein module, as a semilinear map

A homomorphism of commutative rings `f : R → R'` that sends the unit `A` to the unit `A'`,
applied to every coefficient of a combination of isotopy classes of framed links, sends the
skein relations over `R` at `A` to the skein relations over `R'` at `A'`.  It therefore induces
an `f`-semilinear map between the skein modules, which sends the class of a framed link to the
class of the same framed link.

For complex conjugation and a unit `A` of absolute value one this is a conjugate-linear map from
the skein module at `A⁻¹` to the skein module at `A`.

## Main definitions and statements

* `Skein.skeinSubmodule_le_comap_mapRange`: the submodule of skein relations at `A` is sent into
  the submodule of skein relations at `A'`.
* `Skein.SkeinModule.coeffHom`: the semilinear map.
* `Skein.SkeinModule.coeffHom_mk`: it sends the class of a framed link to the class of the
  framed link.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (o : Manifold.Orientation I M) {R : Type*} [CommRing R] {R' : Type*}
  [CommRing R'] {A : Rˣ} {A' : R'ˣ}

/-- Applying a ring homomorphism `f` with `f A = A'` to every coefficient sends the skein
relations at `A` into the skein relations at `A'`: the skein expression of a skein triple and
the expression of a trivial component go to the expressions of the same kind for the same framed
links. -/
theorem skeinSubmodule_le_comap_mapRange (f : R →+* R') (hA : f (A : R) = (A' : R')) :
    skeinSubmodule o R A ≤
      (skeinSubmodule o R' A').comap (Finsupp.mapRange.linearMap f.toSemilinearMap) := by
  have hinv := MullerSkein.map_units_inv_eq f hA
  refine Submodule.span_le.2 ?_
  rintro _ (⟨Lp, L0, Li, h, rfl⟩ | ⟨L, L', h, rfl⟩)
  · exact Submodule.subset_span (Or.inl ⟨Lp, L0, Li, h,
      MullerSkein.mapRange_single_sub_smul_sub_smul f _ _ _ hA hinv⟩)
  · exact Submodule.subset_span (Or.inr ⟨L, L', h,
      MullerSkein.mapRange_single_add_smul f _ _ (by rw [map_add, map_mul, map_mul, hA, hinv])⟩)

/-- The change of coefficients of the skein module along a ring homomorphism `f : R → R'` with
`f A = A'`: the `f`-semilinear map from the skein module over `R` at `A` to the skein module
over `R'` at `A'` that applies `f` to every coefficient of a combination of framed links and
keeps the framed links. -/
def SkeinModule.coeffHom (f : R →+* R') (hA : f (A : R) = (A' : R')) :
    SkeinModule o R A →ₛₗ[f] SkeinModule o R' A' :=
  (skeinSubmodule o R A).mapQ (skeinSubmodule o R' A')
    (Finsupp.mapRange.linearMap f.toSemilinearMap) (skeinSubmodule_le_comap_mapRange o f hA)

/-- The change of coefficients sends the class of a framed link to the class of the same framed
link. -/
theorem SkeinModule.coeffHom_mk (f : R →+* R') (hA : f (A : R) = (A' : R'))
    (L : FramedLink I M) :
    SkeinModule.coeffHom o f hA (SkeinModule.mk o R A L) = SkeinModule.mk o R' A' L := by
  refine (Submodule.mapQ_apply _ _ _ _).trans (congrArg Submodule.Quotient.mk ?_)
  exact (Finsupp.mapRange_single (f := f) (hf := map_zero f)).trans
    (congrArg (Finsupp.single _) (map_one f))

end Skein
