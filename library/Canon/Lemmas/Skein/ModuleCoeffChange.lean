/-
Change of coefficients of the Kauffman bracket skein module along a ring homomorphism, as a
semilinear map.
-/
import Canon.Lemmas.Skein.Mirror
import Canon.Lemmas.Skein.ModuleLift

/-!
# The change of coefficients of a skein module, as a semilinear map

A homomorphism of commutative rings `f : R → R'` that sends the unit `A` to the unit `A'`,
applied to every coefficient of a combination of isotopy classes of framed links, sends the skein
relations over `R` at `A` to the skein relations over `R'` at `A'`.  It therefore induces an
`f`-semilinear map between the skein modules, which sends the class of a framed link to the class
of the same framed link.  When `f` sends `A⁻¹` to `A'`, the same holds from the skein module of
the manifold with the reversed orientation.

## Main definitions and statements

* `Skein.SkeinModule.skeinSubmodule_le_comap_mapRange`: the relations at `A` go to the relations
  at `A'`.
* `Skein.SkeinModule.skeinSubmodule_neg_le_comap_mapRange`: the relations at `A` of the reversed
  manifold go to the relations at `A'`, when `f A⁻¹ = A'`.
* `Skein.SkeinModule.coeffChange`: the semilinear map, with `coeffChange_mk`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.SkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (o : Manifold.Orientation I M) {R : Type*} [CommRing R] {R' : Type*}
  [CommRing R'] {A : Rˣ} {A' : R'ˣ}

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- A ring homomorphism sending the unit `A` to the unit `A'` sends `A⁻¹` to `A'⁻¹`. -/
theorem map_units_inv_of_map_eq (f : R →+* R') (hA : f (A : R) = (A' : R')) :
    f ((A⁻¹ : Rˣ) : R) = ((A'⁻¹ : R'ˣ) : R') := by
  have h : Units.map (f : R →* R') A = A' := Units.ext hA
  rw [← h]
  rfl

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- A ring homomorphism applied to every coefficient sends a generator of a free module to the
generator. -/
theorem mapRange_single_one {X : Type*} (f : R →+* R') (x : X) :
    Finsupp.mapRange.linearMap f.toSemilinearMap (Finsupp.single x (1 : R)) =
      Finsupp.single x (1 : R') :=
  (Finsupp.mapRange_single (f := f) (hf := map_zero f)).trans
    (congrArg (Finsupp.single _) (map_one f))

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- The image of an expression `a - u b - v c` of a free module under a ring homomorphism applied
to every coefficient. -/
theorem mapRange_single_sub_smul_sub_smul {X : Type*} (f : R →+* R') (a b c : X) {u v : R}
    {u' v' : R'} (hu : f u = u') (hv : f v = v') :
    Finsupp.mapRange.linearMap f.toSemilinearMap
        (Finsupp.single a 1 - u • Finsupp.single b 1 - v • Finsupp.single c 1) =
      Finsupp.single a 1 - u' • Finsupp.single b 1 - v' • Finsupp.single c 1 := by
  rw [map_sub, map_sub, map_smulₛₗ, map_smulₛₗ, mapRange_single_one, mapRange_single_one,
    mapRange_single_one]
  exact congrArg₂ _ (congrArg₂ _ rfl (congrArg₂ _ hu rfl)) (congrArg₂ _ hv rfl)

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- The image of an expression `a + u b` of a free module under a ring homomorphism applied to
every coefficient. -/
theorem mapRange_single_add_smul {X : Type*} (f : R →+* R') (a b : X) {u : R} {u' : R'}
    (hu : f u = u') :
    Finsupp.mapRange.linearMap f.toSemilinearMap (Finsupp.single a 1 + u • Finsupp.single b 1) =
      Finsupp.single a 1 + u' • Finsupp.single b 1 := by
  rw [map_add, map_smulₛₗ, mapRange_single_one, mapRange_single_one]
  exact congrArg₂ _ rfl (congrArg₂ _ hu rfl)

/-- Applying a ring homomorphism `f` with `f A = A'` to every coefficient sends the skein
relations at `A` into the skein relations at `A'`: a skein expression and a trivial loop
expression go to the expressions of the same kind for the same framed links. -/
theorem skeinSubmodule_le_comap_mapRange (f : R →+* R') (hA : f (A : R) = (A' : R')) :
    skeinSubmodule o R A ≤
      (skeinSubmodule o R' A').comap (Finsupp.mapRange.linearMap f.toSemilinearMap) := by
  have hinv := map_units_inv_of_map_eq f hA
  refine Submodule.span_le.2 ?_
  rintro _ (⟨Lp, L0, Li, h, rfl⟩ | ⟨L, L', h, rfl⟩)
  · exact Submodule.subset_span (Or.inl ⟨Lp, L0, Li, h,
      mapRange_single_sub_smul_sub_smul f _ _ _ hA hinv⟩)
  · exact Submodule.subset_span (Or.inr ⟨L, L', h,
      mapRange_single_add_smul f _ _ (by rw [map_add, map_mul, map_mul, hA, hinv])⟩)

/-- Applying a ring homomorphism `f` with `f A⁻¹ = A'` to every coefficient sends the skein
relations at `A` of the manifold with the reversed orientation into the skein relations at `A'`
of the manifold. -/
theorem skeinSubmodule_neg_le_comap_mapRange (f : R →+* R')
    (hA : f ((A⁻¹ : Rˣ) : R) = (A' : R')) :
    skeinSubmodule (-o) R A ≤
      (skeinSubmodule o R' A').comap (Finsupp.mapRange.linearMap f.toSemilinearMap) := by
  rw [skeinSubmodule_neg]
  exact skeinSubmodule_le_comap_mapRange o f hA

/-- The change of coefficients of the skein module along a ring homomorphism `f : R → R'` with
`f A = A'`: the `f`-semilinear map from the skein module over `R` at `A` to the skein module over
`R'` at `A'` that applies `f` to every coefficient of a combination of framed links and keeps
the framed links. -/
def coeffChange (f : R →+* R') (hA : f (A : R) = (A' : R')) :
    SkeinModule o R A →ₛₗ[f] SkeinModule o R' A' :=
  (skeinSubmodule o R A).mapQ (skeinSubmodule o R' A')
    (Finsupp.mapRange.linearMap f.toSemilinearMap) (skeinSubmodule_le_comap_mapRange o f hA)

/-- The change of coefficients sends the class of a framed link to the class of the same framed
link. -/
theorem coeffChange_mk (f : R →+* R') (hA : f (A : R) = (A' : R')) (L : FramedLink I M) :
    coeffChange o f hA (mk o R A L) = mk o R' A' L :=
  (Submodule.mapQ_apply _ _ _ _).trans (congrArg Submodule.Quotient.mk (mapRange_single_one f _))

end Skein.SkeinModule
