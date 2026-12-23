import Canon.AlgebraicGeometry.Variety.RationalMapDomain
import Canon.AlgebraicGeometry.Variety.RationalMapDomain.Sanity

open CategoryTheory Limits AlgebraicGeometry Polynomial

namespace NT.Witnesses.AlgebraicGeometry.Variety.RationalMapDomain

/-- The affine line `𝔸¹_ℚ = Spec ℚ[x]` as a scheme over `Spec ℚ`. -/
noncomputable instance affineLineOver :
    (Spec (.of ℚ[X])).Over (Spec (.of ℚ)) :=
  ⟨Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ[X]))⟩

/-- The `ℚ`-algebra map `ℚ[x] → ℚ[x, 1/x]`, `x ↦ 1/x`. -/
noncomputable def invXAlgHom : ℚ[X] →ₐ[ℚ] Localization.Away (X : ℚ[X]) :=
  Polynomial.aeval (IsLocalization.Away.invSelf (X : ℚ[X]))

/-- The basic open `D(x) = 𝔸¹_ℚ ∖ {0}` of `𝔸¹_ℚ`. -/
noncomputable def basicOpenX : (Spec (.of ℚ[X])).Opens :=
  PrimeSpectrum.basicOpen (X : ℚ[X])

/-- The basic open `D(x)` of `𝔸¹_ℚ` is dense. -/
theorem dense_basicOpenX : Dense (basicOpenX : Set (Spec (.of ℚ[X]))) := by
  have : IrreducibleSpace (PrimeSpectrum ℚ[X]) := inferInstance
  refine IsOpen.dense basicOpenX.isOpen ?_
  have hX : PrimeSpectrum.basicOpen (X : ℚ[X]) ≠ ⊥ := by
    rw [Ne, PrimeSpectrum.basicOpen_eq_bot_iff]
    exact fun h ↦ X_ne_zero h.eq_zero
  exact (TopologicalSpace.Opens.ne_bot_iff_nonempty _).mp hX

/-- The inversion `x ↦ 1/x` on `D(x)` is a morphism over `Spec ℚ`. -/
theorem inversion_comp_over :
    (basicOpenIsoSpecAway (R := .of ℚ[X]) X).hom ≫
        Spec.map (CommRingCat.ofHom invXAlgHom.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ[X])) =
      Scheme.Opens.ι (X := Spec (.of ℚ[X])) (PrimeSpectrum.basicOpen X) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ[X])) := by
  refine Eq.trans ?_ (basicOpenIsoSpecAway_hom_SpecMap_assoc (R := .of ℚ[X]) X _)
  congr 1
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2
  refine RingHom.ext fun q ↦ ?_
  simp [invXAlgHom, IsScalarTower.algebraMap_apply ℚ ℚ[X] (Localization.Away (X : ℚ[X]))]

/-- The inversion `x ↦ 1/x` of `𝔸¹_ℚ`, as a `ℚ`-morphism on the schematically dense open
`D(x)`: a pair representing a pseudo-morphism `𝔸¹_ℚ ⇢ 𝔸¹_ℚ` over `Spec ℚ`. -/
noncomputable def inversionPseudoPartialMap :
    Scheme.PseudoPartialMap (Spec (.of ℚ)) (Spec (.of ℚ[X])) (Spec (.of ℚ[X])) where
  domain := basicOpenX
  isSchematicallyDense_domain := Scheme.isSchematicallyDense_of_dense dense_basicOpenX
  hom := (basicOpenIsoSpecAway (R := .of ℚ[X]) X).hom ≫
    Spec.map (CommRingCat.ofHom invXAlgHom.toRingHom)
  hom_comp_over := (Category.assoc _ _ _).trans inversion_comp_over

/-- The map `Spec K → Spec K` induced by `algebraMap K K` is the identity. -/
theorem specMap_algebraMap_self (K : Type*) [Field K] :
    Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 (Spec (.of K)) := by
  rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]

instance isIso_specMap_algebraMap_self (K : Type*) [Field K] :
    IsIso (Spec.map (CommRingCat.ofHom (algebraMap K K))) := by
  rw [specMap_algebraMap_self]; infer_instance

/-- Over a field `K`, regarded as its own fraction ring, a smooth `K`-scheme `x : X ⟶ Spec K` is
its own Néron model: every `K`-morphism `T ×_K K ⟶ X` comes from a unique `K`-morphism `T ⟶ X`
(Poonen 3.5.82; the base-field case of the notion's characterisation). -/
noncomputable def neronModelOfField (K : Type) [Field K] {X : Scheme.{0}}
    (x : X ⟶ Spec (.of K)) [Smooth x] :
    NeronModel K K x where
  model := X
  toBase := x
  smooth := inferInstance
  genericFibreIso := asIso (pullback.fst x (Spec.map (CommRingCat.ofHom (algebraMap K K))))
  genericFibreIso_hom_comp := by
    rw [asIso_hom, pullback.condition, specMap_algebraMap_self, Category.comp_id]
  existsUnique_extension := fun T t _ h hh ↦ by
    have ht : inv (pullback.fst t (Spec.map (CommRingCat.ofHom (algebraMap K K)))) ≫
        pullback.snd _ _ = t := by
      rw [IsIso.inv_comp_eq, pullback.condition, specMap_algebraMap_self, Category.comp_id]
    refine ⟨inv (pullback.fst _ _) ≫ h, ⟨by rw [Category.assoc, hh, ht], ?_⟩, ?_⟩
    · rw [asIso_hom, pullback.lift_fst, IsIso.hom_inv_id_assoc]
    · rintro g ⟨_, hg⟩
      rw [asIso_hom, pullback.lift_fst] at hg
      rw [IsIso.eq_inv_comp, hg]

/-- The structure morphism `𝔸¹_ℚ = Spec ℚ[x] ⟶ Spec ℚ` is smooth. -/
instance smooth_affineLine :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ[X]))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Smooth), CommRingCat.hom_ofHom,
    RingHom.smooth_algebraMap]
  exact {}

/-- The Néron model of the affine line `𝔸¹_ℚ` over `R = K = ℚ`: the smooth `ℚ`-scheme `𝔸¹_ℚ`
itself, with `N(T) = 𝔸¹_ℚ(T)` for every smooth `ℚ`-scheme `T`. A positive-dimensional smooth
`K`-variety over the (field, hence Dedekind) base `R = K`.
Original citation: Poonen, Rational Points on Varieties, §3.5.
See more: Liu, Tong, Néron models of algebraic curves, arXiv:1312.4822, Definition 2.2.
Catalogue: nt-def-n-ron-model-3. -/
noncomputable def neronModelAffineLineRat :
    NeronModel ℚ ℚ (Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ[X]))) :=
  neronModelOfField ℚ _

end NT.Witnesses.AlgebraicGeometry.Variety.RationalMapDomain
