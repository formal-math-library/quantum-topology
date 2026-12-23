import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.SmoothBaseChangeDeRham
import Canon.Lemmas.LanglandsStatement.Whittaker.ShriekRetraction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.Proofs.DerivedInverseImage

/-!
# Crystals on smooth affine schemes are modules over the operators

For algebras with étale coordinates the homotopy category of quasi-coherent sheaves on the de Rham
prestack of the spectrum is the derived category of modules over the operators, pullback being the
derived inverse image.  Every smooth algebra is a retract of one with coordinates, so the same
holds for all smooth algebras.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.exists_derivedInverseImage`
* `SatakeTheory.CoarseFunctor.Joint.exists_crystalEquivalences_of_smooth`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.SmoothCrystals

namespace SatakeTheory.CoarseFunctor.Joint

section Retracts

open CategoryTheory.Functor

variable {C C' D D' : Type*} [Category* C] [Category* C'] [Category* D] [Category* D']

/-- A functor between retracts of two categories, through an equivalence of the two that carries
one retraction to the other, is an equivalence. -/
theorem isEquivalence_of_retract {i : D ⥤ D'} {r : D' ⥤ D} (a : i ⋙ r ≅ 𝟭 D) {i' : C ⥤ C'}
    {r' : C' ⥤ C} (a' : i' ⋙ r' ≅ 𝟭 C) (E : D' ⥤ C') [E.IsEquivalence]
    (e : (r ⋙ i) ⋙ E ≅ E ⋙ r' ⋙ i') : (i ⋙ E ⋙ r').IsEquivalence := by
  let P : C ⥤ D := i' ⋙ E.inv ⋙ r
  let η : (i ⋙ E ⋙ r') ⋙ P ≅ 𝟭 _ :=
    isoWhiskerLeft i (isoWhiskerRight e.symm (E.inv ⋙ r)) ≪≫
      isoWhiskerLeft (i ⋙ r ⋙ i) (isoWhiskerRight E.asEquivalence.unitIso.symm r) ≪≫
        isoWhiskerRight a (i ⋙ r) ≪≫ a
  let ε : P ⋙ i ⋙ E ⋙ r' ≅ 𝟭 _ :=
    isoWhiskerLeft (i' ⋙ E.inv) (isoWhiskerRight e r') ≪≫
      isoWhiskerLeft i' (isoWhiskerRight E.asEquivalence.counitIso (r' ⋙ i' ⋙ r')) ≪≫
        isoWhiskerRight a' (i' ⋙ r') ≪≫ a'
  exact (CategoryTheory.Equivalence.mk _ P η.symm ε).isEquivalence_functor

/-- Squares of functors between the ambient categories restrict to squares of the functors between
their retracts. -/
theorem nonempty_square_of_retract {A A' B B' P P' Q Q' : Type*} [Category* A] [Category* A']
    [Category* B] [Category* B'] [Category* P] [Category* P'] [Category* Q] [Category* Q']
    {i : A ⥤ A'} {j : B ⥤ B'} {r : P' ⥤ P} {s : Q' ⥤ Q} {E : A' ⥤ P'} {F : B' ⥤ Q'} {g : A ⥤ B}
    {g' : A' ⥤ B'} {h : P ⥤ Q} {h' : P' ⥤ Q'} (a : g ⋙ j ≅ i ⋙ g') (e : g' ⋙ F ≅ E ⋙ h')
    (b : h' ⋙ s ≅ r ⋙ h) : Nonempty (g ⋙ j ⋙ F ⋙ s ≅ (i ⋙ E ⋙ r) ⋙ h) :=
  ⟨isoWhiskerRight a (F ⋙ s) ≪≫ isoWhiskerLeft i (isoWhiskerRight e s) ≪≫
    isoWhiskerLeft (i ⋙ E) b⟩

/-- A functor that is a retract of a second one along a retraction of categories. -/
theorem nonempty_iso_of_retraction {A A' P P' : Type*} [Category* A] [Category* A'] [Category* P]
    [Category* P'] {G : A ⥤ A'} {E F : A ⥤ P} {E' : A' ⥤ P'} {i : P ⥤ P'} {r : P' ⥤ P}
    (e : F ≅ G ⋙ E' ⋙ r) (e' : G ⋙ E' ≅ E ⋙ i) (h : i ⋙ r = 𝟭 P) : Nonempty (E ≅ F) :=
  ⟨isoWhiskerLeft E (eqToIso h).symm ≪≫ isoWhiskerRight e'.symm r ≪≫ e.symm⟩

end Retracts

open PointModels CochainComplex DerivedCategory MulOpposite Limits

variable {k : Type u} [Field k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

section Along

variable {A B C : Type u} [CommRing A] [Algebra k A] [Algebra.Smooth k A] [CommRing B] [Algebra k B]
  [Algebra.Smooth k B] [CommRing C] [Algebra k C] [Algebra.Smooth k C]

/-- Derived inverse image along a homomorphism of algebras. -/
def IsInverseImageAlong (f : A →ₐ[k] B)
    (G : DerivedCategory (ModuleCat.{u} (differentialOperators k A)) ⥤
      DerivedCategory (ModuleCat.{u} (differentialOperators k B))) : Prop :=
  letI := f.toRingHom.toAlgebra
  haveI : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  IsDerivedInverseImage k A B G

/-- It composes. -/
theorem IsInverseImageAlong.nonempty_comp_iso {f : A →ₐ[k] B} {g : B →ₐ[k] C} {h : A →ₐ[k] C}
    (hh : h = g.comp f)
    {G : DerivedCategory (ModuleCat.{u} (differentialOperators k A)) ⥤
      DerivedCategory (ModuleCat.{u} (differentialOperators k B))}
    {G' : DerivedCategory (ModuleCat.{u} (differentialOperators k B)) ⥤
      DerivedCategory (ModuleCat.{u} (differentialOperators k C))}
    {G'' : DerivedCategory (ModuleCat.{u} (differentialOperators k A)) ⥤
      DerivedCategory (ModuleCat.{u} (differentialOperators k C))}
    (hG : IsInverseImageAlong f G) (hG' : IsInverseImageAlong g G')
    (hG'' : IsInverseImageAlong h G'') : Nonempty (G ⋙ G' ≅ G'') := by
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  let := h.toRingHom.toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  have : IsScalarTower k B C := IsScalarTower.of_algebraMap_eq fun c => (g.commutes c).symm
  have : IsScalarTower k A C := IsScalarTower.of_algebraMap_eq fun c => (h.commutes c).symm
  have : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun a => DFunLike.congr_fun hh a
  exact IsDerivedInverseImage.nonempty_comp_iso hG hG' hG''

/-- Along the identity it is the identity. -/
theorem IsInverseImageAlong.nonempty_id_iso
    {G : DerivedCategory (ModuleCat.{u} (differentialOperators k A)) ⥤
      DerivedCategory (ModuleCat.{u} (differentialOperators k A))}
    (hG : IsInverseImageAlong (AlgHom.id k A) G) : Nonempty (G ≅ 𝟭 _) :=
  IsDerivedInverseImage.nonempty_self_iso hG

end Along

section Existence

variable (A B : Type u) [CommRing A] [Algebra k A] [Algebra.Smooth k A] [CommRing B] [Algebra k B]
  [Algebra A B] [IsScalarTower k A B]

/-- **Derived inverse image** along a map of smooth algebras: exact, preserving sums, with value
the transfer module on the free module. -/
theorem exists_derivedInverseImage :
    ∃ (G : DerivedCategory (ModuleCat.{u} (differentialOperators k A)) ⥤
        DerivedCategory (ModuleCat.{u} (differentialOperators k B)))
      (_ : G.CommShift ℤ) (_ : G.IsTriangulated)
      (_ : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) G)
      (e : G.obj (freeObject (differentialOperators k A)) ≅ transferObject k A B),
      (∀ r : differentialOperators k A,
        G.map ((DerivedCategory.singleFunctor _ 0).map
          (FilteredAlgebra.rightScalar (op r))) ≫ e.hom =
          e.hom ≫ (DerivedCategory.singleFunctor _ 0).map (DifferentialFrame.transferAction
            (differentialOperators k B) (transferOperators k A B) (op r))) ∧
      IsDerivedInverseImage k A B G := by
  let DA := differentialOperators k A
  let DB := differentialOperators k B
  let F := SemifreeResolution.functor DA
  obtain ⟨G, _, _, _, e, he, hres⟩ :=
    BalancedTensorProduct.exists_derived_leftTensor DB DA (transferOperators k A B)
  refine ⟨G, ‹_›, ‹_›, ‹_›, e, he, ?_⟩
  have : ∀ K, QuasiIso ((SemifreeResolution.augmentation DA).app K) := fun K =>
    SemifreeResolution.quasiIso_augmentation_app _ K
  obtain ⟨eQ⟩ := hres F (SemifreeResolution.augmentation DA) fun K =>
    SemifreeResolution.isKProjective_complex K
  exact ⟨eQ ≪≫ Functor.isoWhiskerRight (Functor.isoWhiskerLeft F
      (NatIso.mapHomologicalComplex (inverseImageTransferIso k A B) (ComplexShape.up ℤ))) _⟩

end Existence

/-- Derived inverse image exists along every homomorphism. -/
theorem exists_isInverseImageAlong {A B : Type u} [CommRing A] [Algebra k A] [Algebra.Smooth k A]
    [CommRing B] [Algebra k B] [Algebra.Smooth k B] (f : A →ₐ[k] B) :
    ∃ G : DerivedCategory (ModuleCat.{u} (differentialOperators k A)) ⥤
        DerivedCategory (ModuleCat.{u} (differentialOperators k B)), IsInverseImageAlong f G := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  obtain ⟨G, -, -, -, -, -, h⟩ := exists_derivedInverseImage (k := k) A B
  exact ⟨G, h⟩

/-- Derived inverse image is unique. -/
theorem IsInverseImageAlong.nonempty_iso {A B : Type u} [CommRing A] [Algebra k A]
    [Algebra.Smooth k A] [CommRing B] [Algebra k B] [Algebra.Smooth k B] {f : A →ₐ[k] B}
    {G G' : DerivedCategory (ModuleCat.{u} (differentialOperators k A)) ⥤
      DerivedCategory (ModuleCat.{u} (differentialOperators k B))}
    (hG : IsInverseImageAlong f G) (hG' : IsInverseImageAlong f G') : Nonempty (G ≅ G') := by
  obtain ⟨e⟩ := hG
  obtain ⟨e'⟩ := hG'
  exact ⟨Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso _ _) _ _ _ _
    (e ≪≫ e'.symm)⟩

/-- Derived inverse image commutes with shifts. -/
theorem IsInverseImageAlong.nonempty_shift_iso {A B : Type u} [CommRing A] [Algebra k A]
    [Algebra.Smooth k A] [CommRing B] [Algebra k B] [Algebra.Smooth k B] {f : A →ₐ[k] B}
    {G : DerivedCategory (ModuleCat.{u} (differentialOperators k A)) ⥤
      DerivedCategory (ModuleCat.{u} (differentialOperators k B))}
    (hG : IsInverseImageAlong f G) (K : DerivedCategory _) (m : ℤ) :
    Nonempty (G.obj (K⟦m⟧) ≅ (G.obj K)⟦m⟧) := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  obtain ⟨G', _, -, -, -, -, h⟩ := exists_derivedInverseImage (k := k) A B
  obtain ⟨e⟩ := hG.nonempty_iso (f := f) h
  exact ⟨e.app _ ≪≫ (G'.commShiftIso m).app K ≪≫
    (CategoryTheory.shiftFunctor _ m).mapIso (e.app K).symm⟩

/-- Derived inverse image for a structure of algebra is that along the structure map. -/
theorem IsDerivedInverseImage.isInverseImageAlong {A B : Type u} [CommRing A] [Algebra k A]
    [Algebra.Smooth k A] [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    {G : DerivedCategory (ModuleCat.{u} (differentialOperators k A)) ⥤
      DerivedCategory (ModuleCat.{u} (differentialOperators k B))}
    (hG : IsDerivedInverseImage k A B G) :
    IsInverseImageAlong (IsScalarTower.toAlgHom k A B) G := by
  have key : ∀ (i j : Algebra A B) (hi : @IsScalarTower k A B _ i.toSMul _)
      (hj : @IsScalarTower k A B _ j.toSMul _), i = j →
      @IsDerivedInverseImage k A B _ _ _ _ _ i hi _ _ _ _ G →
        @IsDerivedInverseImage k A B _ _ _ _ _ j hj _ _ _ _ G := by
    rintro i _ hi hj rfl h
    exact h
  exact key ‹Algebra A B› _ ‹IsScalarTower k A B› _ (Algebra.algebra_ext _ _ fun _ => rfl) hG

variable [CharZero k]

/-- **Crystals on smooth affine schemes are modules over the operators**, with pullback the derived
inverse image. -/
theorem exists_crystalEquivalences_of_smooth (hT : InfinityCat.IsEquivalence (toAnimated k)) :
    ∃ E : ∀ (R : Type u) [CommRing R] [Algebra k R],
        DerivedCategory (ModuleCat.{u} (differentialOperators k R)) ⥤ AlgSheaves (deRhamSpec k) R,
      (∀ (R : Type u) [CommRing R] [Algebra k R] [Algebra.Smooth k R], (E R).IsEquivalence) ∧
      (∀ (A B : Type u) [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [Algebra.Smooth k A]
        [Algebra.Smooth k B] (f : A →ₐ[k] B)
        (G : DerivedCategory (ModuleCat.{u} (differentialOperators k A)) ⥤
          DerivedCategory (ModuleCat.{u} (differentialOperators k B))), IsInverseImageAlong f G →
          Nonempty (G ⋙ E B ≅ E A ⋙ algHomPullback (deRhamSpec k) f)) ∧
      (∀ (R : Type u) [CommRing R] [Algebra k R] [Algebra.Smooth k R]
        (K : DerivedCategory (ModuleCat.{u} (differentialOperators k R))) (m : ℤ),
          Nonempty ((E R).obj (K⟦m⟧) ≅ (CategoryTheory.shiftFunctor (StableHomotopy
            (Prestack.isStableCategory_qcoh _)) m).obj ((E R).obj K))) ∧
      (∀ (R : Type u) [CommRing R] [Algebra k R] [Algebra.Smooth k R] {n : ℕ}
        (_ : CoordinateSystem k R (Fin n)) {m : ℤ}
        {K : DerivedCategory (ModuleCat.{u} (differentialOperators k R))}
        (f : (DerivedCategory.singleFunctor _ m).obj
          (ModuleCat.of (differentialOperators k R) (differentialOperators k R)) ⟶ K) (a : k),
          (E R).map (a • f) = (E R).map f ≫ sectionScalar _ a) ∧
      ∀ (R : Type u) [CommRing R] [Algebra k R] [Algebra.Smooth k R] {n : ℕ}
        (_ : CoordinateSystem k R (Fin n)), ExtendsCrystalSections (E R) := by
  classical
  obtain ⟨E, hE, hG, -, hs, hm, hx⟩ := exists_crystalEquivalences hT
  have hEf : ∀ {V W : Type u} [CommRing V] [Algebra k V] [CommRing W] [Algebra k W]
      [Algebra.Smooth k V] [Algebra.Smooth k W] {n d : ℕ} (_ : CoordinateSystem k V (Fin n))
      (_ : CoordinateSystem k W (Fin d)) (f : V →ₐ[k] W)
      {G : DerivedCategory (ModuleCat.{u} (differentialOperators k V)) ⥤
        DerivedCategory (ModuleCat.{u} (differentialOperators k W))}, IsInverseImageAlong f G →
        Nonempty (G ⋙ E W ≅ E V ⋙ algHomPullback (deRhamSpec k) f) := by
    intro V W _ _ _ _ _ _ n d cV cW f G h
    let := f.toRingHom.toAlgebra
    have : IsScalarTower k V W := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
    obtain ⟨G', -, -, -, -, -, h', ⟨e⟩⟩ := hG V W cV cW
    obtain ⟨i⟩ := h.nonempty_iso (f := f) h'
    exact ⟨Functor.isoWhiskerRight i (E W) ≪≫ e⟩
  have key : ∀ (R : Type u) [CommRing R] [Algebra k R],
      ∃ F : DerivedCategory (ModuleCat.{u} (differentialOperators k R)) ⥤
          AlgSheaves (deRhamSpec k) R,
        ∀ [Algebra.Smooth k R], ∃ (n : ℕ) (V : Type u) (_ : CommRing V) (_ : Algebra k V)
          (_ : Algebra.Smooth k V) (_ : CoordinateSystem k V (Fin n)) (i : R →ₐ[k] V)
          (r : V →ₐ[k] R) (G : DerivedCategory (ModuleCat.{u} (differentialOperators k R)) ⥤
            DerivedCategory (ModuleCat.{u} (differentialOperators k V))),
          r.comp i = AlgHom.id k R ∧ IsInverseImageAlong i G ∧
            Nonempty (F ≅ G ⋙ E V ⋙ algHomPullback (deRhamSpec k) r) := by
    intro R _ _
    by_cases h : Algebra.Smooth k R
    · obtain ⟨n, V, _, _, _, i, r, hir, ⟨c⟩⟩ := exists_coordinateSystem_retraction k R
      obtain ⟨G, hG⟩ := exists_isInverseImageAlong i
      exact ⟨_, n, V, _, _, ‹_›, c, i, r, G, hir, hG, ⟨Iso.refl _⟩⟩
    · exact ⟨(Functor.const _).obj (SSet.hoObj (Prestack.structureSheaf _)), absurd ‹_› h⟩
  choose F hF using key
  have hθ (R : Type u) [CommRing R] [Algebra k R] [Algebra.Smooth k R] {n : ℕ}
      (c : CoordinateSystem k R (Fin n)) : Nonempty (E R ≅ F R) := by
    obtain ⟨_, V, _, _, _, c', i, r, Gi, hir, hGi, ⟨e⟩⟩ := hF R
    obtain ⟨e'⟩ := hEf c c' i hGi
    exact nonempty_iso_of_retraction e e' (algHomPullback_retraction (deRhamSpec k) hir)
  refine ⟨F, fun R _ _ _ => ?_, fun A B _ _ _ _ _ _ f G h => ?_, fun R _ _ _ K m => ?_,
    fun R _ _ _ n c m K f a => (hθ R c).elim fun θ =>
      map_eq_comp_sectionScalar_of_iso θ (hm R c f a),
    fun R _ _ _ n c => (hθ R c).elim (hx R c).of_iso⟩
  · obtain ⟨n, V, _, _, _, c, i, r, Gi, hir, hGi, ⟨e⟩⟩ := hF R
    have := hE V c
    obtain ⟨Gr, hGr⟩ := exists_isInverseImageAlong r
    obtain ⟨Gε, hGε⟩ := exists_isInverseImageAlong (i.comp r)
    obtain ⟨eε⟩ := hEf c c (i.comp r) hGε
    obtain ⟨Gid, hGid⟩ := exists_isInverseImageAlong (AlgHom.id k R)
    obtain ⟨a₁⟩ := hGi.nonempty_comp_iso hir.symm hGr hGid
    obtain ⟨a₂⟩ := hGid.nonempty_id_iso
    obtain ⟨b⟩ : Nonempty (Gr ⋙ Gi ≅ Gε) := hGr.nonempty_comp_iso rfl hGi hGε
    have := isEquivalence_of_retract (a₁ ≪≫ a₂)
      (eqToIso (algHomPullback_retraction (deRhamSpec k) hir)) (E V)
      (Functor.isoWhiskerRight b (E V) ≪≫ eε ≪≫
        Functor.isoWhiskerLeft (E V) (eqToIso (algHomPullback_comp (deRhamSpec k) r i)))
    exact Functor.isEquivalence_of_iso e.symm
  · obtain ⟨n, V, _, _, _, c, i, r, Gi, hir, hGi, ⟨e⟩⟩ := hF A
    obtain ⟨d, W, _, _, _, c', j, s, Gj, hjs, hGj, ⟨e'⟩⟩ := hF B
    let φ : V →ₐ[k] W := (j.comp f).comp r
    obtain ⟨Gφ, hGφ⟩ := exists_isInverseImageAlong φ
    obtain ⟨eφ⟩ := hEf c c' φ hGφ
    obtain ⟨H, hH⟩ := exists_isInverseImageAlong (j.comp f)
    obtain ⟨a⟩ := h.nonempty_comp_iso rfl hGj hH
    obtain ⟨b⟩ := hGi.nonempty_comp_iso (g := φ)
      (by rw [AlgHom.comp_assoc, hir, AlgHom.comp_id]) hGφ hH
    have hφ : algHomPullback (deRhamSpec k) φ ⋙ algHomPullback (deRhamSpec k) s =
        algHomPullback (deRhamSpec k) r ⋙ algHomPullback (deRhamSpec k) f :=
      algHomPullback_comm _ (by
        rw [← AlgHom.comp_assoc, ← AlgHom.comp_assoc, hjs, AlgHom.id_comp])
    obtain ⟨t⟩ := nonempty_square_of_retract (a ≪≫ b.symm) eφ (eqToIso hφ)
    exact ⟨Functor.isoWhiskerLeft G e' ≪≫ t ≪≫
      Functor.isoWhiskerRight e.symm (algHomPullback (deRhamSpec k) f)⟩
  · obtain ⟨n, V, _, _, _, c, i, r, Gi, -, hGi, ⟨e⟩⟩ := hF R
    obtain ⟨a⟩ := hGi.nonempty_shift_iso K m
    obtain ⟨b⟩ := hs V c (Gi.obj K) m
    let f := (deRhamSpec k).map (CommAlgCat.ofHom r).op
    let P := StableHomotopy.map (Prestack.isStableCategory_qcoh _)
      (Prestack.isStableCategory_qcoh _) (Prestack.underlyingPullback f)
    obtain ⟨_, -⟩ := StableHomotopy.exists_isTriangulated_map
      (hC := Prestack.isStableCategory_qcoh _) (hD := Prestack.isStableCategory_qcoh _)
      (Prestack.preservesSmallColimits_underlyingPullback_field f)
    exact ⟨e.app _ ≪≫ P.mapIso ((E V).mapIso a ≪≫ b) ≪≫ (P.commShiftIso m).app _ ≪≫
      (CategoryTheory.shiftFunctor (StableHomotopy (Prestack.isStableCategory_qcoh _)) m).mapIso
        (e.app K).symm⟩

end SatakeTheory.CoarseFunctor.Joint

end
