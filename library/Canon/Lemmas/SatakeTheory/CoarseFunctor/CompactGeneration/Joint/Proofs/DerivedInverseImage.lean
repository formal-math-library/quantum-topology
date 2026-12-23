import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Proofs.InverseImageSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.InverseImageComp

/-!
# Derived inverse images of modules over the operators compose

Restricted to functions, the inverse image of a K-projective complex of modules over the operators
is K-projective. So a resolution of it stays one after a further inverse image, and derived inverse
images compose.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.IsDerivedInverseImage.nonempty_comp_iso`
* `SatakeTheory.CoarseFunctor.Joint.IsDerivedInverseImage.nonempty_self_iso`
-/

noncomputable section

universe u

open CategoryTheory TensorProduct DerivedGeometry DerivedGeometry.SmoothCrystals

namespace SatakeTheory.CoarseFunctor.Joint

attribute [local instance] functionsModule

variable {k R S T : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing T] [Algebra k R]
  [Algebra k S] [Algebra k T] [Algebra R S] [Algebra S T] [IsScalarTower k R S]
  [IsScalarTower k S T]

/-- A map of complexes over the operators is a quasi-isomorphism when its fibre at the universal
point is. -/
theorem quasiIso_of_fibreComplexMap_universal
    {L L' : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ} (u : L ⟶ L')
    [h : QuasiIso (fibreComplexMap (ClassicalPoint.universal k R) u)] : QuasiIso u := by
  let z := ClassicalPoint.universal k R
  let G := ModuleCat.restrictScalars.{u} (R := R) (S := differentialOperators k R)
    (functionsHom k R)
  have h' := (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (fibreComplexIso z L)
    (fibreComplexIso z L') (fibreComplexIso_naturality z u).symm)).2 h
  have h'' : QuasiIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map u) := by
    let e := NatIso.mapHomologicalComplex (Functor.isoWhiskerLeft G (ModuleCat.extendScalarsId R))
      (ComplexShape.up ℤ)
    exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (e.app L) (e.app L')
      (e.hom.naturality u).symm)).1 h'
  have hT : ∀ T : ShortComplex (ModuleCat.{u} (differentialOperators k R)),
      T.Exact → (T.map G).Exact := fun T hT => by
    rw [ShortComplex.moduleCat_exact_iff] at hT ⊢
    exact hT
  have hexact : (∀ T : ShortComplex (ModuleCat.{u} (differentialOperators k R)), T.Exact →
      (T.map G).Exact) ↔ G.PreservesHomology := (Functor.exact_tfae _).out 1 2
  have : G.PreservesHomology := hexact.1 hT
  have : G.ReflectsIsomorphisms := inferInstance
  exact (HomologicalComplex.quasiIso_map_iff_of_preservesHomology u G).1 h''

variable [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)]
  [∀ n, Module.Finite S (PrincipalParts k S n)] [∀ n, Module.Projective S (PrincipalParts k S n)]
  [∀ n, Module.Finite T (PrincipalParts k T n)] [∀ n, Module.Projective T (PrincipalParts k T n)]
  [Algebra.FiniteType k R] [Algebra.FiniteType k S] [Algebra.FiniteType k T]

open PointModels CochainComplex in
/-- The inverse image along `S → T` of the resolution of the inverse image along `R → S` of a
K-projective complex is quasi-isomorphic to that of the inverse image. -/
theorem quasiIso_map_augmentation_inverseImage
    (L : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) [L.IsKProjective] :
    QuasiIso ((inverseImageComplexes k S T).map
      ((SemifreeResolution.augmentation (differentialOperators k S)).app
        ((inverseImageComplexes k R S).obj L))) := by
  let K := (inverseImageComplexes k R S).obj L
  let P := (SemifreeResolution.functor (differentialOperators k S)).obj K
  let π : P ⟶ K := (SemifreeResolution.augmentation (differentialOperators k S)).app K
  let z := ClassicalPoint.universal k T
  have h : QuasiIso (fibreComplexMap (z.below (structureMap k S T)) π) :=
    quasiIso_fibreComplexMap_augmentation_inverseImage (S := S) L (z.below (structureMap k S T))
  have hc : (fibreInverseImageIso P z).hom ≫ fibreComplexMap (z.below (structureMap k S T)) π =
      fibreComplexMap z ((inverseImageComplexes k S T).map π) ≫ (fibreInverseImageIso K z).hom := by
    refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    have h₁ := fibreMap_id_eq z ((inverseImageComplexes k S T).map π) n x
    have h₂ := fibreMap_id_eq (z.below (structureMap k S T)) π n (fibreInverseImage P z n x)
    have h₃ := fibreInverseImage_fibreMap (𝟙 z) π n x
    exact h₂.symm.trans (h₃.symm.trans (congrArg (fibreInverseImage K z n) h₁))
  have : QuasiIso (fibreComplexMap z ((inverseImageComplexes k S T).map π)) :=
    (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (fibreInverseImageIso P z)
      (fibreInverseImageIso K z) hc)).2 h
  exact quasiIso_of_fibreComplexMap_universal _

variable [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k S))]
  [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k T))]

open PointModels CochainComplex in
variable (k R S) in
/-- A functor on derived categories that is derived inverse image. -/
abbrev IsDerivedInverseImage (G : DerivedCategory (ModuleCat.{u} (differentialOperators k R)) ⥤
    DerivedCategory (ModuleCat.{u} (differentialOperators k S))) : Prop :=
  Nonempty (DerivedCategory.Q ⋙ G ≅ (SemifreeResolution.functor (differentialOperators k R) ⋙
    inverseImageComplexes k R S) ⋙ DerivedCategory.Q)

variable [Algebra R T] [IsScalarTower k R T] [IsScalarTower R S T]

open PointModels CochainComplex in
/-- **Derived inverse images compose.** -/
theorem IsDerivedInverseImage.nonempty_comp_iso
    {G : DerivedCategory (ModuleCat.{u} (differentialOperators k R)) ⥤
      DerivedCategory (ModuleCat.{u} (differentialOperators k S))}
    {G' : DerivedCategory (ModuleCat.{u} (differentialOperators k S)) ⥤
      DerivedCategory (ModuleCat.{u} (differentialOperators k T))}
    {G'' : DerivedCategory (ModuleCat.{u} (differentialOperators k R)) ⥤
      DerivedCategory (ModuleCat.{u} (differentialOperators k T))}
    (hG : IsDerivedInverseImage k R S G) (hG' : IsDerivedInverseImage k S T G')
    (hG'' : IsDerivedInverseImage k R T G'') : Nonempty (G ⋙ G' ≅ G'') := by
  obtain ⟨e⟩ := hG
  obtain ⟨e'⟩ := hG'
  obtain ⟨e''⟩ := hG''
  let F := SemifreeResolution.functor (differentialOperators k R)
  let F' := SemifreeResolution.functor (differentialOperators k S)
  let Ψ := inverseImageComplexes k R S
  let Ψ' := inverseImageComplexes k S T
  let α : (F ⋙ Ψ) ⋙ (F' ⋙ Ψ') ⋙ DerivedCategory.Q ⟶ (F ⋙ Ψ) ⋙ Ψ' ⋙ DerivedCategory.Q :=
    Functor.whiskerLeft (F ⋙ Ψ) (Functor.whiskerRight
      (SemifreeResolution.augmentation (differentialOperators k S)) (Ψ' ⋙ DerivedCategory.Q))
  have : IsIso α := by
    have : ∀ K, IsIso (α.app K) := fun K => by
      have : (F.obj K).IsKProjective := SemifreeResolution.isKProjective_complex K
      have := quasiIso_map_augmentation_inverseImage (S := S) (T := T) (F.obj K)
      exact inferInstanceAs (IsIso (DerivedCategory.Q.map (Ψ'.map
        ((SemifreeResolution.augmentation (differentialOperators k S)).app (Ψ.obj (F.obj K))))))
    exact NatIso.isIso_of_isIso_app α
  let i : DerivedCategory.Q ⋙ G ⋙ G' ≅ DerivedCategory.Q ⋙ G'' :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e G' ≪≫
      Functor.isoWhiskerLeft (F ⋙ Ψ) e' ≪≫ asIso α ≪≫
        Functor.isoWhiskerLeft F (Functor.isoWhiskerRight
          (NatIso.mapHomologicalComplex (inverseImageCompIso k R S T) (ComplexShape.up ℤ))
            DerivedCategory.Q) ≪≫ e''.symm
  exact ⟨Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso _ _) _ _ _ _ i⟩

omit [Algebra.FiniteType k R] in
open PointModels CochainComplex in
/-- Derived inverse image along the identity is the identity. -/
theorem IsDerivedInverseImage.nonempty_self_iso
    {G : DerivedCategory (ModuleCat.{u} (differentialOperators k R)) ⥤
      DerivedCategory (ModuleCat.{u} (differentialOperators k R))}
    (hG : IsDerivedInverseImage k R R G) : Nonempty (G ≅ 𝟭 _) := by
  obtain ⟨e⟩ := hG
  let F := SemifreeResolution.functor (differentialOperators k R)
  let α : F ⋙ DerivedCategory.Q ⟶ DerivedCategory.Q :=
    Functor.whiskerRight (SemifreeResolution.augmentation (differentialOperators k R))
      DerivedCategory.Q
  have : IsIso α := by
    have : ∀ K, IsIso (α.app K) := fun K => by
      have := SemifreeResolution.quasiIso_augmentation_app (differentialOperators k R) K
      exact inferInstanceAs (IsIso (DerivedCategory.Q.map
        ((SemifreeResolution.augmentation (differentialOperators k R)).app K)))
    exact NatIso.isIso_of_isIso_app α
  let i : DerivedCategory.Q ⋙ G ≅ DerivedCategory.Q ⋙ 𝟭 _ :=
    e ≪≫ Functor.isoWhiskerRight (Functor.isoWhiskerLeft F
      (NatIso.mapHomologicalComplex (inverseImageSelfIso k R) (ComplexShape.up ℤ) ≪≫
        Functor.mapHomologicalComplexIdIso _ _))
        DerivedCategory.Q ≪≫ asIso α ≪≫ (Functor.rightUnitor _).symm
  exact ⟨Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso _ _) _ _ _ _ i⟩

end SatakeTheory.CoarseFunctor.Joint

end
