import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.AffineSectionsColimits
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DModule.Grothendieck
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.DeRhamExact
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# Affine sections of the de Rham transform, degree by degree

Let `p : Z ⟶ X` be flat, `P` invertible with a connection along `p`, and `A` an affine open of `Z`
over an affine open `U` of `X`. The sections on `A` of a degree of `DR(p^* M ⊗ P)` are a finite
power of `Γ(P, A) ⊗ Γ(M, U)`, so they form an exact functor of the quasi-coherent D-module `M`
which preserves colimits.

## Main results

* `ClassicalLanglands.tensorSectionsIso`, `ClassicalLanglands.formSectionsIso`
* `ClassicalLanglands.ConnectionAlong.preservesColimits_deRhamSections`,
  `ClassicalLanglands.ConnectionAlong.preservesFiniteLimits_deRhamSections`
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry
  MonoidalCategory TensorProduct AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.ClassicalLanglands

open SatakeTheory.RankOne _root_.ClassicalLanglands

variable {k : Type u} [Field k] {X Z : Over (Spec (CommRingCat.of k))} (p : Z ⟶ X)
  (P : Z.left.Modules) [P.IsQuasicoherent] {U : X.left.Opens} {A : Z.left.Opens}
  (h : A ≤ p.left ⁻¹ᵁ U) (hU : IsAffineOpen U) (hA : IsAffineOpen A)

/-- Tensoring the sections on `U` with those of `P` on `A`. -/
abbrev sectionsTensor : (Scheme.Modules.qcProp X.left).FullSubcategory ⥤ AddCommGrpCat.{u} :=
  letI := pulledModule p P h
  ((Scheme.Modules.qcProp X.left).ι ⋙ openModuleSections U) ⋙
    tensorLeft (ModuleCat.of Γ(X.left, U) Γ(P, A)) ⋙
      forget₂ (ModuleCat.{u} Γ(X.left, U)) AddCommGrpCat.{u}

include hU hA in
/-- The sections of `p⁻¹M ⊗ P` on an affine open over an affine one. -/
def affinePairIso (M : (Scheme.Modules.qcProp X.left).FullSubcategory) :
    (sectionsTensor p P h).obj M ≅ (relativeTensorQuasicoherent p P ⋙ affineSections A).obj M :=
  letI := pulledModule p P h
  haveI : M.obj.IsQuasicoherent := M.property
  (AddEquiv.ofBijective
    (AddMonoidHom.mk' (fun a : Γ(P, A) ⊗[Γ(X.left, U)] Γ(M.obj, U) =>
        (Scheme.Modules.sheafificationSection ((moduleBimodule p P).tensorObj M.obj.val) A
          (presheafPairing p M.obj P h a) :
            (relativeTensorQuasicoherent p P ⋙ affineSections A).obj M))
      fun a b => (congrArg _ (map_add (presheafPairing p M.obj P h) a b)).trans (map_add _ _ _))
    (bijective_affinePair p M.obj P h hU hA)).toAddCommGrpIso

include hU hA in
/-- The sections of `p⁻¹M ⊗ P` on an affine open over an affine one, naturally. -/
def tensorSectionsIso :
    sectionsTensor p P h ≅ relativeTensorQuasicoherent p P ⋙ affineSections A :=
  letI := pulledModule p P h
  NatIso.ofComponents (affinePairIso p P h hU hA) fun f =>
    AddCommGrpCat.hom_ext (AddMonoidHom.ext fun a => (map_affinePair p P h f.hom a).symm)

variable {n : ℕ} (F : Fin n → vectorFields X ⊤)
  (hF : ∀ U : X.left.Opens, Function.Bijective fun a : Fin n → Γ(X.left, U) =>
    ∑ j, a j • restrictVectorField (le_top : U ≤ ⊤) (F j))

attribute [local instance] sectionsAlgebra

/-- A finite power of abelian groups, as a functor. -/
abbrev powerFunctor (T : Type) : AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} :=
  (Discrete.functor fun _ : T => 𝟭 AddCommGrpCat.{u}).flip ⋙ lim

include hF in
/-- The sections of forms with values in `p⁻¹M ⊗ P`, in a frame, naturally. -/
def formSectionsIso (i : ℕ) :
    relativeTensorQuasicoherent p P ⋙ (Scheme.Modules.qcProp Z.left).ι ⋙ relativeForms p i ⋙
        openSectionsFunctor A ≅
      (relativeTensorQuasicoherent p P ⋙ affineSections A) ⋙
        powerFunctor (Set.powersetCard (Fin n) i) :=
  NatIso.ofComponents
    (fun M => (show RelativeForm p ((relativeTensorQuasicoherent p P).obj M).obj i A ≃+ _ from
        RelativeForm.frameEquiv F hF).toAddCommGrpIso ≪≫
      (limit.isoLimitCone (AddCommGrpCat.HasLimit.productLimitCone
        fun _ : Set.powersetCard (Fin n) i =>
          (affineSections A).obj ((relativeTensorQuasicoherent p P).obj M))).symm ≪≫
      HasLimit.isoOfNatIso (Discrete.natIso fun _ => Iso.refl _))
    fun {M N} f => limit.hom_ext fun ⟨s⟩ => by
      change (_ ≫ _ ≫ _ ≫ _) ≫ _ = ((_ ≫ _ ≫ _) ≫ limMap _) ≫ _
      simp only [Category.assoc, limMap_π]
      erw [HasLimit.isoOfNatIso_hom_π, HasLimit.isoOfNatIso_hom_π_assoc]
      erw [limit.isoLimitCone_inv_π_assoc, limit.isoLimitCone_inv_π_assoc]
      exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun η =>
        RelativeForm.frameValues_mapValues F ((relativeTensorQuasicoherent p P).map f).hom η s)

theorem preservesColimits_powerFunctor (T : Type) [Finite T] :
    PreservesColimitsOfSize.{u, u} (powerFunctor.{u} T) :=
  have : HasFiniteBiproducts AddCommGrpCat.{u} := HasFiniteBiproducts.of_hasFiniteProducts
  ⟨fun {J} _ =>
    have : PreservesColimitsOfShape J
        (Discrete.functor fun _ : T => 𝟭 AddCommGrpCat.{u}).flip :=
      preservesColimitsOfShape_of_evaluation _ J fun _ =>
        inferInstanceAs (PreservesColimitsOfShape J (𝟭 AddCommGrpCat.{u}))
    preservesColimitsOfShape_of_natIso (Functor.isoWhiskerLeft
      (Discrete.functor fun _ : T => 𝟭 AddCommGrpCat.{u}).flip HasBiproductsOfShape.colimIsoLim)⟩

namespace ConnectionAlong

variable {p P} {S : Over (Spec (CommRingCat.of k))} {q : Z ⟶ S} (C : ConnectionAlong p q P)

/-- The sections on `A` of degree `j` of the de Rham complex. -/
abbrev deRhamSections (A : Z.left.Opens) (n : ℕ) (j : ℤ) : DModule X ⥤ AddCommGrpCat.{u} :=
  ((isQuasicoherentDModule X).ι ⋙ C.deRhamFunctor n ⋙ HomologicalComplex.eval _ _ j) ⋙
    sectionsAt A

include hF in
omit [P.IsQuasicoherent] in
/-- The de Rham complex of a D-module lives in the degrees from `-n` to `0`. -/
theorem isZero_deRhamFunctor_X (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (j : ℤ)
    (hj : j ∉ Finset.Icc (-(n : ℤ)) 0) : IsZero (((C.deRhamFunctor n).obj M).X j) := by
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
  by_cases hi : ∃ i, (ComplexShape.embeddingUpIntGE (-(n : ℤ))).f i = j
  · obtain ⟨i, hi⟩ := hi
    exact ((SheafOfModules.restrictScalars (pulledBackInclusion q.left)).map_isZero
      (isZero_relativeForms_of_lt F hF
        (by simp only [ComplexShape.embeddingUpIntGE_f] at hi; omega) _)).of_iso
      ((C.tensor M).deRhamComplexNat.extendXIso _ hi)
  · exact (C.tensor M).deRhamComplexNat.isZero_extend_X _ j fun i hi' => hi ⟨i, hi'⟩

/-- In degree `-n + i` the sections are those of the forms. -/
def deRhamSectionsIso (i : ℕ) (j : ℤ)
    (hj : (ComplexShape.embeddingUpIntGE (-(n : ℤ))).f i = j) :
    C.deRhamSections A n j ≅
      forgetQuasicoherent X ⋙ (relativeTensorQuasicoherent p P ⋙ affineSections A) ⋙
        powerFunctor (Set.powersetCard (Fin n) i) :=
  Functor.isoWhiskerRight (C.deRhamFunctorEvalIso n i j hj) (sectionsAt A) ≪≫
    Functor.isoWhiskerLeft (forgetQuasicoherent X) (formSectionsIso p P F hF i)

include hF hU hA h in
/-- The sections on an affine open over an affine one of a degree of the de Rham complex preserve
colimits. -/
theorem preservesColimits_deRhamSections (j : ℤ) :
    PreservesColimitsOfSize.{u, u} (C.deRhamSections A n j) := by
  by_cases hj : ∃ i, (ComplexShape.embeddingUpIntGE (-(n : ℤ))).f i = j
  · obtain ⟨i, hi⟩ := hj
    let := pulledModule p P h
    have := preservesColimits_qcModuleSections hU
    have : PreservesColimitsOfSize.{u, u} (forgetQuasicoherent X) := ⟨fun {J} _ =>
      have : PreservesColimitsOfShape J
          (forgetQuasicoherent X ⋙ (Scheme.Modules.qcProp X.left).ι) :=
        inferInstanceAs (PreservesColimitsOfShape J
          ((isQuasicoherentDModule X).ι ⋙ forgetAction X))
      preservesColimitsOfShape_of_reflects_of_preserves (forgetQuasicoherent X)
        (Scheme.Modules.qcProp X.left).ι⟩
    have : PreservesColimitsOfSize.{u, u} (sectionsTensor p P h) := inferInstance
    have := preservesColimits_of_natIso.{u, u} (tensorSectionsIso p P h hU hA)
    have := preservesColimits_powerFunctor.{u} (Set.powersetCard (Fin n) i)
    exact preservesColimits_of_natIso (C.deRhamSectionsIso F hF i j hi).symm
  · have hz (M : DModule X) : IsZero ((C.deRhamSections A n j).obj M) :=
      (sectionsAt A).map_isZero ((C.tensor M.obj).deRhamComplexNat.isZero_extend_X _ j
        fun i hi => hj ⟨i, hi⟩)
    exact ⟨fun {J} _ => ⟨fun {K} => ⟨fun {c} _ => ⟨
      { desc := fun s => (hz c.pt).to_ _
        fac := fun s j => (hz (K.obj j)).eq_of_src _ _
        uniq := fun s m _ => (hz c.pt).eq_of_src _ _ }⟩⟩⟩⟩

include hF hU hA h in
/-- The sections on an affine open over an affine one of a degree of the de Rham complex preserve
finite limits. -/
theorem preservesFiniteLimits_deRhamSections (hflat : Flat p.left) (hP : P.IsInvertible) (j : ℤ) :
    PreservesFiniteLimits (C.deRhamSections A n j) := by
  by_cases hj : ∃ i, (ComplexShape.embeddingUpIntGE (-(n : ℤ))).f i = j
  · obtain ⟨i, hi⟩ := hj
    let := pulledModule p P h
    have := flat_pulledModule p P h hflat hP hU hA
    have : Module.Flat Γ(X.left, U) (ModuleCat.of Γ(X.left, U) Γ(P, A)) := this
    have := preservesHomology_qcModuleSections hU
    have := Functor.preservesFiniteLimits_of_preservesHomology
      ((Scheme.Modules.qcProp X.left).ι ⋙ openModuleSections U)
    have : PreservesFiniteLimits (sectionsTensor p P h) := inferInstance
    have := preservesFiniteLimits_of_natIso (tensorSectionsIso p P h hU hA)
    have : PreservesFiniteLimits (powerFunctor.{u} (Set.powersetCard (Fin n) i)) := by
      have : PreservesFiniteLimits (Discrete.functor
          fun _ : Set.powersetCard (Fin n) i => 𝟭 AddCommGrpCat.{u}).flip :=
        preservesFiniteLimits_of_evaluation _ fun _ =>
          inferInstanceAs (PreservesFiniteLimits (𝟭 AddCommGrpCat.{u}))
      have : PreservesFiniteLimits
          (lim (J := Discrete (Set.powersetCard (Fin n) i)) (C := AddCommGrpCat.{u})) :=
        ⟨fun _ _ _ => inferInstance⟩
      exact comp_preservesFiniteLimits _ _
    exact preservesFiniteLimits_of_natIso (C.deRhamSectionsIso F hF i j hi).symm
  · have hz (M : DModule X) : IsZero ((C.deRhamSections A n j).obj M) :=
      (sectionsAt A).map_isZero ((C.tensor M.obj).deRhamComplexNat.isZero_extend_X _ j
        fun i hi => hj ⟨i, hi⟩)
    exact ⟨fun J _ _ => ⟨fun {K} => ⟨fun {c} _ => ⟨
      { lift := fun s => (hz c.pt).from_ _
        fac := fun s j => (hz (K.obj j)).eq_of_tgt _ _
        uniq := fun s m _ => (hz c.pt).eq_of_tgt _ _ }⟩⟩⟩⟩

end ConnectionAlong

end SatakeTheory.RankOne.ClassicalLanglands

end
