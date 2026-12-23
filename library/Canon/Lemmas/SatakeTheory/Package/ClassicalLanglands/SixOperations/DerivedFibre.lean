import Canon.Lemmas.Algebra.Homology.MapTotal
import Canon.Lemmas.ClassicalLanglands.DerivedExtendScalarsFlat
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.Derived
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.StalkColimits
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferTorStalk
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Products

/-!
# The stalks of a derived tensor product as a derived extension of scalars

Let `ρ : A → R_y` be a map from a commutative ring to the stalk of `R` at `y = f x` over which
projective modules are flat, and suppose that tensoring over `R_y` with the stalk at `x` of a
bimodule `T` is extension of scalars along `φ : A → B`. On the induced resolutions the stalks of
`T ⊗^L L` at `x` are then termwise extensions of scalars of flat modules, so they vanish only if
the derived extension of scalars along `φ` of the stalk of `L` at `y` does. For the transfer
bimodule of a map of smooth schemes this reads the derived fibre at a point off the derived
inverse image.

## Main results

* `ClassicalLanglands.stalkScalars`: the stalk as a module over `A`.
* `ClassicalLanglands.RelativeBimodule.isZero_derivedExtendScalars_stalk`.
* `ClassicalLanglands.RelativeBimodule.nonempty_extendScalars_iso_stalkTensor`: the hypothesis
  holds when the stalk of `T` is induced on the right from `B`.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite HomologicalComplex₂

universe w₁ w₂ w₃ w₄ u

section Totalisation

variable {C : Type*} [Category C] [Abelian C]

namespace SatakePackage

/-- A natural transformation from a functor of complexes to one placed in degree `0` gives one to
the termwise functor, which is a quasi-isomorphism on complexes bounded above. -/
private theorem exists_quasiIso_totalisation {B : Type*} [Category B] [Abelian B]
    [EnoughInjectives B] [∀ L : HomologicalComplex₂ B (ComplexShape.up ℤ) (ComplexShape.up ℤ),
      L.HasTotal (ComplexShape.up ℤ)]
    {Ψ : C ⥤ CochainComplex B ℤ} [Ψ.PreservesZeroMorphisms] {G : C ⥤ B} [G.PreservesZeroMorphisms]
    (hτ : ∃ τ : Ψ ⟶ G ⋙ HomologicalComplex.single B (ComplexShape.up ℤ) 0, ∀ M, QuasiIso (τ.app M))
    (K : CochainComplex C ℤ) {b : ℤ} (hK : ∀ p, b < p → IsZero (K.X p)) :
    ∃ π : (totalisation Ψ).obj K ⟶ (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K,
      QuasiIso π := by
  obtain ⟨τ, hτ⟩ := hτ
  have := quasiIso_totalisationMap_app τ K hK fun p => hτ (K.X p)
  exact ⟨(totalisationMap τ).app K ≫ (totalisationSingleIso G).hom.app K, inferInstance⟩

/-- The totalisation of a functor of complexes in degrees `≤ 0` keeps upper bounds. -/
private theorem isStrictlyLE_totalisation {B : Type*} [Category B] [Preadditive B]
    [∀ L : HomologicalComplex₂ B (ComplexShape.up ℤ) (ComplexShape.up ℤ),
      L.HasTotal (ComplexShape.up ℤ)]
    {Ψ : C ⥤ CochainComplex B ℤ} [Ψ.PreservesZeroMorphisms]
    (h : ∀ M q, 0 < q → IsZero ((Ψ.obj M).X q)) (K : CochainComplex C ℤ) {b : ℤ}
    (hK : ∀ p, b < p → IsZero (K.X p)) : ((totalisation Ψ).obj K).IsStrictlyLE b := by
  refine (CochainComplex.isStrictlyLE_iff _ _).2 fun n hn => ?_
  refine (IsZero.iff_id_eq_zero _).2 (total.hom_ext _ fun p q hpq => ?_)
  change p + q = n at hpq
  have : IsZero (((Ψ.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).X p |>.X q) := by
    rcases lt_or_ge b p with hp | hp
    · exact (HomologicalComplex.eval _ (ComplexShape.up ℤ) q).map_isZero (Ψ.map_isZero (hK p hp))
    · exact h _ _ (by omega)
  exact this.eq_of_src _ _

/-- Coproducts of flat modules are flat. -/
private theorem flat_pt_of_isColimit {A : Type u} [CommRing A] {ι : Type} {Z : ι → ModuleCat.{u} A}
    {c : Cofan Z} (hc : IsColimit c) (h : ∀ i, Module.Flat A (Z i)) : Module.Flat A c.pt := by
  classical
  have : Module.Flat A (ModuleCat.coproductCocone Z).pt :=
    inferInstanceAs (Module.Flat A (DirectSum ι fun i => Z i))
  exact Module.Flat.of_linearEquiv
    ((hc.coconePointUniqueUpToIso (ModuleCat.coproductCoconeIsColimit Z)).toLinearEquiv)

/-- The totalisation of a functor of complexes of flat modules has flat terms. -/
private theorem flat_totalisation {A : Type u} [CommRing A]
    {Ψ : C ⥤ CochainComplex (ModuleCat.{u} A) ℤ} [Ψ.PreservesZeroMorphisms]
    (h : ∀ M q, Module.Flat A ((Ψ.obj M).X q)) (K : CochainComplex C ℤ) (n : ℤ) :
    Module.Flat A (((totalisation Ψ).obj K).X n) :=
  flat_pt_of_isColimit ((HomologicalComplex₂.toGradedObject
    ((Ψ.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)).isColimitCofanMapObj _ n)
    fun i => h (K.X i.1.1) i.1.2

/-- If the totalisation of a functor of complexes is acyclic after an exact functor, so is that of
another one that agrees with it after exact functors. -/
private theorem acyclic_of_totalisation {B B' B'' D : Type*} [Category B] [Category B']
    [Category B''] [Category D] [Abelian B] [Abelian B'] [Abelian B''] [Abelian D]
    [∀ L : HomologicalComplex₂ B (ComplexShape.up ℤ) (ComplexShape.up ℤ),
      L.HasTotal (ComplexShape.up ℤ)]
    [∀ L : HomologicalComplex₂ B'' (ComplexShape.up ℤ) (ComplexShape.up ℤ),
      L.HasTotal (ComplexShape.up ℤ)]
    [∀ L : HomologicalComplex₂ D (ComplexShape.up ℤ) (ComplexShape.up ℤ),
      L.HasTotal (ComplexShape.up ℤ)]
    {Ψ : C ⥤ CochainComplex B ℤ} [Ψ.PreservesZeroMorphisms]
    {Θ : C ⥤ CochainComplex B'' ℤ} [Θ.PreservesZeroMorphisms]
    {E : B ⥤ B'} [E.Additive] [PreservesColimitsOfSize.{0, 0} E]
    {F : B' ⥤ D} [F.Additive] [PreservesColimitsOfSize.{0, 0} F] [F.PreservesHomology] [F.Faithful]
    {G : B'' ⥤ D} [G.Additive] [PreservesColimitsOfSize.{0, 0} G] [G.PreservesHomology]
    (e : Ψ ⋙ (E ⋙ F).mapHomologicalComplex (ComplexShape.up ℤ) ≅
      Θ ⋙ G.mapHomologicalComplex (ComplexShape.up ℤ))
    {J : CochainComplex C ℤ ⥤ CochainComplex B'' ℤ} (hJ : J = totalisation Θ)
    (K : CochainComplex C ℤ) (h : ∀ i, IsZero (G.obj ((J.obj K).homology i))) :
    ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj ((totalisation Ψ).obj K)).Acyclic := by
  subst hJ
  intro i
  let eQ : (F.mapHomologicalComplex _).obj ((E.mapHomologicalComplex _).obj
      ((totalisation Ψ).obj K)) ≅ (G.mapHomologicalComplex _).obj ((totalisation Θ).obj K) :=
    ((totalisationMapIso (E ⋙ F) Ψ).app K).symm ≪≫ (totalisationIso e).app K ≪≫
      (totalisationMapIso G Θ).app K
  have h₂ : ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((totalisation Θ).obj K)).ExactAt i := by
    rw [HomologicalComplex.exactAt_iff]
    exact (ShortComplex.exact_iff_isZero_homology _).2
      (IsZero.of_iso (h i) ((((totalisation Θ).obj K).sc i).mapHomologyIso G))
  have h₃ := h₂.of_iso eQ.symm
  rw [HomologicalComplex.exactAt_iff] at h₃ ⊢
  exact (ShortComplex.exact_map_iff_of_faithful _ F).1 h₃

end SatakePackage

end Totalisation

namespace SatakePackage.CategoryTheory

/-- An acyclic complex is zero in the derived category. -/
private theorem isZero_Q_obj_of_acyclic {C : Type*} [Category C] [Abelian C]
    [HasDerivedCategory.{w₁} C] {K : CochainComplex C ℤ} (hK : K.Acyclic) :
    IsZero (DerivedCategory.Q.obj K) := by
  have : (DerivedCategory.Q.obj K).IsLE (-1) :=
    (DerivedCategory.isLE_iff _ _).2 fun i _ =>
      ((hK i).isZero_homology).of_iso ((DerivedCategory.homologyFunctorFactors _ i).app K)
  have : (DerivedCategory.Q.obj K).IsGE 0 :=
    (DerivedCategory.isGE_iff _ _).2 fun i _ =>
      ((hK i).isZero_homology).of_iso ((DerivedCategory.homologyFunctorFactors _ i).app K)
  exact DerivedCategory.TStructure.t.isZero _ (-1) 0

/-- The derived extension of scalars of a complex of flat modules, bounded above, vanishes if the
termwise one is acyclic. -/
private theorem isZero_derivedExtendScalars_Q_obj {A B : CommRingCat.{u}} (φ : A ⟶ B)
    [HasDerivedCategory.{w₃} (ModuleCat.{u} A)] [HasDerivedCategory.{w₄} (ModuleCat.{u} B)]
    (P : CochainComplex (ModuleCat.{u} A) ℤ) {b : ℤ} (hb : P.IsStrictlyLE b)
    (hflat : ∀ n, Module.Flat A (P.X n))
    [(ModuleCat.extendScalars.{u} φ.hom).PreservesZeroMorphisms]
    (h : (((ModuleCat.extendScalars.{u} φ.hom).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj P).Acyclic) :
    IsZero ((ModuleCat.derivedExtendScalars φ).obj (DerivedCategory.Q.obj P)) := by
  let adj := ModuleCat.extendRestrictScalarsAdj.{u, u, u} φ.hom
  have : (ModuleCat.extendScalars.{u} φ.hom).Additive := adj.left_adjoint_additive
  let Q' := ((ModuleCat.extendScalars.{u} φ.hom).mapHomologicalComplex (ComplexShape.up ℤ)).obj P
  let ψ := adj.untransposeComplexHom (𝟙 Q')
  have : QuasiIso (adj.transposeComplexHom ψ) := by
    have h : adj.transposeComplexHom ψ = 𝟙 Q' := by
      ext n : 1
      exact Equiv.symm_apply_apply _ _
    rw [h]
    infer_instance
  have := ModuleCat.isIso_homEquiv_symm_of_flat φ b hflat ψ
  exact (isZero_Q_obj_of_acyclic h).of_iso
    (asIso (((ModuleCat.derivedExtendScalarsAdj φ).homEquiv _ _).symm
      (DerivedCategory.Q.map ψ ≫
        (ModuleCat.restrictScalars.{u} φ.hom).mapDerivedCategoryFactors.inv.app Q')))

/-- The derived extension of scalars of an object resolved by flat modules vanishes if the termwise
one is acyclic after an exact functor. -/
private theorem isZero_derivedExtendScalars_of_totalisation {C D : Type*} [Category C] [Abelian C]
    [HasDerivedCategory.{w₁} C] [Category D] [Abelian D]
    [∀ L : HomologicalComplex₂ D (ComplexShape.up ℤ) (ComplexShape.up ℤ),
      L.HasTotal (ComplexShape.up ℤ)]
    {A B : CommRingCat.{u}} (φ : A ⟶ B) [HasDerivedCategory.{w₃} (ModuleCat.{u} A)]
    [HasDerivedCategory.{w₄} (ModuleCat.{u} B)]
    {G : C ⥤ ModuleCat.{u} A} [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    {Ψ : C ⥤ CochainComplex (ModuleCat.{u} A) ℤ} [Ψ.PreservesZeroMorphisms]
    (hτ : ∃ τ : Ψ ⟶ G ⋙ HomologicalComplex.single _ (ComplexShape.up ℤ) 0,
      ∀ M, QuasiIso (τ.app M))
    (h₀ : ∀ M q, 0 < q → IsZero ((Ψ.obj M).X q)) (hflat : ∀ M q, Module.Flat A ((Ψ.obj M).X q))
    {Θ : C ⥤ CochainComplex D ℤ} [Θ.PreservesZeroMorphisms] {H : D ⥤ AddCommGrpCat.{u}}
    [H.Additive] [PreservesColimitsOfSize.{0, 0} H] [H.PreservesHomology]
    (e : Ψ ⋙ (ModuleCat.extendScalars.{u} φ.hom ⋙
      forget₂ (ModuleCat.{u} B) AddCommGrpCat.{u}).mapHomologicalComplex (ComplexShape.up ℤ) ≅
        Θ ⋙ H.mapHomologicalComplex (ComplexShape.up ℤ))
    {J : CochainComplex C ℤ ⥤ CochainComplex D ℤ} (hJ : J = totalisation Θ)
    (L : DerivedCategory C) (b : ℤ) (hb : L.IsLE b)
    (hT : ∀ K : CochainComplex C ℤ, (DerivedCategory.Q.obj K ≅ L) →
      ∀ i, IsZero (H.obj ((J.obj K).homology i))) :
    IsZero ((ModuleCat.derivedExtendScalars φ).obj (G.mapDerivedCategory.obj L)) := by
  obtain ⟨K, hK, ⟨eK⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isLE L b
  have hK' : ∀ p, b < p → IsZero (K.X p) := fun p hp => K.isZero_of_isStrictlyLE b p hp
  obtain ⟨π, hπ⟩ := exists_quasiIso_totalisation hτ K hK'
  have : (ModuleCat.extendScalars.{u} φ.hom).IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj.{u, u, u} φ.hom).isLeftAdjoint
  have : (ModuleCat.extendScalars.{u} φ.hom).Additive :=
    (ModuleCat.extendRestrictScalarsAdj.{u, u, u} φ.hom).left_adjoint_additive
  refine (isZero_derivedExtendScalars_Q_obj φ ((totalisation Ψ).obj K)
    (isStrictlyLE_totalisation h₀ K hK') (flat_totalisation hflat K)
    (acyclic_of_totalisation e hJ K (hT K eK.symm))).of_iso
    ((ModuleCat.derivedExtendScalars φ).mapIso ?_)
  exact G.mapDerivedCategory.mapIso eK ≪≫ G.mapDerivedCategoryFactors.app K ≪≫
    (asIso (DerivedCategory.Q.map π)).symm

/-- A natural augmentation by quasi-isomorphisms, on the values of a functor that preserves
homology. -/
private theorem exists_augmentation {A₁ A₂ A₃ B : Type*} [Category A₁] [Category A₂] [Category A₃]
    [Category B] [Abelian A₂] [Abelian B] (F : A₁ ⥤ A₂) {G₁ : A₂ ⥤ A₃}
    {G₂ : A₃ ⥤ CochainComplex A₂ ℤ}
    (ε : G₁ ⋙ G₂ ⟶ HomologicalComplex.single A₂ (ComplexShape.up ℤ) 0)
    (hε : ∀ M, QuasiIso (ε.app M)) (N : A₂ ⥤ B) [N.Additive] [N.PreservesHomology] :
    ∃ τ : F ⋙ G₁ ⋙ G₂ ⋙ N.mapHomologicalComplex (ComplexShape.up ℤ) ⟶
      (F ⋙ N) ⋙ HomologicalComplex.single B (ComplexShape.up ℤ) 0, ∀ M, QuasiIso (τ.app M) := by
  refine ⟨Functor.whiskerLeft F (Functor.whiskerRight ε (N.mapHomologicalComplex _) ≫
    (HomologicalComplex.singleMapHomologicalComplex N (ComplexShape.up ℤ) 0).hom), fun M => ?_⟩
  have := hε (F.obj M)
  have : QuasiIso ((N.mapHomologicalComplex (ComplexShape.up ℤ)).map (ε.app (F.obj M))) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology _ N
  exact quasiIso_comp ((N.mapHomologicalComplex (ComplexShape.up ℤ)).map (ε.app (F.obj M)))
    ((HomologicalComplex.singleMapHomologicalComplex N (ComplexShape.up ℤ) 0).hom.app (F.obj M))

section Extend

variable {A₁ A₂ B : Type*} [Category A₁] [Category A₂] [Category B] [HasZeroMorphisms B]
  [HasZeroMorphisms A₂] [HasZeroObject A₂] (F : A₁ ⥤ A₂) (G : A₂ ⥤ ChainComplex A₂ ℕ)

private theorem isZero_extendFunctor_X (N : A₂ ⥤ B) [N.PreservesZeroMorphisms] (M : A₁) (q : ℤ)
    (hq : 0 < q) :
    IsZero (((F ⋙ G ⋙ ComplexShape.embeddingDownNat.extendFunctor A₂ ⋙
      N.mapHomologicalComplex (ComplexShape.up ℤ)).obj M).X q) :=
  N.map_isZero (HomologicalComplex.isZero_extend_X _ ComplexShape.embeddingDownNat q
    fun n hn => by change -(n : ℤ) = q at hn; omega)

private theorem flat_extendFunctor_X {A : Type u} [CommRing A] (N : A₂ ⥤ ModuleCat.{u} A)
    [N.PreservesZeroMorphisms] (h : ∀ M m, Module.Flat A (N.obj ((G.obj M).X m))) (M : A₁) (q : ℤ) :
    Module.Flat A (((F ⋙ G ⋙ ComplexShape.embeddingDownNat.extendFunctor A₂ ⋙
      N.mapHomologicalComplex (ComplexShape.up ℤ)).obj M).X q) := by
  rcases lt_or_ge 0 q with hq | hq
  · have := ModuleCat.subsingleton_of_isZero (isZero_extendFunctor_X F G N M q hq)
    infer_instance
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, q = -(m : ℤ) := ⟨(-q).toNat, by omega⟩
    have := h (F.obj M) m
    exact Module.Flat.of_linearEquiv (N.mapIso (HomologicalComplex.extendXIso _
      ComplexShape.embeddingDownNat (i := m) rfl)).toLinearEquiv

end Extend

/-- An isomorphism of two composite additive functors, applied termwise at the end of a chain of
functors. -/
private theorem nonempty_mapHomologicalComplex_iso {A₁ A₂ A₃ A₄ B B' C : Type*} [Category A₁]
    [Category A₂] [Category A₃] [Category A₄] [Category B] [Category B'] [Category C]
    {zA : HasZeroMorphisms A₄} {zB : HasZeroMorphisms B} {zB' : HasZeroMorphisms B'}
    {zC : HasZeroMorphisms C} {κ : Type*} {c : ComplexShape κ} {F₁ : A₁ ⥤ A₂} {F₂ : A₂ ⥤ A₃}
    {F₃ : A₃ ⥤ HomologicalComplex A₄ c} {M : A₄ ⥤ B} {N : B ⥤ C} {M' : A₄ ⥤ B'} {N' : B' ⥤ C}
    [M.PreservesZeroMorphisms] [N.PreservesZeroMorphisms] [M'.PreservesZeroMorphisms]
    [N'.PreservesZeroMorphisms] (e : M ⋙ N ≅ M' ⋙ N') :
    Nonempty ((F₁ ⋙ F₂ ⋙ F₃ ⋙ M.mapHomologicalComplex c) ⋙ N.mapHomologicalComplex c ≅
      (F₁ ⋙ F₂ ⋙ F₃ ⋙ M'.mapHomologicalComplex c) ⋙ N'.mapHomologicalComplex c) :=
  ⟨Functor.isoWhiskerLeft (F₁ ⋙ F₂ ⋙ F₃) (NatIso.mapHomologicalComplex e c)⟩

end SatakePackage.CategoryTheory

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

open ClassicalLanglands.DerivedTensor (ringStalk moduleStalk)

variable {Y : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} {y : Y}
  {A : CommRingCat.{u}} (ρ : A →+* ringStalk R.obj y)

/-- The stalk of a sheaf of modules as a module over a ring mapping to the stalk of the ring. -/
def stalkScalars : SheafOfModules.{u} R ⥤ ModuleCat.{u} A :=
  SheafOfModules.forget R ⋙ moduleStalk R.obj y ⋙ ModuleCat.restrictScalars ρ

instance : (stalkScalars ρ).Additive := by
  unfold stalkScalars
  infer_instance

instance : (stalkScalars ρ).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ fun S hS => by
    rw [← ShortComplex.exact_map_iff_of_faithful _
      (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u})]
    exact hS.map (SheafOfModules.stalkAb R y)

instance : PreservesFiniteLimits (stalkScalars ρ) :=
  (stalkScalars ρ).preservesFiniteLimits_of_preservesHomology

instance : PreservesFiniteColimits (stalkScalars ρ) :=
  (stalkScalars ρ).preservesFiniteColimits_of_preservesHomology

namespace RelativeBimodule

open _root_.ClassicalLanglands.RelativeBimodule

variable {k : Type u} [Field k] (α : constRing Y k ⟶ R.obj) {X : TopCat.{u}} {f : X ⟶ Y}
  {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} (T : RelativeBimodule f S.obj R.obj)

variable {B : CommRingCat.{u}} {x : X} {ρ : A →+* ringStalk R.obj (f x)} (φ : A ⟶ B)

omit [Field k] in
/-- If the stalk of `T` is induced on the right from `B`, tensoring with it over the stalk of `R`
is extension of scalars along `φ`. -/
theorem nonempty_extendScalars_iso_stalkTensor {n : ℕ}
    {Φ : DifferentialFrame A (ringStalk R.obj (f x)) n} {ι : B →+ T.RightStalk x}
    (hι : letI := Module.compHom B φ.hom; Φ.IsInducedRight ι) :
    Nonempty (ModuleCat.restrictScalars Φ.coeff ⋙ ModuleCat.extendScalars.{u} φ.hom ⋙
      forget₂ (ModuleCat.{u} B) AddCommGrpCat.{u} ≅ T.stalkTensor x) := by
  let := Module.compHom B φ.hom
  refine ⟨(NatIso.ofComponents (fun N : ModuleCat.{u} (ringStalk R.obj (f x)) =>
    AddEquiv.toAddCommGrpIso (letI := Module.compHom (↑N : Type u) Φ.coeff
      hι.tensorEquiv (N := (↑N : Type u)) fun _ _ => rfl))
    fun {N N'} g => ?_).symm⟩
  let := Module.compHom (↑N : Type u) Φ.coeff
  let := Module.compHom (↑N' : Type u) Φ.coeff
  refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z => ?_)
  exact (congrArg (hι.tensorEquiv (N := N') fun _ _ => rfl)
    (DFunLike.congr_fun (T.stalkTensor_map_eq g) z)).trans
    (hι.tensorEquiv_map (fun _ _ => rfl) (fun _ _ => rfl) g.hom
      ((ModuleCat.restrictScalars Φ.coeff).map g).hom (fun _ => rfl) z)

variable [HasDerivedCategory.{w₁} (SheafOfModules.{u} R)]
  [HasDerivedCategory.{w₂} (SheafOfModules.{u} S)]
  [HasDerivedCategory.{w₃} (ModuleCat.{u} A)] [HasDerivedCategory.{w₄} (ModuleCat.{u} B)]

/-- **The derived fibre from the derived tensor product.** If the stalks at `x` of the cohomology
of `T ⊗^L L` vanish, for `L` bounded above, so does the derived extension of scalars along `φ` of
the stalk of `L` at `f x`. -/
theorem isZero_derivedExtendScalars_stalk
    (e : ModuleCat.restrictScalars ρ ⋙ ModuleCat.extendScalars.{u} φ.hom ⋙
      forget₂ (ModuleCat.{u} B) AddCommGrpCat.{u} ≅ T.stalkTensor x)
    (hρ : ∀ N : ModuleCat.{u} (ringStalk R.obj (f x)), Projective N →
      Module.Flat A ((ModuleCat.restrictScalars ρ).obj N))
    (L : DerivedCategory (SheafOfModules.{u} R)) (b : ℤ) (hb : L.IsLE b)
    (hT : ∀ i, IsZero ((SheafOfModules.stalkAb S x).obj
      ((DerivedCategory.homologyFunctor _ i).obj ((derivedTensor α T).obj L)))) :
    IsZero ((ModuleCat.derivedExtendScalars φ).obj
      ((stalkScalars ρ).mapDerivedCategory.obj L)) := by
  have hN : (moduleStalk R.obj (f x) ⋙ ModuleCat.restrictScalars ρ).PreservesHomology :=
    Functor.preservesHomology_of_map_exact _ fun C hC => by
      have := DerivedTensor.preservesHomology_moduleStalk (R := R.obj) (y := f x)
      rw [← ShortComplex.exact_map_iff_of_faithful _
        (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u})]
      exact (hC.map (moduleStalk R.obj (f x))).map
        (forget₂ (ModuleCat.{u} (ringStalk R.obj (f x))) AddCommGrpCat.{u})
  have := SheafOfModules.preservesColimitsOfSize_stalkAb (R := S) x
  have : PreservesColimitsOfSize.{0, 0} (SheafOfModules.stalkAb S x) :=
    preservesColimitsOfSize_shrink.{0, u, 0, u} _
  obtain ⟨e'⟩ := CategoryTheory.nonempty_mapHomologicalComplex_iso (F₁ := SheafOfModules.forget R)
    (F₂ := (inducedResolution α).chainComplexFunctor)
    (F₃ := ComplexShape.embeddingDownNat.extendFunctor _)
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (moduleStalk R.obj (f x)) e ≪≫
      (T.sheafTensorStalkIso x).symm)
  exact CategoryTheory.isZero_derivedExtendScalars_of_totalisation φ (G := stalkScalars ρ)
    (CategoryTheory.exists_augmentation (SheafOfModules.forget R)
        (inducedResolution α).extendAugmentation
      (inducedResolution α).quasiIso_extendAugmentation_app
      (moduleStalk R.obj (f x) ⋙ ModuleCat.restrictScalars ρ))
    (CategoryTheory.isZero_extendFunctor_X _ _ _)
    (CategoryTheory.flat_extendFunctor_X _ _ _ fun M m => hρ _
      (DerivedTensor.projective_moduleStalk_resolution α M (y := f x) m))
    e' (J := tensorComplex α T) rfl L b hb fun K eK i =>
      (hT i).of_iso ((SheafOfModules.stalkAb S x).mapIso
        (((DerivedCategory.homologyFunctorFactors _ i).app _).symm ≪≫
          (DerivedCategory.homologyFunctor _ i).mapIso
            (((derivedTensorFactors α T).app K).symm ≪≫ (derivedTensor α T).mapIso eK)))

end RelativeBimodule

end SatakePackage.ClassicalLanglands
