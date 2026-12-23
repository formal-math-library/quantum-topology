import Canon.AlgebraicGeometry.DeRham.Comparison
import Canon.AlgebraicGeometry.DeRham.Comparison.Sanity
import Mathlib.Algebra.Homology.Double
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree

universe u

open CategoryTheory Opposite Limits AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

namespace NT.Witnesses.AlgebraicGeometry.DeRham.Comparison

variable (E : Type u) [Field E]

/-- The affine line `𝔸¹_E = Spec E[x]`. -/
abbrev lineScheme : Scheme.{u} := Spec (.of (Polynomial E))

/-- The structure morphism `𝔸¹_E ⟶ Spec E`. -/
noncomputable abbrev lineStr : lineScheme E ⟶ Spec (.of E) :=
  Spec.map (CommRingCat.ofHom (algebraMap E (Polynomial E)))

/-- The restriction `E[x] ≅ Γ(𝔸¹, ⊤) → Γ(𝔸¹, U)`. -/
noncomputable abbrev lineRes (U : (lineScheme E).Opens) : Polynomial E →+* Γ(lineScheme E, U) :=
  ((ΓSpecIso (.of (Polynomial E))).inv ≫
    (lineScheme E).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom

/-- The coordinate `x` restricted to `U`. -/
noncomputable abbrev lineCoord (U : (lineScheme E).Opens) : Γ(lineScheme E, U) :=
  lineRes E U Polynomial.X

theorem lineRes_etale (U : (lineScheme E).affineOpens) : (lineRes E U.1).Etale := by
  have h1 : RingHom.Etale (ΓSpecIso (.of (Polynomial E))).inv.hom :=
    RingHom.Etale.of_bijective (ConcreteCategory.bijective_of_isIso _)
  have h2 := HasRingHomProperty.appLE @Etale (𝟙 (lineScheme E)) inferInstance
    ⟨⊤, isAffineOpen_top _⟩ U le_top
  simp only [Scheme.Hom.appLE, Scheme.Hom.id_app] at h2
  exact RingHom.Etale.stableUnderComposition _ _ h1 h2

theorem algebraMap_sectionsAlgebraOverSpec_line (U : (lineScheme E).Opens) :
    @algebraMap E Γ(lineScheme E, U) _ _ (sectionsAlgebraOverSpec (lineStr E) U) =
      (lineRes E U).comp (algebraMap E (Polynomial E)) := by
  change ((ΓSpecIso (.of E)).inv ≫ (lineStr E).appTop ≫ _).hom = _
  rw [← Category.assoc, ← ΓSpecIso_inv_naturality]
  rfl

theorem bijective_smul_D_lineCoord (U : (lineScheme E).affineOpens) :
    letI := sectionsAlgebraOverSpec (lineStr E) U.1
    Function.Bijective fun a : Γ(lineScheme E, U.1) =>
      a • KaehlerDifferential.D E Γ(lineScheme E, U.1) (lineCoord E U.1) := by
  let _ := sectionsAlgebraOverSpec (lineStr E) U.1
  let _ : Algebra (Polynomial E) Γ(lineScheme E, U.1) := (lineRes E U.1).toAlgebra
  have : IsScalarTower E (Polynomial E) Γ(lineScheme E, U.1) :=
    .of_algebraMap_eq' (algebraMap_sectionsAlgebraOverSpec_line E U.1)
  have := (lineRes_etale E U).toAlgebra
  have ibc := KaehlerDifferential.isBaseChange_of_formallyEtale E (Polynomial E)
    Γ(lineScheme E, U.1)
  let b : Module.Basis Unit (Polynomial E) Ω[Polynomial E⁄E] :=
    (Module.Basis.singleton Unit (Polynomial E)).map (KaehlerDifferential.polynomialEquiv E).symm
  let b' := ibc.basis b
  let e := b'.repr.trans (Finsupp.uniqueLinearEquiv _ _ ())
  convert e.symm.bijective using 1
  funext a
  simp only [e, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    Finsupp.uniqueLinearEquiv_symm_apply, Module.Basis.repr_symm_single]
  congr 1
  rw [IsBaseChange.basis_apply]
  simp [b, KaehlerDifferential.map_D]
  rfl

section Sheaf

variable {E} {X : Scheme.{u}} (s : X ⟶ Spec (.of E))

/-- The sections `Γ(X, U)` as an `E`-vector space through `s`. -/
def sectionsModule (U : X.Opens) : ModuleCat.{u} E :=
  letI := sectionsAlgebraOverSpec s U
  ModuleCat.of E Γ(X, U)

/-- Restriction `Γ(X, U) → Γ(X, V)` as an `E`-linear map. -/
def resLinear {U V : X.Opens} (h : V ≤ U) : sectionsModule s U ⟶ sectionsModule s V :=
  letI := sectionsAlgebraOverSpec s U
  letI := sectionsAlgebraOverSpec s V
  ModuleCat.ofHom
  { toFun := (X.presheaf.map (homOfLE h).op).hom
    map_add' := map_add _
    map_smul' := fun c a => by
      simp only [Algebra.smul_def, map_mul, RingHom.id_apply]
      rw [DeRhamComplex.restrict_algebraMap] }

/-- The structure sheaf `O_X` as a presheaf of `E`-vector spaces. -/
def structurePresheafE : X.Opensᵒᵖ ⥤ ModuleCat.{u} E where
  obj U := sectionsModule s U.unop
  map f := resLinear s f.unop.le
  map_id U := by
    refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    change (X.presheaf.map (𝟙 U)).hom a = a
    simp only [CategoryTheory.Functor.map_id]
    rfl
  map_comp f g := by
    refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    change (X.presheaf.map (f ≫ g)).hom a = (X.presheaf.map g).hom ((X.presheaf.map f).hom a)
    simp only [Functor.map_comp]
    rfl

theorem isSheaf_structurePresheafE :
    Presheaf.IsSheaf (Opens.grothendieckTopology X) (structurePresheafE s) := by
  rw [Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget (ModuleCat.{u} E))]
  have h := (Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget CommRingCat.{u})).1 X.sheaf.property
  exact h

/-- The structure sheaf `O_X` as a sheaf of `E`-vector spaces. -/
def structureSheafE : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} E) :=
  ⟨structurePresheafE s, isSheaf_structurePresheafE s⟩

end Sheaf

section Line

/-- On an affine open `U` of `𝔸¹`, `Γ(U) ≃ Ω_{Γ(U)/E}`, `a ↦ a dx`. -/
def lineDxEquiv (U : (lineScheme E).affineOpens) :
    letI := sectionsAlgebraOverSpec (lineStr E) U.1
    Γ(lineScheme E, U.1) ≃ₗ[Γ(lineScheme E, U.1)] Ω[Γ(lineScheme E, U.1)⁄E] :=
  letI := sectionsAlgebraOverSpec (lineStr E) U.1
  LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton _ _ (KaehlerDifferential.D E _ (lineCoord E U.1)))
    (bijective_smul_D_lineCoord E U)

theorem lineDxEquiv_apply (U : (lineScheme E).affineOpens) (a : Γ(lineScheme E, U.1)) :
    letI := sectionsAlgebraOverSpec (lineStr E) U.1
    lineDxEquiv E U a = a • KaehlerDifferential.D E _ (lineCoord E U.1) := rfl

/-- The derivative `d/dx` on `Γ(U)`, for `U` an affine open of `𝔸¹`: `dc = (d/dx c) dx`. -/
def lineD (U : (lineScheme E).affineOpens) (c : Γ(lineScheme E, U.1)) : Γ(lineScheme E, U.1) :=
  letI := sectionsAlgebraOverSpec (lineStr E) U.1
  (lineDxEquiv E U).symm (KaehlerDifferential.D E Γ(lineScheme E, U.1) c)

/-- `d/dx` on `Γ(U)` as an `E`-linear map. -/
def lineDeriv (U : (lineScheme E).affineOpens) :
    sectionsModule (lineStr E) U.1 ⟶ sectionsModule (lineStr E) U.1 :=
  letI := sectionsAlgebraOverSpec (lineStr E) U.1
  ModuleCat.ofHom
  { toFun := lineD E U
    map_add' := fun a b => by simp [lineD]
    map_smul' := fun c a => by
      change (lineDxEquiv E U).symm (KaehlerDifferential.D E Γ(lineScheme E, U.1)
          (c • (a : Γ(lineScheme E, U.1)))) =
        c • (lineDxEquiv E U).symm (KaehlerDifferential.D E Γ(lineScheme E, U.1) a)
      rw [Derivation.map_smul, ← algebraMap_smul Γ(lineScheme E, U.1) c, LinearEquiv.map_smul,
        algebraMap_smul] }

theorem lineDeriv_apply (U : (lineScheme E).affineOpens) (c : Γ(lineScheme E, U.1)) :
    (lineDeriv E U).hom c = lineD E U c := rfl

theorem lineD_spec (U : (lineScheme E).affineOpens) (c : Γ(lineScheme E, U.1)) :
    letI := sectionsAlgebraOverSpec (lineStr E) U.1
    lineD E U c • KaehlerDifferential.D E _ (lineCoord E U.1) =
      KaehlerDifferential.D E Γ(lineScheme E, U.1) c :=
  (lineDxEquiv E U).apply_symm_apply _

theorem lineCoord_res {U V : (lineScheme E).Opens} (h : V ≤ U) :
    ((lineScheme E).presheaf.map (homOfLE h).op).hom (lineCoord E U) = lineCoord E V := by
  simp only [lineCoord, lineRes]
  rw [← CommRingCat.comp_apply, Category.assoc, ← Functor.map_comp]
  rfl

theorem line_smul_D_res {U V : (lineScheme E).affineOpens} (h : V.1 ≤ U.1)
    (c a b : Γ(lineScheme E, U.1))
    (hc : letI := sectionsAlgebraOverSpec (lineStr E) U.1
      c • KaehlerDifferential.D E _ (lineCoord E U.1) = a • KaehlerDifferential.D E _ b) :
    letI := sectionsAlgebraOverSpec (lineStr E) V.1
    ((lineScheme E).presheaf.map (homOfLE h).op).hom c •
        KaehlerDifferential.D E _ (lineCoord E V.1) =
      ((lineScheme E).presheaf.map (homOfLE h).op).hom a •
        KaehlerDifferential.D E _ (((lineScheme E).presheaf.map (homOfLE h).op).hom b) := by
  let _ := sectionsAlgebraOverSpec (lineStr E) U.1
  let _ := sectionsAlgebraOverSpec (lineStr E) V.1
  let _ : Algebra Γ(lineScheme E, U.1) Γ(lineScheme E, V.1) :=
    ((lineScheme E).presheaf.map (homOfLE h).op).hom.toAlgebra
  have : IsScalarTower E Γ(lineScheme E, U.1) Γ(lineScheme E, V.1) := .of_algebraMap_eq fun c =>
    (DeRhamComplex.restrict_algebraMap (lineStr E) h c).symm
  have key := congr(KaehlerDifferential.map E E Γ(lineScheme E, U.1) Γ(lineScheme E, V.1) $hc)
  rw [LinearMap.map_smul, LinearMap.map_smul, KaehlerDifferential.map_D,
    KaehlerDifferential.map_D, ← algebraMap_smul Γ(lineScheme E, V.1) c,
    ← algebraMap_smul Γ(lineScheme E, V.1) a] at key
  rw [← lineCoord_res E h]
  exact key

theorem lineDeriv_res {U V : (lineScheme E).affineOpens} (h : V.1 ≤ U.1)
    (c : Γ(lineScheme E, U.1)) :
    ((lineScheme E).presheaf.map (homOfLE h).op).hom (lineD E U c) =
      lineD E V (((lineScheme E).presheaf.map (homOfLE h).op).hom c) := by
  let _ := sectionsAlgebraOverSpec (lineStr E) V.1
  apply (lineDxEquiv E V).injective
  rw [lineDxEquiv_apply, lineDxEquiv_apply, lineD_spec]
  have := line_smul_D_res E h (lineD E U c) 1 c (by
    let _ := sectionsAlgebraOverSpec (lineStr E) U.1
    rw [one_smul, lineD_spec])
  rw [this, map_one, one_smul]

/-- The affine opens of `𝔸¹`, as a family of opens. -/
abbrev lineAffine : (lineScheme E).affineOpens → (lineScheme E).Opens := fun U => U.1

theorem isBasis_lineAffine : TopologicalSpace.Opens.IsBasis (Set.range (lineAffine E)) := by
  rw [Subtype.range_coe]
  exact (lineScheme E).isBasis_affineOpens

/-- `d/dx` on the basis of affine opens of `𝔸¹`. -/
def lineDerivBasis :
    (inducedFunctor (lineAffine E)).op ⋙ structurePresheafE (lineStr E) ⟶
      (inducedFunctor (lineAffine E)).op ⋙ (structureSheafE (lineStr E)).obj where
  app i := lineDeriv E i.unop
  naturality i j f := by
    refine ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
    exact (lineDeriv_res E f.unop.hom.le c).symm

/-- `d/dx : O_{𝔸¹} → O_{𝔸¹}` as a morphism of sheaves of `E`-vector spaces. -/
def lineDerivSheaf : structureSheafE (lineStr E) ⟶ structureSheafE (lineStr E) :=
  Sheaf.homEquiv.symm (TopCat.Sheaf.restrictHomEquivHom (structurePresheafE (lineStr E))
    (structureSheafE (lineStr E)) (isBasis_lineAffine E) (lineDerivBasis E))

theorem lineDerivSheaf_app (U : (lineScheme E).affineOpens) :
    (lineDerivSheaf E).hom.app (op U.1) = lineDeriv E U :=
  TopCat.Sheaf.extend_hom_app _ _ (isBasis_lineAffine E) (lineDerivBasis E) U

end Line

section Complex

theorem rel_zero_one : (ComplexShape.up ℤ).Rel 0 1 := rfl

/-- The de Rham complex `O → O`, `c ↦ dc/dx` (`Ω¹ ≅ O` through `dx`), in degrees `0` and `1`. -/
def lineComplex :
    CochainComplex (Sheaf (Opens.grothendieckTopology (lineScheme E)) (ModuleCat.{u} E)) ℤ :=
  HomologicalComplex.double (lineDerivSheaf E) (rel_zero_one)

/-- The degree-`0` sections of `lineComplex E` are `Γ(U)`. -/
def lineX0 (U : (lineScheme E).Opens) :
    ((lineComplex E).X ((0 : ℕ) : ℤ)).obj.obj (op U) ≅ sectionsModule (lineStr E) U :=
  ((sheafToPresheaf _ _).mapIso
    (HomologicalComplex.doubleXIso₀ (lineDerivSheaf E) rel_zero_one)).app (op U)

/-- The degree-`1` sections of `lineComplex E` are `Γ(U)` (standing for `Γ(U) dx`). -/
def lineX1 (U : (lineScheme E).Opens) :
    ((lineComplex E).X ((1 : ℕ) : ℤ)).obj.obj (op U) ≅ sectionsModule (lineStr E) U :=
  ((sheafToPresheaf _ _).mapIso
    (HomologicalComplex.doubleXIso₁ (lineDerivSheaf E) rel_zero_one (by decide))).app (op U)

theorem lineX0_res {U V : (lineScheme E).Opens} (h : V ≤ U)
    (y : ((lineComplex E).X ((0 : ℕ) : ℤ)).obj.obj (op U)) :
    (lineX0 E V).hom ((((lineComplex E).X ((0 : ℕ) : ℤ)).obj.map (homOfLE h).op).hom y) =
      ((lineScheme E).presheaf.map (homOfLE h).op).hom ((lineX0 E U).hom y) :=
  congr(ModuleCat.Hom.hom $((HomologicalComplex.doubleXIso₀ (lineDerivSheaf E)
    rel_zero_one).hom.hom.naturality (homOfLE h).op) y)

theorem lineX1_res {U V : (lineScheme E).Opens} (h : V ≤ U)
    (y : ((lineComplex E).X ((1 : ℕ) : ℤ)).obj.obj (op U)) :
    (lineX1 E V).hom ((((lineComplex E).X ((1 : ℕ) : ℤ)).obj.map (homOfLE h).op).hom y) =
      ((lineScheme E).presheaf.map (homOfLE h).op).hom ((lineX1 E U).hom y) :=
  congr(ModuleCat.Hom.hom $((HomologicalComplex.doubleXIso₁ (lineDerivSheaf E)
    rel_zero_one (by decide)).hom.hom.naturality (homOfLE h).op) y)

theorem lineX1_hom_inv (U : (lineScheme E).Opens) (z : Γ(lineScheme E, U)) :
    ((lineX1 E U).hom ((lineX1 E U).inv z) : Γ(lineScheme E, U)) = z :=
  Iso.inv_hom_id_apply (lineX1 E U) z

theorem lineX0_hom_inv (U : (lineScheme E).Opens) (z : Γ(lineScheme E, U)) :
    ((lineX0 E U).hom ((lineX0 E U).inv z) : Γ(lineScheme E, U)) = z :=
  Iso.inv_hom_id_apply (lineX0 E U) z

theorem lineX1_d (U : (lineScheme E).affineOpens)
    (y : ((lineComplex E).X ((0 : ℕ) : ℤ)).obj.obj (op U.1)) :
    (lineX1 E U.1).hom ((((lineComplex E).d ((0 : ℕ) : ℤ) ((1 : ℕ) : ℤ)).hom.app (op U.1)).hom y) =
      lineD E U ((lineX0 E U.1).hom y) := by
  have hd := HomologicalComplex.double_d (lineDerivSheaf E) rel_zero_one (by decide)
  change (lineX1 E U.1).hom
    ((((HomologicalComplex.double (lineDerivSheaf E) rel_zero_one).d 0 1).hom.app (op U.1)).hom
      y) = _
  rw [hd]
  change (lineX1 E U.1).hom ((lineX1 E U.1).inv
    ((((lineDerivSheaf E).hom.app (op U.1))).hom ((lineX0 E U.1).hom y))) = _
  refine (lineX1_hom_inv E U.1 _).trans ?_
  exact congr(ModuleCat.Hom.hom $(lineDerivSheaf_app E U) ((lineX0 E U.1).hom y))

end Complex

section Model

/-- The exterior powers `⋀^{p+2}` of a module generated by one element vanish. -/
theorem subsingleton_exteriorPower_of_cyclic {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (m : M) (hm : ∀ y : M, ∃ a : R, y = a • m) (p : ℕ) :
    Subsingleton (⋀[R]^(p + 2) M) := by
  have h2 : (⊤ : Submodule R (⋀[R]^(p + 2) M)) ≤ ⊥ := by
    rw [← exteriorPower.ιMulti_span, Submodule.span_le]
    rintro _ ⟨f, rfl⟩
    choose g hg using fun i => hm (f i)
    have hf : f = fun i => g i • m := funext hg
    rw [hf, (exteriorPower.ιMulti R (p + 2)).map_smul_univ g (fun _ => m),
      (exteriorPower.ιMulti R (p + 2)).map_eq_zero_of_eq (fun _ => m) (i := 0) (j := 1) rfl
        (by simp), smul_zero]
    exact Submodule.zero_mem _
  exact ⟨fun a b => by
    rw [(Submodule.mem_bot R).1 (h2 (Submodule.mem_top (x := a))),
      (Submodule.mem_bot R).1 (h2 (Submodule.mem_top (x := b)))]⟩

theorem subsingleton_line_exteriorPower (U : (lineScheme E).affineOpens) (p : ℕ) :
    letI := sectionsAlgebraOverSpec (lineStr E) U.1
    Subsingleton (⋀[Γ(lineScheme E, U.1)]^(p + 2) Ω[Γ(lineScheme E, U.1)⁄E]) := by
  let _ := sectionsAlgebraOverSpec (lineStr E) U.1
  exact subsingleton_exteriorPower_of_cyclic (KaehlerDifferential.D E _ (lineCoord E U.1))
    (fun y => ⟨(lineDxEquiv E U).symm y, ((lineDxEquiv E U).apply_symm_apply y).symm⟩) p

theorem subsingleton_lineComplex_X (U : (lineScheme E).Opens) (p : ℕ) :
    Subsingleton (((lineComplex E).X ((p + 2 : ℕ) : ℤ)).obj.obj (op U)) :=
  DeRhamComplex.subsingleton_sections_of_isZero (E := E) (X := lineScheme E)
    (F := (lineComplex E).X ((p + 2 : ℕ) : ℤ))
    (HomologicalComplex.isZero_double_X (lineDerivSheaf E) rel_zero_one _ (by omega) (by omega)) U

/-- The identification of the sections of `lineComplex E` over an affine open with
`⋀^p_{Γ(U)} Ω_{Γ(U)/E}`: `c ↦ c` in degree `0`, `c ↦ c dx` in degree `1`. -/
def lineSectionsEquiv (U : (lineScheme E).affineOpens) : (p : ℕ) →
    letI := sectionsAlgebraOverSpec (lineStr E) U.1
    ((lineComplex E).X (p : ℤ)).obj.obj (op U.1) ≃+
      ⋀[Γ(lineScheme E, U.1)]^p Ω[Γ(lineScheme E, U.1)⁄E]
  | 0 =>
    letI := sectionsAlgebraOverSpec (lineStr E) U.1
    (lineX0 E U.1).toLinearEquiv.toAddEquiv.trans
      (exteriorPower.zeroEquiv Γ(lineScheme E, U.1) Ω[Γ(lineScheme E, U.1)⁄E]).symm.toAddEquiv
  | 1 =>
    letI := sectionsAlgebraOverSpec (lineStr E) U.1
    (lineX1 E U.1).toLinearEquiv.toAddEquiv.trans ((lineDxEquiv E U).trans
      (exteriorPower.oneEquiv Γ(lineScheme E, U.1) Ω[Γ(lineScheme E, U.1)⁄E]).symm).toAddEquiv
  | p + 2 =>
    letI := sectionsAlgebraOverSpec (lineStr E) U.1
    haveI := subsingleton_line_exteriorPower E U p
    haveI := subsingleton_lineComplex_X E U.1 p
    DeRhamComplex.addEquivOfSubsingleton _ _

theorem lineSE0_apply (U : (lineScheme E).affineOpens)
    (y : ((lineComplex E).X ((0 : ℕ) : ℤ)).obj.obj (op U.1)) :
    letI := sectionsAlgebraOverSpec (lineStr E) U.1
    exteriorPower.zeroEquiv Γ(lineScheme E, U.1) Ω[Γ(lineScheme E, U.1)⁄E]
      (lineSectionsEquiv E U 0 y) =
      ((lineX0 E U.1).hom y : Γ(lineScheme E, U.1)) := by
  let _ := sectionsAlgebraOverSpec (lineStr E) U.1
  exact (exteriorPower.zeroEquiv _ _).apply_symm_apply _

theorem lineSE0_symm_apply (U : (lineScheme E).affineOpens)
    (w : letI := sectionsAlgebraOverSpec (lineStr E) U.1
      ⋀[Γ(lineScheme E, U.1)]^0 Ω[Γ(lineScheme E, U.1)⁄E]) :
    letI := sectionsAlgebraOverSpec (lineStr E) U.1
    (lineSectionsEquiv E U 0).symm w =
      (lineX0 E U.1).inv
        (exteriorPower.zeroEquiv Γ(lineScheme E, U.1) Ω[Γ(lineScheme E, U.1)⁄E] w) :=
  rfl

theorem lineSE1_apply (U : (lineScheme E).affineOpens)
    (y : ((lineComplex E).X ((1 : ℕ) : ℤ)).obj.obj (op U.1)) :
    letI := sectionsAlgebraOverSpec (lineStr E) U.1
    exteriorPower.oneEquiv Γ(lineScheme E, U.1) Ω[Γ(lineScheme E, U.1)⁄E]
      (lineSectionsEquiv E U 1 y) =
      lineDxEquiv E U ((lineX1 E U.1).hom y) := by
  let _ := sectionsAlgebraOverSpec (lineStr E) U.1
  exact (exteriorPower.oneEquiv _ _).apply_symm_apply _

theorem lineSE1_symm_apply (U : (lineScheme E).affineOpens)
    (w : letI := sectionsAlgebraOverSpec (lineStr E) U.1
      ⋀[Γ(lineScheme E, U.1)]^1 Ω[Γ(lineScheme E, U.1)⁄E]) :
    letI := sectionsAlgebraOverSpec (lineStr E) U.1
    (lineSectionsEquiv E U 1).symm w =
      (lineX1 E U.1).inv ((lineDxEquiv E U).symm
        (exteriorPower.oneEquiv Γ(lineScheme E, U.1) Ω[Γ(lineScheme E, U.1)⁄E] w)) :=
  rfl

theorem lineSectionsEquiv_smul (U : (lineScheme E).affineOpens) (p : ℕ) (c : E)
    (x : ((lineComplex E).X (p : ℤ)).obj.obj (op U.1)) :
    letI := sectionsAlgebraOverSpec (lineStr E) U.1
    lineSectionsEquiv E U p (c • x) =
      algebraMap E Γ(lineScheme E, U.1) c • lineSectionsEquiv E U p x := by
  let _ := sectionsAlgebraOverSpec (lineStr E) U.1
  match p with
  | 0 =>
    apply (exteriorPower.zeroEquiv Γ(lineScheme E, U.1) Ω[Γ(lineScheme E, U.1)⁄E]).injective
    rw [LinearEquiv.map_smul, lineSE0_apply, lineSE0_apply, map_smul]
    exact Algebra.smul_def (A := Γ(lineScheme E, U.1)) c _
  | 1 =>
    apply (exteriorPower.oneEquiv Γ(lineScheme E, U.1) Ω[Γ(lineScheme E, U.1)⁄E]).injective
    rw [LinearEquiv.map_smul, lineSE1_apply, lineSE1_apply, map_smul]
    exact (congrArg (lineDxEquiv E U) (Algebra.smul_def (A := Γ(lineScheme E, U.1)) c _)).trans
      (LinearEquiv.map_smul _ _ _)
  | p + 2 =>
    have := subsingleton_line_exteriorPower E U p
    exact Subsingleton.elim _ _

theorem lineSectionsEquiv_restrict {U V : (lineScheme E).affineOpens} (h : V.1 ≤ U.1) (p : ℕ)
    (a : Γ(lineScheme E, U.1)) (b : Fin p → Γ(lineScheme E, U.1)) :
    letI := sectionsAlgebraOverSpec (lineStr E) U.1
    letI := sectionsAlgebraOverSpec (lineStr E) V.1
    lineSectionsEquiv E V p ((((lineComplex E).X (p : ℤ)).obj.map (homOfLE h).op).hom
      ((lineSectionsEquiv E U p).symm
        (a • exteriorPower.ιMulti _ p fun i ↦ KaehlerDifferential.D E _ (b i)))) =
      ((lineScheme E).presheaf.map (homOfLE h).op).hom a • exteriorPower.ιMulti _ p
        fun i ↦ KaehlerDifferential.D E _ (((lineScheme E).presheaf.map (homOfLE h).op).hom (b i))
    := by
  let _ := sectionsAlgebraOverSpec (lineStr E) U.1
  let _ := sectionsAlgebraOverSpec (lineStr E) V.1
  match p with
  | 0 =>
    apply (exteriorPower.zeroEquiv Γ(lineScheme E, V.1) Ω[Γ(lineScheme E, V.1)⁄E]).injective
    rw [lineSE0_apply, lineSE0_symm_apply, lineX0_res, lineX0_hom_inv, LinearEquiv.map_smul,
      LinearEquiv.map_smul, exteriorPower.zeroEquiv_ιMulti, exteriorPower.zeroEquiv_ιMulti,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  | 1 =>
    apply (exteriorPower.oneEquiv Γ(lineScheme E, V.1) Ω[Γ(lineScheme E, V.1)⁄E]).injective
    have hR : exteriorPower.oneEquiv Γ(lineScheme E, V.1) Ω[Γ(lineScheme E, V.1)⁄E]
        (((lineScheme E).presheaf.map (homOfLE h).op).hom a • exteriorPower.ιMulti _ 1
          fun i ↦ KaehlerDifferential.D E _ (((lineScheme E).presheaf.map (homOfLE h).op).hom
            (b i))) =
        ((lineScheme E).presheaf.map (homOfLE h).op).hom a •
          KaehlerDifferential.D E _ (((lineScheme E).presheaf.map (homOfLE h).op).hom (b 0)) := by
      rw [LinearEquiv.map_smul, exteriorPower.oneEquiv_ιMulti]
    refine Eq.trans ?_ hR.symm
    rw [lineSE1_apply, lineSE1_symm_apply]
    refine (congrArg (lineDxEquiv E V) ((lineX1_res E h _).trans
      (congrArg _ (lineX1_hom_inv E U.1 _)))).trans ?_
    refine line_smul_D_res E h _ a (b 0) ?_
    refine ((lineDxEquiv E U).apply_symm_apply _).trans ?_
    rw [LinearEquiv.map_smul, exteriorPower.oneEquiv_ιMulti]
  | p + 2 =>
    have := subsingleton_line_exteriorPower E V p
    exact Subsingleton.elim _ _

theorem lineSectionsEquiv_d (U : (lineScheme E).affineOpens) (p : ℕ) (a : Γ(lineScheme E, U.1))
    (b : Fin p → Γ(lineScheme E, U.1)) :
    letI := sectionsAlgebraOverSpec (lineStr E) U.1
    lineSectionsEquiv E U (p + 1)
      ((((lineComplex E).d (p : ℤ) ((p + 1 : ℕ) : ℤ)).hom.app (op U.1)).hom
        ((lineSectionsEquiv E U p).symm
          (a • exteriorPower.ιMulti _ p fun i ↦ KaehlerDifferential.D E _ (b i)))) =
      exteriorPower.ιMulti _ (p + 1)
        (Fin.cons (KaehlerDifferential.D E _ a) (fun i ↦ KaehlerDifferential.D E _ (b i)) :
          Fin (p + 1) → Ω[Γ(lineScheme E, U.1)⁄E]) := by
  let _ := sectionsAlgebraOverSpec (lineStr E) U.1
  match p with
  | 0 =>
    apply (exteriorPower.oneEquiv Γ(lineScheme E, U.1) Ω[Γ(lineScheme E, U.1)⁄E]).injective
    change exteriorPower.oneEquiv _ _ (lineSectionsEquiv E U 1
      ((((lineComplex E).d ((0 : ℕ) : ℤ) ((1 : ℕ) : ℤ)).hom.app (op U.1)).hom
        ((lineSectionsEquiv E U 0).symm
          (a • exteriorPower.ιMulti _ 0 fun i ↦ KaehlerDifferential.D E _ (b i))))) = _
    rw [lineSE1_apply, lineSE0_symm_apply, lineX1_d, lineX0_hom_inv, LinearEquiv.map_smul,
      exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one, lineDxEquiv_apply, lineD_spec,
      exteriorPower.oneEquiv_ιMulti]
    rfl
  | p + 1 =>
    have := subsingleton_line_exteriorPower E U p
    exact Subsingleton.elim _ _

/-- The algebraic de Rham complex of the affine line `𝔸¹_E = Spec E[x]` over `E`:
`O → Ω¹ ≅ O dx`, `c ↦ (dc/dx) dx`, in degrees `0` and `1` (`Ω^p = 0` for `p ≥ 2`). -/
def lineDeRham : DeRhamComplex (lineStr E) where
  complex := lineComplex E
  isZero_X_of_neg p hp :=
    HomologicalComplex.isZero_double_X _ _ _ (by omega) (by omega)
  sectionsEquiv U p := lineSectionsEquiv E U p
  sectionsEquiv_smul U p c x := lineSectionsEquiv_smul E U p c x
  sectionsEquiv_restrict U V h p a b := lineSectionsEquiv_restrict E h p a b
  sectionsEquiv_d U p a b := lineSectionsEquiv_d E U p a b

theorem lineD_coord (U : (lineScheme E).affineOpens) : lineD E U (lineCoord E U.1) = 1 := by
  let _ := sectionsAlgebraOverSpec (lineStr E) U.1
  exact (LinearEquiv.symm_apply_eq _).2 (by rw [lineDxEquiv_apply, one_smul])

/-- The differential `O → Ω¹` of `lineDeRham E` is nonzero (it sends `x` to `dx`): the model is
not concentrated in one degree, unlike the point. -/
theorem lineDeRham_d_ne_zero : (lineDeRham E).complex.d ((0 : ℕ) : ℤ) ((1 : ℕ) : ℤ) ≠ 0 := by
  intro h0
  let T : (lineScheme E).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  have key := lineX1_d E T ((lineX0 E T.1).inv (lineCoord E T.1))
  change (lineX1 E T.1).hom ((((lineComplex E).d ((0 : ℕ) : ℤ) ((1 : ℕ) : ℤ)).hom.app
    (op T.1)).hom _) = _ at key
  have h0' : (lineComplex E).d ((0 : ℕ) : ℤ) ((1 : ℕ) : ℤ) = 0 := h0
  rw [h0', lineX0_hom_inv, lineD_coord] at key
  have : Nontrivial Γ(lineScheme E, T.1) :=
    (ΓSpecIso (.of (Polynomial E))).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  simp only [ObjectProperty.zero_hom, NatTrans.app_zero, ModuleCat.hom_zero,
    LinearMap.zero_apply, map_zero] at key
  exact zero_ne_one (α := Γ(lineScheme E, T.1)) key

/-- The algebraic de Rham complex of the affine line `𝔸¹_ℚ = Spec ℚ[x]` over `ℚ`,
`O → Ω¹ = O dx`, `c ↦ (dc/dx) dx`, zero in degrees `≠ 0, 1` (Fontaine–Ouyang §5.2.6, p. 101,
the complex `Ω^•_{X/E}` for the smooth `ℚ`-variety `X = 𝔸¹`). -/
def lineRat : DeRhamComplex (lineStr ℚ) :=
  lineDeRham ℚ

end Model

end NT.Witnesses.AlgebraicGeometry.DeRham.Comparison

end
