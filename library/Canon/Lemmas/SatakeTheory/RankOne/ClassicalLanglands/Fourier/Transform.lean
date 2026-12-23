import Canon.Lemmas.Algebra.Homology.AlternatingCech.Complexes
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.DerivedPushforward
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.DeRhamExact
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.SixOperations.CechAcyclic
import Canon.Lemmas.SatakeTheory.RankOne.ComplexTransformations

/-!
# The transform of D-modules by Čech complexes

For a connection `C` along `p : Z ⟶ X` linear over `q : Z ⟶ S` and finitely many opens `V` of `Z`,
a complex of quasi-coherent `D_X`-modules goes to `q_*` of the alternating Čech complex of
`DR(p^* M ⊗ P)`. With a frame of vector fields on `X` the result consists of quasi-coherent
modules on `S`, so this is a functor to complexes of quasi-coherent modules.

## Main definitions

* `ClassicalLanglands.extendSystem`: the Čech diagrams of modules over a sheaf of rings.
* `ClassicalLanglands.ConnectionAlong.cechTransform`,
  `ClassicalLanglands.ConnectionAlong.cechTransformQc`: the transform.

## Main results

* `ClassicalLanglands.ConnectionAlong.isRestrictedQuasicoherent_totalDeRham_X`: the de Rham
  transform consists of quasi-coherent `O_Z`-modules.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe w v u

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace

namespace SatakeTheory.RankOne.CategoryTheory.ObjectProperty

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteProducts C]
  (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderFiniteProducts]

/-- A coproduct with all but finitely many summands zero has the properties that finite products
inherit. -/
theorem prop_sigma_of_finite {A : Type w} (f : A → C) [HasCoproduct f] (A₀ : Finset A)
    (h₀ : ∀ a ∉ A₀, IsZero (f a)) (h : ∀ a ∈ A₀, P (f a)) : P (∐ f) := by
  classical
  let g : A₀ → C := fun a ↦ f a.1
  have : HasBiproduct g := HasBiproduct.of_hasProduct g
  let hom : ∐ f ⟶ ⨁ g :=
    Sigma.desc fun a ↦ if ha : a ∈ A₀ then biproduct.ι g ⟨a, ha⟩ else 0
  let inv : ⨁ g ⟶ ∐ f := biproduct.desc fun a ↦ Sigma.ι f a.1
  let e : ∐ f ≅ ⨁ g :=
    { hom
      inv
      hom_inv_id := Sigma.hom_ext _ _ fun a ↦ by
        by_cases ha : a ∈ A₀
        · simp [hom, inv, ha]
        · exact (h₀ a ha).eq_of_src _ _
      inv_hom_id := biproduct.hom_ext' _ _ fun a ↦ by simp [hom, inv, a.2] }
  exact P.prop_of_iso (e ≪≫ biproduct.isoProduct g).symm (P.prop_product fun a ↦ h a.1 a.2)

end SatakeTheory.RankOne.CategoryTheory.ObjectProperty

open AlgebraicGeometry DerivedGeometry

namespace SatakeTheory.RankOne.ClassicalLanglands

open SatakeTheory.RankOne _root_.ClassicalLanglands

section Extension

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {ι : Type}
  (U : ι → Opens X)

/-- The Čech diagrams of modules, functorially: `s ↦ j_{s *} j_s^* M`. -/
abbrev extendSystem : SheafOfModules.{u} R ⥤ Finset ι ⥤ SheafOfModules.{u} R :=
  (cechFunctorSystem R U).flip

instance : (extendSystem (R := R) U).Additive where
  map_add := rfl

end Extension

variable {Z S : Scheme.{u}}

/-- The modules over the functions pulled back from `S` that underlie quasi-coherent
`O_Z`-modules. -/
def isRestrictedQuasicoherent (q : Z ⟶ S) :
    ObjectProperty (SheafOfModules.{u} (pulledBackSheaf q)) :=
  (Scheme.Modules.qcProp Z).map (SheafOfModules.restrictScalars.{u} (pulledBackInclusion q))

instance (q : Z ⟶ S) : (isRestrictedQuasicoherent q).IsClosedUnderIsomorphisms where
  of_iso e := fun ⟨M, hM, ⟨e'⟩⟩ ↦ ⟨M, hM, ⟨e' ≪≫ e⟩⟩

instance (q : Z ⟶ S) : (isRestrictedQuasicoherent q).IsClosedUnderFiniteProducts :=
  .of_isClosedUnderLimitsOfShape fun J _ ↦ ⟨fun N ⟨pres⟩ ↦ by
    choose M hM e using fun j : J ↦ pres.prop_diag_obj ⟨j⟩
    let G := SheafOfModules.restrictScalars.{u} (pulledBackInclusion q)
    have : PreservesFiniteBiproducts G := Functor.preservesFiniteBiproductsOfAdditive G
    refine ⟨∏ᶜ M, (Scheme.Modules.qcProp Z).prop_product hM, ⟨?_⟩⟩
    exact PreservesProduct.iso G M ≪≫ HasLimit.isoOfNatIso (Discrete.natIso fun j ↦ (e j.as).some)
      ≪≫
      (limit.isLimit pres.diag).conePointUniqueUpToIso pres.isLimit⟩

/-- Extension from an open commutes with restricting to the functions pulled back from `S`. -/
def extendRestrictIso (q : Z ⟶ S) (D : Z.Opens) (M : Z.Modules) :
    (extendFromOpen D (pulledBackSheaf q)).obj
        ((SheafOfModules.restrictScalars.{u} (pulledBackInclusion q)).obj M) ≅
      (SheafOfModules.restrictScalars.{u} (pulledBackInclusion q)).obj
        (Scheme.Modules.extendOpen D M) where
  hom := homOfApp (fun W ↦ (Scheme.Modules.extendEquiv D M W).symm.toAddMonoidHom)
    (fun {_ V} h _ ↦ (Scheme.Modules.extendEquiv D M V).injective
      ((AddEquiv.apply_symm_apply _ _).trans ((Scheme.Modules.extendEquiv_res h _).trans
        (congrArg (fun z ↦ M.res (inf_le_inf_left D h) z) (AddEquiv.apply_symm_apply _ _))).symm))
    (fun W r x ↦ (Scheme.Modules.extendEquiv D M W).injective
      ((AddEquiv.apply_symm_apply _ _).trans ((Scheme.Modules.extendEquiv_smul (M := M)
        (r.1 : Γ(Z, W)) ((Scheme.Modules.extendEquiv D M W).symm x)).trans
          (congrArg (fun z ↦ Z.presheaf.map (homOfLE (inf_le_right : D ⊓ W ≤ W)).op r.1 • z)
            (AddEquiv.apply_symm_apply _ _))).symm))
  inv := homOfApp (fun W ↦ (Scheme.Modules.extendEquiv D M W).toAddMonoidHom)
    (fun h x ↦ Scheme.Modules.extendEquiv_res h x)
    (fun W r x ↦ Scheme.Modules.extendEquiv_smul (M := M) (r.1 : Γ(Z, W)) x)
  hom_inv_id := SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun W ↦ ModuleCat.hom_ext <|
    LinearMap.ext fun x ↦ (Scheme.Modules.extendEquiv D M W.unop).apply_symm_apply x
  inv_hom_id := SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun W ↦ ModuleCat.hom_ext <|
    LinearMap.ext fun x ↦ (Scheme.Modules.extendEquiv D M W.unop).symm_apply_apply x

/-- The direct image does not depend on the functions by which one multiplies on `Z`. -/
theorem isQuasicoherent_relativePushforward_restrictScalars (q : Z ⟶ S) [QuasiCompact q]
    [QuasiSeparated q] (M : Z.Modules) [M.IsQuasicoherent] :
    ((relativePushforward q).obj
      ((SheafOfModules.restrictScalars.{u} (pulledBackInclusion q)).obj M)).IsQuasicoherent :=
  Scheme.Modules.isQuasicoherent_pushforward_obj q

/-- The direct image of the extension of a quasi-coherent module is quasi-coherent. -/
theorem isQuasicoherent_relativePushforward_extendFromOpen (q : Z ⟶ S) [QuasiCompact q]
    [QuasiSeparated q] (D : Z.Opens) [QuasiCompact D.ι]
    {N : SheafOfModules.{u} (pulledBackSheaf q)} (hN : isRestrictedQuasicoherent q N) :
    ((relativePushforward q).obj ((extendFromOpen D (pulledBackSheaf q)).obj N)).IsQuasicoherent :=
    by
  obtain ⟨M, hM, ⟨e⟩⟩ := hN
  have : M.IsQuasicoherent := hM
  have := Scheme.Modules.isQuasicoherent_extendOpen D M
  refine (Scheme.Modules.qcProp S).prop_of_iso ((relativePushforward q).mapIso
    ((extendRestrictIso q D M).symm ≪≫ (extendFromOpen D (pulledBackSheaf q)).mapIso e)) ?_
  exact isQuasicoherent_relativePushforward_restrictScalars q (Scheme.Modules.extendOpen D M)

/-- A module whose sections are finite families of sections of `N` is a power of `N`. -/
def piIsoOfSections {M N : Z.Modules} {ι : Type*} [Finite ι]
    (e : ∀ W : Z.Opens, Γ(M, W) ≃+ (ι → Γ(N, W)))
    (hres : ∀ {W V : Z.Opens} (h : V ≤ W) (x : Γ(M, W)) (s : ι),
      e V (M.res h x) s = N.res h (e W x s))
    (hsmul : ∀ {W : Z.Opens} (c : Γ(Z, W)) (x : Γ(M, W)) (s : ι), e W (c • x) s = c • e W x s) :
    M ≅ ∏ᶜ fun _ : ι ↦ N where
  hom := Pi.lift fun s ↦ Scheme.Modules.homOfSections
    (fun W ↦ (Pi.evalAddMonoidHom (fun _ : ι ↦ Γ(N, W)) s).comp (e W).toAddMonoidHom)
    (fun h x ↦ hres h x s) fun _ c x ↦ hsmul c x s
  inv := Scheme.Modules.homOfSections
    (fun W ↦ (e W).symm.toAddMonoidHom.comp
      (AddMonoidHom.mk' (fun x s ↦ (Pi.π (fun _ : ι ↦ N) s).app W x)
        fun x y ↦ funext fun s ↦ map_add ((Pi.π (fun _ : ι ↦ N) s).app W).hom x y))
    (fun {W V} h x ↦ (e V).injective (funext fun s ↦ by simp [hres, Scheme.Modules.res_app]))
    (fun W c x ↦ (e W).injective (funext fun s ↦ by simp [hsmul]))
  hom_inv_id := Scheme.Modules.hom_ext _ _ fun W ↦ by
    ext x
    refine (e W).injective (funext fun s ↦ (congrFun ((e W).apply_symm_apply _) s).trans ?_)
    exact ConcreteCategory.congr_hom (congr(($(Pi.lift_π (fun s ↦ Scheme.Modules.homOfSections
      (fun W ↦ (Pi.evalAddMonoidHom (fun _ : ι ↦ Γ(N, W)) s).comp (e W).toAddMonoidHom)
      (fun h x ↦ hres h x s) fun _ c x ↦ hsmul c x s) s)).app W)) x
  inv_hom_id := Pi.hom_ext _ _ fun s ↦ by
    rw [Category.assoc, Pi.lift_π, Category.id_comp]
    refine Scheme.Modules.hom_ext _ _ fun W ↦ ?_
    ext x
    exact congrFun ((e W).apply_symm_apply _) s

section Forms

variable {k : Type u} [CommRing k] {X Z : Over (Spec (CommRingCat.of k))} {n i : ℕ}
  (F : Fin n → vectorFields X ⊤)
  (hF : ∀ U : X.left.Opens, Function.Bijective fun a : Fin n → Γ(X.left, U) => ∑ j, a j •
    restrictVectorField (le_top : U ≤ ⊤) (F j)) (p : Z ⟶ X) (N : Z.left.Modules)

attribute [local instance] sectionsAlgebra

/-- Values on the frame are linear over the functions on `Z`. -/
theorem RelativeForm.frameValues_smul {V : Z.left.Opens} (c : Γ(Z.left, V))
    (η : RelativeForm p N i V) (s : Set.powersetCard (Fin n) i) :
    (c • η).frameValues F s = c • η.frameValues F s :=
  (RelativeForm.smul_eval c η (fullDomain p V) _).trans
    (congrArg (· • η.eval (fullDomain p V) (frameTuple F ⊤ s)) (by
      erw [Subsingleton.elim (homOfLE (fullDomain p V).le).op (𝟙 (op V)),
        Z.left.presheaf.map_id]
      rfl))

/-- In a frame, forms are families of values. -/
def relativeFormsPiIso :
    (relativeForms p i).obj N ≅ ∏ᶜ fun _ : Set.powersetCard (Fin n) i ↦ N :=
  piIsoOfSections (M := (relativeForms p i).obj N)
    (fun W ↦ (RelativeForm.frameEquiv F hF : RelativeForm p N i W ≃+ _))
    (fun h η s ↦ RelativeForm.frameValues_restrict F h η s)
    (fun c η s ↦ RelativeForm.frameValues_smul F p N c η s)

include hF in
/-- Forms with values in a quasi-coherent module are quasi-coherent. -/
theorem isQuasicoherent_relativeForms [N.IsQuasicoherent] :
    ((relativeForms p i).obj N).IsQuasicoherent :=
  (Scheme.Modules.qcProp Z.left).prop_of_iso (relativeFormsPiIso F hF p N).symm
    ((Scheme.Modules.qcProp Z.left).prop_product fun _ ↦ inferInstanceAs N.IsQuasicoherent)

end Forms

variable {k : Type u} [Field k] {X Z S : Over (Spec (CommRingCat.of k))} {p : Z ⟶ X}
  {q : Z ⟶ S} {P : Z.left.Modules}

namespace ConnectionAlong

variable (C : ConnectionAlong p q P) (n : ℕ) {κ : Type} [LinearOrder κ] [Fintype κ]
  (V : κ → Z.left.Opens)

/-- The transform `M ↦ q_* Tot Čech(DR(p^* M ⊗ P))`. -/
def cechTransform : CochainComplex (DModule X) ℤ ⥤ CochainComplex S.left.Modules ℤ :=
  C.totalDeRham n ⋙
    AlternatingCech.totalOn (extendSystem (R := pulledBackSheaf q.left) V)
      (AlternatingCech.isUpperFamily_nonemptyFamily κ) ⋙
    (relativePushforward q.left).mapHomologicalComplex (ComplexShape.up ℤ)

variable {n} (F : Fin n → vectorFields X ⊤)
  (hF : ∀ U : X.left.Opens, Function.Bijective fun a : Fin n → Γ(X.left, U) =>
    ∑ j, a j • restrictVectorField (le_top : U ≤ ⊤) (F j))

include hF in
/-- Each term of `DR(p^* M ⊗ P)` underlies a quasi-coherent `O_Z`-module. -/
theorem isRestrictedQuasicoherent_deRhamFunctor_X [P.IsQuasicoherent] (M : DModule X) (j : ℤ) :
    isRestrictedQuasicoherent q.left (((C.deRhamFunctor n).obj M.obj).X j) := by
  by_cases hj : ∃ i, (ComplexShape.embeddingUpIntGE (-(n : ℤ))).f i = j
  · obtain ⟨i, hi⟩ := hj
    let N := ((relativeTensorQuasicoherent p P).obj ((forgetQuasicoherent X).obj M)).obj
    have := isQuasicoherent_relativeForms (i := i) F hF p N
    exact ⟨_, this, ⟨((C.deRhamFunctorEvalIso n i j hi).app M).symm⟩⟩
  · exact (isRestrictedQuasicoherent q.left).prop_of_iso
      (((C.tensor M.obj).deRhamComplexNat.isZero_extend_X _ j fun i hi => hj ⟨i, hi⟩).iso
        (Functor.map_isZero (SheafOfModules.restrictScalars.{u} (pulledBackInclusion q.left))
          (isZero_zero Z.left.Modules))).symm
      ((Scheme.Modules.qcProp Z.left).prop_map_obj _
        ((Scheme.Modules.qcProp Z.left).prop_zero))

include hF in
/-- **The total de Rham complex consists of quasi-coherent `O_Z`-modules**: in each degree it is a
finite sum. -/
theorem isRestrictedQuasicoherent_totalDeRham_X [P.IsQuasicoherent]
    (K : CochainComplex (DModule X) ℤ) (m : ℤ) :
    isRestrictedQuasicoherent q.left (((C.totalDeRham n).obj K).X m) := by
  classical
  let π := ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
  let A₀ : Finset (π ⁻¹' {m}) := (Finset.range (n + 1)).image fun i : ℕ ↦
    ⟨(m + n - i, -(n : ℤ) + i), show m + n - i + (-(n : ℤ) + i) = m by omega⟩
  refine (isRestrictedQuasicoherent q.left).prop_sigma_of_finite _ A₀ (fun a ha ↦ ?_)
    fun a _ ↦ C.isRestrictedQuasicoherent_deRhamFunctor_X F hF _ _
  obtain ⟨⟨a, b⟩, hab⟩ := a
  change IsZero (((C.deRhamFunctor n).obj (K.X a).obj).X b)
  by_cases hb : ∃ i, (ComplexShape.embeddingUpIntGE (-(n : ℤ))).f i = b
  · obtain ⟨i, hi⟩ := hb
    refine ((SheafOfModules.restrictScalars (pulledBackInclusion q.left)).map_isZero
      (isZero_relativeForms_of_lt F hF ?_ _)).of_iso ((C.tensor _).deRhamComplexNat.extendXIso _ hi)
    by_contra hin
    refine ha (Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), Subtype.ext ?_⟩)
    simp only [ComplexShape.embeddingUpIntGE_f] at hi
    have hab' : a + b = m := hab
    exact Prod.ext (by simp only; omega) (by simp only; omega)
  · exact (C.tensor _).deRhamComplexNat.isZero_extend_X _ b fun i hi => hb ⟨i, hi⟩

variable [QuasiCompact q.left] [QuasiSeparated q.left]
  [∀ s : Finset κ, QuasiCompact (s.inf V).ι]

include hF in
/-- The transform consists of quasi-coherent modules on `S`. -/
theorem isQuasicoherent_cechTransform_X [P.IsQuasicoherent]
    (K : CochainComplex (DModule X) ℤ) (m : ℤ) :
    (((C.cechTransform n V).obj K).X m).IsQuasicoherent := by
  let L := (C.totalDeRham n).obj K
  refine (Scheme.Modules.qcProp S.left).prop_of_iso (PreservesProduct.iso
    (relativePushforward q.left) fun s : AlternatingCech.nonemptyFamily κ ↦
      (((AlternatingCech.system (extendSystem (R := pulledBackSheaf q.left) V)).obj L).obj
        s.1).X (m + 1 - (s.1.card : ℤ))).symm
    ((Scheme.Modules.qcProp S.left).prop_product fun s ↦ ?_)
  exact isQuasicoherent_relativePushforward_extendFromOpen q.left (s.1.inf V)
    (C.isRestrictedQuasicoherent_totalDeRham_X F hF K _)

/-- The transform to complexes of quasi-coherent modules. -/
def cechTransformQc [P.IsQuasicoherent] : CochainComplex (DModule X) ℤ ⥤
    CochainComplex (Scheme.Modules.qcProp S.left).FullSubcategory ℤ :=
  SatakeTheory.RankOne.liftTerms _ (C.cechTransform n V) (C.isQuasicoherent_cechTransform_X V F hF)

end ConnectionAlong

end SatakeTheory.RankOne.ClassicalLanglands
