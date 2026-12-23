import Canon.Lemmas.LanglandsSpectral.RK1.TensorMap.ElementsTransport
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.CurveClasses.SectionTransport
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.CurveClasses.TrivialisationRatio

/-!
# Ratios of trivialisations read on sections

The identity carries every section to itself and an automorphism over the identity of the trivial
point carries every section to its multiple by the unit of the automorphism.  So if two
trivialisations carry the unit section to a generator and to its multiple by a unit, that unit is
their ratio.

Original citation: Laumon, Moret-Bailly, Champs algébriques.
See more: Stacks Project, Lemma 95.16.1, case X = B, and Section 50.9.

## Main results

* `LanglandsSpectral.CurveClasses.transportSection_id`;
* `LanglandsSpectral.CurveClasses.trivialisationRatio_eq_of_transport`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry Opposite DerivedGeometry
open SatakeTheory.RankOne.LanglandsSpectral.RK1 (classifyingGm classifyingGmPoints gmBundle
  trivialPointGm fibreEndEquivGm classifyingGmVerticalEquiv verticalScalar)
open LanglandsSpectral.RK1 (comp_fibreInclusion_map)
open scoped CategoryTheory.Bicategory

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

open _root_.AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

/-- An automorphism of a trivialised module multiplies the global sections by its function. -/
theorem app_eq_trivialisationScalar_smul {Y : Scheme.{u}} {M : Y.Modules}
    (e : M ≅ SheafOfModules.unit Y.ringCatSheaf) (g : M ≅ M) (s : Γ(M, ⊤)) :
    g.hom.app ⊤ s = (trivialisationScalar e g : Γ(Y, ⊤)) • s := by
  have h₁ : ∀ t : Γ(M, ⊤), e.inv.app ⊤ (e.hom.app ⊤ t) = t := fun t =>
    congr(($(e.hom_inv_id)).app ⊤ t)
  refine (h₁ _).symm.trans (Eq.trans ?_ (h₁ _))
  refine congrArg (e.inv.app ⊤) ?_
  refine Eq.trans ?_ (e.hom.app_smul _ s).symm
  refine Eq.trans ?_ ((unit_app_eq_mul (e.inv ≫ g.hom ≫ e.hom) (e.hom.app ⊤ s)).trans
    (mul_comm (G := Γ(Y, ⊤)) _ _))
  exact congrArg (fun t => e.hom.app ⊤ (g.hom.app ⊤ t)) (h₁ s).symm

/-- A function is determined by its multiple of a generator. -/
theorem IsGenerator.eq_of_smul_eq {Y : Scheme.{u}} {M : Y.Modules} {U : Y.Opens} {e : Γ(M, U)}
    (he : IsGenerator M e) {r r' : Γ(Y, U)} (h : r • e = r' • e) : r = r' :=
  (he U le_rfl).1 ((congrArg (r • ·) (res_self e)).trans
    (h.trans (congrArg (r' • ·) (res_self e)).symm))

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

namespace SatakeTheory.RankOne.LanglandsSpectral.CurveClasses

open SatakeTheory.RankOne

/-- Carrying sections along an isomorphism of schemes and one of modules is injective. -/
theorem injective_carriedSection {X Y : Scheme.{u}} (g : X ⟶ Y) (hg : IsIso g) {L : Y.Modules}
    {L' : X.Modules} (u : (Scheme.Modules.pullback g).obj L ⟶ L') (hu : IsIso u) :
    Function.Injective (carriedSection g u) :=
  (ConcreteCategory.bijective_of_isIso (u.app ⊤)).1.comp
    (Scheme.Modules.bijective_pullbackSection_of_isOpenImmersion g L _
      (by rw [Scheme.Hom.image_top_eq_opensRange]; exact Scheme.Hom.opensRange_of_isIso _)).1

/-- A function on the spectrum of the algebra of a point. -/
abbrev pointFunction {k : CommRingCat.{u}} (y : (classifyingGm k).obj) (r : y.base) :
    Γ(((algSpec k).obj (op y.base)).left, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of y.base)).inv r

variable {k : CommRingCat.{u}}

/-- A morphism over an isomorphism of algebras carries sections injectively. -/
theorem injective_transportSection {a b : (classifyingGm k).obj} (φ : a ⟶ b)
    (hφ : IsIso (specMap φ.base)) : Function.Injective (transportSection φ) :=
  injective_carriedSection (specMap φ.base) hφ φ.fiber.iso.hom.hom
    ((ObjectProperty.ι _).mapIso φ.fiber.iso).isIso_hom

/-- The map of spectra of an identity is an isomorphism. -/
theorem isIso_specMap_id (R : CommAlgCat.{u} k) : IsIso (specMap (𝟙 R)) :=
  ((Over.forget (Spec k)).mapIso ((algSpec k).mapIso (Iso.refl R).op)).isIso_hom

/-- **The identity carries a section to itself.** -/
theorem transportSection_id (a : (classifyingGm k).obj) (s : Γ((gmBundle a).1, ⊤)) :
    transportSection (𝟙 a) s = s :=
  injective_transportSection (𝟙 a) (isIso_specMap_id a.base)
    ((transportSection_comp (𝟙 a) (𝟙 a) s).symm.trans
      (congrArg (fun φ => transportSection φ s) (Category.id_comp (𝟙 a))))

/-- A morphism in the fibre as the identity followed by it. -/
theorem fibreInclusion_map_eq {C : Type*} [Category C] {G : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1}}
    (a : Pseudofunctor.Grothendieck G) {N' : G.obj ⟨a.base⟩} (φ : a.fiber ⟶ N') :
    (Pseudofunctor.Grothendieck.fibreInclusion G a.base).map φ =
      (⟨(𝟙 a : a ⟶ a).base, (𝟙 a : a ⟶ a).fiber ≫ φ⟩ :
        a ⟶ (Pseudofunctor.Grothendieck.fibreInclusion G a.base).obj N') :=
  (Category.id_comp _).symm.trans (comp_fibreInclusion_map (𝟙 a) φ)

/-- A morphism followed by one in the fibre, on sections. -/
theorem transportSection_mk {a b : Pseudofunctor.Grothendieck (classifyingGmPoints k)} (ψ : a ⟶ b)
    {N' : (classifyingGmPoints k).obj ⟨b.base⟩} (φ : b.fiber ⟶ N')
    (s : Γ(a.fiber.of.obj, ⊤)) :
    transportSection (a := a) (b := ⟨b.base, N'⟩) ⟨ψ.base, ψ.fiber ≫ φ⟩ s =
      φ.iso.hom.hom.app ⊤ (transportSection (a := a) (b := b) ψ s) :=
  congrArg (fun t => carriedSection (specMap ψ.base) t s) (comp_module ψ.fiber φ)

/-- A morphism in the fibre carries sections as its map of modules does. -/
theorem transportSection_fibreInclusion (a : Pseudofunctor.Grothendieck (classifyingGmPoints k))
    {N' : (classifyingGmPoints k).obj ⟨a.base⟩} (φ : a.fiber ⟶ N') (s : Γ(a.fiber.of.obj, ⊤)) :
    transportSection (a := a) (b := ⟨a.base, N'⟩)
        ((Pseudofunctor.Grothendieck.fibreInclusion (classifyingGmPoints k) a.base).map φ) s =
      φ.iso.hom.hom.app ⊤ s :=
  (congrArg (fun t => transportSection (a := a) (b := ⟨a.base, N'⟩) t s)
    (fibreInclusion_map_eq a φ)).trans
    ((transportSection_mk (a := a) (b := a) (𝟙 a) φ s).trans
      (congrArg (φ.iso.hom.hom.app ⊤) (transportSection_id a s)))

/-- An automorphism over the identity of a trivialised point multiplies sections by its unit. -/
theorem transportSection_vertical (a : (classifyingGm k).obj)
    (ha : RK1.IsTrivialised a) (w : a ⟶ a)
    (hw : (classifyingGm k).p.map w = 𝟙 _) (s : Γ((gmBundle (k := k) a).1, ⊤)) :
    transportSection w s = pointFunction a (Units.val (verticalScalar ha ⟨w, hw⟩)) • s := by
  let φ := classifyingGmVerticalEquiv (k := k) a ⟨w, hw⟩
  have hφ : (Pseudofunctor.Grothendieck.fibreInclusion (classifyingGmPoints k) a.base).map φ = w :=
    congrArg Subtype.val
      ((classifyingGmVerticalEquiv (k := k) a).symm_apply_apply ⟨w, hw⟩)
  refine (congrArg (fun t => transportSection t s) hφ.symm).trans
    ((transportSection_fibreInclusion a φ s).trans ?_)
  refine (Scheme.Modules.app_eq_trivialisationScalar_smul
    ha.some (fibreEndEquivGm (k := k) a φ) s).trans ?_
  refine congrArg (· • s) ?_
  exact congr(($((Scheme.ΓSpecIso (CommRingCat.of a.base)).hom_inv_id))
    (Scheme.Modules.trivialisationScalar ha.some (fibreEndEquivGm (k := k) a φ)).1).symm

/-- Functions are carried by the map of algebras. -/
theorem transportSection_pointFunction_smul
    {a b : (classifyingGm k).obj} (φ : a ⟶ b)
    (r : a.base) (s : Γ((gmBundle (k := k) a).1, ⊤)) :
    transportSection φ (pointFunction a r • s) =
      pointFunction b (φ.base.hom r) • transportSection φ s := by
  refine (carriedSection_smul (specMap φ.base) φ.fiber.iso.hom.hom (pointFunction a r) s).trans
    (congrArg (· • transportSection φ s) ?_)
  refine (ConcreteCategory.congr_hom (Scheme.Hom.appLE_eq_app (f := specMap φ.base) (U := ⊤))
    (pointFunction a r)).trans ?_
  exact (ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ.base.hom.toRingHom)) r).symm

/-- The unit of a vertical automorphism read on a generator carried along a second morphism. -/
theorem map_verticalScalar_eq_of_transport
    {a b : (classifyingGm k).obj} (ha : RK1.IsTrivialised a)
    (α β : a ⟶ b) (w : a ⟶ a)
    (hw : (classifyingGm k).p.map w = 𝟙 _) (e : w ≫ α = β) (s : Γ((gmBundle (k := k) a).1, ⊤))
    (r : b.base)
    (hgen : Scheme.Modules.IsGenerator (gmBundle b).1 (transportSection α s))
    (h : transportSection β s = pointFunction b r • transportSection α s) :
    α.base.hom (Units.val (verticalScalar ha ⟨w, hw⟩)) = r := by
  have key : pointFunction b (α.base.hom (Units.val (verticalScalar ha ⟨w, hw⟩))) •
      transportSection α s = pointFunction b r • transportSection α s :=
    (transportSection_pointFunction_smul α (Units.val (verticalScalar ha ⟨w, hw⟩)) s).symm.trans
      ((congrArg (transportSection α) (transportSection_vertical a ha w hw s)).symm.trans
        ((transportSection_comp w α s).symm.trans
          ((congrArg (fun t => transportSection t s) e).trans h)))
  exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of b.base)).inv).1
    (hgen.eq_of_smul_eq key)

/-- A map of algebras equal to a transport moves no element. -/
theorem heq_hom_apply {R S : CommAlgCat.{u} k} {f : R ⟶ S} {h : R = S} (hf : f = eqToHom h)
    (c : R) : HEq (f.hom c) c := by
  subst h hf
  rfl

/-- The ratio read on sections, carried to the algebra of the point. -/
theorem map_trivialisationRatio_eq_of_transport {R : CommAlgCat.{u} k} {y : (classifyingGm k).obj}
    {α β : (trivialPointGm k).obj R ⟶ y} (hα : IsTrivialisation α) (hβ : IsTrivialisation β)
    (r : y.base)
    (hgen : Scheme.Modules.IsGenerator (gmBundle y).1 (transportSection α (trivialSection R)))
    (h : transportSection β (trivialSection R) =
      pointFunction y r • transportSection α (trivialSection R)) :
    α.base.hom (Units.val (trivialisationRatio hα hβ)) = r := by
  obtain ⟨w, hw, e⟩ := exists_comparison hα hβ
  exact (congrArg (fun t : Rˣ => α.base.hom t.val) ((trivialisationRatio_eq hα hβ w hw e).trans
    (trivialUnit_eq_verticalScalar R w hw))).trans
      (map_verticalScalar_eq_of_transport (isTrivialised_trivialPointGm R) α β w hw e
        (trivialSection R) r hgen h)

/-- **The ratio read on sections**: if the second trivialisation carries the unit section to `r`
times the image under the first, and that image is a generator, the ratio is `r`. -/
theorem trivialisationRatio_eq_of_transport {R : CommAlgCat.{u} k} {y : (classifyingGm k).obj}
    {α β : (trivialPointGm k).obj R ⟶ y} (hα : IsTrivialisation α) (hβ : IsTrivialisation β)
    (r : y.base) (r' : Rˣ) (hr : HEq r r'.val)
    (hgen : Scheme.Modules.IsGenerator (gmBundle y).1 (transportSection α (trivialSection R)))
    (h : transportSection β (trivialSection R) =
      pointFunction y r • transportSection α (trivialSection R)) :
    trivialisationRatio hα hβ = r' := by
  have key := map_trivialisationRatio_eq_of_transport hα hβ r hgen h
  obtain ⟨hR, hbase⟩ := id hα
  exact Units.ext (eq_of_heq ((heq_hom_apply hbase _).symm.trans ((heq_of_eq key).trans hr)))

end SatakeTheory.RankOne.LanglandsSpectral.CurveClasses

end
