import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.SectionsHom
import Canon.Lemmas.LanglandsStatement.RankOne.TensorMapExists

/-!
# Morphisms of points of a stack of line bundles on sections

A morphism of points of the stack of line bundles along a functor sends sections over an open to
sections over every open inside its preimage; this is semilinear, compatible with restriction and
with composition.

## Main definitions

* `AlgebraicGeometry.LineBundleTensor.sectionMap`.

## Main results

* `AlgebraicGeometry.LineBundleTensor.sectionMap_comp`, `sectionMap_smul`, `res_sectionMap`.
* `AlgebraicGeometry.LineBundleTensor.ext_of_sectionMap`: morphisms agreeing on the sections over
  two affine opens covering the target are equal.
* `AlgebraicGeometry.LineBundleTensor.exists_hom_of_sections`: semilinear maps of sections over
  two affine opens and their intersection, with spanning images, come from a morphism.
-/

noncomputable section

universe u

open CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules (pullbackCompCongrIso pullbackSectionHom)
open scoped CategoryTheory.Bicategory

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

/-- The composite of two maps out of inverse images on a pulled back section. -/
theorem app_pullbackSection_of_eq {X Y Z : Scheme.{u}} {g₁ : X ⟶ Y} {g₂ : Y ⟶ Z} {g₃ : X ⟶ Z}
    (e : g₁ ≫ g₂ = g₃) {L : Z.Modules} {L' : Y.Modules} {L'' : X.Modules}
    {u₂ : (pullback g₂).obj L ⟶ L'} {u₁ : (pullback g₁).obj L' ⟶ L''}
    {w : (pullback g₃).obj L ⟶ L''}
    (hw : w = (pullbackCompCongrIso e L).inv ≫ (pullback g₁).map u₂ ≫ u₁) {U : Z.Opens}
    {V : Y.Opens} {W : X.Opens} (h₁ : V ≤ g₂ ⁻¹ᵁ U) (h₂ : W ≤ g₁ ⁻¹ᵁ V) (h : W ≤ g₃ ⁻¹ᵁ U)
    (x : Γ(L, U)) :
    w.app W (pullbackSectionHom g₃ L h x) =
      u₁.app W (pullbackSectionHom g₁ L' h₂ (u₂.app V (pullbackSectionHom g₂ L h₁ x))) := by
  subst e hw
  have hinv : (pullbackCompCongrIso (g₁ := g₁) (g₂ := g₂) rfl L).inv.app W
      (pullbackSectionHom (g₁ ≫ g₂) L h x) =
        pullbackSectionHom g₁ _ h₂ (pullbackSectionHom g₂ L h₁ x) := by
    rw [← pullbackComp_hom_pullbackSection g₁ g₂ L h₁ h₂ x, ← pullbackCompCongrIso_rfl]
    exact congr(($((pullbackCompCongrIso (g₁ := g₁) (g₂ := g₂) rfl L).hom_inv_id)).app W $(rfl))
  change u₁.app W (((pullback g₁).map u₂).app W _) = _
  exact congrArg (u₁.app W) ((congrArg (((pullback g₁).map u₂).app W) hinv).trans
    (pullbackSection_naturality u₂ h₂ _))

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {L : Y.Modules} {L' : X.Modules}

/-- Semilinear maps of sections over two affine opens and their intersection, commuting with
restriction, come from a map out of the inverse image. -/
theorem exists_hom_pullback_of_sections [L.IsQuasicoherent] [((pullback f).obj L).IsQuasicoherent]
    {U₀ U₁ : Y.Opens} {V₀ V₁ : X.Opens} (hU₀ : IsAffineOpen U₀) (hU₁ : IsAffineOpen U₁)
    (hU : IsAffineOpen (U₀ ⊓ U₁)) (hV₀ : IsAffineOpen V₀) (hV₁ : IsAffineOpen V₁)
    (hV : IsAffineOpen (V₀ ⊓ V₁)) (hsup : V₀ ⊔ V₁ = ⊤) (h₀ : V₀ ≤ f ⁻¹ᵁ U₀) (h₁ : V₁ ≤ f ⁻¹ᵁ U₁)
    (h : V₀ ⊓ V₁ ≤ f ⁻¹ᵁ (U₀ ⊓ U₁)) (g₀ : Γ(L, U₀) →+ Γ(L', V₀)) (g₁ : Γ(L, U₁) →+ Γ(L', V₁))
    (g : Γ(L, U₀ ⊓ U₁) →+ Γ(L', V₀ ⊓ V₁)) (l₀ : ∀ r x, g₀ (r • x) = f.appLE U₀ V₀ h₀ r • g₀ x)
    (l₁ : ∀ r x, g₁ (r • x) = f.appLE U₁ V₁ h₁ r • g₁ x)
    (l : ∀ r x, g (r • x) = f.appLE (U₀ ⊓ U₁) (V₀ ⊓ V₁) h r • g x)
    (c₀ : ∀ x, g (L.res inf_le_left x) = L'.res inf_le_left (g₀ x))
    (c₁ : ∀ x, g (L.res inf_le_right x) = L'.res inf_le_right (g₁ x)) :
    ∃ α : (pullback f).obj L ⟶ L',
      (∀ x, α.app V₀ (pullbackSectionHom f L h₀ x) = g₀ x) ∧
      (∀ x, α.app V₁ (pullbackSectionHom f L h₁ x) = g₁ x) ∧
      ∀ x, α.app (V₀ ⊓ V₁) (pullbackSectionHom f L h x) = g x := by
  have b₀ := isBaseChangeMap_pullbackSection f L hU₀ hV₀ h₀
  have b₁ := isBaseChangeMap_pullbackSection f L hU₁ hV₁ h₁
  obtain ⟨w₀, hw₀, -⟩ := b₀.existsUnique Γ(L', V₀) g₀ l₀
  obtain ⟨w₁, hw₁, -⟩ := b₁.existsUnique Γ(L', V₁) g₁ l₁
  obtain ⟨w, hw, -⟩ :=
    (isBaseChangeMap_pullbackSection f L hU hV h).existsUnique Γ(L', V₀ ⊓ V₁) g l
  have comm : ∀ {U : Y.Opens} {V : X.Opens} (hVf : V ≤ f ⁻¹ᵁ U) (hUU : U₀ ⊓ U₁ ≤ U)
      (hVV : V₀ ⊓ V₁ ≤ V) (gi : Γ(L, U) →+ Γ(L', V))
      (wi : Γ((pullback f).obj L, V) →ₗ[Γ(X, V)] Γ(L', V)),
      (f.appLE U V hVf).hom.IsBaseChangeMap (pullbackSectionHom f L hVf) →
      (∀ x, wi (pullbackSectionHom f L hVf x) = gi x) →
      (∀ x, g (L.res hUU x) = L'.res hVV (gi x)) →
      ∀ t, w (((pullback f).obj L).res hVV t) = L'.res hVV (wi t) := fun {U V} hVf hUU hVV gi wi
        bi hwi ci t => by
    have ht : t ∈ Submodule.span Γ(X, V) (Set.range (pullbackSectionHom f L hVf)) :=
      bi.span_range ▸ Submodule.mem_top
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨x, rfl⟩ := ht
      rw [hwi, res_pullbackSection L hVf hVV x, ← ci x, ← hw]
      exact congrArg w (pullbackSection_res L h hUU x).symm
    | zero => simp only [res, map_zero]
    | add t u _ _ ht hu =>
      simp only [res, map_add] at ht hu ⊢
      rw [ht, hu]
    | smul r t _ ht => rw [res_smul, w.map_smul, wi.map_smul, res_smul, ht]
  obtain ⟨α, e₀, e₁, e⟩ := exists_hom_of_sup_eq_top hV₀ hV₁ hV
    (isLocalizingOn_of_isAffineOpen hV₀) (isLocalizingOn_of_isAffineOpen hV₁)
    (isLocalizingOn_of_isAffineOpen hV) hsup w₀ w₁ w
    (comm h₀ inf_le_left inf_le_left g₀ w₀ b₀ hw₀ c₀)
    (comm h₁ inf_le_right inf_le_right g₁ w₁ b₁ hw₁ c₁)
  exact ⟨α, fun x => (e₀ _).trans (hw₀ x), fun x => (e₁ _).trans (hw₁ x),
    fun x => (e _).trans (hw x)⟩

/-- A map of invertible modules whose images generate over two affine opens covering the scheme
and their intersection is an isomorphism. -/
theorem isIso_of_span_range {P Q : X.Modules} (hP : P.IsInvertible) (hQ : Q.IsInvertible)
    {V₀ V₁ : X.Opens} (hV₀ : IsAffineOpen V₀) (hV₁ : IsAffineOpen V₁)
    (hV : IsAffineOpen (V₀ ⊓ V₁)) (hsup : V₀ ⊔ V₁ = ⊤) (α : P ⟶ Q) {M₀ M₁ M : Type u}
    (p₀ : M₀ → Γ(P, V₀)) (p₁ : M₁ → Γ(P, V₁)) (p : M → Γ(P, V₀ ⊓ V₁))
    (s₀ : ⊤ ≤ Submodule.span Γ(X, V₀) (Set.range fun x => α.app V₀ (p₀ x)))
    (s₁ : ⊤ ≤ Submodule.span Γ(X, V₁) (Set.range fun x => α.app V₁ (p₁ x)))
    (s : ⊤ ≤ Submodule.span Γ(X, V₀ ⊓ V₁) (Set.range fun x => α.app (V₀ ⊓ V₁) (p x))) :
    IsIso α := by
  have := hP.isQuasicoherent
  have := hQ.isQuasicoherent
  let toLinear : ∀ {A B : X.Modules} (β : A ⟶ B) (V : X.Opens), Γ(A, V) →ₗ[Γ(X, V)] Γ(B, V) :=
    fun β V => { toFun := β.app V, map_add' := map_add _, map_smul' := fun r x => β.app_smul r x }
  have hbij : ∀ {V : X.Opens}, IsAffineOpen V → ∀ {M : Type u} (p : M → Γ(P, V)),
      (⊤ ≤ Submodule.span Γ(X, V) (Set.range fun x => α.app V (p x))) →
      Function.Bijective (toLinear α V) := fun {V} hV {M} p s => by
    have := hP.invertible_sections hV
    have := hQ.invertible_sections hV
    refine Module.Invertible.bijective_of_surjective (LinearMap.range_eq_top.1 (top_unique ?_))
    refine s.trans (Submodule.span_le.2 ?_)
    rintro _ ⟨x, rfl⟩
    exact ⟨p x, rfl⟩
  let e₀ := LinearEquiv.ofBijective _ (hbij hV₀ p₀ s₀)
  let e₁ := LinearEquiv.ofBijective _ (hbij hV₁ p₁ s₁)
  let e := LinearEquiv.ofBijective _ (hbij hV p s)
  obtain ⟨β, hβ₀, hβ₁, hβ⟩ := exists_hom_of_sup_eq_top hV₀ hV₁ hV
    (isLocalizingOn_of_isAffineOpen hV₀) (isLocalizingOn_of_isAffineOpen hV₁)
    (isLocalizingOn_of_isAffineOpen hV) hsup e₀.symm.toLinearMap e₁.symm.toLinearMap
    e.symm.toLinearMap
    (fun t => e.symm_apply_eq.2 (by
      refine Eq.trans ?_ (ConcreteCategory.congr_hom
        (α.mapPresheaf.naturality (homOfLE inf_le_left).op) (e₀.symm t)).symm
      exact congrArg _ (e₀.apply_symm_apply t).symm))
    (fun t => e.symm_apply_eq.2 (by
      refine Eq.trans ?_ (ConcreteCategory.congr_hom
        (α.mapPresheaf.naturality (homOfLE inf_le_right).op) (e₁.symm t)).symm
      exact congrArg _ (e₁.apply_symm_apply t).symm))
  refine ⟨β, ?_, ?_⟩
  · exact hom_ext_of_sup_eq_top hV₀ hV₁ (isLocalizingOn_of_isAffineOpen hV₀)
      (isLocalizingOn_of_isAffineOpen hV₁) hsup
      (fun t => (hβ₀ _).trans (e₀.symm_apply_apply t))
      (fun t => (hβ₁ _).trans (e₁.symm_apply_apply t))
  · exact hom_ext_of_sup_eq_top hV₀ hV₁ (isLocalizingOn_of_isAffineOpen hV₀)
      (isLocalizingOn_of_isAffineOpen hV₁) hsup
      (fun t => (congrArg (α.app V₀) (hβ₀ t)).trans (e₀.apply_symm_apply t))
      (fun t => (congrArg (α.app V₁) (hβ₁ t)).trans (e₁.apply_symm_apply t))

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

namespace SatakeTheory.RankOne.AlgebraicGeometry.LineBundleTensor

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.LineBundleTensor

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {C : Type (u + 1)} [Category.{u} C] {D : Type (u + 1)} [Category.{u} D]
  {F : C ⥤ Scheme.{u}} {H : D ⥤ Cᵒᵖ}

/-- The morphism of modules of a morphism of points, out of the inverse image. -/
def arrowHom {a b : Pseudofunctor.Grothendieck (points F H)} (φ : a ⟶ b) :
    (Scheme.Modules.pullback (baseMap φ.base)).obj a.fiber.of.obj ⟶ b.fiber.of.obj :=
  moduleHom φ.fiber

/-- The maps of schemes of composable morphisms of points compose. -/
theorem baseMap_base_comp {a b c : Pseudofunctor.Grothendieck (points F H)} (φ : a ⟶ b)
    (ψ : b ⟶ c) : baseMap (F := F) (H := H) ψ.base ≫ baseMap φ.base = baseMap (φ ≫ ψ).base :=
  baseMap_comp φ.base ψ.base

/-- The coherence of composites of morphisms of points. -/
theorem arrowHom_comp {a b c : Pseudofunctor.Grothendieck (points F H)} (φ : a ⟶ b) (ψ : b ⟶ c) :
    arrowHom (φ ≫ ψ) =
      (pullbackCompCongrIso (baseMap_base_comp φ ψ) a.fiber.of.obj).inv ≫
        (Scheme.Modules.pullback (baseMap ψ.base)).map (arrowHom φ) ≫ arrowHom ψ :=
  congrArg (· ≫ _) (moduleHom_mapComp φ.base ψ.base a.fiber)

/-- A morphism of points on sections: the inverse image of a section, carried by the morphism. -/
def sectionMap {a b : Pseudofunctor.Grothendieck (points F H)} (φ : a ⟶ b)
    {U : (F.obj (H.obj a.base).unop).Opens} {V : (F.obj (H.obj b.base).unop).Opens}
    (h : V ≤ baseMap φ.base ⁻¹ᵁ U) : Γ(a.fiber.of.obj, U) →+ Γ(b.fiber.of.obj, V) :=
  ((arrowHom φ).app V).hom.comp (pullbackSectionHom (baseMap φ.base) a.fiber.of.obj h)

variable {a b c : Pseudofunctor.Grothendieck (points F H)} (φ : a ⟶ b)
  {U U' : (F.obj (H.obj a.base).unop).Opens} {V V' : (F.obj (H.obj b.base).unop).Opens}

theorem sectionMap_apply (h : V ≤ baseMap φ.base ⁻¹ᵁ U) (x : Γ(a.fiber.of.obj, U)) :
    sectionMap φ h x =
      (arrowHom φ).app V (pullbackSectionHom (baseMap φ.base) a.fiber.of.obj h x) :=
  rfl

/-- The map on sections is semilinear. -/
theorem sectionMap_smul (h : V ≤ baseMap φ.base ⁻¹ᵁ U) (r : Γ(F.obj (H.obj a.base).unop, U))
    (x : Γ(a.fiber.of.obj, U)) :
    sectionMap φ h (r • x) = (baseMap φ.base).appLE U V h r • sectionMap φ h x :=
  (congrArg ((arrowHom φ).app V) (Scheme.Modules.pullbackSection_smul _ h r x)).trans
    ((arrowHom φ).app_smul _ _)

/-- The map on sections commutes with restriction. -/
theorem res_sectionMap (h : V ≤ baseMap φ.base ⁻¹ᵁ U) (h' : V' ≤ baseMap φ.base ⁻¹ᵁ U')
    (hU : U' ≤ U) (hV : V' ≤ V) (x : Γ(a.fiber.of.obj, U)) :
    b.fiber.of.obj.res hV (sectionMap φ h x) = sectionMap φ h' (a.fiber.of.obj.res hU x) := by
  refine (ConcreteCategory.congr_hom ((arrowHom φ).mapPresheaf.naturality
    (homOfLE hV).op) _).symm.trans (congrArg ((arrowHom φ).app V') ?_)
  exact (Scheme.Modules.res_pullbackSection _ h hV x).trans
    (Scheme.Modules.pullbackSection_res _ h' hU x).symm

/-- **The map on sections of a composite is the composite.** -/
theorem sectionMap_comp (ψ : b ⟶ c) {W : (F.obj (H.obj c.base).unop).Opens}
    (h₁ : V ≤ baseMap φ.base ⁻¹ᵁ U) (h₂ : W ≤ baseMap ψ.base ⁻¹ᵁ V)
    (h : W ≤ baseMap (φ ≫ ψ).base ⁻¹ᵁ U) (x : Γ(a.fiber.of.obj, U)) :
    sectionMap (φ ≫ ψ) h x = sectionMap ψ h₂ (sectionMap φ h₁ x) := by
  rw [sectionMap_apply, sectionMap_apply, sectionMap_apply]
  exact Scheme.Modules.app_pullbackSection_of_eq (baseMap_base_comp φ ψ)
    (arrowHom_comp φ ψ) h₁ h₂ h x

/-- The images of the sections over an affine open generate over every affine open inside its
preimage. -/
theorem span_range_sectionMap (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : V ≤ baseMap φ.base ⁻¹ᵁ U) :
    Submodule.span Γ(F.obj (H.obj b.base).unop, V) (Set.range (sectionMap φ h)) = ⊤ := by
  have := (Scheme.Modules.IsInvertible.isQuasicoherent a.fiber.of.property)
  have : IsIso (arrowHom φ) :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _).map φ.fiber.iso.hom))
  have hsurj : Function.Surjective ((arrowHom φ).app V) :=
    (ConcreteCategory.bijective_of_isIso _).2
  refine eq_top_iff.2 fun y hy => ?_
  clear hy
  obtain ⟨z, rfl⟩ := hsurj y
  have hz : z ∈ Submodule.span Γ(F.obj (H.obj b.base).unop, V)
      (Set.range (pullbackSectionHom (baseMap φ.base) a.fiber.of.obj h)) :=
    (Scheme.Modules.isBaseChangeMap_pullbackSection (baseMap φ.base) a.fiber.of.obj hU hV
      h).span_range ▸ Submodule.mem_top
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, rfl⟩ := hz
    exact Submodule.subset_span ⟨x, sectionMap_apply φ h x⟩
  | zero => simp
  | add z w _ _ hz hw => rw [map_add]; exact Submodule.add_mem _ hz hw
  | smul r z _ hz => rw [Scheme.Modules.Hom.app_smul]; exact Submodule.smul_mem _ _ hz

omit φ in
/-- **Morphisms over one map that agree on the sections over two affine opens are equal**, when
the opens cover the target. -/
theorem ext_of_sectionMap {φ ψ : a ⟶ b} (hbase : φ.base = ψ.base)
    {U₁ : (F.obj (H.obj a.base).unop).Opens} {V₁ : (F.obj (H.obj b.base).unop).Opens}
    (hU : IsAffineOpen U) (hU₁ : IsAffineOpen U₁) (hV : IsAffineOpen V) (hV₁ : IsAffineOpen V₁)
    (hsup : V ⊔ V₁ = ⊤) (h : V ≤ baseMap φ.base ⁻¹ᵁ U) (h' : V ≤ baseMap ψ.base ⁻¹ᵁ U)
    (h₁ : V₁ ≤ baseMap φ.base ⁻¹ᵁ U₁) (h₁' : V₁ ≤ baseMap ψ.base ⁻¹ᵁ U₁)
    (e : ∀ x, sectionMap φ h x = sectionMap ψ h' x)
    (e₁ : ∀ x, sectionMap φ h₁ x = sectionMap ψ h₁' x) : φ = ψ := by
  obtain ⟨f, u⟩ := φ
  obtain ⟨g, v⟩ := ψ
  obtain rfl : f = g := hbase
  have := (Scheme.Modules.IsInvertible.isQuasicoherent a.fiber.of.property)
  have key : ∀ {U : (F.obj (H.obj a.base).unop).Opens} {V : (F.obj (H.obj b.base).unop).Opens}
      (h : V ≤ baseMap f ⁻¹ᵁ U), IsAffineOpen U → IsAffineOpen V →
      (∀ x, sectionMap (⟨f, u⟩ : a ⟶ b) h x = sectionMap (⟨f, v⟩ : a ⟶ b) h x) →
      ∀ t, (arrowHom (⟨f, u⟩ : a ⟶ b)).app V t = (arrowHom (⟨f, v⟩ : a ⟶ b)).app V t :=
    fun {U V} h hU hV he t => by
      have ht : t ∈ Submodule.span Γ(F.obj (H.obj b.base).unop, V)
          (Set.range (pullbackSectionHom (baseMap f) a.fiber.of.obj h)) :=
        (Scheme.Modules.isBaseChangeMap_pullbackSection (baseMap f) a.fiber.of.obj hU hV
          h).span_range ▸ Submodule.mem_top
      induction ht using Submodule.span_induction with
      | mem t ht => obtain ⟨x, rfl⟩ := ht; exact he x
      | zero => simp
      | add t w _ _ ht hw => rw [map_add, map_add, ht, hw]
      | smul r t _ ht => rw [Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul, ht]
  have hP := ((Scheme.Modules.IsInvertible.pullback a.fiber.of.property
    (baseMap f)).isQuasicoherent)
  have huv : arrowHom (⟨f, u⟩ : a ⟶ b) = arrowHom (⟨f, v⟩ : a ⟶ b) :=
    Scheme.Modules.hom_ext_of_sup_eq_top hV hV₁
      (Scheme.Modules.isLocalizingOn_of_isAffineOpen hV)
      (Scheme.Modules.isLocalizingOn_of_isAffineOpen hV₁) hsup (key h hU hV e)
      (key h₁ hU₁ hV₁ e₁)
  exact congrArg (Pseudofunctor.Grothendieck.Hom.mk f)
    (Core.hom_ext (ObjectProperty.hom_ext _ huv))

omit φ in
/-- **Semilinear maps of sections over two affine opens and their intersection come from a
morphism** when they commute with restriction and have spanning images. -/
theorem exists_hom_of_sections (f : a.base ⟶ b.base)
    {U₀ U₁ : (F.obj (H.obj a.base).unop).Opens} {V₀ V₁ : (F.obj (H.obj b.base).unop).Opens}
    (hU₀ : IsAffineOpen U₀) (hU₁ : IsAffineOpen U₁) (hU : IsAffineOpen (U₀ ⊓ U₁))
    (hV₀ : IsAffineOpen V₀) (hV₁ : IsAffineOpen V₁) (hV : IsAffineOpen (V₀ ⊓ V₁))
    (hsup : V₀ ⊔ V₁ = ⊤) (h₀ : V₀ ≤ baseMap f ⁻¹ᵁ U₀) (h₁ : V₁ ≤ baseMap f ⁻¹ᵁ U₁)
    (h : V₀ ⊓ V₁ ≤ baseMap f ⁻¹ᵁ (U₀ ⊓ U₁))
    (g₀ : Γ(a.fiber.of.obj, U₀) →+ Γ(b.fiber.of.obj, V₀))
    (g₁ : Γ(a.fiber.of.obj, U₁) →+ Γ(b.fiber.of.obj, V₁))
    (g : Γ(a.fiber.of.obj, U₀ ⊓ U₁) →+ Γ(b.fiber.of.obj, V₀ ⊓ V₁))
    (l₀ : ∀ r x, g₀ (r • x) = (baseMap f).appLE U₀ V₀ h₀ r • g₀ x)
    (l₁ : ∀ r x, g₁ (r • x) = (baseMap f).appLE U₁ V₁ h₁ r • g₁ x)
    (l : ∀ r x, g (r • x) = (baseMap f).appLE (U₀ ⊓ U₁) (V₀ ⊓ V₁) h r • g x)
    (c₀ : ∀ x, g (a.fiber.of.obj.res inf_le_left x) = b.fiber.of.obj.res inf_le_left (g₀ x))
    (c₁ : ∀ x, g (a.fiber.of.obj.res inf_le_right x) = b.fiber.of.obj.res inf_le_right (g₁ x))
    (s₀ : Submodule.span Γ(F.obj (H.obj b.base).unop, V₀) (Set.range g₀) = ⊤)
    (s₁ : Submodule.span Γ(F.obj (H.obj b.base).unop, V₁) (Set.range g₁) = ⊤)
    (s : Submodule.span Γ(F.obj (H.obj b.base).unop, V₀ ⊓ V₁) (Set.range g) = ⊤) :
    ∃ (φ : a ⟶ b) (hφ : V₀ ⊓ V₁ ≤ baseMap φ.base ⁻¹ᵁ (U₀ ⊓ U₁)),
      φ.base = f ∧ ∀ x, sectionMap φ hφ x = g x := by
  have := (Scheme.Modules.IsInvertible.isQuasicoherent a.fiber.of.property)
  have hPinv := Scheme.Modules.IsInvertible.pullback a.fiber.of.property (baseMap f)
  have := hPinv.isQuasicoherent
  obtain ⟨α, hα₀, hα₁, hα⟩ := Scheme.Modules.exists_hom_pullback_of_sections (baseMap f)
    hU₀ hU₁ hU hV₀ hV₁ hV hsup h₀ h₁ h g₀ g₁ g l₀ l₁ l c₀ c₁
  have : IsIso α := Scheme.Modules.isIso_of_span_range hPinv b.fiber.of.property hV₀ hV₁ hV hsup α
    (pullbackSectionHom _ _ h₀) (pullbackSectionHom _ _ h₁) (pullbackSectionHom _ _ h)
    (s₀.ge.trans (Submodule.span_mono (by rintro _ ⟨x, rfl⟩; exact ⟨x, hα₀ x⟩)))
    (s₁.ge.trans (Submodule.span_mono (by rintro _ ⟨x, rfl⟩; exact ⟨x, hα₁ x⟩)))
    (s.ge.trans (Submodule.span_mono (by rintro _ ⟨x, rfl⟩; exact ⟨x, hα x⟩)))
  exact ⟨⟨f, ⟨ObjectProperty.isoMk _ (asIso α)⟩⟩, h, rfl, hα⟩

end SatakeTheory.RankOne.AlgebraicGeometry.LineBundleTensor
