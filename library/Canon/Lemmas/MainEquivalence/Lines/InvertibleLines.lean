import Canon.Lemmas.CategoryTheory.CompHEq
import Canon.Lemmas.LanglandsSpectral.RK1.CurveClasses.BundleTransition
import Canon.Lemmas.LanglandsStatement.DetLine.GlobalSections
import Canon.Lemmas.MainEquivalence.Lines.TensorLines
import Canon.Lemmas.FurtherNotions.StackPullback

/-!
# Lines of line bundles

A line bundle on the spectra of the algebras of the points of a prestack gives a line on the
prestack, whose module at a point is that of the global sections.  In particular an invertible
module on a scheme gives a line on each prestack with a map to the scheme.  A generator of the
module over an open set trivialises the line on the points that lie there.

See more: Stacks Project, Tag 06WI.

## Main definitions

* `LanglandsStatement.StackLine.ofBundle`: the line of a line bundle.
* `LanglandsStatement.StackLine.ofInvertible`: the line of an invertible module on a scheme.
* `LanglandsStatement.StackLine.inverseSection`: its elements given by sections of the module.

## Main results

* `LanglandsStatement.StackLine.nonempty_pullback_ofInvertible_iso`: inverse images.
* `LanglandsStatement.StackLine.nonempty_pullback_ofInvertible_iso_trivial`: trivial lines.
-/

noncomputable section

universe u v v' w w'

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry
open AlgebraicGeometry.Scheme.Modules (pullbackSec pullbackSectionHom IsGenerator)

/-- Modules on a stack with the same values and the same comparison maps are equal. -/
theorem AlgebraicGeometry.StackModule.eq_of_map {B : Scheme.{u}} {C : Type w} [Category.{v} C]
    {π : C ⥤ Over B} {L L' : StackModule π} (h : ∀ a, L.obj a = L'.obj a)
    (h' : ∀ {a b} (f : a ⟶ b), HEq (L.map f) (L'.map f)) : L = L' := by
  obtain ⟨o, m, _, _, _⟩ := L
  obtain ⟨o', m', _, _, _⟩ := L'
  obtain rfl : o = o' := funext h
  obtain rfl : @m = @m' := funext fun _ => funext fun _ => funext fun f => eq_of_heq (h' f)
  rfl

/-- The comparison maps of an inverse image. -/
theorem AlgebraicGeometry.StackModule.pullback_map {B : Scheme.{u}} {C : Type w} [Category.{v} C]
    {D : Type w'} [Category.{v'} D] {π : C ⥤ Over B} (L : StackModule π) (F : D ⥤ C) {a b : D}
    (f : a ⟶ b) : (L.pullback F).map f = L.map (F.map f) :=
  rfl

/-- Inverse images of a module on a scheme, along a map of stacks. -/
theorem AlgebraicGeometry.StackModule.heq_ofQuasicoherent_pullback {B : Scheme.{u}} {C : Type w}
    [Category.{v} C] {D : Type w'} [Category.{v'} D] {π : C ⥤ Over B} {π' : D ⥤ Over B} (F : D ⥤ C)
    (w : F ⋙ π = π') {P : Over B} {q : ∀ a, π.obj a ⟶ P}
    (hq : ∀ {a b} (f : a ⟶ b), π.map f ≫ q b = q a) {q' : ∀ a, π'.obj a ⟶ P}
    (hq' : ∀ {a b} (f : a ⟶ b), π'.map f ≫ q' b = q' a) (h : HEq q' fun a => q (F.obj a))
    (N : P.left.Modules) [N.IsQuasicoherent] :
    HEq (ofQuasicoherent q' hq' N) ((ofQuasicoherent q hq N).pullback F) := by
  subst w
  obtain rfl := eq_of_heq h
  exact heq_of_eq (eq_of_map (fun _ => rfl) fun f =>
    (heq_of_eq (StatementNotions.ofQuasicoherent_map hq' N f)).trans
      (heq_of_eq ((pullback_map _ F f).trans
        (StatementNotions.ofQuasicoherent_map hq N (F.map f))).symm))

/-- Two transformations in turn, on a map. -/
theorem CategoryTheory.Iso.app_trans_app_naturality {C D E : Type*} [Category* C] [Category* D]
    [Category* E] {F : C ⥤ D} {G : D ⥤ E} {H K : C ⥤ E} (α : F ⋙ G ≅ H) (β : H ≅ K) {X Y : C}
    (θ : X ⟶ Y) {t : G.obj (F.obj X) ≅ K.obj X} (ht : t = α.app X ≪≫ β.app X)
    {t' : G.obj (F.obj Y) ≅ K.obj Y} (ht' : t' = α.app Y ≪≫ β.app Y) :
    G.map (F.map θ) ≫ t'.hom = t.hom ≫ K.map θ := by
  subst ht ht'
  exact (α ≪≫ β).hom.naturality θ

/-- Two inverse images in turn and the inverse image along the composite, on maps of modules. -/
theorem AlgebraicGeometry.Scheme.Modules.pullbackCompCongrIso_naturality {X Y Z : Scheme.{u}}
    {g₁ : X ⟶ Y} {g₂ : Y ⟶ Z} {g₃ : X ⟶ Z} (e : g₁ ≫ g₂ = g₃) {M N : Z.Modules} (θ : M ⟶ N) :
    (pullback g₁).map ((pullback g₂).map θ) ≫ (pullbackCompCongrIso e N).hom =
      (pullbackCompCongrIso e M).hom ≫ (pullback g₃).map θ :=
  Iso.app_trans_app_naturality (pullbackComp g₁ g₂) (pullbackCongr e) θ rfl rfl

namespace LanglandsStatement.StackLine

section

variable {k : Type u} [CommRing k] {Z : ClassicalPrestack k} (M : StackLine Z)

variable {M} in
/-- Equal lines have the same maps. -/
theorem map_eq_of_eq {M' : StackLine Z} (h : M' = M) {a b : Z.obj} (φ : a ⟶ b) {x : M.module a}
    {x' : M'.module a} (hx : x' ≍ x) {y : M.module b} {y' : M'.module b} (hy : y' ≍ y)
    (e : M.map φ x = y) : M'.map φ x' = y' := by
  subst h
  rwa [eq_of_heq hx, eq_of_heq hy]

/-- **A line with natural generators is trivial.** -/
theorem nonempty_iso_trivial (e : ∀ a, M.module a)
    (h : ∀ a, Submodule.span (Z.p.obj a) {e a} = ⊤)
    (hn : ∀ {a b} (φ : a ⟶ b), M.map φ (e a) = e b) : Nonempty (M.Iso (trivial Z)) := by
  have hb (a) : Function.Bijective (LinearMap.toSpanSingleton (Z.p.obj a) (M.module a) (e a)) :=
    Module.Invertible.bijective_of_surjective (LinearMap.range_eq_top.1
      ((LinearMap.range_toSpanSingleton _).trans (h a)))
  refine ⟨{
    app a := (LinearEquiv.ofBijective _ (hb a)).symm
    naturality {a b} φ x := (LinearEquiv.symm_apply_eq _).2 ?_ }⟩
  obtain ⟨r, rfl⟩ := (hb a).2 x
  rw [LinearMap.toSpanSingleton_apply, M.map_smul, hn]
  refine congrArg (fun s => (Z.p.map φ).hom s • e b) ?_
  exact ((LinearEquiv.ofBijective _ (hb a)).symm_apply_apply r).symm

/-- An inverse image with natural generators is trivial. -/
theorem nonempty_pullback_iso_trivial {Y : ClassicalPrestack k}
    (F : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory) (e : ∀ a, M.module (F.obj a))
    (h : ∀ a, Submodule.span (Z.p.obj (F.obj a)) {e a} = ⊤)
    (hn : ∀ {a b} (φ : a ⟶ b), M.map (F.map φ) (e a) = e b) :
    Nonempty ((M.pullback F).Iso (trivial Y)) :=
  nonempty_iso_trivial (M.pullback F) e
    (fun a => span_transportModule_eq_top (F.w_obj a).symm _ (h a)) hn

end

variable {k : Type u} [Field k] {Y Z : ClassicalPrestack k}

/-- The spectra of the algebras of the points of a prestack. -/
abbrev spectra (Z : ClassicalPrestack k) : Z.objᵒᵖ ⥤ Over (Spec (CommRingCat.of k)) :=
  Z.p.op ⋙ algSpec (CommRingCat.of k)

/-- The algebra of a point as the functions on its spectrum. -/
abbrev functions (a : Z.obj) : Z.p.obj a →+* Γ(((spectra Z).obj (op a)).left, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (Z.p.obj a))).inv.hom

theorem bijective_functions (a : Z.obj) : Function.Bijective (functions a) :=
  ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of (Z.p.obj a))).inv

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- **The line of a line bundle** on the spectra of the algebras of the points: its sections. -/
def ofBundle {L : StackModule (spectra Z)} (hL : L.IsLineBundle) : StackLine Z where
  module a :=
    letI := Module.compHom Γ(L.obj (op a), ⊤) (functions a)
    ModuleCat.of (Z.p.obj a) Γ(L.obj (op a), ⊤)
  invertible a :=
    have : IsAffine ((spectra Z).obj (op a)).left := inferInstanceAs (IsAffine (Spec _))
    have : Module.Invertible Γ(((spectra Z).obj (op a)).left, ⊤) Γ(L.obj (op a), ⊤) :=
      (hL.isInvertible (op a)).invertible_sections (isAffineOpen_top _)
    invertible_compHom (functions a) (bijective_functions a)
  map {a b} φ := ((L.map φ.op).app ⊤).hom.comp
    (pullbackSec ((spectra Z).map φ.op).left (L.obj (op a)) ⊤)
  map_smul φ r x := by
    refine (congrArg _ (Scheme.Modules.pullbackSec_smul _ _ _ _ _)).trans ?_
    refine (Scheme.Modules.Hom.app_smul (L.map φ.op) _ _).trans ?_
    exact congrArg (· • _) (ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (Z.p.map φ).hom.toRingHom)) r).symm
  span_range_map {a b} φ :=
    have : IsAffine ((spectra Z).obj (op a)).left := inferInstanceAs (IsAffine (Spec _))
    have : IsAffine ((spectra Z).obj (op b)).left := inferInstanceAs (IsAffine (Spec _))
    span_compHom (functions b) (bijective_functions b).2 _ (hL.span_range_map φ.op)
  map_id a x := hL.map_pullbackSec_id (𝟙 (op a)) rfl x
  map_comp φ ψ x := hL.map_pullbackSec_comp ψ.op φ.op (φ ≫ ψ).op rfl x

open StatementNotions LanglandsSpectral.CurveClasses

/-- The line of a line bundle carries sections along the comparison maps. -/
theorem ofBundle_map {L : StackModule (spectra Z)} (hL : L.IsLineBundle) {a b : Z.obj} (φ : a ⟶ b)
    {t : (Scheme.Modules.pullback ((spectra Z).map φ.op).left).obj (L.obj (op a)) ⟶ L.obj (op b)}
    (ht : L.map φ.op = t) (x : Γ(L.obj (op a), ⊤)) :
    (ofBundle hL).map φ x = carriedSection ((spectra Z).map φ.op).left t x := by
  subst ht
  exact congrArg ((L.map φ.op).app ⊤) (Scheme.Modules.res_self _).symm

/-- Isomorphic line bundles have isomorphic lines. -/
def ofBundleIso {L L' : StackModule (spectra Z)} (hL : L.IsLineBundle) (hL' : L'.IsLineBundle)
    (e : L ≅ L') : (ofBundle hL).Iso (ofBundle hL') where
  app a :=
    { toFun := fun x => (e.hom.app (op a)).app ⊤ x
      map_add' := fun x y => map_add ((e.hom.app (op a)).app ⊤).hom x y
      map_smul' := fun _ _ => Scheme.Modules.Hom.app_smul (e.hom.app (op a)) _ _
      invFun := fun x => (e.inv.app (op a)).app ⊤ x
      left_inv := fun x => congr(($((StackModule.isoApp e (op a)).hom_inv_id)).app ⊤ x)
      right_inv := fun x => congr(($((StackModule.isoApp e (op a)).inv_hom_id)).app ⊤ x) }
  naturality φ x := (StackModule.naturality_pullbackSec e.hom φ.op x).symm

/-- The inverse image of the line of a line bundle is the line of the inverse image. -/
theorem nonempty_pullback_ofBundle_iso (F : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory)
    {L : StackModule (spectra Z)} (hL : L.IsLineBundle) {L' : StackModule (spectra Y)}
    (hL' : L'.IsLineBundle) (h : HEq L' (L.pullback F.op)) :
    Nonempty (((ofBundle hL).pullback F).Iso (ofBundle hL')) := by
  obtain ⟨F, w⟩ := F
  obtain @⟨@⟨C, _, p⟩, _, _⟩ := Y
  change C ⥤ Z.obj at F
  change F ⋙ Z.p = p at w
  subst w
  obtain rfl := eq_of_heq h
  exact ⟨{
    app _ := (transportSelf rfl _).symm
    naturality _ _ := rfl }⟩

variable {P : Over (Spec (CommRingCat.of k))} {q : ∀ a, (spectra Z).obj a ⟶ P}
  (hq : ∀ {a b} (f : a ⟶ b), (spectra Z).map f ≫ q b = q a) {N : P.left.Modules}
  (hN : N.IsInvertible)

/-- The inverse image of an invertible module is a line bundle. -/
theorem isLineBundle_ofQuasicoherent [N.IsQuasicoherent] (hN : N.IsInvertible) :
    (StackModule.ofQuasicoherent q @hq N).IsLineBundle :=
  StackModule.ofScheme_eq q @hq N ▸ isLineBundle_ofScheme @hq (isLocallyFreeOfRank_one hN)

/-- **The line of an invertible module** on a scheme with a map from the points. -/
def ofInvertible : StackLine Z :=
  have := hN.isQuasicoherent
  ofBundle (isLineBundle_ofQuasicoherent @hq hN)

/-- The comparison maps of inverse images commute with those of isomorphic modules. -/
theorem mapIso_comp_ofQuasicoherent_map {N' : P.left.Modules} [N.IsQuasicoherent]
    [N'.IsQuasicoherent] (θ : N ≅ N') {a b : Z.objᵒᵖ} (f : a ⟶ b)
    {u : (StackModule.ofQuasicoherent q @hq N).obj b ≅ (StackModule.ofQuasicoherent q @hq N').obj b}
    (hu : u = (Scheme.Modules.pullback (q b).left).mapIso θ)
    {v : (StackModule.ofQuasicoherent q @hq N).obj a ≅ (StackModule.ofQuasicoherent q @hq N').obj a}
    (hv : v = (Scheme.Modules.pullback (q a).left).mapIso θ) :
    (Scheme.Modules.pullback ((spectra Z).map f).left).map u.hom ≫
        (StackModule.ofQuasicoherent q @hq N').map f =
      (StackModule.ofQuasicoherent q @hq N).map f ≫ v.hom := by
  refine comp_eq_comp_of_heq
    (Scheme.Modules.pullbackCompCongrIso_naturality (congrArg CommaMorphism.left (hq f)) θ.hom)
    rfl rfl rfl rfl ?_ ?_ ?_ ?_
  · exact heq_of_eq (congrArg _ (congrArg Iso.hom hu))
  · exact heq_of_eq (ofQuasicoherent_map @hq N' f)
  · exact heq_of_eq (ofQuasicoherent_map @hq N f)
  · exact heq_of_eq (congrArg Iso.hom hv)

/-- Isomorphic modules have isomorphic inverse images. -/
def ofQuasicoherentIso {N' : P.left.Modules} [N.IsQuasicoherent] [N'.IsQuasicoherent] (θ : N ≅ N') :
    StackModule.ofQuasicoherent q @hq N ≅ StackModule.ofQuasicoherent q @hq N' :=
  StackModule.isoMk (fun a => (Scheme.Modules.pullback (q a).left).mapIso θ) fun f =>
    mapIso_comp_ofQuasicoherent_map @hq θ f rfl rfl

/-- Invertible modules with isomorphic inverse images have isomorphic lines. -/
def ofInvertibleIso {P' : Over (Spec (CommRingCat.of k))} {q' : ∀ a, (spectra Z).obj a ⟶ P'}
    (hq' : ∀ {a b} (f : a ⟶ b), (spectra Z).map f ≫ q' b = q' a) {N' : P'.left.Modules}
    (hN' : N'.IsInvertible) [N.IsQuasicoherent] [N'.IsQuasicoherent]
    (e : StackModule.ofQuasicoherent q @hq N ≅ StackModule.ofQuasicoherent q' @hq' N') :
    (ofInvertible @hq hN).Iso (ofInvertible @hq' hN') :=
  ofBundleIso (isLineBundle_ofQuasicoherent @hq hN) (isLineBundle_ofQuasicoherent @hq' hN') e

/-- The inverse image of the line of an invertible module. -/
theorem nonempty_pullback_ofInvertible_iso (F : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory)
    {q' : ∀ a, (spectra Y).obj a ⟶ P} (hq' : ∀ {a b} (f : a ⟶ b), (spectra Y).map f ≫ q' b = q' a)
    (h : HEq q' fun a : Y.objᵒᵖ => q (op (F.obj a.unop))) :
    Nonempty (((ofInvertible @hq hN).pullback F).Iso (ofInvertible @hq' hN)) :=
  have w : F.op ⋙ spectra Z = spectra Y :=
    (rfl : _ = (F.toFunctor ⋙ Z.p).op ⋙ algSpec (CommRingCat.of k)).trans
      (congrArg (fun G : Y.obj ⥤ CommAlgCat k => G.op ⋙ algSpec (CommRingCat.of k)) F.w)
  have := hN.isQuasicoherent
  nonempty_pullback_ofBundle_iso F (isLineBundle_ofQuasicoherent @hq hN)
    (isLineBundle_ofQuasicoherent @hq' hN)
    (StackModule.heq_ofQuasicoherent_pullback F.op w @hq @hq' h N)

variable {U : P.left.Opens} (n : Γ(N, U))

/-- The inverse image of a section, at a point. -/
def inverseSection {a : Z.obj} (h : ⊤ ≤ (q (op a)).left ⁻¹ᵁ U) : (ofInvertible @hq hN).module a :=
  pullbackSectionHom (q (op a)).left N h n

theorem map_inverseSection {a b : Z.obj} (φ : a ⟶ b) (h : ⊤ ≤ (q (op a)).left ⁻¹ᵁ U)
    (h' : ⊤ ≤ (q (op b)).left ⁻¹ᵁ U) :
    (ofInvertible @hq hN).map φ (inverseSection @hq hN n h) = inverseSection @hq hN n h' :=
  have := hN.isQuasicoherent
  have hL := isLineBundle_ofQuasicoherent @hq hN
  map_eq_of_eq (M' := ofInvertible @hq hN) (M := ofBundle hL) rfl φ HEq.rfl HEq.rfl
    ((ofBundle_map hL φ (ofQuasicoherent_map @hq N φ.op) _).trans
      (carriedSection_pullbackComp _ N h h' n))

variable {n}

theorem span_inverseSection (hn : IsGenerator N n) {a : Z.obj}
    (h : ⊤ ≤ (q (op a)).left ⁻¹ᵁ U) :
    Submodule.span (Z.p.obj a) {inverseSection @hq hN n h} = ⊤ := by
  refine span_compHom (M := Γ((Scheme.Modules.pullback (q (op a)).left).obj N, ⊤)) (functions a)
    (bijective_functions a).2 {pullbackSectionHom (q (op a)).left N h n} (top_unique fun x _ => ?_)
  obtain ⟨r, hr⟩ := (hn.pullbackSection_of_le (q (op a)).left hN.isQuasicoherent h ⊤ le_rfl).2 x
  refine Submodule.mem_span_singleton.2 ⟨r, Eq.trans ?_ hr⟩
  exact congrArg (r • ·) (Scheme.Modules.res_self _).symm

/-- **The line of an invertible module with a generator over an open set** is trivial on the points
that lie there. -/
theorem nonempty_pullback_ofInvertible_iso_trivial (hn : IsGenerator N n)
    (F : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory) (h : ∀ a, ⊤ ≤ (q (op (F.obj a))).left ⁻¹ᵁ U) :
    Nonempty (((ofInvertible @hq hN).pullback F).Iso (trivial Y)) := by
  obtain ⟨e, he⟩ : ∃ e : ∀ a, (ofInvertible @hq hN).module (F.obj a),
      ∀ a, e a = inverseSection @hq hN n (h a) := ⟨_, fun _ => rfl⟩
  refine nonempty_pullback_iso_trivial _ F e (fun a => ?_) fun {a b} φ => ?_
  · rw [he, span_inverseSection @hq hN hn]
  · rw [he, he, map_inverseSection]

end LanglandsStatement.StackLine

end
