import Canon.ClassicalLanglands.StackLineBundle.Sections
import Canon.Lemmas.ClassicalLanglands.SquareRoot.PullbackComparisons
import Canon.Lemmas.ClassicalLanglands.SquareRoot.StackConst

/-!
# Line bundles from a scheme

The inverse image on a stack of a line bundle on a scheme is a line bundle. On a stack with a
universal object a module is determined by its value there.

## Main results

* `StatementNotions.isLineBundle_ofScheme`: line bundles from a scheme.
* `StatementNotions.nonempty_iso_iff_of_isTerminal`: stacks with a universal object.
-/

noncomputable section

universe u v v' w w'

open CategoryTheory Limits AlgebraicGeometry StackModule

namespace StatementNotions

open Scheme.Modules hiding pullback

section Functors

variable {C D E A : Type*} [Category* C] [Category* D] [Category* E] [Category* A]

/-- The unit law of inverse images, on an object. -/
private theorem hom_eq_of_unit {F H : C ⥤ D} {G : D ⥤ D} (α : F ⋙ G ≅ H) (ι : G ≅ 𝟭 D) (h : H = F)
    (w : α.inv ≫ Functor.whiskerLeft F ι.hom ≫ (Functor.rightUnitor F).hom = eqToHom h)
    {γ : H ≅ F} (hγ : γ = eqToIso h) {δ : G ≅ G} (hδ : δ = Iso.refl G) (M : C) :
    (α.app M ≪≫ γ.app M).hom = δ.hom.app (F.obj M) ≫ ι.hom.app (F.obj M) := by
  subst hγ hδ
  have h := congr(α.hom.app M ≫ ($w).app M)
  simp only [Functor.comp_obj, NatTrans.comp_app, Functor.id_obj, Functor.whiskerLeft_app,
    Functor.rightUnitor_hom_app, Category.comp_id, Iso.hom_inv_id_app_assoc, eqToHom_app] at h
  simp [h]

/-- The associative law of inverse images, on an object. -/
private theorem hom_eq_of_assoc {R : C ⥤ D} {Q : C ⥤ E} {P P' : C ⥤ A} {F : D ⥤ E} {G : E ⥤ A}
    {H : D ⥤ A} (α : Q ⋙ G ≅ P) (β : R ⋙ F ≅ Q) (γ : F ⋙ G ≅ H) (δ : R ⋙ H ≅ P') (h : P = P')
    (w : α.inv ≫ Functor.whiskerRight β.inv _ ≫ (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft _ γ.hom ≫ δ.hom = eqToHom h) {α' : P ≅ P} (hα : α' = Iso.refl P)
    {β' : Q ≅ Q} (hβ : β' = Iso.refl Q) {γ' : H ≅ H} (hγ : γ' = Iso.refl H) {δ' : P' ≅ P}
    (hδ : δ' = eqToIso h.symm) (M : C) :
    (δ.app M ≪≫ δ'.app M).hom = γ'.hom.app (R.obj M) ≫ γ.inv.app (R.obj M) ≫
      G.map (β.app M ≪≫ β'.app M).hom ≫ (α.app M ≪≫ α'.app M).hom := by
  subst hα hβ hγ hδ h
  have h := congr(($w).app M)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.whiskerLeft_app, Category.id_comp, eqToHom_refl, NatTrans.id_app] at h
  rw [← cancel_epi (γ.hom.app (R.obj M)), ← cancel_epi (G.map (β.inv.app M)),
    ← cancel_epi (α.inv.app M)]
  simp [h, ← Functor.map_comp_assoc]

end Functors

section Comparison

variable {S T U X : Scheme.{u}}

/-- The comparison map of an identity. -/
def identityMap {g : S ⟶ S} (hg : g = 𝟙 S) (N : S.Modules) :
    (Scheme.Modules.pullback g).obj N ⟶ N :=
  (pullbackCongr hg).hom.app N ≫ (pullbackId S).hom.app N

/-- The composite of two comparison maps. -/
def compositeMap {φ : S ⟶ T} {ψ : T ⟶ U} {χ : S ⟶ U} (hχ : χ = φ ≫ ψ) {N : U.Modules}
    {N' : T.Modules} {N'' : S.Modules} (l : (Scheme.Modules.pullback ψ).obj N ⟶ N')
    (l' : (Scheme.Modules.pullback φ).obj N' ⟶ N'') : (Scheme.Modules.pullback χ).obj N ⟶ N'' :=
  (pullbackCongr hχ).hom.app N ≫ (pullbackComp φ ψ).inv.app N ≫
    (Scheme.Modules.pullback φ).map l ≫ l'

/-- The comparison of inverse images along an identity. -/
theorem pullbackCompCongrIso_eq_identityMap {g : S ⟶ S} (hg : g = 𝟙 S) {p : S ⟶ X} (w : g ≫ p = p)
    (M : X.Modules) : (pullbackCompCongrIso w M).hom =
      identityMap hg ((Scheme.Modules.pullback p).obj M) := by
  subst hg
  exact hom_eq_of_unit (pullbackComp (𝟙 S) p) (pullbackId S) _ (pseudofunctor_right_unitality p) rfl
    rfl M

/-- The comparison of inverse images along a composite. -/
theorem pullbackCompCongrIso_eq_compositeMap {φ : S ⟶ T} {ψ : T ⟶ U} {χ : S ⟶ U} (hχ : χ = φ ≫ ψ)
    {p : S ⟶ X} {q : T ⟶ X} {r : U ⟶ X} (hp : φ ≫ q = p) (hq : ψ ≫ r = q) (w : χ ≫ r = p)
    (M : X.Modules) : (pullbackCompCongrIso w M).hom =
      compositeMap hχ (pullbackCompCongrIso hq M).hom (pullbackCompCongrIso hp M).hom := by
  subst hχ hq hp
  exact hom_eq_of_assoc (pullbackComp φ (ψ ≫ r)) (pullbackComp ψ r) (pullbackComp φ ψ)
    (pullbackComp (φ ≫ ψ) r) _ (pseudofunctor_associativity φ ψ r) rfl rfl rfl rfl M

end Comparison

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B}

/-- Modules on a stack with the same values and the same comparison maps are equal. -/
private theorem eq_of_map {L M : StackModule π} (h : L.obj = M.obj)
    (h' : ∀ {a b : Y} (f : a ⟶ b), HEq (L.map f) (M.map f)) : L = M := by
  cases L
  cases M
  dsimp only at h
  subst h
  congr 1
  funext a b f
  exact eq_of_heq (h' f)

/-- The inverse image of a module along the identity of a stack is the module. -/
private theorem pullback_id_eq (L : StackModule π) :
    @Eq (StackModule π) (L.pullback (𝟭 Y)) L :=
  eq_of_map rfl fun _ => HEq.rfl

section OfScheme

variable {X : Over B} {q : ∀ y, π.obj y ⟶ X}

/-- The comparison map of an inverse image as an isomorphism. -/
theorem pullbackComp_comp_pullbackCongr {a b : Y} (f : a ⟶ b)
    (h : CommaMorphism.left (π.map f ≫ q b) = CommaMorphism.left (q a)) (M : X.left.Modules) :
    ((pullbackComp (π.map f).left (q b).left).hom.app M ≫ (pullbackCongr h).hom.app M :
      (Scheme.Modules.pullback (π.map f).left).obj ((Scheme.Modules.pullback (q b).left).obj M) ⟶
        (Scheme.Modules.pullback (q a).left).obj M) =
      (pullbackCompCongrIso (show (π.map f).left ≫ (q b).left = (q a).left from h) M).hom := by
  have key {C : Type _} [Category C] {X Y Z : C} (e : X ≅ Y) (e' : Y ≅ Z) {f : X ⟶ Y} {g : Y ⟶ Z}
      (hf : e.hom = f) (hg : e'.hom = g) : f ≫ g = (e ≪≫ e').hom := by rw [Iso.trans_hom, hf, hg]
  exact (key (X := (Scheme.Modules.pullback (π.map f).left).obj
    ((Scheme.Modules.pullback (q b).left).obj M)) (Z := (Scheme.Modules.pullback (q a).left).obj M)
    ((pullbackComp (π.map f).left (q b).left).app M) ((pullbackCongr h).app M)
    (Iso.app_hom (pullbackComp (π.map f).left (q b).left) M)
    (Iso.app_hom (pullbackCongr h) M)).trans rfl

variable (hq : ∀ {a b} (f : a ⟶ b), π.map f ≫ q b = q a)

/-- The comparison map of an inverse image. -/
theorem ofQuasicoherent_map (M : X.left.Modules) [M.IsQuasicoherent] {a b : Y} (f : a ⟶ b) :
    (ofQuasicoherent q @hq M).map f = (pullbackCompCongrIso
      (congrArg CommaMorphism.left (hq f) : (π.map f).left ≫ (q b).left = (q a).left) M).hom :=
  pullbackComp_comp_pullbackCongr f _ M

/-- The inverse image along a map of stacks of a quasi-coherent module from a scheme is one. -/
theorem pullback_ofQuasicoherent {Z : Type w'} [Category.{v'} Z] (F : Z ⥤ Y)
    (hq' : ∀ {a b} (f : a ⟶ b), (F ⋙ π).map f ≫ q (F.obj b) = q (F.obj a)) (M : X.left.Modules)
    [M.IsQuasicoherent] : (ofQuasicoherent q @hq M).pullback F =
      ofQuasicoherent (π := F ⋙ π) (fun z => q (F.obj z)) @hq' M :=
  eq_of_map (funext fun _ => rfl) fun f => heq_of_eq
    ((ofQuasicoherent_map @hq M (F.map f)).trans (ofQuasicoherent_map @hq' M f).symm)

/-- The inverse image along a map of stacks of a module from a scheme is one. -/
theorem pullback_ofScheme {Z : Type w'} [Category.{v'} Z] (F : Z ⥤ Y)
    (hq' : ∀ {a b} (f : a ⟶ b), (F ⋙ π).map f ≫ q (F.obj b) = q (F.obj a)) (M : X.left.Modules) :
    (ofScheme q @hq M).pullback F = ofScheme (π := F ⋙ π) (fun z => q (F.obj z)) @hq' M :=
  pullback_ofQuasicoherent @hq F @hq' M.orZero

/-- The inverse image of a line bundle on a scheme is a line bundle. -/
theorem isLineBundle_ofScheme {M : X.left.Modules} (hM : IsLocallyFreeOfRank 1 M) :
    (ofScheme q @hq M).IsLineBundle := by
  have := hM.isVectorBundle.isQuasicoherent
  rw [ofScheme_eq q @hq M]
  exact ⟨fun _ => isLocallyFreeOfRank_one_pullback _ hM⟩

end OfScheme

/-- Modules on a stack with a universal object are isomorphic if their values there are. -/
theorem nonempty_iso_iff_of_isTerminal {L L' : StackModule π} {t : Y} (ht : IsTerminal t) :
    Nonempty (L ≅ L') ↔ Nonempty (L.obj t ≅ L'.obj t) :=
  ⟨fun ⟨e⟩ => ⟨isoApp e t⟩, fun ⟨e⟩ => by
    rw [← pullback_id_eq L, ← pullback_id_eq L']
    exact ⟨pullbackIsoOfPoint L L' (𝟭 Y) t ht.from (fun _ => ht.hom_ext _ _) e⟩⟩

end StatementNotions
