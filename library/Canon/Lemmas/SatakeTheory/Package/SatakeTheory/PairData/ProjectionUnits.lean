import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.JetInvarianceSpaces
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ProjectionUnitSections
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PairData.ProjectionUnitLaws

/-!
# The projections of a product of smooth spaces

For the external products of D-modules on smooth spaces `J` and `A` the inverse image along the
second projection is the external product with the functions on `J`, and the inverse image along the
first one is the external product with the functions on `A`.

## Main results

* `LanglandsSatake.hasSndSectionUnit_sndHom`, `LanglandsSatake.hasFstSectionUnit_fstHom`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

open SmoothSpace

attribute [local instance] sectionsAlgebra smooth_prod

section Functors

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

/-- Changing the first argument of a functor of two variables. -/
theorem exists_iso_obj {F : C ⥤ D ⥤ E} {G : D ⥤ E} {X Y : C} (a : G ≅ F.obj X) (φ : X ≅ Y) :
    ∃ b : G ≅ F.obj Y, ∀ N, b.hom.app N = a.hom.app N ≫ (F.map φ.hom).app N :=
  ⟨a ≪≫ F.mapIso φ, fun _ => rfl⟩

/-- Changing the second argument of a functor of two variables. -/
theorem exists_hom_flip_obj {F : C ⥤ D ⥤ E} {G : C ⥤ E} {X Y : D} (a : G ⟶ F.flip.obj X)
    (φ : X ⟶ Y) : ∃ b : G ⟶ F.flip.obj Y, ∀ M, b.app M = a.app M ≫ (F.obj M).map φ :=
  ⟨a ≫ F.flip.map φ, fun _ => rfl⟩

end Functors

variable {k : Type u} [Field k] [CharZero k]

namespace Internal

section Over

variable {X Y Z : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom]
  (p : Z ⟶ X) (q : Z ⟶ Y) {F : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Y) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Z)}
  (hF : F = Functor.curry.obj ((modulePullback p).prod (modulePullback q) ⋙ tensorModules Z))
  (P : ∀ M N, DModulePairing p q M N ((F.obj M).obj N))
  (hP : ∀ M N, HEq (P M N) (pairingOfMaps (transferUnit p M) (transferUnit q N)))

include hF hP

/-- The inverse image along the second map is the external product with the functions. -/
theorem exists_leftUnit {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (φ : structureModule X ≅ M) {U : X.left.Opens} (hU : ⊤ ≤ p.left ⁻¹ᵁ U) {m : DSections M U}
    (hm : φ.hom.val.app (op U) (oneSection X U) = m) :
    ∃ lam : modulePullback q ≅ F.obj M,
      ∀ (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) (V : Y.left.Opens)
        (n : DSections N V), Carries q (lam.hom.app N) n ((P _ N).app U V m n) := by
  subst hF
  obtain ⟨lam, h⟩ := exists_iso_obj (pairLeftUnit p q) φ
  refine ⟨lam, fun N V n => ?_⟩
  rw [eq_of_heq (hP _ N), h]
  exact carries_pairLeftUnit p q φ.hom (le_top.trans hU) n hm

/-- The inverse image along the first map is the external product with the functions. -/
theorem exists_rightUnit {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (φ : structureModule Y ⟶ N) {V : Y.left.Opens} (hV : ⊤ ≤ q.left ⁻¹ᵁ V) {n : DSections N V}
    (hn : φ.val.app (op V) (oneSection Y V) = n) :
    ∃ kap : modulePullback p ⟶ F.flip.obj N,
      ∀ (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (U : X.left.Opens)
        (m : DSections M U), Carries p (kap.app M) m ((P M _).app U V m n) := by
  subst hF
  obtain ⟨kap, h⟩ := exists_hom_flip_obj (pairRightUnit p q).hom φ
  refine ⟨kap, fun M U m => ?_⟩
  rw [eq_of_heq (hP M _), h]
  exact carries_pairRightUnit p q φ (le_top.trans hV) m hn

end Over

section Product

variable (J A : SmoothSpace k) {Z : Over (Spec (CommRingCat.of k))} [Smooth Z.hom]
  (hZ : Z = (J.toOver ⨯ A.toOver)) {p : Z ⟶ J.toOver}
  (hp : HEq p (prod.fst : J.toOver ⨯ A.toOver ⟶ _)) {q : Z ⟶ A.toOver}
  (hq : HEq q (prod.snd : J.toOver ⨯ A.toOver ⟶ _))
  {F : J.Modules ⥤ A.Modules ⥤ SheafOfModules.{u} (differentialOperatorSheaf Z)}
  (hF : HEq F (externalProduct J.toOver A.toOver))

include hZ hp hq hF

omit [CharZero k] in
/-- The external product, with the product of the spaces written in another way. -/
theorem eq_curry_of_heq_externalProduct :
    F = Functor.curry.obj ((modulePullback p).prod (modulePullback q) ⋙ tensorModules Z) := by
  subst hZ
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq hq
  obtain rfl := eq_of_heq hF
  exact externalProduct_eq

/-- The pairing of the external product, with the product of the spaces written in another way. -/
theorem heq_pairingOfMaps_of_heq
    {P : ∀ (M : J.Modules) (N : A.Modules), DModulePairing p q M N ((F.obj M).obj N)}
    (hP : ∀ M N, HEq (P M N) (externalPairing J.toOver A.toOver M N)) (M : J.Modules)
    (N : A.Modules) : HEq (P M N) (pairingOfMaps (transferUnit p M) (transferUnit q N)) := by
  subst hZ
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq hq
  obtain rfl := eq_of_heq hF
  exact (hP M N).trans (externalPairing_heq M N)

end Product

section Spaces

variable {J A Z : SmoothSpace k} (q : Z ⟶ J) (p : Z ⟶ A) {F : J.Modules ⥤ A.Modules ⥤ Z.Modules}
  (hF : F = Functor.curry.obj ((modulePullback q.map).prod (modulePullback p.map) ⋙
    tensorModules Z.toOver))
  {q' : Z.toOver ⟶ J.toOver} {p' : Z.toOver ⟶ A.toOver} (hq : q.map = q') (hp : p.map = p')
  (P : ∀ (M : J.Modules) (N : A.Modules), DModulePairing q' p' M N ((F.obj M).obj N))
  (hP : ∀ M N, HEq (P M N) (pairingOfMaps (transferUnit q.map M) (transferUnit p.map N)))

include hF hq hp hP

/-- The inverse image along the second map is the external product with the functions. -/
theorem hasSndSectionUnit : HasSndSectionUnit P p := by
  subst hq hp
  exact exists_leftUnit q.map p.map hF P hP (transferPullbackEvalIso (toPoint J).map).symm
    (U := (toPoint J).map.left ⁻¹ᵁ ⊤) (fun _ _ => trivial)
    (transferPullbackEvalIso_inv_one (toPoint J).map le_rfl)

/-- The inverse image along the first map is the external product with the functions. -/
theorem hasFstSectionUnit : HasFstSectionUnit P q := by
  subst hq hp
  exact exists_rightUnit q.map p.map hF P hP (transferPullbackEvalIso (toPoint A).map).inv
    (V := (toPoint A).map.left ⁻¹ᵁ ⊤) (fun _ _ => trivial)
    (transferPullbackEvalIso_inv_one (toPoint A).map le_rfl)

end Spaces

end Internal

open Internal

/-- The first projection of a product of smooth spaces. -/
abbrev fstHom (X Y : SmoothSpace k) : X.prod Y ⟶ X :=
  ⟨prod.fst, by
    rw [← Over.prodLeftIsoPullback_hom_fst]
    infer_instance⟩

/-- **The inverse image along the second projection is the external product with the functions.** -/
theorem hasSndSectionUnit_sndHom (J A : SmoothSpace k) :
    HasSndSectionUnit (Z := ((smoothExternalSystem k).tensor.obj J).obj A)
      (F := (smoothExternalSystem k).ext J A) (a := prod.fst) (b := prod.snd)
      (fun M N => externalPairing J.toOver A.toOver M N) (sndHom J A) :=
  hasSndSectionUnit (Z := ((smoothExternalSystem k).tensor.obj J).obj A) (fstHom J A) (sndHom J A)
    (F := (smoothExternalSystem k).ext J A)
    (eq_curry_of_heq_externalProduct J A rfl HEq.rfl HEq.rfl HEq.rfl) rfl rfl
    (fun M N => externalPairing J.toOver A.toOver M N)
    (heq_pairingOfMaps_of_heq J A (Z := (((smoothExternalSystem k).tensor.obj J).obj A).toOver)
      (F := (smoothExternalSystem k).ext J A) rfl HEq.rfl HEq.rfl HEq.rfl fun _ _ => HEq.rfl)

/-- **The inverse image along the first projection is the external product with the functions.** -/
theorem hasFstSectionUnit_fstHom (J A : SmoothSpace k) :
    HasFstSectionUnit (Z := ((smoothExternalSystem k).tensor.obj J).obj A)
      (F := (smoothExternalSystem k).ext J A) (a := prod.fst) (b := prod.snd)
      (fun M N => externalPairing J.toOver A.toOver M N) (fstHom J A) :=
  hasFstSectionUnit (Z := ((smoothExternalSystem k).tensor.obj J).obj A) (fstHom J A) (sndHom J A)
    (F := (smoothExternalSystem k).ext J A)
    (eq_curry_of_heq_externalProduct J A rfl HEq.rfl HEq.rfl HEq.rfl) rfl rfl
    (fun M N => externalPairing J.toOver A.toOver M N)
    (heq_pairingOfMaps_of_heq J A (Z := (((smoothExternalSystem k).tensor.obj J).obj A).toOver)
      (F := (smoothExternalSystem k).ext J A) rfl HEq.rfl HEq.rfl HEq.rfl fun _ _ => HEq.rfl)

end SatakePackage.LanglandsSatake

end
