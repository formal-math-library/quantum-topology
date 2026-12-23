import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.AffineTransport
import Canon.Lemmas.MainEquivalence.MovingDivisors.BaseExtension
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PairAction

/-!
# Bundles on the inverse image of a family are a base change

Let `S ⟶ R` be a map of algebras.  Bundles on the inverse image over `R` of a family over `S` are
the bundles on the family over `R`-algebras.

## Main results

* `SatakeTheory.MainEquivalence.isPointEquivalence_extendBase`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite Limits
open ClassicalLanglands LanglandsStatement MainEquivalence DerivedGeometry
open AlgebraicGeometry.SchemeTorsor (MapOver)
open DerivedGeometry.ClassicalPrestack (FiberProductPoint)
open SatakeTheory.HeckeKernel

namespace SatakeTheory.MainEquivalence

/-- Maps of inverse images along isomorphisms come from maps. -/
theorem exists_comp_pullbackFst_eq {B : Scheme.{u}} {G Y Y' V V' : Over B} [GrpObj G]
    {P : SchemeTorsor G Y} {Q : SchemeTorsor G Y'} {f : Y' ⟶ Y} {l : V ⟶ Y} {l' : V' ⟶ Y'}
    [IsIso l'] {g : V' ⟶ V} (w : g ≫ l = l' ≫ f) (t : MapOver g (Q.pullback l') (P.pullback l)) :
    ∃ e : MapOver f Q P, t.hom ≫ P.pullbackFst l = Q.pullbackFst l' ≫ e.hom := by
  let r := MapOver.ofPullback Q l'
  have hr : r.hom ≫ r.inverse.hom = 𝟙 _ := by
    have := r.isIso_hom
    rw [← cancel_mono r.hom, Category.assoc, r.inverse_hom_comp, Category.comp_id, Category.id_comp]
  exact ⟨r.inverse.compOver (t.comp (.ofPullback P l)) ((IsIso.inv_comp_eq l').2 w),
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ t.hom ≫ P.pullbackFst l) hr).trans
      (Category.id_comp _))).symm⟩

/-- Maps of bundles that are equal have equal maps of torsors. -/
theorem torsor_hom_congr {k : CommRingCat.{u}} {S : CommAlgCat.{u} k} {U G : Over (Spec k)}
    [GrpObj G] {p : U ⟶ (algSpec k).obj (op S)} {A B : PartialBundle p G} {m n : A ⟶ B}
    (h : m = n) : m.torsor.hom = n.torsor.hom := h ▸ rfl

variable {k : Type u} [Field k] {S R : CommAlgCat.{u} k} {f : S ⟶ R}
  {U U' : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {p' : U' ⟶ (algSpec (.of k)).obj (op R)} {q : U' ⟶ U}
  (hq : IsPullback q p' p ((algSpec (.of k)).map f.op)) {G : Over (Spec (CommRingCat.of k))}
  [GrpObj G]

/-- Inverse images of the inverse image of a family are those of the family. -/
theorem isIso_familyPullbackLift {A : CommAlgCat.{u} k} (g : R ⟶ A) :
    IsIso (familyPullbackLift hq g) := by
  refine ⟨pullback.lift (pullback.fst p' _ ≫ q) (pullback.snd _ _) ?_, ?_, ?_⟩
  · rw [Category.assoc, hq.w, pullback.condition_assoc, op_comp, Functor.map_comp]
  · apply familyPullback_hom_ext
    · rw [Category.assoc, pullback.lift_fst, familyPullbackLift_fst, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, familyPullbackLift_snd, Category.id_comp]
  · apply familyPullback_hom_ext' hq
    · rw [Category.assoc, familyPullbackLift_fst, pullback.lift_fst, Category.id_comp]
    · rw [Category.assoc, familyPullbackLift_snd, pullback.lift_snd, Category.id_comp]

/-- Bundles on them are the same. -/
theorem isIso_pullbackFst_familyPullbackLift (A : PartialBundle p' G) :
    IsIso (A.torsor.pullbackFst (familyPullbackLift hq A.base)) :=
  have := isIso_familyPullbackLift hq A.base
  (MapOver.ofPullback A.torsor (familyPullbackLift hq A.base)).isIso_hom

variable {A B : PartialBundle p' G}

/-- Maps of bundles on the inverse image are determined by those on the family. -/
theorem extendMap_injective {m n : A ⟶ B}
    (h : PartialBundle.extendMap hq m = PartialBundle.extendMap hq n) : m = n := by
  have h₁ : m.map = n.map :=
    congrArg (fun z : A.extend hq ⟶ B.extend hq => PartialBundle.Hom.map z) h
  refine PartialBundle.Hom.ext h₁ ?_
  have h₂ := torsor_hom_congr h
  change (PartialBundle.extendTorsor hq m).hom = (PartialBundle.extendTorsor hq n).hom at h₂
  have := isIso_pullbackFst_familyPullbackLift hq B
  exact (cancel_epi (B.torsor.pullbackFst (familyPullbackLift hq B.base))).1
    ((PartialBundle.extendTorsor_hom_fst hq m).symm.trans ((congrArg (· ≫ _) h₂).trans
      (PartialBundle.extendTorsor_hom_fst hq n)))

/-- Maps of bundles on the family come from maps on the inverse image. -/
theorem exists_extendMap_eq {m : A.algebra ⟶ B.algebra} (h : A.base ≫ m = B.base)
    (hm : (f ≫ A.base) ≫ m = f ≫ B.base)
    (t : MapOver (familyPullbackMap p m hm) (B.torsor.pullback (familyPullbackLift hq B.base))
      (A.torsor.pullback (familyPullbackLift hq A.base))) :
    ∃ n : A ⟶ B, PartialBundle.extendMap hq n = ⟨m, hm, t⟩ := by
  have := isIso_familyPullbackLift hq B.base
  have := isIso_pullbackFst_familyPullbackLift hq A
  obtain ⟨e, he⟩ := exists_comp_pullbackFst_eq (familyPullbackLift_map hq m h hm) t
  refine ⟨⟨m, h, e⟩, PartialBundle.Hom.ext rfl ?_⟩
  exact (cancel_mono (A.torsor.pullbackFst (familyPullbackLift hq A.base))).1
    ((PartialBundle.extendTorsor_hom_fst hq ⟨m, h, e⟩).trans he.symm)

/-- Bundles on the family come from bundles on the inverse image. -/
theorem exists_mapOver_pullback {A : CommAlgCat.{u} k} (g : R ⟶ A)
    (T : SchemeTorsor G (familyPullback p (f ≫ g))) :
    ∃ T' : SchemeTorsor G (familyPullback p' g),
      Nonempty (MapOver (familyPullbackMap p (𝟙 A) (Category.comp_id (f ≫ g)))
        (T'.pullback (familyPullbackLift hq g)) T) :=
  have := isIso_familyPullbackLift hq g
  ⟨T.pullback (inv (familyPullbackLift hq g)),
    ⟨(MapOver.ofPullback _ (familyPullbackLift hq g)).compOver (.ofPullback T _)
      ((IsIso.hom_inv_id _).trans (familyPullbackMap_id p _).symm)⟩⟩

variable (G) in
/-- **Bundles on the inverse image of a family** are a base change. -/
theorem isPointEquivalence_extendBase : IsPointEquivalence (pairLift (p := partialBase)
    (q := ClassicalPrestack.ofFunctorMap (coyoneda.map f.op)) (extendBase hq G) partialBase
      (𝟙 _)) where
  bijective_map A B := by
    refine ⟨fun m n e => extendMap_injective hq (congrArg FiberProductPoint.Hom.fst e), fun φ => ?_⟩
    obtain ⟨⟨m, hm, t⟩, n, w⟩ := φ
    obtain rfl : m = n.val :=
      congrArg Subtype.val ((Category.comp_id _).symm.trans (w.trans (Category.id_comp _)))
    obtain ⟨μ, hμ⟩ := exists_extendMap_eq hq n.2 hm t
    exact ⟨μ, FiberProductPoint.Hom.ext hμ (CategoryOfElements.ext _ _ _
      (congrArg (fun z : A.extend hq ⟶ B.extend hq => PartialBundle.Hom.map z) hμ))⟩
  reachesPoints := reachesPoints_of_exists_hom fun x => by
    obtain ⟨⟨R', b, T⟩, ⟨R'', g⟩, i, hi⟩ := x
    have hR : R'' = R' := FiberProductPoint.base_eq (F := partialBase)
      (G := ClassicalPrestack.ofFunctorMap (coyoneda.map f.op)) ⟨⟨R', b, T⟩, ⟨R'', g⟩, i, hi⟩
    subst hR
    obtain ⟨hv, hb⟩ : i.hom.val = 𝟙 R'' ∧ b = f ≫ g := eq_of_isHomLift_id _ hi
    subst hb
    obtain ⟨T', ⟨t⟩⟩ := exists_mapOver_pullback hq g T
    exact ⟨⟨R'', g, T'⟩, ⟨⟨𝟙 R'', Category.comp_id _, t⟩, 𝟙 _,
      CategoryOfElements.ext _ _ _ (congrArg (· ≫ 𝟙 R'') hv.symm)⟩,
        IsHomLift.of_fac' _ _ _ rfl rfl (by simp; rfl)⟩

end SatakeTheory.MainEquivalence

end
