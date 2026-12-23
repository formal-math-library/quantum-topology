import Canon.Lemmas.EtaleDuality.ClosedSite
import Canon.Lemmas.StatementNotions.WebsterWilliamson.SmallSite.ConstantSections
import Canon.Lemmas.StatementNotions.WebsterWilliamson.SmallSite.GluingData
import Mathlib.CategoryTheory.Filtered.FinallySmall

/-!
# Sections of inverse images of abelian étale sheaves

Let `π : Y ⟶ X` be a morphism of schemes and `F` an abelian étale sheaf on `X`. The inverse image of
`F` is the sheaf of a left Kan extension, whose values are filtered colimits. So its sections are
locally inverse images of sections of `F`, and the inverse image of a section vanishes only where
the section vanishes.

## Main definitions

* `WebsterWilliamson.SmallSite.inverseImage π F`: the inverse image of `F`.
* `WebsterWilliamson.SmallSite.pullSection π s`: the inverse image of a section `s` of `F`.

## Main results

* `WebsterWilliamson.SmallSite.exists_map_pullSection_eq`: locally every section is an inverse
  image.
* `WebsterWilliamson.SmallSite.vanishesNear_pullSection_iff`: the points near which the inverse
  image of a section vanishes.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Scheme

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace WebsterWilliamson.SmallSite

variable {X Y : Scheme.{u}} (π : Y ⟶ X)

instance (W : Y.Etaleᵒᵖ) : FinallySmall.{u} (CostructuredArrow π.etaleBaseChange.op W) :=
  have : FinallySmall.{u} (StructuredArrow W.unop π.etaleBaseChange)ᵒᵖ := inferInstance
  finallySmall_of_final_of_finallySmall
    (structuredArrowOpEquivalence π.etaleBaseChange W.unop).functor

/-- Every étale presheaf of abelian groups has an inverse image. -/
instance (P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) :
    π.etaleBaseChange.op.HasPointwiseLeftKanExtension P := fun W ↦
  have : HasColimitsOfShape (CostructuredArrow π.etaleBaseChange.op W) AddCommGrpCat.{u} :=
    hasColimitsOfShape_of_finallySmall.{u} _ _
  inferInstanceAs (HasColimit _)

section

variable {P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}} {L : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}}
  (η : P ⟶ π.etaleBaseChange.op ⋙ L) [L.IsLeftKanExtension η] {T : Y.Etale}

/-- Every section of the inverse image presheaf comes from a section. -/
theorem exists_map_unit_eq (z : L.obj (op T)) : ∃ (U : X.Etale) (a : T ⟶ π.etaleBaseChange.obj U)
    (s : P.obj (op U)), L.map a.op (η.app (op U) s) = z := by
  have : PreservesColimitsOfShape (CostructuredArrow π.etaleBaseChange.op (op T))
      (forget AddCommGrpCat.{u}) := FinallySmall.preservesColimitsOfShape_of_isFiltered.{u} _ _
  obtain ⟨i, s, rfl⟩ := Concrete.isColimit_exists_rep _
    (Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension L η (op T)) z
  exact ⟨i.left.unop, i.hom.unop, s, rfl⟩

/-- A section that vanishes in the inverse image presheaf vanishes on a neighbourhood. -/
theorem exists_map_eq_zero {U : X.Etale} {a : T ⟶ π.etaleBaseChange.obj U} {s : P.obj (op U)}
    (h : L.map a.op (η.app (op U) s) = 0) : ∃ (U' : X.Etale) (k : U' ⟶ U)
      (b : T ⟶ π.etaleBaseChange.obj U'), b ≫ π.etaleBaseChange.map k = a ∧ P.map k.op s = 0 := by
  have : PreservesColimitsOfShape (CostructuredArrow π.etaleBaseChange.op (op T))
      (forget AddCommGrpCat.{u}) := FinallySmall.preservesColimitsOfShape_of_isFiltered.{u} _ _
  let i : CostructuredArrow π.etaleBaseChange.op (op T) := CostructuredArrow.mk a.op
  obtain ⟨j, f, hf⟩ := ((Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension L η
    (op T)).eq_iff' (i := i) s 0).1 (h.trans (map_zero _).symm)
  exact ⟨j.left.unop, f.left.unop, j.hom.unop, congrArg Quiver.Hom.unop (CostructuredArrow.w f),
    hf.trans (map_zero _)⟩

end

/-- The inverse image of an abelian étale sheaf. -/
abbrev inverseImage (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    Sheaf Y.smallEtaleTopology AddCommGrpCat.{u} :=
  (π.etaleInverseImage AddCommGrpCat.{u}).obj F

variable {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} {T : Y.Etale} {U : X.Etale}

/-- The inverse images of the sections of an abelian étale sheaf. -/
def pullSection :
    F.obj.obj (op U) →+ (inverseImage π F).obj.obj (op (π.etaleBaseChange.obj U)) :=
  ((π.etaleBaseChange.op.lanUnit.app F.obj).app (op U) ≫
    (toSheafify Y.smallEtaleTopology _).app _).hom

variable {π}

/-- Inverse images of sections are compatible with restriction. -/
theorem pullSection_map {U' : X.Etale} (k : U' ⟶ U) (s : F.obj.obj (op U)) :
    pullSection π (F.obj.map k.op s) =
      (inverseImage π F).obj.map (π.etaleBaseChange.map k).op (pullSection π s) :=
  NatTrans.naturality_apply (π.etaleBaseChange.op.lanUnit.app F.obj ≫
    Functor.whiskerLeft π.etaleBaseChange.op (toSheafify Y.smallEtaleTopology _)) k.op s

/-- Locally, every section of an inverse image is the inverse image of a section. -/
theorem exists_map_pullSection_eq (d : (inverseImage π F).obj.obj (op T)) (x : T.left) :
    ∃ (S : Y.Etale) (a : S ⟶ T) (U : X.Etale) (s : F.obj.obj (op U))
      (b : S ⟶ π.etaleBaseChange.obj U), x ∈ Set.range a.left ∧
        (inverseImage π F).obj.map b.op (pullSection π s) =
          (inverseImage π F).obj.map a.op d := by
  let L := π.etaleBaseChange.op.lan.obj F.obj
  let τ : L ⟶ (inverseImage π F).obj := toSheafify Y.smallEtaleTopology L
  have : Presheaf.IsLocallySurjective Y.smallEtaleTopology τ :=
    inferInstanceAs (Presheaf.IsLocallySurjective _ (toSheafify Y.smallEtaleTopology L))
  obtain ⟨S, a, ⟨l, hl⟩, hx⟩ := (ComplementaryLemmas.mem_smallEtaleTopology_iff _).1
    (Presheaf.imageSieve_mem Y.smallEtaleTopology τ d) x
  obtain ⟨U, b, s, rfl⟩ := exists_map_unit_eq π (π.etaleBaseChange.op.lanUnit.app F.obj) l
  exact ⟨S, a, U, s, b, hx, (NatTrans.naturality_apply τ b.op _).symm.trans hl⟩

/-- The inverse image of a section vanishes near a point if and only if the section vanishes near
the image of the point. -/
theorem vanishesNear_pullSection_iff {s : F.obj.obj (op U)} {x : (π.etaleBaseChange.obj U).left} :
    VanishesNear (pullSection π s) x ↔ VanishesNear s (pullback.fst U.hom π x) := by
  let L := π.etaleBaseChange.op.lan.obj F.obj
  let τ : L ⟶ (inverseImage π F).obj := toSheafify Y.smallEtaleTopology L
  constructor
  · rintro ⟨T, b, h, x, rfl⟩
    have : Presheaf.IsLocallyInjective Y.smallEtaleTopology τ :=
      inferInstanceAs (Presheaf.IsLocallyInjective _ (toSheafify Y.smallEtaleTopology L))
    let η := π.etaleBaseChange.op.lanUnit.app F.obj
    have hl : τ.app (op T) (L.map b.op (η.app (op U) s)) = τ.app (op T) 0 :=
      (NatTrans.naturality_apply τ b.op _).trans (h.trans (map_zero _).symm)
    obtain ⟨S, a, ha, x, rfl⟩ := (ComplementaryLemmas.mem_smallEtaleTopology_iff _).1
      (Presheaf.equalizerSieve_mem Y.smallEtaleTopology τ _ 0 hl) x
    have h₁ : L.map (a ≫ b).op (η.app (op U) s) = 0 := by
      rw [op_comp, L.map_comp]
      exact ha.trans (map_zero _)
    obtain ⟨U', k, b', hb, hk⟩ := exists_map_eq_zero π η h₁
    refine ⟨U', k, hk, pullback.fst U'.hom π (b'.left x), ?_⟩
    refine congr($((EtaleDuality.isPullback_etaleBaseChange π k).w) (b'.left x)).symm.trans ?_
    exact congr(pullback.fst U.hom π (($hb).left x))
  · rintro ⟨U', k, hk, y, hy⟩
    obtain ⟨z, hz, -⟩ := exists_preimage_of_isPullback
      (EtaleDuality.isPullback_etaleBaseChange π k) x y hy.symm
    exact ⟨_, π.etaleBaseChange.map k, by rw [← pullSection_map, hk, map_zero], z, hz⟩

end WebsterWilliamson.SmallSite
