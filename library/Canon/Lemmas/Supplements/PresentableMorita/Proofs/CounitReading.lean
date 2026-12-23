/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.InfinityCat.BarContraction.FreeSection
import Canon.Lemmas.InfinityCat.AtomicObject
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.OppositeClasses
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.ArrowClasses
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.DualTriangles

/-!
# Objects with a left adjoint are atomic

Let the arrows of a marked space with one mark be the chains of an infinity-category `A`, with
opposite arrows, and let composition with a left adjoint of `r` be a functor that preserves small
colimits.  If the identity is atomic, then `r` is.

## Main results

* `Supplements.exists_counit_bijective_of_chains`: composition with the left adjoint of `r`
  gives a universal arrow.
* `Supplements.isAtomic_of_counit`: the target of such an arrow is atomic.
-/

universe w u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge InfinityCat SSet
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open CobordismLurie.HomotopyBicategory (edgeFunctor)
open HigherCat.AdmitsAdjoints

noncomputable section

namespace Supplements

/-- A vertex, as a point of the classifying diagram. -/
abbrev vertexPoint {A : SSet.{u}} (a : A _⦋0⦌) : ((classifyingDiagram A) _⦋0⦌) _⦋0⦌ :=
  (constantPoints A).app (op ⦋0⦌) a

section Functors

variable {Z Z' : SimplicialObject SSet.{u}} {hZ : IsSegalSpace Z} {hZ' : IsSegalSpace Z'}

/-- Levelwise weak equivalences of Segal spaces are fully faithful on homotopy categories. -/
theorem bijective_hoPoint_map (φ : Z ⟶ Z') (hφ : ∀ m, HigherCat.IsWeakEquivalence (φ.app m))
    (x y : HoPoint hZ) :
    Function.Bijective ((HoPoint.map (hZ := hZ) (hZ' := hZ') φ).map (X := x) (Y := y)) :=
  (isWeakEquivalence_mapSpace_map_of_levelwise φ hZ.1 hZ'.1 (fun _ => hφ _) _ _).bijective_mapπ₀

/-- Universal arrows correspond along fully faithful functors. -/
theorem exists_bijective_of_iso {T T' C D : Type*} [Category* T] [Category* T'] [Category* C]
    [Category* D] {G : T ⥤ C} (E : C ⥤ D) [E.Full] [E.Faithful] {K : T ⥤ T'} (F : T' ⥤ D) [F.Full]
    [F.Faithful] (L : G ⋙ E ≅ K ⋙ F) {x : C} {u : T'} (j : E.obj x ≅ F.obj u) {r : T}
    (h : ∃ ε : G.obj r ⟶ x, ∀ y, Function.Bijective fun f : y ⟶ r => G.map f ≫ ε) :
    ∃ ε : K.obj r ⟶ u, ∀ y, Function.Bijective fun f : y ⟶ r => K.map f ≫ ε := by
  obtain ⟨ε, hε⟩ := h
  refine ⟨F.preimage (L.inv.app r ≫ E.map ε ≫ j.hom), fun y => ?_⟩
  have e : F.map ∘ (fun f : y ⟶ r => K.map f ≫ F.preimage (L.inv.app r ≫ E.map ε ≫ j.hom)) =
      fun f => L.inv.app y ≫ E.map (G.map f ≫ ε) ≫ j.hom := by
    funext f
    have := L.inv.naturality f
    dsimp at this ⊢
    rw [F.map_comp, F.map_preimage, E.map_comp, reassoc_of% this, Category.assoc]
  refine (Function.Bijective.of_comp_iff' (f := F.map) ⟨F.map_injective, F.map_surjective⟩ _).1 ?_
  rw [e]
  exact (L.app y).homFromEquiv.bijective.comp (j.homToEquiv.bijective.comp
    (Function.Bijective.comp ⟨E.map_injective, E.map_surjective⟩ (hε y)))

end Functors

variable {Y : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u} [Subsingleton S]
  {σ : Y _⦋0⦌ ⟶ discreteSpace S} (h : IsMarked σ)

include h in
/-- **Composition with a left adjoint gives a universal arrow.**  Let the arrows of a marked space
with one mark be the chains of an infinity-category `A₁`, and let triangles be given by chains of
`A₂`.  If the first side of the triangle `P c` is `c` and the second side is the left adjoint of
`r`, then arrows to `r` are arrows from the long side to the identity. -/
theorem exists_counit_bijective_of_chains {A₁ A₂ : SSet.{u}} [Quasicategory A₁] [Quasicategory A₂]
    (m : classifyingDiagram A₂ ⟶ Y _⦋2⦌) (E : Y _⦋1⦌ ⟶ classifyingDiagram A₁)
    (hE : ∀ l, HigherCat.IsWeakEquivalence (E.app l)) {g₀₁ g₁₂ g₀₂ : A₂ ⟶ A₁}
    (h₀₁ : m ≫ Y.map (SimplexCategory.mkOfLe (n := 2) 0 (0 ⊔ 1) le_sup_left).op ≫ E =
      classifyingDiagramMap g₀₁)
    (h₁₂ : m ≫ Y.map (SimplexCategory.mkOfLe (n := 2) 1 (1 ⊔ 2) le_sup_left).op ≫ E =
      classifyingDiagramMap g₁₂)
    (h₀₂ : m ≫ Y.map (SimplexCategory.mkOfLe (n := 2) 0 (0 ⊔ 2) le_sup_left).op ≫ E =
      classifyingDiagramMap g₀₂)
    (P : A₁ ⟶ A₂) {ω : levelPoint Y 4} (hω : IsAdjunctionCell Y ω) (x : levelPoint Y 0)
    {l r u : A₁ _⦋0⦌}
    (hl : π₀.mk ((E.app (op ⦋0⦌)).app (op ⦋0⦌) (edgeOf Y ω 1 2)) = π₀.mk (vertexPoint l))
    (hr : π₀.mk ((E.app (op ⦋0⦌)).app (op ⦋0⦌) (edgeOf Y ω 2 3)) = π₀.mk (vertexPoint r))
    (hu : π₀.mk ((E.app (op ⦋0⦌)).app (op ⦋0⦌) (edgeOf Y x 0 0)) = π₀.mk (vertexPoint u))
    (e₀₁ : AreNaturallyEquivalent (P ≫ g₀₁) (𝟙 _))
    (e₁₂ : AreNaturallyEquivalent (P ≫ g₁₂) (SSet.const l)) :
    ∃ ε : hoObj ((P ≫ g₀₂).app _ r) ⟶ hoObj u, ∀ c : A₁ _⦋0⦌,
      Function.Bijective fun f : hoObj c ⟶ hoObj r =>
        (mapHomotopyCategory ((truncation 2).map (P ≫ g₀₂))).map f ≫ ε := by
  have s₁ : IsSegalSpace (classifyingDiagram A₁) :=
    (AdditionalLemmas.InfinityTwo.isCompleteSegalSpace_classifyingDiagram A₁).1
  have s₂ : IsSegalSpace (classifyingDiagram A₂) :=
    (AdditionalLemmas.InfinityTwo.isCompleteSegalSpace_classifyingDiagram A₂).1
  let p₁ := pointsFunctor s₁ (constantPoints A₁)
  let p₂ := pointsFunctor s₂ (constantPoints A₂)
  have : p₁.IsEquivalence := isEquivalence_pointsFunctor_constantPoints s₁
  let ho {A B : SSet.{u}} (f : A ⟶ B) := (SSet.hoFunctor.map f).toFunctor
  let t : SSet.hoFunctor.obj A₁ ⥤ HoPoint (h.isPinned.segal 2) := ho P ⋙ p₂ ⋙ HoPoint.map m
  let E' : HoPoint (h.isPinned.segal 1) ⥤ HoPoint s₁ := HoPoint.map E
  have : E'.Full := ⟨fun {a b} => (bijective_hoPoint_map E hE a b).2⟩
  have : E'.Faithful := ⟨fun {a b} _ _ e => (bijective_hoPoint_map E hE a b).1 e⟩
  have key (i j : Fin 3) {g : A₂ ⟶ A₁} (hg : m ≫ Y.map
      (SimplexCategory.mkOfLe (n := 2) i (i ⊔ j) le_sup_left).op ≫ E = classifyingDiagramMap g) :
      (t ⋙ edgeFunctor h i j) ⋙ E' = ho (P ≫ g) ⋙ p₁ := by
    have e₁ : (HoPoint.map m ⋙ edgeFunctor h i j) ⋙ E' =
        HoPoint.map (hZ := s₂) (hZ' := s₁) (classifyingDiagramMap g) := by
      rw [← hg, HoPoint.map_comp (hZ' := h.isPinned.segal 2),
        HoPoint.map_comp (hZ' := h.isPinned.segal 1)]
      rfl
    have e₂ := hoFunctor_map_comp_pointsFunctor (hZ := s₂) (hZ' := s₁) g (classifyingDiagramMap g)
      (constantPoints_naturality g)
    have e₃ : ho (P ≫ g) = ho P ⋙ ho g :=
      congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp P g)
    rw [e₃]
    exact (congrArg (fun F => ho P ⋙ p₂ ⋙ F) e₁).trans (congrArg (ho P ⋙ ·) e₂.symm)
  obtain ⟨jl⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := s₁) (p := ⟨_⟩) (q := ⟨_⟩) hl
  obtain ⟨jr⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := s₁) (p := ⟨_⟩) (q := ⟨_⟩) hr
  obtain ⟨ju⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := s₁) (p := ⟨_⟩) (q := ⟨_⟩) hu
  obtain ⟨i₀₁⟩ := e₀₁.nonempty_iso_hoFunctor
  obtain ⟨i₁₂⟩ := e₁₂.nonempty_iso_hoFunctor
  obtain ⟨κ⟩ := functorBar.nonempty_iso_mapHomotopyCategory_const (X := A₁) l
  have i : (t ⋙ edgeFunctor h 0 1) ⋙ E' ≅ p₁ := eqToIso (key 0 1 h₀₁) ≪≫
    Functor.isoWhiskerRight (i₀₁ ≪≫ eqToIso (congrArg Cat.Hom.toFunctor
      (SSet.hoFunctor.map_id A₁))) p₁ ≪≫ p₁.leftUnitor
  have : ((t ⋙ edgeFunctor h 0 1) ⋙ E').Full := Functor.Full.of_iso i.symm
  have : ((t ⋙ edgeFunctor h 0 1) ⋙ E').Faithful := Functor.Faithful.of_iso i.symm
  have : (t ⋙ edgeFunctor h 0 1).Full := Functor.Full.of_comp_faithful _ E'
  have : (t ⋙ edgeFunctor h 0 1).Faithful := Functor.Faithful.of_comp _ E'
  have s : t ⋙ edgeFunctor h 1 2 ≅ (Functor.const _).obj ⟨edgeOf Y ω 1 2⟩ :=
    Functor.fullyFaithfulCancelRight E' (eqToIso (key 1 2 h₁₂) ≪≫
      Functor.isoWhiskerRight (i₁₂ ≪≫ κ) p₁ ≪≫ Functor.constComp _ _ _ ≪≫
        (Functor.const _).mapIso jl.symm ≪≫ (Functor.constComp _ _ E').symm)
  have j : (t ⋙ edgeFunctor h 0 1).obj (hoObj r) ≅ ⟨edgeOf Y ω 2 3⟩ :=
    E'.preimageIso (i.app (hoObj r) ≪≫ jr.symm)
  obtain ⟨ε, hε⟩ := exists_bijective_of_iso (G := t ⋙ edgeFunctor h 0 2) E' (K := ho (P ≫ g₀₂)) p₁
    (eqToIso (key 0 2 h₀₂)) (x := ⟨edgeOf Y x 0 0⟩) (u := hoObj u) ju (r := hoObj r)
    (exists_counit_bijective t hω s j x)
  exact ⟨ε, fun c => hε (hoObj c)⟩

/-- **The source of a universal arrow to an atomic object is atomic**, with opposite arrows, for a
functor that preserves small colimits. -/
theorem isAtomic_of_counit {A : SSet.{u}} [Quasicategory A] {G : A ⟶ A}
    (hG : PreservesSmallColimits.{w} (SSet.opFunctor.map G)) {u r : A _⦋0⦌}
    (hu : IsAtomic.{w} (C := SSet.opFunctor.obj A) (opObjEquiv.symm u))
    (h : ∃ ε : hoObj (G.app _ r) ⟶ hoObj u, ∀ c : A _⦋0⦌, Function.Bijective
      fun f : hoObj c ⟶ hoObj r => (mapHomotopyCategory ((truncation 2).map G)).map f ≫ ε) :
    IsAtomic.{w} (C := SSet.opFunctor.obj A) (opObjEquiv.symm r) := by
  have : Quasicategory (SSet.opFunctor.obj A) := JoyalHorn.quasicategory_op
  obtain ⟨ε, hε⟩ := h
  obtain ⟨ε, rfl⟩ := TwoCells.exists_homMk_eq ε
  refine hu.of_bijective hG (HomotopyCategory.homMk (opEdge ε).toTruncated) fun y => ?_
  obtain ⟨c, rfl⟩ := opObjEquiv.symm.surjective y
  have key (f : Edge c r) (k : Edge (G.app _ c) u) :
      HomotopyCategory.homMk (opEdge ε).toTruncated ≫
          (mapHomotopyCategory ((truncation 2).map (SSet.opFunctor.map G))).map
            (HomotopyCategory.homMk (opEdge f).toTruncated) =
        HomotopyCategory.homMk (opEdge k).toTruncated ↔
      (mapHomotopyCategory ((truncation 2).map G)).map (HomotopyCategory.homMk f.toTruncated) ≫
        HomotopyCategory.homMk ε.toTruncated = HomotopyCategory.homMk k.toTruncated :=
    (TwoCells.nonempty_compStruct_iff (opEdge ε) (opEdge (f.map G)) (opEdge k)).symm.trans
      ((nonempty_compStruct_opEdge_iff _ _ _).trans (TwoCells.nonempty_compStruct_iff _ _ _))
  constructor
  · intro a b hab
    obtain ⟨a, rfl⟩ := TwoCells.exists_homMk_eq a
    obtain ⟨b, rfl⟩ := TwoCells.exists_homMk_eq b
    obtain ⟨a, rfl⟩ := exists_opEdge_eq a
    obtain ⟨b, rfl⟩ := exists_opEdge_eq b
    obtain ⟨k, hk⟩ := TwoCells.exists_homMk_eq ((mapHomotopyCategory ((truncation 2).map G)).map
      (HomotopyCategory.homMk a.toTruncated) ≫ HomotopyCategory.homMk ε.toTruncated)
    exact (homMk_opEdge_eq_iff a b).2 ((hε c).1 (hk.symm.trans
      ((key b k).1 (hab.symm.trans ((key a k).2 hk.symm))).symm))
  · intro k
    obtain ⟨k, rfl⟩ := TwoCells.exists_homMk_eq k
    obtain ⟨k, rfl⟩ := exists_opEdge_eq k
    obtain ⟨f, hf⟩ := (hε c).2 (HomotopyCategory.homMk k.toTruncated)
    obtain ⟨f, rfl⟩ := TwoCells.exists_homMk_eq f
    exact ⟨HomotopyCategory.homMk (opEdge f).toTruncated, (key f k).2 hf⟩

end Supplements

end
