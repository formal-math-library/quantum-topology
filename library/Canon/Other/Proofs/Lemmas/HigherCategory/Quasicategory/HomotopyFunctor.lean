import Canon.Other.Proofs.HigherCategory.Quasicategory.Basic
import Canon.Other.Proofs.Lemmas.HigherCategory.Kan.PathGroupoid
import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal

/-!
# Functors of homotopy categories of quasicategories

A map of quasicategories induces a functor of homotopy categories, a homotopy a natural
transformation, which is an isomorphism if the homotopy is invertible. So a categorical
equivalence induces an equivalence of homotopy categories.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet.Truncated (HomotopyCategory₂)

universe u

namespace SSet

/-- The homotopy category of a quasicategory. -/
abbrev HoCat (X : SSet.{u}) : Type u :=
  HomotopyCategory₂ ((truncation 2).obj X)

namespace HoCat

variable {X Y Z : SSet.{u}}

/-- A vertex as an object of the homotopy category. -/
abbrev obj (x : X _⦋0⦌) : HoCat X := ⟨x⟩

variable [Quasicategory X] [Quasicategory Y] [Quasicategory Z]

/-- The class of an edge. -/
abbrev cls {x y : X _⦋0⦌} (e : Edge x y) : obj x ⟶ obj y :=
  HomotopyCategory₂.homMk e.toTruncated

theorem exists_cls_eq {x y : X _⦋0⦌} (c : obj x ⟶ obj y) : ∃ e : Edge x y, cls e = c :=
  let ⟨e, he⟩ := HomotopyCategory₂.homMk_surjective c
  ⟨Edge.ofTruncated e, he⟩

theorem cls_comp {x y z : X _⦋0⦌} {a : Edge x y} {b : Edge y z} {c : Edge x z}
    (h : Edge.CompStruct a b c) : cls a ≫ cls b = cls c :=
  h.toTruncated.homotopyCategory₂_fac

theorem cls_id (x : X _⦋0⦌) : cls (Edge.id x) = 𝟙 (obj x) := rfl

/-- The functor of homotopy categories induced by a map. -/
def map (f : X ⟶ Y) : HoCat X ⥤ HoCat Y where
  obj a := obj (f.app _ a.pt)
  map {a b} := Quotient.lift
    (fun e : Truncated.Edge a.pt b.pt ↦ cls ((Edge.ofTruncated e).map f))
    (fun e e' h ↦ by
      obtain ⟨h⟩ := h
      have := cls_comp ((Edge.CompStruct.ofTruncated (e₀₁ := Edge.ofTruncated e)
        (e₁₂ := Edge.id b.pt) (e₀₂ := Edge.ofTruncated e') h).map f)
      erw [Edge.map_id, cls_id, Category.comp_id] at this
      exact this)
  map_id a := (congrArg cls (Edge.map_id _ f)).trans (cls_id _)
  map_comp {a b c} g h := by
    obtain ⟨g, rfl⟩ := exists_cls_eq g
    obtain ⟨h, rfl⟩ := exists_cls_eq h
    obtain ⟨k, hk⟩ := exists_cls_eq (cls g ≫ cls h)
    rw [← hk]
    exact (cls_comp ((Edge.CompStruct.ofTruncated (e₀₁ := g) (e₁₂ := h) (e₀₂ := k)
      (.ofHomotopyCategory₂Fac hk.symm)).map f)).symm

/-- The functor of a composite. -/
noncomputable def mapComp (f : X ⟶ Y) (g : Y ⟶ Z) : map (f ≫ g) ≅ map f ⋙ map g :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {a b} c ↦ by
    obtain ⟨e, rfl⟩ := exists_cls_eq c
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The functor of the identity. -/
noncomputable def mapId : map (𝟙 X) ≅ 𝟭 (HoCat X) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {a b} c ↦ by
    obtain ⟨e, rfl⟩ := exists_cls_eq c
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The natural transformation given by a homotopy. -/
noncomputable def homotopyNatTrans {f g : X ⟶ Y} (H : Homotopy f g) : map f ⟶ map g where
  app a := cls (H.track a.pt)
  naturality {a b} c := by
    obtain ⟨e, rfl⟩ := exists_cls_eq c
    let ι : Edge (X := Δ[1]) (stdSimplex.obj₀Equiv.symm 0) (stdSimplex.obj₀Equiv.symm 1) :=
      Edge.mk (stdSimplex.objMk₁ 1) (by
        ext k : 1; fin_cases k; rfl) (by ext k : 1; fin_cases k; rfl)
    let p {x y : X _⦋0⦌} {s t : (Δ[1] : SSet.{u}) _⦋0⦌} (e : Edge x y) (d : Edge s t) :
        Edge (X := X ⊗ Δ[1]) (x, s) (y, t) :=
      Edge.mk (e.edge, d.edge) (Prod.ext e.src_eq d.src_eq) (Prod.ext e.tgt_eq d.tgt_eq)
    let c₀ : Edge.CompStruct (p e (.id _)) (p (.id _) ι) (p e ι) :=
      Edge.CompStruct.mk ((Edge.CompStruct.compId e).simplex, (Edge.CompStruct.idComp ι).simplex)
        (Prod.ext (Edge.CompStruct.compId e).d₂ (Edge.CompStruct.idComp ι).d₂)
        (Prod.ext (Edge.CompStruct.compId e).d₀ (Edge.CompStruct.idComp ι).d₀)
        (Prod.ext (Edge.CompStruct.compId e).d₁ (Edge.CompStruct.idComp ι).d₁)
    let c₁ : Edge.CompStruct (p (.id _) ι) (p e (.id _)) (p e ι) :=
      Edge.CompStruct.mk ((Edge.CompStruct.idComp e).simplex, (Edge.CompStruct.compId ι).simplex)
        (Prod.ext (Edge.CompStruct.idComp e).d₂ (Edge.CompStruct.compId ι).d₂)
        (Prod.ext (Edge.CompStruct.idComp e).d₀ (Edge.CompStruct.compId ι).d₀)
        (Prod.ext (Edge.CompStruct.idComp e).d₁ (Edge.CompStruct.compId ι).d₁)
    have hf : ∀ {m : SimplexCategoryᵒᵖ} (w : X.obj m),
        H.h.app m (ι₀.app m w) = f.app m w := fun {m} w ↦
      ConcreteCategory.congr_hom (NatTrans.congr_app H.h₀ m) w
    have hg : ∀ {m : SimplexCategoryᵒᵖ} (w : X.obj m),
        H.h.app m (ι₁.app m w) = g.app m w := fun {m} w ↦
      ConcreteCategory.congr_hom (NatTrans.congr_app H.h₁ m) w
    have e₀ : ((p e (.id (stdSimplex.obj₀Equiv.symm 0))).map H.h).edge = (e.map f).edge :=
      (congrArg (H.h.app _) (Prod.ext rfl (stdSimplex.ext _ _ fun k ↦ by
        fin_cases k <;> rfl))).trans (hf e.edge)
    have e₁ : ((p e (.id (stdSimplex.obj₀Equiv.symm 1))).map H.h).edge = (e.map g).edge :=
      (congrArg (H.h.app _) (Prod.ext rfl (stdSimplex.ext _ _ fun k ↦ by
        fin_cases k <;> rfl))).trans (hg e.edge)
    let d : Edge (f.app _ a.pt) (g.app _ b.pt) := ((p e ι).map H.h).ofEq
      ((congrArg (H.h.app _) (Prod.ext rfl (by ext k : 1; fin_cases k; rfl))).trans (hf a.pt))
      ((congrArg (H.h.app _) (Prod.ext rfl (by ext k : 1; fin_cases k; rfl))).trans (hg b.pt))
    have t₀ : Edge.CompStruct (e.map f) (H.track b.pt) d := (c₀.map H.h).ofEq e₀ rfl rfl
    have t₁ : Edge.CompStruct (H.track a.pt) (e.map g) d := (c₁.map H.h).ofEq rfl e₁ rfl
    exact (cls_comp t₀).trans (cls_comp t₁).symm

theorem isIso_homotopyNatTrans {f g : X ⟶ Y} {H : Homotopy f g} (hH : H.IsInvertible) :
    IsIso (homotopyNatTrans H) := by
  have : ∀ a, IsIso ((homotopyNatTrans H).app a) := fun a ↦ by
    obtain ⟨I⟩ := hH a.pt
    exact ⟨cls I.inv, cls_comp I.homInvId, cls_comp I.invHomId⟩
  exact NatIso.isIso_of_isIso_app _

end HoCat

open HoCat in
/-- A categorical equivalence induces an equivalence of homotopy categories. -/
theorem IsCategoricalEquivalence_o.isEquivalence_map {X Y : SSet.{u}}
    [Quasicategory X] [Quasicategory Y] {f : X ⟶ Y}
    (hf : IsCategoricalEquivalence_o f) : (HoCat.map f).IsEquivalence := by
  obtain ⟨g, ⟨η, hη⟩, ε, hε⟩ := hf
  have := isIso_homotopyNatTrans hη
  have := isIso_homotopyNatTrans hε
  exact (CategoryTheory.Equivalence.mk (HoCat.map f) (HoCat.map g)
    (mapId.symm ≪≫ asIso (homotopyNatTrans η) ≪≫ mapComp f g)
    ((mapComp g f).symm ≪≫ asIso (homotopyNatTrans ε) ≪≫ mapId)).isEquivalence_functor

end SSet
