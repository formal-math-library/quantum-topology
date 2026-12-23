/-
Webs with the ends of a joined word, modulo those that one of its words is cut off from.
-/
import Canon.Skein.Spider.TensorWord
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Clasped webs

Let `C` be a list of words and let `P s t` say that the word `t` is too small for `s`.  A web with
the ends of the joined word of `C` is a cut web when it factors, at one of the words `s`, through a
word that is too small for `s`.

* `Skein.PlanarWebCategory.cutWebs`: the cut webs.
* `Skein.PlanarWebCategory.finrank_quotient_cutWebs`: let a full and faithful functor have a
  retract `T s` of its value on every word `s` that no morphism from a word too small for `s`
  reaches, the rest of the value factoring through such words.  Then the webs modulo the cut ones
  have the dimension of the invariants of the tensor product of the `T s`.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe u v

namespace Skein.PlanarWebCategory

section Joined

variable {K : Type*} [CommRing K] {S : PlanarWebSignature}

/-- The word `s` between the joined words of `A` and `B`. -/
theorem tensor_flatten_eq (rel : S.Relations K) {A B C : List (List S.Colour)} {s : List S.Colour}
    (h : A ++ s :: B = C) : (⟨A.flatten⟩ : PlanarWebCategory S rel) ⊗ ⟨s⟩ ⊗ ⟨B.flatten⟩ =
      ⟨C.flatten⟩ := by
  subst h
  rw [List.flatten_append, List.flatten_cons]
  rfl

variable {rel : S.Relations K}

/-- The empty joined word on the left of a web. -/
theorem whiskerLeft_nil_comp_eqToHom {X : PlanarWebCategory S rel} {s : List S.Colour}
    {B : List (List S.Colour)} (f : X ⟶ ⟨s⟩ ⊗ ⟨B.flatten⟩) :
    (⟨([] : List (List S.Colour)).flatten⟩ : PlanarWebCategory S rel) ◁ f ≫
      eqToHom (tensor_flatten_eq rel (A := []) rfl) = f := by
  have h := leftUnitor_naturality f
  exact h.trans (Category.id_comp f)

/-- A joined word on the left of a web is its first word on the left of the others. -/
theorem whiskerLeft_cons_comp_eqToHom {X : PlanarWebCategory S rel} (a : List S.Colour)
    {s : List S.Colour} {A B : List (List S.Colour)} (f : X ⟶ ⟨s⟩ ⊗ ⟨B.flatten⟩) :
    (⟨(a :: A).flatten⟩ : PlanarWebCategory S rel) ◁ f ≫
      eqToHom (tensor_flatten_eq rel (A := a :: A) rfl) =
    (α_ (⟨a⟩ : PlanarWebCategory S rel) ⟨A.flatten⟩ X).hom ≫ (⟨a⟩ : PlanarWebCategory S rel) ◁
      ((⟨A.flatten⟩ : PlanarWebCategory S rel) ◁ f ≫ eqToHom (tensor_flatten_eq rel rfl)) := by
  change ((⟨a⟩ : PlanarWebCategory S rel) ⊗ ⟨A.flatten⟩) ◁ f ≫ _ = _
  rw [tensor_whiskerLeft, Category.assoc, Category.assoc, whiskerLeft_comp, whiskerLeft_eqToHom]
  refine congrArg _ (congrArg _ ?_)
  exact eqToHom_trans (congrArg mk (List.append_assoc a A.flatten _)).symm _

end Joined

variable {K : Type*} [Field K] {S : PlanarWebSignature}

/-- The webs with the ends of a joined word that factor, at one of the words `s`, through a word
that is too small for `s`. -/
def cutWebs (rel : S.Relations K) (P : List S.Colour → List S.Colour → Prop)
    (C : List (List S.Colour)) (X : PlanarWebCategory S rel) : Set (X ⟶ ⟨C.flatten⟩) :=
  {x | ∃ (A B : List (List S.Colour)) (s t : List S.Colour) (h : A ++ s :: B = C)
    (y : X ⟶ ⟨A.flatten⟩ ⊗ ⟨t⟩ ⊗ ⟨B.flatten⟩) (z : (⟨t⟩ : PlanarWebCategory S rel) ⟶ ⟨s⟩), P s t ∧
      x = y ≫ (⟨A.flatten⟩ : PlanarWebCategory S rel) ◁
        (z ▷ (⟨B.flatten⟩ : PlanarWebCategory S rel)) ≫ eqToHom (tensor_flatten_eq rel h)}

variable {rel : S.Relations K} {P : List S.Colour → List S.Colour → Prop}

theorem comp_mem_cutWebs {C : List (List S.Colour)} {X Y : PlanarWebCategory S rel} (u : X ⟶ Y)
    {w : Y ⟶ ⟨C.flatten⟩} (hw : w ∈ cutWebs rel P C Y) : u ≫ w ∈ cutWebs rel P C X := by
  obtain ⟨A, B, s, t, h, y, z, hst, rfl⟩ := hw
  exact ⟨A, B, s, t, h, u ≫ y, z, hst, (Category.assoc _ _ _).symm⟩

theorem comp_mem_span_cutWebs {C : List (List S.Colour)} {X Y : PlanarWebCategory S rel} (u : X ⟶ Y)
    {w : Y ⟶ ⟨C.flatten⟩} (hw : w ∈ Submodule.span K (cutWebs rel P C Y)) :
    u ≫ w ∈ Submodule.span K (cutWebs rel P C X) := by
  induction hw using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (comp_mem_cutWebs u hx)
  | zero => rw [Limits.comp_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [Preadditive.comp_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [Linear.comp_smul]; exact Submodule.smul_mem _ r hx

theorem whiskerLeft_mem_cutWebs (a : List S.Colour) {C : List (List S.Colour)}
    {X : PlanarWebCategory S rel} {w : X ⟶ ⟨C.flatten⟩} (hw : w ∈ cutWebs rel P C X) :
    (⟨a⟩ : PlanarWebCategory S rel) ◁ w ∈
      cutWebs rel P (a :: C) ((⟨a⟩ : PlanarWebCategory S rel) ⊗ X) := by
  obtain ⟨A, B, s, t, rfl, y, z, hst, rfl⟩ := hw
  refine ⟨a :: A, B, s, t, rfl, (⟨a⟩ : PlanarWebCategory S rel) ◁ y ≫ (α_ _ _ _).inv, z, hst, ?_⟩
  rw [whiskerLeft_cons_comp_eqToHom, Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_comp]

theorem whiskerLeft_mem_span_cutWebs (a : List S.Colour) {C : List (List S.Colour)}
    {X : PlanarWebCategory S rel} {w : X ⟶ ⟨C.flatten⟩}
    (hw : w ∈ Submodule.span K (cutWebs rel P C X)) :
    (⟨a⟩ : PlanarWebCategory S rel) ◁ w ∈
      Submodule.span K (cutWebs rel P (a :: C) ((⟨a⟩ : PlanarWebCategory S rel) ⊗ X)) := by
  induction hw using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (whiskerLeft_mem_cutWebs a hx)
  | zero => rw [MonoidalPreadditive.whiskerLeft_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [MonoidalPreadditive.whiskerLeft_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [MonoidalLinear.whiskerLeft_smul]; exact Submodule.smul_mem _ r hx

/-- The webs from a word to itself that factor through a word that is too small for it. -/
def lowerEnds (rel : S.Relations K) (P : List S.Colour → List S.Colour → Prop)
    (s : List S.Colour) : Set ((⟨s⟩ : PlanarWebCategory S rel) ⟶ ⟨s⟩) :=
  {x | ∃ (t : List S.Colour) (u : (⟨s⟩ : PlanarWebCategory S rel) ⟶ ⟨t⟩)
    (v : (⟨t⟩ : PlanarWebCategory S rel) ⟶ ⟨s⟩), P s t ∧ x = u ≫ v}

theorem whiskerRight_mem_span_cutWebs {s : List S.Colour} (C : List (List S.Colour))
    {x : (⟨s⟩ : PlanarWebCategory S rel) ⟶ ⟨s⟩} (hx : x ∈ Submodule.span K (lowerEnds rel P s)) :
    x ▷ (⟨C.flatten⟩ : PlanarWebCategory S rel) ∈ Submodule.span K
      (cutWebs rel P (s :: C) ((⟨s⟩ : PlanarWebCategory S rel) ⊗ ⟨C.flatten⟩)) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t, u, v, hst, rfl⟩ := hx
    refine Submodule.subset_span ⟨[], C, s, t, rfl, u ▷ _, v, hst, ?_⟩
    rw [whiskerLeft_nil_comp_eqToHom, comp_whiskerRight]
  | zero => rw [MonoidalPreadditive.zero_whiskerRight]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [MonoidalPreadditive.add_whiskerRight]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [MonoidalLinear.smul_whiskerRight]; exact Submodule.smul_mem _ r hx

/-- The endomorphism `e s` at every word `s` of a joined word. -/
def atWords (e : ∀ s, (⟨s⟩ : PlanarWebCategory S rel) ⟶ ⟨s⟩) :
    ∀ C : List (List S.Colour), (⟨C.flatten⟩ : PlanarWebCategory S rel) ⟶ ⟨C.flatten⟩
  | [] => 𝟙 _
  | s :: C => e s ⊗ₘ atWords e C

theorem id_sub_atWords_mem_span_cutWebs {e : ∀ s, (⟨s⟩ : PlanarWebCategory S rel) ⟶ ⟨s⟩}
    (he : ∀ s, 𝟙 _ - e s ∈ Submodule.span K (lowerEnds rel P s)) :
    ∀ C, 𝟙 _ - atWords e C ∈ Submodule.span K (cutWebs rel P C ⟨C.flatten⟩)
  | [] => by
    rw [atWords, sub_self]
    exact Submodule.zero_mem _
  | s :: C => by
    have h1 : (𝟙 _ - e s) ▷ (⟨C.flatten⟩ : PlanarWebCategory S rel) =
        𝟙 _ ▷ (⟨C.flatten⟩ : PlanarWebCategory S rel) -
          e s ▷ (⟨C.flatten⟩ : PlanarWebCategory S rel) :=
      (tensorRight (⟨C.flatten⟩ : PlanarWebCategory S rel)).map_sub
    have h2 : (⟨s⟩ : PlanarWebCategory S rel) ◁ (𝟙 _ - atWords e C) =
        (⟨s⟩ : PlanarWebCategory S rel) ◁ 𝟙 _ - (⟨s⟩ : PlanarWebCategory S rel) ◁ atWords e C :=
      (tensorLeft (⟨s⟩ : PlanarWebCategory S rel)).map_sub
    have h : (𝟙 ((⟨s⟩ : PlanarWebCategory S rel) ⊗ ⟨C.flatten⟩) - (e s ⊗ₘ atWords e C)) =
        (𝟙 _ - e s) ▷ (⟨C.flatten⟩ : PlanarWebCategory S rel) +
          e s ▷ (⟨C.flatten⟩ : PlanarWebCategory S rel) ≫
            (⟨s⟩ : PlanarWebCategory S rel) ◁ (𝟙 _ - atWords e C) := by
      rw [h1, h2, tensorHom_def, id_whiskerRight, whiskerLeft_id, Preadditive.comp_sub,
        Category.comp_id]
      abel
    exact h ▸ Submodule.add_mem _ (whiskerRight_mem_span_cutWebs C (he s)) (comp_mem_span_cutWebs _
      (whiskerLeft_mem_span_cutWebs s (id_sub_atWords_mem_span_cutWebs he C)))

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]

section Top

variable (F : PlanarWebCategory S rel ⥤ D) [F.Monoidal] {T : List S.Colour → D}
  (π : ∀ s, F.obj ⟨s⟩ ⟶ T s) (ι : ∀ s, T s ⟶ F.obj ⟨s⟩)

/-- The projections `π s` at the words `s` of a joined word. -/
def topProj : ∀ C : List (List S.Colour), F.obj ⟨C.flatten⟩ ⟶ tensorWord T C
  | [] => η F
  | s :: C => δ F ⟨s⟩ ⟨C.flatten⟩ ≫ (π s ⊗ₘ topProj C)

/-- The inclusions `ι s` at the words `s` of a joined word. -/
def topIncl : ∀ C : List (List S.Colour), tensorWord T C ⟶ F.obj ⟨C.flatten⟩
  | [] => ε F
  | s :: C => (ι s ⊗ₘ topIncl C) ≫ μ F ⟨s⟩ ⟨C.flatten⟩

variable {F π ι}

theorem topIncl_topProj (h : ∀ s, ι s ≫ π s = 𝟙 (T s)) :
    ∀ C, topIncl F ι C ≫ topProj F π C = 𝟙 (tensorWord T C)
  | [] => Functor.Monoidal.ε_η F
  | s :: C => by
    change ((ι s ⊗ₘ topIncl F ι C) ≫ μ F ⟨s⟩ ⟨C.flatten⟩) ≫
      δ F ⟨s⟩ ⟨C.flatten⟩ ≫ (π s ⊗ₘ topProj F π C) = 𝟙 (T s ⊗ tensorWord T C)
    rw [Category.assoc, Functor.Monoidal.μ_δ_assoc, tensorHom_comp_tensorHom, h,
      topIncl_topProj h C, id_tensorHom_id]

theorem map_atWords {e : ∀ s, (⟨s⟩ : PlanarWebCategory S rel) ⟶ ⟨s⟩}
    (he : ∀ s, F.map (e s) = π s ≫ ι s) :
    ∀ C, F.map (atWords e C) = topProj F π C ≫ topIncl F ι C
  | [] => (F.map_id _).trans (Functor.Monoidal.η_ε F).symm
  | s :: C => by
    change F.map (e s ⊗ₘ atWords e C) = (δ F ⟨s⟩ ⟨C.flatten⟩ ≫ (π s ⊗ₘ topProj F π C)) ≫
      (ι s ⊗ₘ topIncl F ι C) ≫ μ F ⟨s⟩ ⟨C.flatten⟩
    rw [Functor.Monoidal.map_tensor, he, map_atWords he C, Category.assoc,
      tensorHom_comp_tensorHom_assoc]

variable [Preadditive D] [MonoidalPreadditive D]

theorem map_whiskerRight_topProj {s t : List S.Colour} {z : (⟨t⟩ : PlanarWebCategory S rel) ⟶ ⟨s⟩}
    (h : F.map z ≫ π s = 0) (C : List (List S.Colour)) :
    F.map (z ▷ (⟨C.flatten⟩ : PlanarWebCategory S rel)) ≫ topProj F π (s :: C) = 0 := by
  change F.map (z ▷ (⟨C.flatten⟩ : PlanarWebCategory S rel)) ≫
    δ F ⟨s⟩ ⟨C.flatten⟩ ≫ (π s ⊗ₘ topProj F π C) = 0
  rw [← δ_natural_left_assoc, tensorHom_def, ← comp_whiskerRight_assoc, h,
    MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero]

theorem map_whiskerLeft_topProj {C : List (List S.Colour)} {X : PlanarWebCategory S rel}
    {w : X ⟶ ⟨C.flatten⟩} (h : F.map w ≫ topProj F π C = 0) (s : List S.Colour) :
    F.map ((⟨s⟩ : PlanarWebCategory S rel) ◁ w) ≫ topProj F π (s :: C) = 0 := by
  change F.map ((⟨s⟩ : PlanarWebCategory S rel) ◁ w) ≫
    δ F ⟨s⟩ ⟨C.flatten⟩ ≫ (π s ⊗ₘ topProj F π C) = 0
  rw [← δ_natural_right_assoc, tensorHom_def', ← whiskerLeft_comp_assoc, h,
    MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp, Limits.comp_zero]

theorem map_topProj_eq_zero
    (h0 : ∀ s t (_ : P s t) (v : (⟨t⟩ : PlanarWebCategory S rel) ⟶ ⟨s⟩), F.map v ≫ π s = 0)
    {C : List (List S.Colour)} {X : PlanarWebCategory S rel} {w : X ⟶ ⟨C.flatten⟩}
    (hw : w ∈ cutWebs rel P C X) : F.map w ≫ topProj F π C = 0 := by
  obtain ⟨A, B, s, t, rfl, y, z, hst, rfl⟩ := hw
  rw [F.map_comp, Category.assoc]
  suffices h : F.map ((⟨A.flatten⟩ : PlanarWebCategory S rel) ◁
      (z ▷ (⟨B.flatten⟩ : PlanarWebCategory S rel)) ≫ eqToHom (tensor_flatten_eq rel rfl)) ≫
      topProj F π (A ++ s :: B) = 0 by rw [h, Limits.comp_zero]
  clear y
  induction A with
  | nil =>
    rw [whiskerLeft_nil_comp_eqToHom]
    exact map_whiskerRight_topProj (h0 s t hst z) B
  | cons a A ih =>
    rw [whiskerLeft_cons_comp_eqToHom, F.map_comp, Category.assoc]
    have h := map_whiskerLeft_topProj ih a
    exact (congrArg _ h).trans Limits.comp_zero

variable (F π) [Linear K D] [F.Additive] [F.Linear K]

/-- The tensor that a functor gives to a web with the ends of a joined word, with the projections
`π s` at its words `s`. -/
def toTop (C : List (List S.Colour)) :
    (𝟙_ (PlanarWebCategory S rel) ⟶ ⟨C.flatten⟩) →ₗ[K] (𝟙_ D ⟶ tensorWord T C) where
  toFun w := ε F ≫ F.map w ≫ topProj F π C
  map_add' u w := by simp
  map_smul' r w := by simp

variable {F π}

/-- Let a full and faithful functor split an object `T s` off its value on every word `s`, such that
no morphism from a word too small for `s` reaches `T s` and the rest factors through such words.
Then the webs with the ends of a joined word modulo the cut ones have the dimension of the
invariants of the tensor product of the `T s`. -/
theorem finrank_quotient_cutWebs [F.Full] [F.Faithful] (h : ∀ s, ι s ≫ π s = 𝟙 (T s))
    (h0 : ∀ s t (_ : P s t) (v : (⟨t⟩ : PlanarWebCategory S rel) ⟶ ⟨s⟩), F.map v ≫ π s = 0)
    (h1 : ∀ s, 𝟙 (⟨s⟩ : PlanarWebCategory S rel) - F.preimage (π s ≫ ι s) ∈
      Submodule.span K (lowerEnds rel P s)) (C : List (List S.Colour)) :
    Module.finrank K ((𝟙_ (PlanarWebCategory S rel) ⟶ ⟨C.flatten⟩) ⧸
      Submodule.span K (cutWebs rel P C (𝟙_ (PlanarWebCategory S rel)))) =
      Module.finrank K (𝟙_ D ⟶ tensorWord T C) := by
  have hker : Submodule.span K (cutWebs rel P C (𝟙_ (PlanarWebCategory S rel))) =
      (toTop F π C).ker := by
    refine le_antisymm (Submodule.span_le.2 fun w hw => ?_) fun w hw => ?_
    · change ε F ≫ F.map w ≫ topProj F π C = 0
      rw [map_topProj_eq_zero h0 hw, Limits.comp_zero]
    · have hw' : ε F ≫ F.map w ≫ topProj F π C = 0 := hw
      have hw0 : F.map w ≫ topProj F π C = 0 := by
        rw [← cancel_epi (ε F), hw', Limits.comp_zero]
      have hw1 : w ≫ atWords (fun s => F.preimage (π s ≫ ι s)) C = 0 := by
        refine F.map_injective ?_
        rw [F.map_comp, map_atWords (fun s => F.map_preimage _), reassoc_of% hw0, Limits.zero_comp,
          F.map_zero]
      have hw2 : w = w ≫ (𝟙 _ - atWords (fun s => F.preimage (π s ≫ ι s)) C) := by
        rw [Preadditive.comp_sub, hw1, sub_zero, Category.comp_id]
      rw [hw2]
      exact comp_mem_span_cutWebs w (id_sub_atWords_mem_span_cutWebs h1 C)
  have hrange : Function.Surjective (toTop F π C) := fun g => by
    refine ⟨F.preimage (η F ≫ g ≫ topIncl F ι C), ?_⟩
    change ε F ≫ F.map _ ≫ topProj F π C = g
    rw [F.map_preimage, Category.assoc, Category.assoc, topIncl_topProj h,
      Functor.Monoidal.ε_η_assoc, Category.comp_id]
  exact ((Submodule.quotEquivOfEq _ _ hker).trans
    ((toTop F π C).quotKerEquivOfSurjective hrange)).finrank_eq

end Top

end Skein.PlanarWebCategory
