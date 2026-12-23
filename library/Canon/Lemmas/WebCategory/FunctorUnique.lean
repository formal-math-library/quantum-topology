/-
Monoidal functors on planar webs are determined by their values on the pieces.
-/
import Canon.Lemmas.WebCategory.Bends
import Canon.Lemmas.WebCategory.WordIsoAppend
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Monoidal functors on planar webs are determined by their values on pieces

Every web is a composite of layers with one cup, cap or vertex.  So two linear monoidal functors on
a category of planar webs are isomorphic, as monoidal functors, as soon as their values on the
strands are identified and their values on the cups, the caps and the vertices correspond.

## Main definitions

* `Skein.PlanarWebCategory.piece`: a cup, a cap or a vertex as a morphism.
* `Skein.PlanarWebCategory.comparison`: the comparison of the values of two functors on a word.
* `Skein.PlanarWebCategory.IsNaturalAt`: the comparison is natural at a morphism.

## Main results

* `Skein.PlanarWebCategory.hom_induction`: every morphism is made from pieces.
* `Skein.PlanarWebCategory.exists_iso_of_pieces`: the isomorphism of the two functors.
-/

open CategoryTheory MonoidalCategory PresentedBicategory

namespace Skein.PlanarWebCategory

open PlanarWebSignature Functor.LaxMonoidal Functor.OplaxMonoidal

universe u v w

variable {K : Type u} [CommRing K] {S : PlanarWebSignature} {rel : S.Relations K}

/-- The boundary words of a web whose first upper strand is bent down on the left. -/
theorem bend_mem {a : S.Colour} {x w : List S.Colour} {m : S.Diagram K}
    (hm : m ∈ webSpan K x (a :: w)) :
    PresentedBicategory.whisk K [S.dual a] [] m * layer K [] (.cap (S.dual a)) w ∈
      webSpan K (S.dual a :: x) w :=
  mul_mem_cells (y := S.dual a :: a :: w) (whisk_mem_webSpan _ _ hm (by simp) (by simp))
    (layer_mem_webSpan (by simp [Piece.dom, S.dual_dual]) (by simp [Piece.cod]))

variable (rel) in
/-- A cup, a cap or a vertex as a morphism of webs. -/
def piece (p : S.Piece) : (⟨p.dom⟩ : PlanarWebCategory S rel) ⟶ ⟨p.cod⟩ :=
  homMk (layer K [] p []) (ι_mem_cells ⟨rfl, rfl, (List.append_nil _).symm, List.append_nil _⟩)

/-- A property of morphisms that is kept by composites and additional strands holds for a web if it
holds for the pieces in its layers. -/
theorem layerProd_induction {P : ∀ {X Y : PlanarWebCategory S rel}, (X ⟶ Y) → Prop}
    (hid : ∀ X, P (𝟙 X)) (hcomp : ∀ {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z), P f → P g → P (f ≫ g))
    (hl : ∀ (X) {Y Z} (f : Y ⟶ Z), P f → P (X ◁ f))
    (hr : ∀ {Y Z} (f : Y ⟶ Z) (X), P f → P (f ▷ X)) {d : List S.Layer}
    (hd : ∀ l ∈ d, P (piece rel l.2.1)) {x y : List S.Colour} (h : S.IsWeb x y d) :
    P (homMk (rel := rel) (s := ⟨x⟩) (t := ⟨y⟩) (layerProd K d) (prod_mem_cells h)) := by
  induction d generalizing x with
  | nil =>
    obtain rfl := isDiag_nil_iff.1 h
    exact hid _
  | cons l d ih =>
    obtain ⟨-, -, rfl, h₂⟩ := isDiag_cons_iff.1 h
    have h₁ : (⟨l.1⟩ ◁ piece rel l.2.1) ▷ ⟨l.2.2⟩ = homMk (rel := rel)
        (s := ⟨l.1 ++ l.2.1.dom ++ l.2.2⟩) (t := ⟨l.1 ++ l.2.1.cod ++ l.2.2⟩)
        (layer K l.1 l.2.1 l.2.2) (ι_mem_cells ⟨rfl, rfl, rfl, rfl⟩) :=
      Hom₂.mk_congr (by simp [layer])
    refine hcomp (homMk (layer K l.1 l.2.1 l.2.2) (ι_mem_cells ⟨rfl, rfl, rfl, rfl⟩)) _
      (h₁ ▸ hr _ ⟨l.2.2⟩ (hl ⟨l.1⟩ _ (hd l List.mem_cons_self))) (ih (fun l hl => hd l ?_) h₂)
    exact List.mem_cons_of_mem _ hl

/-- **Every morphism of webs is made from pieces**: a property of morphisms that holds for the
pieces and is kept by sums, multiples, composites and additional strands holds for all of them. -/
theorem hom_induction {P : ∀ {X Y : PlanarWebCategory S rel}, (X ⟶ Y) → Prop}
    (hid : ∀ X, P (𝟙 X)) (hcomp : ∀ {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z), P f → P g → P (f ≫ g))
    (hl : ∀ (X) {Y Z} (f : Y ⟶ Z), P f → P (X ◁ f))
    (hr : ∀ {Y Z} (f : Y ⟶ Z) (X), P f → P (f ▷ X)) (hzero : ∀ X Y, P (0 : X ⟶ Y))
    (hadd : ∀ {X Y} (f g : X ⟶ Y), P f → P g → P (f + g))
    (hsmul : ∀ {X Y} (c : K) (f : X ⟶ Y), P f → P (c • f)) (hp : ∀ p, P (piece rel p))
    {X Y : PlanarWebCategory S rel} (f : X ⟶ Y) : P f := by
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
  change P (homMk m hm)
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    exact layerProd_induction hid hcomp hl hr (fun l _ => hp l.2.1) hd
  | zero => exact hzero _ _
  | add a b ha hb h₁ h₂ => exact hadd _ _ h₁ h₂
  | smul c a ha h => exact hsmul c _ h

variable {C : Type v} [Category.{w} C] [MonoidalCategory C] (F F' : PlanarWebCategory S rel ⥤ C)
  [F.Monoidal] [F'.Monoidal] {f : S.Colour → C} (e : ∀ c, F.obj (ofColour rel c) ≅ f c)
  (e' : ∀ c, F'.obj (ofColour rel c) ≅ f c)

/-- The comparison of the values of two functors on a word, given by identifications of their values
on the strands. -/
def comparison (X : PlanarWebCategory S rel) : F.obj X ≅ F'.obj X :=
  wordIso F e X.word ≪≫ (wordIso F' e' X.word).symm

/-- The comparison on the empty word. -/
theorem ε_comparison : ε F ≫ (comparison F F' e e' (𝟙_ _)).hom = ε F' :=
  Functor.Monoidal.ε_η_assoc F (ε F')

/-- The comparison on two words side by side. -/
theorem μ_comparison (X Y : PlanarWebCategory S rel) :
    μ F X Y ≫ (comparison F F' e e' (X ⊗ Y)).hom =
      ((comparison F F' e e' X).hom ⊗ₘ (comparison F F' e e' Y).hom) ≫ μ F' X Y := by
  have h : μ F X Y ≫ (wordIso F e (X.word ++ Y.word)).hom = _ := wordIso_append F e Y.word X.word
  have h' : μ F' X Y ≫ (wordIso F' e' (X.word ++ Y.word)).hom = _ :=
    wordIso_append F' e' Y.word X.word
  have h₁ : (tensorWordAppend f X.word Y.word).hom ≫ (wordIso F' e' (X.word ++ Y.word)).inv =
      ((wordIso F' e' X.word).inv ⊗ₘ (wordIso F' e' Y.word).inv) ≫ μ F' X Y := by
    rw [Iso.comp_inv_eq, Category.assoc, h', tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id,
      Iso.inv_hom_id, id_tensorHom_id, Category.id_comp]
  change μ F X Y ≫ (wordIso F e (X.word ++ Y.word)).hom ≫ (wordIso F' e' (X.word ++ Y.word)).inv = _
  rw [reassoc_of% h, h₁, tensorHom_comp_tensorHom_assoc]
  rfl

/-- The comparison on a strand. -/
theorem comparison_ofColour (c : S.Colour) :
    (comparison F F' e e' (ofColour rel c)).hom = (e c).hom ≫ (e' c).inv := by
  have key (G : PlanarWebCategory S rel ⥤ C) [G.Monoidal] (a : ∀ c, G.obj (ofColour rel c) ≅ f c) :
      (wordIso G a [c]).hom = (a c).hom ≫ (ρ_ _).inv := by
    have h : δ G (ofColour rel c) (𝟙_ _) ≫ G.obj (ofColour rel c) ◁ η G =
        (ρ_ (G.obj (ofColour rel c))).inv := by
      rw [Functor.OplaxMonoidal.right_unitality G (ofColour rel c)]
      exact ((congrArg (· ≫ _) (G.map_id _)).trans (Category.id_comp _)).symm
    change δ G (ofColour rel c) (𝟙_ _) ≫ ((a c).hom ⊗ₘ η G) = _
    rw [tensorHom_def', reassoc_of% h, rightUnitor_inv_naturality]
    rfl
  refine (Iso.comp_inv_eq (wordIso F' e' [c])).2 ((key F e).trans ?_)
  refine Eq.trans ?_ (congrArg (((e c).hom ≫ (e' c).inv) ≫ ·) (key F' e')).symm
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg ((e c).hom ≫ ·) (Iso.inv_hom_id_assoc _ _).symm

variable {F F' e e'} in
/-- The comparison on two words side by side, in coordinates. -/
theorem comparison_tensor {X Y : PlanarWebCategory S rel} {A B : C} {i : F.obj X ≅ A}
    {i' : F'.obj X ≅ A} {j : F.obj Y ≅ B} {j' : F'.obj Y ≅ B}
    (hX : (comparison F F' e e' X).hom = i.hom ≫ i'.inv)
    (hY : (comparison F F' e e' Y).hom = j.hom ≫ j'.inv) :
    (comparison F F' e e' (X ⊗ Y)).hom = ((Functor.Monoidal.μIso F X Y).symm ≪≫ (i ⊗ᵢ j)).hom ≫
      ((Functor.Monoidal.μIso F' X Y).symm ≪≫ (i' ⊗ᵢ j')).inv := by
  refine (cancel_epi (μ F X Y)).1 ((μ_comparison F F' e e' X Y).trans ?_)
  rw [hX, hY]
  simp

/-- The comparison is natural at the morphism `g`. -/
def IsNaturalAt {X Y : PlanarWebCategory S rel} (g : X ⟶ Y) : Prop :=
  F.map g ≫ (comparison F F' e e' Y).hom = (comparison F F' e e' X).hom ≫ F'.map g

variable {F F' e e'} {X Y Z : PlanarWebCategory S rel}

/-- The comparison is natural at a morphism with the same values in coordinates. -/
theorem IsNaturalAt.of_coordinates {g : X ⟶ Y} {A B : C} {i : F.obj X ≅ A} {i' : F'.obj X ≅ A}
    {j : F.obj Y ≅ B} {j' : F'.obj Y ≅ B} (hX : (comparison F F' e e' X).hom = i.hom ≫ i'.inv)
    (hY : (comparison F F' e e' Y).hom = j.hom ≫ j'.inv)
    (h : i.inv ≫ F.map g ≫ j.hom = i'.inv ≫ F'.map g ≫ j'.hom) : IsNaturalAt F F' e e' g := by
  rw [IsNaturalAt, hX, hY, Category.assoc, ← cancel_mono j'.hom, ← cancel_epi i.inv]
  simpa using h

/-- Composites. -/
theorem IsNaturalAt.comp {g : X ⟶ Y} {h : Y ⟶ Z} (hg : IsNaturalAt F F' e e' g)
    (hh : IsNaturalAt F F' e e' h) : IsNaturalAt F F' e e' (g ≫ h) := by
  rw [IsNaturalAt, F.map_comp, F'.map_comp, Category.assoc, hh, reassoc_of% (show _ = _ from hg)]

/-- Strands on the left. -/
theorem IsNaturalAt.whiskerLeft {g : Y ⟶ Z} (hg : IsNaturalAt F F' e e' g)
    (X : PlanarWebCategory S rel) : IsNaturalAt F F' e e' (X ◁ g) := by
  refine (cancel_epi (μ F X Y)).1 ?_
  rw [← μ_natural_right_assoc, μ_comparison, reassoc_of% μ_comparison, ← μ_natural_right,
    ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
    Category.id_comp, Category.comp_id, show F.map g ≫ _ = _ from hg]

/-- Strands on the right. -/
theorem IsNaturalAt.whiskerRight {g : X ⟶ Y} (hg : IsNaturalAt F F' e e' g)
    (Z : PlanarWebCategory S rel) : IsNaturalAt F F' e e' (g ▷ Z) := by
  refine (cancel_epi (μ F X Z)).1 ?_
  rw [← μ_natural_left_assoc, μ_comparison, reassoc_of% μ_comparison, ← μ_natural_left,
    ← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
    Category.id_comp, Category.comp_id, show F.map g ≫ _ = _ from hg]

/-- A web is natural if all the pieces in its layers are. -/
theorem isNaturalAt_layerProd {d : List S.Layer} {x y : List S.Colour} (h : S.IsWeb x y d)
    (hd : ∀ l ∈ d, IsNaturalAt F F' e e' (piece rel l.2.1)) : IsNaturalAt F F' e e'
      (homMk (rel := rel) (s := ⟨x⟩) (t := ⟨y⟩) (layerProd K d) (prod_mem_cells h)) :=
  layerProd_induction (P := fun g => IsNaturalAt F F' e e' g) (fun X => by simp [IsNaturalAt])
    (fun f g hf hg => hf.comp hg) (fun X _ _ f hf => hf.whiskerLeft X)
    (fun f X hf => hf.whiskerRight X) hd h

/-- The comparison is natural at a morphism that is given by another combination of diagrams. -/
theorem IsNaturalAt.of_diagEq {X Y : PlanarWebCategory S rel} {m m' : S.Diagram K}
    {hm : m ∈ webSpan K X.word Y.word} (h : IsNaturalAt F F' e e' (homMk m hm))
    (h' : DiagEq rel X.word Y.word m m') :
    IsNaturalAt F F' e e' (homMk m' h'.mem_right : X ⟶ Y) := by
  have h₁ : (homMk m hm : X ⟶ Y) = homMk m' h'.mem_right := h'.mk_eq
  exact h₁ ▸ h

/-- The comparison is natural at a vertex if it is at the web of the vertex to its word of legs. -/
theorem IsNaturalAt.of_legs {v : S.Vertex} {y : List S.Colour} (hy : S.legs v = y)
    {hm : layer K [] (.vertex v) [] ∈ webSpan K [] y}
    (h : IsNaturalAt F F' e e' (homMk (rel := rel) (s := ⟨[]⟩) (t := ⟨y⟩) _ hm)) :
    IsNaturalAt F F' e e' (piece rel (.vertex v)) := by
  subst hy
  exact h

/-- The comparison is natural at a turned vertex if it is at the vertex. -/
theorem IsNaturalAt.turn {v : S.Vertex} (hv : IsNaturalAt F F' e e' (piece rel (.vertex v)))
    (hcup : ∀ c, IsNaturalAt F F' e e' (piece rel (.cup c)))
    (hcap : ∀ c, IsNaturalAt F F' e e' (piece rel (.cap c))) :
    IsNaturalAt F F' e e' (piece rel (.vertex (S.turn v))) := by
  obtain h | ⟨hn, -⟩ := S.turn_orbit v
  · rwa [h]
  obtain ⟨c, t, hc⟩ := List.exists_cons_of_ne_nil hn
  have ht : S.legs (S.turn v) = t ++ [c] := by rw [S.legs_turn, hc]; simp
  have h₁ : S.IsWeb [] (t ++ [c]) [([], .cup (S.dual c), []), ([S.dual c], .vertex v, [c]),
      ([], .cap (S.dual c), t ++ [c])] :=
    ⟨rfl, rfl, rfl, rfl, rfl, by simp [Piece.dom, Piece.cod, S.dual_dual], rfl, rfl,
      by simp [Piece.dom, Piece.cod, hc, S.dual_dual], isDiag_nil _ _⟩
  have h₂ := isNaturalAt_layerProd (F := F) (F' := F') (e := e) (e' := e') h₁
    (by simp [hv, hcup, hcap])
  have h₃ : layer K [] (.vertex (S.turn v)) [] ∈ webSpan K [] (t ++ [c]) :=
    layer_mem_webSpan rfl (by simp [Piece.cod, ht])
  have h₄ : homMk (rel := rel) (s := ⟨[]⟩) (t := ⟨t ++ [c]⟩) (layerProd K _) (prod_mem_cells h₁) =
      homMk (layer K [] (.vertex (S.turn v)) []) h₃ :=
    Hom₂.mk_eq_mk_iff.2 (mem_ideal_of_mem
      (Or.inl ⟨_, _, .turn v c t hc, by simp [layerProd, layer]⟩)
      (Submodule.sub_mem _ (prod_mem_cells h₁) h₃))
  rw [h₄] at h₂
  exact .of_legs ht h₂

/-- The comparison is natural at a morphism if it is where the first strand is bent down. -/
theorem IsNaturalAt.of_bend {a : S.Colour} {x w : List S.Colour} {m : S.Diagram K}
    {hm : m ∈ webSpan K x (a :: w)} (hcup : IsNaturalAt F F' e e' (piece rel (.cup a)))
    (h : IsNaturalAt F F' e e' (homMk (rel := rel) (s := ⟨S.dual a :: x⟩) (t := ⟨w⟩) _
      (bend_mem hm))) :
    IsNaturalAt F F' e e' (homMk (rel := rel) (s := ⟨x⟩) (t := ⟨a :: w⟩) m hm) := by
  have h₁ := (hcup.whiskerRight ⟨x⟩).comp (h.whiskerLeft ⟨[a]⟩)
  have h₂ : piece rel (.cup a) ▷ ⟨x⟩ ≫ (⟨[a]⟩ : PlanarWebCategory S rel) ◁
      homMk (rel := rel) (s := ⟨S.dual a :: x⟩) (t := ⟨w⟩) _ (bend_mem hm) =
        homMk (rel := rel) (s := ⟨x⟩) (t := ⟨a :: w⟩) m hm :=
    (Hom₂.mk_congr (by simp [layer])).trans (cup_bend rel hm).mk_eq
  exact h₂ ▸ h₁

/-- **A linear monoidal functor on planar webs is determined by its values on the pieces**, up to an
isomorphism of monoidal functors: two functors whose values on the strands are identified so that
the values on the cups, the caps and the vertices correspond are isomorphic, by an isomorphism
with the given components on the strands. -/
theorem exists_iso_of_pieces [Preadditive C] [Linear K C] [F.Additive] [F'.Additive] [F.Linear K]
    [F'.Linear K] (h : ∀ p, IsNaturalAt F F' e e' (piece rel p)) :
    ∃ θ : F ≅ F', θ.hom.IsMonoidal ∧
      ∀ c, θ.hom.app (ofColour rel c) = (e c).hom ≫ (e' c).inv := by
  refine ⟨NatIso.ofComponents (comparison F F' e e') fun g => hom_induction
    (P := fun g => IsNaturalAt F F' e e' g) (fun X => by simp [IsNaturalAt])
    (fun f g hf hg => hf.comp hg) (fun X _ _ f hf => hf.whiskerLeft X)
    (fun f X hf => hf.whiskerRight X) (fun X Y => by simp [IsNaturalAt]) (fun f g hf hg => ?_)
    (fun c f hf => ?_) h g, ⟨ε_comparison F F' e e', μ_comparison F F' e e'⟩,
    comparison_ofColour F F' e e'⟩
  · rw [IsNaturalAt, F.map_add, F'.map_add, Preadditive.add_comp, Preadditive.comp_add]
    exact congrArg₂ _ hf hg
  · rw [IsNaturalAt, F.map_smul, F'.map_smul, Linear.smul_comp, Linear.comp_smul]
    exact congrArg _ hf

end Skein.PlanarWebCategory
