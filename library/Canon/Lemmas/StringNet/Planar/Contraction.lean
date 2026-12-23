/-
Contracting the vertices of a graph on a surface along the strands between them.
-/
import Canon.Lemmas.StringNet.EdgeContract
import Canon.StringNet.Basic

/-!
# Contractions of the graph dual to a cell decomposition

The vertices of the graph dual to a cell decomposition can be contracted one after the other.  The
free ends of the part that is contracted already form a word of darts.  A new vertex is joined to it
along one strand, and the two ends of a strand that are neighbours in the word are joined.

## Main definitions

* `StringNet.Contraction`: the ways to pass from one word of free ends to another one.
* `StringNet.Contraction.eval`: the morphism that such a contraction gives.

## Main results

* `StringNet.Contraction.listMap_comp_eval`: the morphisms are natural in the objects on the
  strands.
-/

universe v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

variable {D V E F : Type t} [Finite D]

/-- The ways to contract a word of free ends of the graph dual to a cell decomposition: two
neighbours that are the ends of one strand are joined (`cap`), or an end is joined to the first end
of a new vertex (`join`); and this may be done behind other ends (`cons`) and repeatedly
(`trans`). -/
inductive Contraction (M : CombinatorialMapB D V E F) (base : F → D) : List D → List D → Type t
  /-- Nothing is contracted. -/
  | refl (a : List D) : Contraction M base a a
  /-- One contraction after the other. -/
  | trans {a b c : List D} (s : Contraction M base a b) (s' : Contraction M base b c) :
      Contraction M base a c
  /-- A contraction behind the end `d`. -/
  | cons (d : D) {a b : List D} (s : Contraction M base a b) :
      Contraction M base (d :: a) (d :: b)
  /-- The two ends of a strand are joined. -/
  | cap (d : D) (a : List D) : Contraction M base (M.flip d :: d :: a) a
  /-- The vertex in the face `f` is joined along its first strand. -/
  | join (f : F) (d : D) (w a : List D) (h : walk M (base f) = d :: w) :
      Contraction M base (M.flip d :: a) (w ++ a)

namespace Contraction

variable {M : CombinatorialMapB D V E F} {base : F → D} {a b : List D}

/-- The faces whose vertices are contracted. -/
def faces {a b : List D} : Contraction M base a b → List F
  | refl _ => []
  | trans s s' => s.faces ++ s'.faces
  | cons _ s => s.faces
  | cap _ _ => []
  | join f _ _ _ _ => [f]

/-- The number of strands that are joined at both ends to the contracted part. -/
def caps {a b : List D} : Contraction M base a b → ℕ
  | refl _ => 0
  | trans s s' => s.caps + s'.caps
  | cons _ s => s.caps
  | cap _ _ => 1
  | join _ _ _ _ _ => 0

/-- The ends of the contracted vertices are the ends of the contracted strands and the new free
ends. -/
theorem length_add_sum (s : Contraction M base a b) :
    a.length + (s.faces.map fun f => (walk M (base f)).length).sum =
      b.length + 2 * (s.caps + s.faces.length) := by
  induction s with
  | refl a => simp [faces, caps]
  | trans s s' ih ih' =>
    simp only [faces, caps, List.map_append, List.sum_append, List.length_append]
    omega
  | cons d s ih =>
    simp only [faces, caps, List.length_cons]
    omega
  | cap d a => simp [faces, caps]
  | join f d w a h =>
    simp only [faces, caps, List.map_cons, h, List.length_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.length_append, List.length_nil]
    omega

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The morphism of a contraction, for objects `L d` at the ends of the strands, pairings `e` of
the two ends of a strand and morphisms `ψ` at the vertices. -/
noncomputable def eval (L : D → C) (e : ∀ d, L (M.flip d) ⊗ L d ⟶ 𝟙_ C)
    (ψ : ∀ f, 𝟙_ C ⟶ listObj L (walk M (base f))) {a b : List D} :
    Contraction M base a b → (listObj L a ⟶ listObj L b)
  | refl a => 𝟙 (listObj L a)
  | trans s s' => s.eval L e ψ ≫ s'.eval L e ψ
  | cons d s => L d ◁ s.eval L e ψ
  | cap d a => (α_ _ _ _).inv ≫ e d ▷ listObj L a ≫ (λ_ _).hom
  | join f d w a h =>
      contractLeg (e d) (ψ f ≫ (castIso L h).hom) ▷ listObj L a ≫ (appIso L w a).inv

variable {L L' : D → C} {e : ∀ d, L (M.flip d) ⊗ L d ⟶ 𝟙_ C}
  {e' : ∀ d, L' (M.flip d) ⊗ L' d ⟶ 𝟙_ C}

/-- **The morphism of a contraction is natural in the objects on the strands.** -/
theorem listMap_comp_eval (t : ∀ d, L d ⟶ L' d)
    (ht : ∀ d, (t (M.flip d) ⊗ₘ t d) ≫ e' d = e d)
    (ψ : ∀ f, 𝟙_ C ⟶ listObj L (walk M (base f))) (s : Contraction M base a b) :
    listMap t a ≫ s.eval L' e' (fun f => ψ f ≫ listMap t _) =
      s.eval L e ψ ≫ listMap t b := by
  induction s with
  | refl a => simp [eval]
  | trans s s' ih ih' => rw [eval, eval, reassoc_of% ih, ih', Category.assoc]
  | cons d s ih =>
    rw [eval, eval, listMap_cons, listMap_cons, tensorHom_def_assoc,
      ← MonoidalCategory.whiskerLeft_comp, ih, MonoidalCategory.whiskerLeft_comp, tensorHom_def]
    rw [← whisker_exchange_assoc]
  | cap d a =>
    rw [eval, eval, listMap_cons, listMap_cons, associator_inv_naturality_assoc, ← tensorHom_id,
      tensorHom_comp_tensorHom_assoc, ht, Category.comp_id, tensorHom_def]
    simp
  | join f d w a h =>
    have h1 : contractLeg (e' d) ((ψ f ≫ listMap t _) ≫ (castIso L' h).hom) =
        contractLeg (L' (M.flip d) ◁ t d ≫ e' d) (ψ f ≫ (castIso L h).hom) ≫ listMap t w := by
      rw [← contractLeg_comp_tensorHom, Category.assoc, Category.assoc,
        ← castIso_hom_listMap t h, listMap_cons]
    have h2 : t (M.flip d) ≫ contractLeg (L' (M.flip d) ◁ t d ≫ e' d)
        (ψ f ≫ (castIso L h).hom) = contractLeg (e d) (ψ f ≫ (castIso L h).hom) := by
      rw [← contractLeg_whiskerRight_comp, ← ht, tensorHom_def_assoc]
    have h3 : (appIso L w a).inv ≫ listMap t (w ++ a) =
        (listMap t w ⊗ₘ listMap t a) ≫ (appIso L' w a).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, listMap_append]
    rw [eval, eval, listMap_cons, h1, Category.assoc, h3, ← h2, tensorHom_def, tensorHom_def,
      Category.assoc, Category.assoc, whisker_exchange_assoc]
    simp

end Contraction

end StringNet
