/-
The strands of one colour in a category of planar webs.
-/
import Canon.Skein.Spider.PlanarWeb
import Canon.Lemmas.WebCategory.Strand

/-!
# The strands of one colour

The webs between powers of one colour form a category of strands.

* `Skein.PlanarWebCategory.colourStrands`: this category.
* `Skein.PlanarWebCategory.mk_heq`: equal diagrams give the same morphism.
-/

universe u

open PresentedBicategory Skein Skein.PlanarWebSignature

namespace Skein.PlanarWebCategory

variable {K : Type u} [CommRing K] {S : PlanarWebSignature} {rel : S.Relations K}

/-- Classes of equal diagrams between equal words are equal. -/
theorem mk_heq {x y x' y' : List S.Colour} (hx : x = x') (hy : y = y') {m m' : S.Diagram K}
    (h : m = m') {hm : m ∈ webSpan K x y} {hm' : m' ∈ webSpan K x' y'} :
    HEq (Hom₂.mk (allRelations rel) m hm) (Hom₂.mk (allRelations rel) m' hm') := by
  subst hx hy h
  rfl

/-- The two words of a whiskered strand. -/
theorem append_replicate (c : S.Colour) (a b : ℕ) :
    [] ++ List.replicate a c ++ List.replicate b c = List.replicate (a + b) c := by
  rw [List.nil_append, List.replicate_append_replicate]

/-- The two words of a whiskered strand. -/
theorem replicate_append (c : S.Colour) (a b : ℕ) :
    List.replicate a c ++ List.replicate b c ++ [] = List.replicate (a + b) c := by
  rw [List.append_nil, List.replicate_append_replicate]

variable (rel) in
/-- Two webs between powers of one colour, side by side. -/
def sideBySide (c : S.Colour) {a b p q : ℕ}
    (f : WebHom rel (List.replicate a c) (List.replicate b c))
    (g : WebHom rel (List.replicate p c) (List.replicate q c)) :
    WebHom rel (List.replicate (a + p) c) (List.replicate (b + q) c) :=
  Hom₂.comp (Hom₂.whisker [] (List.replicate p c) rfl (append_replicate c a p)
      (append_replicate c b p) f)
    (Hom₂.whisker (List.replicate b c) [] rfl (replicate_append c b p) (replicate_append c b q) g)

/-- The interchange of two webs side by side. -/
theorem sideBySide_exchange (c : S.Colour) {a b p q : ℕ}
    (f : WebHom rel (List.replicate a c) (List.replicate b c))
    (g : WebHom rel (List.replicate p c) (List.replicate q c)) :
    sideBySide rel c f g =
      Hom₂.comp (Hom₂.whisker (List.replicate a c) [] rfl (replicate_append c a p)
          (replicate_append c a q) g)
        (Hom₂.whisker [] (List.replicate q c) rfl (append_replicate c a q)
          (append_replicate c b q) f) := by
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
  obtain ⟨n, hn, rfl⟩ := Hom₂.exists_mk g
  have h := Hom₂.whisker_exchange (x := List.replicate p c) (y := List.replicate q c)
    (p := List.replicate a c) (q := List.replicate b c) rfl rfl
    (Hom₂.mk (allRelations rel) n hn) (Hom₂.mk (allRelations rel) m hm)
  have key : ∀ {x y x' y' : List S.Colour} (_ : x = x') (_ : y = y') {r r' : S.Diagram K}
      {h1 : r ∈ webSpan K x y} {h2 : r' ∈ webSpan K x y} {h3 : r ∈ webSpan K x' y'}
      {h4 : r' ∈ webSpan K x' y'},
      Hom₂.mk (allRelations rel) r h1 = Hom₂.mk (allRelations rel) r' h2 →
      Hom₂.mk (allRelations rel) r h3 = Hom₂.mk (allRelations rel) r' h4 := by
    intro x y x' y' hx hy r r' h1 h2 h3 h4 h
    subst hx hy
    exact h
  exact key (List.replicate_append_replicate (a := c)) (List.replicate_append_replicate (a := c)) h

variable (rel) in
/-- The category of the webs between powers of one colour. -/
def colourStrands (c : S.Colour) : LinearStrandCat.{u, u} K where
  Hom a b := WebHom rel (List.replicate a c) (List.replicate b c)
  addCommGroup _ _ := Hom₂.addCommGroup ..
  module _ _ := Hom₂.module ..
  one a := Hom₂.one (allRelations rel) () (List.replicate a c)
  comp {a b d} := LinearMap.mk₂ K (fun g f => Hom₂.comp f g)
    (fun g g' f => Hom₂.comp_add f g g') (fun r g f => Hom₂.comp_smul r f g)
    (fun g f f' => Hom₂.add_comp f f' g) (fun r g f => Hom₂.smul_comp r f g)
  tens {a b p q} := LinearMap.mk₂ K (sideBySide rel c)
    (fun f f' g => by rw [sideBySide, Hom₂.whisker_add, Hom₂.add_comp]; rfl)
    (fun r f g => by rw [sideBySide, Hom₂.whisker_smul, Hom₂.smul_comp]; rfl)
    (fun f g g' => by rw [sideBySide, Hom₂.whisker_add, Hom₂.comp_add]; rfl)
    (fun r f g => by rw [sideBySide, Hom₂.whisker_smul, Hom₂.comp_smul]; rfl)
  one_comp := Hom₂.comp_one
  comp_one := Hom₂.one_comp
  comp_assoc h g f := (Hom₂.comp_assoc f g h).symm
  tens_one a b := Hom₂.mk_congr (by simp only [map_one, mul_one])
  comp_tens {a b d a' b' d'} g f g' f' := by
    show sideBySide rel c (Hom₂.comp f g) (Hom₂.comp f' g') =
      Hom₂.comp (sideBySide rel c f f') (sideBySide rel c g g')
    rw [sideBySide, Hom₂.whisker_comp [] (List.replicate a' c) rfl (append_replicate c a a')
        (append_replicate c b a') (append_replicate c d a'),
      Hom₂.whisker_comp (List.replicate d c) [] rfl (replicate_append c d a')
        (replicate_append c d b') (replicate_append c d d')]
    rw [← Hom₂.comp_assoc]
    rw [Hom₂.comp_assoc _ _ (Hom₂.whisker (List.replicate d c) [] rfl _ _ f')]
    rw [show Hom₂.comp (Hom₂.whisker [] (List.replicate a' c) rfl _ _ g)
        (Hom₂.whisker (List.replicate d c) [] rfl _ _ f') = sideBySide rel c g f' from rfl,
      sideBySide_exchange, sideBySide, sideBySide, ← Hom₂.comp_assoc, ← Hom₂.comp_assoc]
  one_tens {a b} f := by
    obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
    exact mk_heq (by rw [Nat.zero_add]) (by rw [Nat.zero_add]) (by simp)
  tens_one_zero {a b} f := by
    obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
    exact Hom₂.mk_congr (by simp)
  tens_assoc {a b p q e g} f f' f'' := by
    obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
    obtain ⟨m', hm', rfl⟩ := Hom₂.exists_mk f'
    obtain ⟨m'', hm'', rfl⟩ := Hom₂.exists_mk f''
    exact mk_heq (by rw [Nat.add_assoc]) (by rw [Nat.add_assoc]) (by
      simp [whisk_whisk, map_mul, mul_assoc, List.replicate_append_replicate])

end Skein.PlanarWebCategory
