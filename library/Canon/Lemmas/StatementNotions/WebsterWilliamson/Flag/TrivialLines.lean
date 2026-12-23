import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.Gerbe
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.Lines
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.NonzeroPart

/-!
# The lines in a trivial vector bundle

If the group of a quotient stack acts trivially on a vector bundle, then a line with a complement
gives a vector without zeros in a sum of equal line bundles on the trivial gerbe. After the product
with an affine line, the vector determines an affine space of such lines.

## Main definitions

* `WebsterWilliamson.QuotientStack.VectorBundle.toGerbe`: the map of the lines to the trivial gerbe.
* `WebsterWilliamson.QuotientStack.VectorBundle.vectorMap`: the vector of a line.

## Main results

* `WebsterWilliamson.QuotientStack.VectorBundle.isAffineBundle_vectorMap`: the fibres are affine
  spaces.
-/

open CategoryTheory Matrix

noncomputable section

namespace WebsterWilliamson

namespace LinePair

variable {ι : Type} [Fintype ι] {A B : Type*} [CommRing A] [CommRing B]

/-- The pairs with a given vector. A linear form `w` with the value one at the vector gives one for
every linear form. -/
@[simps]
def ofVector {v w : ι → A} (h : w ⬝ᵥ v = 1) (a : ι → A) : LinePair ι A where
  vector := v
  form := a + (1 - a ⬝ᵥ v) • w
  form_vector := by rw [add_dotProduct, smul_dotProduct, h, smul_eq_mul, mul_one, add_sub_cancel]

theorem existsUnique_ofVector {v w : ι → A} (h : w ⬝ᵥ v = 1) (p : LinePair ι A) (hp : p.vector = v)
    (s : A) : ∃! a, ofVector h a = p ∧ a ⬝ᵥ v = s := by
  obtain ⟨v, f, hf⟩ := p
  obtain rfl : v = _ := hp
  refine ⟨f - (1 - s) • w, ?_, ?_⟩
  · have h' : (f - (1 - s) • w) ⬝ᵥ v = s := by
      rw [sub_dotProduct, smul_dotProduct, h, hf, smul_eq_mul, mul_one, sub_sub_cancel]
    refine ⟨LinePair.ext rfl ?_, h'⟩
    change f - (1 - s) • w + (1 - (f - (1 - s) • w) ⬝ᵥ v) • w = f
    rw [h', sub_add_cancel]
  · rintro a ⟨h₁, rfl⟩
    exact eq_sub_of_add_eq congr(($h₁).form)

end LinePair

namespace QuotientStack

namespace VectorBundle

section Map

variable {k : Type} [CommRing k] {S : QuotientStack k} {ι : Type} [Fintype ι] [DecidableEq ι]
  (V : VectorBundle S ι)

/-- The map to the trivial gerbe that the tautological character gives. -/
def toGerbe : Map V.lines S.gerbe where
  onGroup A _ _ := .id (S.Group A × Aˣ)
  onPoints x := x.1
  onGroup_mapGroup _ _ := rfl
  onPoints_mapPoint _ _ := rfl
  onPoints_smul _ _ := rfl

variable (hV : ∀ (A : Type) [CommRing A] [Algebra k A] (g : S.Group A), V.value A g = 1) {n : ℕ}
  (e : Fin n ≃ ι)

/-- The vector of a line with a complement. -/
def vectorMap : Map (lineSum fun _ : Unit ↦ (1 : Character V.lines))
    (Weil.openSubstack (lineSum.nonzeroPart fun _ : Fin n ↦ gerbe.character S)) where
  onGroup A _ _ := .id (S.Group A × Aˣ)
  onPoints {A} _ _ x := by
    let p : LinePair ι A := x.1.2
    refine ⟨(x.1.1, p.vector ∘ e), p.form ∘ e, ?_⟩
    exact (comp_equiv_dotProduct_comp_equiv ..).trans p.form_vector
  onGroup_mapGroup _ _ := rfl
  onPoints_mapPoint _ _ := rfl
  onPoints_smul {A} _ _ g x := by
    obtain ⟨g, u⟩ : S.Group A × Aˣ := g
    obtain ⟨⟨x, p⟩, s⟩ : (S.Points A × LinePair ι A) × (Unit → A) := x
    refine Subtype.ext (Prod.ext rfl ?_)
    have h : u • ((V.value A g).1 *ᵥ p.vector) = u • p.vector := by
      rw [hV, Units.val_one, one_mulVec]
    exact congrArg (· ∘ e) h

theorem isAffineBundle_vectorMap : (V.vectorMap hV e).IsAffineBundle ι := by
  intro A _ _ y
  obtain ⟨v, w, hw, hv⟩ : ∃ v w : ι → A, w ⬝ᵥ v = 1 ∧ y.1.2 = v ∘ e := by
    obtain ⟨⟨y, v⟩, w, hw⟩ := y
    exact ⟨v ∘ e.symm, w ∘ e.symm, (comp_equiv_dotProduct_comp_equiv ..).trans hw,
      funext fun i ↦ congrArg v (e.symm_apply_apply i).symm⟩
  let y₀ : S.Points A := y.1.1
  have hf {C : Type} [CommRing C] [Algebra k C] (f : A →ₐ[k] C) : (f ∘ w) ⬝ᵥ (f ∘ v) = 1 :=
    (f.toRingHom.map_dotProduct w v).symm.trans ((congrArg f hw).trans (map_one f))
  refine ⟨_, _, Map.IsUniversal.of_bijective (φ := V.vectorMap hV e) (y := y)
    (x := fun f a ↦ lineSum.point _ (mapPoint f y₀, LinePair.ofVector (hf f) a)
      fun _ ↦ a ⬝ᵥ (f ∘ v)) (fun _ _ _ ↦ Function.bijective_id) ?_ ?_ ?_⟩
  · intro C D _ _ _ _ g f a
    have h₁ : g (a ⬝ᵥ (f ∘ v)) = (g ∘ a) ⬝ᵥ (g ∘ f ∘ v) := g.toRingHom.map_dotProduct ..
    refine Prod.ext (Prod.ext (mapPoint_comp g f y₀).symm (LinePair.ext rfl (funext fun i ↦ ?_)))
      (funext fun _ ↦ h₁)
    change g (a i + (1 - a ⬝ᵥ (f ∘ v)) * f (w i)) =
      g (a i) + (1 - (g ∘ a) ⬝ᵥ (g ∘ f ∘ v)) * g (f (w i))
    rw [map_add, map_mul, map_sub, map_one, h₁]
  · exact fun f a ↦ Subtype.ext (Prod.ext rfl (congrArg (f ∘ ·) hv.symm))
  · intro C _ _ f x' hx'
    obtain ⟨⟨x, p⟩, s⟩ : (S.Points C × LinePair ι C) × (Unit → C) := x'
    have h₁ : x = mapPoint f y₀ := congr(($hx').1.1)
    have h₂ : p.vector ∘ e = f ∘ y.1.2 := congr(($hx').1.2)
    rw [hv] at h₂
    subst h₁
    obtain ⟨a, ⟨h₃, h₄⟩, ha⟩ := LinePair.existsUnique_ofVector (hf f) p
      (e.surjective.injective_comp_right h₂) (s ())
    refine ⟨a, Prod.ext (Prod.ext rfl h₃) (funext fun _ ↦ h₄), fun a' ha' ↦ ha a' ⟨?_, ?_⟩⟩
    · exact congr(($ha').1.2)
    · exact congr(($ha').2 ())

end Map

end VectorBundle

end QuotientStack

end WebsterWilliamson
