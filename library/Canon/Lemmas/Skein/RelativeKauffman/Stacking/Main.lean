/-
The relative Kauffman skein module of the cylinder: stacking makes it an algebra.
-/
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.NotionTrace
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.Product

/-!
# Stacking makes the relative Kauffman skein module of the cylinder an algebra

For framed points on the two lines `x = 0`, `y = ±1` of the lateral surface of the cylinder,
symmetric under the mirror in the plane `y = 0`, the relative Kauffman skein module divided by
the relations removing a trivial component has an associative bilinear product with a two-sided
unit whose value at the classes of two relative links is the class of every stacking of the two
(`Skein.IsStacking`); every two relative links are isotopic to links that have a stacking, so
that the product of any two classes is the class of a stacking.

## Main results

* `Skein.RelKauffmanCylinder.isStackPts_of_mirror`: framed points on the two lines, symmetric
  under the mirror, can be stacked.
* `Skein.RelKauffmanCylinder.isStacking_of_isStraightLink`: the stack of two straight links is a
  stacking.
* `Skein.RelKauffmanCylinder.exists_stackingProduct_of_isStackPts`: the product.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

variable (o : Manifold.Orientation 𝓘(ℝ, E3) E3) {R : Type*} [CommRing R] (a x : Rˣ) {k : ℕ}
  {ξ : Fin k → ℝ → E3}

/-- Framed points of the cylinder on its lateral surface, in the plane `x = 0`, strictly between
the lids and symmetric under the mirror `(x, y, z) ↦ (x, -y, z)` with the directions reversed,
can be stacked. -/
theorem isStackPts_of_mirror (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ)
    (hside : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 ^ 2 + ξ i t 1 ^ 2 = 1)
    (hline : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 = 0 ∧ 0 < ξ i t 2 ∧ ξ i t 2 < 1)
    (hmirror : ∀ i, ∃ i', ∀ t ∈ Icc (-1 : ℝ) 1, ξ i' t = !₂[0, -ξ i (-t) 1, ξ i (-t) 2]) :
    IsStackPts ξ where
  framed := hξ
  line := fun i t ht => (hline i t ht).1
  side := hside
  lid := fun i t ht => (hline i t ht).2
  mirror := fun i => by
    obtain ⟨i', hi'⟩ := hmirror i
    refine ⟨i', fun t ht => ?_⟩
    have ht' : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [hi' t ht]
    ext j
    fin_cases j
    · simp [chordPoint, (hline i (-t) ht').1]
    · simp [chordPoint]
      ring
    · simp [chordPoint]

/-- The stack of two straight links is a stacking of the two links. -/
theorem isStacking_of_isStraightLink (hξ : IsStackPts ξ) {d₁ d₂ : ℝ} (hd₁ : 0 < d₁)
    (hd₂ : 0 < d₂) {L₁ L₂ : Set E3} (h₁ : IsStraightLink ξ d₁ L₁) (h₂ : IsStraightLink ξ d₂ L₂) :
    IsStacking ξ ξ L₁ L₂ (stackUp '' L₁ ∪ stackDown '' L₂) := by
  have hline : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 = 0 ∧ |ξ i t 1| = 1 := fun i t ht => by
    have h0 := hξ.line i t ht
    have hs := hξ.side i t ht
    rw [h0] at hs
    have h1 : ξ i t 1 ^ 2 = 1 ^ 2 := by linear_combination hs
    rw [sq_eq_sq_iff_abs_eq_abs, abs_one] at h1
    exact ⟨h0, h1⟩
  have hup : ∀ i, (∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 1 = -1) →
      ∃ j, ∀ t ∈ Icc (-1 : ℝ) 1, ξ j t = !₂[0, 1, ξ i (-t) 2] := fun i hi => by
    obtain ⟨i', hi'⟩ := hξ.mirror i
    refine ⟨i', fun t ht => ?_⟩
    have ht' : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [hi' t ht]
    ext j
    fin_cases j
    · simp [chordPoint, hξ.line i (-t) ht']
    · simp [chordPoint, hi (-t) ht']
      norm_num
    · simp [chordPoint]
  have hdown : ∀ j, (∀ t ∈ Icc (-1 : ℝ) 1, ξ j t 1 = 1) →
      ∃ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t = !₂[0, -1, ξ j (-t) 2] := fun j hj => by
    obtain ⟨j', hj'⟩ := hξ.mirror j
    refine ⟨j', fun t ht => ?_⟩
    have ht' : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [hj' t ht]
    ext l
    fin_cases l
    · simp [chordPoint, hξ.line j (-t) ht']
    · simp [chordPoint, hj (-t) ht']
      norm_num
    · simp [chordPoint]
  exact ⟨hline, hline, hξ.framed.2.2.1, hξ.framed.2.2.1, hup, hdown, ⟨d₁, hd₁, h₁⟩, ⟨d₂, hd₂, h₂⟩,
    hξ.stackUp_image_inter_eq h₁.isRelLink h₂.isRelLink, rfl⟩

/-- **Stacking makes the relative Kauffman skein module of the cylinder an algebra.**  For
framed points that can be stacked, the relative Kauffman skein module of the cylinder divided by
the relations removing a trivial component has a bilinear product such that the product of the
classes of two relative links is the class of every stacking of the two; the product is
associative and has a two-sided unit; and every two relative links are isotopic to relative
links that have a stacking. -/
theorem exists_stackingProduct_of_isStackPts (hξ : IsStackPts ξ) :
    ∃ mul : (Directed.RelKauffmanSkeinModule o cyl ξ R a x ⧸
          Directed.RelKauffmanSkeinModule.trivialComponentRelations o cyl ξ R a x) →ₗ[R]
        (Directed.RelKauffmanSkeinModule o cyl ξ R a x ⧸
          Directed.RelKauffmanSkeinModule.trivialComponentRelations o cyl ξ R a x) →ₗ[R]
        (Directed.RelKauffmanSkeinModule o cyl ξ R a x ⧸
          Directed.RelKauffmanSkeinModule.trivialComponentRelations o cyl ξ R a x),
      (∀ (L₁ L₂ L : Set E3) (h₁ : Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ L₁)
          (h₂ : Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ L₂) (h : Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ L),
        IsStacking ξ ξ L₁ L₂ L →
        mul (qmk o ξ a x ⟨L₁, h₁⟩) (qmk o ξ a x ⟨L₂, h₂⟩) = qmk o ξ a x ⟨L, h⟩) ∧
      (∀ u v w, mul (mul u v) w = mul u (mul v w)) ∧
      (∃ e, ∀ v, mul e v = v ∧ mul v e = v) ∧
      ∀ (L₁ L₂ : Set E3) (h₁ : Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ L₁)
        (h₂ : Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ L₂),
        ∃ (L₁' L₂' L : Set E3) (h₁' : Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ L₁')
          (h₂' : Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ L₂'),
          Directed.RelIsotopic 𝓘(ℝ, E3) cyl ξ ⟨L₁, h₁⟩ ⟨L₁', h₁'⟩ ∧
          Directed.RelIsotopic 𝓘(ℝ, E3) cyl ξ ⟨L₂, h₂⟩ ⟨L₂', h₂'⟩ ∧
          Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ L ∧ IsStacking ξ ξ L₁' L₂' L := by
  obtain ⟨mul, hprod, hassoc, hunit⟩ := exists_stackingProduct o a x (R := R) hξ
  refine ⟨mul, ?_, hassoc, ⟨_, hunit (isStraightLink_straightSet hξ).isRelLink⟩, ?_⟩
  · rintro L₁ L₂ L h₁ h₂ h ⟨-, -, -, -, -, -, ⟨d₁, hd₁, s₁⟩, ⟨d₂, hd₂, s₂⟩, -, rfl⟩
    exact hprod ⟨L₁, h₁⟩ ⟨L₂, h₂⟩ d₁ d₂ hd₁ hd₂ s₁ s₂ h
  · intro L₁ L₂ h₁ h₂
    obtain ⟨d₁, L₁', hd₁, s₁, i₁⟩ := hξ.exists_isStraightLink h₁
    obtain ⟨d₂, L₂', hd₂, s₂, i₂⟩ := hξ.exists_isStraightLink h₂
    obtain ⟨d, -, s⟩ := isStraightLink_stackSet hξ s₁ s₂ hd₁ hd₂
    exact ⟨L₁', L₂', _, s₁.isRelLink, s₂.isRelLink, Relation.EqvGen.rel _ _ i₁,
      Relation.EqvGen.rel _ _ i₂, s.isRelLink, isStacking_of_isStraightLink hξ hd₁ hd₂ s₁ s₂⟩

end RelKauffmanCylinder

end Skein
