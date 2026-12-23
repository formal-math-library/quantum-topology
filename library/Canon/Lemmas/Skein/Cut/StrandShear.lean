/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.CapPictures
import Canon.Lemmas.Skein.Wall.HeightChange

/-!
# Two strands through a wall under a vertical shear

The pictures of a height exchange on a wall (`Skein.wallStrands`, `Skein.wallStrandsExchanged`,
`Skein.wallEndStrands`) are all of one kind: two vertical ribbons of half-width `1/4` over the
lines `x₁ = 1` and `x₁ = -1` of the plane, whose middle lines are at heights which are functions
of `x₀` (`Skein.wallStrandsAt`).  A change of heights which, read in a wall chart `ψ × f`,
translates the heights over the two lines by the difference of two such pairs of functions
carries a set which is the first picture in the standard box to a set which is the second
picture in the box, and does not change the set outside the box.

## Main definitions

* `Skein.wallStrandsAt mA mB`: the two ribbons with middle lines at the heights `mA x₀` over
  `x₁ = 1` and `mB x₀` over `x₁ = -1`.

## Main statements

* `Skein.wallStrands_eq_wallStrandsAt`, `Skein.wallStrandsExchanged_eq_wallStrandsAt`: the
  pictures of the height exchange.
* `Skein.image_heightMap_wallStrandsAt`: the picture after a vertical shear.
-/

open Set

namespace Skein

/-- Two strands through the wall `x₀ = 0` with given heights: the vertical ribbons of half-width
`1/4` over the lines `x₁ = 1` and `x₁ = -1`, whose middle lines are at the heights `mA x₀` and
`mB x₀`. -/
abbrev wallStrandsAt (mA mB : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {p | p.1 1 = 1 ∧ |p.2 - mA (p.1 0)| ≤ 1 / 4} ∪ {p | p.1 1 = -1 ∧ |p.2 - mB (p.1 0)| ≤ 1 / 4}

/-- The two standard strands through the wall are the strands at the heights `1/2` and
`-1/2`. -/
theorem wallStrands_eq_wallStrandsAt :
    wallStrands = wallStrandsAt (fun _ => 1 / 2) fun _ => -(1 / 2) := by
  ext p
  simp only [mem_union, mem_ofPred_eq, sub_neg_eq_add]

/-- The two standard strands with their heights exchanged on the wall are the strands at the
heights `1/2 - smoothTransition (1 - x₀²)` and the opposite. -/
theorem wallStrandsExchanged_eq_wallStrandsAt :
    wallStrandsExchanged = wallStrandsAt (fun t => 1 / 2 - Real.smoothTransition (1 - t * t))
      fun t => -(1 / 2 - Real.smoothTransition (1 - t * t)) := by
  ext p
  simp only [mem_union, mem_ofPred_eq, sub_neg_eq_add]

variable {S : Type*} {ψ : EuclideanSpace ℝ (Fin 2) → S} {f : ℝ → ℝ} {Φ : S → ℝ → ℝ}
  {δ : EuclideanSpace ℝ (Fin 2) → ℝ} {mA mB mA' mB' : ℝ → ℝ}

/-- A point of two strands through the wall under a vertical shear by the difference of the
heights of two pairs of strands: it goes to the point of the second pair over the same point
of the plane, at the same place in its ribbon. -/
theorem heightMap_mem_wallStrandsAt
    (hshift : ∀ x ∈ wallDisc, ∀ z, |z| ≤ 1 → |z + δ x / 2| ≤ 1 → Φ (ψ x) (f z) = f (z + δ x))
    (hmA : ∀ t, |t| ≤ 3 → |mA t| ≤ 1 / 2) (hmB : ∀ t, |t| ≤ 3 → |mB t| ≤ 1 / 2)
    (hmA' : ∀ t, |t| ≤ 3 → |mA' t| ≤ 1 / 2) (hmB' : ∀ t, |t| ≤ 3 → |mB' t| ≤ 1 / 2)
    (hδA : ∀ x ∈ wallDisc, x 1 = 1 → δ x = mA' (x 0) - mA (x 0))
    (hδB : ∀ x ∈ wallDisc, x 1 = -1 → δ x = mB' (x 0) - mB (x 0))
    {p : EuclideanSpace ℝ (Fin 2) × ℝ} (hp : p ∈ wallStrandsAt mA mB ∩ wallBall) :
    KRel.heightMap Φ (Prod.map ψ f p) = Prod.map ψ f (p.1, p.2 + δ p.1) ∧
      (p.1, p.2 + δ p.1) ∈ wallStrandsAt mA' mB' ∩ wallBall := by
  obtain ⟨x, z⟩ := p
  obtain ⟨hs, hx, -⟩ := hp
  have hx0 : |x 0| ≤ 3 := hx 0
  have key : ∀ m m' : ℝ, |m| ≤ 1 / 2 → |m'| ≤ 1 / 2 → |z - m| ≤ 1 / 4 → δ x = m' - m →
      Φ (ψ x) (f z) = f (z + δ x) ∧ |z + δ x - m'| ≤ 1 / 4 ∧ z + δ x ∈ Icc (-3 : ℝ) 3 := by
    intro m m' hm hm' hz hδ
    have h1 := abs_le.1 hm
    have h2 := abs_le.1 hm'
    have h3 := abs_le.1 hz
    refine ⟨hshift x hx z (abs_le.2 ⟨by linarith, by linarith⟩) ?_, ?_, ?_⟩
    · rw [hδ]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · rw [hδ]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · rw [hδ]
      exact ⟨by linarith, by linarith⟩
  rcases hs with ⟨h1, hz⟩ | ⟨h1, hz⟩
  · obtain ⟨k1, k2, k3⟩ := key _ _ (hmA _ hx0) (hmA' _ hx0) hz (hδA x hx h1)
    exact ⟨Prod.ext rfl k1, Or.inl ⟨h1, k2⟩, hx, k3⟩
  · obtain ⟨k1, k2, k3⟩ := key _ _ (hmB _ hx0) (hmB' _ hx0) hz (hδB x hx h1)
    exact ⟨Prod.ext rfl k1, Or.inr ⟨h1, k2⟩, hx, k3⟩

/-- **The picture of two strands after a vertical shear.**  Let the change of heights `Φ` be,
in the coordinates `(x, z) ↦ (ψ x, f z)`, the translation by `δ x` of the heights near `0`,
and the identity outside the image of the standard box.  Let the set `A` be, in the image of
the box, two strands through the wall at the heights `mA`, `mB`, and let `δ` be `mA' - mA` on
the line `x₁ = 1` and `mB' - mB` on the line `x₁ = -1`, all four heights being at most `1/2` in
absolute value.  Then the image of `A` under `(y, z) ↦ (y, Φ y z)` is, in the image of the box,
the two strands at the heights `mA'`, `mB'`, and it is `A` outside the image of the box. -/
theorem image_heightMap_wallStrandsAt
    (hshift : ∀ x ∈ wallDisc, ∀ z, |z| ≤ 1 → |z + δ x / 2| ≤ 1 → Φ (ψ x) (f z) = f (z + δ x))
    (hbox : ∀ y z, (y, z) ∉ Prod.map ψ f '' wallBall → Φ y z = z)
    (hmA : ∀ t, |t| ≤ 3 → |mA t| ≤ 1 / 2) (hmB : ∀ t, |t| ≤ 3 → |mB t| ≤ 1 / 2)
    (hmA' : ∀ t, |t| ≤ 3 → |mA' t| ≤ 1 / 2) (hmB' : ∀ t, |t| ≤ 3 → |mB' t| ≤ 1 / 2)
    (hδA : ∀ x ∈ wallDisc, x 1 = 1 → δ x = mA' (x 0) - mA (x 0))
    (hδB : ∀ x ∈ wallDisc, x 1 = -1 → δ x = mB' (x 0) - mB (x 0))
    {A : Set (S × ℝ)}
    (hA : A ∩ Prod.map ψ f '' wallBall = Prod.map ψ f '' (wallStrandsAt mA mB ∩ wallBall)) :
    KRel.heightMap Φ '' A ∩ Prod.map ψ f '' wallBall =
        Prod.map ψ f '' (wallStrandsAt mA' mB' ∩ wallBall) ∧
      KRel.heightMap Φ '' A \ Prod.map ψ f '' wallBall = A \ Prod.map ψ f '' wallBall := by
  have hfix : ∀ p : S × ℝ, p ∉ Prod.map ψ f '' wallBall → KRel.heightMap Φ p = p := fun p hp =>
    Prod.ext rfl (hbox p.1 p.2 hp)
  have hin : ∀ p ∈ A, p ∈ Prod.map ψ f '' wallBall →
      KRel.heightMap Φ p ∈ Prod.map ψ f '' (wallStrandsAt mA' mB' ∩ wallBall) := by
    intro p hpA hpB
    have h1 : p ∈ Prod.map ψ f '' (wallStrandsAt mA mB ∩ wallBall) := hA ▸ ⟨hpA, hpB⟩
    obtain ⟨q, hq, rfl⟩ := h1
    obtain ⟨k1, k2⟩ := heightMap_mem_wallStrandsAt hshift hmA hmB hmA' hmB' hδA hδB hq
    rw [k1]
    exact mem_image_of_mem _ k2
  refine ⟨Subset.antisymm ?_ ?_, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨⟨p, hpA, rfl⟩, hpB⟩
    by_cases hp : p ∈ Prod.map ψ f '' wallBall
    · exact hin p hpA hp
    · rw [hfix p hp] at hpB
      exact absurd hpB hp
  · rintro _ ⟨q, hq, rfl⟩
    have hδA' : ∀ x ∈ wallDisc, x 1 = 1 → -δ x = mA (x 0) - mA' (x 0) := fun x hx h1 => by
      rw [hδA x hx h1]
      ring
    have hδB' : ∀ x ∈ wallDisc, x 1 = -1 → -δ x = mB (x 0) - mB' (x 0) := fun x hx h1 => by
      rw [hδB x hx h1]
      ring
    -- the point of the first pair of strands which goes to the given point
    have hback : (q.1, q.2 - δ q.1) ∈ wallStrandsAt mA mB ∩ wallBall := by
      obtain ⟨hs, hx, -⟩ := hq
      have hx0 : |q.1 0| ≤ 3 := hx 0
      rcases hs with ⟨h1, hz⟩ | ⟨h1, hz⟩
      · have e : q.2 - δ q.1 - mA (q.1 0) = q.2 - mA' (q.1 0) := by
          rw [hδA q.1 hx h1]
          ring
        have h2 := abs_le.1 (hmA _ hx0)
        have h3 := abs_le.1 (e ▸ hz : |q.2 - δ q.1 - mA (q.1 0)| ≤ 1 / 4)
        exact ⟨Or.inl ⟨h1, e ▸ hz⟩, hx, by linarith, by linarith⟩
      · have e : q.2 - δ q.1 - mB (q.1 0) = q.2 - mB' (q.1 0) := by
          rw [hδB q.1 hx h1]
          ring
        have h2 := abs_le.1 (hmB _ hx0)
        have h3 := abs_le.1 (e ▸ hz : |q.2 - δ q.1 - mB (q.1 0)| ≤ 1 / 4)
        exact ⟨Or.inr ⟨h1, e ▸ hz⟩, hx, by linarith, by linarith⟩
    obtain ⟨k1, -⟩ := heightMap_mem_wallStrandsAt hshift hmA hmB hmA' hmB' hδA hδB hback
    have hmem : Prod.map ψ f (q.1, q.2 - δ q.1) ∈ A ∩ Prod.map ψ f '' wallBall :=
      hA ▸ mem_image_of_mem _ hback
    have e : Prod.map ψ f q = KRel.heightMap Φ (Prod.map ψ f (q.1, q.2 - δ q.1)) := by
      rw [k1]
      simp
    exact ⟨⟨_, hmem.1, e.symm⟩, mem_image_of_mem _ hq.2⟩
  · rintro _ ⟨⟨p, hpA, rfl⟩, hpB⟩
    by_cases hp : p ∈ Prod.map ψ f '' wallBall
    · exact absurd (image_mono inter_subset_right (hin p hpA hp)) hpB
    · rw [hfix p hp]
      exact ⟨hpA, hp⟩
  · rintro p ⟨hpA, hp⟩
    exact ⟨⟨p, hpA, hfix p hp⟩, hp⟩

end Skein
