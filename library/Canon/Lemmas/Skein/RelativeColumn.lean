/-
Pairs of rectangles in the column of `ℝ³` with four framed points on its faces.
-/
import Canon.Skein.Relative
import Canon.Lemmas.Skein.SlabBand

/-!
# Pairs of rectangles in the column

The column `|x| ≤ 4`, `|y| ≤ 4` of `ℝ³` carries four intervals on its faces
(`Skein.ColumnBand.facePoints`).  Two disjoint embedded rectangles in the column that join the
four intervals in pairs parametrise a relative framed link.  By this criterion the standard
crossing and its smoothings, cut off by the column, are relative framed links.

## Main results

* `Skein.arcSet_pair`, `Skein.bandSet_union_arcSet_pair`: the set swept out by two rectangles.
* `Skein.mem_regionBoundary_column_iff`: a rectangle which stays off the faces of the column
  away from its ends meets the boundary of the column exactly in its ends.
* `Skein.isRelLinkParam_pair`: two such rectangles parametrise a relative framed link.
-/

open scoped Manifold ContDiff

open Set

namespace Skein

open ColumnBand

/-- The set swept out by two rectangles is the union of their images. -/
theorem arcSet_pair {W : Type*} (a₀ a₁ : ℝ × ℝ → W) :
    arcSet ![a₀, a₁] = a₀ '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪
      a₁ '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  ext x
  constructor
  · rintro ⟨j, s, t, hs0, hs1, ht, rfl⟩
    have hmem : (s, t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩
    fin_cases j
    · exact Or.inl ⟨(s, t), hmem, rfl⟩
    · exact Or.inr ⟨(s, t), hmem, rfl⟩
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact ⟨0, p.1, p.2, hp.1.1, hp.1.2, abs_le.2 hp.2, rfl⟩
    · exact ⟨1, p.1, p.2, hp.1.1, hp.1.2, abs_le.2 hp.2, rfl⟩

/-- A rectangle in the column whose ends are two of the four intervals, and which stays off the
faces of the column away from its ends, meets the boundary of the column exactly in its ends. -/
theorem mem_regionBoundary_column_iff {a : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {i i' : Fin 4}
    (hlt : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, 0 < p.1 → p.1 < 1 →
      |a p 0| < 4 ∧ |a p 1| < 4)
    (hend : ∀ t ∈ Icc (-1 : ℝ) 1, a (0, t) = facePoints i (-t) ∧ a (1, t) = facePoints i' t)
    {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    a p ∈ regionBoundary 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) column ↔ p.1 = 0 ∨ p.1 = 1 := by
  constructor
  · rintro (h | h)
    · by_contra hne
      rw [not_or] at hne
      have h0 : 0 < p.1 := lt_of_le_of_ne hp.1.1 (Ne.symm hne.1)
      have h1 : p.1 < 1 := lt_of_le_of_ne hp.1.2 hne.2
      obtain ⟨hx, hy⟩ := hlt p hp h0 h1
      exact notMem_frontier_column hx hy h
    · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at h
      exact h.2.elim
  · rintro (h | h)
    · have hp' : p = (0, p.2) := Prod.ext h rfl
      rw [hp', (hend p.2 hp.2).1]
      exact Or.inl (facePoints_mem_frontier i ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩)
    · have hp' : p = (1, p.2) := Prod.ext h rfl
      rw [hp', (hend p.2 hp.2).2]
      exact Or.inl (facePoints_mem_frontier i' hp.2)

/-- Two disjoint embedded rectangles in the column which join the four intervals in pairs, and
stay off the faces of the column away from their ends, parametrise a relative framed link. -/
theorem isRelLinkParam_pair {a₀ a₁ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (i₀ i₀' i₁ i₁' : Fin 4)
    (hsm₀ : ContDiff ℝ ∞ a₀) (hsm₁ : ContDiff ℝ ∞ a₁)
    (himm₀ : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) a₀
        (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p))
    (himm₁ : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) a₁
        (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p))
    (hinj₀ : InjOn a₀ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hinj₁ : InjOn a₁ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hdisj : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ p' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      a₀ p ≠ a₁ p')
    (hcol₀ : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      a₀ p ∈ column ∧ (0 < p.1 → p.1 < 1 → |a₀ p 0| < 4 ∧ |a₀ p 1| < 4))
    (hcol₁ : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      a₁ p ∈ column ∧ (0 < p.1 → p.1 < 1 → |a₁ p 0| < 4 ∧ |a₁ p 1| < 4))
    (hend₀ : ∀ t ∈ Icc (-1 : ℝ) 1,
      a₀ (0, t) = facePoints i₀ (-t) ∧ a₀ (1, t) = facePoints i₀' t)
    (hend₁ : ∀ t ∈ Icc (-1 : ℝ) 1,
      a₁ (0, t) = facePoints i₁ (-t) ∧ a₁ (1, t) = facePoints i₁' t)
    (hall : ∀ i : Fin 4, i = i₀ ∨ i = i₀' ∨ i = i₁ ∨ i = i₁') :
    IsRelLinkParam 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) column facePoints
      (fun i : Fin 0 => i.elim0) ![a₀, a₁] := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩, fun i => i.elim0, fun j => ?_, fun j p hp => ?_,
    fun j j' p hp p' hp' h => ?_, fun i => i.elim0, fun j p hp => ?_, fun j => ?_, fun i => ?_⟩
  · fin_cases j
    · exact hsm₀.contMDiff.contMDiffOn
    · exact hsm₁.contMDiff.contMDiffOn
  · fin_cases j
    · exact himm₀ p hp
    · exact himm₁ p hp
  · fin_cases j <;> fin_cases j'
    · exact ⟨rfl, hinj₀ hp hp' h⟩
    · exact absurd h (hdisj p hp p' hp')
    · exact absurd h.symm (hdisj p' hp' p hp)
    · exact ⟨rfl, hinj₁ hp hp' h⟩
  · fin_cases j
    · exact ⟨(hcol₀ p hp).1,
        mem_regionBoundary_column_iff (fun q hq => (hcol₀ q hq).2) hend₀ hp⟩
    · exact ⟨(hcol₁ p hp).1,
        mem_regionBoundary_column_iff (fun q hq => (hcol₁ q hq).2) hend₁ hp⟩
  · fin_cases j
    · exact ⟨i₀, i₀', hend₀⟩
    · exact ⟨i₁, i₁', hend₁⟩
  · rcases hall i with rfl | rfl | rfl | rfl
    · exact ⟨0, Or.inl (by have h := (hend₀ 0 h0).1; rwa [neg_zero] at h)⟩
    · exact ⟨0, Or.inr (hend₀ 0 h0).2⟩
    · exact ⟨1, Or.inl (by have h := (hend₁ 0 h0).1; rwa [neg_zero] at h)⟩
    · exact ⟨1, Or.inr (hend₁ 0 h0).2⟩

/-- The set swept out by no annulus and two rectangles is the union of the images of the
rectangles. -/
theorem bandSet_union_arcSet_pair (a₀ a₁ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    bandSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))) ∪ arcSet ![a₀, a₁] =
      a₀ '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪ a₁ '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  have hb : bandSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))) = ∅ := by
    ext x
    simp [bandSet]
  rw [hb, empty_union, arcSet_pair]

end Skein
