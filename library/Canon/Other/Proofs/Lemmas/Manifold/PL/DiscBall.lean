import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Rim
import Canon.Other.Proofs.Lemmas.Manifold.PL.DiscMap
import Canon.Other.Proofs.Lemmas.Manifold.PL.PolygonSquare
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# A realised disc of triangles is a piecewise-linear ball

The union of the triangles of a disc, realised by a vertex map, is the injective piecewise-affine
image of the square, and the union of its boundary edges that of the sphere.
-/

open Set
open Canon.TriangleSurface

namespace Canon

variable {α : Type*} [DecidableEq α]

/-- The boundary of a disc can be numbered by real numbers. -/
theorem TriangleSurface.IsDisc.exists_labelledRim {T : Finset (Finset α)} (hT : IsDisc T) :
    ∃ (S : Finset ℝ) (v : ℝ → α), IsLabelledRim T S v := by
  obtain ⟨l, hl⟩ := hT.exists_rim
  have h3 := hl.three_le
  let v : ℝ → α := fun x ↦ l[min ⌊x⌋₊ (l.length - 1)]'(by omega)
  have hv : ∀ (i : ℕ) (hi : i < l.length), v i = l[i] := fun i hi ↦ by
    simp [v, Nat.min_eq_left (by omega : i ≤ l.length - 1)]
  set S : Finset ℝ := (Finset.range l.length).image (Nat.cast : ℕ → ℝ) with hS
  have hmem : ∀ {x : ℝ}, x ∈ S ↔ ∃ i : ℕ, i < l.length ∧ (i : ℝ) = x := by simp [hS]
  have hrim : ∀ e, e ∈ boundary T ↔ ∃ (i : ℕ) (hi : i < l.length),
      e = {l[i], l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega))} := by
    intro e
    rw [← hl.toFinset_eq, List.mem_toFinset, List.mem_iff_getElem]
    simp only [cyclicPairs, List.length_map, List.length_zip, List.length_rotate, min_self,
      List.getElem_map, List.getElem_zip, List.getElem_rotate]
    exact exists₂_congr fun i hi ↦ eq_comm
  refine ⟨S, v, ?_, ?_, fun e ↦ ?_⟩
  · rw [hS, Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact h3
  · intro x hx y hy h
    obtain ⟨i, hi, rfl⟩ := hmem.1 hx
    obtain ⟨k, hk, rfl⟩ := hmem.1 hy
    rw [hv i hi, hv k hk] at h
    exact congrArg _ ((hl.nodup.getElem_inj_iff).1 h)
  rw [hrim]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hi, rfl⟩
    rcases (Nat.succ_le_of_lt hi).eq_or_lt with h | h
    · refine ⟨((0 : ℕ) : ℝ), (i : ℝ), ⟨hmem.2 ⟨0, by omega, rfl⟩, hmem.2 ⟨i, hi, rfl⟩,
        by exact_mod_cast (by omega : 0 < i), Or.inr fun x hx ↦ ?_⟩, ?_⟩
      · obtain ⟨k, hk, rfl⟩ := hmem.1 hx
        exact ⟨by simp, by exact_mod_cast (by omega : k ≤ i)⟩
      · rw [hv i hi, hv 0 (by omega), Finset.pair_comm]
        simp [show i + 1 = l.length from h]
    · refine ⟨(i : ℝ), ((i + 1 : ℕ) : ℝ), ⟨hmem.2 ⟨i, hi, rfl⟩, hmem.2 ⟨i + 1, h, rfl⟩,
        by exact_mod_cast i.lt_succ_self, Or.inl fun x hx ↦ ?_⟩, ?_⟩
      · obtain ⟨k, hk, rfl⟩ := hmem.1 hx
        exact (le_or_gt k i).imp (fun h' ↦ by exact_mod_cast h')
          fun h' ↦ by exact_mod_cast Nat.succ_le_of_lt h'
      · rw [hv i hi, hv (i + 1) h]
        simp [Nat.mod_eq_of_lt h]
  · rintro ⟨a, b, ⟨ha, hb, hab, hx⟩, rfl⟩
    obtain ⟨i, hi, rfl⟩ := hmem.1 ha
    obtain ⟨k, hk, rfl⟩ := hmem.1 hb
    rw [Nat.cast_lt] at hab
    rw [hv i hi, hv k hk]
    rcases hx with hx | hx
    · obtain rfl : k = i + 1 := by
        have h := hx _ (hmem.2 ⟨i + 1, by omega, rfl⟩)
        simp only [Nat.cast_le] at h
        omega
      exact ⟨i, hi, by simp [Nat.mod_eq_of_lt hk]⟩
    · have h₀ := (hx _ (hmem.2 ⟨0, by omega, rfl⟩)).1
      have h₁ := (hx _ (hmem.2 ⟨l.length - 1, by omega, rfl⟩)).2
      simp only [Nat.cast_le] at h₀ h₁
      obtain rfl : i = 0 := by omega
      obtain rfl : k = l.length - 1 := by omega
      refine ⟨l.length - 1, hk, ?_⟩
      rw [Finset.pair_comm]
      simp [show l.length - 1 + 1 = l.length by omega]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A disc of triangles realised by affinely independent triangles which meet only in common faces
is the image of a piecewise-affine injective map of the square, the boundary edges that of the
sphere. -/
theorem TriangleSurface.IsDisc.exists_bijOn_plBall {T : Finset (Finset α)} (hT : IsDisc T)
    {g : α → E}
    (hind : ∀ t ∈ T, AffineIndependent ℝ fun x : t ↦ g x)
    (hint : ∀ s ∈ T, ∀ t ∈ T, convexHull ℝ (g '' s) ∩ convexHull ℝ (g '' t) ⊆
      convexHull ℝ (g '' ↑(s ∩ t))) :
    ∃ j, IsPiecewiseAffineBijOn j (plBall 2) (⋃ t ∈ T, convexHull ℝ (g '' t)) ∧
      j '' plSphere 1 = ⋃ e ∈ boundary T, convexHull ℝ (g '' e) := by
  obtain ⟨S, v, hl⟩ := hT.exists_labelledRim
  obtain ⟨φ, hφ, hside⟩ := exists_bijOn_modelPolygon hT hl hind hint
  obtain ⟨ψ, hψ, hψr⟩ := exists_bijOn_square_modelPolygon hl.three_le
  refine ⟨φ ∘ ψ, hφ.comp hψ, ?_⟩
  have himg : ∀ a b, IsCyclicSide S a b →
      φ '' segment ℝ (parabolaVertex a) (parabolaVertex b) =
        convexHull ℝ (g '' ↑({v a, v b} : Finset α)) := fun a b h ↦ by
    rw [image_segment_of_lineMap (hside a b h), Finset.coe_pair, image_pair, convexHull_pair]
  rw [image_comp, hψr]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, ⟨a, b, hab, hz⟩, rfl⟩
    exact mem_iUnion₂.2 ⟨_, hl.mem_boundary hab, (himg a b hab).le ⟨z, hz, rfl⟩⟩
  · intro x hx
    obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 hx
    obtain ⟨a, b, hab, rfl⟩ := (hl.boundary_iff e).1 he
    obtain ⟨z, hz, rfl⟩ := (himg a b hab).ge hxe
    exact ⟨z, ⟨a, b, hab, hz⟩, rfl⟩

end Canon
