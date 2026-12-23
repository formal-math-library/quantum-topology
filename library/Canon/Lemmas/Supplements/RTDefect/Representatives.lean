/-
Subdivisions of decorated spheres that triangulate the round sphere.
-/
import Canon.Lemmas.FurtherTheory.PointDefects.MappingCylinder
import Canon.Lemmas.Supplements.RTDefect.Realisable
import Canon.Lemmas.FieldTheoryResults.RTDefect.UnderlyingIso

/-!
# Decorated spheres and the round sphere

A decorated sphere is piecewise linearly homeomorphic to the boundary of a tetrahedron.  On the
simplices of a subdivision the homeomorphism is linear, so this subdivision triangulates the round
sphere.

## Main results

* `Supplements.exists_equivalent_isRealisable`: every decorated sphere has such a subdivision.
-/

open Finset DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect FurtherTheory.PointDefects
open FurtherTheory.RTDefect FurtherNotions.RTDefect FieldTheoryResults.RTDefect

universe u

namespace Supplements

section Charts

variable {n c : ℕ} {L : Fin (n + 1) → Type u} (P : StratifiedComplex L c)

/-- A piecewise linear map is linear on the simplices of a subdivision. -/
theorem exists_iso_linear {Q : StratifiedComplex (bulkLabels.{u} n) c} (e : Iso P.underlying Q) :
    ∃ (R : StratifiedComplex L c) (_ : Iso R P) (E : Iso R.underlying Q) (g : ℕ → ℕ → ℝ),
      ∀ x, (E.toHomeomorph x).1 = evalAt R.underlying g x := by
  classical
  let f (z : P.Space) : ℕ → ℝ :=
    (e.toHomeomorph ((Homeomorph.setCongr (points_underlying P)).symm z)).1
  choose U hU A hA using e.isPL
  obtain ⟨K, -, hK⟩ := isCompact_univ.elim_nhds_subcover U fun x _ => hU x
  obtain ⟨R, g, C, hC, hlab, hmem, hpiece, htop⟩ := exists_linear_subdivision P f
    (continuous_subtype_val.comp (e.toHomeomorph.continuous.comp (Homeomorph.continuous _)))
    Q.vertexFinset (fun z k hk => (e.toHomeomorph _).2.2.1 k hk) (K.biUnion A) fun z => by
      obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.1
        (hK (Set.mem_univ ((Homeomorph.setCongr (points_underlying P)).symm z)))
      obtain ⟨a, ha, hza⟩ := hA x _ hzx
      exact ⟨a, mem_biUnion.2 ⟨x, hx, ha⟩, hza⟩
  have H : IsLinearChart R P g C := ⟨hC, hlab, fun s t k hs ht hsT htT hsupp _ => by
    obtain ⟨V, hV, -, -, hVne, hsgn⟩ := htop s k hs hsT
    obtain rfl : V = t := eq_of_subset_of_card_le (fun l hl => by
      by_contra hlt
      obtain ⟨j, hj⟩ := hVne l hl
      exact hj (hsupp j l hlt)) (by omega)
    exact hsgn⟩
  obtain ⟨E, hE⟩ := exists_iso_of_isLinearChart H
  let g' (i : ℕ) : ℕ → ℝ := if hi : g i ∈ P.points then f ⟨g i, hi⟩ else 0
  refine ⟨R, E, (isoUnderlying E).trans e, g', fun x => ?_⟩
  let y : R.Space := Homeomorph.setCongr (points_underlying R) x
  have hs := y.2.2.2.1
  have hx : (((isoUnderlying E).trans e).toHomeomorph x).1 = f (E.toHomeomorph y) := rfl
  rw [hx, hE, evalAt_eq_sum R.underlying g' x (s := R.support y.1)
    (vertexFinset_underlying R ▸ subset_vertexFinset hs) (support_underlying R _).subset]
  refine hpiece _ hs y subset_rfl g' fun i _ z hz => ?_
  simp only [g', dif_pos (hz ▸ z.2 : g i ∈ P.points)]
  exact congrArg f (Subtype.ext hz)

end Charts

/-- The triangles of a surface with the other orientation. -/
theorem HasTriangles.reverse {L : Fin 4 → Type u} {K : StratifiedComplex L 1}
    {A : Set (ℕ × ℕ × ℕ)} (h : HasTriangles K A) :
    HasTriangles K.reverse ((fun t => (t.1, t.2.2, t.2.1)) '' A) where
  isTri := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨h₁, h₂, h₃⟩ := h.isTri t ht
    have h' : IsTri K.reverse (-1) t.1 t.2.1 t.2.2 := ⟨h₁, h₂, by
      rw [orient_reverse (h.isTri t ht).isTop, neg_mul, neg_mul, h₃]⟩
    exact neg_neg (1 : ℤˣ) ▸ h'.swap
  exists_subset s hs := by
    obtain ⟨t, ht, hst⟩ := h.exists_subset s hs
    exact ⟨_, ⟨t, ht, rfl⟩, hst.trans (by rw [pair_comm])⟩

/-- Both orientations of the boundary of a tetrahedron are realised. -/
theorem isRealisable_joinSphere {D : DefectTQFT.DefectData.{u} 3} (r : D.Label 3) (o : ℤˣ) :
    IsRealisable
      (joinSphere 1 (⟨3, r⟩ : Σ i, D.Label i) o (StratifiedComplex.empty D.Label 4)) := by
  rcases Int.units_eq_one_or o with rfl | rfl
  · exact isRealisable_tetrahedron r
  · rw [← reverse_joinSphere]
    have h := hasTriangles_tetrahedron r
    have hf : Set.InjOn (Equiv.swap 0 2) (tetrahedronComplex r).vertices :=
      (Equiv.injective _).injOn
    have h₁ := h.reverse
    have h₂ := h.map hf
    simp only [Set.image_insert_eq, Set.image_singleton] at h₁ h₂
    change HasTriangles _ {(2, 0, 6), (0, 2, 4), (0, 4, 6), (2, 6, 4)} at h₂
    refine h₁.isRealisable (h₂.of_subset ?_ ?_) ((isRealisable_tetrahedron r).map hf)
    · have h := h₂.isTri
      simp only [Set.forall_mem_insert, Set.mem_singleton_iff, forall_eq] at h ⊢
      exact ⟨h.1.rotate.rotate, h.2.1.rotate.rotate, h.2.2.2, h.2.2.1⟩
    · simp only [Set.forall_mem_insert, Set.exists_mem_insert, Set.mem_singleton_iff, forall_eq,
        exists_eq_left]
      decide

/-- Every decorated sphere has a subdivision that triangulates a smooth surface. -/
theorem exists_equivalent_isRealisable {D : DefectTQFT.DefectData.{u} 3}
    {S : StratifiedComplex D.Label 1} (hS : IsDefectSphere D.adjacency (i := 0) S) :
    ∃ R : StratifiedComplex D.Label 1, Equivalent R S ∧ IsRealisable R := by
  obtain ⟨o, ⟨e⟩⟩ := hS.2
  obtain ⟨R, E, E', g, hg⟩ := exists_iso_linear S e
  obtain ⟨F, T, v, h⟩ := isRealisable_joinSphere (D := DefectData.closed.{u} 3) ⟨⟨⟩, rfl⟩ o
  obtain ⟨T', v', h', -⟩ := exists_isRealisation_of_linear h rfl E' hg
  refine ⟨R, ⟨E⟩, IsRealisable.congr ⟨F, T', v', h'⟩ (faces_underlying R).symm fun s hs h3 => ?_⟩
  obtain ⟨⟨i, ⟨⟨⟩, rfl⟩⟩, hx⟩ := Option.isSome_iff_exists.1 (mem_faces.1 hs)
  exact (isTop_of_underlying ⟨_, hx, by rw [h3]; rfl⟩).2.symm

end Supplements
