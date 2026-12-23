/-
Triangulations whose lifted tetrahedra are the cells of the canonical decomposition.
-/
import Canon.ThreeDIndex.Subordinate
import Canon.Lemmas.ThreeDIndex.DoubledBall
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Decompositions that are triangulations

When the cells of the canonical decomposition are tetrahedra, as for the figure-eight knot
complement, a triangulation whose lifts are exactly these cells and meet along their faces as the
cells do is subordinate to the decomposition, with empty bridges.

## Main results

* `TuraevViro.GluedTetrahedra.affineIndependent_of_isPositiveTetrahedron`.
* `TuraevViro.GluedTetrahedra.isSubordinate_of_cells`.
-/

noncomputable section

open scoped Manifold
open Hyperbolic

namespace TuraevViro.GluedTetrahedra

/-- The vertices of a positive tetrahedron of the Klein model are affinely independent. -/
theorem affineIndependent_of_isPositiveTetrahedron {w : Fin 4 → OnePoint ℂ}
    (hw : IsPositiveTetrahedron w) : AffineIndependent ℝ (kleinPoint ∘ w) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 4)]
  have hrows : LinearIndependent ℝ
      (fun i : Fin 3 => kleinPoint (w i.succ) - kleinPoint (w 0)) := by
    have hdet : (Matrix.of fun (i j : Fin 3) =>
        kleinPoint (w i.succ) j - kleinPoint (w 0) j).det ≠ 0 := ne_of_gt hw
    have := Matrix.linearIndependent_rows_of_det_ne_zero hdet
    exact this
  let e : {x : Fin 4 // x ≠ 0} ≃ Fin 3 :=
    { toFun := fun x => x.1.pred x.2
      invFun := fun i => ⟨i.succ, Fin.succ_ne_zero i⟩
      left_inv := fun x => Subtype.ext (Fin.succ_pred x.1 x.2)
      right_inv := fun i => Fin.pred_succ i }
  refine (linearIndependent_equiv' e (funext fun x => ?_)).2 hrows
  simp [e, vsub_eq_sub]

/-- The vertices of a positive tetrahedron are distinct. -/
theorem injective_of_isPositiveTetrahedron {w : Fin 4 → OnePoint ℂ}
    (hw : IsPositiveTetrahedron w) : Function.Injective w := fun _ _ h =>
  (affineIndependent_of_isPositiveTetrahedron hw).injective (congrArg kleinPoint h)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {T : GluedTetrahedra M} {S : CompleteStructure ↥((𝓡∂ 3).interior M)}

/-- A side has three vertices. -/
theorem ncard_ne (b : Fin 4) : {a : Fin 4 | a ≠ b}.ncard = 3 := by
  rw [show {a : Fin 4 | a ≠ b} = {b}ᶜ from rfl, Set.ncard_compl, Nat.card_fin,
    Set.ncard_singleton]

/-- Two distinct positive tetrahedra with three common vertices have the vertices of a side in
common. -/
theorem exists_side {L L' : T.Lift S} {v : T.Lift S → Fin 4 → OnePoint ℂ}
    (hL : IsPositiveTetrahedron (v L)) (hL' : IsPositiveTetrahedron (v L'))
    (hne : Set.range (v L) ≠ Set.range (v L'))
    (h3 : 3 ≤ (Set.range (v L) ∩ Set.range (v L')).ncard) :
    ∃ b, v L b ∉ Set.range (v L') ∧
      Set.range (v L) ∩ Set.range (v L') = sideVertices v (L, b) := by
  have hi := injective_of_isPositiveTetrahedron hL
  have hi' := injective_of_isPositiveTetrahedron hL'
  obtain ⟨b, hb⟩ : ∃ b, v L b ∉ Set.range (v L') := by
    by_contra! h
    refine hne (Set.eq_of_subset_of_ncard_le (Set.range_subset_iff.2 h) ?_ (Set.finite_range _))
    rw [Set.ncard_range_of_injective hi, Set.ncard_range_of_injective hi']
  refine ⟨b, hb, Set.eq_of_subset_of_ncard_le ?_ ?_ ((Set.toFinite _).image _)⟩
  · rintro _ ⟨⟨a, rfl⟩, ha⟩
    exact ⟨a, fun (e : a = b) => hb (e ▸ ha), rfl⟩
  · refine le_trans ?_ h3
    rw [sideVertices, Set.ncard_image_of_injective _ hi, ncard_ne]

/-- The triangle is triangulated by itself. -/
theorem isPolygonTriangulation_singleton {L : T.Lift S} {b : Fin 4}
    {v : T.Lift S → Fin 4 → OnePoint ℂ} {F : Set (OnePoint ℂ)}
    (hL : IsPositiveTetrahedron (v L)) (hF : F = sideVertices v (L, b)) :
    IsPolygonTriangulation v F {(L, b)} := by
  have h : (sideVertices v (L, b)).ncard = 3 := by
    rw [sideVertices, Set.ncard_image_of_injective _ (injective_of_isPositiveTetrahedron hL),
      ncard_ne]
  subst hF
  refine ⟨h.ge, Set.injOn_singleton _ _, ?_, Set.biUnion_singleton _ _, ?_⟩
  · rintro _ rfl
    exact ⟨subset_rfl, h⟩
  · rintro _ rfl _ rfl
    simp

/-- A triangulation is subordinate to the decomposition when the vertex sets of its lifts are
exactly the cells, each of one lift, every lift is positive, and two lifts with a common face are
glued along it. -/
theorem isSubordinate_of_cells (hT : T.IsOrientedIdeal) {k : ℕ}
    {g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ} {v : T.Lift S → Fin 4 → OnePoint ℂ}
    (hg : S.IsEqualVolumeSystem g) (hv : ∀ L : T.Lift S, L.HasIdealVertices (v L))
    (hpos : ∀ L, IsPositiveTetrahedron (v L))
    (hcell : ∀ P, S.IsCanonicalCell g P ↔ ∃ L, Set.range (v L) = P)
    (hinj : Function.Injective fun L => Set.range (v L))
    (hglue : ∀ L L' b, L ≠ L' → sideVertices v (L, b) ⊆ Set.range (v L') →
      ∃ b', IsGluedSide v (L, b) (L', b')) :
    T.IsSubordinate S := by
  have hsolid : ∀ L₀ L, IsSolidIn v (Set.range (v L₀)) L ↔ L = L₀ := by
    refine fun L₀ L => ⟨fun h => hinj ?_, fun h => h ▸ ⟨subset_rfl, hpos _⟩⟩
    refine Set.eq_of_subset_of_ncard_le h.1 ?_ (Set.finite_range _)
    rw [Set.ncard_range_of_injective (injective_of_isPositiveTetrahedron (hpos L₀)),
      Set.ncard_range_of_injective (injective_of_isPositiveTetrahedron (hpos L))]
  refine ⟨hT, k, g, v, hg, hv, fun P hP => ?_, fun P hP P' hP' hne h3 => ?_, fun L => Or.inl
    ⟨_, (hcell _).2 ⟨L, rfl⟩, (hsolid L L).2 rfl⟩⟩
  · obtain ⟨L₀, rfl⟩ := (hcell P).1 hP
    refine ⟨DoubledBall.isRegular_range (affineIndependent_of_isPositiveTetrahedron (hpos L₀))
      (Set.ext fun R => ⟨?_, ?_⟩), fun L hL L' hL' _ =>
        ((hsolid L₀ L).1 hL).trans ((hsolid L₀ L').1 hL').symm⟩
    · rintro ⟨L, hL, rfl⟩
      rw [(hsolid L₀ L).1 hL]
      rfl
    · rintro rfl
      exact ⟨L₀, (hsolid L₀ L₀).2 rfl, rfl⟩
  · obtain ⟨L₀, rfl⟩ := (hcell P).1 hP
    obtain ⟨L₁, rfl⟩ := (hcell P').1 hP'
    obtain ⟨b, hb, hF⟩ := exists_side (hpos L₀) (hpos L₁) hne h3
    obtain ⟨b', hg'⟩ := hglue L₀ L₁ b (fun h => hne (by rw [h]))
      (hF ▸ Set.inter_subset_right)
    have hF' : Set.range (v L₀) ∩ Set.range (v L₁) = sideVertices v (L₁, b') :=
      hF.trans hg'.2.2
    have hb' : v L₁ b' ∉ Set.range (v L₀) := fun h => by
      have : v L₁ b' ∈ sideVertices v (L₁, b') := hF' ▸ ⟨h, b', rfl⟩
      obtain ⟨a, ha, e⟩ := this
      exact ha (injective_of_isPositiveTetrahedron (hpos L₁) e)
    have hX : ∀ (L L' : T.Lift S) c, v L c ∉ Set.range (v L') →
        Set.range (v L) ∩ Set.range (v L') = sideVertices v (L, c) →
        sidesAlong v (Set.range (v L)) (Set.range (v L')) = {(L, c)} := by
      refine fun L L' c hc hI => Set.ext fun x => ⟨fun hx => ?_, ?_⟩
      · obtain ⟨K, d⟩ := x
        obtain rfl : K = L := (hsolid L K).1 hx.1
        by_contra hd
        exact hc (hx.2 c fun hcd => hd (by rw [Set.mem_singleton_iff, hcd]))
      · rintro rfl
        exact ⟨(hsolid L L).2 rfl, fun a ha => (hI.ge ⟨a, ha, rfl⟩).2⟩
    refine ⟨[], ?_⟩
    rw [IsBridge, hX L₀ L₁ b hb hF, hX L₁ L₀ b' hb' ((Set.inter_comm _ _).trans hF')]
    refine IsLayered.nil (isPolygonTriangulation_singleton (hpos L₀) hF)
      (isPolygonTriangulation_singleton (hpos L₁) hF') ?_
    rintro _ rfl
    exact ⟨_, rfl, hg'⟩

end TuraevViro.GluedTetrahedra

end
