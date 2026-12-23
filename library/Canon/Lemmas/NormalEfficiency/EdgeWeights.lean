/-
A normal surface is determined by the numbers of its points on the edges.
-/
import Canon.Lemmas.NormalSurface.Gluing.CoordinateVectors
import Canon.Lemmas.NormalSurface.Gluing.CoordinateWeight
import Canon.Lemmas.ThreeDIndex.Surfaces

/-!
# Normal surfaces and their points on the edges

A subset of the space of a gluing that is made of the discs of a normal surface meets every edge in
as many points as the vector of the surface says, if no edge is glued to itself reversed.  These
numbers determine the vector.

## Main results

* `ComparisonTheorems.NormalEfficiency.eq_of_weightAt_eq`
* `ComparisonTheorems.NormalEfficiency.encard_inter_simplexSet`
-/

open Set TuraevViro TuraevViro.GluedTetrahedra NormalSurface TetrahedralGluing

namespace ComparisonTheorems.NormalEfficiency

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- **The numbers of points on the edges determine a normal surface.** -/
theorem eq_of_weightAt_eq {N N' : T.NormalSurface} (h : ∀ t s, N.weightAt t s = N'.weightAt t s) :
    N = N' := by
  have key : ∀ t, N.tri t = N'.tri t ∧ N.quad t = N'.quad t := fun t => by
    have hq : ∀ (N : T.NormalSurface) (i j : Fin 3), i ≠ j → N.quad t i = 0 ∨ N.quad t j = 0 :=
      fun N i j hij => by
        by_contra! hne
        exact hij (N.admissible t i j hne.1 hne.2)
    have w : ∀ (a c : Fin 4) (hac : a ≠ c) (i j : Fin 3),
        ({k | k ≠ TetEdge.parameterIndex ⟨{a, c}, Finset.card_pair hac⟩} : Finset (Fin 3)) =
          {i, j} ∧ i ≠ j → N.tri t a + N.tri t c + (N.quad t i + N.quad t j) =
            N'.tri t a + N'.tri t c + (N'.quad t i + N'.quad t j) := fun a c hac i j hij => by
      rw [← N.weightAt_eq t a c hac i j hij, ← N'.weightAt_eq t a c hac i j hij, h]
    have w01 := w 0 1 (by decide) 1 2 (by decide)
    have w23 := w 2 3 (by decide) 1 2 (by decide)
    have w02 := w 0 2 (by decide) 0 2 (by decide)
    have w13 := w 1 3 (by decide) 0 2 (by decide)
    have w03 := w 0 3 (by decide) 0 1 (by decide)
    have w12 := w 1 2 (by decide) 0 1 (by decide)
    have a1 := hq N 0 1 (by decide)
    have a2 := hq N 0 2 (by decide)
    have a3 := hq N 1 2 (by decide)
    have b1 := hq N' 0 1 (by decide)
    have b2 := hq N' 0 2 (by decide)
    have b3 := hq N' 1 2 (by decide)
    refine ⟨funext fun a => ?_, funext fun j => ?_⟩
    · fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
    · fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
  exact NormalSurface.ext (funext fun t => (key t).1) (funext fun t => (key t).2)

/-- **A set off the vertices meets an edge of the space as often as the edge of a tetrahedron**, if
no edge is glued to itself reversed. -/
theorem encard_inter_simplexSet {τ : Type} {g : TetrahedralGluing τ} (hrev : g.HasNoReversedEdge)
    {S : Set g.space} (hS : ∀ t a, cornerPoint a ∉ g.tetrahedronPart t S) (t : τ) {b c : Fin 4}
    (hbc : b ≠ c) :
    (S ∩ g.simplexSet t {b, c}).encard = (g.tetrahedronPart t S ∩ edgeOf b c).encard := by
  have h : S ∩ g.simplexSet t {b, c} =
      (fun x => Quot.mk g.Glued ⟨t, x⟩) '' (g.tetrahedronPart t S ∩ edgeOf b c) := by
    ext z
    constructor
    · rintro ⟨hz, x, hx, rfl⟩
      exact ⟨x, ⟨hz, fun i hib hic => hx i (by simp [hib, hic])⟩, rfl⟩
    · rintro ⟨x, ⟨hz, hx⟩, rfl⟩
      exact ⟨hz, x, fun i hi => hx i (by simp_all) (by simp_all), rfl⟩
  rw [h, InjOn.encard_image]
  let C := g.edgeClass ⟨(t, b, c), hbc⟩
  have hC : C ≠ g.reverseClass C := fun e => hrev t b c hbc (congrArg Subtype.val e)
  have hpt : ∀ x ∈ g.tetrahedronPart t S ∩ edgeOf b c, ∃ s : Ioo (0 : ℝ) 1,
      x = edgePoint b c s s.2.1.le s.2.2.le ∧ g.classPoint C s = Quot.mk g.Glued ⟨t, x⟩ := by
    rintro x ⟨hx, hxe⟩
    have h0 : (x : Fin 4 → ℝ) b ≠ 0 := fun e => hS t c ((eq_cornerPoint_iff c x).2 (fun i hi => by
      by_cases hib : i = b
      · rw [hib, e]
      · exact hxe i hib hi) ▸ hx)
    have h1 : (x : Fin 4 → ℝ) c ≠ 0 := fun e => hS t b ((eq_cornerPoint_iff b x).2 (fun i hi => by
      by_cases hic : i = c
      · rw [hic, e]
      · exact hxe i hi hic) ▸ hx)
    have hc := coord_right_of_mem_edgeOf hbc hxe
    let s : Ioo (0 : ℝ) 1 := ⟨(x : Fin 4 → ℝ) b, lt_of_le_of_ne (x.2.1 b) h0.symm,
      by linarith [lt_of_le_of_ne (x.2.1 c) h1.symm, show (x : Fin 4 → ℝ) c = x.1 c from rfl]⟩
    have hx' : x = edgePoint b c s s.2.1.le s.2.2.le := eq_edgePoint_of_mem hbc hxe
    exact ⟨s, hx', congrArg (fun y => Quot.mk g.Glued ⟨t, y⟩) hx'.symm⟩
  intro x hx y hy hxy
  obtain ⟨s, rfl, hs⟩ := hpt x hx
  obtain ⟨s', rfl, hs'⟩ := hpt y hy
  have hmem : (C, s) ∈ g.edgeAddresses (g.classPoint C s') := by
    rw [hs'.trans (hxy.symm.trans hs.symm), g.edgeAddresses_classPoint]
    exact mem_insert _ _
  rw [g.edgeAddresses_classPoint] at hmem
  rcases hmem with h | h
  · obtain rfl : s = s' := (Prod.ext_iff.1 h).2
    rfl
  · exact absurd (Prod.ext_iff.1 h).1 hC

/-- **The points on an edge** of a surface that is made of the discs of a normal surface. -/
theorem encard_inter_simplexSet_eq_weightAt {g : TetrahedralGluing T.Tet}
    (hrev : g.HasNoReversedEdge) {N : T.NormalSurface} {S : Set g.space}
    (h : g.HasPieceCoordinates S N.pieceCoordinates) (t : T.Tet) (s : TetEdge) :
    (S ∩ g.simplexSet t s.1).encard = N.weightAt t s := by
  obtain ⟨s, hs⟩ := s
  obtain ⟨b, c, hbc, rfl⟩ := Finset.card_eq_two.1 hs
  obtain ⟨a, ha⟩ : ∃ a, a ∉ ({b, c} : Finset (Fin 4)) := by
    by_contra! hall
    exact absurd (Finset.card_le_card fun a (_ : a ∈ Finset.univ) => hall a) (by simp [hs])
  have hab : a ≠ b ∧ a ≠ c := by simpa using ha
  have harc : ∀ c, a ≠ c → arcSum N.pieceCoordinates (t, a) c = faceArcs N.tri N.quad t a c :=
    fun c hc => by
      rw [arcSum_eq_faceArcs _ N.pieceCoordinates_octagon t hc]
      simp only [N.pieceCoordinates_tri, N.pieceCoordinates_quad]
  rw [encard_inter_simplexSet hrev (fun t a => h.cornerPoint_notMem t a) t hbc,
    g.encard_tetrahedronPart_inter_edgeOf h t hab.1 hab.2 hbc, harc b hab.1, harc c hab.2,
    N.weightAt_eq_faceArcs t _ a ha, Finset.sum_pair hbc]

end ComparisonTheorems.NormalEfficiency
