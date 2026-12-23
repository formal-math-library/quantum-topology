/-
Normal surfaces in small ideal triangulations.
-/
import Canon.Lemmas.ThreeDIndex.Examples
import Canon.ThreeDIndex.NormalSurface
import Mathlib.Data.Fintype.Sum

/-!
# Normal surfaces in small triangulations

* `cuspLink`: the vertex links; `twistedTorus`, `foldedQuads`: surfaces that are not links.
* `eulerChar_figureEight`: in the figure-eight triangulation three times the Euler characteristic
  is minus the number of quadrilaterals.
* `connected_iff`: connectedness from a labelling of the discs.
-/

noncomputable section

open Finset Equiv

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

namespace NormalSurface

/-- The weight at an edge of a tetrahedron, written out. -/
theorem weightAt_eq (S : T.NormalSurface) (t : T.Tet) (a c : Fin 4) (h : a ≠ c) (i j : Fin 3)
    (hij : ({k | k ≠ TetEdge.parameterIndex ⟨{a, c}, Finset.card_pair h⟩} : Finset (Fin 3)) = {i, j} ∧
      i ≠ j) :
    S.weightAt t ⟨{a, c}, Finset.card_pair h⟩ =
      S.tri t a + S.tri t c + (S.quad t i + S.quad t j) := by
  rw [weightAt, hij.1, Finset.sum_pair h, Finset.sum_pair hij.2]

/-- A labelling constant along common arcs separates the components. -/
theorem label_eq_of_isConnected {κ : Type*} (S : T.NormalSurface) (label : Disc T → κ)
    (hinv : ∀ f c, c ≠ (T.side (f, false)).2 →
      ∀ p ∈ List.zip (S.arcDiscs (T.side (f, false)).1 (T.side (f, false)).2 c)
        (S.arcDiscs (T.side (f, true)).1 (T.side (f, true)).2 (T.perm f c)), label p.1 = label p.2)
    (h : S.IsConnected) {x y : Disc T} (hx : S.HasDisc x) (hy : S.HasDisc y) :
    label x = label y := by
  have := h.2 x y hx hy
  clear hx hy
  induction this with
  | rel x y h =>
    obtain ⟨f, c, hc, hm⟩ := h
    exact hinv f c hc _ hm
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

/-- The number of parallel discs of a type. -/
@[reducible] def discCount (S : T.NormalSurface) (t : T.Tet) (k : Fin 4 ⊕ Fin 3) : ℕ :=
  Sum.elim (S.tri t) (S.quad t) k

/-- Two discs share an arc, as a condition on finite lists. -/
abbrev SharesArc [DecidableEq T.Tet] (S : T.NormalSurface) (x y : Disc T) : Prop :=
  ∃ f c, c ≠ (T.side (f, false)).2 ∧
    ((S.arcDiscs (T.side (f, false)).1 (T.side (f, false)).2 c).zip
      (S.arcDiscs (T.side (f, true)).1 (T.side (f, true)).2 (T.perm f c))).any
        (fun p => decide (p = (x, y))) = true

/-- Discs joined to one of them by chains of falling rank make a connected surface. -/
theorem isConnected_of_rank [DecidableEq T.Tet] (S : T.NormalSurface) (root : Disc T) (hroot : S.HasDisc root)
    (rank : Disc T → ℕ)
    (h : ∀ t k, ∀ i : Fin (S.discCount t k), (t, k, (i : ℕ)) = root ∨
      ∃ t' k', ∃ i' : Fin (S.discCount t' k'), rank (t', k', i') < rank (t, k, i) ∧
        (S.SharesArc (t, k, i) (t', k', i') ∨ S.SharesArc (t', k', i') (t, k, i))) :
    S.IsConnected := by
  refine ⟨⟨root, hroot⟩, ?_⟩
  have link : ∀ x y, S.SharesArc x y → S.DiscLink x y := by
    rintro x y ⟨f, c, hc, ha⟩
    obtain ⟨p, hp, he⟩ := List.any_eq_true.1 ha
    exact ⟨f, c, hc, of_decide_eq_true he ▸ hp⟩
  have reach : ∀ n, ∀ x : Disc T, rank x = n → S.HasDisc x →
      Relation.EqvGen S.DiscLink x root := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rintro ⟨t, k, i⟩ hn hx
      have hi : i < S.discCount t k := by cases k <;> exact hx
      obtain e | ⟨t', k', i', hlt, hr⟩ := h t k ⟨i, hi⟩
      · rw [← e]
        exact Relation.EqvGen.refl _
      · have hy : S.HasDisc (t', k', (i' : ℕ)) := by cases k' <;> exact i'.2
        have := ih _ (hn ▸ hlt) _ rfl hy
        obtain hr | hr := hr
        · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (link _ _ hr)) this
        · exact Relation.EqvGen.trans _ _ _
            (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (link _ _ hr))) this
  exact fun x y hx hy => Relation.EqvGen.trans _ _ _ (reach _ x rfl hx)
    (Relation.EqvGen.symm _ _ (reach _ y rfl hy))

open Classical in
/-- The link of a cusp. -/
@[reducible] def cuspLink (h : T.Cusp) : T.NormalSurface where
  tri t a := if T.cuspAt t a = h then 1 else 0
  quad _ _ := 0
  admissible := by simp
  matching f c hc := by
    have e : T.cuspAt (T.side (f, true)).1 (T.perm f c) = T.cuspAt (T.side (f, false)).1 c :=
      (Quot.sound (a := ((T.side (f, false)).1, c)) ⟨f, rfl, hc, rfl⟩).symm
    simp [faceArcs, e]

end NormalSurface

namespace IndexExamples

open IdealExamples

/-- The link of the figure-eight cusp. -/
abbrev torusLink : figureEight.NormalSurface where
  tri _ _ := 1
  quad _ _ := 0
  admissible := by decide
  matching := by unfold faceArcs; decide +kernel

/-- Two parallel copies of the link. -/
abbrev doubleLink : figureEight.NormalSurface where
  tri _ _ := 2
  quad _ _ := 0
  admissible := by decide
  matching := by unfold faceArcs; decide +kernel

/-- No discs at all. -/
abbrev noSurface : figureEight.NormalSurface where
  tri _ _ := 0
  quad _ _ := 0
  admissible := by decide
  matching := by unfold faceArcs; decide +kernel

/-- A torus or Klein bottle in the twisted double, with a quadrilateral in each tetrahedron. -/
abbrev twistedTorus : twistedDouble.NormalSurface where
  tri _ a := ![0, 1, 2, 1] a
  quad _ j := ![0, 1, 0] j
  admissible := by decide
  matching := by unfold faceArcs pairType; decide +kernel

/-- One quadrilateral in the folded tetrahedron. -/
abbrev foldedQuad : foldedTetrahedron.NormalSurface where
  tri _ _ := 0
  quad _ j := ![0, 0, 1] j
  admissible := by decide
  matching := by unfold faceArcs pairType; decide +kernel

/-- Two parallel quadrilaterals, joined into one surface by the folding. -/
abbrev foldedQuads : foldedTetrahedron.NormalSurface where
  tri _ _ := 0
  quad _ j := ![0, 0, 2] j
  admissible := by decide
  matching := by unfold faceArcs pairType; decide +kernel

/-- The link of one of the four spherical cusps of the oriented double. -/
abbrev doubleSphere : orientedDouble.NormalSurface where
  tri t a := if doubleCusp (t, a) = 0 then 1 else 0
  quad _ _ := 0
  admissible := by decide
  matching := by unfold faceArcs; decide +kernel

/-- The first of the two edges of the figure-eight triangulation. -/
abbrev edgeA : figureEight.Edge := figureEight.edge false ⟨{0, 1}, rfl⟩

/-- The second edge. -/
abbrev edgeB : figureEight.Edge := figureEight.edge false ⟨{0, 2}, rfl⟩

open NormalSurface in
/-- In the figure-eight triangulation `3 χ` is minus the number of quadrilaterals. -/
theorem eulerChar_figureEight (S : figureEight.NormalSurface) :
    3 * S.eulerChar = -∑ t, ∑ j, (S.quad t j : ℤ) := by
  classical
  have m0 : S.tri true 1 + S.quad true 0 = S.tri false 1 + S.quad false 0 :=
    S.matching (0 : Fin 4) 1 (by decide)
  have m1 : S.tri true 3 + S.quad true 2 = S.tri false 2 + S.quad false 1 :=
    S.matching (0 : Fin 4) 2 (by decide)
  have m2 : S.tri true 2 + S.quad true 1 = S.tri false 3 + S.quad false 2 :=
    S.matching (0 : Fin 4) 3 (by decide)
  have m3 : S.tri true 1 + S.quad true 2 = S.tri false 0 + S.quad false 0 :=
    S.matching (1 : Fin 4) 0 (by decide)
  have m4 : S.tri true 3 + S.quad true 0 = S.tri false 2 + S.quad false 2 :=
    S.matching (1 : Fin 4) 2 (by decide)
  have m5 : S.tri true 0 + S.quad true 1 = S.tri false 3 + S.quad false 1 :=
    S.matching (1 : Fin 4) 3 (by decide)
  have m6 : S.tri true 2 + S.quad true 2 = S.tri false 0 + S.quad false 1 :=
    S.matching (2 : Fin 4) 0 (by decide)
  have m7 : S.tri true 3 + S.quad true 1 = S.tri false 1 + S.quad false 2 :=
    S.matching (2 : Fin 4) 1 (by decide)
  have m8 : S.tri true 0 + S.quad true 0 = S.tri false 3 + S.quad false 0 :=
    S.matching (2 : Fin 4) 3 (by decide)
  have m9 : S.tri true 2 + S.quad true 0 = S.tri false 0 + S.quad false 2 :=
    S.matching (3 : Fin 4) 0 (by decide)
  have m10 : S.tri true 1 + S.quad true 1 = S.tri false 1 + S.quad false 1 :=
    S.matching (3 : Fin 4) 1 (by decide)
  have m11 : S.tri true 0 + S.quad true 2 = S.tri false 2 + S.quad false 0 :=
    S.matching (3 : Fin 4) 2 (by decide)
  have w0 : S.edgeWeight edgeA = (S.tri false 0 + S.tri false 1) + (S.quad false 1 + S.quad false 2) := by
    rw [show edgeA = figureEight.edge false ⟨{0, 1}, rfl⟩ from
      (edge_figureEight_eq_iff _ _ _ _).2 (by decide)]
    exact weightAt_eq S false 0 1 (by decide) 1 2 (by decide)
  have w1 : S.edgeWeight edgeB = (S.tri false 0 + S.tri false 2) + (S.quad false 0 + S.quad false 2) := by
    rw [show edgeB = figureEight.edge false ⟨{0, 2}, rfl⟩ from
      (edge_figureEight_eq_iff _ _ _ _).2 (by decide)]
    exact weightAt_eq S false 0 2 (by decide) 0 2 (by decide)
  have w2 : S.edgeWeight edgeB = (S.tri false 0 + S.tri false 3) + (S.quad false 0 + S.quad false 1) := by
    rw [show edgeB = figureEight.edge false ⟨{0, 3}, rfl⟩ from
      (edge_figureEight_eq_iff _ _ _ _).2 (by decide)]
    exact weightAt_eq S false 0 3 (by decide) 0 1 (by decide)
  have w3 : S.edgeWeight edgeB = (S.tri false 1 + S.tri false 2) + (S.quad false 0 + S.quad false 1) := by
    rw [show edgeB = figureEight.edge false ⟨{1, 2}, rfl⟩ from
      (edge_figureEight_eq_iff _ _ _ _).2 (by decide)]
    exact weightAt_eq S false 1 2 (by decide) 0 1 (by decide)
  have w4 : S.edgeWeight edgeA = (S.tri false 1 + S.tri false 3) + (S.quad false 0 + S.quad false 2) := by
    rw [show edgeA = figureEight.edge false ⟨{1, 3}, rfl⟩ from
      (edge_figureEight_eq_iff _ _ _ _).2 (by decide)]
    exact weightAt_eq S false 1 3 (by decide) 0 2 (by decide)
  have w5 : S.edgeWeight edgeA = (S.tri false 2 + S.tri false 3) + (S.quad false 1 + S.quad false 2) := by
    rw [show edgeA = figureEight.edge false ⟨{2, 3}, rfl⟩ from
      (edge_figureEight_eq_iff _ _ _ _).2 (by decide)]
    exact weightAt_eq S false 2 3 (by decide) 1 2 (by decide)
  have w6 : S.edgeWeight edgeB = (S.tri true 0 + S.tri true 1) + (S.quad true 1 + S.quad true 2) := by
    rw [show edgeB = figureEight.edge true ⟨{0, 1}, rfl⟩ from
      (edge_figureEight_eq_iff _ _ _ _).2 (by decide)]
    exact weightAt_eq S true 0 1 (by decide) 1 2 (by decide)
  have w7 : S.edgeWeight edgeB = (S.tri true 0 + S.tri true 2) + (S.quad true 0 + S.quad true 2) := by
    rw [show edgeB = figureEight.edge true ⟨{0, 2}, rfl⟩ from
      (edge_figureEight_eq_iff _ _ _ _).2 (by decide)]
    exact weightAt_eq S true 0 2 (by decide) 0 2 (by decide)
  have w8 : S.edgeWeight edgeA = (S.tri true 0 + S.tri true 3) + (S.quad true 0 + S.quad true 1) := by
    rw [show edgeA = figureEight.edge true ⟨{0, 3}, rfl⟩ from
      (edge_figureEight_eq_iff _ _ _ _).2 (by decide)]
    exact weightAt_eq S true 0 3 (by decide) 0 1 (by decide)
  have w9 : S.edgeWeight edgeA = (S.tri true 1 + S.tri true 2) + (S.quad true 0 + S.quad true 1) := by
    rw [show edgeA = figureEight.edge true ⟨{1, 2}, rfl⟩ from
      (edge_figureEight_eq_iff _ _ _ _).2 (by decide)]
    exact weightAt_eq S true 1 2 (by decide) 0 1 (by decide)
  have w10 : S.edgeWeight edgeB = (S.tri true 1 + S.tri true 3) + (S.quad true 0 + S.quad true 2) := by
    rw [show edgeB = figureEight.edge true ⟨{1, 3}, rfl⟩ from
      (edge_figureEight_eq_iff _ _ _ _).2 (by decide)]
    exact weightAt_eq S true 1 3 (by decide) 0 2 (by decide)
  have w11 : S.edgeWeight edgeA = (S.tri true 2 + S.tri true 3) + (S.quad true 1 + S.quad true 2) := by
    rw [show edgeA = figureEight.edge true ⟨{2, 3}, rfl⟩ from
      (edge_figureEight_eq_iff _ _ _ _).2 (by decide)]
    exact weightAt_eq S true 2 3 (by decide) 1 2 (by decide)
  have hu : (univ : Finset figureEight.Edge) = {edgeA, edgeB} := by
    ext e; rcases edge_cases e with rfl | rfl <;> simp
  have hAB : edgeA ≠ edgeB := fun e =>
    absurd ((edge_figureEight_eq_iff _ _ _ _).1 e) (by decide)
  have hf : ∀ f : Fin 4, ∑ c with c ≠ f,
      (faceArcs S.tri S.quad false f c : ℤ) =
        ∑ c, (faceArcs S.tri S.quad false f c : ℤ) - faceArcs S.tri S.quad false f f := by
    intro f
    rw [Finset.sum_filter, eq_sub_iff_add_eq]
    simp only [ne_eq, ite_not]
    rw [← Finset.sum_erase_add _ _ (mem_univ f), ← Finset.sum_erase_add (f := fun c =>
      (faceArcs S.tri S.quad false f c : ℤ)) _ (mem_univ f), if_pos rfl, add_zero]
    exact congrArg (· + _) (Finset.sum_congr rfl fun c hc => if_neg (Finset.ne_of_mem_erase hc))
  have harcs : ∑ f : figureEight.Face, ∑ c with c ≠ (figureEight.side (f, false)).2,
      (faceArcs S.tri S.quad (figureEight.side (f, false)).1 (figureEight.side (f, false)).2 c : ℤ) =
      ∑ f : Fin 4, (∑ c, (faceArcs S.tri S.quad false f c : ℤ) -
        faceArcs S.tri S.quad false f f) :=
    Finset.sum_congr rfl fun f _ => hf f
  rw [eulerChar, hu, Finset.sum_pair hAB, harcs]
  simp only [faceArcs, Fin.sum_univ_four, Fin.sum_univ_three, Fintype.sum_bool,
    show pairType (0 : Fin 4) (0 : Fin 4) = (0 : Fin 3) by decide,
    show pairType (0 : Fin 4) (1 : Fin 4) = (0 : Fin 3) by decide,
    show pairType (0 : Fin 4) (2 : Fin 4) = (1 : Fin 3) by decide,
    show pairType (0 : Fin 4) (3 : Fin 4) = (2 : Fin 3) by decide,
    show pairType (1 : Fin 4) (0 : Fin 4) = (0 : Fin 3) by decide,
    show pairType (1 : Fin 4) (1 : Fin 4) = (0 : Fin 3) by decide,
    show pairType (1 : Fin 4) (2 : Fin 4) = (2 : Fin 3) by decide,
    show pairType (1 : Fin 4) (3 : Fin 4) = (1 : Fin 3) by decide,
    show pairType (2 : Fin 4) (0 : Fin 4) = (1 : Fin 3) by decide,
    show pairType (2 : Fin 4) (1 : Fin 4) = (2 : Fin 3) by decide,
    show pairType (2 : Fin 4) (2 : Fin 4) = (0 : Fin 3) by decide,
    show pairType (2 : Fin 4) (3 : Fin 4) = (0 : Fin 3) by decide,
    show pairType (3 : Fin 4) (0 : Fin 4) = (2 : Fin 3) by decide,
    show pairType (3 : Fin 4) (1 : Fin 4) = (1 : Fin 3) by decide,
    show pairType (3 : Fin 4) (2 : Fin 4) = (0 : Fin 3) by decide,
    show pairType (3 : Fin 4) (3 : Fin 4) = (0 : Fin 3) by decide]
  norm_num
  omega

end IndexExamples

end TuraevViro.GluedTetrahedra

end
