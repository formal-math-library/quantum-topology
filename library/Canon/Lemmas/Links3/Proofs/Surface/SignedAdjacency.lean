import Canon.Lemmas.Surface.DartPattern.SurfaceType

/-!
# The signed adjacency matrix of a labelled dart pattern

The sides of the triangles of an ideal triangulation form a dart pattern, labelled by the edges.
The interior part of its signed adjacency matrix, `Surface.DartPattern.intAdj`, is the negative of
the official signed adjacency matrix of the triangulation when no triangle is folded, that is when
no triangle has two sides on one edge. This is so whenever all vertices lie on the boundary. At a
folded triangle the two matrices differ.

## Main results

* `Published3.Links.SignedAdjacency.intAdj_eq_neg_signedAdjacency`: the matrices agree, up to the
  sign, if no triangle is folded.
* `Published3.Links.SignedAdjacency.side_ne_of_noPuncture`: no triangle is folded if all vertices
  lie on the boundary.
* `Published3.Links.SignedAdjacency.exists_idealTriangulation`: every labelled dart pattern is the
  pattern of the sides of a triangulation.
* `Published3.Links.SignedAdjacency.exists_intAdj_ne_neg_signedAdjacency`: a triangulation with a
  folded triangle for which they differ.
-/

namespace Published3.Links.SignedAdjacency

open Surface DartPattern

universe u

variable {S F E : Type*} [TopologicalSpace S] [Fintype F] [DecidableEq E]

/-- For every triangulation the matrix of the dart pattern of its sides is the official
skew-adjacency matrix, restricted to the edges that are not on the boundary. -/
theorem intAdj_apply (T : IdealTriangulation S F E) (i j : {e : E // ¬ T.IsBoundaryEdge e}) :
    intAdj (ofSide T.side T.side_le_two) (fun p => T.side p.1 p.2) i j = T.skewAdjacency i j := by
  change ∑ p : F × Fin 3, _ = ∑ f, ∑ k : Fin 3, _
  rw [Fintype.sum_prod_type]
  rfl

/-- **The signed adjacency matrices agree**, up to the sign: for a triangulation without folded
triangles the matrix of the dart pattern of its sides is the negative of the official signed
adjacency matrix. -/
theorem intAdj_eq_neg_signedAdjacency (T : IdealTriangulation S F E)
    (h : ∀ f k, T.side f k ≠ T.side f (k + 1)) (i j : {e : E // ¬ T.IsBoundaryEdge e}) :
    intAdj (ofSide T.side T.side_le_two) (fun p => T.side p.1 p.2) i j =
      -T.signedAdjacency i j := by
  have he : ∀ i, enclosingEdges T.side i = {i} := fun i => by
    refine if_neg fun ⟨p, hp⟩ => h p.1 p.2 ?_
    have := (Finset.mem_filter.1 hp).2
    exact this.1.trans this.2.symm
  rw [intAdj_apply, IdealTriangulation.signedAdjacency, Matrix.of_apply, he, he,
    Finset.sum_singleton, Finset.sum_singleton, neg_neg]

omit [Fintype F] [DecidableEq E] in
/-- If every vertex of the triangles lies on the boundary, no triangle is folded. -/
theorem side_ne_of_noPuncture {side : F → Fin 3 → E}
    {h0 : ∀ p q r : F × Fin 3, side p.1 p.2 = side q.1 q.2 → side q.1 q.2 = side r.1 r.2 →
      p = q ∨ q = r ∨ p = r} (h : (ofSide side h0).NoPuncture) (f : F) (k : Fin 3) :
    side f k ≠ side f (k + 1) := fun he =>
  h.tw_ne_nx (f, k) (sideTwin_eq_of side h0 (e := (f, k + 1)) (fun h' => by simp at h') he.symm)

/-- The darts of a pattern are the sides of triangles: every orbit of the successor is a triangle,
whose sides are read in this order. -/
theorem exists_equiv_dart {D : Type u} (P : DartPattern D) :
    ∃ (G : Type u) (φ : G × Fin 3 ≃ D), ∀ g k, φ (g, k + 1) = P.nx (φ (g, k)) := by
  let r := Equiv.Perm.SameCycle.setoid P.nx
  let f : Quotient r × Fin 3 → D := fun p => (P.nx ^ (p.2 : ℕ)) p.1.out
  have h3 : P.nx ^ (3 : ℤ) = 1 := Equiv.ext fun d => P.nx_cube d
  have hf : ∀ g k, f (g, k + 1) = P.nx (f (g, k)) := fun g k => by
    fin_cases k
    · rfl
    · rfl
    · exact (P.nx_cube _).symm
  have hq : ∀ p, Quotient.mk r (f p) = p.1 := fun p => by
    refine (Quotient.sound (Equiv.Perm.SameCycle.symm ⟨(p.2 : ℕ), ?_⟩)).trans (Quotient.out_eq p.1)
    exact congrFun (congrArg _ (zpow_natCast P.nx p.2)) _
  refine ⟨Quotient r, Equiv.ofBijective f ⟨fun p p' h => ?_, fun d => ?_⟩, hf⟩
  · obtain ⟨g, k⟩ := p
    obtain ⟨g', k'⟩ := p'
    obtain rfl : g = g' := (hq _).symm.trans ((congrArg _ h).trans (hq _))
    have h1 := P.nx_ne g.out
    have h2 := P.nx_nx_ne g.out
    have h3 := P.nx_ne (P.nx g.out)
    fin_cases k <;> fin_cases k' <;>
      first | rfl | exact (h1 h).elim | exact (h2 h).elim | exact (h3 h).elim |
        exact (h1 h.symm).elim | exact (h2 h.symm).elim | exact (h3 h.symm).elim
  · obtain ⟨i, hi⟩ : P.nx.SameCycle (Quotient.mk r d).out d :=
      Quotient.exact (s := r) (Quotient.out_eq _)
    have hm : (P.nx ^ (i % 3)) (Quotient.mk r d).out = d := by
      conv_rhs => rw [← hi, ← Int.emod_add_mul_ediv i 3, zpow_add, zpow_mul, h3, one_zpow, mul_one]
    lift i % 3 to ℕ using Int.emod_nonneg i three_ne_zero with m hm3
    have hlt : m < 3 := by have := Int.emod_lt_of_pos i three_pos; omega
    exact ⟨(Quotient.mk r d, ⟨m, hlt⟩), hm⟩

/-- **Every labelled dart pattern is covered**: its darts are the sides of the triangles of an ideal
triangulation whose edges are the labels, and if no triangle is folded the interior part of the
signed adjacency matrix of the pattern is the negative of the official matrix. -/
theorem exists_idealTriangulation {D : Type u} [Fintype D] {P : DartPattern D} {lab : D → E}
    (h : IsLabelling P lab) (hs : Function.Surjective lab) :
    ∃ (G : Type u) (_ : Fintype G) (X : Type u) (_ : TopologicalSpace X)
      (T : IdealTriangulation X G E) (φ : G × Fin 3 ≃ D),
      (∀ g k, φ (g, k + 1) = P.nx (φ (g, k))) ∧ (∀ g k, T.side g k = lab (φ (g, k))) ∧
        ((∀ d, lab d ≠ lab (P.nx d)) → ∀ i j hi hj hi' hj',
          intAdj P lab ⟨i, hi⟩ ⟨j, hj⟩ = -T.signedAdjacency ⟨i, hi'⟩ ⟨j, hj'⟩) := by
  classical
  obtain ⟨G, φ, hφ⟩ := exists_equiv_dart P
  have : Finite G := Finite.of_surjective (fun d => (φ.symm d).1) fun g =>
    ⟨φ (g, 0), by simp⟩
  let _ : Fintype G := Fintype.ofFinite G
  let side : G → Fin 3 → E := fun g k => lab (φ (g, k))
  have h0 : ∀ p q r : G × Fin 3, side p.1 p.2 = side q.1 q.2 → side q.1 q.2 = side r.1 r.2 →
      p = q ∨ q = r ∨ p = r := fun p q r hpq hqr => by
    rcases (h _ _).1 hpq with h1 | h1
    · exact .inl (φ.injective h1).symm
    rcases (h _ _).1 hqr with h2 | h2
    · exact .inr (.inl (φ.injective h2).symm)
    · exact .inr (.inr (φ.injective (h2.trans ((congrArg P.tw h1).trans (P.tw_tw _))).symm))
  refine ⟨G, inferInstance, IdealRealization side, inferInstance,
    { side := side
      finite_faces := inferInstance
      side_surjective := fun e => ?_
      side_le_two := h0
      toHomeomorph := .refl _ }, φ, hφ, fun _ _ => rfl, fun hne i j hi hj hi' hj' => ?_⟩
  · obtain ⟨d, rfl⟩ := hs e
    exact ⟨(φ.symm d).1, (φ.symm d).2, by simp [side]⟩
  · rw [← intAdj_eq_neg_signedAdjacency _ fun g k hgk =>
      hne (φ (g, k)) (hgk.trans (congrArg lab (hφ g k)))]
    refine (Fintype.sum_equiv φ _ _ fun p => ?_).symm
    change (if lab (φ p) = i ∧ lab (φ (p.1, p.2 + 1)) = j then (1 : ℤ) else 0) -
      (if lab (φ p) = j ∧ lab (φ (p.1, p.2 + 1)) = i then 1 else 0) = _
    rw [hφ]

/-- The sides of three triangles in a row, the first one folded along the edge `0` with the loop
`1`, which is a side of the second one; the second and the third share the edge `2`. -/
def foldedSide : Fin 3 → Fin 3 → Fin 6 :=
  ![![0, 0, 1], ![1, 2, 3], ![2, 4, 5]]

/-- The triangulation by the three triangles of `foldedSide`. -/
def foldedTriangulation : IdealTriangulation (IdealRealization foldedSide) (Fin 3) (Fin 6) where
  side := foldedSide
  finite_faces := inferInstance
  side_surjective := by decide
  side_le_two := by decide
  toHomeomorph := .refl _

/-- **At a folded triangle the matrices differ**: the folded edge has no neighbours in the matrix of
the dart pattern, whereas in the official matrix it has those of the loop around it. -/
theorem exists_intAdj_ne_neg_signedAdjacency :
    ∃ i j : {e : Fin 6 // ¬ foldedTriangulation.IsBoundaryEdge e},
      intAdj (ofSide foldedTriangulation.side foldedTriangulation.side_le_two)
          (fun p => foldedTriangulation.side p.1 p.2) i j = 0 ∧
        foldedTriangulation.signedAdjacency i j = -1 := by
  have h0 : ¬ foldedTriangulation.IsBoundaryEdge 0 := fun ⟨p, _, h⟩ =>
    absurd ((h (0, 0) rfl).trans (h (0, 1) rfl).symm) (by decide)
  have h2 : ¬ foldedTriangulation.IsBoundaryEdge 2 := fun ⟨p, _, h⟩ =>
    absurd ((h (1, 1) rfl).trans (h (2, 0) rfl).symm) (by decide)
  refine ⟨⟨0, h0⟩, ⟨2, h2⟩, ?_, ?_⟩
  · rw [intAdj_apply]
    change skewAdjacency foldedSide 0 2 = 0
    decide
  · change -∑ e ∈ enclosingEdges foldedSide 0, ∑ e' ∈ enclosingEdges foldedSide 2,
      skewAdjacency foldedSide e e' = -1
    decide

end Published3.Links.SignedAdjacency
