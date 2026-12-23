import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Normal
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Potential

/-!
# Parts of a pattern

Points closed under all arcs form a pattern whose curves are curves of the whole one, so normal
coordinates of complementary parts add up. A reduced pattern whose coordinates are no sum of two
admissible non-zero ones is therefore connected.

## Main definitions

* `Canon.TetraComplex.Pattern.ofClosed`: the pattern on a closed set of points.
-/

namespace Canon.TetraComplex.Pattern

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P : K.Pattern}

/-- The pattern on a set of points that is closed under all arcs. -/
def ofClosed (P : K.Pattern) (S : Finset (Finset V × ℤ)) (hS : S ⊆ P.pts)
    (h : ∀ F x, P.IsIncidence F x → x ∈ S → P.partner F x ∈ S) : K.Pattern where
  pts := S
  partner := P.partner
  mem_edges x hx := P.mem_edges x (hS hx)
  partner_mem F hF x hx hxF := h F x ⟨hF, hS hx, hxF⟩ hx
  partner_subset F hF x hx := P.partner_subset F hF x (hS hx)
  partner_partner F hF x hx := P.partner_partner F hF x (hS hx)
  partner_ne F hF x hx := P.partner_ne F hF x (hS hx)
  noncrossing F hF x hx hxF z hz := P.noncrossing F hF x (hS hx) hxF z (hS hz)

variable {S : Finset (Finset V × ℤ)} {hS : S ⊆ P.pts}
  {h : ∀ F x, P.IsIncidence F x → x ∈ S → P.partner F x ∈ S} {s : Finset V}

/-- The points of a part on a tetrahedron are points of the whole. -/
theorem mem_ptsIn_of_ofClosed {x : Finset V × ℤ} (hx : x ∈ (P.ofClosed S hS h).ptsIn s) :
    x ∈ P.ptsIn s :=
  Finset.mem_filter.2 ⟨hS (Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hx).2⟩

/-- The curves of a part are curves of the whole pattern. -/
theorem curve_ofClosed (hs : s ∈ K.tets) (x : (P.ofClosed S hS h).ptsIn s) :
    (P.ofClosed S hS h).curve hs x = P.curve hs ⟨x, mem_ptsIn_of_ofClosed x.2⟩ := by
  have hbig : P.IsClosedIn s ((P.ofClosed S hS h).curve hs x) :=
    have hc := isClosedIn_curve (P := P.ofClosed S hS h) hs x
    ⟨fun y hy => hS (hc.mem_pts y hy), hc.subset, hc.partner_mem⟩
  have hinS : P.IsClosedIn s {y ∈ P.ptsIn s | y ∈ S} :=
    ⟨fun y hy => (Finset.mem_filter.1 (Finset.mem_filter.1 hy).1).1,
      fun y hy => (Finset.mem_filter.1 (Finset.mem_filter.1 hy).1).2, fun y hy F hF hFs =>
      Finset.mem_filter.2 ⟨isClosedIn_ptsIn.partner_mem y (Finset.mem_filter.1 hy).1 F hF hFs,
        h F y (isIncidence_of_mem_trianglesAt (Finset.mem_filter.1 (Finset.mem_filter.1 hy).1).1 hF)
          (Finset.mem_filter.1 hy).2⟩⟩
  have hsub : P.curve hs ⟨x, mem_ptsIn_of_ofClosed x.2⟩ ⊆ {y ∈ P.ptsIn s | y ∈ S} :=
    hinS.curve_subset hs (Finset.mem_filter.2
      ⟨mem_ptsIn_of_ofClosed x.2, (Finset.mem_filter.1 x.2).1⟩)
  have hsmall : (P.ofClosed S hS h).IsClosedIn s (P.curve hs ⟨x, mem_ptsIn_of_ofClosed x.2⟩) :=
    ⟨fun y hy => (Finset.mem_filter.1 (hsub hy)).2, (isClosedIn_curve hs _).subset,
      (isClosedIn_curve hs _).partner_mem⟩
  exact Finset.Subset.antisymm (hsmall.curve_subset hs (self_mem_curve hs _))
    (hbig.curve_subset hs (self_mem_curve (P := P.ofClosed S hS h) hs x))

/-- A part of a reduced pattern is reduced. -/
theorem IsReduced.ofClosed (hR : P.IsReduced) : (P.ofClosed S hS h).IsReduced := by
  intro s hs x y hxy he
  have hy : (y : Finset V × ℤ) ∈ (P.ofClosed S hS h).curve hs x := mem_curve.2 ⟨y.2, hxy⟩
  rw [curve_ofClosed] at hy
  obtain ⟨hy', hxy'⟩ := mem_curve.1 hy
  exact Subtype.ext (congrArg Subtype.val
    (hR s hs ⟨x, mem_ptsIn_of_ofClosed x.2⟩ ⟨y, hy'⟩ hxy' he) :)

/-- The curves of a part are those curves of the whole that have a point in it. -/
theorem curvesIn_ofClosed (hs : s ∈ K.tets) :
    (P.ofClosed S hS h).curvesIn s = {C ∈ P.curvesIn s | ∃ y ∈ C, y ∈ S} := by
  ext C
  rw [Finset.mem_filter, mem_curvesIn hs, mem_curvesIn hs]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⟨_, (curve_ofClosed hs x).symm⟩, x, self_mem_curve hs x, (Finset.mem_filter.1 x.2).1⟩
  · rintro ⟨⟨x, rfl⟩, y, hy, hyS⟩
    obtain ⟨hy', hc⟩ := curve_eq_of_mem hs hy
    exact ⟨⟨y, Finset.mem_filter.2 ⟨hyS, (Finset.mem_filter.1 hy').2⟩⟩,
      (curve_ofClosed hs _).trans hc⟩

/-- A pattern whose coordinates are no sum of two admissible non-zero ones is connected. -/
theorem IsReduced.isConnected_of_indecomposable (hR : P.IsReduced) (hne : P.pts.Nonempty)
    (hind : ∀ u u' : Finset V → Finset V → ℕ, K.IsAdmissible u → K.IsAdmissible u' →
      (∀ s ∈ K.tets, ∀ U ∈ discParts s, u s U + u' s U = P.coord s U) →
      (∀ s ∈ K.tets, ∀ U ∈ discParts s, u s U = 0) ∨
        ∀ s ∈ K.tets, ∀ U ∈ discParts s, u' s U = 0) :
    P.IsConnected := by
  classical
  refine ⟨hne, fun f hf x hx y hy => by_contra fun hxy => ?_⟩
  let A := {z ∈ P.pts | f z = f x}
  let B := {z ∈ P.pts | ¬ f z = f x}
  have hA : ∀ F z, P.IsIncidence F z → z ∈ A → P.partner F z ∈ A := fun F z hi hz =>
    Finset.mem_filter.2 ⟨hi.partner.2.1, (hf F z hi).trans (Finset.mem_filter.1 hz).2⟩
  have hB : ∀ F z, P.IsIncidence F z → z ∈ B → P.partner F z ∈ B := fun F z hi hz =>
    Finset.mem_filter.2 ⟨hi.partner.2.1,
      fun e => (Finset.mem_filter.1 hz).2 ((hf F z hi).symm.trans e)⟩
  let PA := P.ofClosed A (Finset.filter_subset _ _) hA
  let PB := P.ofClosed B (Finset.filter_subset _ _) hB
  have hadd : ∀ s ∈ K.tets, ∀ U ∈ discParts s, PA.coord s U + PB.coord s U = P.coord s U := by
    intro s hs U _
    simp only [coord, PA, PB, curvesIn_ofClosed hs]
    rw [← Finset.card_union_of_disjoint, ← Finset.filter_union]
    · refine congrArg Finset.card (congrArg (Finset.filter _) ?_)
      ext C
      simp only [Finset.mem_union, Finset.mem_filter]
      refine ⟨fun h => h.elim And.left And.left, fun hC => ?_⟩
      obtain ⟨z, rfl⟩ := (mem_curvesIn hs).1 hC
      have hz := (Finset.mem_filter.1 z.2).1
      by_cases h : f z = f x
      · exact Or.inl ⟨hC, z, self_mem_curve hs z, Finset.mem_filter.2 ⟨hz, h⟩⟩
      · exact Or.inr ⟨hC, z, self_mem_curve hs z, Finset.mem_filter.2 ⟨hz, h⟩⟩
    · rw [Finset.disjoint_left]
      intro C hC hC'
      obtain ⟨hCA, -⟩ := Finset.mem_filter.1 hC
      obtain ⟨hCB, -⟩ := Finset.mem_filter.1 hC'
      obtain ⟨hCP, a, haC, ha⟩ := Finset.mem_filter.1 hCA
      obtain ⟨-, b, hbC, hb⟩ := Finset.mem_filter.1 hCB
      obtain ⟨z, rfl⟩ := (mem_curvesIn hs).1 hCP
      have hcl : P.IsClosedIn s {w ∈ P.ptsIn s | f w = f z} := by
        refine ⟨fun w hw => (Finset.mem_filter.1 (Finset.mem_filter.1 hw).1).1,
          fun w hw => (Finset.mem_filter.1 (Finset.mem_filter.1 hw).1).2,
          fun w hw F hF hFs => ?_⟩
        obtain ⟨hw, hwf⟩ := Finset.mem_filter.1 hw
        exact Finset.mem_filter.2 ⟨isClosedIn_ptsIn.partner_mem w hw F hF hFs,
          (hf F w (isIncidence_of_mem_trianglesAt (Finset.mem_filter.1 hw).1 hF)).trans hwf⟩
      have hsub := hcl.curve_subset hs (Finset.mem_filter.2 ⟨z.2, rfl⟩)
      exact (Finset.mem_filter.1 hb).2 (((Finset.mem_filter.1 (hsub hbC)).2.trans
        (Finset.mem_filter.1 (hsub haC)).2.symm).trans (Finset.mem_filter.1 ha).2)
  have hpos : ∀ Q : K.Pattern, Q.IsReduced → ∀ z ∈ Q.pts,
      (∀ s ∈ K.tets, ∀ U ∈ discParts s, Q.coord s U = 0) → False := by
    intro Q hQ z hz h0
    obtain ⟨s, hs, hsub, h2⟩ := K.mem_edges.1 (Q.mem_edges z hz)
    have hpos : 0 < Q.count z.1 := Finset.card_pos.2 ⟨z, Finset.mem_filter.2 ⟨hz, rfl⟩⟩
    rw [hQ.count_eq_crossing hs hsub h2, crossing,
      Finset.sum_eq_zero fun U hU => h0 s hs U (Finset.mem_filter.1 hU).1] at hpos
    exact hpos.false
  rcases hind PA.coord PB.coord hR.ofClosed.isAdmissible_coord hR.ofClosed.isAdmissible_coord
    hadd with h0 | h0
  · exact hpos PA hR.ofClosed x (Finset.mem_filter.2 ⟨hx, rfl⟩) h0
  · exact hpos PB hR.ofClosed y (Finset.mem_filter.2 ⟨hy, fun e => hxy e.symm⟩) h0

end Canon.TetraComplex.Pattern
