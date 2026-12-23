import Canon.Lemmas.NormalSurfaces.Crushing.EdgeColumns
import Canon.Published3.Triangulation.Edges
import Canon.Published3.Triangulation.FaceMap

/-!
# Face pairings and edges in the columns of a gluing

The mate of a point of a face is its image under the face pairing.  The columns of a gluing with
signs, classes of labels under the walk round an edge and the flip, are the edges of the
triangulation.

## Main results

* `Published3.Links.EdgeColumns.acrossFace_eq`: the face pairings.
* `Published3.Links.EdgeColumns.columnEquiv`: the columns and the edges.
-/

open NormalSurfaces Equiv

namespace Published3.Links.EdgeColumns

/-- **Face pairings.**  The mate of a point of the face of `t` opposite to `a` is its image under
the official face pairing. -/
theorem acrossFace_eq {τ : Type} (g : TetrahedralGluing τ) (t : τ) (a : Fin 4)
    (x : OppositeFace a) :
    acrossFace g a ⟨t, x⟩ = ⟨(g.partner (t, a)).1, (faceMap g (t, a) x).1⟩ := by
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun c => ?_)))
  obtain ⟨b, rfl⟩ := (g.vertexMap (t, a)).surjective c
  show (x.1 : Fin 4 → ℝ) ((g.vertexMap (t, a)).symm (g.vertexMap (t, a) b)) =
    stdSimplex.map (g.vertexMap (t, a)) x.1 (g.vertexMap (t, a) b)
  simp [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]

variable {τ : Type} {g : TetrahedralGluing τ} {μ : τ → ZMod 2} (hμ : IsSigning g μ)

/-- The edge of a tetrahedron that a label names. -/
def labelEdge (L : PositiveLabel μ) : τ × TuraevViro.TetrahedronEdge :=
  (L.1.1, TuraevViro.tetrahedronEdge (L.1.2 1) (L.1.2 3) (L.1.2.injective.ne (by decide)))

/-- Every edge of a tetrahedron has a label. -/
theorem exists_labelEdge_eq (x : τ × TuraevViro.TetrahedronEdge) :
    ∃ L : PositiveLabel μ, labelEdge L = x := by
  obtain ⟨t, ⟨p, hp⟩⟩ := x
  induction p with | _ i j
  obtain ⟨L, hL⟩ := exists_positiveLabel (μ := μ) t (i := i) (j := j) hp
  simp only [edgeEnds, Prod.mk.injEq] at hL
  refine ⟨L, Prod.ext hL.1 (Subtype.ext ?_)⟩
  show s(L.1.2 1, L.1.2 3) = s(i, j)
  rw [hL.2.1, hL.2.2]

/-- Labels of one edge of a tetrahedron belong to one column. -/
theorem rimSetoid_of_labelEdge_eq {L M : PositiveLabel μ} (h : labelEdge L = labelEdge M) :
    rimSetoid (fun _ => none) hμ L M := by
  have ht : L.1.1 = M.1.1 := (congrArg Prod.fst h :)
  have he : s(L.1.2 1, L.1.2 3) = s(M.1.2 1, M.1.2 3) := congrArg (fun x => x.2.1) h
  rcases Sym2.eq_iff.1 he with ⟨h1, h3⟩ | ⟨h1, h3⟩
  · rw [eq_of_edgeEnds_eq (L := L) (M := M) (by simp [edgeEnds, ht, h1, h3])]
  · refine .inr ?_
    rw [eq_of_edgeEnds_eq (L := rimFlip (fun _ => none) L) (M := M)
      (by rw [edgeEnds_rimFlip]; simp [edgeEnds, ht, h1, h3])]

/-- A label of an edge is in the column of a label of each edge glued to it. -/
theorem exists_sameCycle_of_edgeGlued {L : PositiveLabel μ} {y : τ × TuraevViro.TetrahedronEdge}
    (h : g.EdgeGlued (labelEdge L) y) :
    ∃ M, (edgeWalk hμ).SameCycle L M ∧ labelEdge M = y := by
  obtain ⟨a, ha, ht, he⟩ := h
  have ha' : a ≠ L.1.2 1 ∧ a ≠ L.1.2 3 := not_or.1 fun h => ha (Sym2.mem_iff.2 h)
  obtain ⟨M, hM, hMe⟩ := exists_sameCycle_of_pairGlued hμ (L := L)
    ⟨a, ha'.1, ha'.2, rfl⟩ rfl
  simp only [edgeEnds, Prod.mk.injEq] at hMe
  refine ⟨M, hM, Prod.ext (hMe.1.trans ht) (Subtype.ext ?_)⟩
  rw [he]
  show s(M.1.2 1, M.1.2 3) = s(g.vertexMap (L.1.1, a) (L.1.2 1), g.vertexMap (L.1.1, a) (L.1.2 3))
  rw [hMe.2.1, hMe.2.2]

/-- The next label of the walk names an edge glued to that of the label. -/
theorem edgeGlued_edgeWalk (L : PositiveLabel μ) :
    g.EdgeGlued (labelEdge L) (labelEdge (edgeWalk hμ L)) := by
  refine ⟨L.1.2 2, fun h => ?_, ?_, ?_⟩
  · rcases Sym2.mem_iff.1 h with h | h <;> exact absurd (L.1.2.injective h) (by decide)
  · exact (congrArg Prod.fst (coe_edgeWalk hμ L) :).symm
  · show s((edgeWalk hμ L).1.2 1, (edgeWalk hμ L).1.2 3) =
      s(g.vertexMap (L.1.1, L.1.2 2) (L.1.2 1), g.vertexMap (L.1.1, L.1.2 2) (L.1.2 3))
    rw [coe_edgeWalk]
    simp [swap_apply_of_ne_of_ne]

/-- Labels of one circle name one edge of the triangulation. -/
theorem mk_labelEdge_eq_of_sameCycle {L M : PositiveLabel μ} (h : (edgeWalk hμ).SameCycle L M) :
    Quot.mk g.EdgeGlued (labelEdge L) = Quot.mk g.EdgeGlued (labelEdge M) := by
  have hpow : ∀ (n : ℕ) (L : PositiveLabel μ), Quot.mk g.EdgeGlued (labelEdge L) =
      Quot.mk g.EdgeGlued (labelEdge ((edgeWalk hμ ^ n) L)) := fun n L => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      exact ih.trans (Quot.sound (edgeGlued_edgeWalk hμ _))
  obtain ⟨k, rfl⟩ := h
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [zpow_natCast]
    exact hpow n L
  · refine Eq.trans ?_ (hpow n _).symm
    rw [← zpow_natCast, ← Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Perm.one_apply]

/-- Labels that name one edge of the triangulation belong to one column. -/
theorem rimSetoid_of_mk_labelEdge_eq {L M : PositiveLabel μ}
    (h : Quot.mk g.EdgeGlued (labelEdge L) = Quot.mk g.EdgeGlued (labelEdge M)) :
    rimSetoid (fun _ => none) hμ L M := by
  have key : ∀ x y, Relation.EqvGen g.EdgeGlued x y → ∀ L M : PositiveLabel μ, labelEdge L = x →
      labelEdge M = y → rimSetoid (fun _ => none) hμ L M := fun x y hxy => by
    induction hxy with
    | rel x y h =>
      rintro L M rfl rfl
      obtain ⟨N, hN, hNM⟩ := exists_sameCycle_of_edgeGlued hμ h
      exact Setoid.trans' _ (.inl hN) (rimSetoid_of_labelEdge_eq hμ hNM)
    | refl x =>
      rintro L M rfl h
      exact rimSetoid_of_labelEdge_eq hμ h.symm
    | symm x y _ ih => exact fun L M hL hM => Setoid.symm' _ (ih M L hM hL)
    | trans x y z _ _ ih ih' =>
      intro L M hL hM
      obtain ⟨N, hN⟩ := exists_labelEdge_eq (μ := μ) y
      exact Setoid.trans' _ (ih L N hL hN) (ih' N M hN hM)
  exact key _ _ (Quot.eqvGen_exact h) L M rfl rfl

/-- The flip of a label names the same edge. -/
theorem labelEdge_rimFlip (L : PositiveLabel μ) :
    labelEdge (rimFlip (fun _ => none) L) = labelEdge L := by
  have h := edgeEnds_rimFlip L
  simp only [edgeEnds, Prod.mk.injEq] at h
  refine Prod.ext h.1 (Subtype.ext ?_)
  show s(_, _) = s(_, _)
  rw [h.2.1, h.2.2, Sym2.eq_swap]

/-- **Edges.**  The columns of a gluing with signs are the edges of the triangulation. -/
noncomputable def columnEquiv : EdgeColumn hμ ≃ TriangulationEdge g :=
  Equiv.ofBijective (Quotient.lift (fun L => Quot.mk g.EdgeGlued (labelEdge L)) fun L M h => by
    rcases h with h | h
    · exact mk_labelEdge_eq_of_sameCycle hμ h
    · rw [← labelEdge_rimFlip L]
      exact mk_labelEdge_eq_of_sameCycle hμ h) <| by
    refine ⟨fun i j h => ?_, fun e => ?_⟩
    · induction i using Quotient.inductionOn with | _ L
      induction j using Quotient.inductionOn with | _ M
      exact Quotient.sound (rimSetoid_of_mk_labelEdge_eq hμ h)
    · obtain ⟨x, rfl⟩ := Quot.exists_rep e
      obtain ⟨L, rfl⟩ := exists_labelEdge_eq (μ := μ) x
      exact ⟨Quotient.mk _ L, rfl⟩

/-- The column of a label `(t, e)` is the edge of `t` from the vertex `e 1` to the vertex `e 3`. -/
theorem columnEquiv_mk (L : PositiveLabel μ) : columnEquiv hμ (Quotient.mk _ L) =
    g.edge L.1.1 (L.1.2 1) (L.1.2 3) (L.1.2.injective.ne (by decide)) :=
  rfl

end Published3.Links.EdgeColumns
