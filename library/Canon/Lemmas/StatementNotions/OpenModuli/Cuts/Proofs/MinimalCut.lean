/-
Filling systems are the arcs of wide strips.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.CutClasses
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.HolomorphicStrips
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.OffEnds
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.Proofs.Remove
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.Proofs.WideStrips
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Linked
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.StripsDiscs

/-!
# Cutting a thick surface along a filling system

The arcs of a filling system of a thick surface become the middle arcs of wide strips after a change
of the complex structure. If the number of these arcs is minimal, no strip joins a disc with at most
two open boundaries to another disc.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.IsThick.exists_isWideStrips`
* `StatementNotions.OpenModuli.SurfaceFamily.StripCut.exists_isCutSystem_ne`: superfluous arcs.
* `StatementNotions.OpenModuli.SurfaceFamily.IsThick.exists_areStripsDiscs`
-/

open ChainFactorization Set Filter Function Topology Manifold OpenClosedTFT
open scoped ContDiff unitInterval

universe u

noncomputable section

namespace StatementNotions.OpenModuli.SurfaceFamily

attribute [local instance] inhabitedExtendedSimplex

variable {L : Type u} {α β : OpenClosedBoundary L} {ι : Type}

/-- **Cut systems as wide strips**: the arcs of a cut system of a thick surface are the middle arcs
of wide strips, after a change of the complex structure off the collars. -/
theorem IsThick.exists_isWideStrips {X : SurfaceFamily α β 0} (hX : X.IsThick) [Finite ι]
    {κ : ι → Strip X.carrier} (hκ : IsCutSystem κ) :
    ∃ (J : X.Structures 0) (w : ι → EuclideanHalfSpace 2 → X.carrier)
      (h : (family J).IsWideStrips w), IsCutSystem h.strip ∧ arcClasses h.strip = arcClasses κ := by
  obtain ⟨o, ho⟩ := X.exists_isComplexOrientation default
  obtain ⟨R, e, hR, he, hXe⟩ := hX.exists_isEnds ho
  obtain ⟨d, hd, hdκ, hdF⟩ := he.exists_isCutSystem_disjoint hR hκ
  obtain ⟨w, hw, hwo, hwi, hwF, hwd⟩ := exists_wideStrips o hd.disjoint
    (he.isClosed_iUnion hR) hdF
  have hF : X.collars ⊆ ⋃ k, e k '' {z | 1 < ‖z.1‖ ∧ ‖z.1‖ ≤ 8} := by
    have h1 : ∀ z : halfAnnulus, toHalfAnnulus z.1 = z :=
      fun z => Subtype.ext (coe_toHalfAnnulus z.2)
    rintro x (hx | hx)
    · obtain ⟨k, z, rfl⟩ := mem_iUnion.1 hx
      refine mem_iUnion.2 ⟨.inl k, z.1, ⟨z.2.1, z.2.2.le⟩, (hXe _ _ z.2.1 z.2.2).symm.trans ?_⟩
      exact congrArg (X.incoming k default) (h1 z)
    · obtain ⟨k, z, rfl⟩ := mem_iUnion.1 hx
      have h2 := halfTurn_mem z.2.1 z.2.2
      refine mem_iUnion.2 ⟨.inr k, halfTurn z.1, ⟨h2.1, h2.2.le⟩, (hXe _ _ h2.1 h2.2).symm.trans ?_⟩
      refine congrArg (X.outgoing k default) ?_
      rw [comp_apply, halfTurn_halfTurn (norm_pos_iff.1 (one_pos.trans z.2.1)), h1]
  obtain ⟨J, hJ⟩ := exists_structures ho hw hwo hwi fun i z hz hz' => hwF i z hz (hF hz')
  let h : (family J).IsWideStrips w :=
    ⟨hw, hwi _ _ _ _, fun i z hz hz' => hwF i z hz (hF hz'), fun i b => hJ b i⟩
  have h1 : ∀ i, (h.strip i).arc = (d i).arc ∨ (h.strip i).arc = ArcClass.reversePath (d i).arc :=
    fun i => (hwd i).imp (fun h => Subtype.ext (ContinuousMap.ext h)) fun h =>
      Subtype.ext (ContinuousMap.ext h)
  have h2 : ∀ i, range (h.strip i).arc.1 = range (d i).arc.1 := fun i => by
    rcases h1 i with e | e <;> rw [e]
    exact unitInterval.symm_bijective.surjective.range_comp (d i).arc.1
  refine ⟨J, w, h, ⟨?_, ?_⟩, (iUnion_congr fun i => ?_).trans hdκ⟩
  · simpa only [h2] using hd.disjoint
  · rw [iUnion_congr h2]
    exact hd.simplyConnected
  · rcases h1 i with e | e
    · rw [e]
    · rw [e, show ZerothHomotopy.mk (ArcClass.reversePath (d i).arc) = ArcClass.reverse
        (.mk (d i).arc) from rfl, ArcClass.reverse_reverse, pair_comm]

section Arcs

variable {n : ℕ} {X : SurfaceFamily α β n}
  (hX : ∀ x : X.carrier, SimplyConnectedSpace (connectedComponent x)) (b : ExtendedSimplex n)

include hX

/-- The arc of the only open boundary of a disc can be contracted. -/
theorem mk_arc_mem_constantArcs {e : Fin α.numOpen ⊕ Fin β.numOpen} (he : X.next e = e) :
    .mk (X.collarStrip b e).arc ∈ constantArcs ((𝓡∂ 2).boundary X.carrier) := by
  have h := X.mk_arc_collarStrip_eq_side b e
  have h1 : X.side e true = X.side e false := by
    have := next_eq_iff.1 he
    cases e
    exacts [this.symm, this]
  exact ⟨⟨_, (X.collarStrip b e).arc.2.1⟩, ArcClass.mk_eq_mk_of_components hX
    (.refl (X.collarStrip b e).arc.2.1) (mk_eq_mk_iff_joinedIn.1 (h.1.trans (h1.trans h.2.symm)))⟩

/-- The arcs of the two open boundaries of a disc agree up to the direction. -/
theorem mk_arc_mem_pair {e e' : Fin α.numOpen ⊕ Fin β.numOpen} (he : X.next e = e')
    (he' : X.next e' = e) : ZerothHomotopy.mk (X.collarStrip b e).arc ∈
      ({.mk (X.collarStrip b e').arc, ArcClass.reverse (.mk (X.collarStrip b e').arc)} :
        Set (ArcClass ((𝓡∂ 2).boundary X.carrier))) := by
  have h := X.mk_arc_collarStrip_eq_side b e
  have h' := X.mk_arc_collarStrip_eq_side b e'
  have hn := next_eq_iff.1 he
  have hn' := next_eq_iff.1 he'
  by_cases hl : e.isLeft = e'.isRight
  · have h1 : X.side e true = X.side e' true ∧ X.side e false = X.side e' false := by
      cases e <;> cases e' <;> first | exact ⟨hn'.symm, hn⟩ | exact ⟨hn, hn'.symm⟩ | cases hl
    exact .inl (ArcClass.mk_eq_mk_of_components hX
      (mk_eq_mk_iff_joinedIn.1 (h.1.trans (h1.1.trans h'.1.symm)))
      (mk_eq_mk_iff_joinedIn.1 (h.2.trans (h1.2.trans h'.2.symm))))
  · have h1 : X.side e true = X.side e' false ∧ X.side e false = X.side e' true := by
      cases e <;> cases e' <;> first | exact ⟨hn'.symm, hn⟩ | exact ⟨hn, hn'.symm⟩ |
        exact (hl rfl).elim
    have h2 := mk_eq_mk_iff_joinedIn.1 (h.1.trans (h1.1.trans h'.2.symm))
    have h3 := mk_eq_mk_iff_joinedIn.1 (h.2.trans (h1.2.trans h'.1.symm))
    exact .inr (ArcClass.mk_eq_mk_of_components (γ' := ArcClass.reversePath _) hX
      (by simpa [ArcClass.reversePath] using h2) (by simpa [ArcClass.reversePath] using h3))

end Arcs

namespace StripCut

variable {Z : SurfaceFamily α β 0} {w : ι → EuclideanHalfSpace 2 → Z.carrier} (c : Z.StripCut w)
  (h : Z.IsWideStrips w)

include h

/-- **Superfluous arcs**: if a strip joins a disc with at most two ends to another disc, its arc can
be removed. -/
theorem exists_isCutSystem_ne [Finite ι] (hc : IsCutSystem h.strip) (b : ExtendedSimplex 0)
    {s t : Fin c.middle.numOpen} (hs : c.rest.next (c.rest.next (.inl s)) = .inl s)
    (hst : c.strips.next (.inr s) = .inr t) (hne : c.rest.next (.inl s) ≠ .inl t) :
    ∃ k : ι, IsCutSystem (fun i : {i // i ≠ k} => h.strip i) ∧
      constantArcs _ ∪ arcClasses (Z.collarStrip b) ∪
          arcClasses (fun i : {i // i ≠ k} => h.strip i) =
        constantArcs _ ∪ arcClasses (Z.collarStrip b) ∪ arcClasses h.strip := by
  have hD := c.isSimplyConnected_rest (h.iUnion_range_arc ▸ hc.simplyConnected)
  obtain ⟨l, rfl⟩ := c.index.symm.surjective s
  rcases l with l | ⟨k, q⟩
  · rw [(c.next_inl l).2] at hst
    cases hst
  obtain rfl := Sum.inr_injective ((c.next_inr h k q).symm.trans hst)
  have hcomp : ∀ z z', c.rest.incoming (c.index.symm (.inr (k, !q))) b z' ∉
      connectedComponent (c.rest.incoming (c.index.symm (.inr (k, q))) b z) := fun z z' hz => by
    obtain ⟨m, hm⟩ := sameCycle_next_of_mem (b := b) (e := .inl _) (e' := .inl _) (hD _) hz
    rcases Equiv.Perm.zpow_apply_eq_of_apply_apply_eq_self hs m with h1 | h1
    · exact absurd (h1.symm.trans hm) (by simp)
    · exact hne (h1.symm.trans hm)
  refine ⟨k, hc.remove k fun δ hδ => ?_, ?_⟩
  · obtain ⟨r, hr, hr3⟩ := exists_between (max_lt (by linarith) (by norm_num) : max (3 - δ) 1 < 3)
    obtain ⟨hrδ, hr1⟩ := max_lt_iff.1 hr
    have hmem : ∀ r' : ℝ, 1 < r' → r' < 8 → ∃ x : halfAnnulus, ‖x.1.1‖ = r' := fun r' h1 h2 => by
      have h3 : ‖(edgePoint r').1‖ = r' := by rw [norm_edgePoint, abs_of_pos (by linarith)]
      exact ⟨⟨edgePoint r', h1.trans_eq h3.symm, h3.trans_lt h2⟩, h3⟩
    obtain ⟨x, hx⟩ := hmem r hr1 (by linarith)
    obtain ⟨y, hy⟩ := hmem (6 - r) (by linarith) (by linarith)
    have key : ∀ x : halfAnnulus, ‖x.1.1‖ ≠ 3 → ∃ x', (h.strip k).toFun x =
        c.right b (c.rest.incoming (c.index.symm (.inr (k, decide (‖x.1.1‖ < 3)))) b x') := by
      intro x hx
      have h1 : 1 < ‖x.1.1‖ := x.2.1
      have h2 : ‖x.1.1‖ < 8 := x.2.2
      obtain ⟨s, x', h3⟩ := exists_seamMap_eq (by linarith) (by linarith) hx
      have h4 : decide (‖x.1.1‖ < 3) = s := by
        rw [← h3]
        rcases norm_seamMap_lt_or_gt s x' with ⟨rfl, h4⟩ | ⟨rfl, h4⟩
        · exact decide_eq_true h4
        · exact decide_eq_false h4.not_gt
      refine ⟨x', ?_⟩
      rw [h4, c.right_incoming, Equiv.apply_symm_apply]
      exact congrArg (w k) h3.symm
    obtain ⟨x', hx'⟩ := key x (by linarith)
    obtain ⟨y', hy'⟩ := key y (by linarith)
    refine ⟨x, by constructor <;> linarith, y, by constructor <;> linarith, fun he => ?_⟩
    have hj := c.isComposite.right.isEmbeddingFamily.isOpenEmbedding b
    rw [h.iUnion_range_arc, hx', hy', ← c.range_right b, ← image_connectedComponent hj,
      ← image_connectedComponent hj, decide_eq_true (by linarith), decide_eq_false (by linarith)]
      at he
    have he := hj.injective.image_injective he
    cases q
    · exact hcomp y' x' (he ▸ mem_connectedComponent)
    · exact hcomp x' y' (he ▸ mem_connectedComponent)
  · set A := constantArcs ((𝓡∂ 2).boundary Z.carrier) ∪ arcClasses (Z.collarStrip b) ∪
      arcClasses (fun i : {i // i ≠ k} => h.strip i)
    have hr : ∀ a ∈ A, a.reverse ∈ A := fun a ha =>
      ha.imp (.imp reverse_mem_constantArcs reverse_mem_arcClasses) reverse_mem_arcClasses
    have hi : ∀ i, i ≠ k → .mk (h.strip i).arc ∈ A := fun i hi =>
      .inr (pair_subset_arcClasses (fun i : {i // i ≠ k} => h.strip i) ⟨i, hi⟩ (.inl rfl))
    have hj := c.isComposite.right.isEmbeddingFamily
    suffices hk : hj.arcs (.mk (c.rest.collarStrip b (.inl
        (c.index.symm (.inr (k, q))))).arc) ∈ A by
      refine Subset.antisymm (union_subset_union_right _ (iUnion_subset fun i =>
        pair_subset_arcClasses h.strip i.1)) (union_subset subset_union_left
          (arcClasses_subset hr fun i => ?_))
      by_cases hik : i = k
      · rw [c.isComposite.arcs_right_inl] at hk
        cases q
        · rwa [c.mk_arc_seams_inr h, ← hik] at hk
        · rw [c.mk_arc_seams_inr' h, ← hik] at hk
          exact ArcClass.reverse_reverse (.mk (h.strip i).arc) ▸ hr _ hk
      · exact hi i hik
    by_cases he : c.rest.next (.inl (c.index.symm (.inr (k, q)))) =
        .inl (c.index.symm (.inr (k, q)))
    · exact .inl (.inl (c.isComposite.constantArcs_eq ▸
        .inr (mem_image_of_mem _ (mk_arc_mem_constantArcs hD b he))))
    obtain ⟨e, hes⟩ : ∃ e, c.rest.next (.inl (c.index.symm (.inr (k, q)))) = e := ⟨_, rfl⟩
    rw [hes] at hs hne he
    suffices hk : hj.arcs (.mk (c.rest.collarStrip b e).arc) ∈ A by
      rcases mk_arc_mem_pair hD b hes hs with h1 | h1
      · exact h1 ▸ hk
      · rw [h1, hj.arcs_reverse]
        exact hr _ hk
    rcases e with u | o
    · rw [c.isComposite.arcs_right_inl]
      obtain ⟨l, rfl⟩ := c.index.symm.surjective u
      rcases l with l | ⟨k', q'⟩
      · rw [c.mk_arc_seams_inl]
        exact .inl (.inr (pair_subset_arcClasses _ (Sum.inl l) (.inl rfl)))
      · have hk : k' ≠ k := by
          rintro rfl
          by_cases hq : q' = q
          · exact he (hq ▸ rfl)
          · exact hne (by rw [Bool.eq_not_iff.2 hq])
        cases q'
        · exact c.mk_arc_seams_inr h b k' ▸ hi k' hk
        · exact c.mk_arc_seams_inr' h b k' ▸ hr _ (hi k' hk)
    · rw [c.isComposite.arcs_right_inr]
      exact .inl (.inr (pair_subset_arcClasses _ (Sum.inr o) (.inl rfl)))

end StripCut

/-- **Filling systems as strips and discs**: the arcs of a filling system of a thick surface with
another complex structure are the arcs of the open boundaries of the discs into which wide strips
cut it. -/
theorem IsThick.exists_areStripsDiscs {X : SurfaceFamily α β 0} (hX : X.IsThick)
    {A : Set (ArcClass ((𝓡∂ 2).boundary X.carrier))} (hA : X.IsFilling A) (b : ExtendedSimplex 0) :
    ∃ (J : X.Structures 0) (ι : Type) (w : ι → EuclideanHalfSpace 2 → X.carrier)
      (c : (family J).StripCut w), c.middle.numClosed = 0 ∧ AreStripsDiscs c.strips c.rest ∧
        A = constantArcs _ ∪
          c.isComposite.right.isEmbeddingFamily.arcs '' arcClasses (c.rest.collarStrip b) := by
  obtain rfl := Subsingleton.elim default b
  have hex : ∃ (m : ℕ) (ι : Type) (_ : Finite ι) (κ : ι → Strip X.carrier), Nat.card ι = m ∧
      IsCutSystem κ ∧
      A = constantArcs _ ∪ arcClasses (X.collarStrip default) ∪ arcClasses κ := by
    obtain ⟨m, κ, hκ, h⟩ := hA default
    exact ⟨m, Fin m, inferInstance, κ, Nat.card_fin m, hκ, h⟩
  classical
  obtain ⟨ι, hι, κ, hm, hκ, hAκ⟩ := Nat.find_spec hex
  obtain ⟨J, w, h, hc, hw⟩ := hX.exists_isWideStrips hκ
  obtain ⟨c⟩ := h.nonempty_stripCut
  have hA' : A = constantArcs _ ∪ arcClasses ((family J).collarStrip default) ∪
      arcClasses h.strip := hw ▸ hAκ
  refine ⟨J, ι, w, c, c.strips.numClosed_out, ⟨c.strips_spec h,
    c.isSimplyConnected_rest (h.iUnion_range_arc ▸ hc.simplyConnected),
    fun e => (c.next_next h e).1, fun e => (c.next_next h e).2,
    fun o => (congrArg Sum.isRight (c.next_inl o).1).trans rfl, fun s t hs hst => ?_⟩,
    hA'.trans (c.union_arcClasses_eq h default).symm⟩
  by_contra hne
  obtain ⟨k, hk, hk'⟩ := c.exists_isCutSystem_ne h hc default hs hst hne
  exact Nat.find_min hex (m := Nat.card {i // i ≠ k})
    (hm ▸ Finite.card_subtype_lt (x := k) (by simp))
    ⟨_, inferInstance, _, rfl, hk, hA'.trans hk'.symm⟩

end StatementNotions.OpenModuli.SurfaceFamily
