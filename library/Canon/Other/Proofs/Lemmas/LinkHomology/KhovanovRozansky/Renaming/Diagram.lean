import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.RenumberingInvariance
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Renaming.KeptRows
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Renaming.Total
import Canon.Other.Proofs.Lemmas.Knot.DiagramIso

/-!
# Relabelling a link diagram

A relabelling of a link diagram renames the chains of its cube. A relabelling of markings that
follows it on each edge and circle commutes, up to boundaries, with the projections to the cubes
with one mark on each edge and circle; and the replacements that it makes are those.

## Main definitions

* `relabelCube`: the renaming of the chains of the cube of a diagram.
* `LinkMarking.Follows`: a relabelling of markings lies over one of diagrams.

## Main results

* `LinkMarking.Follows.forget_renameChains_sub_mem`: the projections commute with renaming up to
  boundaries;
* `DiagramMatching.IsMadeBy.isTotal`, `DiagramMatching.IsMadeBy.follows`: what a relabelling
  makes.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

variable {D D' : LinkDiagram} (e : D.Relabelling D')

/-- A relabelling of link diagrams as one of their tangle diagrams. -/
def codeMatch : Marking.CodeMatch (VirtualTangleDiagram.ofLinkDiagram D)
    (VirtualTangleDiagram.ofLinkDiagram D') where
  crossing := e.crossing
  circle := e.circle
  isPositive_crossing := e.isPositive_eq
  isInward_eq := funext fun i => i.elim0
  edge_eq := by
    rintro (x | i)
    · exact congrArg Sum.inl (e.edge_eq x)
    · exact i.elim0

lemma isOutgoing_relabel (x : Fin D.numCrossings × Fin 4) :
    D'.isOutgoing (Prod.map e.crossing id x) = D.isOutgoing x := by
  simp [LinkDiagram.isOutgoing, e.isPositive_eq]

/-- A relabelling keeps the parity of the number of Seifert circles. -/
lemma resolutionParity_relabel (e : D.Relabelling D') : resolutionParity D' =
    resolutionParity D := by
  unfold resolutionParity
  refine congrArg _ (Eq.symm ?_)
  unfold LinkDiagram.numSeifertCircles UnorientedDiagram.stateCircles
  refine congrArg₂ (· + ·) (numClassesUnder_congr (e.crossing.prodCongr (Equiv.refl (Fin 4)))
    (fun x => e.edge_eq x) fun x => ?_) (by simpa using Fintype.card_congr e.circle)
  obtain ⟨c, k⟩ := x
  simp [UnorientedDiagram.smoothPartner, e.isPositive_eq]

/-- The bijection of the marks of a relabelling. -/
def relabelMark : Mark D ≃ Mark D' :=
  Equiv.sumCongr
    ((e.crossing.prodCongr (Equiv.refl (Fin 4))).subtypeEquiv fun x => by
      rw [← isOutgoing_relabel e x]; rfl)
    e.circle

/-- The bijection of the rows of a relabelling. -/
def linkRowEquiv : Fin (numRows D) ≃ Fin (numRows D') :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr
    (finProdFinEquiv.symm.trans ((e.crossing.prodCongr (Equiv.refl _)).trans finProdFinEquiv))
    e.circle).trans finSumFinEquiv)

/-- The renaming of the chains of the cube of a diagram. -/
def relabelCube : CubeChain D ≃ₗ[ℚ] CubeChain D' :=
  renameCube e.crossing (renameEquiv ℚ (relabelMark e)) (linkRowEquiv e)

lemma linkRowEquiv_castAdd (c : Fin D.numCrossings) (t : Fin 2) :
    linkRowEquiv e (Fin.castAdd _ (finProdFinEquiv (c, t))) =
      Fin.castAdd _ (finProdFinEquiv (e.crossing c, t)) := by
  simp [linkRowEquiv]

lemma linkRowEquiv_natAdd (f : Fin D.numFreeCircles) :
    linkRowEquiv e (Fin.natAdd _ f) = Fin.natAdd _ (e.circle f) := by
  simp [linkRowEquiv]

/-- The sign of a reordering does not change under increasing maps on both sides. -/
lemma orderSign_image {k k' m m' : ℕ} {A : Type*} [CommRing A] {σ : Fin m ≃ Fin m'}
    {τ : Fin k ≃ Fin k'} {g : Fin k → Fin m} {g' : Fin k' → Fin m'} (hg : StrictMono g)
    (hg' : StrictMono g') (h : ∀ r, σ (g r) = g' (τ r)) (S : Finset (Fin k)) :
    (orderSign σ (S.image g) : A) = orderSign τ S := by
  unfold orderSign embeddingSign
  simp only [Equiv.coe_toEmbedding]
  rw [Finset.prod_image hg.injective.injOn]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_image hg.injective.injOn]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [h, hg.lt_iff_lt, hg'.lt_iff_lt]

namespace LinkMarking

variable {μ : LinkMarking D} {μ' : LinkMarking D'}

/-- The relabelling of markings goes as `e` does on crossings, edges and circles. -/
structure Follows (R : Marking.Relabelling μ μ') (e : D.Relabelling D') : Prop where
  crossing : crossingEquiv R = e.crossing
  toMark : ∀ m, μ'.toMark (R.mark m) = relabelMark e (μ.toMark m)

variable {R : Marking.Relabelling μ μ'} {e}

namespace Follows

variable (hR : Follows R e)
include hR

lemma collapse_rename (q : μ.Ring) :
    μ'.collapse (rename R.mark q) = rename (relabelMark e) (μ.collapse q) := by
  refine RingHom.congr_fun (f := μ'.collapse.comp (rename R.mark).toRingHom)
    (g := (rename (relabelMark e)).toRingHom.comp μ.collapse) ?_ q
  refine MvPolynomial.ringHom_ext (fun r => ?_) fun m => ?_
  · simp [LinkMarking.collapse]
  · show μ'.collapse (rename R.mark (X m)) = rename (relabelMark e) (μ.collapse (X m))
    rw [rename_X, collapse_X, collapse_X, rename_X, hR.toMark]

lemma isOnCircle {j : Fin μ.arcs.length} {f : Fin D.numFreeCircles} (h : μ.IsOnCircle j f) :
    μ'.IsOnCircle (R.arc j) (e.circle f) := by
  obtain ⟨i, hi⟩ := h
  have ht := hR.toMark (.inr ⟨f, i⟩)
  have hget : (μ'.arcs.get (R.arc j)).2 = X (R.mark (.inr ⟨f, i⟩)) := by
    rw [R.get_arc, Prod.map_snd, hi, rename_X]
  cases hm : R.mark (.inr ⟨f, i⟩) with
  | inl a =>
    obtain ⟨⟨y | z, hy⟩, k⟩ := a
    · rw [hm] at ht
      exact absurd ht Sum.inl_ne_inr
    · exact z.elim0
  | inr a =>
    obtain ⟨g, k⟩ := a
    rw [hm] at ht hget
    obtain rfl : g = e.circle f := Sum.inr.inj ht
    exact ⟨k, hget⟩

lemma isCircleChoice {σ : Fin D.numFreeCircles → Fin μ.arcs.length} (hσ : μ.IsCircleChoice σ) :
    μ'.IsCircleChoice fun f => R.arc (σ (e.circle.symm f)) := fun f => by
  simpa using hR.isOnCircle (hσ (e.circle.symm f))

lemma rowEquiv_keptAlong (σ : Fin D.numFreeCircles → Fin μ.arcs.length) (r : Fin (numRows D)) :
    R.rowEquiv (μ.keptAlong σ r) =
      μ'.keptAlong (fun f => R.arc (σ (e.circle.symm f))) (linkRowEquiv e r) := by
  induction r using Fin.addCases with
  | left r =>
    obtain ⟨⟨c, t⟩, rfl⟩ := finProdFinEquiv.surjective r
    rw [keptAlong_castAdd, linkRowEquiv_castAdd, keptAlong_castAdd, ← hR.crossing]
    exact R.rowEquiv_row c t
  | right f =>
    rw [keptAlong_natAdd, linkRowEquiv_natAdd, keptAlong_natAdd, R.rowEquiv_natAdd,
      Equiv.symm_apply_apply]

/-- Projections along arcs that correspond commute with renaming. -/
lemma forgetAlong_renameChains {σ : Fin D.numFreeCircles → Fin μ.arcs.length}
    (hσ : μ.IsCircleChoice σ) (v : μ.Chain) :
    μ'.forgetAlong (fun f => R.arc (σ (e.circle.symm f))) (renameChains R v) =
      relabelCube e (μ.forgetAlong σ v) := by
  classical
  funext t T
  obtain ⟨s, rfl⟩ := exists_map_eq (σ := e.crossing) t
  obtain ⟨S, rfl⟩ := exists_map_eq (σ := linkRowEquiv e) T
  refine Eq.trans ?_ (renameCube_apply_map_map _ s S).symm
  have hi : (S.map (linkRowEquiv e).toEmbedding).image
      (μ'.keptAlong fun f => R.arc (σ (e.circle.symm f))) =
        (S.image (μ.keptAlong σ)).map R.rowEquiv.toEmbedding := by
    rw [Finset.map_eq_image, Finset.map_eq_image, Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun r _ => (hR.rowEquiv_keptAlong σ r).symm
  have hsign : orderUnit R.rowEquiv (S.image (μ.keptAlong σ)) = orderUnit (linkRowEquiv e) S := by
    refine Units.ext ?_
    simp only [orderUnit, IsUnit.unit_spec]
    exact orderSign_image hσ.strictMono (hR.isCircleChoice hσ).strictMono
      (hR.rowEquiv_keptAlong σ) S
  show μ'.collapse (renameChains R v (s.map e.crossing.toEmbedding) _) = _
  rw [hi, ← hR.crossing, renameChains_apply, hsign]
  refine (map_rat_smul μ'.collapse.toAddMonoidHom _ _).trans ?_
  exact congrArg _ (hR.collapse_rename _)

/-- The projection of a renamed cycle of the factorizations is that of the cycle, renamed, up to
a boundary. -/
theorem forget_renameChains_sub_mem (n : ℕ) (h : ∀ k, 0 < μ.circleMarks k)
    (h' : ∀ k, 0 < μ'.circleMarks k) {i j : ℤ} {v : μ.Chain}
    (hpart : v ∈ μ.part n (resolutionParity D) i j) (hv : μ.totalDifferential n v = 0) :
    μ'.forget h' (renameChains R v) - relabelCube e (μ.forget h v) ∈
      factorizationBoundaries n D' i j := by
  have hσ : μ.IsCircleChoice (μ.circleRow h) := μ.isOnCircle_circleRow h
  rw [μ.forget_eq_forgetAlong h, μ'.forget_eq_forgetAlong h',
    ← hR.forgetAlong_renameChains hσ]
  refine forgetAlong_sub_mem n (hR.isCircleChoice hσ) (μ'.isOnCircle_circleRow h') ?_ ?_
  · rw [resolutionParity_relabel e]
    exact (renameChains_mem_part_iff R n).2 hpart
  · rw [totalDifferential_renameChains, hv, map_zero]

end Follows

/-- The relabelling of the markings with one mark on each edge and circle follows the diagrams. -/
lemma follows_ofLink (e : D.Relabelling D') :
    Follows ((codeMatch e).relabelling (Marking.ofLink D) :
      Marking.Relabelling (Marking.ofLink D) (Marking.ofLink D')) e := by
  refine ⟨rfl, fun m => ?_⟩
  rcases m with ⟨⟨y | z, hy⟩, k⟩ | ⟨f, k⟩
  · rfl
  · exact z.elim0
  · rfl

end LinkMarking

namespace DiagramMatching

variable {L : DiagramMatching D D'} {e}

/-- A replacement made by a relabelling has nothing inside. -/
lemma IsMadeBy.isTotal (hL : L.IsMadeBy (.relabel e)) : L.IsTotal := by
  obtain ⟨hc, -, -, -, hm, hm', -, -, hj, hj'⟩ := hL
  refine ⟨fun c => Option.isSome_iff_exists.2
      ⟨_, (hc c (e.crossing c)).2 ⟨Finset.notMem_empty _, rfl⟩⟩,
    fun c' => Option.isSome_iff_exists.2 ⟨e.crossing.symm c', (PEquiv.mem_iff_mem _).2
      ((hc _ c').2 ⟨Finset.notMem_empty _, e.crossing.apply_symm_apply c'⟩)⟩,
    fun m => Option.isSome_iff_ne_none.2 fun h => ?_,
    fun m => Option.isSome_iff_ne_none.2 fun h => ?_,
    fun j => Option.isSome_iff_ne_none.2 fun h => ?_,
    fun j => Option.isSome_iff_ne_none.2 fun h => ?_⟩
  · obtain ⟨z, hz, -⟩ := (hm m).1 h
    exact List.not_mem_nil hz
  · obtain ⟨z, hz, -⟩ := (hm' m).1 h
    exact List.not_mem_nil hz
  · exact ((Nat.card_eq_zero.1 hj).resolve_right fun hi => hi.not_finite inferInstance).false ⟨j, h⟩
  · exact ((Nat.card_eq_zero.1 hj').resolve_right fun hi => hi.not_finite inferInstance).false
      ⟨j, h⟩

lemma IsTotal.toMark_arc (hT : L.IsTotal) {m l : L.marking.InternalMark}
    (h : ∃ j, L.marking.arcs.get j = (X m, X l)) :
    L.marking'.toMark (hT.relabelling.mark m) = L.marking'.toMark (hT.relabelling.mark l) := by
  obtain ⟨j, hj⟩ := h
  obtain ⟨a, b, he, hab⟩ := L.marking'.exists_arc_eq (hT.relabelling.arc j)
  rw [hT.relabelling.get_arc, hj, Prod.map_apply, rename_X, rename_X] at he
  rwa [← X_injective (congrArg Prod.fst he), ← X_injective (congrArg Prod.snd he)] at hab

/-- With nothing inside, a mark on an edge goes to the edge at the slot that is matched with the
slot where its edge leaves. -/
lemma IsTotal.toMark_mark_edge (hT : L.IsTotal) {y : Fin D.numCrossings × Fin 4}
    (hy : isSource (VirtualTangleDiagram.ofLinkDiagram D) (.inl y) = true) :
    ∀ k : Fin (L.marking.edgeMarks ⟨.inl y, hy⟩), ∃ z,
      (z : Fin D'.numCrossings × Fin 4) = Prod.map (LinkMarking.crossingEquiv hT.relabelling) id y ∧
        L.marking'.toMark (hT.relabelling.mark (.inl ⟨⟨.inl y, hy⟩, k⟩)) = markAt D' z := by
  rintro ⟨k, hk⟩
  refine ⟨_, rfl, ?_⟩
  induction k with
  | zero =>
    obtain ⟨c, t⟩ := y
    obtain ⟨m, m', hm, hs, hs'⟩ := L.slot_eq c _ (hT.mem_crossings.2 rfl) t
    obtain rfl := X_injective (hs.symm.trans (L.marking.slotVariable_of_isSource hy))
    obtain rfl := hT.mem_marks.1 hm
    have hout : D'.isOutgoing (LinkMarking.crossingEquiv hT.relabelling c, t) = true :=
      (show D'.isOutgoing _ = D.isOutgoing (c, t) by
        simp only [LinkDiagram.isOutgoing, L.isPositive_eq c _ (hT.mem_crossings.2 rfl)]).trans hy
    have hy' : isSource (VirtualTangleDiagram.ofLinkDiagram D')
        (.inl (LinkMarking.crossingEquiv hT.relabelling c, t)) = true := hout
    rw [X_injective (hs'.symm.trans (L.marking'.slotVariable_of_isSource hy'))]
    show Sum.inl ⟨(LinkMarking.crossingEquiv hT.relabelling c, t), hout⟩ =
      markAt D' (LinkMarking.crossingEquiv hT.relabelling c, t)
    rw [markAt, dif_pos hout]
  | succ k ih =>
    have hmem : L.marking.arcOfMark (.inl ⟨⟨.inl y, hy⟩, ⟨k + 1, hk⟩⟩) ∈ L.marking.arcs :=
      L.marking.mem_arcs.2 ⟨.inl ⟨⟨.inl y, hy⟩, ⟨k + 1, hk⟩⟩, Nat.succ_ne_zero k, rfl⟩
    exact (hT.toMark_arc (List.mem_iff_get.1 hmem)).trans (ih (Nat.lt_of_succ_lt hk))

/-- With nothing inside, a mark on a free circle goes to a free circle. -/
lemma IsTotal.exists_mark_eq_circle (hT : L.IsTotal) (f : Fin D.numFreeCircles)
    (i : Fin (L.marking.circleMarks f)) :
    ∃ p, hT.relabelling.mark (.inr ⟨f, i⟩) = .inr p := by
  rcases hm : hT.relabelling.mark (.inr ⟨f, i⟩) with ⟨⟨y | z, hy⟩, k⟩ | p
  · have hS : L.symm.IsTotal := ⟨hT.crossings_symm, hT.crossings, hT.marks_symm, hT.marks,
      hT.arcs_symm, hT.arcs⟩
    obtain ⟨z, -, hz⟩ := hS.toMark_mark_edge hy k
    have h : hS.relabelling.mark (.inl ⟨⟨.inl y, hy⟩, k⟩) = .inr ⟨f, i⟩ :=
      hS.mem_marks.1 ((PEquiv.mem_iff_mem _).2 (hT.mem_marks.2 hm))
    rw [h] at hz
    change (Sum.inr f : Mark D) = markAt D z at hz
    unfold markAt at hz
    split at hz <;> cases hz
  · exact z.elim0
  · exact ⟨p, rfl⟩

/-- The relabelling of markings of a replacement with nothing inside follows `e`, if it goes as
`e` does on the crossings and sends the marks of each free circle to those of its image. -/
lemma IsTotal.follows (hT : L.IsTotal)
    (hc : ∀ c, LinkMarking.crossingEquiv hT.relabelling c = e.crossing c)
    (hp : ∀ f i, ∃ k, hT.relabelling.mark (.inr ⟨f, i⟩) = .inr ⟨e.circle f, k⟩) :
    LinkMarking.Follows hT.relabelling e := by
  refine ⟨Equiv.ext hc, ?_⟩
  rintro (⟨⟨y | z, hy⟩, k⟩ | ⟨f, i⟩)
  · obtain ⟨z, rfl, hz⟩ := hT.toMark_mark_edge hy k
    rw [hz, Equiv.ext hc]
    exact dif_pos ((isOutgoing_relabel e y).trans hy)
  · exact z.elim0
  · obtain ⟨k, hk⟩ := hp f i
    rw [hk]
    rfl

/-- The relabelling of markings of a replacement made by `e` follows `e`. -/
lemma IsMadeBy.follows (hL : L.IsMadeBy (.relabel e)) :
    LinkMarking.Follows hL.isTotal.relabelling e := by
  have hT := hL.isTotal
  obtain ⟨hc, hp, -⟩ := hL
  refine hT.follows (fun c => hT.mem_crossings.1 ((hc c _).2 ⟨Finset.notMem_empty _, rfl⟩))
    fun f i => ?_
  obtain ⟨z, rfl, hz⟩ := hp f (.inr ⟨f, i⟩) _ rfl (hT.mem_marks.2 rfl)
  generalize hT.relabelling.mark (.inr ⟨f, i⟩) = m' at hz ⊢
  rcases m' with a | ⟨g, k⟩
  · exact hz.elim
  · obtain rfl : g = e.circle f := hz
    exact ⟨k, rfl⟩

/-- A replacement with nothing inside that follows `e` is made by it. -/
lemma IsTotal.isMadeBy (hT : L.IsTotal) (hR : LinkMarking.Follows hT.relabelling e) :
    L.IsMadeBy (.relabel e) := by
  refine ⟨fun c c' => ?_, fun i m m' hm h => ⟨_, rfl, ?_⟩, ?_, ?_, fun m => ?_, fun m => ?_,
    by simp, by simp, ?_, ?_⟩
  · rw [hT.mem_crossings, hR.crossing]
    simp
  · obtain rfl := hT.mem_marks.1 h
    rcases m with a | ⟨g, k⟩
    · exact hm.elim
    · obtain rfl : g = i := hm
      have ht := hR.toMark (.inr ⟨g, k⟩)
      generalize hT.relabelling.mark (.inr ⟨g, k⟩) = m' at ht ⊢
      rcases m' with ⟨⟨y | z, hy⟩, l⟩ | ⟨g', l⟩
      · exact absurd ht Sum.inl_ne_inr
      · exact z.elim0
      · exact Sum.inr.inj ht
  · rintro (⟨y, hy⟩ | ⟨⟨j, hj⟩, b⟩)
    · exact absurd hy (Option.isSome_iff_ne_none.1 (hT.crossings _))
    · exact absurd hj (Option.isSome_iff_ne_none.1 (hT.arcs _))
  · rintro (⟨y, hy⟩ | ⟨⟨j, hj⟩, b⟩)
    · exact absurd hy (Option.isSome_iff_ne_none.1 (hT.crossings_symm _))
    · exact absurd hj (Option.isSome_iff_ne_none.1 (hT.arcs_symm _))
  · simp [Option.isSome_iff_ne_none.1 (hT.marks m)]
  · simp [Option.isSome_iff_ne_none.1 (hT.marks_symm m)]
  · exact Nat.card_eq_zero.2 (.inl ⟨fun j => Option.isSome_iff_ne_none.1 (hT.arcs _) j.2⟩)
  · exact Nat.card_eq_zero.2 (.inl ⟨fun j => Option.isSome_iff_ne_none.1 (hT.arcs_symm _) j.2⟩)

end DiagramMatching

end Canon.LinkHomology.KhovanovRozansky
