import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.BlockTriangle
import Canon.Other.Proofs.Lemmas.Knot.GridCable.Erasure
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister

/-!
# Grid cables under the second and third moves

A bigon of a diagram becomes a block of nested bigons in its grid cable and a triangle becomes a
block of triangles. Erasing the one and sliding the other gives the grid cable of the moved
diagram, so the bracket of a grid cable is unchanged by both moves.
-/

namespace Canon.UnorientedDiagram

variable {D D' E E' : UnorientedDiagram} {m : ℕ} [NeZero m]
  {φ : Fin E.numCrossings ≃ Fin D.numCrossings × Fin m × Fin m}

omit [NeZero m] in
/-- The grids of different crossings have no crossing in common. -/
theorem gridCorner_ne {c c' : Fin D.numCrossings} (h : c ≠ c') (u v : Fin m × Fin m) :
    φ.symm (c, u) ≠ φ.symm (c', v) := fun hh =>
  h (congrArg Prod.fst (φ.symm.injective hh))

/-- A slide of two neighbouring grids carries the ports of each side to the ports of the side
facing the same way, in the same order. -/
theorem IsSideSlide.apply_gridPort {σ : Fin E.numCrossings × Fin 4 → Fin E.numCrossings × Fin 4}
    {a b : Fin D.numCrossings} {f f' : Fin 4}
    (hs : IsSideSlide σ (fun i o => φ.symm (a, gridCornerPoint f i o)) f
      (fun i o => φ.symm (b, gridCornerPoint f' i o)) f') (q : Fin m) :
    σ (Prod.map φ.symm id (gridPort (a, f + 3) q)) = Prod.map φ.symm id (gridPort (b, f') q) ∧
    σ (Prod.map φ.symm id (gridPort (b, f') q)) = Prod.map φ.symm id (gridPort (a, f + 3) q) ∧
    σ (Prod.map φ.symm id (gridPort (a, f + 1) q)) =
      Prod.map φ.symm id (gridPort (b, f' + 2) q) ∧
    σ (Prod.map φ.symm id (gridPort (b, f' + 2) q)) =
      Prod.map φ.symm id (gridPort (a, f + 1) q) := by
  obtain ⟨o, rfl⟩ : ∃ o, q = Fin.rev o := ⟨q.rev, (Fin.rev_rev q).symm⟩
  have h0 : ((Fin.rev (0 : Fin m)) : ℕ) + ((0 : Fin m) : ℕ) + 1 = m := by
    have := NeZero.pos m
    simp [Fin.val_rev]; omega
  have h0' : ((0 : Fin m) : ℕ) + ((Fin.rev (0 : Fin m)) : ℕ) + 1 = m := by
    rw [Nat.add_comm ((0 : Fin m) : ℕ)]; exact h0
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [gridPort_eq_forth_far, gridPort_eq_back]
    exact hs.1.fst_snd _ o 0 h0
  · rw [gridPort_eq_forth_far, gridPort_eq_back]
    exact hs.1.snd_fst _ o 0 h0
  · rw [gridPort_eq_forth, gridPort_eq_back_far]
    exact hs.2.fst_snd 0 _ _ h0'
  · rw [gridPort_eq_forth, gridPort_eq_back_far]
    exact hs.2.snd_fst 0 _ _ h0'

/-- The grids at a triangle form a block of triangles. -/
theorem isBlockTriangle_of_isTriangle (hport : PortEdges D φ) (hgrid : GridEdges φ)
    {a b c : Fin D.numCrossings} {f t u : Fin 4} (h : D.IsTriangle a b c (f + 1) t u) :
    E.IsBlockTriangle (fun i o => φ.symm (a, gridCornerPoint f i o)) f
      (fun i o => φ.symm (b, gridCornerPoint t i o)) t
      (fun i o => φ.symm (c, gridCornerPoint u i o)) u :=
  have h31 : D.edge (c, u + 1) = (a, f) := by
    rw [h.2.2.2.2.2.1, show f + 1 + 3 = f by rw [add_assoc]; simp]
  { corner₁ := hgrid.isCorner a f
    corner₂ := hgrid.isCorner b t
    corner₃ := hgrid.isCorner c u
    join₁₂ := hport.cornersJoin h.2.2.2.1
    join₂₃ := hport.cornersJoin h.2.2.2.2.1
    join₃₁ := hport.cornersJoin h31
    disjoint₁₂ := fun _ _ _ _ => gridCorner_ne h.1 _ _
    disjoint₂₃ := fun _ _ _ _ => gridCorner_ne h.2.1 _ _
    disjoint₃₁ := fun _ _ _ _ => gridCorner_ne h.2.2.1 _ _
    parity := Or.inl h.2.2.2.2.2.2 }

/-- A slide of the grids at a triangle moves the ports as the slide of the triangle moves the
slots. -/
theorem IsBlockSlide.apply_gridPort {a b c : Fin D.numCrossings} (hab : a ≠ b) (hbc : b ≠ c)
    (hca : c ≠ a) {f t u : Fin 4} {σ : Fin E.numCrossings × Fin 4 → Fin E.numCrossings × Fin 4}
    (hσ : IsBlockSlide σ (fun i o => φ.symm (a, gridCornerPoint f i o)) f
      (fun i o => φ.symm (b, gridCornerPoint t i o)) t
      (fun i o => φ.symm (c, gridCornerPoint u i o)) u)
    (x : Fin D.numCrossings × Fin 4) (q : Fin m) :
    σ (Prod.map φ.symm id (gridPort x q)) =
      Prod.map φ.symm id (gridPort (D.triangleSlide a b c (f + 1) t u x) q) := by
  obtain ⟨⟨g1, g2, g3, g4⟩, ⟨g5, g6, g7, g8⟩, g9, g10, g11, g12⟩ :=
    triangleSlide_sides (D := D) hab hbc hca (f + 1) t u
  rw [show f + 1 + 2 = f + 3 by rw [add_assoc]; rfl] at g1 g2
  rw [show f + 1 + 3 = f by rw [add_assoc]; simp] at g9 g10
  rw [show f + 1 + 1 = f + 2 by rw [add_assoc]; rfl] at g11 g12
  obtain ⟨k1, k2, k3, k4⟩ := hσ.side₁₂.apply_gridPort q
  obtain ⟨k5, k6, k7, k8⟩ := hσ.side₂₃.apply_gridPort q
  obtain ⟨k9, k10, k11, k12⟩ := hσ.side₃₁.apply_gridPort q
  obtain ⟨d, r⟩ := x
  have slots : ∀ r f : Fin 4, r = f ∨ r = f + 1 ∨ r = f + 2 ∨ r = f + 3 := by decide
  by_cases ha : d = a
  · subst ha
    rcases slots r f with rfl | rfl | rfl | rfl
    exacts [g10.symm ▸ k10, g3.symm ▸ k3, g12.symm ▸ k12, g1.symm ▸ k1]
  by_cases hb : d = b
  · subst hb
    rcases slots r t with rfl | rfl | rfl | rfl
    exacts [g2.symm ▸ k2, g7.symm ▸ k7, g4.symm ▸ k4, g5.symm ▸ k5]
  by_cases hc : d = c
  · subst hc
    rcases slots r u with rfl | rfl | rfl | rfl
    exacts [g6.symm ▸ k6, g11.symm ▸ k11, g8.symm ▸ k8, g9.symm ▸ k9]
  have hne : ∀ {e : Fin D.numCrossings} (s : Fin 4), d ≠ e → (d, r) ≠ (e, s) := fun s he hh =>
    he (congrArg Prod.fst hh)
  rw [show D.triangleSlide a b c (f + 1) t u (d, r) = (d, r) by
    simp only [triangleSlide, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (hne _ ha) (hne _ hb),
      Equiv.swap_apply_of_ne_of_ne (hne _ hb) (hne _ hc),
      Equiv.swap_apply_of_ne_of_ne (hne _ hc) (hne _ ha)]]
  exact hσ.fixed _ (fun _ _ => gridCorner_ne (Ne.symm ha) _ _)
    (fun _ _ => gridCorner_ne (Ne.symm hb) _ _) (fun _ _ => gridCorner_ne (Ne.symm hc) _ _) _

/-- Carrying the edges of a grid cable along by a permutation that moves the ports as `τ` moves
the slots, and keeps the grids straight, gives the grid cable of the diagram moved by `τ`. -/
theorem isGridCable_moveSlots {σ : Equiv.Perm (Fin E.numCrossings × Fin 4)}
    {τ : Equiv.Perm (Fin D.numCrossings × Fin 4)} (e : Fin D.numCrossings ≃ Fin D'.numCrossings)
    (hfree : D'.numFreeCircles = D.numFreeCircles)
    (hf : E.numFreeCircles = m * D.numFreeCircles) (hport : PortEdges D φ)
    (hσ : ∀ (x : Fin D.numCrossings × Fin 4) (q : Fin m),
      σ (Prod.map φ.symm id (gridPort x q)) = Prod.map φ.symm id (gridPort (τ x) q))
    (hedge : ∀ x, Prod.map e id (τ (D.edge x)) = D'.edge (Prod.map e id (τ x)))
    (hcorner : ∀ d, ∃ g,
      (E.moveSlots σ).IsCorner (fun i o => φ.symm (d, gridCornerPoint g i o)) g) :
    IsGridCable D' (E.moveSlots σ) m := by
  let φ' : Fin (E.moveSlots σ).numCrossings ≃ Fin D'.numCrossings × Fin m × Fin m :=
    φ.trans (e.prodCongr (Equiv.refl (Fin m × Fin m)))
  have hlift : ∀ (z : Fin D.numCrossings × Fin 4) (p : Fin m),
      Prod.map φ' id (Prod.map φ.symm id (gridPort z p)) = gridPort (Prod.map e id z) p :=
    fun z p => Prod.ext (congrArg (e.prodCongr (Equiv.refl _)) (φ.apply_symm_apply _)) rfl
  refine (isGridCable_iff D' _).2
    ⟨hf.trans (by rw [hfree]), φ', fun x' q y hy => ?_, gridEdges_of_isCorner fun d => ?_⟩
  · obtain ⟨x, rfl⟩ : ∃ x, Prod.map e id (τ x) = x' :=
      ⟨τ.symm (Prod.map e.symm id x'), by simp [Prod.map]⟩
    obtain rfl : y = σ (Prod.map φ.symm id (gridPort x q)) := by
      refine (φ'.prodCongr (Equiv.refl (Fin 4))).injective (hy.trans ?_)
      rw [hσ]
      exact (hlift _ _).symm
    rw [moveSlots_edge, hport.edge_port, hσ, ← hedge]
    exact hlift _ _
  · obtain ⟨d, rfl⟩ := e.surjective d
    obtain ⟨g, hg⟩ := hcorner d
    have hsymm : ∀ v : Fin m × Fin m, φ'.symm (e d, v) = φ.symm (d, v) := fun v =>
      φ'.symm_apply_eq.2 (congrArg (e.prodCongr (Equiv.refl _)) (φ.apply_symm_apply (d, v))).symm
    exact ⟨g, by simpa only [hsymm] using hg⟩

/-- The bracket of a grid cable is unchanged by the third move. -/
theorem IsGridCable.kauffmanBracket_eq_of_isReidemeisterThree (h : D.IsReidemeisterThree D')
    (hE : IsGridCable D E m) (hE' : IsGridCable D' E' m) :
    E.kauffmanBracket = E'.kauffmanBracket := by
  obtain ⟨hfree, a, b, c, s, t, u, e, htri, hedge⟩ := h
  obtain ⟨f, rfl⟩ : ∃ f, s = f + 1 := ⟨s - 1, (sub_add_cancel s 1).symm⟩
  obtain ⟨hf, φ, hport, hgrid⟩ := (isGridCable_iff D E).1 hE
  have hT := isBlockTriangle_of_isTriangle hport hgrid htri
  obtain ⟨σ, hσ, hb⟩ := hT.exists_slide
  refine hb.symm.trans (IsGridCable.isIso ?_ hE').kauffmanBracket_eq
  refine isGridCable_moveSlots e hfree hf hport
    (hσ.apply_gridPort (φ := φ) htri.1 htri.2.1 htri.2.2.1) hedge fun d => ?_
  by_cases ha : d = a
  · exact ⟨f, ha ▸ hσ.isCorner₁ hT⟩
  by_cases hb : d = b
  · exact ⟨t, hb ▸ hσ.rotate.isCorner₁ hT.rotate⟩
  by_cases hc : d = c
  · exact ⟨u, hc ▸ hσ.rotate.rotate.isCorner₁ hT.rotate.rotate⟩
  have hK := hgrid.isCorner d 0
  have hfix : ∀ i o r, σ (φ.symm (d, gridCornerPoint (0 : Fin 4) i o), r) =
      (φ.symm (d, gridCornerPoint (0 : Fin 4) i o), r) := fun i o r =>
    hσ.fixed _ (fun _ _ => gridCorner_ne (Ne.symm ha) _ _)
      (fun _ _ => gridCorner_ne (Ne.symm hb) _ _) (fun _ _ => gridCorner_ne (Ne.symm hc) _ _) r
  exact ⟨0, hK.injective,
    fun i o o' ho => moveSlots_edge_of_eq (hK.back i o o' ho) (hfix _ _ _) (hfix _ _ _),
    fun i i' o hi => moveSlots_edge_of_eq (hK.forth i i' o hi) (hfix _ _ _) (hfix _ _ _)⟩

end Canon.UnorientedDiagram

namespace Canon.LinkDiagram

open UnorientedDiagram

variable {D D' : LinkDiagram} {E E' : UnorientedDiagram} {m : ℕ} [NeZero m]

/-- The bracket of a grid cable of an oriented diagram is unchanged by the second move. -/
theorem IsReidemeisterTwo.kauffmanBracket_gridCable_eq (h : D.IsReidemeisterTwo D')
    (hE : IsGridCable D.toUnorientedDiagram E m) (hE' : IsGridCable D'.toUnorientedDiagram E' m) :
    E.kauffmanBracket = E'.kauffmanBracket := by
  obtain ⟨c, d, s, t, e, ⟨hcd, h1, h2, hpar⟩, he, hsign⟩ := h
  obtain ⟨hf, φ, hport, hgrid⟩ := (isGridCable_iff _ E).1 hE
  obtain ⟨f, rfl⟩ : ∃ f, s = f + 1 := ⟨s - 1, (sub_add_cancel s 1).symm⟩
  have hf3 : f + 1 + 3 = f := by rw [add_assoc]; simp
  rw [hf3] at h2
  have hB : E.IsBlockBigon (fun i o => φ.symm (c, gridCornerPoint f i o)) f
      (fun i o => φ.symm (d, gridCornerPoint t i o)) t :=
    { corner := hgrid.isCorner c f
      corner' := hgrid.isCorner d t
      join := hport.cornersJoin h1
      join' := hport.cornersJoin (by rw [← h2, D.edge_edge])
      disjoint := fun _ _ _ _ => gridCorner_ne hcd _ _
      parity := by clear * - hpar; revert f t; decide }
  obtain ⟨E'', e', he'⟩ := UnorientedDiagram.exists_isErasure E (IsBlockBigon.crossings
    (fun i o => φ.symm (c, gridCornerPoint f i o)) (fun i o => φ.symm (d, gridCornerPoint t i o)))
  have hU : ∀ x, x ∈ IsBlockBigon.crossings (fun i o => φ.symm (c, gridCornerPoint f i o))
      (fun i o => φ.symm (d, gridCornerPoint t i o)) ↔
      (φ x).1 ∈ ({c, d} : Finset (Fin D.numCrossings)) := by
    intro x
    rw [IsBlockBigon.mem_crossings, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨i, o, rfl⟩ | ⟨o, i, rfl⟩) <;> simp
    · rintro (hx | hx)
      · obtain ⟨i, o, hio⟩ := gridCornerPoint_surjective f (φ x).2.1 (φ x).2.2
        exact Or.inl ⟨i, o, by rw [hio, ← hx]; exact φ.symm_apply_apply x⟩
      · obtain ⟨i, o, hio⟩ := gridCornerPoint_surjective t (φ x).2.1 (φ x).2.2
        exact Or.inr ⟨i, o, by rw [hio, ← hx]; exact φ.symm_apply_apply x⟩
  have hχ : ∀ z, D.isOutgoing (Prod.map e id z) = D'.isOutgoing z := fun z => by
    simp [LinkDiagram.isOutgoing, hsign]
  have hgc : IsGridCable D'.toUnorientedDiagram E'' m :=
    isGridCable_of_isErasure hf hport hgrid he hU he'
      (χ := D.isOutgoing) (fun x => ⟨D.isOutgoing_edge x, D.isOutgoing_opposite x⟩)
      fun x => by rw [hχ, hχ, D'.isOutgoing_edge]
  exact (hB.kauffmanBracket_eq he').trans (hgc.isIso hE').kauffmanBracket_eq

/-- The bracket of a grid cable of an oriented diagram is unchanged by the third move. -/
theorem IsReidemeisterThree.kauffmanBracket_gridCable_eq (h : D.IsReidemeisterThree D')
    (hE : IsGridCable D.toUnorientedDiagram E m) (hE' : IsGridCable D'.toUnorientedDiagram E' m) :
    E.kauffmanBracket = E'.kauffmanBracket :=
  hE.kauffmanBracket_eq_of_isReidemeisterThree h.toUnoriented hE'

end Canon.LinkDiagram
