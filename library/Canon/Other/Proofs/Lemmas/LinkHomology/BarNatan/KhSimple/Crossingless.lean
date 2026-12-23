import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.CurveDiscsFactor
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.TrivialPairs
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.FlatWindow

/-!
# Pairs of crossingless codes

Between crossingless codes discs generate the maps of their degree: the number of closed curves
less the arcs of the source. If the codes join their ends alike this is the number of their
circles, as for an isotopy, a birth or a death; if they differ at two arcs as the two sides of a
saddle it is one less.

## Main results

* `Canon.VirtualTangleDiagram.exists_isDiscs_of_matching_eq`,
  `Canon.VirtualTangleDiagram.exists_isDiscs_of_saddle`;
* `Canon.VirtualTangleDiagram.hasGenerator_of_matching_eq`;
* `Canon.VirtualTangleDiagram.hasGenerator_of_saddle`;
* `Canon.VirtualTangleDiagram.matching_eq_of_forall_edge`: the hypothesis from the edges.
-/

noncomputable section

namespace Canon.BarNatan

variable {n : ℕ} {S T : Smoothing n}

/-- A curve stays in a set of ends that both smoothings join among themselves. -/
theorem mem_of_mem_closureUnder {P : Finset (Fin n)}
    (hS : ∀ x ∈ P, S.arc x ∈ P) (hT : ∀ x ∈ P, T.arc x ∈ P) {i j : Fin n} (hi : i ∈ P)
    (h : j ∈ closureUnder S.arc T.arc i) : j ∈ P := by
  rw [mem_closureUnder_iff S.arc.injective T.arc.injective] at h
  suffices i ∈ P ↔ j ∈ P from this.1 hi
  clear hi
  induction h with
  | rel x y hxy =>
    rcases hxy with rfl | rfl
    · exact ⟨hS x, fun hy => by simpa [S.arc_arc] using hS _ hy⟩
    · exact ⟨hT x, fun hy => by simpa [T.arc_arc] using hT _ hy⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The curves through the ends are those through the first ends of the arcs of the source. -/
theorem image_closureUnder_eq : Finset.univ.image (closureUnder S.arc T.arc) =
    (Finset.univ.filter fun i => i < S.arc i).image (closureUnder S.arc T.arc) := by
  refine (Finset.image_subset_image (Finset.filter_subset _ _)).antisymm' fun c hc => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc
  rcases lt_or_gt_of_ne (S.arc_ne i).symm with h | h
  · exact Finset.mem_image.2 ⟨i, by simp [h], rfl⟩
  · refine Finset.mem_image.2 ⟨S.arc i, by simp [S.arc_arc, h], ?_⟩
    rw [← Cobordism.orbitSet_pair, orbitSet_eq_iff]
    exact .symm _ _ (.rel _ _ ⟨S.arc, by simp, rfl⟩)

/-- If the arcs agree, each arc bounds a curve of its own. -/
theorem card_boundaryCurve_of_matching_eq (h : T.matching = S.matching) :
    Fintype.card (BoundaryCurve S T) =
      Fintype.card S.Circle + Fintype.card T.Circle + S.numArcs := by
  have harc : T.arc = S.arc := Equiv.ext fun i => congrArg (fun M => Smoothing.otherEnd M i) h
  simp only [Fintype.card_sum, Fintype.card_coe, ← add_assoc, Smoothing.numArcs,
    image_closureUnder_eq]
  congr 1
  refine Finset.card_image_of_injOn fun i hi j hj hij => ?_
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
  rw [harc] at hij
  rcases mem_closureUnder_self_pair hij with rfl | rfl
  · rfl
  · exact absurd hj (by rw [S.arc_arc] at hi; exact hi.asymm)

/-- If two smoothings differ at two arcs, as before and after a saddle, there is one curve fewer
than arcs. -/
theorem card_boundaryCurve_of_saddle {i₀ j₀ : Fin n} (h₀ : j₀ ≠ i₀) (h₁ : j₀ ≠ S.arc i₀)
    (h₂ : T.arc i₀ = j₀)
    (hrest : ∀ x, x ≠ i₀ → x ≠ S.arc i₀ → x ≠ j₀ → x ≠ S.arc j₀ → T.arc x = S.arc x) :
    Fintype.card (BoundaryCurve S T) + 1 =
      Fintype.card S.Circle + Fintype.card T.Circle + S.numArcs := by
  classical
  let first : Fin n → Fin n := fun x => min x (S.arc x)
  let A := Finset.univ.filter fun x => x < S.arc x
  have hfirst : ∀ x, first x ∈ A := fun x => by
    rcases lt_or_gt_of_ne (S.arc_ne x).symm with h | h
    · simp [A, first, h, h.le]
    · simp [A, first, h, h.le, S.arc_arc]
  have hclass : ∀ x, closureUnder S.arc T.arc (first x) = closureUnder S.arc T.arc x := fun x => by
    rcases min_choice x (S.arc x) with h | h
    · rw [show first x = x from h]
    · rw [show first x = S.arc x from h, ← Cobordism.orbitSet_pair, orbitSet_eq_iff]
      exact .symm _ _ (.rel _ _ ⟨S.arc, by simp, rfl⟩)
  have hab : first i₀ ≠ first j₀ := fun h => by
    rcases min_choice i₀ (S.arc i₀) with e | e <;> rcases min_choice j₀ (S.arc j₀) with e' | e' <;>
      simp only [first, e, e'] at h
    exacts [h₀ h.symm, h₁ ((congrArg S.arc h).trans (S.arc_arc j₀)).symm, h₁ h.symm,
      h₀ (S.arc.injective h).symm]
  have himage : A.image (closureUnder S.arc T.arc) =
      (A.erase (first j₀)).image (closureUnder S.arc T.arc) := by
    refine (Finset.image_subset_image (Finset.erase_subset _ _)).antisymm' fun c hc => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hc
    by_cases hxj : x = first j₀
    · subst hxj
      refine Finset.mem_image.2 ⟨first i₀, Finset.mem_erase.2 ⟨hab, hfirst i₀⟩, ?_⟩
      rw [hclass, hclass, ← Cobordism.orbitSet_pair, orbitSet_eq_iff]
      exact .rel _ _ ⟨T.arc, by simp, h₂⟩
    · exact Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hxj, hx⟩)
  have hinj : Set.InjOn (closureUnder S.arc T.arc) (A.erase (first j₀) : Set (Fin n)) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_erase, A, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx hy
    by_contra hne
    have hmem : ∀ {u v}, closureUnder S.arc T.arc u = closureUnder S.arc T.arc v →
        v ∈ closureUnder S.arc T.arc u := fun {u v} h => by
      rw [h, mem_closureUnder_iff S.arc.injective T.arc.injective]
    -- an arc off the square closes up by itself
    have hoff : ∀ {u v}, u < S.arc u → v < S.arc v → v ∈ closureUnder S.arc T.arc u →
        u ≠ first i₀ → u ≠ first j₀ → v = u := by
      intro u v hu hv h hui huj
      have key : ∀ z, u ≠ first z → u ≠ z ∧ u ≠ S.arc z := fun z hz => by
        constructor <;> rintro rfl
        · exact hz (min_eq_left hu.le).symm
        · rw [S.arc_arc] at hu
          exact hz (min_eq_right hu.le).symm
      obtain ⟨hi, hi'⟩ := key i₀ hui
      obtain ⟨hj, hj'⟩ := key j₀ huj
      have hTu : T.arc u = S.arc u := hrest u hi hi' hj hj'
      have := mem_of_mem_closureUnder (P := {u, S.arc u}) (by simp [S.arc_arc])
        (fun z hz => by
          rcases Finset.mem_insert.1 hz with rfl | hz
          · simp [hTu]
          · rw [Finset.mem_singleton.1 hz, ← hTu, T.arc_arc]; simp)
        (Finset.mem_insert_self _ _) h
      rcases Finset.mem_insert.1 this with h | h
      · exact h
      · rw [Finset.mem_singleton.1 h, S.arc_arc] at hv
        exact absurd hu hv.asymm
    by_cases hxi : x = first i₀
    · exact hne (hoff hy.2 hx.2 (hmem hxy.symm) (fun h => hne (hxi.trans h.symm)) hy.1)
    · exact hne (hoff hx.2 hy.2 (hmem hxy) hxi hx.1).symm
  simp only [Fintype.card_sum, Fintype.card_coe, ← add_assoc, Smoothing.numArcs,
    image_closureUnder_eq]
  show _ + (A.image _).card + 1 = _ + A.card
  rw [himage, Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (hfirst j₀)]
  have := Finset.card_pos.2 ⟨_, hfirst j₀⟩
  omega

end Canon.BarNatan

namespace Canon.VirtualTangleDiagram

open BarNatan CategoryTheory UndottedCob UnorientedVirtualTangleDiagram

variable {n : ℕ} {D D' : VirtualTangleDiagram n} [IsEmpty (Fin D.numCrossings)]
  [IsEmpty (Fin D'.numCrossings)]

/-- Discs between crossingless codes are a generator. -/
theorem hasGenerator_of_isDiscs (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    (φ : Cobordism (stateSmoothing hD (emptyLayer D).1) (stateSmoothing hD' (emptyLayer D').1))
    (hφ : φ.IsDiscs) : D.HasGenerator D' φ.degree := by
  obtain ⟨u, hu⟩ := exists_hom_entry (R := ℤ) φ hφ
  let : Unique (((D.bracket ℤ hD).X 0).ι) :=
    ⟨⟨emptyLayer D⟩, fun B => Subtype.ext (layer_of_isEmpty D B).1⟩
  let : Unique (((D'.bracket ℤ hD').X 0).ι) :=
    ⟨⟨emptyLayer D'⟩, fun B => Subtype.ext (layer_of_isEmpty D' B).1⟩
  refine ⟨hD, hD', u, ?_⟩
  have hs : D.signSum = D'.signSum := by
    simp [signSum, numPositive, numNegative, Finset.eq_empty_of_isEmpty]
  rw [hs, sub_self, add_zero]
  exact isDegreeGenerator_of_single 0 (fun r hr => ⟨fun B => hr (layer_of_isEmpty D B).2⟩)
    (fun r hr => ⟨fun B => hr (layer_of_isEmpty D' B).2⟩) u φ hφ hu

/-- Discs between crossingless codes that join their ends alike have degree the number of their
circles. -/
theorem exists_isDiscs_of_matching_eq (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    (h : (stateSmoothing hD' ∅).matching = (stateSmoothing hD ∅).matching) :
    ∃ φ : Cobordism (stateSmoothing hD ∅) (stateSmoothing hD' ∅),
      φ.IsDiscs ∧ φ.degree = D.numFreeCircles + D'.numFreeCircles := by
  obtain ⟨φ, hφ, hd⟩ := Cobordism.exists_isDiscs (stateSmoothing hD ∅) (stateSmoothing hD' ∅)
  have hc := card_boundaryCurve_of_matching_eq h
  rw [card_circle_of_isEmpty, card_circle_of_isEmpty] at hc
  exact ⟨φ, hφ, hd.trans (by omega)⟩

/-- Discs between crossingless codes that differ as before and after a saddle have degree one less
than the number of their circles. -/
theorem exists_isDiscs_of_saddle (hD : D.IsPlanar) (hD' : D'.IsPlanar) {i₀ j₀ : Fin n}
    (h₀ : j₀ ≠ i₀) (h₁ : j₀ ≠ (stateSmoothing hD ∅).arc i₀)
    (h₂ : (stateSmoothing hD' ∅).arc i₀ = j₀)
    (hrest : ∀ x, x ≠ i₀ → x ≠ (stateSmoothing hD ∅).arc i₀ → x ≠ j₀ →
      x ≠ (stateSmoothing hD ∅).arc j₀ →
        (stateSmoothing hD' ∅).arc x = (stateSmoothing hD ∅).arc x) :
    ∃ φ : Cobordism (stateSmoothing hD ∅) (stateSmoothing hD' ∅),
      φ.IsDiscs ∧ φ.degree = D.numFreeCircles + D'.numFreeCircles - 1 := by
  obtain ⟨φ, hφ, hd⟩ := Cobordism.exists_isDiscs (stateSmoothing hD ∅) (stateSmoothing hD' ∅)
  have hc := card_boundaryCurve_of_saddle h₀ h₁ h₂ hrest
  rw [card_circle_of_isEmpty, card_circle_of_isEmpty] at hc
  exact ⟨φ, hφ, hd.trans (by omega)⟩

/-- Crossingless codes that join their ends alike have a generator of characteristic the number of
their circles. -/
theorem hasGenerator_of_matching_eq (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    (h : (stateSmoothing hD' ∅).matching = (stateSmoothing hD ∅).matching) :
    D.HasGenerator D' (D.numFreeCircles + D'.numFreeCircles) := by
  obtain ⟨φ, hφ, hd⟩ := exists_isDiscs_of_matching_eq hD hD' h
  exact hd ▸ hasGenerator_of_isDiscs hD hD' φ hφ

/-- Crossingless codes that differ as before and after a saddle have a generator of
characteristic one less than the number of their circles. -/
theorem hasGenerator_of_saddle (hD : D.IsPlanar) (hD' : D'.IsPlanar) {i₀ j₀ : Fin n}
    (h₀ : j₀ ≠ i₀) (h₁ : j₀ ≠ (stateSmoothing hD ∅).arc i₀)
    (h₂ : (stateSmoothing hD' ∅).arc i₀ = j₀)
    (hrest : ∀ x, x ≠ i₀ → x ≠ (stateSmoothing hD ∅).arc i₀ → x ≠ j₀ →
      x ≠ (stateSmoothing hD ∅).arc j₀ →
        (stateSmoothing hD' ∅).arc x = (stateSmoothing hD ∅).arc x) :
    D.HasGenerator D' (D.numFreeCircles + D'.numFreeCircles - 1) := by
  obtain ⟨φ, hφ, hd⟩ := exists_isDiscs_of_saddle hD hD' h₀ h₁ h₂ hrest
  exact hd ▸ hasGenerator_of_isDiscs hD hD' φ hφ

omit [IsEmpty (Fin D.numCrossings)] in
/-- Where an edge runs from one end to another the two are joined. -/
theorem arc_eq_of_edge (hD : D.IsPlanar) {i i' : Fin n}
    (h : D.edge (Sum.inr i) = Sum.inr i') : (stateSmoothing hD ∅).arc i = i' := by
  rw [stateSmoothing_arc]
  have hne : i' ≠ i := fun e => D.edge_ne (Sum.inr i) (e ▸ h)
  have hrel : D.stateSetoid ∅ (Sum.inr i) (Sum.inr i') := .rel _ _ (.inl h)
  exact (((D.stateSetoid_inr_iff ∅).1 hrel).resolve_left hne).symm
omit [IsEmpty (Fin D.numCrossings)] [IsEmpty (Fin D'.numCrossings)] in
/-- Codes whose edges join the ends alike join them alike in every smoothing of none. -/
theorem matching_eq_of_forall_edge (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    (h : ∀ i, ∃ j, D.edge (Sum.inr i) = Sum.inr j ∧ D'.edge (Sum.inr i) = Sum.inr j) :
    (stateSmoothing hD' ∅).matching = (stateSmoothing hD ∅).matching := by
  have key : ∀ (M : PlanarMatching 0 n) i, M.partner (Sum.inr i) =
      Sum.inr (Smoothing.otherEnd M i) := fun M i => by
    rcases hM : M.partner (Sum.inr i) with x | x
    · exact x.elim0
    · simp [Smoothing.otherEnd, hM]
  refine PlanarMatching.ext (funext fun x => ?_)
  rcases x with i | i
  · exact i.elim0
  obtain ⟨j, hj, hj'⟩ := h i
  rw [key, key]
  exact congrArg Sum.inr ((arc_eq_of_edge hD' hj').trans (arc_eq_of_edge hD hj).symm)

end Canon.VirtualTangleDiagram

end
