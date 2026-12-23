import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Relabel
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StateSweep

/-!
# Degrees on the pieces between two states

The degree of a piece between two states counts the changed crossings on it, so a labelling that
is constant on pieces adds degrees up by the labels of the changed crossings. Between a state and
itself the surface is the product.
-/

namespace Canon.BarNatan

/-- Summing counts over selected members counts the pairs. -/
theorem sum_card_filter_eq_sum_countP {α β : Type*} [DecidableEq β] (F : Multiset α) (Δ : Finset β)
    (q : α → Prop) [DecidablePred q] (r : β → α → Prop) [∀ c, DecidablePred (r c)]
    [∀ p, DecidablePred fun c => r c p] :
    ((F.filter q).map fun p => (Δ.filter fun c => r c p).card).sum =
      ∑ c ∈ Δ, F.countP fun p => q p ∧ r c p := by
  induction F using Multiset.induction with
  | empty => simp
  | cons p F ih =>
    rw [Multiset.filter_cons]
    simp only [Multiset.countP_cons, Finset.sum_add_distrib]
    split_ifs with h
    · simp only [h, true_and, Multiset.map_add, Multiset.map_singleton, Multiset.sum_add,
        Multiset.sum_singleton, ih]
      rw [add_comm, Finset.card_filter (fun c => r c p) Δ]
    · simp [h, ih]

end Canon.BarNatan

namespace Canon.UnorientedVirtualTangleDiagram

open Sum BarNatan

variable {b : ℕ} {D : UnorientedVirtualTangleDiagram b} {B B' : Finset (Fin D.numCrossings)}

/-- The atom of the lower state through the first slot of a crossing. -/
noncomputable def slotAtom (hD : D.IsPlanar) (B B' : Finset (Fin D.numCrossings))
    (c : Fin D.numCrossings) : Atom (stateSmoothing hD B) (stateSmoothing hD B') :=
  Sum.map id inr (stateAtom hD B (inl (c, 0)))

theorem atomPiece_slotAtom (hD : D.IsPlanar) (c : Fin D.numCrossings) :
    atomPiece hD B B' (slotAtom hD B B' c) = inl (D.sweepClass B B' {inl (c, 0)}) :=
  atomPiece_stateAtom_source hD _

/-- The degree of a piece is minus the number of changed crossings whose slots lie on it. -/
theorem degree_eq_of_mem_sweepComponents (hD : D.IsPlanar)
    {p : ComponentData (Atom (stateSmoothing hD B) (stateSmoothing hD B'))}
    (hp : p ∈ sweepComponents hD B B') :
    p.degree = -(({c ∈ B' \ B | slotAtom hD B B' c ∈ p.boundary}).card : ℤ) := by
  obtain ⟨a, rfl⟩ := (mem_sweepComponents hD).1 hp
  show Sum.elim (fun C => -(({c ∈ B' \ B | inl (c, 0) ∈ C}).card : ℤ)) (fun _ => 0)
    (atomPiece hD B B' a) = _
  rw [card_changed_on_piece hD (B' \ B) ⟨a, rfl⟩]
  congr 3
  refine Finset.filter_congr fun c _ => ?_
  simp [atomPiece_slotAtom]

/-- A labelling constant on pieces adds degrees up by the changed crossings of each label. -/
theorem sum_degree_filter_label {N : Type*} [DecidableEq N] (hD : D.IsPlanar)
    (g : Atom (stateSmoothing hD B) (stateSmoothing hD B') → N)
    (hg : ∀ p ∈ sweepComponents hD B B', ∀ a ∈ p.boundary, ∀ a' ∈ p.boundary, g a = g a') (n : N) :
    (((sweepComponents hD B B').filter fun p => n ∈ p.boundary.image g).map
        ComponentData.degree).sum =
      -(({c ∈ B' \ B | g (slotAtom hD B B' c) = n}).card : ℤ) := by
  classical
  set F := sweepComponents hD B B' with hF
  have hmap : (F.filter fun p => n ∈ p.boundary.image g).map ComponentData.degree =
      (((F.filter fun p => n ∈ p.boundary.image g).map fun p =>
        ({c ∈ B' \ B | slotAtom hD B B' c ∈ p.boundary}).card).map Nat.cast).map
          (fun m : ℤ => -m) := by
    simp only [Multiset.map_map]
    exact Multiset.map_congr rfl fun p hp =>
      degree_eq_of_mem_sweepComponents hD (hF ▸ Multiset.mem_of_mem_filter hp)
  rw [hmap, Multiset.sum_map_neg, Multiset.map_id', ← Nat.cast_multiset_sum,
    sum_card_filter_eq_sum_countP F (B' \ B) (fun p => n ∈ p.boundary.image g)
      (fun c p => slotAtom hD B B' c ∈ p.boundary), Finset.card_filter, neg_inj, Nat.cast_inj]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h1 : F.countP (fun p => slotAtom hD B B' c ∈ p.boundary) = 1 :=
    countP_sweepComponents hD B B' _
  split_ifs with h
  · refine (Multiset.countP_congr rfl fun p hp => ?_).trans h1
    exact propext ⟨And.right, fun ha => ⟨Finset.mem_image.2 ⟨_, ha, h⟩, ha⟩⟩
  · refine Multiset.countP_eq_zero.2 fun p hp hq => h ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hq.1
    exact hg p hp _ hq.2 _ ha

/-- Between a state and itself lies the product. -/
theorem sweepComponents_self (hD : D.IsPlanar) (B : Finset (Fin D.numCrossings)) :
    sweepComponents hD B B = Cobordism.idComponents (stateSmoothing hD B) := by
  classical
  have hsetoid : D.sweepSetoid B B = D.stateSetoid B := sup_idem _
  have hkey : ∀ x, D.sweepClass B B {x} = closureUnder D.edge (D.smoothPartner B) x := fun x => by
    ext y
    rw [mem_sweepClass, mem_stateClass_iff]
    simp only [Finset.mem_singleton, exists_eq_left]
    rw [hsetoid]
  have hcircle : ∀ K : {S // S ∈ D.circleSet B}, D.sweepClass B B K.1 = K.1 := fun K => by
    obtain ⟨x, hx, -⟩ := mem_circleSet_iff.1 K.2
    rw [hx, sweepClass_closureUnder (.inl rfl), hkey]
  refine eq_of_forall_mem (countP_sweepComponents hD B B) (Cobordism.id _).countP_eq_one
    (fun p => nonempty_of_mem_sweepComponents hD) (fun p hp => ?_) fun p hp => ?_
  · rcases Multiset.mem_add.1 hp with hp | hp <;> obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hp
    exacts [Finset.insert_nonempty _ _, Finset.insert_nonempty _ _]
  obtain ⟨a, rfl⟩ := (mem_sweepComponents hD).1 hp
  have hdeg : Sum.elim (fun C => -(({c ∈ B \ B | inl (c, 0) ∈ C}).card : ℤ)) (fun _ => 0)
      (atomPiece hD B B a) = 0 := by
    rcases atomPiece hD B B a with C | k <;> simp
  rw [hdeg]
  have hcyl : ∀ c : (stateSmoothing hD B).Circle, atomPiece hD B B a = atomPiece hD B B (inl c) →
      (⟨{z | atomPiece hD B B z = atomPiece hD B B a}, 0, 0⟩ :
          ComponentData (Atom (stateSmoothing hD B) (stateSmoothing hD B))) ∈
        Cobordism.idComponents (stateSmoothing hD B) := by
    intro c h
    refine Multiset.mem_add.2 (.inl (Multiset.mem_map.2 ⟨c, Finset.mem_univ _, ?_⟩))
    refine ComponentData.ext (Finset.ext fun z => ?_) rfl rfl
    simp only [Cobordism.cylinder, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and, h]
    constructor
    · rintro (rfl | rfl)
      · rfl
      · rcases c with K | k <;> rfl
    · intro hz
      rcases c with K | k <;> rcases z with (L | m) | (L | m) | i <;>
        simp only [atomPiece_source, atomPiece_source_free, atomPiece_target, atomPiece_target_free,
          atomPiece_end, hcircle, hkey, reduceCtorEq, inl.injEq, inr.injEq] at hz
      · exact .inl (by rw [Subtype.ext hz])
      · exact .inr (by rw [Subtype.ext hz])
      · exact absurd (hz ▸ (D.mem_stateClass_iff B).2 (.refl _) : inr i ∈ K.1)
          ((Finset.mem_filter.1 K.2).2 i)
      · exact .inl (by rw [hz])
      · exact .inr (by rw [hz])
  rcases a with c | c | i
  · exact hcyl c rfl
  · exact hcyl c (by rcases c with K | k <;> rfl)
  have hcurt : (⟨{inr (inr i), inr (inr ((stateSmoothing hD B).arc i))}, 0, 0⟩ :
      ComponentData (Atom (stateSmoothing hD B) (stateSmoothing hD B))) ∈
        Cobordism.idComponents (stateSmoothing hD B) := by
    refine Multiset.mem_add.2 (.inr (Multiset.mem_map.2 ?_))
    rcases lt_or_gt_of_ne ((stateSmoothing hD B).arc_ne i).symm with h | h
    · exact ⟨i, by simpa using h, rfl⟩
    · refine ⟨(stateSmoothing hD B).arc i, ?_, ?_⟩
      · simpa [Smoothing.arc_arc] using h
      · exact ComponentData.ext
          (by simp [Cobordism.curtain, Smoothing.arc_arc, Finset.pair_comm]) rfl rfl
  suffices ({z | atomPiece hD B B z = atomPiece hD B B (inr (inr i))} :
      Finset (Atom (stateSmoothing hD B) (stateSmoothing hD B))) =
        {inr (inr i), inr (inr ((stateSmoothing hD B).arc i))} by rw [this]; exact hcurt
  ext z
  have harc : D.stateSetoid B (inr i) (inr ((stateSmoothing hD B).arc i)) := by
    rw [stateSmoothing_arc]
    exact ((D.stateJoins_iff B).1 (D.stateJoins_stateOtherEnd B i)).2
  refine (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))).trans ?_
  rw [Finset.mem_insert, Finset.mem_singleton, atomPiece_end]
  have hnot : ∀ L : {S // S ∈ D.circleSet B}, L.1 ≠ D.sweepClass B B {inr i} := fun L h => by
    refine (Finset.mem_filter.1 L.2).2 i ?_
    rw [h, hkey]
    exact (D.mem_stateClass_iff B).2 (.refl _)
  rcases z with (L | m) | (L | m) | j
  · exact iff_of_false (fun h => hnot L (by simpa [hcircle] using h)) (by simp)
  · exact iff_of_false (by simp) (by simp)
  · exact iff_of_false (fun h => hnot L (by simpa [hcircle] using h)) (by simp)
  · exact iff_of_false (by simp) (by simp)
  rw [atomPiece_end, inl.injEq, sweepClass_singleton_eq_iff, hsetoid]
  constructor
  · intro h
    rcases em (j = i) with rfl | hne
    · exact .inl rfl
    · rw [stateSmoothing_arc, (D.stateOtherEnd_eq_iff B).2 ((D.stateJoins_iff B).2
        ⟨Ne.symm hne, .symm _ _ h⟩)]
      exact .inr rfl
  · rintro (h | h) <;> obtain rfl := inr_injective (inr_injective h)
    exacts [.refl _, .symm _ _ harc]

end Canon.UnorientedVirtualTangleDiagram
