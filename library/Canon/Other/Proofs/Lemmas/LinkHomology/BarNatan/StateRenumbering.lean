import Canon.Other.Proofs.Lemmas.Knot.ClassesTransport
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Relabel
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StateSweep

/-!
# States of a code whose crossings are renumbered

A renumbering of the crossings that carries edges to edges carries the circles, the arcs and the
surfaces between states along.
-/

namespace Canon.UnorientedVirtualTangleDiagram

open BarNatan Sum

variable {b : ℕ} {D D' : UnorientedVirtualTangleDiagram b}

/-- The map of places given by a renumbering of the crossings. -/
abbrev renumberPlace (e : Fin D.numCrossings ≃ Fin D'.numCrossings) : D.Place ≃ D'.Place :=
  Equiv.sumCongr (Equiv.prodCongr e (Equiv.refl _)) (Equiv.refl _)

/-- The renumbering carries the edges of one code to those of the other. -/
abbrev IsRenumbering (e : Fin D.numCrossings ≃ Fin D'.numCrossings) : Prop :=
  ∀ x, renumberPlace e (D.edge x) = D'.edge (renumberPlace e x)

variable {e : Fin D.numCrossings ≃ Fin D'.numCrossings}

theorem renumberPlace_smoothPartner (B : Finset (Fin D.numCrossings)) (x : D.Place) :
    renumberPlace e (D.smoothPartner B x) =
      D'.smoothPartner (B.map e.toEmbedding) (renumberPlace e x) := by
  rcases x with ⟨c, s⟩ | i
  · by_cases hc : c ∈ B <;> simp [smoothPartner, hc]
  · rfl

theorem IsRenumbering.closureUnder_eq (he : IsRenumbering e) (B : Finset (Fin D.numCrossings))
    (x : D.Place) :
    (closureUnder D.edge (D.smoothPartner B) x).image (renumberPlace e) =
      closureUnder D'.edge (D'.smoothPartner (B.map e.toEmbedding)) (renumberPlace e x) :=
  closureUnder_map (renumberPlace e) he (renumberPlace_smoothPartner B) x

theorem IsRenumbering.stateSetoid_iff (he : IsRenumbering e) {B : Finset (Fin D.numCrossings)}
    {x y : D.Place} :
    D'.stateSetoid (B.map e.toEmbedding) (renumberPlace e x) (renumberPlace e y) ↔
      D.stateSetoid B x y := by
  rw [← mem_stateClass_iff, ← he.closureUnder_eq,
    (renumberPlace e).injective.mem_finset_image, mem_stateClass_iff]

theorem IsRenumbering.stateOtherEnd_eq (he : IsRenumbering e) (B : Finset (Fin D.numCrossings))
    (i : Fin b) : D'.stateOtherEnd (B.map e.toEmbedding) i = D.stateOtherEnd B i := by
  refine (D'.stateOtherEnd_eq_iff _).2 ((D'.stateJoins_iff _).2 ?_)
  obtain ⟨hne, h⟩ := (D.stateJoins_iff B).1 (D.stateJoins_stateOtherEnd B i)
  exact ⟨hne, he.stateSetoid_iff.2 h⟩

theorem IsRenumbering.matching_eq (he : IsRenumbering e) (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    (B : Finset (Fin D.numCrossings)) :
    (stateSmoothing hD' (B.map e.toEmbedding)).matching = (stateSmoothing hD B).matching := by
  have key : ∀ M M' : PlanarMatching 0 b, M.partner = M'.partner → M = M' := by
    rintro ⟨f, _, _, _⟩ ⟨g, _, _, _⟩ (rfl : f = g)
    rfl
  refine key _ _ (funext fun x => ?_)
  rcases x with i | i
  · exact i.elim0
  · exact congrArg inr (he.stateOtherEnd_eq B i)

theorem IsRenumbering.image_mem_circleSet (he : IsRenumbering e)
    {B : Finset (Fin D.numCrossings)} (K : Finset D.Place) :
    K.image (renumberPlace e) ∈ D'.circleSet (B.map e.toEmbedding) ↔ K ∈ D.circleSet B := by
  have hinr : ∀ i, renumberPlace e (inr i) = inr i := fun _ => rfl
  simp only [circleSet, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  refine and_congr ⟨fun ⟨y, hy⟩ => ?_, fun ⟨x, hx⟩ => ⟨renumberPlace e x, ?_⟩⟩ ?_
  · obtain ⟨x, rfl⟩ := (renumberPlace e).surjective y
    exact ⟨x, Finset.image_injective (renumberPlace e).injective
      ((he.closureUnder_eq B x).trans hy)⟩
  · rw [← he.closureUnder_eq, hx]
  · refine ⟨fun h i hi => h i ⟨inr i, hi, rfl⟩, ?_⟩
    rintro h i ⟨y, hy, hyi⟩
    exact h i ((renumberPlace e).injective (hyi.trans (hinr i).symm) ▸ hy)

variable (e) in
/-- The circles of a state, renumbered, the free circles along a given bijection. -/
noncomputable def renumberCircle (he : IsRenumbering e)
    (φ : Fin D.numFreeCircles ≃ Fin D'.numFreeCircles) (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    (B : Finset (Fin D.numCrossings)) :
    (stateSmoothing hD B).Circle ≃ (stateSmoothing hD' (B.map e.toEmbedding)).Circle :=
  Equiv.sumCongr
    (Equiv.ofBijective (fun K => ⟨K.1.image (renumberPlace e), (he.image_mem_circleSet K.1).2 K.2⟩)
      ⟨fun K L h => Subtype.ext
          (Finset.image_injective (renumberPlace e).injective (congrArg Subtype.val h)),
        fun L => by
          refine ⟨⟨L.1.image (renumberPlace e).symm, (he.image_mem_circleSet _).1 ?_⟩, ?_⟩
          · rw [Finset.image_image, Equiv.self_comp_symm, Finset.image_id]
            exact L.2
          · refine Subtype.ext ?_
            show (L.1.image _).image _ = L.1
            rw [Finset.image_image, Equiv.self_comp_symm, Finset.image_id]⟩)
    φ

theorem IsRenumbering.sweepSetoid_iff (he : IsRenumbering e) {B B' : Finset (Fin D.numCrossings)}
    {x y : D.Place} :
    D'.sweepSetoid (B.map e.toEmbedding) (B'.map e.toEmbedding) (renumberPlace e x)
        (renumberPlace e y) ↔ D.sweepSetoid B B' x y := by
  constructor
  · intro h
    have hle : D'.sweepSetoid (B.map e.toEmbedding) (B'.map e.toEmbedding) ≤
        Setoid.comap (renumberPlace e).symm (D.sweepSetoid B B') := by
      refine sup_le ?_ ?_ <;> intro u v huv <;>
        obtain ⟨u, rfl⟩ := (renumberPlace e).surjective u <;>
        obtain ⟨v, rfl⟩ := (renumberPlace e).surjective v <;>
        show D.sweepSetoid B B' _ _ <;> simp only [Equiv.symm_apply_apply]
      exacts [(le_sup_left : D.stateSetoid B ≤ _) (he.stateSetoid_iff.1 huv),
        (le_sup_right : D.stateSetoid B' ≤ _) (he.stateSetoid_iff.1 huv)]
    have h' : D.sweepSetoid B B' ((renumberPlace e).symm (renumberPlace e x))
        ((renumberPlace e).symm (renumberPlace e y)) := hle h
    simpa only [Equiv.symm_apply_apply] using h'
  · intro h
    have hle : D.sweepSetoid B B' ≤ Setoid.comap (renumberPlace e)
        (D'.sweepSetoid (B.map e.toEmbedding) (B'.map e.toEmbedding)) :=
      sup_le (fun _ _ huv => (le_sup_left : D'.stateSetoid _ ≤ _) (he.stateSetoid_iff.2 huv))
        (fun _ _ huv => (le_sup_right : D'.stateSetoid _ ≤ _) (he.stateSetoid_iff.2 huv))
    exact hle h

theorem IsRenumbering.sweepClass_eq (he : IsRenumbering e) (B B' : Finset (Fin D.numCrossings))
    (K : Finset D.Place) :
    D'.sweepClass (B.map e.toEmbedding) (B'.map e.toEmbedding) (K.image (renumberPlace e)) =
      (D.sweepClass B B' K).image (renumberPlace e) := by
  ext y
  obtain ⟨y, rfl⟩ := (renumberPlace e).surjective y
  simp only [mem_sweepClass, Finset.mem_image, exists_exists_and_eq_and,
    he.sweepSetoid_iff, (renumberPlace e).injective.eq_iff, exists_eq_right]

/-- The surface between renumbered states is the renumbered surface. -/
theorem IsRenumbering.sweepComponents_eq (he : IsRenumbering e)
    (φ : Fin D.numFreeCircles ≃ Fin D'.numFreeCircles) (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    {B B' : Finset (Fin D.numCrossings)}
    (f : Cobordism (stateSmoothing hD B) (stateSmoothing hD B'))
    (hf : f.components = sweepComponents hD B B') :
    sweepComponents hD' (B.map e.toEmbedding) (B'.map e.toEmbedding) =
      f.components.map (ComponentData.map (atomMap
        (S := stateSmoothing hD' (B.map e.toEmbedding))
        (T := stateSmoothing hD' (B'.map e.toEmbedding))
        (renumberCircle e he φ hD hD' B) (renumberCircle e he φ hD hD' B') id)) := by
  classical
  rw [hf]
  set m : Atom (stateSmoothing hD B) (stateSmoothing hD B') →
      Atom (stateSmoothing hD' (B.map e.toEmbedding)) (stateSmoothing hD' (B'.map e.toEmbedding)) :=
    atomMap (renumberCircle e he φ hD hD' B) (renumberCircle e he φ hD hD' B') id with hm
  have hmb : Function.Bijective m :=
    ((renumberCircle e he φ hD hD' B).sumCongr
      ((renumberCircle e he φ hD hD' B').sumCongr (Equiv.refl _))).bijective
  have hpiece : ∀ a, atomPiece hD' (B.map e.toEmbedding) (B'.map e.toEmbedding) (m a) =
      Sum.map (fun C => C.image (renumberPlace e)) φ (atomPiece hD B B' a) := by
    rintro ((K | k) | (K | k) | i)
    · exact congrArg inl (he.sweepClass_eq B B' K.1)
    · rfl
    · exact congrArg inl (he.sweepClass_eq B B' K.1)
    · rfl
    · refine congrArg inl (Eq.trans ?_ (he.sweepClass_eq B B' {inr i}))
      rw [Finset.image_singleton]
      rfl
  refine (eq_of_forall_mem (fun a => ?_) (countP_sweepComponents hD' _ _) ?_
    (fun p => nonempty_of_mem_sweepComponents hD') ?_).symm
  · obtain ⟨a, rfl⟩ := hmb.2 a
    exact Cobordism.countP_map_atomMap (Equiv.injective _) (Equiv.injective _)
      Function.injective_id ⟨sweepComponents hD B B', countP_sweepComponents hD B B',
        fun p hp => (f.isSurface p (hf ▸ hp))⟩ a
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    exact (nonempty_of_mem_sweepComponents hD hq).image _
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    obtain ⟨a, rfl⟩ := (mem_sweepComponents hD).1 hq
    refine (mem_sweepComponents hD').2 ⟨m a, ComponentData.ext ?_ ?_ rfl⟩
    · ext c
      obtain ⟨c, rfl⟩ := hmb.2 c
      simp only [ComponentData.map_boundary, hmb.1.mem_finset_image, Finset.mem_filter,
        Finset.mem_univ, true_and, hpiece]
      exact (Sum.map_injective.2 ⟨Finset.image_injective (renumberPlace e).injective,
        φ.injective⟩).eq_iff.symm
    · rw [ComponentData.map_degree, hpiece]
      rcases atomPiece hD B B' a with C | k
      · simp only [Sum.map_inl, Sum.elim_inl, neg_inj, Nat.cast_inj]
        rw [← Finset.map_sdiff, Finset.filter_map, Finset.card_map]
        congr 1
        refine Finset.filter_congr fun c _ => ?_
        exact ((renumberPlace e).injective.mem_finset_image (a := inl (c, 0))).symm
      · simp

end Canon.UnorientedVirtualTangleDiagram
