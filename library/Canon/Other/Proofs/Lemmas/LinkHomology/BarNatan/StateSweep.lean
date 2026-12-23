import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Amalgamation
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StateSurface

/-!
# Stacking the surfaces between states

Stacking the surface from a state to a larger one on that to a still larger one gives the surface
between the outer two, so the squares of the cube of a planar code commute.
-/

namespace Canon.UnorientedVirtualTangleDiagram

open Sum BarNatan

variable {b : ℕ} {D : UnorientedVirtualTangleDiagram b} {B B₁ B₂ B' : Finset (Fin D.numCrossings)}

/-- The states between two states are connected inside their union. -/
theorem stateSetoid_le_sweepSetoid (h : B ≤ B₁) (h' : B₁ ≤ B₂) :
    D.stateSetoid B₁ ≤ D.sweepSetoid B B₂ := by
  refine Setoid.eqvGen_le ?_
  rintro x y (rfl | rfl)
  · exact (le_sup_left : D.stateSetoid B ≤ _) (.rel _ _ (.inl rfl))
  · rcases x with ⟨c, s⟩ | i
    · by_cases hc : c ∈ B
      · exact (le_sup_left : D.stateSetoid B ≤ _)
          (.rel _ _ (.inr (by simp [smoothPartner, hc, h hc])))
      · by_cases hc₁ : c ∈ B₁
        · exact (le_sup_right : D.stateSetoid B₂ ≤ _)
            (.rel _ _ (.inr (by simp [smoothPartner, hc₁, h' hc₁])))
        · exact (le_sup_left : D.stateSetoid B ≤ _)
            (.rel _ _ (.inr (by simp [smoothPartner, hc, hc₁])))
    · exact (D.sweepSetoid B B₂).refl' _

theorem sweepClass_sweepClass {B₃ : Finset (Fin D.numCrossings)}
    (hle : D.sweepSetoid B B' ≤ D.sweepSetoid B₂ B₃) (K : Finset D.Place) :
    D.sweepClass B₂ B₃ (D.sweepClass B B' K) = D.sweepClass B₂ B₃ K := by
  ext z
  simp only [mem_sweepClass]
  exact ⟨fun ⟨w, ⟨x, hx, hxw⟩, hwz⟩ => ⟨x, hx, (D.sweepSetoid B₂ B₃).trans' (hle hxw) hwz⟩,
    fun ⟨x, hx, h⟩ => ⟨x, ⟨x, hx, (D.sweepSetoid B B').refl' x⟩, h⟩⟩

/-- The piece of the larger union that contains a piece. -/
noncomputable def widenPiece (B B₂ : Finset (Fin D.numCrossings)) :
    Finset D.Place ⊕ Fin D.numFreeCircles → Finset D.Place ⊕ Fin D.numFreeCircles :=
  Sum.map (D.sweepClass B B₂) id

open scoped Classical in
/-- The circle or an end of the arc of a state through a place. -/
noncomputable def stateAtom (hD : D.IsPlanar) (S : Finset (Fin D.numCrossings)) (x : D.Place) :
    (stateSmoothing hD S).Circle ⊕ Fin b :=
  if h : ∃ i, D.stateSetoid S x (inr i) then inr h.choose
  else inl (inl ⟨closureUnder D.edge (D.smoothPartner S) x,
    mem_circleSet_iff.2 ⟨x, rfl, not_exists.1 h⟩⟩)

theorem atomPiece_stateAtom_target (hD : D.IsPlanar) (x : D.Place) :
    atomPiece hD B B' (inr (stateAtom hD B' x)) = inl (D.sweepClass B B' {x}) := by
  rw [stateAtom]
  split_ifs with h
  · rw [atomPiece_end]
    exact congrArg inl (sweepClass_singleton_eq_iff.2 ((D.sweepSetoid B B').symm'
      ((le_sup_right : D.stateSetoid B' ≤ _) h.choose_spec)))
  · exact congrArg inl (sweepClass_closureUnder (.inr rfl) x)

theorem atomPiece_stateAtom_source (hD : D.IsPlanar) (x : D.Place) :
    atomPiece hD B B' (Sum.map id inr (stateAtom hD B x)) = inl (D.sweepClass B B' {x}) := by
  rw [stateAtom]
  split_ifs with h
  · refine (atomPiece_end hD _).trans ?_
    exact congrArg inl (sweepClass_singleton_eq_iff.2 ((D.sweepSetoid B B').symm'
      ((le_sup_left : D.stateSetoid B ≤ _) h.choose_spec)))
  · exact congrArg inl (sweepClass_closureUnder (.inl rfl) x)

theorem mem_sweepComponents (hD : D.IsPlanar)
    {p : ComponentData (Atom (stateSmoothing hD B) (stateSmoothing hD B'))} :
    p ∈ sweepComponents hD B B' ↔ ∃ a, p =
      { boundary := {z | atomPiece hD B B' z = atomPiece hD B B' a}
        degree := Sum.elim (fun C => -(({c ∈ B' \ B | inl (c, 0) ∈ C}).card : ℤ)) (fun _ => 0)
          (atomPiece hD B B' a)
        dots := 0 } := by
  simp only [sweepComponents, Multiset.mem_map, Finset.mem_val, Finset.mem_image, Finset.mem_univ,
    true_and]
  exact ⟨fun ⟨_, ⟨a, rfl⟩, e⟩ => ⟨a, e.symm⟩, fun ⟨a, e⟩ => ⟨_, ⟨a, rfl⟩, e.symm⟩⟩

theorem nonempty_of_mem_sweepComponents (hD : D.IsPlanar)
    {p : ComponentData (Atom (stateSmoothing hD B) (stateSmoothing hD B'))}
    (hp : p ∈ sweepComponents hD B B') : p.boundary.Nonempty := by
  obtain ⟨a, rfl⟩ := (mem_sweepComponents hD).1 hp
  exact ⟨a, by simp⟩

theorem atomPiece_eq_of_mem (hD : D.IsPlanar)
    {p : ComponentData (Atom (stateSmoothing hD B) (stateSmoothing hD B'))}
    (hp : p ∈ sweepComponents hD B B') {a a' : Atom (stateSmoothing hD B) (stateSmoothing hD B')}
    (ha : a ∈ p.boundary) : a' ∈ p.boundary ↔ atomPiece hD B B' a' = atomPiece hD B B' a := by
  obtain ⟨z, rfl⟩ := (mem_sweepComponents hD).1 hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  rw [ha]

/-- Two atoms on one piece lie on one component. -/
theorem exists_component_of_piece_eq (hD : D.IsPlanar)
    {a a' : Atom (stateSmoothing hD B) (stateSmoothing hD B')}
    (h : atomPiece hD B B' a = atomPiece hD B B' a') :
    ∃ p ∈ sweepComponents hD B B', a ∈ p.boundary ∧ a' ∈ p.boundary := by
  refine ⟨_, (mem_sweepComponents hD).2 ⟨a, rfl⟩, ?_, ?_⟩ <;> simp [h]

/-- The changed crossings on a piece, counted through their first slots. -/
theorem card_changed_on_piece (hD : D.IsPlanar) (Δ : Finset (Fin D.numCrossings))
    {P : Finset D.Place ⊕ Fin D.numFreeCircles}
    (hP : ∃ a, atomPiece hD B B' a = P) :
    Sum.elim (fun C => -(({c ∈ Δ | inl (c, 0) ∈ C}).card : ℤ)) (fun _ => 0) P =
      -(({c ∈ Δ | inl (D.sweepClass B B' {inl (c, 0)}) = P}).card : ℤ) := by
  obtain ⟨a, ha⟩ := hP
  rcases P with C | k
  · obtain ⟨x, rfl⟩ := exists_eq_sweepClass hD ha
    simp only [Sum.elim_inl, inl.injEq, neg_inj, Nat.cast_inj]
    congr 1
    refine Finset.filter_congr fun c _ => ?_
    rw [sweepClass_singleton_eq_iff, mem_sweepClass]
    simp only [Finset.mem_singleton, exists_eq_left]
    exact Setoid.comm' _
  · simp

/-- The degrees of the components inside one wider piece add up to minus the changed crossings
on it. -/
theorem sum_degree_filter_widen (hD : D.IsPlanar) {E₁ E₂ : Finset (Fin D.numCrossings)}
    (hle : D.sweepSetoid B B' ≤ D.sweepSetoid E₁ E₂)
    (R : Finset D.Place ⊕ Fin D.numFreeCircles)
    {q : ComponentData (Atom (stateSmoothing hD B) (stateSmoothing hD B')) → Prop} [DecidablePred q]
    (hq : ∀ p ∈ sweepComponents hD B B', ∀ a ∈ p.boundary,
      (q p ↔ widenPiece E₁ E₂ (atomPiece hD B B' a) = R)) :
    (((sweepComponents hD B B').filter q).map ComponentData.degree).sum =
      -(({c ∈ B' \ B | inl (D.sweepClass E₁ E₂ {inl (c, 0)}) = R}).card : ℤ) := by
  classical
  set f : Fin D.numCrossings → Finset D.Place ⊕ Fin D.numFreeCircles :=
    fun c => inl (D.sweepClass B B' {inl (c, 0)})
  set s := Finset.univ.image (atomPiece hD B B')
  set mk : Finset D.Place ⊕ Fin D.numFreeCircles →
      ComponentData (Atom (stateSmoothing hD B) (stateSmoothing hD B')) := fun P =>
    { boundary := {z | atomPiece hD B B' z = P}
      degree := Sum.elim (fun C => -(({c ∈ B' \ B | inl (c, 0) ∈ C}).card : ℤ)) (fun _ => 0) P
      dots := 0 }
  have e : sweepComponents hD B B' = s.val.map mk := rfl
  have hsel : ∀ P ∈ s, q (mk P) ↔ widenPiece E₁ E₂ P = R := by
    intro P hP
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hP
    exact hq _ ((mem_sweepComponents hD).2 ⟨a, rfl⟩) a (by simp)
  rw [e, Multiset.filter_map, Multiset.map_map,
    Multiset.filter_congr (p := q ∘ mk) (q := fun P => widenPiece E₁ E₂ P = R) hsel,
      ← Finset.filter_val]
  show ∑ P ∈ s.filter _, (mk P).degree = _
  rw [Finset.sum_congr rfl fun P hP => card_changed_on_piece hD (B' \ B) <| by
    obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hP).1
    exact ⟨a, ha⟩, Finset.sum_neg_distrib]
  rw [← Nat.cast_sum, neg_inj, Nat.cast_inj]
  show ∑ P ∈ _, ({c ∈ B' \ B | f c = P}).card = _
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  congr 1
  refine Finset.filter_congr fun c _ => ?_
  have hfs : f c ∈ s := Finset.mem_image.2
    ⟨_, Finset.mem_univ _, atomPiece_stateAtom_target hD (inl (c, 0))⟩
  refine Finset.mem_filter.trans ((and_iff_right hfs).trans ?_)
  simp only [f, widenPiece, Sum.map_inl, sweepClass_sweepClass hle]

-- The case split over the atoms of both sweeps needs more than the default.
set_option maxHeartbeats 400000 in
/-- The surface between two states is the stack through any state between them. -/
theorem IsPlanar.compComponents_sweepComponents (hD : D.IsPlanar) (h : B ≤ B₁) (h' : B₁ ≤ B₂) :
    Cobordism.compComponents (sweepComponents hD B B₁) (sweepComponents hD B₁ B₂) =
      sweepComponents hD B B₂ := by
  classical
  let S := stateSmoothing hD B
  let T := stateSmoothing hD B₁
  let U := stateSmoothing hD B₂
  let X := (sweepComponents hD B B₁).map (ComponentData.map (Cobordism.lowerIncl (U := U))) +
    (sweepComponents hD B₁ B₂).map (ComponentData.map (Cobordism.upperIncl (S := S)))
  let mid : T.Circle ⊕ Fin b → S.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ Fin b)) :=
    inr ∘ Sum.map id inr
  let L : S.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ Fin b)) → Finset D.Place ⊕ Fin D.numFreeCircles :=
    Sum.elim (fun s => atomPiece hD B B₂ (inl s)) (Sum.elim
      (Sum.map (fun K => D.sweepClass B B₂ K.1) id) fun u => atomPiece hD B B₂ (inr u))
  have hJ₁ : D.sweepSetoid B B₁ ≤ D.sweepSetoid B B₂ :=
    sup_le le_sup_left (stateSetoid_le_sweepSetoid h h')
  have hJ₂ : D.sweepSetoid B₁ B₂ ≤ D.sweepSetoid B B₂ :=
    sup_le (stateSetoid_le_sweepSetoid h h') le_sup_right
  have hlow : ∀ a, L (Cobordism.lowerIncl a) = widenPiece B B₂ (atomPiece hD B B₁ a) := by
    rintro ((K | k) | (K | k) | i) <;>
      first
      | rfl
      | exact congrArg inl (sweepClass_sweepClass hJ₁ _).symm
  have hup : ∀ a, L (Cobordism.upperIncl a) = widenPiece B B₂ (atomPiece hD B₁ B₂ a) := by
    rintro ((K | k) | (K | k) | i) <;>
      first
      | rfl
      | exact congrArg inl (sweepClass_sweepClass hJ₂ _).symm
  have hne : ∀ p ∈ X, p.boundary.Nonempty := by
    intro p hp
    rcases Multiset.mem_add.1 hp with hp | hp <;> obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp <;>
      exact (nonempty_of_mem_sweepComponents hD hq).image _
  have hconst : ∀ p ∈ X, ∀ a ∈ p.boundary, ∀ a' ∈ p.boundary, L a = L a' := by
    intro p hp a ha a' ha'
    rcases Multiset.mem_add.1 hp with hp | hp <;> obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp <;>
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ha <;>
      obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 ha'
    · rw [hlow, hlow, (atomPiece_eq_of_mem hD hq hc).1 hc']
    · rw [hup, hup, (atomPiece_eq_of_mem hD hq hc).1 hc']
  -- the glued components through an atom
  let g : S.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ Fin b)) →
      Multiset (ComponentData (S.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ Fin b)))) := fun a =>
    (amalgamate X).filter fun Q => a ∈ Q.boundary
  have gl : ∀ a a', atomPiece hD B B₁ a = atomPiece hD B B₁ a' →
      g (Cobordism.lowerIncl a) = g (Cobordism.lowerIncl a') := fun a a' e => by
    obtain ⟨p, hp, ha, ha'⟩ := exists_component_of_piece_eq hD e
    have hpX : p.map Cobordism.lowerIncl ∈ X :=
      Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ hp))
    exact Multiset.filter_congr fun Q hQ =>
      ⟨mem_boundary_of_share hQ hpX (Finset.mem_image_of_mem _ ha) (Finset.mem_image_of_mem _ ha'),
       mem_boundary_of_share hQ hpX (Finset.mem_image_of_mem _ ha') (Finset.mem_image_of_mem _ ha)⟩
  have gu : ∀ a a', atomPiece hD B₁ B₂ a = atomPiece hD B₁ B₂ a' →
      g (Cobordism.upperIncl a) = g (Cobordism.upperIncl a') := fun a a' e => by
    obtain ⟨p, hp, ha, ha'⟩ := exists_component_of_piece_eq hD e
    have hpX : p.map Cobordism.upperIncl ∈ X :=
      Multiset.mem_add.2 (.inr (Multiset.mem_map_of_mem _ hp))
    exact Multiset.filter_congr fun Q hQ =>
      ⟨mem_boundary_of_share hQ hpX (Finset.mem_image_of_mem _ ha) (Finset.mem_image_of_mem _ ha'),
       mem_boundary_of_share hQ hpX (Finset.mem_image_of_mem _ ha') (Finset.mem_image_of_mem _ ha)⟩
  have midl : ∀ t, mid t = Cobordism.lowerIncl (inr t) := fun t => by rcases t with t | t <;> rfl
  have midu : ∀ t, mid t = Cobordism.upperIncl (Sum.map id inr t) := fun _ => rfl
  let Φ : D.Place → S.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ Fin b)) := fun x =>
    mid (stateAtom hD B₁ x)
  have hΦ : D.sweepSetoid B B₂ ≤ Setoid.ker (g ∘ Φ) := by
    refine sup_le (le_trans (le_sup_left (b := D.stateSetoid B₁)) ?_)
      (le_trans (le_sup_right (a := D.stateSetoid B₁)) ?_) <;> intro x y hxy <;>
      show g (mid _) = g (mid _)
    · rw [midl, midl]
      exact gl _ _ (by rw [atomPiece_stateAtom_target, atomPiece_stateAtom_target,
        sweepClass_singleton_eq_iff.2 hxy])
    · rw [midu, midu]
      exact gu _ _ (by rw [atomPiece_stateAtom_source, atomPiece_stateAtom_source,
        sweepClass_singleton_eq_iff.2 hxy])
  have hnorm : ∀ a, (∃ x, g a = g (Φ x) ∧ L a = inl (D.sweepClass B B₂ {x})) ∨
      ∃ k, g a = g (mid (inl (inr k))) ∧ L a = inr k := by
    have low : ∀ a, (∃ x, g (Cobordism.lowerIncl a) = g (Φ x) ∧
        L (Cobordism.lowerIncl a) = inl (D.sweepClass B B₂ {x})) ∨
        ∃ k, g (Cobordism.lowerIncl a) = g (mid (inl (inr k))) ∧
          L (Cobordism.lowerIncl a) = inr k := by
      intro a
      rcases hP : atomPiece hD B B₁ a with C | k
      · obtain ⟨x, rfl⟩ := exists_eq_sweepClass hD hP
        refine .inl ⟨x, ?_, by simp [hlow, hP, widenPiece, sweepClass_sweepClass hJ₁]⟩
        show _ = g (mid _)
        rw [midl]
        exact gl _ _ (by rw [atomPiece_stateAtom_target, hP])
      · refine .inr ⟨k, ?_, by simp [hlow, hP, widenPiece]⟩
        rw [midl]
        exact gl _ _ (by rw [hP]; rfl)
    have up : ∀ a, (∃ x, g (Cobordism.upperIncl a) = g (Φ x) ∧
        L (Cobordism.upperIncl a) = inl (D.sweepClass B B₂ {x})) ∨
        ∃ k, g (Cobordism.upperIncl a) = g (mid (inl (inr k))) ∧
          L (Cobordism.upperIncl a) = inr k := by
      intro a
      rcases hP : atomPiece hD B₁ B₂ a with C | k
      · obtain ⟨x, rfl⟩ := exists_eq_sweepClass hD hP
        refine .inl ⟨x, ?_, by simp [hup, hP, widenPiece, sweepClass_sweepClass hJ₂]⟩
        show _ = g (mid _)
        rw [midu]
        exact gu _ _ (by rw [atomPiece_stateAtom_source, hP])
      · refine .inr ⟨k, ?_, by simp [hup, hP, widenPiece]⟩
        rw [midu]
        exact gu _ _ (by rw [hP]; rfl)
    rintro (c | a)
    exacts [low (inl c), up a]
  have hcover : ∀ a, ∃ p ∈ X, a ∈ p.boundary := by
    rintro (c | a)
    · obtain ⟨p, hp, ha, -⟩ := exists_component_of_piece_eq hD (B := B) (B' := B₁)
        (rfl : atomPiece hD B B₁ (inl c) = _)
      exact ⟨_, Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ hp)),
        Finset.mem_image.2 ⟨_, ha, rfl⟩⟩
    · obtain ⟨p, hp, ha, -⟩ := exists_component_of_piece_eq hD (B := B₁) (B' := B₂)
        (rfl : atomPiece hD B₁ B₂ a = _)
      exact ⟨_, Multiset.mem_add.2 (.inr (Multiset.mem_map_of_mem _ hp)),
        Finset.mem_image.2 ⟨_, ha, rfl⟩⟩
  have hiff : ∀ Q ∈ amalgamate X, ∀ a ∈ Q.boundary, ∀ a', a' ∈ Q.boundary ↔ L a' = L a := by
    intro Q hQ a ha a'
    refine ⟨fun ha' => label_eq_of_mem_amalgamate L hconst hQ ha' ha, fun e => ?_⟩
    have hgg : g a' = g a := by
      rcases hnorm a with ⟨x, hg, hl⟩ | ⟨k, hg, hl⟩ <;>
        rcases hnorm a' with ⟨x', hg', hl'⟩ | ⟨k', hg', hl'⟩ <;>
        rw [hl, hl'] at e <;> rw [hg, hg']
      · exact hΦ (sweepClass_singleton_eq_iff.1 (inl_injective e))
      · exact absurd e inr_ne_inl
      · exact absurd e inl_ne_inr
      · rw [inr_injective e]
    have hmem : Q ∈ g a' := hgg ▸ Multiset.mem_filter.2 ⟨hQ, ha⟩
    exact (Multiset.mem_filter.1 hmem).2
  have houter : ∀ a, L (Cobordism.outerIncl a) = atomPiece hD B B₂ a := by
    rintro (c | c)
    · exact (congrArg L (Sum.map_inl id inr c)).trans (Sum.elim_inl _ _ _)
    · exact ((congrArg L (Sum.map_inr id inr c)).trans (Sum.elim_inr _ _ _)).trans
        (Sum.elim_inr _ _ _)
  have hexists : ∀ Q ∈ amalgamate X, ∃ a, Cobordism.outerIncl a ∈ Q.boundary := by
    intro Q hQ
    obtain ⟨z, hz⟩ := nonempty_of_mem_amalgamate hne hQ
    rcases hnorm z with ⟨x, -, hl⟩ | ⟨k, -, hl⟩
    · exact ⟨Sum.map id inr (stateAtom hD B x), (hiff Q hQ z hz _).2
        (by rw [houter, atomPiece_stateAtom_source, hl])⟩
    · exact ⟨inl (inr k), (hiff Q hQ z hz _).2 (by rw [houter, hl]; rfl)⟩
  show (amalgamate X).map (ComponentData.comap Cobordism.outerIncl) = _
  refine eq_of_forall_mem (fun a => ?_) (fun a => countP_sweepComponents hD B B₂ a) ?_
    (fun p => nonempty_of_mem_sweepComponents hD) ?_
  · rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter]
    simp only [ComponentData.mem_comap_boundary]
    exact countP_amalgamate (hcover _)
  · intro p hp
    obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.1 hp
    obtain ⟨a, ha⟩ := hexists Q hQ
    exact ⟨a, (ComponentData.mem_comap_boundary _).2 ha⟩
  intro p hp
  obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.1 hp
  obtain ⟨a, ha⟩ := hexists Q hQ
  refine (mem_sweepComponents hD).2 ⟨a, ?_⟩
  have hQeq := eq_sum_filter_meets hne hQ
  ext1
  · ext z
    simp [ComponentData.mem_comap_boundary, hiff Q hQ _ ha, houter]
  · rw [ComponentData.comap_degree, hQeq, Cobordism.degree_sum,
      card_changed_on_piece hD _ ⟨a, rfl⟩, Multiset.filter_add, Multiset.map_add,
      Multiset.sum_add, Multiset.filter_map, Multiset.filter_map, Multiset.map_map,
      Multiset.map_map]
    simp only [Function.comp_def, ComponentData.map_degree]
    have hsel : ∀ {C : Type} [Fintype C] [DecidableEq C]
        (incl : C → S.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ Fin b))) (p : ComponentData C) (c : C),
        c ∈ p.boundary → (∀ c' ∈ p.boundary, L (incl c') = L (incl c)) →
        (ComponentData.Meets (p.map incl) Q ↔ L (incl c) = L (Cobordism.outerIncl a)) := by
      intro C _ _ incl p c hc hl
      rw [ComponentData.meets_iff]
      simp only [ComponentData.map_boundary, Finset.mem_image, exists_exists_and_eq_and,
        hiff Q hQ _ ha]
      exact ⟨fun ⟨c', hc', e⟩ => hl c' hc' ▸ e, fun e => ⟨c, hc, e⟩⟩
    rw [sum_degree_filter_widen hD hJ₁ (atomPiece hD B B₂ a),
      sum_degree_filter_widen hD hJ₂ (atomPiece hD B B₂ a)]
    · rw [← neg_add, neg_inj, ← Nat.cast_add, Nat.cast_inj, ← Finset.card_union_of_disjoint,
        ← Finset.filter_union]
      · congr 2
        ext c
        simp only [Finset.mem_union, Finset.mem_sdiff]
        exact ⟨fun hc => hc.elim (fun hc => ⟨h' hc.1, hc.2⟩) fun hc => ⟨hc.1, fun e => hc.2 (h e)⟩,
          fun hc => (em (c ∈ B₁)).elim (fun e => .inl ⟨e, hc.2⟩) fun e => .inr ⟨hc.1, e⟩⟩
      · exact Finset.disjoint_filter_filter
          (Finset.disjoint_left.2 fun c hc hc' =>
            (Finset.mem_sdiff.1 hc').2 (Finset.mem_sdiff.1 hc).1)
    · intro p hp c hc
      rw [hsel _ p c hc fun c' hc' => by rw [hup, hup, (atomPiece_eq_of_mem hD hp hc).1 hc'],
        hup, houter]
    · intro p hp c hc
      rw [hsel _ p c hc fun c' hc' => by rw [hlow, hlow, (atomPiece_eq_of_mem hD hp hc).1 hc'],
        hlow, houter]
  · rw [ComponentData.comap_dots, hQeq, Cobordism.dots_sum]
    refine Multiset.sum_eq_zero fun n hn => ?_
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hn
    rcases Multiset.mem_add.1 (Multiset.mem_of_mem_filter hp) with hp | hp <;>
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp <;>
      obtain ⟨z, rfl⟩ := (mem_sweepComponents hD).1 hq <;> rfl

end Canon.UnorientedVirtualTangleDiagram
