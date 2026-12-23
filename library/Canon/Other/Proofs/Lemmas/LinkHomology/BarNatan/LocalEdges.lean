import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LocalStates
import Canon.Other.Proofs.LinkHomology.BarNatan.TangleBracket

/-!
# Surfaces between matched states

If two local states match, the surface between two extensions of the one is the surface between
the extensions of the other by the same outer states, beside cylinders on the further circles.
-/

namespace Canon.BarNatan

open ComponentData

variable {A A' N N' : Type*} [Fintype A] [Fintype A'] [DecidableEq A] [DecidableEq A']
    [DecidableEq N]
  [DecidableEq N']

/-- One component on each fibre of a labelling of the atoms, of the degree given to its label and
without dots. -/
def labelComponents (L : A → N) (deg : N → ℤ) : Multiset (ComponentData A) :=
  (Finset.univ.image L).val.map fun P => ⟨({a | L a = P} : Finset A), deg P, 0⟩

omit [DecidableEq A] in
theorem mem_labelComponents {L : A → N} {deg : N → ℤ} {p : ComponentData A} :
    p ∈ labelComponents L deg ↔
      ∃ a, p = ⟨({c | L c = L a} : Finset A), deg (L a), 0⟩ := by
  simp only [labelComponents, Multiset.mem_map, Finset.mem_val, Finset.mem_image, Finset.mem_univ,
    true_and]
  exact ⟨fun ⟨_, ⟨a, rfl⟩, e⟩ => ⟨a, e.symm⟩, fun ⟨a, e⟩ => ⟨_, ⟨a, rfl⟩, e.symm⟩⟩

theorem countP_labelComponents (L : A → N) (deg : N → ℤ) (a : A) :
    (labelComponents L deg).countP (fun p => a ∈ p.boundary) = 1 := by
  rw [labelComponents, Multiset.countP_map, ← Finset.filter_val, ← Finset.card_def,
    Finset.card_eq_one]
  refine ⟨L a, Finset.ext fun P => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun h => h.2.symm, fun h => ⟨⟨a, h.symm⟩, h.symm⟩⟩

omit [DecidableEq A] in
theorem nonempty_of_mem_labelComponents {L : A → N} {deg : N → ℤ} {p : ComponentData A}
    (hp : p ∈ labelComponents L deg) : p.boundary.Nonempty := by
  obtain ⟨a, rfl⟩ := mem_labelComponents.1 hp
  exact ⟨a, by simp⟩

/-- A family that covers every atom once and contains every fibre is the family of fibres. -/
theorem labelComponents_eq {L : A → N} {deg : N → ℤ} {F : Multiset (ComponentData A)}
    (hF : ∀ a, F.countP (fun p => a ∈ p.boundary) = 1) (hne : ∀ p ∈ F, p.boundary.Nonempty)
    (h : ∀ a, (⟨({c | L c = L a} : Finset A), deg (L a), 0⟩ : ComponentData A) ∈ F) :
    labelComponents L deg = F :=
  eq_of_forall_mem (countP_labelComponents L deg) hF
    (fun _ hp => nonempty_of_mem_labelComponents hp) hne fun p hp => by
      obtain ⟨a, rfl⟩ := mem_labelComponents.1 hp
      exact h a

/-- A bijection of atoms that respects two labellings carries fibres to fibres. -/
theorem map_labelComponents {L : A → N} {deg : N → ℤ} {L' : A' → N'} {deg' : N' → ℤ}
    {m : A → A'} (hm : Function.Bijective m) (h : ∀ a c, L a = L c ↔ L' (m a) = L' (m c))
    (hdeg : ∀ a, deg (L a) = deg' (L' (m a))) :
    (labelComponents L deg).map (ComponentData.map m) = labelComponents L' deg' := by
  refine (labelComponents_eq (fun a => ?_) (fun p hp => ?_) fun a => ?_).symm
  · obtain ⟨a, rfl⟩ := hm.2 a
    rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter]
    simpa only [map_boundary, hm.1.mem_finset_image] using countP_labelComponents L deg a
  · obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    exact (nonempty_of_mem_labelComponents hq).image _
  · obtain ⟨a, rfl⟩ := hm.2 a
    refine Multiset.mem_map.2 ⟨_, mem_labelComponents.2 ⟨a, rfl⟩, ComponentData.ext ?_ (hdeg a) rfl⟩
    ext c
    obtain ⟨c, rfl⟩ := hm.2 c
    simp only [map_boundary, hm.1.mem_finset_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact h c a

end Canon.BarNatan

namespace Canon.UnorientedVirtualTangleDiagram

open Sum BarNatan

variable {b : ℕ} {D : UnorientedVirtualTangleDiagram b} {O : Type} [Fintype O] [DecidableEq O]
  {o : O ↪ Fin D.numCrossings} {σ τ : Finset (Fin D.numCrossings)} {B B' : Finset O}

/-- Minus the number of the changed crossings on a piece. -/
def pieceDegree (Δ : Finset (Fin D.numCrossings)) :
    Finset D.Place ⊕ Fin D.numFreeCircles → ℤ :=
  Sum.elim (fun C => -(({c ∈ Δ | inl (c, 0) ∈ C}).card : ℤ)) fun _ => 0

theorem sweepComponents_eq_labelComponents (hD : D.IsPlanar)
    (S S' : Finset (Fin D.numCrossings)) :
    sweepComponents hD S S' =
      labelComponents (atomPiece hD S S') (pieceDegree (S' \ S)) :=
  rfl

theorem joinState_gen (hσ : ∀ i, o i ∉ σ) (hτ : ∀ i, o i ∉ τ) :
    (∀ x y, D.sweepSetoid (D.joinState o σ B) (D.joinState o τ B') x y ↔
        (D.localSetoid o σ ⊔ D.localSetoid o τ) x y ∨
          ∃ u v, (D.localSetoid o σ ⊔ D.localSetoid o τ) x (D.outerPlace o u) ∧
            ((D.localSetoid o σ ⊔ D.localSetoid o τ).comap (D.outerPlace o) ⊔
              (pairSetoid B ⊔ pairSetoid B')) u v ∧
            (D.localSetoid o σ ⊔ D.localSetoid o τ) (D.outerPlace o v) y) ∧
      ∀ u v, D.sweepSetoid (D.joinState o σ B) (D.joinState o τ B') (D.outerPlace o u)
          (D.outerPlace o v) ↔
        ((D.localSetoid o σ ⊔ D.localSetoid o τ).comap (D.outerPlace o) ⊔
          (pairSetoid B ⊔ pairSetoid B')) u v :=
  rel_iff_of_generated _
    (sup_le_sup (localSetoid_le_stateSetoid B) (localSetoid_le_stateSetoid B'))
    (fun _ _ h => (sup_le
      (fun _ _ h => (le_sup_left : D.stateSetoid (D.joinState o σ B) ≤ _)
        (pairSetoid_le_stateSetoid hσ B h))
      (fun _ _ h => (le_sup_right : D.stateSetoid (D.joinState o τ B') ≤ _)
        (pairSetoid_le_stateSetoid hτ B' h)) :
      pairSetoid B ⊔ pairSetoid B' ≤ (D.sweepSetoid (D.joinState o σ B)
        (D.joinState o τ B')).comap (D.outerPlace o)) h)
    fun _ ht hp => sup_le
      (stateSetoid_le_of_generated hσ B (le_sup_left.trans ht)
        fun u v h => hp u v ((le_sup_left : pairSetoid B ≤ _) h))
      (stateSetoid_le_of_generated hτ B' (le_sup_right.trans ht)
        fun u v h => hp u v ((le_sup_right : pairSetoid B' ≤ _) h))

omit [DecidableEq O] in
/-- Two local states with the same circles keep them apart. -/
theorem localSetoid_sup_iff_of_closed (hst : D.localCircleSet o σ = D.localCircleSet o τ)
    {x y : D.Place} (hx : ∀ w, ¬D.localSetoid o σ x (D.outerPlace o w)) :
    (D.localSetoid o σ ⊔ D.localSetoid o τ) x y ↔ D.localSetoid o σ x y := by
  refine ⟨fun h => ?_, fun h => (le_sup_left : D.localSetoid o σ ≤ _) h⟩
  have hK : closureUnder D.edge (D.localPartner o σ) x ∈ D.localCircleSet o τ :=
    hst ▸ mem_localCircleSet.2 ⟨x, rfl, hx⟩
  obtain ⟨z, hz, -⟩ := mem_localCircleSet.1 hK
  have hmem : ∀ u, D.localSetoid o σ x u ↔ D.localSetoid o τ x u := by
    have hzx : D.localSetoid o τ z x := by
      rw [← mem_localClass_iff, ← hz, mem_localClass_iff]
    intro u
    rw [← mem_localClass_iff, hz, mem_localClass_iff]
    exact ⟨fun hu => .trans _ _ _ (.symm _ _ hzx) hu, fun hu => .trans _ _ _ hzx hu⟩
  have hle : D.localSetoid o σ ⊔ D.localSetoid o τ ≤
      Setoid.ker fun u => D.localSetoid o σ x u :=
    sup_le
      (fun u v huv => propext ⟨fun hu => .trans _ _ _ hu huv,
        fun hv => .trans _ _ _ hv (.symm _ _ huv)⟩)
      fun u v huv => propext ⟨fun hu => (hmem v).2 (.trans _ _ _ ((hmem u).1 hu) huv),
        fun hv => (hmem u).2 (.trans _ _ _ ((hmem v).1 hv) (.symm _ _ huv))⟩
  exact (Setoid.ker_def.1 (hle h)).mp (.refl _)

/-- A local circle of both local states is a piece between their extensions. -/
theorem sweepSetoid_iff_of_closed (hσ : ∀ i, o i ∉ σ) (hτ : ∀ i, o i ∉ τ)
    (hst : D.localCircleSet o σ = D.localCircleSet o τ) {x y : D.Place}
    (hx : ∀ w, ¬D.localSetoid o σ x (D.outerPlace o w)) :
    D.sweepSetoid (D.joinState o σ B) (D.joinState o τ B') x y ↔ D.localSetoid o σ x y := by
  rw [(joinState_gen hσ hτ).1 x y, localSetoid_sup_iff_of_closed hst hx]
  exact or_iff_left fun ⟨u, _, hu, _⟩ =>
    hx u ((localSetoid_sup_iff_of_closed hst hx).1 hu)

/-- The piece between two states on which a local circle lies. -/
noncomputable def localPiece (o : O ↪ Fin D.numCrossings) (σ : Finset (Fin D.numCrossings))
    (S S' : Finset (Fin D.numCrossings)) :
    D.LocalCircle o σ → Finset D.Place ⊕ Fin D.numFreeCircles :=
  Sum.map (fun K => D.sweepClass S S' K.1) id

theorem localPiece_inl {S S' : Finset (Fin D.numCrossings)} (hσ : ∀ i, o i ∉ σ)
    (h : S = D.joinState o σ B ∨ S' = D.joinState o σ B)
    (K : {K // K ∈ D.localCircleSet o σ}) :
    ∃ x, K.1 = closureUnder D.edge (D.localPartner o σ) x ∧
      (∀ w, ¬D.localSetoid o σ x (D.outerPlace o w)) ∧
      localPiece o σ S S' (inl K) = inl (D.sweepClass S S' {x}) := by
  obtain ⟨x, hK, hx⟩ := mem_localCircleSet.1 K.2
  refine ⟨x, hK, hx, congrArg inl ?_⟩
  show D.sweepClass S S' K.1 = _
  rw [hK, ← closureUnder_eq_of_closed hσ B hx]
  exact sweepClass_closureUnder (h.imp Eq.symm Eq.symm) x

theorem localPiece_injective (hσ : ∀ i, o i ∉ σ) (hτ : ∀ i, o i ∉ τ)
    (hst : D.localCircleSet o σ = D.localCircleSet o τ) :
    Function.Injective (localPiece o σ (D.joinState o σ B) (D.joinState o τ B')) := by
  rintro (K | k) (K' | k') h
  · obtain ⟨x, hK, hx, e⟩ := localPiece_inl (S := D.joinState o σ B)
      (S' := D.joinState o τ B') hσ (.inl rfl) K
    obtain ⟨x', hK', -, e'⟩ := localPiece_inl (S := D.joinState o σ B)
      (S' := D.joinState o τ B') hσ (.inl rfl) K'
    rw [e, e', inl.injEq, sweepClass_singleton_eq_iff,
      sweepSetoid_iff_of_closed hσ hτ hst hx] at h
    refine congrArg inl (Subtype.ext ?_)
    rw [hK, hK']
    ext z
    simp only [mem_localClass_iff]
    exact ⟨fun hz => .trans _ _ _ (.symm _ _ h) hz, fun hz => .trans _ _ _ h hz⟩
  · exact absurd h inl_ne_inr
  · exact absurd h inr_ne_inl
  · exact congrArg inr (inr_injective h)

theorem localPiece_ne_outer (hσ : ∀ i, o i ∉ σ) (hτ : ∀ i, o i ∉ τ)
    (hst : D.localCircleSet o σ = D.localCircleSet o τ) (z : D.LocalCircle o σ)
    (w : (O × Fin 4) ⊕ Fin b) :
    localPiece o σ (D.joinState o σ B) (D.joinState o τ B') z ≠
      inl (D.sweepClass (D.joinState o σ B) (D.joinState o τ B') {D.outerPlace o w}) := by
  rcases z with K | k
  · obtain ⟨x, -, hx, e⟩ := localPiece_inl (S := D.joinState o σ B)
      (S' := D.joinState o τ B') hσ (.inl rfl) K
    rw [e, Ne, inl.injEq, sweepClass_singleton_eq_iff,
      sweepSetoid_iff_of_closed hσ hτ hst hx]
    exact hx w
  · exact inr_ne_inl

omit [Fintype O] in
theorem joinState_sdiff (hσ : ∀ i, o i ∉ σ) (hτ : ∀ i, o i ∉ τ) :
    D.joinState o τ B' \ D.joinState o σ B = (B' \ B).map o ∪ τ \ σ := by
  ext c
  simp only [joinState, Finset.mem_sdiff, Finset.mem_union, Finset.mem_map, not_or]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩ | hc, hB, hc'⟩
    · exact .inl ⟨i, ⟨hi, fun h => hB ⟨i, h, rfl⟩⟩, rfl⟩
    · exact .inr ⟨hc, hc'⟩
  · rintro (⟨i, ⟨hi, hi'⟩, rfl⟩ | ⟨hc, hc'⟩)
    · exact ⟨.inl ⟨i, hi, rfl⟩, fun ⟨j, hj, e⟩ => hi' (o.injective e ▸ hj), hσ i⟩
    · exact ⟨.inr hc, fun ⟨j, _, e⟩ => hτ j (e ▸ hc), hc'⟩

open scoped Classical in
theorem pieceDegree_outer (hσ : ∀ i, o i ∉ σ) (hτ : ∀ i, o i ∉ τ)
    (x : D.Place) :
    pieceDegree (D.joinState o τ B' \ D.joinState o σ B)
        (inl (D.sweepClass (D.joinState o σ B) (D.joinState o τ B') {x})) =
      -((({i | i ∈ B' \ B ∧ D.sweepSetoid (D.joinState o σ B) (D.joinState o τ B')
        x (inl (o i, 0))} : Finset O)).card +
      (({c | D.sweepSetoid (D.joinState o σ B) (D.joinState o τ B')
        x (inl (c.1, 0))} : Finset {c // c ∈ τ \ σ})).card : ℤ) := by
  rw [pieceDegree, Sum.elim_inl, joinState_sdiff hσ hτ, Finset.filter_union, neg_inj,
    ← Nat.cast_add, Nat.cast_inj, Finset.card_union_of_disjoint, Finset.filter_map,
    Finset.card_map]
  · congr 1
    · congr 1
      ext i
      simp [mem_sweepClass]
    · refine Finset.card_bij' (fun c hc => ⟨c, (Finset.mem_filter.1 hc).1⟩) (fun c _ => c.1)
        ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
      · intro c hc
        simpa [mem_sweepClass] using (Finset.mem_filter.1 hc).2
      · intro c hc
        exact Finset.mem_filter.2 ⟨c.2, by simpa [mem_sweepClass] using hc⟩
  · refine Finset.disjoint_filter_filter (Finset.disjoint_left.2 fun c hc hc' => ?_)
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hc
    exact hτ i (Finset.mem_sdiff.1 hc').1

theorem pieceDegree_local (hσ : ∀ i, o i ∉ σ) (hτ : ∀ i, o i ∉ τ)
    (hst : D.localCircleSet o σ = D.localCircleSet o τ)
    (hc : ∀ c ∈ τ \ σ, ∃ w,
      (D.localSetoid o σ ⊔ D.localSetoid o τ) (inl (c, 0)) (D.outerPlace o w))
    (z : D.LocalCircle o σ) :
    pieceDegree (D.joinState o τ B' \ D.joinState o σ B)
        (localPiece o σ (D.joinState o σ B) (D.joinState o τ B') z) = 0 := by
  rcases z with K | k
  · obtain ⟨x, -, hx, e⟩ := localPiece_inl (S := D.joinState o σ B)
      (S' := D.joinState o τ B') hσ (.inl rfl) K
    rw [e, pieceDegree, Sum.elim_inl, joinState_sdiff hσ hτ, neg_eq_zero, Nat.cast_eq_zero,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c hcm h
    simp only [mem_sweepClass, Finset.mem_singleton, exists_eq_left] at h
    rw [sweepSetoid_iff_of_closed hσ hτ hst hx] at h
    rcases Finset.mem_union.1 hcm with hc' | hc'
    · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hc'
      exact hx (inl (i, 0)) h
    · obtain ⟨w, hw⟩ := hc c hc'
      exact hx w ((localSetoid_sup_iff_of_closed hst hx).1
        (Setoid.trans' _ ((le_sup_left : D.localSetoid o σ ≤ _) h) hw))
  · rfl

/-- Every atom between extensions of two local states is an end or lies on an outer or a local
circle. -/
theorem atom_cases (hD : D.IsPlanar) (hσ : ∀ i, o i ∉ σ) (hτ : ∀ i, o i ∉ τ)
    {R R₁ : Setoid ((O × Fin 4) ⊕ Fin b)} (hR : D.outerRel o σ = R) (hR₁ : D.outerRel o τ = R₁)
    {motive : Atom (stateSmoothing hD (D.joinState o σ B))
      (stateSmoothing hD (D.joinState o τ B')) → Prop}
    (source : ∀ q, motive (inl (D.circleMap o σ hD hσ hR B q)))
    (target : ∀ q, motive (inr (inl (D.circleMap o τ hD hτ hR₁ B' q))))
    (ends : ∀ i, motive (inr (inr i))) : ∀ a, motive a := by
  rintro (c | c | i)
  · obtain ⟨q, rfl⟩ := (circleMap_bijective hD hσ hR B).2 c
    exact source q
  · obtain ⟨q, rfl⟩ := (circleMap_bijective hD hτ hR₁ B').2 c
    exact target q
  · exact ends i

/-- Points of equal finite sets beside further points have the same values. -/
private theorem exists_sumMap_val_eq {α F : Type*} {s t : Finset α} (h : s = t)
    (z₁ : {x // x ∈ t} ⊕ F) :
    ∃ z : {x // x ∈ s} ⊕ F, Sum.map Subtype.val id z = Sum.map Subtype.val id z₁ := by
  subst h
  exact ⟨z₁, rfl⟩

/-- Bijections that agree on values, from equal finite sets beside further points, have images in
equal finite sets. -/
private theorem eq_of_sumMap_val_compat {α β F F' G : Type*} {s t : Finset α} {s' t' : Finset β}
    (e : {x // x ∈ s} ⊕ F ≃ ({y // y ∈ s'} ⊕ F') ⊕ G)
    (e₁ : {x // x ∈ t} ⊕ F ≃ ({y // y ∈ t'} ⊕ F') ⊕ G) (hst : s = t)
    (he : ∀ z z₁, Sum.map Subtype.val id z = Sum.map Subtype.val id z₁ →
      Sum.map (Sum.map Subtype.val id) id (e z) = Sum.map (Sum.map Subtype.val id) id (e₁ z₁)) :
    s' = t' := by
  subst hst
  have key : ∀ z, Sum.map (Sum.map Subtype.val id) id (e z) =
      Sum.map (Sum.map Subtype.val id) id (e₁ z) := fun z => he z z rfl
  ext y
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · have h := key (e.symm (inl (inl ⟨y, hy⟩)))
    rw [e.apply_symm_apply] at h
    rcases h₁ : e₁ (e.symm (inl (inl ⟨y, hy⟩))) with (y₁ | k) | g <;> rw [h₁] at h <;> simp at h
    exact h ▸ y₁.2
  · have h := key (e₁.symm (inl (inl ⟨y, hy⟩)))
    rw [e₁.apply_symm_apply] at h
    rcases h₁ : e (e₁.symm (inl (inl ⟨y, hy⟩))) with (y₁ | k) | g <;> rw [h₁] at h <;> simp at h
    exact h ▸ y₁.2

namespace LocalMatch

variable {D' : UnorientedVirtualTangleDiagram b} {o' : O ↪ Fin D'.numCrossings}
  {σ' τ' : Finset (Fin D'.numCrossings)} {E : Type} [Fintype E] [DecidableEq E]
  (M : LocalMatch D D' o o' σ σ' E) (M₁ : LocalMatch D D' o o' τ τ' E) (hD : D.IsPlanar)
  (hD' : D'.IsPlanar)

/-- Matches of two local states carry the edge between them to the edge between the others: the
joins of the two local states agree from outside, their circles are the same and correspond alike,
and the changed crossings lie on corresponding pieces through outer places. -/
structure IsEdge (M : LocalMatch D D' o o' σ σ' E) (M₁ : LocalMatch D D' o o' τ τ' E) : Prop where
  rel_eq : (D.localSetoid o σ ⊔ D.localSetoid o τ).comap (D.outerPlace o) =
    (D'.localSetoid o' σ' ⊔ D'.localSetoid o' τ').comap (D'.outerPlace o')
  circleSet_eq : D.localCircleSet o σ = D.localCircleSet o τ
  circles_eq : ∀ z z₁, Sum.map Subtype.val id z = Sum.map Subtype.val id z₁ →
    Sum.map (Sum.map Subtype.val id) id (M.circles z) =
      Sum.map (Sum.map Subtype.val id) id (M₁.circles z₁)
  changed : ∃ δ : {c // c ∈ τ \ σ} ≃ {c // c ∈ τ' \ σ'}, ∀ c, ∃ w,
    (D.localSetoid o σ ⊔ D.localSetoid o τ) (inl (c.1, 0)) (D.outerPlace o w) ∧
    (D'.localSetoid o' σ' ⊔ D'.localSetoid o' τ') (inl ((δ c).1, 0)) (D'.outerPlace o' w)

omit [DecidableEq O] [Fintype E] [DecidableEq E] in
/-- Two extensions of one local state are joined by outer edges. -/
theorem isEdge_self : IsEdge M M where
  rel_eq := by simpa only [sup_idem] using M.outerRel_eq
  circleSet_eq := rfl
  circles_eq z z₁ h := by
    rw [Sum.map_injective.2 ⟨Subtype.val_injective, Function.injective_id⟩ h]
  changed := ⟨{
      toFun := fun c => absurd c.2 (by simp)
      invFun := fun c => absurd c.2 (by simp)
      left_inv := fun c => absurd c.2 (by simp)
      right_inv := fun c => absurd c.2 (by simp) }, fun c => absurd c.2 (by simp)⟩

omit [DecidableEq O] [Fintype E] [DecidableEq E] in
theorem IsEdge.circleSet_eq' (h : IsEdge M M₁) :
    D'.localCircleSet o' σ' = D'.localCircleSet o' τ' :=
  eq_of_sumMap_val_compat M.circles M₁.circles h.circleSet_eq h.circles_eq

/-- The pieces between two states and cylinders on the further circles. -/
noncomputable def targetLabel (S T : Finset (Fin D'.numCrossings)) :
    Atom ((stateSmoothing hD' S).addCircles E) ((stateSmoothing hD' T).addCircles E) →
      (Finset D'.Place ⊕ Fin D'.numFreeCircles) ⊕ E :=
  Sum.elim (Sum.map (fun c => atomPiece hD' S T (inl c)) id)
    (Sum.elim (Sum.map (fun c => atomPiece hD' S T (inr (inl c))) id)
      fun i => inl (atomPiece hD' S T (inr (inr i))))

omit [Fintype O] [DecidableEq O] in
/-- A surface between states beside cylinders, as fibres of a labelling. -/
theorem map_sweepComponents_add (S T : Finset (Fin D'.numCrossings)) :
    (sweepComponents hD' S T).map
        (ComponentData.map (atomMap
          (S := (stateSmoothing hD' S).addCircles E)
          (T := (stateSmoothing hD' T).addCircles E) inl inl id)) +
      (Cobordism.idComponents (Smoothing.ofCircles E)).map
        (ComponentData.map (atomMap inr inr Fin.elim0)) =
      labelComponents (targetLabel (E := E) hD' S T)
        (Sum.elim (pieceDegree (T \ S)) fun _ => 0) := by
  classical
  set L := targetLabel (E := E) hD' S T with hL
  set P := atomPiece hD' S T with hP
  set i₁ : Atom (stateSmoothing hD' S)
      (stateSmoothing hD' T) →
      Atom ((stateSmoothing hD' S).addCircles E)
        ((stateSmoothing hD' T).addCircles E) := atomMap inl inl id
  have hi₁ : Function.Injective i₁ :=
    inl_injective.sumMap (inl_injective.sumMap Function.injective_id)
  have hL₁ : ∀ a, L (i₁ a) = inl (P a) := by
    rintro (c | c | i) <;> rfl
  have hcases : ∀ c, (∃ a, c = i₁ a) ∨ ∃ e, c = inl (inr e) ∨ c = inr (inl (inr e)) := by
    rintro ((c | e) | (c | e) | i)
    exacts [.inl ⟨inl c, rfl⟩, .inr ⟨e, .inl rfl⟩, .inl ⟨inr (inl c), rfl⟩,
      .inr ⟨e, .inr rfl⟩, .inl ⟨inr (inr i), rfl⟩]
  have hidE : Cobordism.idComponents (Smoothing.ofCircles E) =
      (Finset.univ : Finset E).val.map (Cobordism.cylinder (S := Smoothing.ofCircles E)) := by
    simp [Cobordism.idComponents]
  refine (labelComponents_eq (fun a => ?_) (fun p hp => ?_) fun a => ?_).symm
  · rw [Multiset.countP_add]
    have h₂ := fun x => Cobordism.countP_map_atomMap
      (S := (stateSmoothing hD' S).addCircles E)
      (T := (stateSmoothing hD' T).addCircles E)
      (γ := Fin.elim0) inr_injective inr_injective (by exact fun x => x.elim0)
      (Cobordism.id (Smoothing.ofCircles E)) x
    rcases hcases a with ⟨x, rfl⟩ | ⟨e, he⟩
    · rw [Cobordism.countP_map_atomMap_eq_zero (Cobordism.idComponents (Smoothing.ofCircles E))]
      · rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter, add_zero]
        simpa only [ComponentData.map_boundary, hi₁.mem_finset_image] using
          countP_sweepComponents hD' _ _ x
      · rintro (y | y | y) <;> first | exact y.elim0 |
          (rcases x with x | x | x <;> simp [atomMap, i₁])
    · rw [Cobordism.countP_map_atomMap_eq_zero (sweepComponents hD' _ _), zero_add]
      · rcases he with rfl | rfl
        exacts [h₂ (inl e), h₂ (inr (inl e))]
      · intro y
        rcases he with rfl | rfl <;> rcases y with y | y | y <;> simp [atomMap, i₁]
  · rcases Multiset.mem_add.1 hp with hp | hp <;> obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    · exact (nonempty_of_mem_sweepComponents hD' hq).image _
    · rw [hidE] at hq
      obtain ⟨e, -, rfl⟩ := Multiset.mem_map.1 hq
      exact Finset.Nonempty.image ⟨inl e, Finset.mem_insert_self _ _⟩ _
  · rw [Multiset.mem_add]
    rcases hcases a with ⟨x, rfl⟩ | ⟨e, he⟩
    · refine .inl (Multiset.mem_map.2 ⟨_, (mem_sweepComponents hD').2 ⟨x, rfl⟩, ?_⟩)
      refine ComponentData.ext ?_ (by rw [hL₁]; rfl) rfl
      ext c
      simp only [ComponentData.map_boundary, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, hL₁]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact (hL₁ y).trans (congrArg inl hy)
      · intro hc
        rcases hcases c with ⟨y, rfl⟩ | ⟨e, he⟩
        · exact ⟨y, inl_injective ((hL₁ y).symm.trans hc), rfl⟩
        · rcases he with rfl | rfl <;> simp [hL, targetLabel] at hc
    · have ha : L a = inr e := by rcases he with rfl | rfl <;> rfl
      refine .inr (Multiset.mem_map.2 ⟨Cobordism.cylinder (S := Smoothing.ofCircles E) e, ?_, ?_⟩)
      · rw [hidE]
        exact Multiset.mem_map_of_mem _ (Finset.mem_univ e)
      · refine ComponentData.ext ?_ (by rw [ha]; rfl) rfl
        ext c
        simp only [ComponentData.map_boundary, Cobordism.cylinder, Finset.image_insert,
          Finset.image_singleton, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
          Finset.mem_univ, true_and, ha, atomMap, Sum.map_inl, Sum.map_inr]
        rcases c with (c | c) | (c | c) | i <;> simp [hL, targetLabel, eq_comm]

/-- The surface between extensions of matched local states. -/
theorem IsEdge.map_sweepComponents (h : IsEdge M M₁) (B B' : Finset O) :
    (sweepComponents hD (D.joinState o σ B) (D.joinState o τ B')).map
        (ComponentData.map (atomMap
          (S := (stateSmoothing hD' (D'.joinState o' σ' B)).addCircles E)
          (T := (stateSmoothing hD' (D'.joinState o' τ' B')).addCircles E)
          (M.circleEquiv hD hD' B) (M₁.circleEquiv hD hD' B') id)) =
      (sweepComponents hD' (D'.joinState o' σ' B) (D'.joinState o' τ' B')).map
          (ComponentData.map (atomMap inl inl id)) +
        (Cobordism.idComponents (Smoothing.ofCircles E)).map
          (ComponentData.map (atomMap inr inr Fin.elim0)) := by
  classical
  rw [map_sweepComponents_add, sweepComponents_eq_labelComponents hD]
  set S := D.joinState o σ B
  set T := D.joinState o τ B'
  set S' := D'.joinState o' σ' B
  set T' := D'.joinState o' τ' B'
  obtain ⟨δ, hδ⟩ := h.changed
  have hst := h.circleSet_eq
  have hst' := h.circleSet_eq'
  let m : Atom (stateSmoothing hD S) (stateSmoothing hD T) →
      Atom ((stateSmoothing hD' S').addCircles E) ((stateSmoothing hD' T').addCircles E) :=
    atomMap (M.circleEquiv hD hD' B) (M₁.circleEquiv hD hD' B') id
  let key : ((O × Fin 4) ⊕ Fin b) ⊕ D.LocalCircle o σ →
      Finset D.Place ⊕ Fin D.numFreeCircles :=
    Sum.elim (fun w => inl (D.sweepClass S T {D.outerPlace o w})) (localPiece o σ S T)
  let key' : ((O × Fin 4) ⊕ Fin b) ⊕ D.LocalCircle o σ →
      (Finset D'.Place ⊕ Fin D'.numFreeCircles) ⊕ E :=
    Sum.elim (fun w => inl (inl (D'.sweepClass S' T' {D'.outerPlace o' w})))
      fun z => Sum.map (localPiece o' σ' S' T') id (M.circles z)
  have hatom : ∀ a, ∃ κ, atomPiece hD S T a = key κ ∧ targetLabel hD' S' T' (m a) = key' κ := by
    refine atom_cases hD M.outer M₁.outer M.outerRel_eq M₁.outerRel_eq ?_ ?_
      fun i => ⟨inl (inr i), rfl, rfl⟩
    · rintro (⟨q, hq⟩ | z)
      · induction q using Quotient.inductionOn with | _ w => ?_
        refine ⟨inl w, congrArg inl (sweepClass_closureUnder (.inl rfl) _), ?_⟩
        simp only [m, atomMap, Sum.map_inl, M.circleEquiv_outer]
        exact congrArg (inl ∘ inl) (sweepClass_closureUnder (.inl rfl) _)
      · refine ⟨inr z, by rcases z with K | k <;> rfl, ?_⟩
        simp only [m, atomMap, Sum.map_inl, M.circleEquiv_local, key', Sum.elim_inr]
        rcases M.circles z with (K | k) | e <;> rfl
    · rintro (⟨q, hq⟩ | z₁)
      · induction q using Quotient.inductionOn with | _ w => ?_
        refine ⟨inl w, congrArg inl (sweepClass_closureUnder (.inr rfl) _), ?_⟩
        simp only [m, atomMap, Sum.map_inl, Sum.map_inr, M₁.circleEquiv_outer]
        exact congrArg (inl ∘ inl) (sweepClass_closureUnder (.inr rfl) _)
      · obtain ⟨z, hz⟩ : ∃ z : D.LocalCircle o σ,
            Sum.map Subtype.val id z = Sum.map Subtype.val id z₁ :=
          exists_sumMap_val_eq hst z₁
        refine ⟨inr z, ?_, ?_⟩
        · show _ = Sum.map (fun K => D.sweepClass S T K.1) id z
          have e : Sum.map (fun K => D.sweepClass S T K) id (Sum.map Subtype.val id z) =
              Sum.map (fun K => D.sweepClass S T K) id (Sum.map Subtype.val id z₁) := by rw [hz]
          rcases z with K | k <;> rcases z₁ with K₁ | k₁ <;> exact e.symm
        · simp only [m, atomMap, Sum.map_inl, Sum.map_inr, M₁.circleEquiv_local, key',
            Sum.elim_inr]
          have e := h.circles_eq z z₁ hz
          rcases hz₁ : M₁.circles z₁ with (K | k) | e₁ <;>
            rcases hz₀ : M.circles z with (K₀ | k₀) | e₀ <;> rw [hz₁, hz₀] at e <;>
            simp at e <;>
            first
              | (subst e; rfl)
              | exact congrArg (fun C => inl (inl (D'.sweepClass S' T' C))) e.symm
  have hJ : ∀ u v : (O × Fin 4) ⊕ Fin b,
      D.sweepSetoid S T (D.outerPlace o u) (D.outerPlace o v) ↔
        D'.sweepSetoid S' T' (D'.outerPlace o' u) (D'.outerPlace o' v) := by
    intro u v
    rw [(joinState_gen M.outer M₁.outer).2 u v, (joinState_gen M.outer' M₁.outer').2 u v,
      h.rel_eq]
  have hiff : ∀ κ κ', key κ = key κ' ↔ key' κ = key' κ' := by
    have hne : ∀ z w, key' (inr z) ≠ key' (inl w) := by
      intro z w he
      simp only [key', Sum.elim_inr, Sum.elim_inl] at he
      rcases hz : M.circles z with z' | e <;> rw [hz] at he
      · exact localPiece_ne_outer M.outer' M₁.outer' hst' z' w (inl_injective he)
      · exact inr_ne_inl he
    rintro (w | z) (v | z')
    · simp only [key, key', Sum.elim_inl, inl.injEq, sweepClass_singleton_eq_iff, hJ]
    · exact ⟨fun he => absurd he.symm (localPiece_ne_outer M.outer M₁.outer hst z' w),
        fun he => absurd he.symm (hne z' w)⟩
    · exact ⟨fun he => absurd he (localPiece_ne_outer M.outer M₁.outer hst z v),
        fun he => absurd he (hne z v)⟩
    · exact ⟨fun he => by rw [localPiece_injective M.outer M₁.outer hst he],
        fun he => by rw [M.circles.injective (Sum.map_injective.2
          ⟨localPiece_injective M.outer' M₁.outer' hst', Function.injective_id⟩ he)]⟩
  refine map_labelComponents (m := m) ((M.circleEquiv hD hD' B).sumCongr
    ((M₁.circleEquiv hD hD' B').sumCongr (Equiv.refl _))).bijective (fun a c => ?_) fun a => ?_
  · obtain ⟨κ, h₁, h₂⟩ := hatom a
    obtain ⟨κ', h₃, h₄⟩ := hatom c
    rw [h₁, h₂, h₃, h₄, hiff]
  · obtain ⟨κ, h₁, h₂⟩ := hatom a
    rw [h₁, h₂]
    rcases κ with w | z
    · simp only [key, key', Sum.elim_inl]
      rw [pieceDegree_outer M.outer M₁.outer, pieceDegree_outer M.outer' M₁.outer', neg_inj,
        ← Nat.cast_add, ← Nat.cast_add, Nat.cast_inj]
      congr 1
      · congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_congr_right_iff]
        intro _
        exact hJ w (inl (i, 0))
      · refine Finset.card_equiv δ fun c => ?_
        obtain ⟨v, hv, hv'⟩ := hδ c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hcv := ((joinState_gen (B := B) (B' := B') M.outer M₁.outer).1 _ _).2 (.inl hv)
        have hcv' := ((joinState_gen (B := B) (B' := B') M.outer' M₁.outer').1 _ _).2 (.inl hv')
        exact ⟨fun hw => Setoid.trans' _ ((hJ w v).1 (Setoid.trans' _ hw hcv))
            (Setoid.symm' _ hcv'),
          fun hw => Setoid.trans' _ ((hJ w v).2 (Setoid.trans' _ hw hcv'))
            (Setoid.symm' _ hcv)⟩
    · show pieceDegree (T \ S) (localPiece o σ S T z) =
        Sum.elim _ _ (Sum.map (localPiece o' σ' S' T') id (M.circles z))
      rw [pieceDegree_local M.outer M₁.outer hst fun c hc =>
        let ⟨w, hw, _⟩ := hδ ⟨c, hc⟩; ⟨w, hw⟩]
      rcases M.circles z with z' | e
      · refine (pieceDegree_local M.outer' M₁.outer' hst' (fun c hc => ?_) z').symm
        obtain ⟨w, -, hw⟩ := hδ (δ.symm ⟨c, hc⟩)
        rw [δ.apply_symm_apply] at hw
        exact ⟨w, hw⟩
      · rfl

/-- An edge between extensions of matched local states. -/
theorem IsEdge.relabel_comp_stateSaddle (h : IsEdge M M₁) {B B' : Finset O}
    (hB : D.joinState o σ B ⋖ D.joinState o τ B')
    (hB' : D'.joinState o' σ' B ⋖ D'.joinState o' τ' B') :
    (M.relabel hD hD' B).comp ((stateSaddle hD' hB').addCircles E) =
      (stateSaddle hD hB).comp (M₁.relabel hD hD' B') :=
  Cobordism.relabel_comp_eq
    (S' := (stateSmoothing hD' (D'.joinState o' σ' B)).addCircles E)
    (T' := (stateSmoothing hD' (D'.joinState o' τ' B')).addCircles E)
    (M.circleEquiv hD hD' B) (M.matching_eq hD hD' B)
    (M₁.circleEquiv hD hD' B') (M₁.matching_eq hD hD' B') (stateSaddle hD hB)
    ((stateSaddle hD' hB').addCircles E) (h.map_sweepComponents M M₁ hD hD' B B').symm

/-- An outer edge between extensions of matched local states. -/
theorem relabel_comp_stateSaddle {B B' : Finset O}
    (hB : D.joinState o σ B ⋖ D.joinState o σ B')
    (hB' : D'.joinState o' σ' B ⋖ D'.joinState o' σ' B') :
    (M.relabel hD hD' B).comp ((stateSaddle hD' hB').addCircles E) =
      (stateSaddle hD hB).comp (M.relabel hD hD' B') :=
  (isEdge_self M).relabel_comp_stateSaddle M M hD hD' hB hB'

end LocalMatch

end Canon.UnorientedVirtualTangleDiagram
