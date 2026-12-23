import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LocalEdges

/-!
# Matches of local states given by maps of places

Two maps of places between two codes that leave the outer places where they are, send paths of one
local state to paths of the other and are inverse to each other up to these paths make the states
match. An edge between two such matches is carried to an edge if the maps of the two matches agree
in the joins of the paths, whatever circles close up beside the changed crossing.
-/

namespace Canon.UnorientedVirtualTangleDiagram

open Sum BarNatan

variable {b : ℕ} {O : Type} [Fintype O] {D D' D'' : UnorientedVirtualTangleDiagram b}
  {o : O ↪ Fin D.numCrossings} {o' : O ↪ Fin D'.numCrossings} {o'' : O ↪ Fin D''.numCrossings}
  {σ τ : Finset (Fin D.numCrossings)} {σ' τ' : Finset (Fin D'.numCrossings)}
  {σ'' : Finset (Fin D''.numCrossings)}

/-- A map of places that fixes the outer places and sends the paths of a local state into paths. -/
structure PlaceMap (o : O ↪ Fin D.numCrossings) (o' : O ↪ Fin D'.numCrossings)
    (σ : Finset (Fin D.numCrossings)) (σ' : Finset (Fin D'.numCrossings))
    (f : D.Place → D'.Place) : Prop where
  map_outer : ∀ w, f (D.outerPlace o w) = D'.outerPlace o' w
  map_edge : ∀ x, D'.localSetoid o' σ' (f x) (f (D.edge x))
  map_partner : ∀ x, D'.localSetoid o' σ' (f x) (f (D.localPartner o σ x))

/-- Maps of places in both directions, inverse to each other up to the paths of the local
states. -/
structure PlaceEquiv (o : O ↪ Fin D.numCrossings) (o' : O ↪ Fin D'.numCrossings)
    (σ : Finset (Fin D.numCrossings)) (σ' : Finset (Fin D'.numCrossings))
    (f : D.Place → D'.Place) (g : D'.Place → D.Place) : Prop where
  outer : ∀ i, o i ∉ σ
  outer' : ∀ i, o' i ∉ σ'
  numFreeCircles_eq : D.numFreeCircles = D'.numFreeCircles
  map : PlaceMap o o' σ σ' f
  inv : PlaceMap o' o σ' σ g
  left_inv : ∀ x, D.localSetoid o σ x (g (f x))
  right_inv : ∀ x, D'.localSetoid o' σ' x (f (g x))

variable {f f₁ : D.Place → D'.Place} {g g₁ : D'.Place → D.Place}

theorem PlaceEquiv.symm (h : PlaceEquiv o o' σ σ' f g) : PlaceEquiv o' o σ' σ g f :=
  ⟨h.outer', h.outer, h.numFreeCircles_eq.symm, h.inv, h.map, h.right_inv, h.left_inv⟩

theorem PlaceMap.localSetoid (h : PlaceMap o o' σ σ' f) {x y : D.Place}
    (hxy : D.localSetoid o σ x y) : D'.localSetoid o' σ' (f x) (f y) :=
  (Setoid.eqvGen_le (s := (D'.localSetoid o' σ').comap f) fun a _ hac =>
    hac.elim (fun e => e ▸ h.map_edge a) fun e => e ▸ h.map_partner a :
      D.localSetoid o σ ≤ (D'.localSetoid o' σ').comap f) hxy

variable [DecidableEq O]

theorem PlaceMap.stateSetoid (h : PlaceMap o o' σ σ' f) (hσ : ∀ i, o i ∉ σ)
    (hσ' : ∀ i, o' i ∉ σ') (B : Finset O) {x y : D.Place}
    (hxy : D.stateSetoid (D.joinState o σ B) x y) :
    D'.stateSetoid (D'.joinState o' σ' B) (f x) (f y) :=
  (stateSetoid_le_of_generated hσ B
    (t := (D'.stateSetoid (D'.joinState o' σ' B)).comap f)
    (fun _ _ e => localSetoid_le_stateSetoid B (h.localSetoid e))
    fun u v e => by
      show D'.stateSetoid _ (f _) (f _)
      rw [h.map_outer, h.map_outer]
      exact pairSetoid_le_stateSetoid hσ' B e :
    D.stateSetoid (D.joinState o σ B) ≤ (D'.stateSetoid (D'.joinState o' σ' B)).comap f) hxy

namespace PlaceEquiv

variable (h : PlaceEquiv o o' σ σ' f g)

include h

omit [DecidableEq O] in
theorem localSetoid_iff {x y : D.Place} :
    D'.localSetoid o' σ' (f x) (f y) ↔ D.localSetoid o σ x y :=
  ⟨fun e => .trans _ _ _ (h.left_inv x)
    (.trans _ _ _ (h.inv.localSetoid e) (.symm _ _ (h.left_inv y))), h.map.localSetoid⟩

omit [DecidableEq O] in
theorem closed {x : D.Place} (hx : ∀ w, ¬D.localSetoid o σ x (D.outerPlace o w))
    (w : (O × Fin 4) ⊕ Fin b) : ¬D'.localSetoid o' σ' (f x) (D'.outerPlace o' w) := by
  rw [← h.map.map_outer, h.localSetoid_iff]
  exact hx w

/-- A circle of the one local state goes to that of the image of one of its places. -/
noncomputable def circleSetMap (K : {K // K ∈ D.localCircleSet o σ}) :
    {K // K ∈ D'.localCircleSet o' σ'} :=
  ⟨closureUnder D'.edge (D'.localPartner o' σ') (f (mem_localCircleSet.1 K.2).choose),
    mem_localCircleSet.2 ⟨_, rfl, h.closed (mem_localCircleSet.1 K.2).choose_spec.2⟩⟩

omit [DecidableEq O] in
theorem circleSetMap_eq {K : {K // K ∈ D.localCircleSet o σ}} {x : D.Place} (hx : x ∈ K.1) :
    (h.circleSetMap K).1 = closureUnder D'.edge (D'.localPartner o' σ') (f x) := by
  have hK := (mem_localCircleSet.1 K.2).choose_spec.1
  rw [hK, mem_localClass_iff] at hx
  ext z
  simp only [circleSetMap, mem_localClass_iff]
  exact ⟨fun e => .trans _ _ _ (.symm _ _ (h.map.localSetoid hx)) e,
    fun e => .trans _ _ _ (h.map.localSetoid hx) e⟩

omit [DecidableEq O] in
theorem circleSetMap_symm (K : {K // K ∈ D.localCircleSet o σ}) :
    h.symm.circleSetMap (h.circleSetMap K) = K := by
  obtain ⟨x, hK, -⟩ := mem_localCircleSet.1 K.2
  have hx : x ∈ K.1 := hK ▸ (D.mem_localClass_iff o σ).2 (.refl _)
  have hfx : f x ∈ (h.circleSetMap K).1 :=
    h.circleSetMap_eq hx ▸ (D'.mem_localClass_iff o' σ').2 (.refl _)
  refine Subtype.ext ((h.symm.circleSetMap_eq hfx).trans ?_)
  rw [hK]
  ext z
  simp only [mem_localClass_iff]
  exact ⟨fun e => .trans _ _ _ (h.left_inv x) e,
    fun e => .trans _ _ _ (.symm _ _ (h.left_inv x)) e⟩

/-- Maps of places that are inverse up to paths make a match. -/
noncomputable def localMatch : LocalMatch D D' o o' σ σ' Empty where
  outer := h.outer
  outer' := h.outer'
  outerRel_eq := Setoid.ext fun u v => by
    show D.localSetoid o σ _ _ ↔ D'.localSetoid o' σ' (D'.outerPlace o' u) (D'.outerPlace o' v)
    rw [← h.map.map_outer, ← h.map.map_outer, h.localSetoid_iff]
  circles :=
    (Equiv.sumCongr
      { toFun := h.circleSetMap
        invFun := h.symm.circleSetMap
        left_inv := h.circleSetMap_symm
        right_inv := h.symm.circleSetMap_symm }
      (finCongr h.numFreeCircles_eq)).trans (Equiv.sumEmpty _ Empty).symm

variable (hD : D.IsPlanar) (hD' : D'.IsPlanar) (B : Finset O)

/-- The correspondence of circles is read off at any place. -/
theorem circleEquiv_inl {x : D.Place} {K : {K // K ∈ D.circleSet (D.joinState o σ B)}}
    (hK : K.1 = closureUnder D.edge (D.smoothPartner (D.joinState o σ B)) x) :
    ∃ K', h.localMatch.circleEquiv hD hD' B (inl K) = inl (inl K') ∧
      K'.1 = closureUnder D'.edge (D'.smoothPartner (D'.joinState o' σ' B)) (f x) := by
  obtain ⟨z, hz, hzi⟩ := mem_circleSet_iff.1 K.2
  have hxz : D.stateSetoid (D.joinState o σ B) z x := by
    rw [← mem_stateClass_iff, ← hz, hK, mem_stateClass_iff]
  by_cases hw : ∃ w, D.localSetoid o σ x (D.outerPlace o w)
  · obtain ⟨w, hw⟩ := hw
    have hxw := localSetoid_le_stateSetoid B hw
    have hq : ∀ i, (Quotient.mk (D'.outerRel o' σ' ⊔ pairSetoid B) w) ≠ Quotient.mk _ (inr i) :=
      fun i e => hzi i (.trans _ _ _ hxz (.trans _ _ _ hxw ((stateSetoid_outerPlace_iff h.outer B
        (v := inr i)).2 (by rw [h.localMatch.outerRel_eq]; exact Quotient.exact e))))
    have hsrc : (inl K : (stateSmoothing hD (D.joinState o σ B)).Circle) =
        D.circleMap o σ hD h.outer h.localMatch.outerRel_eq B (inl ⟨_, hq⟩) :=
      congrArg inl (Subtype.ext (hK.trans (closure_eq_of_stateSetoid hxw)))
    rw [hsrc, h.localMatch.circleEquiv_outer]
    refine ⟨_, rfl, ?_⟩
    show closureUnder D'.edge _ (D'.outerPlace o' w) = _
    refine (closure_eq_of_stateSetoid ?_).symm
    rw [← h.map.map_outer]
    exact h.map.stateSetoid h.outer h.outer' B hxw
  · have hx := not_exists.1 hw
    let L : {K // K ∈ D.localCircleSet o σ} :=
      ⟨closureUnder D.edge (D.localPartner o σ) x, mem_localCircleSet.2 ⟨x, rfl, hx⟩⟩
    have hsrc : (inl K : (stateSmoothing hD (D.joinState o σ B)).Circle) =
        D.circleMap o σ hD h.outer h.localMatch.outerRel_eq B (inr (inl L)) :=
      congrArg inl (Subtype.ext (hK.trans (closureUnder_eq_of_closed h.outer B hx)))
    rw [hsrc, h.localMatch.circleEquiv_local]
    refine ⟨_, rfl, ?_⟩
    show (h.circleSetMap L).1 = _
    rw [h.circleSetMap_eq ((D.mem_localClass_iff o σ).2 (.refl _)),
      closureUnder_eq_of_closed h.outer' B (h.closed hx)]

theorem circleEquiv_inr (k : Fin D.numFreeCircles) :
    h.localMatch.circleEquiv hD hD' B (inr k) = inl (inr (finCongr h.numFreeCircles_eq k)) := by
  rw [show (inr k : (stateSmoothing hD (D.joinState o σ B)).Circle) =
      D.circleMap o σ hD h.outer h.localMatch.outerRel_eq B (inr (inr k)) from rfl,
    h.localMatch.circleEquiv_local]
  rfl

end PlaceEquiv

section Edge

variable (h : PlaceEquiv o o' σ σ' f g) (h₁ : PlaceEquiv o o' τ τ' f₁ g₁)
  (hf : ∀ x, (D'.localSetoid o' σ' ⊔ D'.localSetoid o' τ') (f x) (f₁ x))
  (hg : ∀ x, (D.localSetoid o σ ⊔ D.localSetoid o τ) (g x) (g₁ x))

include h h₁

theorem PlaceEquiv.sweepSetoid_le
    (hf : ∀ x, (D'.localSetoid o' σ' ⊔ D'.localSetoid o' τ') (f x) (f₁ x)) (B B' : Finset O) :
    D.sweepSetoid (D.joinState o σ B) (D.joinState o τ B') ≤
      (D'.sweepSetoid (D'.joinState o' σ' B) (D'.joinState o' τ' B')).comap f := by
  have key : ∀ x, D'.sweepSetoid (D'.joinState o' σ' B) (D'.joinState o' τ' B') (f x) (f₁ x) :=
    fun x => sup_le_sup (localSetoid_le_stateSetoid B) (localSetoid_le_stateSetoid B') (hf x)
  refine sup_le (fun x y e => ?_) fun x y e => ?_
  · exact (le_sup_left : D'.stateSetoid _ ≤ _) (h.map.stateSetoid h.outer h.outer' B e)
  · show D'.sweepSetoid _ _ (f x) (f y)
    exact Setoid.trans' _ (key x) (Setoid.trans' _
      ((le_sup_right : D'.stateSetoid _ ≤ _) (h₁.map.stateSetoid h₁.outer h₁.outer' B' e))
      (Setoid.symm' _ (key y)))

include hf hg

theorem PlaceEquiv.sweepSetoid_iff (B B' : Finset O) {x y : D.Place} :
    D'.sweepSetoid (D'.joinState o' σ' B) (D'.joinState o' τ' B') (f x) (f y) ↔
      D.sweepSetoid (D.joinState o σ B) (D.joinState o τ B') x y := by
  refine ⟨fun e => ?_, fun e => h.sweepSetoid_le h₁ hf B B' e⟩
  have key : ∀ z, D.sweepSetoid (D.joinState o σ B) (D.joinState o τ B') z (g (f z)) := fun z =>
    (le_sup_left : D.stateSetoid _ ≤ _) (localSetoid_le_stateSetoid B (h.left_inv z))
  exact Setoid.trans' _ (key x) (Setoid.trans' _
    (h.symm.sweepSetoid_le h₁.symm hg B B' e) (Setoid.symm' _ (key y)))

variable (hc : ∃ δ : {c // c ∈ τ \ σ} ≃ {c // c ∈ τ' \ σ'}, ∀ c,
  (D'.localSetoid o' σ' ⊔ D'.localSetoid o' τ') (f (inl (c.1, 0))) (inl ((δ c).1, 0)))

include hc

/-- The surface between extensions of states matched by maps of places. -/
theorem PlaceEquiv.map_sweepComponents (hD : D.IsPlanar) (hD' : D'.IsPlanar) (B B' : Finset O) :
    (sweepComponents hD (D.joinState o σ B) (D.joinState o τ B')).map
        (ComponentData.map (atomMap
          (S := (stateSmoothing hD' (D'.joinState o' σ' B)).addCircles Empty)
          (T := (stateSmoothing hD' (D'.joinState o' τ' B')).addCircles Empty)
          (h.localMatch.circleEquiv hD hD' B) (h₁.localMatch.circleEquiv hD hD' B') id)) =
      (sweepComponents hD' (D'.joinState o' σ' B) (D'.joinState o' τ' B')).map
          (ComponentData.map (atomMap inl inl id)) +
        (Cobordism.idComponents (Smoothing.ofCircles Empty)).map
          (ComponentData.map (atomMap inr inr Fin.elim0)) := by
  classical
  rw [LocalMatch.map_sweepComponents_add, sweepComponents_eq_labelComponents hD]
  set S := D.joinState o σ B
  set T := D.joinState o τ B'
  set S' := D'.joinState o' σ' B
  set T' := D'.joinState o' τ' B'
  obtain ⟨δ, hδ⟩ := hc
  let m : Atom (stateSmoothing hD S) (stateSmoothing hD T) →
      Atom ((stateSmoothing hD' S').addCircles Empty) ((stateSmoothing hD' T').addCircles Empty) :=
    atomMap (h.localMatch.circleEquiv hD hD' B) (h₁.localMatch.circleEquiv hD hD' B') id
  let key : D.Place ⊕ Fin D.numFreeCircles → Finset D.Place ⊕ Fin D.numFreeCircles :=
    Sum.map (fun x => D.sweepClass S T {x}) id
  let key' : D.Place ⊕ Fin D.numFreeCircles →
      (Finset D'.Place ⊕ Fin D'.numFreeCircles) ⊕ Empty :=
    fun z => inl (Sum.map (fun x => D'.sweepClass S' T' {f x}) (finCongr h.numFreeCircles_eq) z)
  have hagree : ∀ x, D'.sweepSetoid S' T' (f₁ x) (f x) := fun x => Setoid.symm' _
    (sup_le_sup (localSetoid_le_stateSetoid B) (localSetoid_le_stateSetoid B') (hf x))
  have hatom : ∀ a, ∃ κ, atomPiece hD S T a = key κ ∧
      LocalMatch.targetLabel hD' S' T' (m a) = key' κ := by
    rintro ((K | k) | (K | k) | i)
    · obtain ⟨x, hK, -⟩ := mem_circleSet_iff.1 K.2
      obtain ⟨K', e, hK'⟩ := h.circleEquiv_inl hD hD' B hK
      refine ⟨inl x, ?_, ?_⟩
      · show inl (D.sweepClass S T K.1) = _
        rw [hK, sweepClass_closureUnder (.inl rfl)]
        rfl
      · show LocalMatch.targetLabel hD' S' T' (inl (h.localMatch.circleEquiv hD hD' B (inl K))) = _
        rw [e]
        show inl (inl (D'.sweepClass S' T' K'.1)) = _
        rw [hK', sweepClass_closureUnder (.inl rfl)]
        rfl
    · refine ⟨inr k, rfl, ?_⟩
      show LocalMatch.targetLabel hD' S' T' (inl (h.localMatch.circleEquiv hD hD' B (inr k))) = _
      rw [h.circleEquiv_inr hD hD' B]
      rfl
    · obtain ⟨x, hK, -⟩ := mem_circleSet_iff.1 K.2
      obtain ⟨K', e, hK'⟩ := h₁.circleEquiv_inl hD hD' B' hK
      refine ⟨inl x, ?_, ?_⟩
      · show inl (D.sweepClass S T K.1) = _
        rw [hK, sweepClass_closureUnder (.inr rfl)]
        rfl
      · show LocalMatch.targetLabel hD' S' T'
          (inr (inl (h₁.localMatch.circleEquiv hD hD' B' (inl K)))) = _
        rw [e]
        show inl (inl (D'.sweepClass S' T' K'.1)) = inl (inl (D'.sweepClass S' T' {f x}))
        rw [hK', sweepClass_closureUnder (.inr rfl), sweepClass_singleton_eq_iff.2 (hagree x)]
    · refine ⟨inr k, rfl, ?_⟩
      show LocalMatch.targetLabel hD' S' T'
        (inr (inl (h₁.localMatch.circleEquiv hD hD' B' (inr k)))) = _
      rw [h₁.circleEquiv_inr hD hD' B']
      rfl
    · refine ⟨inl (inr i), rfl, ?_⟩
      show inl (inl (D'.sweepClass S' T' {inr i})) = _
      have hi : f (inr i) = inr i := h.map.map_outer (inr i)
      rw [show key' (inl (inr i)) = inl (inl (D'.sweepClass S' T' {f (inr i)})) from rfl, hi]
  have hJ : ∀ x y, D'.sweepSetoid S' T' (f x) (f y) ↔ D.sweepSetoid S T x y := fun _ _ =>
    h.sweepSetoid_iff h₁ hf hg B B'
  refine map_labelComponents (m := m) ((h.localMatch.circleEquiv hD hD' B).sumCongr
    ((h₁.localMatch.circleEquiv hD hD' B').sumCongr (Equiv.refl _))).bijective
    (fun a c => ?_) fun a => ?_
  · obtain ⟨κ, e₁, e₂⟩ := hatom a
    obtain ⟨κ', e₃, e₄⟩ := hatom c
    rw [e₁, e₂, e₃, e₄]
    rcases κ with x | k <;> rcases κ' with y | k' <;>
      simp [key, key', sweepClass_singleton_eq_iff, hJ]
  · obtain ⟨κ, e₁, e₂⟩ := hatom a
    rw [e₁, e₂]
    rcases κ with x | k
    · simp only [key, key', Sum.map_inl, Sum.elim_inl]
      rw [pieceDegree_outer h.outer h₁.outer, pieceDegree_outer h.outer' h₁.outer', neg_inj,
        ← Nat.cast_add, ← Nat.cast_add, Nat.cast_inj]
      congr 1
      · congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_congr_right_iff]
        intro _
        rw [show (inl (o' i, 0) : D'.Place) = f (inl (o i, 0)) from
          (h.map.map_outer (inl (i, 0))).symm, hJ]
      · refine Finset.card_equiv δ fun c => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have e : D'.sweepSetoid S' T' (f (inl (c.1, 0))) (inl ((δ c).1, 0)) :=
          sup_le_sup (localSetoid_le_stateSetoid B) (localSetoid_le_stateSetoid B') (hδ c)
        exact ⟨fun e' => Setoid.trans' _ ((hJ _ _).2 e') e,
          fun e' => (hJ _ _).1 (Setoid.trans' _ e' (Setoid.symm' _ e))⟩
    · rfl

end Edge

end Canon.UnorientedVirtualTangleDiagram
