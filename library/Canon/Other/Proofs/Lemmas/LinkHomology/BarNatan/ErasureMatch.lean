import Canon.Other.Proofs.Lemmas.Knot.Tangle.CloseUp
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LocalStates

/-!
# Local states of a kink and of a bigon

Where crossings are erased, a local state whose paths are straight passage up to a relabelling of
the places in between matches the erased code. A local state of a kink or a bigon with a small
circle matches the state without it, the small circle being the further one.
-/

namespace Canon.UnorientedVirtualTangleDiagram

open Sum BarNatan

variable {b : ℕ} {D D' : UnorientedVirtualTangleDiagram b}

section Cut

variable {O : Type} [Fintype O] [DecidableEq O] {o : O ↪ Fin D.numCrossings}
  {o' : O ↪ Fin D'.numCrossings}
  {σ τ : Finset (Fin D.numCrossings)}

omit [DecidableEq O] in
/-- The slots at local crossings are smoothed as the state says. -/
theorem localPartner_inl {S : Finset (Fin D.numCrossings)} (hS : ∀ c, (∃ i, o i = c) ↔ c ∉ S)
    (σ : Finset (Fin D.numCrossings)) {c : Fin D.numCrossings} (hc : c ∈ S) (r : Fin 4) :
    D.localPartner o σ (inl (c, r)) =
      inl (c, if c ∈ σ then ![3, 2, 1, 0] r else ![1, 0, 3, 2] r) :=
  if_neg fun h => (hS c).1 ((D.exists_outerPlace_eq_inl o).1 h) hc

omit [DecidableEq O] in
/-- The circles of a local state are the classes that meet no outer place. -/
theorem card_localCircleSet :
    (D.localCircleSet o σ).card =
      Nat.card {q : Quotient (D.localSetoid o σ) // ∀ w, q ≠ Quotient.mk _ (D.outerPlace o w)} := by
  rw [← Nat.card_eq_finsetCard]
  have hcl : ∀ x y, D.localSetoid o σ x y → closureUnder D.edge (D.localPartner o σ) x =
      closureUnder D.edge (D.localPartner o σ) y := fun x y h => by
    ext z
    simp only [mem_localClass_iff]
    exact ⟨fun hz => .trans _ _ _ (.symm _ _ h) hz, fun hz => .trans _ _ _ h hz⟩
  refine (Nat.card_eq_of_bijective
    (fun q : {q : Quotient (D.localSetoid o σ) // ∀ w, q ≠ Quotient.mk _ (D.outerPlace o w)} =>
      (⟨Quotient.lift _ hcl q.1, by
        obtain ⟨q, hq⟩ := q
        induction q using Quotient.inductionOn with | _ x => ?_
        exact mem_localCircleSet.2 ⟨x, rfl, fun w hw => hq w (Quotient.sound hw)⟩⟩ :
          {K // K ∈ D.localCircleSet o σ})) ⟨?_, ?_⟩).symm
  · rintro ⟨q, hq⟩ ⟨q', hq'⟩ h
    induction q using Quotient.inductionOn with | _ x => ?_
    induction q' using Quotient.inductionOn with | _ y => ?_
    refine Subtype.ext (Quotient.sound ((D.mem_localClass_iff o σ).1 ?_))
    rw [show closureUnder D.edge (D.localPartner o σ) x =
      closureUnder D.edge (D.localPartner o σ) y from congrArg Subtype.val h]
    exact (D.mem_localClass_iff o σ).2 (.refl _)
  · rintro ⟨K, hK⟩
    obtain ⟨x, rfl, hx⟩ := mem_localCircleSet.1 hK
    exact ⟨⟨Quotient.mk _ x, fun w hw => hx w (Quotient.exact hw)⟩, rfl⟩

/-- If, after moving the circle through `x₀` by `φ`, the paths of `τ` are those of `σ`, then `σ`
matches `τ`, and that circle is the further one. -/
structure IsCut (o : O ↪ Fin D.numCrossings) (σ τ : Finset (Fin D.numCrossings)) (x₀ : D.Place)
    (φ : D.Place → D.Place) : Prop where
  closed : ∀ w, ¬D.localSetoid o σ x₀ (D.outerPlace o w)
  le : D.localSetoid o σ ≤ D.localSetoid o τ
  fixed : ∀ x, ¬D.localSetoid o σ x₀ x → φ x = x
  rel : D.localSetoid o τ ≤ (D.localSetoid o σ).comap φ
  rel_self : ∀ x, D.localSetoid o τ x (φ x)
  not_rel : ∀ x, ¬D.localSetoid o σ x₀ (φ x)

namespace IsCut

variable {x₀ : D.Place} {φ : D.Place → D.Place} (h : IsCut o σ τ x₀ φ)

include h

omit [DecidableEq O] in
theorem rel_outer_iff (u v : (O × Fin 4) ⊕ Fin b) :
    D.localSetoid o σ (D.outerPlace o u) (D.outerPlace o v) ↔
      D.localSetoid o τ (D.outerPlace o u) (D.outerPlace o v) := by
  refine ⟨fun huv => h.le huv, fun huv => ?_⟩
  have h' : D.localSetoid o σ (φ (D.outerPlace o u)) (φ (D.outerPlace o v)) := h.rel huv
  rwa [h.fixed _ (h.closed u), h.fixed _ (h.closed v)] at h'

omit [DecidableEq O] in
theorem sdiff_eq (y : D.Place) :
    closureUnder D.edge (D.localPartner o τ) y \ closureUnder D.edge (D.localPartner o σ) x₀ =
      closureUnder D.edge (D.localPartner o σ) (φ y) := by
  ext z
  simp only [Finset.mem_sdiff, mem_localClass_iff]
  constructor
  · rintro ⟨hyz, hz⟩
    have h' : D.localSetoid o σ (φ y) (φ z) := h.rel hyz
    rwa [h.fixed z hz] at h'
  · exact fun hz => ⟨.trans _ _ _ (h.rel_self y) (h.le hz),
      fun h' => h.not_rel y (.trans _ _ _ h' (.symm _ _ hz))⟩

omit [DecidableEq O] in
theorem closed_image {y : D.Place} (hy : ∀ w, ¬D.localSetoid o τ y (D.outerPlace o w))
    (w : (O × Fin 4) ⊕ Fin b) : ¬D.localSetoid o σ (φ y) (D.outerPlace o w) := fun hw =>
  hy w (.trans _ _ _ (h.rel_self y) (h.le hw))

/-- A circle of `τ` without the small circle, a free circle, or the small circle. -/
noncomputable def circleMap : D.LocalCircle o τ ⊕ Unit → D.LocalCircle o σ :=
  Sum.elim
    (Sum.map (fun K => ⟨K.1 \ closureUnder D.edge (D.localPartner o σ) x₀, by
      obtain ⟨y, hK, hy⟩ := mem_localCircleSet.1 K.2
      exact mem_localCircleSet.2 ⟨φ y, (congrArg (· \ _) hK).trans (h.sdiff_eq y),
        h.closed_image hy⟩⟩) id)
    fun _ => inl ⟨closureUnder D.edge (D.localPartner o σ) x₀,
      mem_localCircleSet.2 ⟨x₀, rfl, h.closed⟩⟩

omit [DecidableEq O] in
theorem circleMap_bijective : Function.Bijective h.circleMap := by
  have hmem : ∀ S x, x ∈ closureUnder D.edge (D.localPartner o S) x := fun S x =>
    (D.mem_localClass_iff o S).2 (.refl _)
  constructor
  · rintro ((K | k) | ⟨⟩) ((K' | k') | ⟨⟩) e
    · refine congrArg (inl ∘ inl) (Subtype.ext ?_)
      obtain ⟨y, hK, -⟩ := mem_localCircleSet.1 K.2
      obtain ⟨y', hK', -⟩ := mem_localCircleSet.1 K'.2
      have e' : closureUnder D.edge (D.localPartner o σ) (φ y) =
          closureUnder D.edge (D.localPartner o σ) (φ y') :=
        (h.sdiff_eq y).symm.trans (Eq.trans (by
          have : K.1 \ _ = K'.1 \ _ := congrArg Subtype.val (inl_injective e)
          rwa [hK, hK'] at this) (h.sdiff_eq y'))
      have hφ : D.localSetoid o σ (φ y') (φ y) :=
        (D.mem_localClass_iff o σ).1 (e' ▸ hmem σ (φ y))
      have hy : D.localSetoid o τ y' y :=
        .trans _ _ _ (h.rel_self y') (.trans _ _ _ (h.le hφ) (.symm _ _ (h.rel_self y)))
      rw [hK, hK']
      ext z
      simp only [mem_localClass_iff]
      exact ⟨fun hz => .trans _ _ _ hy hz, fun hz => .trans _ _ _ (.symm _ _ hy) hz⟩
    · exact absurd e inl_ne_inr
    · have e' := congrArg Subtype.val (inl_injective e)
      have := hmem σ x₀
      rw [← show K.1 \ _ = closureUnder D.edge (D.localPartner o σ) x₀ from e',
        Finset.mem_sdiff] at this
      exact absurd (hmem σ x₀) this.2
    · exact absurd e inr_ne_inl
    · exact congrArg (inl ∘ inr) (inr_injective e : k = k')
    · exact absurd e inr_ne_inl
    · have e' := congrArg Subtype.val (inl_injective e)
      have := hmem σ x₀
      rw [show closureUnder D.edge (D.localPartner o σ) x₀ = K'.1 \ _ from e',
        Finset.mem_sdiff] at this
      exact absurd (hmem σ x₀) this.2
    · exact absurd e inl_ne_inr
    · rfl
  · rintro (⟨K, hK⟩ | k)
    · obtain ⟨x, rfl, hx⟩ := mem_localCircleSet.1 hK
      by_cases hx₀ : D.localSetoid o σ x₀ x
      · refine ⟨inr (), congrArg inl (Subtype.ext ?_)⟩
        ext z
        simp only [mem_localClass_iff]
        exact ⟨fun hz => .trans _ _ _ (.symm _ _ hx₀) hz, fun hz => .trans _ _ _ hx₀ hz⟩
      · have hx' : ∀ w, ¬D.localSetoid o τ x (D.outerPlace o w) := fun w hw => hx w (by
          have h' : D.localSetoid o σ (φ x) (φ (D.outerPlace o w)) := h.rel hw
          rwa [h.fixed x hx₀, h.fixed _ (h.closed w)] at h')
        refine ⟨inl (inl ⟨_, mem_localCircleSet.2 ⟨x, rfl, hx'⟩⟩), congrArg inl (Subtype.ext ?_)⟩
        show closureUnder D.edge (D.localPartner o τ) x \ _ = _
        rw [h.sdiff_eq, h.fixed x hx₀]
    · exact ⟨inl (inr k), rfl⟩

/-- The match of a cut. -/
noncomputable def localMatch (hσ : ∀ i, o i ∉ σ) (hτ : ∀ i, o i ∉ τ) :
    LocalMatch D D o o σ τ Unit where
  outer := hσ
  outer' := hτ
  outerRel_eq := Setoid.ext h.rel_outer_iff
  circles := (Equiv.ofBijective _ h.circleMap_bijective).symm

omit [DecidableEq O] in
theorem localMatch_circles_symm (hσ : ∀ i, o i ∉ σ) (hτ : ∀ i, o i ∉ τ)
    (z : D.LocalCircle o τ ⊕ Unit) : (h.localMatch hσ hτ).circles.symm z = h.circleMap z :=
  rfl

omit [DecidableEq O] in
/-- Another place of the small circle serves as well. -/
theorem of_rel {x₁ : D.Place} (h₁ : D.localSetoid o σ x₀ x₁) : IsCut o σ τ x₁ φ where
  closed w hw := h.closed w (.trans _ _ _ h₁ hw)
  le := h.le
  fixed x hx := h.fixed x fun h' => hx (.trans _ _ _ (.symm _ _ h₁) h')
  rel := h.rel
  rel_self := h.rel_self
  not_rel x hx := h.not_rel x (.trans _ _ _ h₁ hx)

end IsCut

end Cut

namespace IsErasure

variable {S : Finset (Fin D.numCrossings)} {e : Fin D'.numCrossings → Fin D.numCrossings}
  (he : D.IsErasure S D' e)

/-- The crossings of the erased code as crossings of the code. -/
abbrev embedding : Fin D'.numCrossings ↪ Fin D.numCrossings := ⟨e, he.1⟩

theorem exists_embedding_iff (c : Fin D.numCrossings) :
    (∃ i, he.embedding i = c) ↔ c ∉ S :=
  he.2.1 c

theorem embedding_not_mem {σ : Finset (Fin D.numCrossings)} (hσ : σ ⊆ S) (i : Fin D'.numCrossings) :
    he.embedding i ∉ σ := fun h => (he.exists_embedding_iff _).1 ⟨i, rfl⟩ (hσ h)

theorem passThrough_eq_of_outer (w : (Fin D'.numCrossings × Fin 4) ⊕ Fin b) :
    D.passThrough S (D.outerPlace he.embedding w) = D.outerPlace he.embedding w := by
  rcases w with ⟨c, r⟩ | i
  · have : e c ∉ S := (he.exists_embedding_iff _).1 ⟨c, rfl⟩
    simp [passThrough, this]
  · rfl

theorem localPartner_eq_of_not_mem (σ : Finset (Fin D.numCrossings)) {x : D.Place}
    (hx : ∀ c ∈ S, ∀ r, x ≠ inl (c, r)) : D.localPartner he.embedding σ x = x := by
  refine if_pos ?_
  rcases x with ⟨c, r⟩ | i
  · exact (D.exists_outerPlace_eq_inl _).2 ((he.exists_embedding_iff c).2 fun h => hx c h r rfl)
  · exact ⟨inr i, rfl⟩

theorem throughSetoid_outerPlace (w : (Fin D'.numCrossings × Fin 4) ⊕ Fin b) :
    generatedSetoid D.edge (D.passThrough S) (D.outerPlace he.embedding w)
      (D.outerPlace he.embedding (D'.edge w)) :=
  (mem_closureUnder_iff D.edge.injective (D.passThrough_involutive S).injective).1 (he.2.2.1 w)

theorem isStopAt_pairPartner (P : EndPairing b) :
    IsStopAt (D.pairPartner D.opposite P) (D.passThrough S) (D.outerPlace he.embedding) where
  kept := he.passThrough_eq_of_outer
  other := by
    rintro (⟨c, r⟩ | i) hx
    · have : c ∈ S := by
        by_contra hc
        exact hx ((D.exists_outerPlace_eq_inl _).2 ((he.exists_embedding_iff c).2 hc))
      simp [passThrough, pairPartner, this]
    · exact absurd ⟨inr i, rfl⟩ hx
  map_kept := by
    rintro (⟨c, r⟩ | i)
    exacts [⟨inl (c, r + 2), rfl⟩, ⟨inr (P.1 i), rfl⟩]

/-- An edge of the erased code joins the only two outer places on one run of straight passage. -/
theorem through_outerPlace_iff (u v : (Fin D'.numCrossings × Fin 4) ⊕ Fin b) :
    generatedSetoid D.edge (D.passThrough S) (D.outerPlace he.embedding u)
      (D.outerPlace he.embedding v) ↔ v = u ∨ v = D'.edge u := by
  refine ⟨fun h => or_iff_not_imp_left.2 fun hvu => ?_, ?_⟩
  · let P₀ : EndPairing b := ⟨D.stateOtherEnd ∅, D.stateOtherEnd_stateOtherEnd ∅,
      D.stateOtherEnd_ne ∅⟩
    refine ((he.isStopAt_pairPartner P₀).existsUnique_exit ?_ D.edge_edge D.edge_ne
      (D.isPartner_opposite.pairPartner_involutive P₀) (D.isPartner_opposite.pairPartner_ne P₀)
      u).unique ⟨hvu, h⟩ ⟨D'.edge_ne u, he.throughSetoid_outerPlace u⟩
    exact (he.1.prodMap Function.injective_id).sumMap Function.injective_id
  · rintro (rfl | rfl)
    exacts [.refl _, he.throughSetoid_outerPlace u]

/-- The free circles gained are the circles of straight passage that had all their crossings
erased. -/
theorem numFreeCircles_eq_add_card :
    D'.numFreeCircles = D.numFreeCircles +
      Nat.card {q : Quotient (generatedSetoid D.edge (D.passThrough S)) //
        ∀ w, q ≠ Quotient.mk _ (D.outerPlace he.embedding w)} := by
  let P₀ : EndPairing b := ⟨D'.stateOtherEnd ∅, D'.stateOtherEnd_stateOtherEnd ∅,
    D'.stateOtherEnd_ne ∅⟩
  let P := D'.isPartner_opposite.endPairing P₀
  have hP' : ∀ i, generatedSetoid D'.edge D'.opposite (.inr i) (.inr (P.1 i)) :=
    D'.isPartner_opposite.rel_endPairing P₀
  have hP : ∀ i, generatedSetoid D.edge D.opposite (.inr i) (.inr (P.1 i)) := fun i =>
    generatedSetoid_map (D.outerPlace he.embedding)
      (fun x => D.generatedSetoid_passThrough_le S (he.throughSetoid_outerPlace x))
      (fun x => by
        rcases x with ⟨c, r⟩ | j
        exacts [.rel _ _ (Or.inr rfl), .refl _]) (hP' i)
  have hcard := he.2.2.2
  rw [D.numComponents_eq_card_pairPartner P hP, D'.numComponents_eq_card_pairPartner P hP',
    (he.isStopAt_pairPartner P).card_quotient_eq
      ((he.1.prodMap Function.injective_id).sumMap Function.injective_id) D.edge_edge D.edge_ne
      (D.isPartner_opposite.pairPartner_involutive P) (D.isPartner_opposite.pairPartner_ne P)
      (f' := D'.edge) (g' := D'.pairPartner D'.opposite P) he.throughSetoid_outerPlace D'.edge_ne
      (by rintro (⟨c, r⟩ | j) <;> rfl)] at hcard
  unfold IsStopAt.numLost at hcard
  omega

/-- A local state whose pairings are straight passage after a relabelling `π` of the erased
slots matches the erased code. -/
noncomputable def localMatch {σ : Finset (Fin D.numCrossings)} (hσ : σ ⊆ S)
    (π : D.Place → D.Place) (hπ : Function.Involutive π)
    (hfix : ∀ w, π (D.outerPlace he.embedding w) = D.outerPlace he.embedding w)
    (hedge : ∀ x, π (D.edge x) = D.edge (π x))
    (hstep : ∀ x, π (D.passThrough S x) = D.localPartner he.embedding σ (π x)) :
    LocalMatch D D' he.embedding (Function.Embedding.refl _) σ ∅ Empty :=
  have hto : ∀ x y, generatedSetoid D.edge (D.passThrough S) x y →
      D.localSetoid he.embedding σ (π x) (π y) := fun _ _ h =>
    generatedSetoid_map π (fun x => .rel _ _ (Or.inl (hedge x).symm))
      (fun x => .rel _ _ (Or.inr (hstep x).symm)) h
  have hfrom : ∀ x y, D.localSetoid he.embedding σ x y →
      generatedSetoid D.edge (D.passThrough S) (π x) (π y) := fun _ _ h =>
    generatedSetoid_map π (fun x => .rel _ _ (Or.inl (hedge x).symm))
      (fun x => .rel _ _ (Or.inr (by
        rw [← hπ (D.passThrough S (π x)), hstep, hπ]))) h
  have hout : ∀ w, D'.outerPlace (Function.Embedding.refl _) w = w := by
    rintro (⟨c, r⟩ | i) <;> rfl
  { outer := he.embedding_not_mem hσ
    outer' := fun i => Finset.notMem_empty _
    outerRel_eq := by
      refine Setoid.ext fun u v => ?_
      have hid : ∀ x, D'.localPartner (Function.Embedding.refl _) ∅ x = x := fun x =>
        if_pos ⟨x, hout x⟩
      show D.localSetoid _ σ _ _ ↔ D'.localSetoid _ ∅ (D'.outerPlace _ u) (D'.outerPlace _ v)
      rw [hout u, hout v]
      constructor
      · intro h
        have h' := hfrom _ _ h
        rw [hfix, hfix, he.through_outerPlace_iff] at h'
        rcases h' with rfl | rfl
        exacts [.refl _, .rel _ _ (Or.inl rfl)]
      · intro h
        refine generatedSetoid_map (D.outerPlace he.embedding) (fun x => ?_)
          (fun x => (hid x).symm ▸ .refl _) h
        rw [← hfix x, ← hfix (D'.edge x)]
        exact hto _ _ (he.throughSetoid_outerPlace x)
    circles := by
      haveI : IsEmpty {K // K ∈ D'.localCircleSet (Function.Embedding.refl _) ∅} :=
        ⟨fun K => by
          obtain ⟨x, -, hx⟩ := mem_localCircleSet.1 K.2
          exact hx x (by rw [hout x])⟩
      refine (Classical.choice (α := D.LocalCircle he.embedding σ ≃ Fin D'.numFreeCircles)
        (Finite.card_eq.1 ?_)).trans
          ((Equiv.emptySum {K // K ∈ D'.localCircleSet (Function.Embedding.refl _) ∅} _).symm.trans
            (Equiv.sumEmpty _ Empty).symm)
      rw [Nat.card_sum, Nat.card_fin, Nat.card_fin, Nat.card_eq_finsetCard, card_localCircleSet,
        he.numFreeCircles_eq_add_card, add_comm]
      refine congrArg (D.numFreeCircles + ·) (Nat.card_congr ?_)
      refine (Quotient.congr (Function.Involutive.toPerm π hπ) fun x y => ?_).subtypeEquiv
        fun q => ?_
      · refine ⟨fun h => hfrom _ _ h, fun h => ?_⟩
        have := hto _ _ h
        rwa [Function.Involutive.coe_toPerm, hπ, hπ] at this
      · refine forall_congr' fun w => not_congr ?_
        induction q using Quotient.inductionOn with | _ x => ?_
        show _ ↔ Quotient.mk _ (π x) = _
        rw [Quotient.eq, Quotient.eq]
        constructor
        · intro h
          have := hfrom _ _ h
          rwa [hfix] at this
        · intro h
          have := hto _ _ h
          rwa [hπ, hfix] at this }

end IsErasure

section Pairs

variable {O : Type} [Fintype O] {o : O ↪ Fin D.numCrossings}
  {S σ : Finset (Fin D.numCrossings)} (hS : ∀ c, (∃ i, o i = c) ↔ c ∉ S) {c : Fin D.numCrossings}
  (hc : c ∈ S) {s : Fin 4}

include hS hc

/-- A smoothing that pairs slot `s` with `s + 1`. -/
theorem localPartner_of_iff_odd (h : c ∈ σ ↔ (s : ℕ) % 2 = 1) :
    D.localPartner o σ (inl (c, s)) = inl (c, s + 1) ∧
      D.localPartner o σ (inl (c, s + 1)) = inl (c, s) ∧
      D.localPartner o σ (inl (c, s + 2)) = inl (c, s + 3) ∧
      D.localPartner o σ (inl (c, s + 3)) = inl (c, s + 2) := by
  have key : ∀ s : Fin 4,
      let q := fun r => if (s : ℕ) % 2 = 1 then ![(3 : Fin 4), 2, 1, 0] r else ![1, 0, 3, 2] r
      q s = s + 1 ∧ q (s + 1) = s ∧ q (s + 2) = s + 3 ∧ q (s + 3) = s + 2 := by decide
  obtain ⟨h₁, h₂, h₃, h₄⟩ := key s
  simp only [localPartner_inl hS σ hc, h, h₁, h₂, h₃, h₄, and_self]

/-- A smoothing that pairs slot `s` with `s + 3`. -/
theorem localPartner_of_iff_even (h : c ∈ σ ↔ (s : ℕ) % 2 = 0) :
    D.localPartner o σ (inl (c, s)) = inl (c, s + 3) ∧
      D.localPartner o σ (inl (c, s + 3)) = inl (c, s) ∧
      D.localPartner o σ (inl (c, s + 1)) = inl (c, s + 2) ∧
      D.localPartner o σ (inl (c, s + 2)) = inl (c, s + 1) := by
  have key : ∀ s : Fin 4,
      let q := fun r => if (s : ℕ) % 2 = 0 then ![(3 : Fin 4), 2, 1, 0] r else ![1, 0, 3, 2] r
      q s = s + 3 ∧ q (s + 3) = s ∧ q (s + 1) = s + 2 ∧ q (s + 2) = s + 1 := by decide
  obtain ⟨h₁, h₂, h₃, h₄⟩ := key s
  simp only [localPartner_inl hS σ hc, h, h₁, h₂, h₃, h₄, and_self]

end Pairs

theorem forall_fin_four {P : Fin 4 → Prop} (s : Fin 4) (h₀ : P s) (h₁ : P (s + 1))
    (h₂ : P (s + 2)) (h₃ : P (s + 3)) (r : Fin 4) : P r := by
  have key : ∀ s r : Fin 4, r = s ∨ r = s + 1 ∨ r = s + 2 ∨ r = s + 3 := by decide
  rcases key s r with rfl | rfl | rfl | rfl
  exacts [h₀, h₁, h₂, h₃]

theorem IsKink.edge_succ {c : Fin D.numCrossings} {s : Fin 4} (h : D.IsKink c s) :
    D.edge (inl (c, s + 1)) = inl (c, s) := by
  conv_lhs => rw [← h]
  exact D.edge_edge _

section Kink

variable {c : Fin D.numCrossings} {s : Fin 4} {e : Fin D'.numCrossings → Fin D.numCrossings}
  {σ τ : Finset (Fin D.numCrossings)}

/-- A kink in the state that runs through it is an edge. -/
noncomputable def IsKink.straightMatch (hk : D.IsKink c s) (he : D.IsErasure {c} D' e)
    (hτ : τ ⊆ {c}) (hc : c ∈ τ ↔ (s : ℕ) % 2 = 0) :
    LocalMatch D D' he.embedding (Function.Embedding.refl _) τ ∅ Empty :=
  he.localMatch hτ (Equiv.swap (inl (c, s)) (inl (c, s + 1))) (Equiv.swap_apply_self _ _)
    (fun w => Equiv.swap_apply_of_ne_of_ne
      (fun h => (he.exists_embedding_iff c).1 ((D.exists_outerPlace_eq_inl _).1 ⟨w, h⟩)
        (Finset.mem_singleton_self c))
      fun h => (he.exists_embedding_iff c).1 ((D.exists_outerPlace_eq_inl _).1 ⟨w, h⟩)
        (Finset.mem_singleton_self c))
    (fun x => by
      rw [← D.edge.injective.swap_apply, hk, hk.edge_succ, Equiv.swap_comm])
    (by
      obtain ⟨p₀, p₃, p₁, p₂⟩ := localPartner_of_iff_even (he.exists_embedding_iff)
        (Finset.mem_singleton_self c) (s := s) hc
      rintro (⟨a, r⟩ | i)
      · by_cases ha : a = c
        · subst ha
          revert r
          have hs : ∀ s : Fin 4, s + 1 + 2 = s + 3 ∧ s + 2 + 2 = s ∧ s + 3 + 2 = s + 1 ∧
              s + 2 ≠ s ∧ s + 2 ≠ s + 1 ∧ s + 3 ≠ s ∧ s + 3 ≠ s + 1 := by decide
          obtain ⟨a₁, a₂, a₃, n₂, n₃, n₄, n₅⟩ := hs s
          refine forall_fin_four s ?_ ?_ ?_ ?_ <;>
            simp [passThrough, opposite, Equiv.swap_apply_def, p₀, p₁, p₂, p₃, a₁, a₂, a₃, n₂,
              n₃, n₄, n₅]
        · rw [show D.passThrough {c} (inl (a, r)) = inl (a, r) by simp [passThrough, ha],
            Equiv.swap_apply_of_ne_of_ne (by simp [ha]) (by simp [ha]),
            he.localPartner_eq_of_not_mem τ]
          intro d hd r' h
          rw [Finset.mem_singleton] at hd
          exact ha ((congrArg Prod.fst (inl_injective h)).trans hd)
      · rw [Equiv.swap_apply_of_ne_of_ne inr_ne_inl inr_ne_inl,
          he.localPartner_eq_of_not_mem τ fun _ _ _ => inr_ne_inl]
        exact Equiv.swap_apply_of_ne_of_ne inr_ne_inl inr_ne_inl)

theorem IsKink.isCut (hk : D.IsKink c s) (he : D.IsErasure {c} D' e)
    (hσ : c ∈ σ ↔ (s : ℕ) % 2 = 1) (hτ : c ∈ τ ↔ (s : ℕ) % 2 = 0) :
    IsCut he.embedding σ τ (inl (c, s)) (fun x =>
      if x = inl (c, s) ∨ x = inl (c, s + 1) then inl (c, s + 2) else x) := by
  obtain ⟨p₀, p₁, p₂, p₃⟩ := localPartner_of_iff_odd (he.exists_embedding_iff)
    (Finset.mem_singleton_self c) (s := s) hσ
  obtain ⟨q₀, q₃, q₁, q₂⟩ := localPartner_of_iff_even (he.exists_embedding_iff)
    (Finset.mem_singleton_self c) (s := s) hτ
  have hs : ∀ s : Fin 4, s + 1 ≠ s ∧ s + 2 ≠ s ∧ s + 2 ≠ s + 1 ∧ s + 3 ≠ s ∧ s + 3 ≠ s + 1 := by
    decide
  obtain ⟨n₁, n₂, n₃, n₄, n₅⟩ := hs s
  have out : ∀ {x} (S : Finset (Fin D.numCrossings)), (∀ r, x ≠ inl (c, r)) →
      D.localPartner he.embedding S x = x := fun {x} S hx =>
    he.localPartner_eq_of_not_mem S fun d hd r h => hx r (Finset.mem_singleton.1 hd ▸ h)
  let P : D.Place → Prop := fun x => x = inl (c, s) ∨ x = inl (c, s + 1)
  have hinv : D.localSetoid he.embedding σ ≤ Setoid.ker P := by
    refine Setoid.eqvGen_le ?_
    rintro x y (rfl | rfl) <;> refine propext ?_
    · constructor
      · rintro (rfl | rfl)
        exacts [.inr hk, .inl hk.edge_succ]
      · rintro (h | h) <;> rw [← D.edge_edge x, h]
        exacts [.inr hk, .inl hk.edge_succ]
    · rcases x with ⟨a, r⟩ | i
      · by_cases ha : a = c
        · subst ha
          revert r
          refine forall_fin_four s ?_ ?_ ?_ ?_ <;>
            simp [P, p₀, p₁, p₂, p₃, n₁, n₂, n₃, n₄, n₅]
        · rw [out σ fun r' h => ha (congrArg Prod.fst (inl_injective h))]
      · rw [out σ fun _ => inr_ne_inl]
  have hP : ∀ x, D.localSetoid he.embedding σ (inl (c, s)) x → P x := fun x h =>
    (iff_of_eq (hinv h)).1 (.inl rfl)
  have h01 : D.localSetoid he.embedding σ (inl (c, s)) (inl (c, s + 1)) := .rel _ _ (.inl hk)
  have t01 : D.localSetoid he.embedding τ (inl (c, s)) (inl (c, s + 1)) := .rel _ _ (.inl hk)
  have t12 : D.localSetoid he.embedding τ (inl (c, s + 1)) (inl (c, s + 2)) := .rel _ _ (.inr q₁)
  have t03 : D.localSetoid he.embedding τ (inl (c, s)) (inl (c, s + 3)) := .rel _ _ (.inr q₀)
  have t02 := (D.localSetoid he.embedding τ).trans' t01 t12
  have t23 := (D.localSetoid he.embedding τ).trans' ((D.localSetoid he.embedding τ).symm' t02) t03
  refine
    { closed := fun w h => ?_
      le := ?_
      fixed := fun x hx => if_neg ?_
      rel := ?_
      rel_self := fun x => ?_
      not_rel := fun x h => ?_ }
  · rcases hP _ h with h | h <;>
      exact (he.exists_embedding_iff c).1 ((D.exists_outerPlace_eq_inl _).1 ⟨w, h⟩)
        (Finset.mem_singleton_self c)
  · refine Setoid.eqvGen_le ?_
    rintro x y (rfl | rfl)
    · exact .rel _ _ (.inl rfl)
    · rcases x with ⟨a, r⟩ | i
      · by_cases ha : a = c
        · subst ha
          revert r
          refine forall_fin_four s ?_ ?_ ?_ ?_
          · rw [p₀]; exact t01
          · rw [p₁]; exact .symm _ _ t01
          · rw [p₂]; exact t23
          · rw [p₃]; exact .symm _ _ t23
        · rw [out σ fun r' h => ha (congrArg Prod.fst (inl_injective h))]
      · rw [out σ fun _ => inr_ne_inl]
  · rintro (rfl | rfl)
    exacts [hx (.refl _), hx h01]
  · refine Setoid.eqvGen_le ?_
    rintro x y (rfl | rfl) <;> show D.localSetoid he.embedding σ _ _ <;> dsimp only
    · by_cases hx : P x
      · rw [if_pos hx, if_pos ((iff_of_eq (hinv (.rel _ _ (.inl rfl)))).1 hx)]
      · rw [if_neg hx, if_neg fun h => hx ((iff_of_eq (hinv (.rel _ _ (.inl rfl)))).2 h)]
        exact .rel _ _ (.inl rfl)
    · rcases x with ⟨a, r⟩ | i
      · by_cases ha : a = c
        · subst ha
          revert r
          have h23 : D.localSetoid he.embedding σ (inl (a, s + 2)) (inl (a, s + 3)) :=
            .rel _ _ (.inr p₂)
          refine forall_fin_four s ?_ ?_ ?_ ?_
          · simpa [q₀, n₄, n₅] using h23
          · simp [q₁, n₁, n₂, n₃]
          · simp [q₂, n₁, n₂, n₃]
          · simpa [q₃, n₄, n₅] using (D.localSetoid he.embedding σ).symm' h23
        · rw [out τ fun r' h => ha (congrArg Prod.fst (inl_injective h))]
      · rw [out τ fun _ => inr_ne_inl]
  · show D.localSetoid _ τ x (if _ then _ else _)
    split_ifs with h
    · rcases h with rfl | rfl
      exacts [t02, t12]
    · exact .refl _
  · split_ifs at h with hx
    · rcases hP _ h with h | h
      exacts [n₂ (Prod.ext_iff.1 (inl_injective h)).2, n₃ (Prod.ext_iff.1 (inl_injective h)).2]
    · exact hx (hP _ h)

end Kink

section Bigon

variable {c d : Fin D.numCrossings} {s t : Fin 4} {e : Fin D'.numCrossings → Fin D.numCrossings}
  {σ τ : Finset (Fin D.numCrossings)}

theorem IsBigon.symm (hk : D.IsBigon c d s t) : D.IsBigon d c (t + 1) (s + 3) := by
  obtain ⟨hne, h₁, h₂, hpar⟩ := hk
  refine ⟨hne.symm, ?_, ?_, ?_⟩
  · rw [← h₂, D.edge_edge]
  · have key : ∀ r : Fin 4, r + 1 + 3 = r ∧ r + 3 + 1 = r := by decide
    rw [(key t).1, (key s).2, ← h₁, D.edge_edge]
  · clear h₁ h₂
    revert s t
    decide

theorem IsBigon.edge_left (hk : D.IsBigon c d s t) : D.edge (inl (d, t)) = inl (c, s) := by
  rw [← hk.2.1, D.edge_edge]

theorem IsBigon.edge_right (hk : D.IsBigon c d s t) :
    D.edge (inl (d, t + 1)) = inl (c, s + 3) := by
  rw [← hk.2.2.1, D.edge_edge]

theorem IsBigon.not_outer (he : D.IsErasure {c, d} D' e) {a : Fin D.numCrossings}
    (ha : a = c ∨ a = d) (r : Fin 4) (w : (Fin D'.numCrossings × Fin 4) ⊕ Fin b) :
    D.outerPlace he.embedding w ≠ inl (a, r) := fun h =>
  (he.exists_embedding_iff a).1 ((D.exists_outerPlace_eq_inl _).1 ⟨w, h⟩) (by simpa using ha)

/-- A bigon in the state that follows its strands is two edges. -/
noncomputable def IsBigon.straightMatch (hk : D.IsBigon c d s t) (he : D.IsErasure {c, d} D' e)
    (hτ : τ ⊆ {c, d}) (hc : c ∈ τ ↔ (s : ℕ) % 2 = 1) (hd : d ∈ τ ↔ (t : ℕ) % 2 = 0) :
    LocalMatch D D' he.embedding (Function.Embedding.refl _) τ ∅ Empty :=
  have hcomm : ∀ x : D.Place,
      Equiv.swap (inl (c, s)) (inl (c, s + 3)) (Equiv.swap (inl (d, t)) (inl (d, t + 1)) x) =
        Equiv.swap (inl (d, t)) (inl (d, t + 1)) (Equiv.swap (inl (c, s)) (inl (c, s + 3)) x) := by
    intro x
    have h := (Equiv.swap (inl (d, t) : D.Place) (inl (d, t + 1))).injective.swap_apply
      (inl (c, s)) (inl (c, s + 3)) x
    have hfix : ∀ r, Equiv.swap (inl (d, t) : D.Place) (inl (d, t + 1)) (inl (c, r)) = inl (c, r) :=
      fun r => Equiv.swap_apply_of_ne_of_ne (by simp [hk.1]) (by simp [hk.1])
    rwa [hfix, hfix] at h
  he.localMatch hτ
    (fun x => Equiv.swap (inl (c, s)) (inl (c, s + 3)) (Equiv.swap (inl (d, t)) (inl (d, t + 1)) x))
    (fun x => by dsimp only; rw [← hcomm]; simp)
    (fun w => by
      rw [Equiv.swap_apply_of_ne_of_ne (IsBigon.not_outer he (.inr rfl) _ w)
          (IsBigon.not_outer he (.inr rfl) _ w),
        Equiv.swap_apply_of_ne_of_ne (IsBigon.not_outer he (.inl rfl) _ w)
          (IsBigon.not_outer he (.inl rfl) _ w)])
    (fun x => by
      rw [← D.edge.injective.swap_apply, hk.2.1, hk.2.2.1, ← D.edge.injective.swap_apply,
        hk.edge_left, hk.edge_right, hcomm])
    (by
      obtain ⟨p₀, p₁, p₂, p₃⟩ := localPartner_of_iff_odd (he.exists_embedding_iff)
        (by simp : c ∈ ({c, d} : Finset (Fin D.numCrossings))) (s := s) hc
      obtain ⟨q₀, q₃, q₁, q₂⟩ := localPartner_of_iff_even (he.exists_embedding_iff)
        (by simp : d ∈ ({c, d} : Finset (Fin D.numCrossings))) (s := t) hd
      have hne := hk.1
      have hne' := hk.1.symm
      have hs : ∀ s : Fin 4, s + 1 + 2 = s + 3 ∧ s + 2 + 2 = s ∧ s + 3 + 2 = s + 1 ∧
          s + 1 ≠ s ∧ s + 2 ≠ s ∧ s + 2 ≠ s + 1 ∧ s + 1 ≠ s + 3 ∧ s + 2 ≠ s + 3 ∧
          s + 3 ≠ s ∧ s + 3 ≠ s + 1 := by decide
      obtain ⟨a₁, a₂, a₃, n₁, n₂, -, n₄, n₅, -, -⟩ := hs s
      obtain ⟨b₁, b₂, b₃, -, m₂, m₃, -, -, m₆, m₇⟩ := hs t
      rintro (⟨a, r⟩ | i)
      · by_cases ha : a = c
        · subst ha
          revert r
          refine forall_fin_four s ?_ ?_ ?_ ?_ <;>
            simp [passThrough, opposite, Equiv.swap_apply_def, p₀, p₁, p₂, p₃, a₁, a₂, a₃, n₁, n₂,
              n₄, n₅, hne]
        · by_cases ha' : a = d
          · subst ha'
            revert r
            refine forall_fin_four t ?_ ?_ ?_ ?_ <;>
              simp [passThrough, opposite, Equiv.swap_apply_def, q₀, q₁, q₂, q₃, b₁, b₂, b₃,
                m₂, m₃, m₆, m₇, hne']
          · rw [show D.passThrough {c, d} (inl (a, r)) = inl (a, r) by
              simp [passThrough, ha, ha']]
            have hfix : Equiv.swap (inl (c, s)) (inl (c, s + 3))
                (Equiv.swap (inl (d, t)) (inl (d, t + 1)) (inl (a, r) : D.Place)) = inl (a, r) := by
              simp [Equiv.swap_apply_def, ha, ha']
            rw [hfix, he.localPartner_eq_of_not_mem τ]
            intro f hf r' h
            have := congrArg Prod.fst (inl_injective h)
            simp_all
      · have hfix : Equiv.swap (inl (c, s)) (inl (c, s + 3))
            (Equiv.swap (inl (d, t)) (inl (d, t + 1)) (inr i : D.Place)) = inr i := by
          simp [Equiv.swap_apply_def]
        rw [hfix, he.localPartner_eq_of_not_mem τ fun _ _ _ => inr_ne_inl]
        exact hfix)

theorem IsBigon.isCut (hk : D.IsBigon c d s t) (he : D.IsErasure {c, d} D' e)
    (hσc : c ∈ σ ↔ (s : ℕ) % 2 = 0) (hσd : d ∈ σ ↔ (t : ℕ) % 2 = 1)
    (hτc : c ∈ τ ↔ (s : ℕ) % 2 = 0) (hτd : d ∈ τ ↔ (t : ℕ) % 2 = 0) :
    IsCut he.embedding σ τ (inl (c, s)) (fun x =>
      if x = inl (c, s) ∨ x = inl (c, s + 3) ∨ x = inl (d, t) ∨ x = inl (d, t + 1)
      then inl (d, t + 3) else x) := by
  have hmc : c ∈ ({c, d} : Finset (Fin D.numCrossings)) := by simp
  have hmd : d ∈ ({c, d} : Finset (Fin D.numCrossings)) := by simp
  obtain ⟨p₀, p₃, p₁, p₂⟩ := localPartner_of_iff_even (he.exists_embedding_iff) hmc (s := s) hσc
  obtain ⟨q₀, q₁, q₂, q₃⟩ := localPartner_of_iff_odd (he.exists_embedding_iff) hmd (s := t) hσd
  obtain ⟨u₀, u₃, u₁, u₂⟩ := localPartner_of_iff_even (he.exists_embedding_iff) hmc (s := s) hτc
  obtain ⟨v₀, v₃, v₁, v₂⟩ := localPartner_of_iff_even (he.exists_embedding_iff) hmd (s := t) hτd
  have hne := hk.1
  have hne' := hk.1.symm
  have hs : ∀ s : Fin 4, s + 1 ≠ s ∧ s + 2 ≠ s ∧ s + 2 ≠ s + 1 ∧ s + 1 ≠ s + 3 ∧ s + 2 ≠ s + 3 ∧
      s + 3 ≠ s ∧ s + 3 ≠ s + 1 := by decide
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇⟩ := hs s
  obtain ⟨m₁, m₂, m₃, m₄, m₅, m₆, m₇⟩ := hs t
  have out : ∀ {x} (S : Finset (Fin D.numCrossings)), (∀ r, x ≠ inl (c, r) ∧ x ≠ inl (d, r)) →
      D.localPartner he.embedding S x = x := fun {x} S hx =>
    he.localPartner_eq_of_not_mem S fun f hf r h => by
      rcases Finset.mem_insert.1 hf with rfl | hf
      · exact (hx r).1 h
      · exact (hx r).2 (Finset.mem_singleton.1 hf ▸ h)
  have away : ∀ {a : Fin D.numCrossings} {r}, a ≠ c → a ≠ d → ∀ r',
      (inl (a, r) : D.Place) ≠ inl (c, r') ∧ (inl (a, r) : D.Place) ≠ inl (d, r') :=
    fun ha ha' _ => ⟨fun h => ha (congrArg Prod.fst (inl_injective h)),
      fun h => ha' (congrArg Prod.fst (inl_injective h))⟩
  let P : D.Place → Prop := fun x =>
    x = inl (c, s) ∨ x = inl (c, s + 3) ∨ x = inl (d, t) ∨ x = inl (d, t + 1)
  have hPe : ∀ x, P x → P (D.edge x) := by
    rintro x (rfl | rfl | rfl | rfl)
    exacts [.inr (.inr (.inl hk.2.1)), .inr (.inr (.inr hk.2.2.1)), .inl hk.edge_left,
      .inr (.inl hk.edge_right)]
  have hinv : D.localSetoid he.embedding σ ≤ Setoid.ker P := by
    refine Setoid.eqvGen_le ?_
    rintro x y (rfl | rfl) <;> refine propext ?_
    · exact ⟨hPe x, fun h => D.edge_edge x ▸ hPe _ h⟩
    · rcases x with ⟨a, r⟩ | i
      · by_cases ha : a = c
        · subst ha
          revert r
          refine forall_fin_four s ?_ ?_ ?_ ?_ <;>
            simp [P, p₀, p₁, p₂, p₃, n₁, n₂, n₄, n₅, hne]
        · by_cases ha' : a = d
          · subst ha'
            revert r
            refine forall_fin_four t ?_ ?_ ?_ ?_ <;>
              simp [P, q₀, q₁, q₂, q₃, m₂, m₃, m₆, m₇, hne']
          · rw [out σ (away ha ha')]
      · rw [out σ fun _ => ⟨inr_ne_inl, inr_ne_inl⟩]
  have hP : ∀ x, D.localSetoid he.embedding σ (inl (c, s)) x → P x := fun x h =>
    (iff_of_eq (hinv h)).1 (.inl rfl)
  have s03 : D.localSetoid he.embedding σ (inl (c, s)) (inl (c, s + 3)) := .rel _ _ (.inr p₀)
  have sct : D.localSetoid he.embedding σ (inl (c, s)) (inl (d, t)) := .rel _ _ (.inl hk.2.1)
  have sct₁ := (D.localSetoid he.embedding σ).trans' s03
    (.rel _ _ (.inl hk.2.2.1) : D.localSetoid he.embedding σ (inl (c, s + 3)) (inl (d, t + 1)))
  have t03 : D.localSetoid he.embedding τ (inl (c, s)) (inl (c, s + 3)) := .rel _ _ (.inr u₀)
  have tct : D.localSetoid he.embedding τ (inl (c, s)) (inl (d, t)) := .rel _ _ (.inl hk.2.1)
  have tct₁ := (D.localSetoid he.embedding τ).trans' t03
    (.rel _ _ (.inl hk.2.2.1) : D.localSetoid he.embedding τ (inl (c, s + 3)) (inl (d, t + 1)))
  have tt₃ : D.localSetoid he.embedding τ (inl (d, t)) (inl (d, t + 3)) := .rel _ _ (.inr v₀)
  have tt₂ : D.localSetoid he.embedding τ (inl (d, t + 1)) (inl (d, t + 2)) := .rel _ _ (.inr v₁)
  have t₀₁ := (D.localSetoid he.embedding τ).trans' ((D.localSetoid he.embedding τ).symm' tct) tct₁
  have t₂₃ := (D.localSetoid he.embedding τ).trans' ((D.localSetoid he.embedding τ).symm' tt₂)
    ((D.localSetoid he.embedding τ).trans' ((D.localSetoid he.embedding τ).symm' t₀₁) tt₃)
  refine
    { closed := fun w h => ?_
      le := ?_
      fixed := fun x hx => if_neg ?_
      rel := ?_
      rel_self := fun x => ?_
      not_rel := fun x h => ?_ }
  · rcases hP _ h with h | h | h | h
    exacts [IsBigon.not_outer he (.inl rfl) _ w h, IsBigon.not_outer he (.inl rfl) _ w h,
      IsBigon.not_outer he (.inr rfl) _ w h, IsBigon.not_outer he (.inr rfl) _ w h]
  · refine Setoid.eqvGen_le ?_
    rintro x y (rfl | rfl)
    · exact .rel _ _ (.inl rfl)
    · rcases x with ⟨a, r⟩ | i
      · by_cases ha : a = c
        · subst ha
          revert r
          refine forall_fin_four s ?_ ?_ ?_ ?_
          · exact .rel _ _ (.inr (u₀.trans p₀.symm))
          · exact .rel _ _ (.inr (u₁.trans p₁.symm))
          · exact .rel _ _ (.inr (u₂.trans p₂.symm))
          · exact .rel _ _ (.inr (u₃.trans p₃.symm))
        · by_cases ha' : a = d
          · subst ha'
            revert r
            refine forall_fin_four t ?_ ?_ ?_ ?_
            · rw [q₀]; exact t₀₁
            · rw [q₁]; exact .symm _ _ t₀₁
            · rw [q₂]; exact t₂₃
            · rw [q₃]; exact .symm _ _ t₂₃
          · rw [out σ (away ha ha')]
      · rw [out σ fun _ => ⟨inr_ne_inl, inr_ne_inl⟩]
  · rintro (rfl | rfl | rfl | rfl)
    exacts [hx (.refl _), hx s03, hx sct, hx sct₁]
  · refine Setoid.eqvGen_le ?_
    rintro x y (rfl | rfl) <;> show D.localSetoid he.embedding σ _ _ <;> dsimp only
    · by_cases hx : P x
      · rw [if_pos hx, if_pos (hPe x hx)]
      · rw [if_neg hx, if_neg fun h => hx (D.edge_edge x ▸ hPe _ h)]
        exact .rel _ _ (.inl rfl)
    · rcases x with ⟨a, r⟩ | i
      · by_cases ha : a = c
        · subst ha
          revert r
          refine forall_fin_four s ?_ ?_ ?_ ?_
          · simp [u₀]
          · rw [u₁, if_neg (by simp [n₁, n₄, hne]), if_neg (by simp [n₂, n₅, hne])]
            exact .rel _ _ (.inr p₁)
          · rw [u₂, if_neg (by simp [n₂, n₅, hne]), if_neg (by simp [n₁, n₄, hne])]
            exact .rel _ _ (.inr p₂)
          · simp [u₃]
        · by_cases ha' : a = d
          · subst ha'
            revert r
            refine forall_fin_four t ?_ ?_ ?_ ?_
            · simp [v₀, m₆, m₇, hne']
            · rw [v₁, if_pos (by simp), if_neg (by simp [m₂, m₃, hne'])]
              exact .rel _ _ (.inr q₃)
            · rw [v₂, if_neg (by simp [m₂, m₃, hne']), if_pos (by simp)]
              exact .rel _ _ (.inr q₂)
            · simp [v₃, m₆, m₇, hne']
          · rw [out τ (away ha ha')]
      · rw [out τ fun _ => ⟨inr_ne_inl, inr_ne_inl⟩]
  · show D.localSetoid _ τ x (if _ then _ else _)
    split_ifs with h
    · rcases h with rfl | rfl | rfl | rfl
      exacts [(D.localSetoid _ τ).trans' tct tt₃,
        (D.localSetoid _ τ).trans' ((D.localSetoid _ τ).symm' t03)
          ((D.localSetoid _ τ).trans' tct tt₃),
        tt₃, (D.localSetoid _ τ).trans' ((D.localSetoid _ τ).symm' t₀₁) tt₃]
    · exact .refl _
  · split_ifs at h with hx
    · rcases hP _ h with h | h | h | h <;> simp [hne', m₆, m₇] at h
    · exact hx (hP _ h)

/-- The small circle of a bigon can be cut from either state that opens it at one end. -/
theorem IsBigon.exists_isCut (hk : D.IsBigon c d s t) (he : D.IsErasure {c, d} D' e)
    (hσc : c ∈ σ ↔ (s : ℕ) % 2 = 0) (hσd : d ∈ σ ↔ (t : ℕ) % 2 = 1) (hτ : c ∈ τ ↔ d ∈ τ) :
    ∃ φ, IsCut he.embedding σ τ (inl (c, s)) φ := by
  by_cases h : c ∈ τ ↔ (s : ℕ) % 2 = 0
  · exact ⟨_, hk.isCut he hσc hσd h (by rw [← hτ, h, hk.2.2.2])⟩
  have key : ∀ s : Fin 4, ((s + 1 : Fin 4) : ℕ) % 2 = ((s : ℕ) + 1) % 2 ∧
      ((s + 3 : Fin 4) : ℕ) % 2 = ((s : ℕ) + 1) % 2 := by decide
  obtain ⟨-, h₃⟩ := key s
  obtain ⟨h₁, -⟩ := key t
  have hpar := hk.2.2.2
  have he' : D.IsErasure {d, c} D' e := Finset.pair_comm c d ▸ he
  have hcut := hk.symm.isCut he' (σ := σ) (τ := τ)
    (by rw [hσd, h₁]; omega) (by rw [hσc, h₃]; omega)
    (by rw [← hτ, h₁]; by_cases hc : c ∈ τ <;> simp only [hc, true_iff, false_iff] at h ⊢ <;> omega)
    (by rw [h₃]; by_cases hc : c ∈ τ <;> simp only [hc, true_iff, false_iff] at h ⊢ <;> omega)
  refine ⟨_, hcut.of_rel (.trans _ _ _ (.rel _ _ (.inl hk.edge_right))
    (.rel _ _ (.inr (localPartner_of_iff_even he'.exists_embedding_iff
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self c)) (s := s) hσc).2.1)))⟩

end Bigon

end Canon.UnorientedVirtualTangleDiagram
