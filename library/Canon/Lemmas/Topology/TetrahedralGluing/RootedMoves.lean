/-
Gluings with chosen root vertices along the four moves.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.ConeLinks
import Canon.Lemmas.Topology.TetrahedralGluing.Linked

/-!
# Rooted gluings

A rooted gluing has a set of root vertices, such as the ideal ones; every other vertex is
spherical and is linked to a root, and no edge is reversed.  Relabellings, 2–3 moves and 1–4 moves
among several tetrahedra carry the roots along, the new point of a 1–4 move being no root, and
keep these properties in both directions.
-/

open Equiv

namespace TetrahedralGluing

variable {σ σ' τ : Type}

/-- A gluing of several tetrahedra with roots: the other vertices are spherical and linked to
roots, and no edge is reversed. -/
structure IsRooted (K : TetrahedralGluing σ) (S : Set K.EndPair) : Prop where
  /-- Finitely many tetrahedra. -/
  finite : Finite σ
  /-- More than one tetrahedron. -/
  nontrivial : Nontrivial σ
  /-- No edge is reversed. -/
  noReversedEdge : K.HasNoReversedEdge
  /-- Roots are vertices. -/
  isVertex : ∀ r ∈ S, K.tail r = r
  /-- The other vertices are spherical. -/
  spherical : ∀ v, K.tail v = v → v ∉ S → K.IsSphericalVertex v
  /-- Every vertex is linked to a root. -/
  exists_root : ∀ c, ∃ r ∈ S, K.Linked (K.cornerClass c) r

/-- A vertex is the class of a corner. -/
theorem exists_cornerClass {K : TetrahedralGluing σ} {v : K.EndPair} (h : K.tail v = v) :
    ∃ c, K.cornerClass c = v := by
  obtain ⟨⟨t, i, j⟩, rfl⟩ := K.exists_endPair v
  exact ⟨(t, i), h⟩

/-- The corner classes are vertices. -/
theorem tail_cornerClass (K : TetrahedralGluing σ) (c : σ × Fin 4) :
    K.tail (K.cornerClass c) = K.cornerClass c :=
  rfl

/-- A gluing with its roots. -/
abbrev Rooted : Type 1 :=
  Σ σ : Type, (K : TetrahedralGluing σ) × Set K.EndPair

/-- One move of rooted gluings. -/
inductive RootedStep : Rooted → Rooted → Prop
  /-- The tetrahedra and their corners are renamed. -/
  | relabel {σ σ' : Type} (K : TetrahedralGluing σ) (S : Set K.EndPair) (e : σ ≃ σ')
      (π : σ → Perm (Fin 4)) :
      RootedStep ⟨σ, K, S⟩ ⟨σ', K.relabel e π, K.relabelEndPair e π '' S⟩
  /-- A 2–3 move. -/
  | move {τ : Type} (C : Context τ (Fin 2 × Fin 3))
      (S : Set (Patch.twoBipyramid.assemble C).EndPair) :
      RootedStep ⟨_, Patch.twoBipyramid.assemble C, S⟩
        ⟨_, Patch.threeBipyramid.assemble C, Patch.bipyramidReplacement.oldClass C '' S⟩
  /-- A 1–4 move at one of several tetrahedra. -/
  | cone {τ : Type} [Nonempty τ] (C : Context τ (Fin 4))
      (S : Set (Patch.tetrahedron.assemble C).EndPair) :
      RootedStep ⟨_, Patch.tetrahedron.assemble C, S⟩
        ⟨_, Patch.coneTetrahedra.assemble C, Patch.coneReplacement.oldClass C '' S⟩

/-- Rooted gluings joined by the moves in either direction. -/
def RootedEquivalent : Rooted → Rooted → Prop :=
  Relation.EqvGen RootedStep

section Replace

variable {α α' B ι : Type} [DecidableEq α] [Fintype α] [Fintype α'] [Fintype ι]
  {P : Patch α B} {Q : Patch α' B} {Rep : Patch.Replacement P Q ι} (C : Context τ B)
  (hm : Rep.merged = []) (T : Patch.Replacement.Tally Rep) (hT : ∀ r, T.surplus r = 0)
  (hP : ∀ c c' : α × Fin 4, (P.assemble C).Linked ((P.assemble C).cornerClass (.inr c.1, c.2))
    ((P.assemble C).cornerClass (.inr c'.1, c'.2)))
  (hQ : ∀ d d' : α' × Fin 4, (Q.assemble C).Linked ((Q.assemble C).cornerClass (.inr d.1, d.2))
    ((Q.assemble C).cornerClass (.inr d'.1, d'.2)))

include hm T hT hQ in
/-- A balanced replacement keeps rooted gluings, the new vertices being spherical. -/
theorem IsRooted.replace [Finite τ] [Nontrivial (τ ⊕ α')] [Nonempty α]
    (hnew : ∀ k, IsVertexPair (Rep.extra k) →
      (Q.assemble C).IsSphericalVertex (Rep.transfer C (.inr k)))
    {S : Set (P.assemble C).EndPair} (h : (P.assemble C).IsRooted S) :
    (Q.assemble C).IsRooted (Rep.oldClass C '' S) := by
  let := Fintype.ofFinite τ
  refine ⟨inferInstance, ‹_›, (Rep.hasNoReversedEdge_iff C).2 h.noReversedEdge, ?_, ?_, ?_⟩
  · rintro _ ⟨r, hr, rfl⟩
    exact (Rep.transfer_inl_isVertex C r).2 (h.isVertex r hr)
  · intro w hw hwS
    obtain ⟨u | k, rfl⟩ := Rep.transfer_surjective C w
    · have hu := (Rep.transfer_inl_isVertex C u).1 hw
      rw [isSphericalVertex_iff_deficit]
      change (Q.assemble C).deficit (Rep.oldClass C u) = -4
      rw [T.deficit_oldClass C hm hT u hu, ← isSphericalVertex_iff_deficit]
      exact h.spherical u hu fun hS => hwS ⟨u, hS, rfl⟩
    · exact hnew k ((Rep.transfer_inr_isVertex C k).1 hw)
  · have hold : ∀ c, ∃ r ∈ Rep.oldClass C '' S,
        (Q.assemble C).Linked (Rep.oldClass C ((P.assemble C).cornerClass c)) r := fun c => by
      obtain ⟨r, hr, hl⟩ := h.exists_root c
      exact ⟨_, ⟨r, hr, rfl⟩, hl.oldClass C hQ⟩
    rintro ⟨t | d, i⟩
    · exact hold (.inl t, i)
    · obtain ⟨a⟩ := ‹Nonempty α›
      obtain ⟨r, hr, hl⟩ := hold (.inr a, 0)
      obtain ⟨d', hd'⟩ := exists_oldClass_patchCorner (Rep := Rep) C (a, 0)
      exact ⟨r, hr, .trans _ _ _ (hQ (d, i) d') (hd' ▸ hl)⟩

include hm T hT hP in
/-- A balanced replacement comes from a rooted gluing if it gives one. -/
theorem IsRooted.of_replace [Finite τ] [Nontrivial (τ ⊕ α)] [Nonempty α]
    {S : Set (P.assemble C).EndPair} (h : (Q.assemble C).IsRooted (Rep.oldClass C '' S)) :
    (P.assemble C).IsRooted S := by
  let := Fintype.ofFinite τ
  have hinj := Rep.oldClass_injective C hm
  refine ⟨inferInstance, ‹_›, (Rep.hasNoReversedEdge_iff C).1 h.noReversedEdge, ?_, ?_, ?_⟩
  · intro r hr
    exact (Rep.transfer_inl_isVertex C r).1 (h.isVertex _ ⟨r, hr, rfl⟩)
  · intro v hv hvS
    rw [isSphericalVertex_iff_deficit, ← T.deficit_oldClass C hm hT v hv,
      ← isSphericalVertex_iff_deficit]
    exact h.spherical _ ((Rep.transfer_inl_isVertex C v).2 hv) fun ⟨r, hr, he⟩ =>
      hvS (hinj he ▸ hr)
  · intro c
    have hv := (Rep.transfer_inl_isVertex C ((P.assemble C).cornerClass c)).2 rfl
    obtain ⟨c', hc'⟩ := exists_cornerClass hv
    obtain ⟨_, ⟨r, hr, rfl⟩, hl⟩ := h.exists_root c'
    obtain ⟨a⟩ := ‹Nonempty α›
    refine ⟨r, hr, Linked.of_oldClass (Rep := Rep) C hm T hP (a, 0) ?_⟩
    rw [hc'] at hl
    exact hl

end Replace

open Patch

/-- The new point of a 1–4 move is spherical. -/
theorem isSphericalVertex_coneCentre (C : Context τ (Fin 4)) :
    (coneTetrahedra.assemble C).IsSphericalVertex (coneReplacement.transfer C (.inr none)) := by
  classical
  set w := coneReplacement.transfer C (.inr none)
  have hcentre : ∀ a : Fin 4, (coneTetrahedra.assemble C).cornerClass (.inr a, a) = w := by
    have key : ∀ a : Fin 4, coneTetrahedra.InnerNear 4 (a, a, a) (0, 0, 0) := by decide +kernel
    exact fun a => (key a).innerPair_eq C
  have corners : ∀ c, (coneTetrahedra.assemble C).cornerClass c = w ↔
      ∃ a : Fin 4, c = (.inr a, a) := by
    refine fun c => ⟨fun h => ?_, fun ⟨a, ha⟩ => ha ▸ hcentre a⟩
    obtain ⟨t | a, i⟩ := c
    · exact absurd h.symm (coneReplacement.transfer_inr_ne_inl C none
        ((tetrahedron.assemble C).cornerClass (.inl t, i)))
    · refine ⟨a, ?_⟩
      by_contra hne
      have hia : i ≠ a := fun e => hne (by rw [e])
      rcases hl : coneTally.label (a, i) with _ | r
      · simp [coneTally, hia] at hl
      · exact coneReplacement.transfer_inr_ne_inl C none
          ((tetrahedron.assemble C).cornerClass (.inr r.1, r.2))
          (h.symm.trans ((coneTally.label_near (a, i) r hl).innerPair_eq C).symm)
  have key : ∀ u, (coneTetrahedra.assemble C).tail (coneReplacement.transfer C u) = w ∧
      coneReplacement.transfer C u ≠ w ↔ ∃ c : Fin 4, u = .inr (some (c, true)) := by
    rintro (u | k)
    · simp only [reduceCtorEq, exists_false, iff_false, not_and]
      intro h
      rw [coneReplacement.tail_transfer_inl] at h
      exact absurd h.symm (coneReplacement.transfer_inr_ne_inl C none _)
    · rcases k with _ | ⟨c, b⟩
      · simp [w]
      · cases b
        · simp only [Sum.inr.injEq, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true,
            and_false, exists_false, iff_false, not_and]
          intro h
          have := (coneTally.tail_near (some (c, false)) (0, c) rfl).2.innerPair_eq C
          exact absurd (h.symm.trans this.symm) (coneReplacement.transfer_inr_ne_inl C none
            ((tetrahedron.assemble C).cornerClass (.inr 0, c)))
        · refine iff_of_true ⟨?_, fun h => ?_⟩ ⟨c, rfl⟩
          · exact hcentre (c + 1)
          · have := coneReplacement.transfer_injective C rfl (a₁ := .inr (some (c, true)))
              (a₂ := .inr none) h
            simp at this
  have hc : Nat.card ((coneTetrahedra.assemble C).CornerAt w) = 4 := by
    refine (Nat.card_congr (Equiv.subtypeEquivRight corners)).trans ?_
    rw [Nat.card_congr (Equiv.ofBijective
      (fun a : Fin 4 => (⟨((.inr a : τ ⊕ Fin 4), a), a, rfl⟩ :
        {c : (τ ⊕ Fin 4) × Fin 4 // ∃ a : Fin 4, c = (.inr a, a)})) ⟨?_, ?_⟩).symm, Nat.card_fin]
    · intro a b h
      simpa using congrArg (fun x => x.1.2) h
    · rintro ⟨c, a, rfl⟩
      exact ⟨a, rfl⟩
  have he : Nat.card ((coneTetrahedra.assemble C).EdgeFrom w) = 4 := by
    rw [Nat.card_congr (Equiv.ofBijective
      (fun c : Fin 4 => (⟨coneReplacement.transfer C (.inr (some (c, true))),
        (key _).2 ⟨c, rfl⟩⟩ : (coneTetrahedra.assemble C).EdgeFrom w)) ⟨?_, ?_⟩).symm, Nat.card_fin]
    · intro a b h
      have h' : coneReplacement.transfer C (.inr (some (a, true))) =
          coneReplacement.transfer C (.inr (some (b, true))) := congrArg Subtype.val h
      simpa using coneReplacement.transfer_injective C rfl h'
    · rintro ⟨e, he⟩
      obtain ⟨u, rfl⟩ := coneReplacement.transfer_surjective C e
      obtain ⟨c, rfl⟩ := (key u).1 he
      exact ⟨c, rfl⟩
  rw [IsSphericalVertex, hc, he]

/-- Each step keeps rooted gluings, in both directions. -/
theorem RootedStep.isRooted_iff {X Y : Rooted} (h : RootedStep X Y) :
    X.2.1.IsRooted X.2.2 ↔ Y.2.1.IsRooted Y.2.2 := by
  have two : ∀ {τ : Type} (C : Context τ (Fin 2 × Fin 3)) (c c' : Fin 2 × Fin 4),
      (twoBipyramid.assemble C).Linked ((twoBipyramid.assemble C).cornerClass (.inr c.1, c.2))
        ((twoBipyramid.assemble C).cornerClass (.inr c'.1, c'.2)) := by
    intro τ C c c'
    have h0 : (twoBipyramid.assemble C).cornerClass (.inr 1, 0) =
        (twoBipyramid.assemble C).cornerClass (.inr 0, 0) := by
      have key : twoBipyramid.InnerNear 2 (1, 0, 0) (0, 0, 0) := by decide +kernel
      exact key.innerPair_eq C
    have hh : ∀ d : Fin 2 × Fin 4, (twoBipyramid.assemble C).Linked
        ((twoBipyramid.assemble C).cornerClass (.inr d.1, d.2))
        ((twoBipyramid.assemble C).cornerClass (.inr 0, 0)) := by
      rintro ⟨i, a⟩
      fin_cases i
      · exact linked_cornerClass _ _ _ _
      · exact h0 ▸ linked_cornerClass _ _ _ _
    exact .trans _ _ _ (hh c) (.symm _ _ (hh c'))
  have three : ∀ {τ : Type} (C : Context τ (Fin 2 × Fin 3)) (c c' : Fin 3 × Fin 4),
      (threeBipyramid.assemble C).Linked ((threeBipyramid.assemble C).cornerClass (.inr c.1, c.2))
        ((threeBipyramid.assemble C).cornerClass (.inr c'.1, c'.2)) := by
    intro τ C c c'
    have h3 : ∀ k : Fin 3, (threeBipyramid.assemble C).cornerClass (.inr k, 3) =
        (threeBipyramid.assemble C).cornerClass (.inr 0, 3) := by
      have key : ∀ k : Fin 3, threeBipyramid.InnerNear 2 (k, 3, 3) (0, 3, 3) := by decide +kernel
      exact fun k => (key k).innerPair_eq C
    have hh : ∀ d : Fin 3 × Fin 4, (threeBipyramid.assemble C).Linked
        ((threeBipyramid.assemble C).cornerClass (.inr d.1, d.2))
        ((threeBipyramid.assemble C).cornerClass (.inr 0, 3)) := fun d =>
      h3 d.1 ▸ linked_cornerClass _ _ _ _
    exact .trans _ _ _ (hh c) (.symm _ _ (hh c'))
  cases h with
  | @relabel σ σ' K S e π =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := h.finite
      have := h.nontrivial
      let := Fintype.ofFinite σ
      let := Fintype.ofEquiv σ e
      refine ⟨Finite.of_equiv _ e, e.injective.nontrivial,
        (K.isIso_relabel e π).hasNoReversedEdge h.noReversedEdge, ?_, ?_, ?_⟩
      · rintro _ ⟨r, hr, rfl⟩
        rw [tail_relabelEndPair, h.isVertex r hr]
      · intro w hw hwS
        obtain ⟨v, rfl⟩ := (K.relabelEndPair e π).surjective w
        rw [tail_relabelEndPair] at hw
        rw [isSphericalVertex_iff_deficit, deficit_relabel, ← isSphericalVertex_iff_deficit]
        exact h.spherical v ((K.relabelEndPair e π).injective hw) fun hv => hwS ⟨v, hv, rfl⟩
      · rintro ⟨t, i⟩
        obtain ⟨t, rfl⟩ := e.surjective t
        obtain ⟨i, rfl⟩ := (π t).surjective i
        obtain ⟨r, hr, hl⟩ := h.exists_root (t, i)
        exact ⟨_, ⟨r, hr, rfl⟩, cornerClass_relabel K e π (t, i) ▸ hl.relabel e π⟩
    · have := h.finite
      have := h.nontrivial
      let := Fintype.ofFinite σ'
      let := Fintype.ofEquiv σ' e.symm
      refine ⟨Finite.of_equiv _ e.symm, e.symm.injective.nontrivial, ?_, ?_, ?_, ?_⟩
      · exact (K.isIso_relabel e π).symm.hasNoReversedEdge h.noReversedEdge
      · intro r hr
        exact (K.relabelEndPair e π).injective
          ((K.tail_relabelEndPair e π r).symm.trans (h.isVertex _ ⟨r, hr, rfl⟩))
      · intro v hv hvS
        rw [isSphericalVertex_iff_deficit, ← deficit_relabel K e π,
          ← isSphericalVertex_iff_deficit]
        exact h.spherical _ (by rw [tail_relabelEndPair, hv]) fun ⟨r, hr, he⟩ =>
          hvS ((K.relabelEndPair e π).injective he ▸ hr)
      · intro c
        obtain ⟨_, ⟨r, hr, rfl⟩, hl⟩ := h.exists_root (e c.1, π c.1 c.2)
        exact ⟨r, hr, (K.linked_relabel_iff e π _ _).1 hl⟩
  | @move τ C S =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have : Finite (τ ⊕ Fin 2) := h.finite
      have : Finite τ := Finite.of_injective _ (Sum.inl_injective (β := Fin 2))
      have : Nontrivial (τ ⊕ Fin 3) := Sum.inr_injective.nontrivial
      refine h.replace C rfl bipyramidTally bipyramidTally_surplus (three C) fun k hk => ?_
      exact absurd hk (by revert k; decide +kernel)
    · have : Finite (τ ⊕ Fin 3) := h.finite
      have : Finite τ := Finite.of_injective _ (Sum.inl_injective (β := Fin 3))
      have : Nontrivial (τ ⊕ Fin 2) := Sum.inr_injective.nontrivial
      exact h.of_replace C rfl bipyramidTally bipyramidTally_surplus (two C)
  | @cone τ _ C S =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have : Finite (τ ⊕ Fin 1) := h.finite
      have : Finite τ := Finite.of_injective _ (Sum.inl_injective (β := Fin 1))
      have : Nontrivial (τ ⊕ Fin 4) := Sum.inr_injective.nontrivial
      refine h.replace C rfl coneTally coneTally_surplus (fun d d' => ?_) fun k hk => ?_
      · have h01 : ∀ a : Fin 4, ∃ c, (coneTetrahedra.assemble C).cornerClass (.inr a, c) =
            coneReplacement.transfer C (.inr none) := by
          have key : ∀ a : Fin 4, coneTetrahedra.InnerNear 4 (a, a, a) (0, 0, 0) := by
            decide +kernel
          exact fun a => ⟨a, (key a).innerPair_eq C⟩
        have hh : ∀ d : Fin 4 × Fin 4, (coneTetrahedra.assemble C).Linked
            ((coneTetrahedra.assemble C).cornerClass (.inr d.1, d.2))
            (coneReplacement.transfer C (.inr none)) := fun d => by
          obtain ⟨c, hc⟩ := h01 d.1
          exact hc ▸ linked_cornerClass _ _ _ _
        exact .trans _ _ _ (hh d) (.symm _ _ (hh d'))
      · obtain rfl : k = none := by
          revert k
          decide +kernel
        exact isSphericalVertex_coneCentre C
    · have : Finite (τ ⊕ Fin 4) := h.finite
      have : Finite τ := Finite.of_injective _ (Sum.inl_injective (β := Fin 4))
      have : Nontrivial (τ ⊕ Fin 1) :=
        ⟨⟨.inl (Classical.arbitrary τ), .inr 0, Sum.inl_ne_inr⟩⟩
      refine h.of_replace C rfl coneTally coneTally_surplus fun c c' => ?_
      rw [Subsingleton.elim c'.1 c.1]
      exact linked_cornerClass _ _ _ _

/-- Rooted gluings joined by moves are all rooted if one is. -/
theorem RootedEquivalent.isRooted_iff {X Y : Rooted} (h : RootedEquivalent X Y) :
    X.2.1.IsRooted X.2.2 ↔ Y.2.1.IsRooted Y.2.2 := by
  induction h with
  | rel X Y h => exact h.isRooted_iff
  | refl X => rfl
  | symm X Y _ ih => exact ih.symm
  | trans X Y Z _ _ ih ih' => exact ih.trans ih'

end TetrahedralGluing
