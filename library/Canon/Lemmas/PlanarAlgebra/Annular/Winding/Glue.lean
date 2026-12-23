import Canon.Lemmas.PlanarAlgebra.Annular.Winding.Fold

/-!
# Gluing annuli through their windings

Two pairings with windings are glued along the middle points.  Gluing is associative, also in
the numbers of closed curves of either kind.
-/

namespace AnnularTL.Winding

section Compose

open Sum

variable {l m p q : ℕ}

/-- The disjoint union of two pairings with windings. -/
def joinArcs {A B : Type*} (a : A → A × ℤ) (b : B → B × ℤ) : A ⊕ B → (A ⊕ B) × ℤ :=
  Sum.elim (fun x => pushArc inl (a x)) (fun x => pushArc inr (b x))

/-- The pairs glued when the outer points of one annulus meet the inner points of the next. -/
def midPairs (l m p : ℕ) :
    List (((Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)) × ((Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p))) :=
  (List.finRange m).map fun j => (inl (inr j), inr (inl j))

/-- The pairing on the outside of two glued annuli, with the two counts of closed curves. -/
def glue (a : Fin l ⊕ Fin m → (Fin l ⊕ Fin m) × ℤ) (b : Fin m ⊕ Fin p → (Fin m ⊕ Fin p) × ℤ) :
    (Fin l ⊕ Fin p → (Fin l ⊕ Fin p) × ℤ) × ℕ × ℕ :=
  let s := glueList (joinArcs a b, 0, 0) (midPairs l m p)
  (fun x => pushArc (Sum.elim (Sum.elim inl fun _ => x) (Sum.elim (fun _ => x) inr))
    (s.1 (Sum.map inl inr x)), s.2)

/-- A disjoint union of pairings without fixed points has none. -/
theorem isPartial_joinArcs {A B : Type*} [DecidableEq A] [DecidableEq B] {a : A → A × ℤ}
    {b : B → B × ℤ} (ha : IsPartial a ∅) (hb : IsPartial b ∅) : IsPartial (joinArcs a b) ∅ := by
  constructor
  · rintro (x | x)
    · simp [joinArcs, pushArc, ha.symm]
    · simp [joinArcs, pushArc, hb.symm]
  · rintro (x | x)
    · simpa [joinArcs, pushArc] using ha.fixed x
    · simpa [joinArcs, pushArc] using hb.fixed x

/-- The glued points are the middle points on either side. -/
theorem mem_ends_midPairs {x : (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)} :
    x ∈ ends (midPairs l m p) ↔ ∃ j, x = inl (inr j) ∨ x = inr (inl j) := by
  simp [ends, midPairs]

/-- Each middle point is glued once. -/
theorem nodup_ends_midPairs : (ends (midPairs l m p)).Nodup := by
  simp only [ends, midPairs, List.flatMap_map]
  rw [List.nodup_flatMap]
  refine ⟨fun x _ => by simp, List.Pairwise.imp ?_ (List.nodup_finRange m)⟩
  intro i j hij
  simp [Function.onFun, List.disjoint_left, hij]

/-- The middle points are those that come from no outside point. -/
theorem mem_middle_iff {x : (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)} :
    (∃ j, x = inl (inr j) ∨ x = inr (inl j)) ↔ ∀ y, x ≠ Sum.map inl inr y := by
  rcases x with (i | j) | (j | k)
  · simp
  · simp
  · simp
  · simp

/-- After gluing, the fixed points are the middle points. -/
theorem isPartial_glueList_mid {a : Fin l ⊕ Fin m → (Fin l ⊕ Fin m) × ℤ}
    {b : Fin m ⊕ Fin p → (Fin m ⊕ Fin p) × ℤ} (ha : IsPartial a ∅) (hb : IsPartial b ∅) :
    IsPartial (glueList (joinArcs a b, 0, 0) (midPairs l m p)).1
      {x | ∃ j, x = inl (inr j) ∨ x = inr (inl j)} := by
  have := (isPartial_joinArcs ha hb).glueList (l := midPairs l m p) nodup_ends_midPairs
    (fun x _ => by simp) 0 0
  convert this using 1
  ext x
  simp only [Set.mem_union, Set.mem_empty_iff_false, false_or]
  exact mem_ends_midPairs.symm

/-- The glued pairing of the disjoint union, at an outside point, is the pairing `glue`. -/
theorem glue_spec {a : Fin l ⊕ Fin m → (Fin l ⊕ Fin m) × ℤ}
    {b : Fin m ⊕ Fin p → (Fin m ⊕ Fin p) × ℤ} (ha : IsPartial a ∅) (hb : IsPartial b ∅)
    (x : Fin l ⊕ Fin p) :
    (glueList (joinArcs a b, 0, 0) (midPairs l m p)).1 (Sum.map inl inr x) =
      pushArc (Sum.map inl inr) ((glue a b).1 x) := by
  have h := isPartial_glueList_mid ha hb
  have h1 := h.symm (Sum.map inl inr x)
  have h2 := h.fixed ((glueList (joinArcs a b, 0, 0) (midPairs l m p)).1 (Sum.map inl inr x)).1
  simp only [glue]
  generalize (glueList (joinArcs a b, 0, 0) (midPairs l m p)).1 = F at *
  generalize hv : F (Sum.map inl inr x) = v at *
  obtain ⟨v, w⟩ := v
  rcases v with (i | j) | (j | k)
  · rfl
  · exfalso
    rw [h1] at h2
    have := h2.2 ⟨j, Or.inl rfl⟩
    cases x <;> simp at this
  · exfalso
    rw [h1] at h2
    have := h2.2 ⟨j, Or.inr rfl⟩
    cases x <;> simp at this
  · rfl

/-- Gluing two annuli gives a pairing without fixed points. -/
theorem isPartial_glue {a : Fin l ⊕ Fin m → (Fin l ⊕ Fin m) × ℤ}
    {b : Fin m ⊕ Fin p → (Fin m ⊕ Fin p) × ℤ} (ha : IsPartial a ∅) (hb : IsPartial b ∅) :
    IsPartial (glue a b).1 ∅ := by
  have h := isPartial_glueList_mid ha hb
  have hg : Function.Injective (Sum.map (inl : Fin l → Fin l ⊕ Fin m) (inr : Fin p → Fin m ⊕ Fin p)) :=
    Sum.map_injective.2 ⟨inl_injective, inr_injective⟩
  constructor
  · intro x
    have h1 := h.symm (Sum.map inl inr x)
    rw [glue_spec ha hb, pushArc, glue_spec ha hb] at h1
    simp only [pushArc, Prod.ext_iff] at h1 ⊢
    exact ⟨hg h1.1, h1.2⟩
  · intro x
    have h1 := (h.fixed (Sum.map inl inr x))
    rw [glue_spec ha hb, pushArc, hg.eq_iff] at h1
    rw [h1]
    simp only [Set.mem_ofPred_eq, mem_middle_iff, Set.mem_empty_iff_false, iff_false]
    exact fun h => h x rfl

/-- Gluing three annuli is associative, in the pairing and in both counts of closed curves. -/
theorem glue_assoc {a : Fin l ⊕ Fin m → (Fin l ⊕ Fin m) × ℤ}
    {b : Fin m ⊕ Fin p → (Fin m ⊕ Fin p) × ℤ} {c : Fin p ⊕ Fin q → (Fin p ⊕ Fin q) × ℤ}
    (ha : IsPartial a ∅) (hb : IsPartial b ∅) (hc : IsPartial c ∅) :
    (glue (glue a b).1 c).1 = (glue a (glue b c).1).1 ∧
      (glue a b).2 + (glue (glue a b).1 c).2 = (glue b c).2 + (glue a (glue b c).1).2 := by
  let σ : ((Fin l ⊕ Fin m) ⊕ ((Fin m ⊕ Fin p) ⊕ (Fin p ⊕ Fin q))) → ((Fin l ⊕ Fin m) ⊕ ((Fin m ⊕ Fin p) ⊕ (Fin p ⊕ Fin q))) × ℤ := joinArcs a (joinArcs b c)
  let gab : (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p) → ((Fin l ⊕ Fin m) ⊕ ((Fin m ⊕ Fin p) ⊕ (Fin p ⊕ Fin q))) := Sum.map id inl
  let gbc : (Fin m ⊕ Fin p) ⊕ (Fin p ⊕ Fin q) → ((Fin l ⊕ Fin m) ⊕ ((Fin m ⊕ Fin p) ⊕ (Fin p ⊕ Fin q))) := inr
  let gL : (Fin l ⊕ Fin p) ⊕ (Fin p ⊕ Fin q) → ((Fin l ⊕ Fin m) ⊕ ((Fin m ⊕ Fin p) ⊕ (Fin p ⊕ Fin q))) :=
    Sum.elim (Sum.elim (fun i => inl (inl i)) (fun k => inr (inl (inr k)))) (fun u => inr (inr u))
  let gR : (Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin q) → ((Fin l ⊕ Fin m) ⊕ ((Fin m ⊕ Fin p) ⊕ (Fin p ⊕ Fin q))) :=
    Sum.elim inl (Sum.elim (fun j => inr (inl (inl j))) (fun t => inr (inr (inr t))))
  let L1 : List (((Fin l ⊕ Fin m) ⊕ ((Fin m ⊕ Fin p) ⊕ (Fin p ⊕ Fin q))) × ((Fin l ⊕ Fin m) ⊕ ((Fin m ⊕ Fin p) ⊕ (Fin p ⊕ Fin q)))) := (midPairs l m p).map (Prod.map gab gab)
  let L2 : List (((Fin l ⊕ Fin m) ⊕ ((Fin m ⊕ Fin p) ⊕ (Fin p ⊕ Fin q))) × ((Fin l ⊕ Fin m) ⊕ ((Fin m ⊕ Fin p) ⊕ (Fin p ⊕ Fin q)))) := (midPairs m p q).map (Prod.map gbc gbc)
  have hab : Function.Injective gab := Sum.map_injective.2 ⟨Function.injective_id, inl_injective⟩
  have hbc : Function.Injective gbc := inr_injective
  have hL : Function.Injective gL := by
    rintro ((i | k) | u) ((i' | k') | u') h <;> simp_all [gL]
  have hR : Function.Injective gR := by
    rintro (u | (j | t)) (u' | (j' | t')) h <;> simp_all [gR]
  have eL : L2 = (midPairs l p q).map (Prod.map gL gL) := by
    simp [L2, midPairs, Function.comp_def, gL, gbc]
  have eR : L1 = (midPairs l m q).map (Prod.map gR gR) := by
    simp [L1, midPairs, Function.comp_def, gR, gab]
  have hσ : IsPartial σ ∅ := isPartial_joinArcs ha (isPartial_joinArcs hb hc)
  have hnd : (ends (L1 ++ L2)).Nodup := by
    have e1 : ends L1 = (ends (midPairs l m p)).map gab := by
      simp [ends, L1, List.flatMap_map, List.map_flatMap, Function.comp_def]
    have e2 : ends L2 = (ends (midPairs m p q)).map gbc := by
      simp [ends, L2, List.flatMap_map, List.map_flatMap, Function.comp_def]
    rw [ends_append, List.nodup_append', e1, e2]
    refine ⟨nodup_ends_midPairs.map hab, nodup_ends_midPairs.map hbc, ?_⟩
    intro z hz hz'
    simp only [List.mem_map, mem_ends_midPairs] at hz hz'
    obtain ⟨_, ⟨j, rfl | rfl⟩, rfl⟩ := hz <;> obtain ⟨_, ⟨k, rfl | rfl⟩, h⟩ := hz' <;>
      simp [gab, gbc] at h
  have main : glueList (σ, 0, 0) (L1 ++ L2) = glueList (σ, 0, 0) (L2 ++ L1) :=
    glueList_perm List.perm_append_comm hσ hnd (fun _ _ => by simp) 0 0
  obtain ⟨a1, a2, a3⟩ := glueList_map (σ := σ) (τ := joinArcs a b) hab
    (by rintro (x | x) <;> rfl) (midPairs l m p) 0 0
  have hA : ∀ v, (glueList (σ, 0, 0) L1).1 (gL v) = pushArc gL (joinArcs (glue a b).1 c v) := by
    rintro (x | u)
    · rw [show gL (inl x) = gab (Sum.map inl inr x) by rcases x with x | x <;> rfl, a1,
        glue_spec ha hb]
      simp only [joinArcs, Sum.elim_inl, pushArc]
      rcases ((glue a b).1 x).1 with t | t <;> rfl
    · rw [show gL (inr u) = inr (inr u) from rfl, a3]
      · rfl
      · rintro ⟨v | v, h⟩ <;> simp [gab] at h
      · rintro ⟨v | v, h⟩ <;> simp [gab, σ, joinArcs, pushArc] at h
  obtain ⟨b1, b2, -⟩ := glueList_map (σ := (glueList (σ, 0, 0) L1).1)
    (τ := joinArcs (glue a b).1 c) hL hA (midPairs l p q)
    (glue a b).2.1 (glue a b).2.2
  obtain ⟨c1, c2, c3⟩ := glueList_map (σ := σ) (τ := joinArcs b c) hbc
    (fun _ => rfl) (midPairs m p q) 0 0
  have hB : ∀ v, (glueList (σ, 0, 0) L2).1 (gR v) = pushArc gR (joinArcs a (glue b c).1 v) := by
    rintro (u | x)
    · rw [show gR (inl u) = inl u from rfl, c3]
      · rfl
      · rintro ⟨v, h⟩; simp [gbc] at h
      · rintro ⟨v, h⟩; simp [gbc, σ, joinArcs, pushArc] at h
    · rw [show gR (inr x) = gbc (Sum.map inl inr x) by rcases x with x | x <;> rfl, c1,
        glue_spec hb hc]
      simp only [joinArcs, Sum.elim_inr, pushArc]
      rcases ((glue b c).1 x).1 with t | t <;> rfl
  obtain ⟨d1, d2, -⟩ := glueList_map (σ := (glueList (σ, 0, 0) L2).1)
    (τ := joinArcs a (glue b c).1) hR hB (midPairs l m q)
    (glue b c).2.1 (glue b c).2.2
  have sL : ((glueList (σ, 0, 0) L1).1, (glue a b).2.1, (glue a b).2.2) = glueList (σ, 0, 0) L1 := by
    exact Prod.ext rfl a2.symm
  have sR : ((glueList (σ, 0, 0) L2).1, (glue b c).2.1, (glue b c).2.2) = glueList (σ, 0, 0) L2 := by
    exact Prod.ext rfl c2.symm
  rw [← eL, sL, ← glueList_append] at b1 b2
  rw [← eR, sR, ← glueList_append, ← main] at d1 d2
  refine ⟨funext fun x => ?_, ?_⟩
  · have e1 := b1 (Sum.map inl inr x)
    have e2 := d1 (Sum.map inl inr x)
    rw [show gR (Sum.map inl inr x) = gL (Sum.map inl inr x) by rcases x with x | x <;> rfl] at e2
    rw [e1] at e2
    rw [glueList_counts_add] at e2
    conv at e2 => rhs; rw [glueList_counts_add]
    rw [glue_spec (isPartial_glue ha hb) hc, glue_spec ha (isPartial_glue hb hc)] at e2
    simp only [pushArc, Prod.ext_iff] at e2 ⊢
    refine ⟨?_, e2.2⟩
    have := e2.1
    revert this
    rcases ((glue (glue a b).1 c).1 x).1 with t | t <;>
      rcases ((glue a (glue b c).1).1 x).1 with t' | t' <;> simp [gL, gR]
  · have e := b2.symm.trans d2
    rw [glueList_counts_add] at e
    conv at e => rhs; rw [glueList_counts_add]
    exact e

end Compose

end AnnularTL.Winding
