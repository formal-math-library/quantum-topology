/-
The preimage of a marked surface under a map given by walks, as a surface of a complex of cells.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.RimWalks

/-!
# The preimage of a marked surface

A map of a complex of cells is given by walks.  The preimage of a two-sided marked surface has a
point for every crossing of the walk of a dart; in every region the walk round the rim is null, so
its crossings are paired by arcs that do not cross, each with a walk in the marked surface.  The
preimage has a coorientation and a split map to the marked surface.

## Main results

* `PatternedComplex.exists_pattern_of_walks`: the preimage.

This file contains auxiliary lemmas only.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function LowDimensionalTopology.Tower StateCircles

variable {C : PatternedComplex} {V : Type*} {F : V → V → V → Prop} {X : V → V → Prop}
  {pos : V → V → Prop} {L A : ℕ} {f : C.Vertex → V} {π : C.Vertex → C.Vertex → List V}

variable (hπ : IsWalkMap C.CellFill F L A f π)
include hπ

variable (hX : IsMarking F X) (hedge : ∀ a b, X a b → F a a b)
  (hrev : ∀ a b, π b a = (π a b).reverse)
include hX hedge hrev

open Classical in
/-- **The preimage of a marked surface** under a map given by walks: a two-sided pattern with a
point for every crossing and a split map to the marked surface. -/
theorem exists_pattern_of_walks {Φ : ℕ → ℕ} (hmono : Monotone Φ)
    (hfill : ∀ {p q : V × V} {k k' : ℕ} {L R L' R' : List V}, SlideWalk F X p q k L R →
      SlideWalk F X p q k' L' R' → (∃ i, MovesWithin F i R R') →
      MovesWithin (offFaces F X) (Φ (k + k')) L L')
    (hswap : ∀ a b, X a b → (pos b a ↔ ¬ pos a b))
    (hside : ∀ p q, IsSlide F X p q → (pos p.1 p.2 ↔ pos q.1 q.2))
    (hcap : ∀ d, C.kind d = .cap → IsFlat X (dartWalk π d)) :
    let A₀ := (C.size + 2) * A
    ∃ (P : C.Pattern) (s : Point P.count → Bool) (r : Point P.count → V × V)
      (τ : Point P.count → List V), P.IsCoorientation s ∧
      (∀ d, P.count d = crossCount X π d) ∧
      Pattern.IsSplitMap F X pos f π
        (A₀ * (Φ A₀ + 5 * A₀ + 6) + 2 * (C.size * (L + 1)) + 12 * A₀ + 30 * (L + 2)) s r τ := by
  intro A₀
  set T₀ := A₀ * (Φ A₀ + 5 * A₀ + 6) + 2 * A₀ + 2 * (C.size * (L + 1)) with hT₀
  set B₀ := T₀ + 8 * A₀ + 4 * L + 20 with hB₀
  have hA : A ≤ A₀ := Nat.le_mul_of_pos_left A (by omega)
  -- walks backwards on the other darts
  have hflipw : ∀ d, dartWalk π (C.flip d) = (dartWalk π d).reverse := fun d => by
    rw [dartWalk, C.flip_flip, hrev]
    rfl
  have hgluew : ∀ d, C.kind d = .glued → dartWalk π (C.glue d) = (dartWalk π d).reverse :=
    fun d hd => by
      have h := vertexOf_glue (C := C) (d := C.glue d) ((C.kind_glue d).trans hd)
      rw [C.glue_glue] at h
      rw [dartWalk, vertexOf_glue hd, ← h, hrev]
      rfl
  have hsymm : ∀ a b, X a b → X b a := fun _ _ => hX.symm
  have hcflip : ∀ d, crossCount X π (C.flip d) = crossCount X π d := fun d => by
    rw [crossCount, hflipw, length_cuts_reverse hsymm]
    rfl
  have hcglue : ∀ d, crossCount X π (C.glue d) = crossCount X π d := fun d => by
    by_cases hd : C.kind d = .glued
    · rw [crossCount, hgluew d hd, length_cuts_reverse hsymm]
      rfl
    · rw [C.glue_eq_self hd]
  set g := reversePoint C.glue C.glue_glue hcglue with hg
  set h₀ := reversePoint C.flip C.flip_flip hcflip with hh₀
  let r : Point (crossCount X π) → V × V := fun p => upEdge pos (walkCrossing p)
  let τ : Point (crossCount X π) → List V := fun p => upTrack pos (walkCrossing p)
  let s : Point (crossCount X π) → Bool := fun p =>
    decide (pos ((walkCrossing p).1.getLastD (walkCrossing p).2) (walkCrossing p).2)
  have hs : ∀ {p : Point (crossCount X π)} {pre : List V} {a b : V}, walkCrossing p = (pre, b) →
      pre.getLast? = some a → (s p = true ↔ pos a b) := fun {p pre a b} e h => by
    simp [s, e, List.getLastD_eq_getLast?, h]
  let Sc : Point (crossCount X π) → Point (crossCount X π) → ℕ → Prop := fun p q B =>
    IsShortcut F (IsSlide F X) Prod.fst B
      (τ p ++ (π (C.vertexOf p.1) (C.vertexOf q.1) ++ (τ q).reverse)) (r p) (r q)
  have htrack : ∀ p, IsTrack F (L + 2) (τ p) (r p).1 (f (C.vertexOf p.1)) := fun p => by
    obtain ⟨pre, a, v, e₁, e₂, e₃, -, e₅, e₆, e₇, -⟩ := crossing_spec hπ p
    show IsTrack F (L + 2) (upTrack pos (walkCrossing p)) (upEdge pos (walkCrossing p)).1 _
    rw [show walkCrossing p = (pre, (walkCrossing p).2) from Prod.ext e₁ rfl]
    exact isTrack_upTrack hX hedge e₅ e₂ e₆ e₇ e₃
  -- the two ends of one passage
  have hrevSc : ∀ {p q : Point (crossCount X π)}, dartWalk π q.1 = (dartWalk π p.1).reverse →
      q.2.1 = crossCount X π p.1 - 1 - p.2.1 →
      C.vertexOf q.1 = C.vertexOf (C.flip p.1) → Sc p q (4 * L + 12) ∧ s q = !s p := by
    intro p q hw hi hv
    obtain ⟨u, a, b, v, ep, eq, hab, hd⟩ := crossing_reversed hπ hsymm hw hi
    refine ⟨?_, ?_⟩
    · obtain ⟨-, -, hc, hl⟩ := dartWalk_spec hπ p.1
      rw [hd] at hc hl
      have := isShortcut_of_reversed hX hedge hswap hab hc hl
      simp only [Sc, r, τ, ep, eq, hv]
      rw [show π (C.vertexOf p.1) (C.vertexOf (C.flip p.1)) = u ++ a :: b :: v from hd]
      exact this
    · have h₁ : (s p = true ↔ pos a b) := hs ep (by simp)
      have h₂ : (s q = true ↔ pos b a) := hs eq (by simp)
      rw [hswap a b hab, ← h₁] at h₂
      cases hp : s p <;> cases hq : s q <;> simp [hp, hq] at h₂ ⊢
  have hflipSc : ∀ p, Sc p (h₀ p) (4 * L + 12) ∧ s (h₀ p) = !s p := fun p => by
    have hf : (h₀ p).1 = C.flip p.1 := fst_reversePoint _ _ _ p
    exact hrevSc (by rw [hf, hflipw]) (val_reversePoint _ _ (C.flip_ne _)) (by rw [hf])
  have hgSc : ∀ p, C.kind p.1 = .glued → Sc p (g p) (4 * L + 12) ∧ s (g p) = !s p := fun p hk => by
    have hf : (g p).1 = C.glue p.1 := fst_reversePoint _ _ _ p
    exact hrevSc (by rw [hf, hgluew _ hk]) (val_reversePoint _ _ ((C.glue_ne_iff _).2 hk))
      (by rw [hf, vertexOf_glue hk])
  have hswapSc : ∀ {p q B}, Sc p q B → Sc q p B := fun {p q B} h => by
    have := h.reverse (fun _ _ e => hX.slide_symm e) hX.face_rev
    simp only [List.reverse_append, List.reverse_reverse, ← hrev, List.append_assoc] at this
    exact this
  let Good : Point (crossCount X π) → Point (crossCount X π) → Prop := fun p q =>
    s q = (!s p) ∧ (Sc p q B₀ ∨ Sc (g p) (g q) B₀)
  -- the arcs in one region
  have harcs : ∀ d, ∃ a : Point (crossCount X π) → Point (crossCount X π), ∀ p,
      C.SameRegion d p.1 → C.SameRegion d (a p).1 ∧ a (a p) = p ∧ a p ≠ p ∧ Good p (a p) ∧
        ∀ q, Between p.place (a p).place q.place → Between p.place (a p).place (a q).place := by
    intro d
    set m := minimalPeriod C.next d
    have hm : m ≤ C.size := minimalPeriod_next_le d
    set w := walkImage f π (rimVertices d m) with hw
    have hnull : MovesWithin F A₀ w [f (C.vertexOf d)] := by
      have h₁ := moves_rimVertices hπ d m
      rw [show C.next^[m] d = d from iterate_minimalPeriod (f := C.next), hπ.self] at h₁
      exact h₁.mono (Nat.mul_le_mul_right A (by omega))
    obtain ⟨σ, hσ⟩ := ((reducible_of_movesWithin hX hmono hfill (List.isChain_singleton _)
      hnull).paired hX hedge).exists_chords hX hedge
    have hcount : (cuts X w).length = ∑ j ∈ Finset.range m, crossCount X π (C.next^[j] d) :=
      (cuts_rimVertices hπ d m).1
    have hT : (cuts X w).length ≤ C.size * (L + 1) := by
      rw [hcount]
      refine (Finset.sum_le_card_nsmul _ _ (L + 1) fun j _ => ?_).trans
        (by simpa using Nat.mul_le_mul_right (L + 1) hm)
      exact ((length_cuts_le _).trans (Nat.sub_le _ _)).trans (dartWalk_spec hπ _).2.2.2
    have hlt : ∀ {k l i : ℕ}, k < l → i < crossCount X π (C.next^[k] d) →
        (∑ j ∈ Finset.range k, crossCount X π (C.next^[j] d)) + i <
          ∑ j ∈ Finset.range l, crossCount X π (C.next^[j] d) := fun {k l i} hkl hi => by
      have := Finset.sum_le_sum_of_subset (f := fun j => crossCount X π (C.next^[j] d))
        (Finset.range_mono (show k + 1 ≤ l by omega))
      rw [Finset.sum_range_succ] at this
      omega
    let idx : Point (crossCount X π) → ℕ := fun p =>
      (∑ j ∈ Finset.range (dartDist d p.1), crossCount X π (C.next^[j] d)) + p.2.1
    have hidx : ∀ {p}, C.SameRegion d p.1 → idx p < (cuts X w).length := fun {p} h => by
      rw [hcount]
      exact hlt (dartDist_spec h).1 (by rw [(dartDist_spec h).2]; exact p.2.2)
    have hmonoIdx : ∀ {p q : Point (crossCount X π)}, C.SameRegion d p.1 → C.SameRegion d q.1 →
        (rimPos d p < rimPos d q ↔ idx p < idx q) := fun {p q} hp hq => by
      rcases lt_trichotomy (dartDist d p.1) (dartDist d q.1) with h | h | h
      · exact iff_of_true (rimPos_lt_rimPos_of_dartDist_lt hp h)
          ((hlt h (by rw [(dartDist_spec hp).2]; exact p.2.2)).trans_le (Nat.le_add_right _ _))
      · simp only [rimPos, idx, h]
        omega
      · exact iff_of_false (rimPos_lt_rimPos_of_dartDist_lt hq h).le.not_gt
          ((hlt h (by rw [(dartDist_spec hq).2]; exact q.2.2)).trans_le
            (Nat.le_add_right _ _)).le.not_gt
    have hinj : ∀ {p q : Point (crossCount X π)}, C.SameRegion d p.1 → C.SameRegion d q.1 →
        idx p = idx q → p = q := fun {p q} hp hq e => eq_of_rimPos_eq hp hq (by
      have h₁ := hmonoIdx hp hq
      have h₂ := hmonoIdx hq hp
      omega)
    have hsurj : ∀ n < (cuts X w).length, ∃ p, C.SameRegion d p.1 ∧ idx p = n := by
      intro n hn
      rw [hcount] at hn
      have hex : ∃ k, n < ∑ j ∈ Finset.range (k + 1), crossCount X π (C.next^[j] d) := by
        cases hm' : m with
        | zero => simp [hm'] at hn
        | succ k => exact ⟨k, hm' ▸ hn⟩
      have hk := Nat.find_spec hex
      have hkm : Nat.find hex < m := by
        cases hm' : m with
        | zero => simp [hm'] at hn
        | succ k => exact Nat.lt_succ_of_le (Nat.find_le (hm' ▸ hn))
      have hlow : ∑ j ∈ Finset.range (Nat.find hex), crossCount X π (C.next^[j] d) ≤ n := by
        rcases Nat.eq_zero_or_pos (Nat.find hex) with e | e
        · simp [e]
        · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
          rw [Nat.sub_add_cancel e] at this
          omega
      rw [Finset.sum_range_succ] at hk
      generalize Nat.find hex = k at hk hkm hlow
      have hreg : C.SameRegion d (C.next^[k] d) := sameRegion_iterate_next k d
      have hdist : dartDist d (C.next^[k] d) = k :=
        iterate_injOn_Iio_minimalPeriod (dartDist_spec hreg).1 hkm (dartDist_spec hreg).2
      refine ⟨⟨C.next^[k] d,
        ⟨n - ∑ j ∈ Finset.range k, crossCount X π (C.next^[j] d), by omega⟩⟩, hreg, ?_⟩
      simp only [idx, hdist]
      omega
    choose pt hpt₁ hpt₂ using hsurj
    let a : Point (crossCount X π) → Point (crossCount X π) := fun p =>
      if h : C.SameRegion d p.1 then pt (σ (idx p)) (hσ _ (hidx h)).1 else p
    have ha : ∀ {p}, C.SameRegion d p.1 → C.SameRegion d (a p).1 ∧ idx (a p) = σ (idx p) :=
      fun {p} h => by
        simp only [a, dif_pos h]
        exact ⟨hpt₁ _ _, hpt₂ _ _⟩
    have hchord : ∀ {p q}, C.SameRegion d p.1 → C.SameRegion d q.1 → idx p < idx q →
        σ (idx p) = idx q → s q = (!s p) ∧ Sc p q B₀ := by
      intro p q hp hq hpq hσpq
      obtain ⟨pre, a₀, -, e₁, e₂, -, -, e₅, e₆, e₇, -⟩ := crossing_spec hπ p
      obtain ⟨pre', c₀, -, e₁', e₂', -, -, e₅', -, -, -⟩ := crossing_spec hπ q
      have hx := cuts_rimVertices_point (X := X) hπ hp
      have hy := cuts_rimVertices_point (X := X) hπ hq
      obtain ⟨u, z, a₁, c₁, k, Lw, Rw, hu, hz, hk, hq₀, hj⟩ :=
        (hσ _ (hidx hp)).2.2.2.2 (by rw [hσpq]; exact hpq) _ _ hx
          ((congrArg (fun i => (cuts X w)[i]?) hσpq).trans hy)
      simp only [e₁, e₁'] at hu hz hj hq₀
      obtain rfl : a₁ = a₀ := by
        have := congrArg List.getLast? hu
        rw [List.getLast?_append, e₂, List.getLast?_concat] at this
        simpa using this.symm
      obtain rfl : c₁ = c₀ := by
        have := congrArg List.getLast? hz
        rw [List.getLast?_append, e₂', List.getLast?_concat] at this
        simpa using this.symm
      obtain ⟨Up, hUp⟩ := exists_walkImage_rimVertices hπ d (dartDist d p.1)
      obtain ⟨Uq, hUq⟩ := exists_walkImage_rimVertices hπ d (dartDist d q.1)
      rw [(dartDist_spec hp).2] at hUp
      rw [(dartDist_spec hq).2] at hUq
      rw [hUp, List.dropLast_concat] at hu
      rw [hUq, List.dropLast_concat] at hj
      have hbound : ∀ {x : Point (crossCount X π)}, C.SameRegion d x.1 →
          MovesWithin F A₀ (walkImage f π (rimVertices d (dartDist d x.1)))
            (π (C.vertexOf d) (C.vertexOf x.1)) := fun {x} hx => by
        have := moves_rimVertices hπ d (dartDist d x.1)
        rw [(dartDist_spec hx).2] at this
        have := (dartDist_spec hx).1
        exact MovesWithin.mono ‹MovesWithin _ _ _ _› (Nat.mul_le_mul_right A (by omega))
      have hP := hbound hp
      have hQ := hbound hq
      rw [hUp] at hP
      rw [hUq] at hQ
      obtain ⟨t, rfl⟩ := exists_eq_cons e₅
      obtain ⟨t', rfl⟩ := exists_eq_cons e₅'
      obtain ⟨lw, hlw⟩ := exists_eq_cons hq₀.ends.1
      have h₁ : MovesWithin F 1 (u ++ [a₁] ++ Lw) (u ++ Lw) := by
        rw [hlw]
        exact MovesWithin.of_move (by simpa using PathMove.repeated (F := F) u lw a₁)
      have h₂ := hP.symm.append_right (t ++ Lw)
      have h₃ := hQ.append_right (t' ++ [(walkCrossing q).2])
      have e : Up ++ [f (C.vertexOf p.1)] ++ (t ++ Lw) = u ++ [a₁] ++ Lw := by
        rw [← hu]
        simp
      rw [e] at h₂
      simp only [List.append_assoc, List.cons_append, List.nil_append] at h₁ h₂ h₃ hj
      have hmoves : MovesWithin F (T₀ + 4 * A₀ + 3)
          (π (C.vertexOf d) (C.vertexOf p.1) ++ t ++ Lw)
          (π (C.vertexOf d) (C.vertexOf q.1) ++ t' ++ [(walkCrossing q).2]) := by
        simp only [List.append_assoc]
        refine (((h₂.trans h₁).trans hj).trans h₃).mono ?_
        omega
      obtain ⟨hpos, hshort⟩ := isShortcut_of_chord hπ hX hedge hrev hswap hside
        (v₀ := C.vertexOf d) (vp := C.vertexOf p.1) (vq := C.vertexOf q.1)
        ⟨d, vertexOf_mem_cellVertices (cellSetoid_of_sameRegion hp),
          vertexOf_mem_cellVertices (Setoid.refl' _ _),
          vertexOf_mem_cellVertices (cellSetoid_of_sameRegion hq)⟩
        e₅ e₂ e₆ e₇ e₅' e₂' hq₀ (by simpa using hmoves)
      have ep : walkCrossing p = (f (C.vertexOf p.1) :: t, (walkCrossing p).2) := Prod.ext e₁ rfl
      have eq : walkCrossing q = (f (C.vertexOf q.1) :: t', (walkCrossing q).2) := Prod.ext e₁' rfl
      refine ⟨?_, ?_⟩
      · have h₁ := hs ep e₂
        have h₂ := hs eq e₂'
        rw [hpos, ← h₂] at h₁
        cases hp' : s p <;> cases hq' : s q <;> simp [hp', hq'] at h₁ ⊢
      · simp only [Sc, r, τ]
        rw [ep, eq]
        exact hshort.mono (by omega)
    refine ⟨a, fun p hp => ?_⟩
    obtain ⟨h₁, h₂⟩ := ha hp
    obtain ⟨h₃, h₄, h₅, h₆, -⟩ := hσ _ (hidx hp)
    have hinv : a (a p) = p := hinj (ha h₁).1 hp (by rw [(ha h₁).2, h₂, h₄])
    refine ⟨h₁, hinv, fun e => h₅ (by rw [← h₂, e]), ?_, fun q hb => ?_⟩
    · rcases lt_trichotomy (idx p) (idx (a p)) with h | h | h
      · obtain ⟨e₁, e₂⟩ := hchord hp h₁ h h₂.symm
        exact ⟨e₁, Or.inl e₂⟩
      · exact absurd (h₂ ▸ h.symm) h₅
      · obtain ⟨e₁, e₂⟩ := hchord h₁ hp h (by rw [h₂, h₄])
        exact ⟨by simp [e₁], Or.inl (hswapSc e₂)⟩
    · have hq : C.SameRegion d q.1 := hp.trans hb.sameRegion
      obtain ⟨h₁', h₂'⟩ := ha hq
      rw [between_place_iff hp h₁ hq] at hb
      rw [between_place_iff hp h₁ h₁']
      simp only [hmonoIdx hp hq, hmonoIdx hp h₁', hmonoIdx hq h₁, hmonoIdx h₁ hp,
        hmonoIdx h₁' h₁] at hb ⊢
      rw [h₂] at hb ⊢
      rw [h₂']
      obtain ⟨k₁, k₂, k₃, k₄, -⟩ := hσ _ (hidx hq)
      have k₅ : σ (idx q) ≠ idx p := fun e => by rw [e] at k₂; omega
      have k₆ : σ (idx q) ≠ σ (idx p) := fun e => by rw [e, h₄] at k₂; omega
      rcases hb with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
      · exact Or.inl (h₆ _ ha' hb')
      · refine Or.inr ⟨ha', ?_⟩
        by_contra hc
        have := (hσ _ h₃).2.2.2.1 (σ (idx q)) (by omega) (by rw [h₄]; omega)
        rw [k₂, h₄] at this
        omega
  have hgood : ∀ p q : Point (crossCount X π), C.kind p.1 = .glued → C.SameRegion p.1 q.1 →
      Good p q → Good (g p) (g q) := fun p q hk hpq h => by
    refine ⟨?_, ?_⟩
    · rw [(hgSc p hk).2, (hgSc q (by rw [C.kind_eq_of_sameRegion hpq, hk])).2, h.1]
    · rw [show g (g p) = p from reversePoint_involutive p,
        show g (g q) = q from reversePoint_involutive q]
      exact h.2.symm
  obtain ⟨arc, harc₁, harc₂, harc₃, harc₄, harc₅, harc₆⟩ :=
    exists_arcs_of_regions hcglue Good hgood harcs
  have hcapcount : ∀ d, C.kind d = .cap → crossCount X π d = 0 := fun d hd => by
    rw [crossCount, cuts_of_isFlat (hcap d hd)]
    rfl
  let P : C.Pattern :=
    { count := crossCount X π
      count_flip := hcflip
      count_glue := hcglue
      count_eq_zero_of_cap := hcapcount
      arc := arc
      arc_arc := harc₁
      arc_ne := harc₂
      sameRegion_arc := harc₃
      between_arc := harc₄
      arc_glue := harc₅ }
  refine ⟨P, s, r, τ, ⟨fun p => (hflipSc p).2, fun p => (harc₆ p).1, fun p hp => (hgSc p hp).2⟩,
    fun _ => rfl, ⟨fun p => ?_, fun p => (htrack p).mono (by omega), fun p q e => ?_, fun x => ?_⟩⟩
  · obtain ⟨pre, a, v, e₁, e₂, e₃, -, -, -, -, -⟩ := crossing_spec hπ p
    simp only [r]
    rw [show walkCrossing p = (pre, (walkCrossing p).2) from Prod.ext e₁ rfl]
    by_cases hp : pos a (walkCrossing p).2
    · rw [(upEdge_of_pos e₂ hp).1]
      exact ⟨e₃, hp⟩
    · rw [(upEdge_of_not_pos e₂ hp).1]
      exact ⟨hX.symm e₃, (hswap _ _ e₃).2 hp⟩
  · show Sc p q _
    rcases e with rfl | rfl | rfl
    · rcases (harc₆ p).2 with h | h
      · exact h.mono (by omega)
      · change Sc p (arc p) _
        by_cases hk : C.kind p.1 = .glued
        · have hk' : C.kind (arc p).1 = .glued := by rw [C.kind_eq_of_sameRegion (harc₃ p), hk]
          have hcp : C.cellSetoid p.1 (arc p).1 := cellSetoid_of_sameRegion (harc₃ p)
          have hm₁ := vertexOf_mem_cellVertices (C := C) (Setoid.refl' C.cellSetoid p.1)
          have hm₂ := vertexOf_mem_cellVertices hcp
          have hgm : ∀ {x : Point (crossCount X π)}, C.kind x.1 = .glued →
              C.cellSetoid p.1 x.1 → C.vertexOf (g x).1 ∈ C.cellVertices p.1 := fun {x} hx hpx => by
            rw [show (g x).1 = C.glue x.1 from fst_reversePoint _ _ _ x, vertexOf_glue hx]
            exact vertexOf_flip_mem_cellVertices hpx
          have j₁ := isShortcut_join hπ (hgSc p hk).1 h (htrack (g p))
            ⟨p.1, hm₁, hgm hk (Setoid.refl' _ _), hgm hk' hcp⟩
          have j₂ := isShortcut_join hπ j₁ (hswapSc (hgSc (arc p) hk').1) (htrack (g (arc p)))
            ⟨p.1, hm₁, hgm hk' hcp, hm₂⟩
          exact IsShortcut.mono j₂ (by omega)
        · have e₁ : g p = p := reversePoint_apply_of_eq (C.glue_eq_self hk)
          have e₂ : g (arc p) = arc p := reversePoint_apply_of_eq
            (C.glue_eq_self (by rw [C.kind_eq_of_sameRegion (harc₃ p)]; exact hk))
          rw [e₁, e₂] at h
          exact h.mono (by omega)
    · exact (hflipSc p).1.mono (by omega)
    · change Sc p (g p) _
      by_cases hk : C.kind p.1 = .glued
      · exact (hgSc p hk).1.mono (by omega)
      · rw [show g p = p from reversePoint_apply_of_eq (C.glue_eq_self hk)]
        refine ⟨[r p], rfl, rfl, List.isChain_singleton _,
          by simp only [List.length_singleton]; omega, ?_⟩
        rw [hπ.self]
        have h₁ := (htrack p).moves_append_reverse.symm
        exact (h₁.trans (MovesWithin.repeat_join (htrack p).last _)).mono (by omega)
  · obtain ⟨d, i⟩ := x
    obtain ⟨hw₀, hw₁, hwc, hwl⟩ := dartWalk_spec hπ d
    obtain ⟨Pt, seg, Ph, hseg, hinf, hjoin, hPh, hpref, htail, hhead⟩ :=
      exists_segment (X := X) hw₀ (Nat.lt_succ_iff.1 i.2 : i.1 ≤ crossCount X π d)
    have hPt : Pt <+: Ph := ⟨seg.tail, hPh⟩
    have hT : Pattern.sideTrack f r τ (Pattern.segTail (P := P) s ⟨d, i⟩) = Pt.reverse ∧
        P.nodeVertex (Pattern.segTail (P := P) s ⟨d, i⟩) = C.vertexOf d ∧
        some (Pattern.sideValue f r (Pattern.segTail (P := P) s ⟨d, i⟩)) = Pt.getLast? := by
      unfold Pattern.segTail
      rcases htail with ⟨hi, rfl⟩ | ⟨hi, x, hx, rfl⟩
      · simp [hi, Pattern.sideTrack, Pattern.sideValue, Pattern.nodeVertex]
      · rw [dif_neg (show i.1 ≠ 0 by omega)]
        have hlt : i.1 - 1 < crossCount X π d := (List.getElem?_eq_some_iff.1 hx).1
        set p : Point (crossCount X π) := ⟨d, ⟨i.1 - 1, hlt⟩⟩ with hp
        have hcp : walkCrossing p = x := (List.getElem?_eq_some_iff.1 hx).2
        obtain ⟨pre, a, v, e₁, e₂, -⟩ := crossing_spec hπ p
        have ep : walkCrossing p = (pre, x.2) := Prod.ext e₁ (by rw [hcp])
        have hpre : x.1 = pre := by rw [← hcp]; exact e₁
        show Pattern.sideTrack f r τ (Sum.inl (p, s p) : P.SplitNode) = _ ∧ _ ∧ _
        by_cases hpos : pos a x.2
        · obtain ⟨r₁, τ₁⟩ := upEdge_of_pos (b := x.2) e₂ hpos
          simp [Pattern.sideTrack, Pattern.sideValue, Pattern.nodeVertex, Pattern.pointVertex, r,
            τ, (hs ep e₂).2 hpos, ep, r₁, τ₁, hpre]
          exact rfl
        · obtain ⟨r₁, τ₁⟩ := upEdge_of_not_pos (b := x.2) e₂ hpos
          have : s p = false := Bool.eq_false_iff.2 fun h => hpos ((hs ep e₂).1 h)
          simp [Pattern.sideTrack, Pattern.sideValue, Pattern.nodeVertex, Pattern.pointVertex, r,
            τ, this, ep, r₁, τ₁, hpre]
          exact rfl
    have hH : some (Pattern.sideValue f r (Pattern.segHead (P := P) s ⟨d, i⟩)) = Ph.getLast? ∧
        MovesWithin F 3 Ph
          (π (C.vertexOf d) (P.nodeVertex (Pattern.segHead (P := P) s ⟨d, i⟩)) ++
            (Pattern.sideTrack f r τ (Pattern.segHead (P := P) s ⟨d, i⟩)).reverse) := by
      unfold Pattern.segHead
      rcases hhead with ⟨hi, rfl⟩ | ⟨hi, b, hb⟩
      · rw [dif_neg (show ¬ i.1 < P.count d from fun h => (lt_irrefl _) (hi ▸ h))]
        refine ⟨hw₁.symm, ?_⟩
        show MovesWithin F 3 (dartWalk π d)
          (π (C.vertexOf d) (C.vertexOf (C.flip d)) ++ [f (C.vertexOf (C.flip d))])
        exact (MovesWithin.repeat_last hw₁).mono (by omega)
      · rw [dif_pos (show i.1 < P.count d from hi)]
        set p : Point (crossCount X π) := ⟨d, ⟨i.1, hi⟩⟩ with hp
        have hcp : walkCrossing p = (Ph, b) := (List.getElem?_eq_some_iff.1 hb).2
        obtain ⟨pre, a, v, e₁, e₂, e₃, -, e₅, -⟩ := crossing_spec hπ p
        simp only [hcp] at e₁ e₃
        subst e₁
        obtain ⟨t, ht⟩ := exists_eq_cons e₅
        have h₁ : MovesWithin F 1 Ph (f (C.vertexOf d) :: Ph) := by
          rw [ht]
          exact (MovesWithin.of_move (PathMove.repeated (F := F) [] t _)).symm
        show some (Pattern.sideValue f r (Sum.inl (p, !s p) : P.SplitNode)) = _ ∧ MovesWithin F 3 Ph
          (π (C.vertexOf d) (C.vertexOf d) ++
            (Pattern.sideTrack f r τ (Sum.inl (p, !s p) : P.SplitNode)).reverse)
        rw [hπ.self]
        by_cases hpos : pos a b
        · obtain ⟨r₁, τ₁⟩ := upEdge_of_pos (b := b) e₂ hpos
          simp [Pattern.sideTrack, Pattern.sideValue, r, τ, (hs hcp e₂).2 hpos, hcp, r₁, τ₁, e₂]
          exact h₁.mono (by omega)
        · obtain ⟨r₁, τ₁⟩ := upEdge_of_not_pos (b := b) e₂ hpos
          have : s p = false := Bool.eq_false_iff.2 fun h => hpos ((hs hcp e₂).1 h)
          obtain ⟨u, hu⟩ := exists_eq_concat e₂
          have h₂ := (moves_back_edge hX hedge e₃).symm.append_left (f (C.vertexOf d) :: u)
          simp [Pattern.sideTrack, Pattern.sideValue, r, τ, this, hcp, r₁, τ₁, e₂]
          rw [hu] at h₁ ⊢
          simpa [List.append_assoc] using h₁.trans h₂
    rw [hT.1, hT.2.1]
    obtain ⟨z, hz⟩ : ∃ z, Pt.getLast? = some z := ⟨_, hT.2.2.symm⟩
    obtain ⟨sg, rfl⟩ := exists_eq_cons (hjoin.symm.trans hz)
    obtain ⟨Q, hQ⟩ := exists_eq_concat hz
    have hlast : Ph.getLast? = (z :: sg).getLast? := by
      rw [← hPh, hQ, List.tail_cons, List.append_assoc, List.singleton_append,
        List.getLast?_append_cons]
    obtain ⟨c₀, hc₀⟩ : ∃ c, Pt.head? = some c := ⟨_, List.head?_eq_some_head (by rw [hQ]; simp)⟩
    have hPtTrack : IsTrack F (L + 1) Pt c₀ z :=
      ⟨hc₀, hz,
        (hwc.infix (hPt.trans hpref).isInfix).imp fun x y h =>
          IsWalkMap.track_step hX.isFaceRel h,
        (hPt.trans hpref).length_le.trans hwl⟩
    refine ⟨z :: sg, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.head?_cons, ← hz, hT.2.2]
    · rw [← hlast, hH.1]
    · have h₁ := List.isChain_iff_getElem.1 (hwc.infix hinf)
      have h₂ := List.isChain_iff_getElem.1 hseg
      exact List.isChain_iff_getElem.2 fun j hj => ⟨h₁ j hj, h₂ j hj⟩
    · have := hinf.length_le.trans hwl
      omega
    · rw [List.map_id]
      have e₁ := hPtTrack.moves_reverse_append.symm.append_right sg
      have e₂ := hH.2.append_left Pt.reverse
      rw [List.singleton_append, List.append_assoc, show Pt ++ sg = Ph from hPh] at e₁
      exact (e₁.trans e₂).mono (by omega)

end NormalSurfaces.Knottedness.PatternedComplex
