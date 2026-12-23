import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Laws
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.TrackExtension
import Canon.Other.Proofs.Lemmas.FiniteType.Tree.Word

/-!
# Tracks of tree words that keep given slots at rest

The braid of a tree becomes trivial when any one strand is forgotten: the clasp with a further
strand keeps the order of the other strands, and a commutator dies with one of its factors. So
the tracks of a tree word are homotopic to tracks in which any given slots, not all of them, rest.

## Main results

* `Canon.PlaneMotion.homotopic_forget`: without one slot the tracks of a tree word are trivial;
* `Canon.PlaneMotion.exists_tracks_fixing`
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Canon.PlaneMotion

open BraidWord (Layer IsTreeWord invWord lastClasp)
open BraidWord.Layer

variable {m : ℕ}

/-- The layers take the strand from the position `p` across one neighbour each. -/
private def Moves : List (Layer m) → Fin m → Prop
  | [], _ => True
  | none :: _, _ => False
  | some (i, c) :: w, p =>
      (p = BraidGroup.left i ∨ p = BraidGroup.right i) ∧ Moves w (perm (some (i, c)) p)

private theorem moves_append : ∀ {v w : List (Layer m)} {p : Fin m},
    Moves v p → Moves w (bottom v p) → Moves (v ++ w) p
  | [], _, _, _, h' => by simpa [bottom] using h'
  | none :: _, _, _, h, _ => h.elim
  | some (i, c) :: v, w, p, h, h' => ⟨h.1, moves_append h.2 (by simpa [bottom] using h')⟩

private theorem moves_inv : ∀ {v : List (Layer m)} {p : Fin m},
    Moves v p → Moves (inv v) (bottom v p)
  | [], _, _ => by simp [inv, Moves]
  | none :: _, _, h => h.elim
  | some (i, c) :: v, p, h => by
    rw [show inv (some (i, c) :: v) = inv v ++ [some (i, -c)] by simp [inv, withCoeff, coeff]]
    refine moves_append (by simpa [bottom] using moves_inv h.2) ?_
    have e : bottom (inv v) (bottom (some (i, c) :: v) p) = perm (some (i, c)) p := by
      simp [bottom, bottom_inv]
    rw [e]
    refine ⟨?_, trivial⟩
    rcases h.1 with rfl | rfl <;> simp [perm]

/-- The other strands keep their order along the line. -/
private theorem x_lt_of_moves : ∀ {w : List (Layer m)} {p : Fin m}, Moves w p →
    ∀ {q q' : Fin m}, q ≠ p → q' ≠ p → q < q' → ∀ u, x w q u < x w q' u
  | [], _, _, q, q', _, _, hlt, u => by
    simp only [x, add_lt_add_iff_right, Nat.cast_lt]
    exact hlt
  | none :: _, _, h, _, _, _, _, _, _ => h.elim
  | some (i, c) :: w, p, h, q, q', hq, hq', hlt, u => by
    set σ : Equiv.Perm (Fin m) := perm (some (i, c)) with hσ
    have hlt' : σ q < σ q' := by
      simp only [hσ, perm, Equiv.swap_apply_def]
      rcases h.1 with rfl | rfl <;> simp only [BraidGroup.left, BraidGroup.right, Fin.ext_iff,
        Fin.lt_def, ne_eq] at hq hq' hlt ⊢ <;> split_ifs <;>
        (try dsimp only at *) <;> omega
    have hσq : σ q ≠ σ p := fun e => hq (σ.injective e)
    have hσq' : σ q' ≠ σ p := fun e => hq' (σ.injective e)
    show x w (σ q) (u - 1) + ((q : ℝ) - (σ q : ℝ)) * (1 - Real.smoothTransition u) <
      x w (σ q') (u - 1) + ((q' : ℝ) - (σ q' : ℝ)) * (1 - Real.smoothTransition u)
    rcases le_or_gt u 1 with hu | hu
    · rw [x_above w _ (by linarith), x_above w _ (by linarith)]
      have h1 : (q : ℝ) < q' := by exact_mod_cast Fin.lt_def.1 hlt
      have h2 : (σ q : ℝ) < σ q' := by exact_mod_cast Fin.lt_def.1 hlt'
      have := Real.smoothTransition.nonneg u
      have := Real.smoothTransition.le_one u
      rcases (Real.smoothTransition.nonneg u).eq_or_lt with e | e
      · rw [← e]; linarith
      · nlinarith [mul_lt_mul_of_pos_left h2 e,
          mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 (Real.smoothTransition.le_one u))]
    · rw [Real.smoothTransition.one_of_one_le hu.le]
      simpa using x_lt_of_moves h.2 hσq hσq' hlt' (u - 1)

private theorem filter_lt_finRange : ∀ {n : ℕ} (i : Fin n),
    (List.finRange n).filter (i < ·) = (List.finRange n).drop ((i : ℕ) + 1)
  | n + 1, i => by
    rw [List.finRange_succ]
    cases i using Fin.cases with
    | zero => simp [List.filter_map, comp_def]
    | succ i => simp [List.filter_map, comp_def, filter_lt_finRange i]

/-- The clasp with a further last strand moves that strand across one neighbour at a time. -/
private theorem moves_lastClasp {n : ℕ} (i : Fin n) :
    Moves (widen le_rfl (lastClasp i)) (Fin.last n) := by
  set f : Fin n → Layer (n + 1) := fun j => some (⟨j, by omega⟩, 1)
  have key : ∀ k a, a + k = n → Moves (((List.finRange n).drop a).reverse.map f) (Fin.last n) ∧
      (bottom (((List.finRange n).drop a).reverse.map f) (Fin.last n) : ℕ) = a := by
    intro k
    induction k with
    | zero =>
      rintro a rfl
      simp [List.drop_eq_nil_of_le, Moves, bottom]
    | succ k ih =>
      intro a ha
      obtain ⟨h₁, h₂⟩ := ih (a + 1) (by omega)
      rw [List.drop_eq_getElem_cons (by simp; omega)]
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        List.getElem_finRange]
      set v := ((List.finRange n).drop (a + 1)).reverse.map f
      have hb : bottom v (Fin.last n) = BraidGroup.right (⟨a, by omega⟩ : Fin (n + 1 - 1)) :=
        Fin.ext (by simp [h₂, BraidGroup.right])
      refine ⟨moves_append h₁ ⟨Or.inr (by simp [hb]), trivial⟩, ?_⟩
      simp [bottom_append, bottom, f, hb, perm, BraidGroup.left]
  obtain ⟨h₁, h₂⟩ := key (n - (i + 1)) (i + 1) (by omega)
  have hpath : BraidWord.clasperPath le_rfl i =
      ((List.finRange n).drop ((i : ℕ) + 1)).reverse.map f := by
    simp [BraidWord.clasperPath, widen, ofWord, filter_lt_finRange, f, comp_def]
  rw [BraidWord.widen_lastClasp le_rfl i, hpath]
  set v := ((List.finRange n).drop ((i : ℕ) + 1)).reverse.map f
  set j : Fin (n + 1 - 1) := ⟨i, by omega⟩
  have hb : bottom v (Fin.last n) = BraidGroup.right j :=
    Fin.ext (by simp [h₂, BraidGroup.right, j])
  have hcl : bottom (v ++ Layer.clasp j 1) (Fin.last n) = bottom v (Fin.last n) := by
    simp [bottom_append, Layer.clasp, bottom, perm]
  refine moves_append (moves_append h₁ ?_) (by rw [hcl]; exact moves_inv h₁)
  rw [hb]
  exact ⟨Or.inr rfl, Or.inl (by simp [perm]), trivial⟩

/-- The class of the tracks of layers on some of the slots, in the plane. -/
private def layerClass (S : Set ℂ) (hS : S ⊆ slots m) (l : List (Layer m)) (hb : bottom l = 1)
    (hs : IsSigned l) : TrackGroup (subset_univ S) :=
  TrackGroup.mk ((isTracks_layerTracks hb hs).restrict hS (subset_univ _))

private theorem layerClass_eq_one {S : Set ℂ} (hS : S ⊆ slots m) {l : List (Layer m)}
    {hb : bottom l = 1} {hs : IsSigned l}
    (h : Homotopic univ S (layerTracks l) fun q _ => q) : layerClass S hS l hb hs = 1 :=
  (TrackGroup.mk_eq_mk _ _).2 h

private theorem layerClass_append {S : Set ℂ} (hS : S ⊆ slots m) {l l' : List (Layer m)}
    {hb : bottom l = 1} {hb' : bottom l' = 1} {hb'' : bottom (l ++ l') = 1} {hs : IsSigned l}
    {hs' : IsSigned l'} {hs'' : IsSigned (l ++ l')} (hl : l ≠ []) (hl' : l' ≠ []) :
    layerClass S hS (l ++ l') hb'' hs'' = layerClass S hS l' hb' hs' * layerClass S hS l hb hs :=
  (TrackGroup.mk_eq_mk _ _).2
    ((homotopic_layerTracks_append hb hb' hs hs' hl hl').restrict hS (subset_univ _))

private theorem layerClass_inv {S : Set ℂ} (hS : S ⊆ slots m) {l : List (Layer m)}
    {hb : bottom l = 1} {hb' : bottom (inv l) = 1} {hs : IsSigned l} {hs' : IsSigned (inv l)} :
    layerClass S hS (inv l) hb' hs' = (layerClass S hS l hb hs)⁻¹ :=
  (TrackGroup.mk_eq_mk _ _).2 (Homotopic.of_eq
    ((isTracks_layerTracks hb' hs').restrict hS (subset_univ _)) fun q hq => by
      obtain ⟨p, rfl⟩ := hS hq
      exact layerTracks_inv hb p)

private theorem widen_le_rfl (w : BraidWord m) : widen le_rfl w = ofWord w := by
  simp [widen, ofWord]

private theorem bottom_eq_one {w : BraidWord m}
    (hw : BraidGroup.toPerm (BraidGroup.ofWord w) = 1) : bottom (ofWord w) = 1 := by
  rw [← widen_le_rfl]
  exact bottom_widen le_rfl hw

/-- Without any one slot the tracks of a tree word are homotopic to resting. -/
theorem homotopic_forget {n : ℕ} {t : BraidWord (n + 2)} (ht : IsTreeWord n t) :
    ∀ j : Fin (n + 2), Homotopic univ (slots (n + 2) \ {slotPoint j}) (layerTracks (ofWord t))
      fun q _ => q := by
  induction ht with
  | clasp =>
    intro j
    have hsub : ∀ q ∈ slots 2 \ {slotPoint j}, ∀ q' ∈ slots 2 \ {slotPoint j}, q = q' := by
      rintro _ ⟨⟨p, rfl⟩, hp⟩ _ ⟨⟨p', rfl⟩, hp'⟩
      simp only [mem_singleton_iff, slotPoint_injective.eq_iff] at hp hp'
      exact congrArg slotPoint (show (p : ℕ) = p' by omega)
    have hl := (isTracks_layerTracks (bottom_eq_one (IsTreeWord.clasp).isPure)
      (isSigned_ofWord _)).restrict (sdiff_subset (s := slots 2) (t := {slotPoint j}))
          (subset_univ _)
    refine .single (IsHomotopyStep.of_family
      (Γ := fun s q z => (1 - s) • layerTracks (ofWord (BraidWord.brunnianWord 0)) q z + s • q)
      (fun q hq => ((contDiff_const.sub contDiff_fst).smul
        ((hl.contDiff q hq).comp contDiff_snd)).add (contDiff_fst.smul contDiff_const))
      (fun s hs => ⟨fun q hq => ((hl.contDiff q hq).const_smul _).add contDiff_const,
        fun q hq z hz => by rw [hl.ends q hq z hz, ← add_smul, sub_add_cancel, one_smul],
        fun _ _ _ => trivial, fun q hq q' hq' _ _ => hsub q hq q' hq'⟩)
      (fun q hq => by simp) fun q hq => by simp)
  | @grow n x hx i ih =>
    intro j
    set S := slots (n + 3) \ {slotPoint j}
    have hS : S ⊆ slots (n + 3) := sdiff_subset
    set X := widen (show n + 2 ≤ n + 3 by omega) x
    set l := widen le_rfl (lastClasp i)
    have hXb : bottom X = 1 := bottom_widen _ hx.isPure
    have hlb : bottom l = 1 := bottom_widen _ (BraidWord.toPerm_lastClasp i)
    have hXs : IsSigned X := isSigned_ofWord _
    have hls : IsSigned l := isSigned_ofWord _
    have hXn : X ≠ [] := by simpa [X, widen, ofWord] using hx.ne_nil
    have hln : l ≠ [] := by simp [l, widen, ofWord, lastClasp]
    have e : ofWord (x.map (fun l => (⟨l.1, by have := l.1.isLt; omega⟩, l.2)) ++
        lastClasp i ++ invWord (x.map fun l => (⟨l.1, by have := l.1.isLt; omega⟩, l.2)) ++
        invWord (lastClasp i) : BraidWord (n + 3)) = X ++ l ++ inv X ++ inv l := by
      rw [← widen_le_rfl]
      exact BraidWord.widen_grow le_rfl i
    rw [e]
    have hb₃ : bottom (X ++ l ++ inv X) = 1 := by simp [bottom_append, bottom_inv, hXb, hlb]
    refine (TrackGroup.mk_eq_mk (hS := subset_univ S) ((isTracks_layerTracks
      (by simp [bottom_append, bottom_inv, hXb, hlb]) (((hXs.append hls).append hXs.inv).append
        hls.inv)).restrict hS (subset_univ _)) (isTracks_const (subset_univ _))).1 ?_
    change layerClass S hS (X ++ l ++ inv X ++ inv l)
      (by simp [bottom_append, bottom_inv, hXb, hlb])
      (((hXs.append hls).append hXs.inv).append hls.inv) = 1
    rw [layerClass_append hS (hb := hb₃) (hb' := by simp [bottom_inv, hlb])
        (hs := (hXs.append hls).append hXs.inv) (hs' := hls.inv) (by simp [hXn])
        (by simpa [← List.length_pos_iff, length_inv] using hln),
      layerClass_append hS (hb := by simp [bottom_append, hXb, hlb])
        (hb' := by simp [bottom_inv, hXb]) (hs := hXs.append hls) (hs' := hXs.inv) (by simp [hXn])
        (by simpa [← List.length_pos_iff, length_inv] using hXn),
      layerClass_append hS (hb := hXb) (hb' := hlb) (hs := hXs) (hs' := hls) hXn hln,
      layerClass_inv hS (hb := hXb) (hs := hXs), layerClass_inv hS (hb := hlb) (hs := hls)]
    by_cases hj : j = Fin.last (n + 2)
    · -- without the last slot the clasp keeps the order
      have hl' := (isTracks_layerTracks hlb hls).restrict hS (subset_univ _)
      suffices h : Homotopic univ S (layerTracks l) fun q _ => q by
        rw [layerClass_eq_one hS (l := l) h]
        group
      refine .single (IsHomotopyStep.of_family
        (Γ := fun s q z => (1 - s) • layerTracks l q z + s • q)
        (fun q hq => ((contDiff_const.sub contDiff_fst).smul
          ((hl'.contDiff q hq).comp contDiff_snd)).add (contDiff_fst.smul contDiff_const))
        (fun s hs => ⟨fun q hq => ((hl'.contDiff q hq).const_smul _).add contDiff_const,
          fun q hq z hz => by rw [hl'.ends q hq z hz, ← add_smul, sub_add_cancel, one_smul],
          fun _ _ _ => trivial, ?_⟩) (fun q hq => by simp) fun q hq => by simp)
      rintro _ ⟨⟨p, rfl⟩, hp⟩ _ ⟨⟨p', rfl⟩, hp'⟩ z he
      simp only [mem_singleton_iff, slotPoint_injective.eq_iff, hj] at hp hp'
      have hord : ∀ {a b : Fin (n + 3)}, (a : ℕ) ≠ Fin.last (n + 2) → (b : ℕ) ≠ Fin.last (n + 2) →
          a < b → ((1 - s) • layerTracks l (slotPoint a) z + s • slotPoint a).re <
            ((1 - s) • layerTracks l (slotPoint b) z + s • slotPoint b).re := by
        intro a b ha hb hab
        have h := x_lt_of_moves (moves_lastClasp i) (fun e => ha (by rw [e]))
          (fun e => hb (by rw [e])) hab (l.length * (1 - z))
        have h' : (a : ℝ) < b := by exact_mod_cast Fin.lt_def.1 hab
        rw [layerTracks_slot, layerTracks_slot]
        simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul, slotPoint]
        rcases hs.2.eq_or_lt with rfl | hs1
        · linarith
        · nlinarith [mul_lt_mul_of_pos_left h (sub_pos.2 hs1),
            mul_le_mul_of_nonneg_left h'.le hs.1]
      rcases lt_trichotomy p p' with h | h | h
      · exact absurd (congrArg Complex.re he) (hord hp hp' h).ne
      · rw [h]
      · exact absurd (congrArg Complex.re he) (hord hp' hp h).ne'
    · -- without an old slot the tree rests
      obtain ⟨j₀, rfl⟩ : ∃ j₀ : Fin (n + 2), j₀.castSucc = j :=
        ⟨j.castPred hj, Fin.castSucc_castPred _ _⟩
      suffices h : Homotopic univ S (layerTracks X) fun q _ => q by
        rw [layerClass_eq_one hS (l := X) h]
        group
      obtain ⟨hold, hnew⟩ := coord_widen (show n + 2 ≤ n + 3 by omega) x
      have hlen : (X.length : ℝ) = (ofWord x).length := by
        simp [X, length_widen, ofWord]
      have hXold : ∀ q ∈ slots (n + 2), layerTracks X q = layerTracks (ofWord x) q := by
        rintro _ ⟨p, rfl⟩
        funext z
        obtain ⟨hx', hy'⟩ := (hold p).2 (X.length * (1 - z))
        have := layerTracks_slot X (p.castLE (show n + 2 ≤ n + 3 by omega)) z
        simp only [Fin.val_castLE] at this
        rw [this, layerTracks_slot, hx', hy', hlen]
      have hXnew : layerTracks X (slotPoint (n + 2)) = fun _ => slotPoint (n + 2) := by
        funext z
        obtain ⟨hx', hy'⟩ := (hnew (Fin.last (n + 2)) (by simp)).2 (X.length * (1 - z))
        have := layerTracks_slot X (Fin.last (n + 2)) z
        simp only [Fin.val_last] at this hx'
        rw [this, hx', hy']
        apply Complex.ext <;> simp [slotPoint]
      obtain ⟨φ, hφ, hφi, hφB, hφb⟩ := exists_strip_map (((n : ℝ) + 3) / 2)
        (b := ((n : ℝ) + 1) / 2) (B := ((n : ℝ) + 1) / 2 + 1 / 2) (by positivity) (by linarith)
      have hfix : ∀ q ∈ slots (n + 2), φ q = q := by
        rintro _ ⟨p, rfl⟩
        have : (p : ℝ) + 1 ≤ n + 2 := by exact_mod_cast p.isLt
        have : (0 : ℝ) ≤ p := Nat.cast_nonneg _
        refine hφb _ (abs_le.2 ⟨?_, ?_⟩) <;> simp only [slotPoint] <;> linarith
      have hval : ∀ q ∈ slots (n + 2), ∀ z, φ (layerTracks (ofWord x) q z) =
          layerTracks (ofWord x) q z := by
        rintro _ ⟨p, rfl⟩ z
        obtain ⟨⟨h1, h2⟩, -⟩ := bounds (ofWord x) (fun a ha => (isSigned_ofWord x a ha).le) p
          ((ofWord x).length * (1 - z))
        refine hφb _ (abs_le.2 ⟨?_, ?_⟩) <;> rw [layerTracks_slot] <;> push_cast at h2 <;> linarith
      have h0 := ((ih j₀).map hφ hφi (fun q hq => hfix q hq.1)
        (C' := {w | w.re < (n : ℝ) + 5 / 2}) fun w _ => by
          have := (abs_lt.1 (hφB w)).2
          show (φ w).re < _
          linarith)
      have h1 : Homotopic {w : ℂ | w.re < (n : ℝ) + 5 / 2} (slots (n + 2) \ {slotPoint j₀})
          (layerTracks X) fun q _ => q :=
        ((Homotopic.of_eq h0.left fun q hq => funext fun z => by
          rw [hXold q hq.1]; exact hval q hq.1 z).symm.trans h0).trans
        (Homotopic.of_eq h0.right fun q hq => funext fun z => hfix q hq.1)
      refine (h1.insert (q₀ := slotPoint (n + 2)) ?_ hXnew rfl).restrict ?_ (subset_univ _)
      · simp only [mem_ofPred_eq, slotPoint, not_lt]
        push_cast
        linarith
      · rintro _ ⟨⟨p, rfl⟩, hp⟩
        rcases Fin.eq_castSucc_or_eq_last p with ⟨p, rfl⟩ | rfl
        · exact Or.inr ⟨⟨p, rfl⟩, by simpa using hp⟩
        · exact Or.inl (by simp)

/-- The tracks of a tree word, or of its inverse, are homotopic to tracks in which the obstacles
rest, if some slot is no obstacle. -/
theorem exists_tracks_fixing {N : ℕ} {t : BraidWord (N + 2)}
    (ht : IsTreeWord N t ∨ IsTreeWord N (invWord t)) {obst : Finset (Fin (N + 2))}
    (hne : obst ≠ Finset.univ) :
    ∃ a, Homotopic (rect (N + 2)) (slots (N + 2)) (layerTracks (ofWord t)) a ∧
      (∀ p ∈ obst, ∀ z, a (slotPoint p) z = slotPoint p) ∧
      ∀ q ∈ slots (N + 2), ∀ z, a q z ∈ interior (rect (N + 2)) := by
  obtain ⟨j, hj⟩ : ∃ j, j ∉ obst := by
    simpa [Finset.eq_univ_iff_forall] using hne
  set S := slots (N + 2) \ {slotPoint j} with hSdef
  have hS : S ⊆ slots (N + 2) := sdiff_subset
  obtain ⟨hb, hforget⟩ : bottom (ofWord t) = 1 ∧
      Homotopic univ S (layerTracks (ofWord t)) fun q _ => q := by
    rcases ht with ht | ht
    · exact ⟨bottom_eq_one ht.isPure, homotopic_forget ht j⟩
    · have hb' : bottom (ofWord (invWord t)) = 1 := bottom_eq_one ht.isPure
      have hb : bottom (ofWord t) = 1 := by
        simpa [ofWord_invWord, bottom_inv, inv_eq_one] using hb'
      refine ⟨hb, (TrackGroup.mk_eq_mk (hS := subset_univ S) ((isTracks_layerTracks hb
        (isSigned_ofWord _)).restrict hS (subset_univ _)) (isTracks_const (subset_univ _))).1 ?_⟩
      change layerClass S hS _ hb (isSigned_ofWord _) = 1
      have h := layerClass_eq_one hS (hb := hb') (hs := isSigned_ofWord _) (homotopic_forget ht j)
      have hi : layerClass S hS (ofWord (invWord t)) hb' (isSigned_ofWord _) =
          layerClass S hS (inv (ofWord t)) (by simpa [ofWord_invWord] using hb')
            (isSigned_ofWord t).inv := by
        simp only [ofWord_invWord]
      rwa [hi, layerClass_inv hS (hb := hb) (hs := isSigned_ofWord _), inv_eq_one] at h
  obtain ⟨a, ha, hae⟩ := hforget.exists_extend ((finite_range _).subset hS) hS
    ((isTracks_layerTracks hb (isSigned_ofWord _)).restrict subset_rfl (subset_univ _))
  set K := Icc (1 : ℝ) ((N : ℝ) + 2) ×ℂ Icc (-(1 / 2) : ℝ) (1 / 2)
  have hKm : K ⊆ interior (rect (N + 2)) := by
    rw [show rect (N + 2) = Icc (0 : ℝ) ((N + 2 : ℕ) + 1) ×ℂ Icc (-1 : ℝ) 1 from rfl,
      Complex.interior_reProdIm, interior_Icc, interior_Icc]
    intro w hw
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hw
    refine ⟨⟨by linarith, by push_cast; linarith⟩, by linarith, by linarith⟩
  obtain ⟨φ, C, hφ, hφi, -, hC, hφC, hφK⟩ := exists_squeeze_map (N + 2)
    (isCompact_Icc.reProdIm isCompact_Icc) hKm
  have hval : ∀ q ∈ slots (N + 2), ∀ z, layerTracks (ofWord t) q z ∈ K := by
    rintro _ ⟨p, rfl⟩ z
    obtain ⟨⟨h1, h2⟩, h3⟩ := bounds (ofWord t) (fun a ha => (isSigned_ofWord t a ha).le) p
      ((ofWord t).length * (1 - z))
    rw [layerTracks_slot]
    exact ⟨⟨h1, by push_cast at h2; exact h2⟩, abs_le.1 h3⟩
  have hfix : ∀ q ∈ slots (N + 2), φ q = q := by
    rintro _ ⟨p, rfl⟩
    have := hval _ ⟨p, rfl⟩ 0
    rw [(isTracks_layerTracks hb (isSigned_ofWord _)).ends _ ⟨p, rfl⟩ 0 (by simp)] at this
    exact hφK _ this
  have h := ha.map hφ hφi hfix (C' := rect (N + 2)) fun w _ => interior_subset (hC (hφC w))
  refine ⟨fun q z => φ (a q z), (Homotopic.of_eq h.left fun q hq => funext fun z =>
    hφK _ (hval q hq z)).symm.trans h, fun p hp z => ?_, fun q _ z => hC (hφC _)⟩
  have hpS : slotPoint p ∈ S := ⟨⟨p, rfl⟩, fun e =>
    hj (Fin.ext (slotPoint_injective e) ▸ hp)⟩
  simp only [hae _ hpS]
  exact hfix _ ⟨p, rfl⟩

end Canon.PlaneMotion
