/-
A pure braid between lower and upper arcs that undo one another is a string link: it has no
closed component, and its strands keep their order.
-/
import Canon.Lemmas.Tangle.ColouredBraidColours
import Canon.Lemmas.Tangle.Coloured.NoCircles
import Canon.Lemmas.Tangle.StrandTwists

/-!
# Closed pure braids are string links

Let arcs `p` below a word and arcs `q` above it, from and to `m` strands directed downwards, make
the straight strands when they are put on one another. With a pure braid between them they still
admit only equal colours on the two lines and have no closed component, so a member of their
composite has no closed component and its strands start and end in the same order. Conversely a
tangle whose strands start and end in the same order admits only equal colours, and so do turns
of the framings of straight strands.

## Main results

* `TangleB.FT.eq_of_admits_comp_colouredBraid`, `TangleB.FT.noCircles_comp_colouredBraid`.
* `TangleB.FT.exists_isMember_comp_colouredBraid`.
* `TangleB.eq_of_admits_of_fst_arc_lt_iff`, `TangleB.FT.eq_of_admits_strandTwists`.
-/

open CategoryTheory MonoidalCategory

namespace TangleB

/-- If all ends of a tangle on a face are directed downwards, the arcs start at this face if it
is the upper one and end at it if it is the lower one. -/
theorem snd_eq_not_of_mem_faceEnds {a c : ℕ} (T : TangleB a c) {top : Bool}
    (h : ∀ s ∈ T.faceWord top, s = true) {e : Fin a × Bool} (he : e ∈ T.faceEnds top) :
    e.2 = !top := by
  have hm : T.endSign e ∈ T.faceWord top := by
    rw [← T.ptWord_map_snd (fun _ => ()) top]
    exact List.mem_map.2 ⟨((), T.endSign e), List.mem_map.2 ⟨e, he, rfl⟩, rfl⟩
  have hs := h _ hm
  have hi := (T.mem_faceEnds top e).1 he
  unfold endSign at hs
  cases top <;> simp_all

/-- If all ends of a tangle are directed downwards, every arc starts at the upper face and ends
at the lower one. -/
theorem isTopEnd_iff_snd_eq_false {a c : ℕ} (T : TangleB a c)
    (hbot : ∀ s ∈ T.botWord, s = true) (htop : ∀ s ∈ T.topWord, s = true) (e : Fin a × Bool) :
    T.IsTopEnd e ↔ e.2 = false := by
  classical
  have h1 : ∀ top, ∀ s ∈ T.faceWord top, s = true := fun top => by
    cases top
    · exact hbot
    · exact htop
  have he := T.snd_eq_not_of_mem_faceEnds (h1 _) (T.mem_faceEnds_decide e)
  by_cases h : T.IsTopEnd e <;> simp_all

/-- A tangle with all its ends directed downwards whose strands start and end in the same order
admits only equal lists of colours below and above. -/
theorem eq_of_admits_of_fst_arc_lt_iff {a : ℕ} {S : Type*} (T : TangleB a 0)
    (hbot : ∀ s ∈ T.botWord, s = true) (htop : ∀ s ∈ T.topWord, s = true)
    (h : ∀ i j, (T.arc i 0).1 < (T.arc j 0).1 ↔ (T.arc i 1).1 < (T.arc j 1).1)
    {α γ : List S} (hA : T.Admits α γ) : α = γ := by
  obtain ⟨κ, hκ, rfl, rfl⟩ := hA
  have hb : ∀ e ∈ T.faceEnds false, e = (e.1, true) := fun e he =>
    Prod.ext rfl (T.snd_eq_not_of_mem_faceEnds (top := false) hbot he)
  have hlist : (T.faceEnds false).map (fun e => (e.1, false)) = T.faceEnds true := by
    refine T.eq_faceEnds true (fun e => ?_) ?_
    · rw [T.isTopEnd_iff_snd_eq_false hbot htop, List.mem_map]
      constructor
      · rintro ⟨e', -, rfl⟩
        simp
      · intro he
        refine ⟨(e.1, true), (T.mem_faceEnds false _).2 ?_,
          Prod.ext rfl (he.2 rfl).symm⟩
        simp [T.isTopEnd_iff_snd_eq_false hbot htop]
    · refine List.pairwise_map.2
        ((T.pairwise_faceEnds false).imp_of_mem fun {e e'} he he' hlt => ?_)
      rw [hb e he, hb e' he', endPoint_true, endPoint_true] at hlt
      rw [endPoint_false, endPoint_false]
      exact (h _ _).2 hlt
  unfold ptWord
  rw [← hlist, List.map_map, List.map_map, List.map_map]
  refine List.map_congr_left fun e he => ?_
  show κ (T.endPoint e) = κ (T.endPoint (e.1, false))
  rw [hb e he, endPoint_true, endPoint_false]
  exact hκ.1 e.1 1 (Set.right_mem_Icc.2 zero_le_one)

/-- A tangle with all its ends directed downwards in which only equal lists of colours are
admitted below and above has strands that start and end in the same order. -/
theorem fst_arc_lt_iff_of_admits_eq {a : ℕ} (T : TangleB a 0)
    (hbot : ∀ s ∈ T.botWord, s = true) (htop : ∀ s ∈ T.topWord, s = true)
    (h : ∀ α γ : List (Option (Fin a)), T.Admits α γ → α = γ) (i j : Fin a) :
    (T.arc i 0).1 < (T.arc j 0).1 ↔ (T.arc i 1).1 < (T.arc j 1).1 := by
  classical
  have hsign : ∀ top, ∀ e ∈ T.faceEnds top, e.2 = !top := by
    intro top e he
    cases top
    · exact T.snd_eq_not_of_mem_faceEnds (top := false) hbot he
    · exact T.snd_eq_not_of_mem_faceEnds (top := true) htop he
  let κ := T.ptCol some none
  have hκ : ∀ e : Fin a × Bool, κ (T.endPoint e) = some e.1 := fun e =>
    T.ptCol_arc some none e.1 (by cases e.2 <;> simp)
  have hlist : ((T.faceEnds false).map Prod.fst) = (T.faceEnds true).map Prod.fst := by
    have h1 := h _ _ ⟨κ, T.isColouring_ptCol some none, rfl, rfl⟩
    unfold ptWord at h1
    simp only [List.map_map] at h1
    refine List.map_injective_iff.2 (Option.some_injective _) ?_
    rw [List.map_map, List.map_map]
    exact (List.map_congr_left fun e _ => (hκ e).symm).trans
      (h1.trans (List.map_congr_left fun e _ => hκ e))
  have hb : ((T.faceEnds false).map Prod.fst).Pairwise fun k l =>
      (T.arc k 1).1 < (T.arc l 1).1 := by
    refine List.pairwise_map.2 ((T.pairwise_faceEnds false).imp_of_mem fun {e e'} he he' hlt => ?_)
    have e1 : e = (e.1, true) := Prod.ext rfl (hsign false e he)
    have e2 : e' = (e'.1, true) := Prod.ext rfl (hsign false e' he')
    rw [e1, e2, endPoint_true, endPoint_true] at hlt
    exact hlt
  have ht : ((T.faceEnds false).map Prod.fst).Pairwise fun k l =>
      (T.arc k 0).1 < (T.arc l 0).1 := by
    rw [hlist]
    refine List.pairwise_map.2 ((T.pairwise_faceEnds true).imp_of_mem fun {e e'} he he' hlt => ?_)
    have e1 : e = (e.1, false) := Prod.ext rfl (hsign true e he)
    have e2 : e' = (e'.1, false) := Prod.ext rfl (hsign true e' he')
    rw [e1, e2, endPoint_false, endPoint_false] at hlt
    exact hlt
  have hmem : ∀ k, k ∈ (T.faceEnds false).map Prod.fst := by
    intro k
    have hk := T.mem_faceEnds_decide (k, true)
    have hdec := hsign _ _ hk
    refine List.mem_map.2 ⟨(k, true), ?_, rfl⟩
    have hf : decide (T.IsTopEnd (k, true)) = false := by simpa using hdec
    rwa [hf] at hk
  let R := fun k l : Fin a =>
    ((T.arc k 0).1 < (T.arc l 0).1 ↔ (T.arc k 1).1 < (T.arc l 1).1) ∧
      ((T.arc l 0).1 < (T.arc k 0).1 ↔ (T.arc l 1).1 < (T.arc k 1).1)
  have hR : ((T.faceEnds false).map Prod.fst).Pairwise R :=
    (hb.and ht).imp fun {k l} h => ⟨iff_of_true h.2 h.1, iff_of_false h.2.not_gt h.1.not_gt⟩
  have hsymm : ∀ k l, R k l → R l k := fun _ _ h => ⟨h.2, h.1⟩
  rcases eq_or_ne i j with rfl | hne
  · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
  · have : Std.Symm R := ⟨hsymm⟩
    exact (hR.forall (hmem i) (hmem j) hne).1

namespace FT

variable {m n : ℕ} {v : List Bool} (p : of (List.replicate m true) ⟶ of v)
  (q : of v ⟶ of (List.replicate m true)) (h : v.length = n)
  (β : ↥(Braid.PureBraidGroup n))

include h in
/-- A pure braid between arcs that undo one another admits only equal colours below and
above. -/
theorem eq_of_admits_comp_colouredBraid (hpq : p ≫ q = 𝟙 _) {S : Type*} [Nonempty S]
    {α γ : List S}
    (hA : FramedHom.Admits (v := List.replicate m true) (w := List.replicate m true)
      (p ≫ colouredBraid v h β ≫ q) α γ) : α = γ := by
  obtain ⟨β₁, h1, hA'⟩ := (FramedHom.stacking.admits_comp_iff (u := List.replicate m true)
    (v := v) (w := List.replicate m true) p (colouredBraid v h β ≫ q)).1 hA
  obtain ⟨β₂, h2, h3⟩ := (FramedHom.stacking.admits_comp_iff (u := v) (v := v)
    (w := List.replicate m true) (colouredBraid v h β) q).1 hA'
  obtain rfl := eq_of_admits_colouredBraid v h β h2
  have h4 := (FramedHom.stacking.admits_comp_iff (u := List.replicate m true) (v := v)
    (w := List.replicate m true) p q).2 ⟨β₁, h1, h3⟩
  have e : FramedHom.stacking.comp p q = FramedHom.strands (List.replicate m true) := hpq
  rw [e] at h4
  exact ((FramedHom.admits_strands_iff _).1 h4).1

/-- A pure braid drawn on a word has no closed component. -/
theorem noCircles_colouredBraid :
    FramedHom.NoCircles (v := v) (w := v) (colouredBraid v h β) := by
  have e : FramedHom.stacking.comp (colouredBraid v h β⁻¹) (colouredBraid v h β) =
      FramedHom.strands v := by
    refine (colouredBraid_mul v h β β⁻¹).symm.trans ?_
    rw [mul_inv_cancel, colouredBraid_one]
    rfl
  refine (FramedHom.stacking.noCircles_comp (f := colouredBraid v h β⁻¹)
    (g := colouredBraid v h β) ?_).2
  rw [e]
  exact ⟨_, _, FramedHom.isClassOf_mk _ _⟩

/-- A pure braid between arcs that undo one another has no closed component. -/
theorem noCircles_comp_colouredBraid (hpq : p ≫ q = 𝟙 _) :
    FramedHom.NoCircles (v := List.replicate m true) (w := List.replicate m true)
      (p ≫ colouredBraid v h β ≫ q) := by
  have e : FramedHom.stacking.comp p q = FramedHom.strands (List.replicate m true) := hpq
  have hpq' : (FramedHom.stacking.comp p q).NoCircles := by
    rw [e]
    exact ⟨_, _, FramedHom.isClassOf_mk _ _⟩
  obtain ⟨hp, hq⟩ := FramedHom.stacking.noCircles_comp hpq'
  have hBq : (FramedHom.stacking.comp (colouredBraid v h β) q).NoCircles :=
    FramedHom.stacking.noCircles_comp_of_mid_unique (noCircles_colouredBraid h β) hq
      fun _ _ _ _ h1 _ h3 _ =>
        (eq_of_admits_colouredBraid v h β h1).symm.trans (eq_of_admits_colouredBraid v h β h3)
  refine FramedHom.stacking.noCircles_comp_of_mid_unique hp hBq fun _ _ _ _ h1 h2 h3 h4 => ?_
  obtain ⟨_, h5, h6⟩ := (FramedHom.stacking.admits_comp_iff (colouredBraid v h β) q).1 h2
  obtain ⟨_, h7, h8⟩ := (FramedHom.stacking.admits_comp_iff (colouredBraid v h β) q).1 h4
  obtain rfl := eq_of_admits_colouredBraid v h β h5
  obtain rfl := eq_of_admits_colouredBraid v h β h7
  exact FramedHom.stacking.admits_comp_mid_unique hpq' h1 h6 h3 h8

/-- A pure braid between arcs that undo one another has a member without closed component whose
strands start and end in the same order. -/
theorem exists_isMember_comp_colouredBraid (hpq : p ≫ q = 𝟙 _) :
    ∃ (a : ℕ) (T : FramedTangleB a 0), FT.IsMember (p ≫ colouredBraid v h β ≫ q) T ∧
      ∀ i j, (T.arc i 0).1 < (T.arc j 0).1 ↔ (T.arc i 1).1 < (T.arc j 1).1 := by
  obtain ⟨a, T, hT⟩ := noCircles_comp_colouredBraid p q h β hpq
  refine ⟨a, T, hT, fun i j => T.toTangleB.fst_arc_lt_iff_of_admits_eq ?_ ?_ ?_ i j⟩
  · intro s hs
    rw [hT.1.1] at hs
    exact List.eq_of_mem_replicate hs
  · intro s hs
    rw [hT.1.2] at hs
    exact List.eq_of_mem_replicate hs
  · exact fun α γ hA => eq_of_admits_comp_colouredBraid p q h β hpq (hT.admits_iff.2 hA)

/-- A class of tangles from one strand directed downwards to one admits only equal colours. -/
theorem eq_of_admits_singleton {S : Type*} (f : of [true] ⟶ of [true]) {x y : S}
    (hA : FramedHom.Admits (v := [true]) (w := [true]) f [x] [y]) : x = y := by
  obtain ⟨a, c, T, hT⟩ := FramedHom.exists_isClassOf f
  have hbot : ∀ s ∈ T.botWord, s = true := fun s hs => by rw [hT.1.1] at hs; simpa using hs
  have htop : ∀ s ∈ T.topWord, s = true := fun s hs => by rw [hT.1.2] at hs; simpa using hs
  obtain ⟨κ, hκ, h0, h1⟩ := hT.admits_iff.1 hA
  simp only [ptWord, List.map_map, List.map_eq_singleton_iff] at h0 h1
  obtain ⟨e, he, rfl⟩ := h0
  obtain ⟨e', he', rfl⟩ := h1
  have hb := T.snd_eq_not_of_mem_faceEnds (top := false) hbot (e := e) (by rw [he]; simp)
  have ht := T.snd_eq_not_of_mem_faceEnds (top := true) htop (e := e') (by rw [he']; simp)
  have hm : (e'.1, true) ∈ T.toTangleB.faceEnds false :=
    (T.mem_faceEnds false _).2 (by simp [T.isTopEnd_iff_snd_eq_false hbot htop])
  rw [he, List.mem_singleton] at hm
  have e1 : e = (e'.1, true) := hm.symm
  have e2 : e' = (e'.1, false) := Prod.ext rfl ht
  show κ (T.endPoint e) = κ (T.endPoint e')
  rw [e1, e2, endPoint_true, endPoint_false]
  exact hκ.1 e'.1 1 (Set.right_mem_Icc.2 zero_le_one)

/-- Turns of the framings of straight strands admit only equal colours below and above. -/
theorem eq_of_admits_strandTwists {S : Type*} [Nonempty S] : ∀ (m : ℕ) (a : Fin m → ℤ)
    {α γ : List S}, FramedHom.Admits (v := List.replicate m true) (w := List.replicate m true)
      (strandTwists m a) α γ → α = γ
  | 0, _, _, _, h => ((FramedHom.admits_strands_iff _).1 h).1
  | m + 1, a, α, γ, h => by
    obtain ⟨α₁, α₂, γ₁, γ₂, rfl, rfl, h1, h2⟩ := (FramedHom.stacking.admits_tensor_iff
      (u := [true]) (v := [true]) (strandTwistAut ^ a 0).hom
      (strandTwists m fun i => a i.succ)).1 h
    obtain ⟨hl, hl'⟩ := h1.length_eq
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hl
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 hl'
    rw [eq_of_admits_singleton _ h1, eq_of_admits_strandTwists m _ h2]

end FT

end TangleB
