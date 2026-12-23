/-
An acyclic set of triangles with fans at a rim and cycles elsewhere is a disc.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DiscMoves.Criterion
import Mathlib.Data.Finset.Card

/-!
# Recognition of a disc

A set of triangles whose stars are fans at a rim and cycles elsewhere, and in which every cycle of
edges bounds exactly one subset, is a disc.  The triangle at a side either has its third vertex off
the rim, and leaves a smaller set of the same kind when it is removed, or one of its edges is a
chord, which cuts the set in two.

## Main results

* `IsStarred.exists_split`: the two parts at a chord.
* `IsStarred.erase_notch`: the removal of a triangle at a side.
* `disc_of_isStarred_isAcyclic`: the recognition.
-/

namespace ShortProofs.TuraevViroExtended.DiscMoves

variable {U : Type*} [DecidableEq U]

namespace IsStarred

variable {w : List U} {D : Finset (Finset U)}

/-- The rim may be turned. -/
theorem rotate_append {l m : List U} (h : IsStarred (l ++ m) D) : IsStarred (m ++ l) D where
  nodup := List.nodup_append_comm.1 h.nodup
  three_le_length := by
    have := h.three_le_length
    simp only [List.length_append] at this ⊢
    omega
  card_eq := h.card_eq
  star_rim hp hj :=
    h.star_rim ((mem_sides_append_comm m l).1 hp) ((mem_sides_append_comm m l).1 hj)
  star_inner ht hv hvw := h.star_inner ht hv fun e => hvw (by
    simpa [or_comm] using List.mem_append.1 e)

omit [DecidableEq U] in
/-- The sides of a cycle without repetitions are listed once. -/
theorem nodup_sides (hn : w.Nodup) : (sides w).Nodup :=
  List.Nodup.of_map Prod.fst (by rwa [map_fst_sides])

/-- A side is an edge of the set. -/
theorem sideEdges_subset (h : IsStarred w D) : sideEdges w ⊆ edges D := by
  intro e he
  obtain ⟨⟨x, y⟩, hp, rfl⟩ := Finset.mem_image.1 he
  obtain ⟨z, -, -, hf⟩ := h.filter_side (List.mem_toFinset.1 hp)
  have hm : ({x, y, z} : Finset U) ∈ D.filter fun t => x ∈ t ∧ y ∈ t :=
    hf ▸ Finset.mem_singleton_self _
  obtain ⟨ht, hx, hy⟩ := Finset.mem_filter.1 hm
  refine (mem_edges_pair fun e => ?_).2 ⟨_, ht, hx, hy⟩
  dsimp only at e
  subst e
  exact side_swap_notMem h.nodup h.three_le_length (List.mem_toFinset.1 hp)
    (List.mem_toFinset.1 hp)

/-- **A chord cuts a starred acyclic set in two smaller ones**, meeting only at its ends. -/
theorem exists_split {a x : U} {l m : List U} (h : IsStarred (x :: l ++ a :: m) D)
    (hac : IsAcyclic D) (hl : l ≠ []) (hm : m ≠ []) (hedge : ∃ t ∈ D, a ∈ t ∧ x ∈ t) :
    ∃ S, S ⊂ D ∧ D \ S ⊂ D ∧ IsStarred (x :: (l ++ [a])) S ∧ IsAcyclic S ∧
      IsStarred (a :: (m ++ [x])) (D \ S) ∧ IsAcyclic (D \ S) ∧
      ∀ t ∈ S, ∀ s ∈ D \ S, ∀ y ∈ t, y ∈ s → y = a ∨ y = x := by
  have hsides : sides (x :: l ++ a :: m) = pairs (x :: (l ++ [a])) ++ pairs (a :: (m ++ [x])) :=
    sides_glue x a m l
  have hchord : ¬IsSide (x :: l ++ a :: m) a x :=
    fun e => not_isSide_glue h.nodup hm hl e.symm
  have harc₁ : ∀ p ∈ pairs (x :: (l ++ [a])), p ∈ sides (x :: l ++ a :: m) := fun p hp => by
    rw [hsides]
    exact List.mem_append_left _ hp
  have harc₂ : ∀ p ∈ pairs (a :: (m ++ [x])), p ∈ sides (x :: l ++ a :: m) := fun p hp => by
    rw [hsides]
    exact List.mem_append_right _ hp
  have hn₁ : (x :: (l ++ [a])).Nodup := by
    refine h.nodup.sublist ?_
    exact ((List.sublist_append_left [a] m).append_left (x :: l))
  have hn₂ : (a :: (m ++ [x])).Nodup := by
    refine List.nodup_append_comm.1 (?_ : ([x] ++ a :: m).Nodup)
    refine h.nodup.sublist ?_
    exact (List.sublist_append_right l (a :: m)).cons_cons x
  have hax : a ≠ x := fun e => by
    simp [e] at hn₁
  have hchordD : ({a, x} : Finset U) ∈ edges D := (mem_edges_pair hax).2 hedge
  -- the side edges of the three cycles
  have hC : ∀ e : Finset U, e = {a, x} → e ∉ sideEdges (x :: l ++ a :: m) := fun e he he' =>
    hchord (mem_sideEdges.1 (he ▸ he'))
  have hW : ∀ e : Finset U, e ∈ sideEdges (x :: l ++ a :: m) ↔
      (∃ p ∈ pairs (x :: (l ++ [a])), e = {p.1, p.2}) ∨
        ∃ p ∈ pairs (a :: (m ++ [x])), e = {p.1, p.2} := fun e => by
    simp only [sideEdges, hsides, Finset.mem_image, List.mem_toFinset, List.mem_append]
    constructor
    · rintro ⟨p, hp | hp, rfl⟩
      exacts [Or.inl ⟨p, hp, rfl⟩, Or.inr ⟨p, hp, rfl⟩]
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      exacts [⟨p, Or.inl hp, rfl⟩, ⟨p, Or.inr hp, rfl⟩]
  have hdisj : ∀ e : Finset U, (∃ p ∈ pairs (x :: (l ++ [a])), e = {p.1, p.2}) →
      ¬∃ p ∈ pairs (a :: (m ++ [x])), e = {p.1, p.2} := by
    rintro e ⟨⟨p₁, p₂⟩, hp, rfl⟩ ⟨⟨q₁, q₂⟩, hq, he⟩
    have hnd := nodup_sides h.nodup
    rw [hsides] at hnd
    have hd := (List.nodup_append.1 hnd).2.2
    have hside : IsSide (x :: l ++ a :: m) p₁ p₂ := Or.inl (harc₁ _ hp)
    have h1 : p₁ = q₁ ∨ p₁ = q₂ := by
      have : p₁ ∈ ({q₁, q₂} : Finset U) := he ▸ Finset.mem_insert_self _ _
      simpa using this
    rcases h1 with rfl | rfl
    · have := sides_inj h.nodup (harc₁ _ hp) (harc₂ _ hq) (Or.inl rfl)
      exact hd _ hp _ hq this
    · have hne : p₁ ≠ p₂ := fun e => by
        subst e
        exact side_swap_notMem h.nodup h.three_le_length (harc₁ _ hp) (harc₁ _ hp)
      have h2 : p₂ = q₁ := by
        have : p₂ ∈ ({q₁, p₁} : Finset U) := he ▸ by simp
        simpa [hne.symm] using this
      subst h2
      exact side_swap_notMem h.nodup h.three_le_length (harc₁ _ hp) (harc₂ _ hq)
  obtain ⟨S, hS, hSb⟩ := hac.exists_bounding (sideEdges (x :: (l ++ [a])))
    (fun e he => by
      rcases mem_sideEdges_arc.1 he with rfl | ⟨p, hp, rfl⟩
      · exact hchordD
      · exact h.sideEdges_subset ((hW _).2 (Or.inl ⟨p, hp, rfl⟩)))
    (even_sideEdges hn₁ (by
      have := List.length_pos_iff.2 hl
      simp only [List.length_cons, List.length_append, List.length_nil]
      omega))
  have hTb : ∀ e ∈ edges D, boundarySum (D \ S) e =
      if e ∈ sideEdges (a :: (m ++ [x])) then 1 else 0 := by
    intro e he
    rw [boundarySum_sdiff hS, h.boundarySum_self he, hSb e he]
    have hA := mem_sideEdges_arc (a := a) (x := x) (l := l) (e := e)
    have hB := mem_sideEdges_arc (a := x) (x := a) (l := m) (e := e)
    rw [Finset.pair_comm x a] at hB
    have hW' := hW e
    have hd' := hdisj e
    have hC' := hC e
    by_cases hc : e = ({a, x} : Finset U)
    · rw [if_neg (hC' hc), if_pos (hA.2 (Or.inl hc)), if_pos (hB.2 (Or.inl hc)), zero_add]
    · simp only [hc, false_or] at hA hB
      by_cases h1 : ∃ p ∈ pairs (x :: (l ++ [a])), e = {p.1, p.2}
      · rw [if_pos (hW'.2 (Or.inl h1)), if_pos (hA.2 h1), if_neg fun e' => hd' h1 (hB.1 e')]
        exact CharTwo.add_self_eq_zero 1
      · rw [if_neg fun e' => h1 (hA.1 e'), add_zero]
        exact if_congr (hW'.trans ((or_iff_right h1).trans hB.symm)) rfl rfl
  obtain ⟨hS₁, hS₂, hmix⟩ := piece h hac hn₁ hl harc₁ hchord hedge hS hSb
  obtain ⟨t₀, ht₀, hat₀, hxt₀⟩ := hedge
  obtain ⟨hT₁, hT₂, -⟩ := piece h hac hn₂ hm harc₂ (fun e => hchord e.symm)
    ⟨t₀, ht₀, hxt₀, hat₀⟩ Finset.sdiff_subset hTb
  have hne : ∀ {V : Finset (Finset U)}, boundarySum V ({a, x} : Finset U) = 1 → V.Nonempty :=
    fun {V} e => Finset.nonempty_iff_ne_empty.2 fun e' => by simp [e', boundarySum] at e
  have hSne : S.Nonempty := hne (by
    rw [hSb _ hchordD, if_pos (mem_sideEdges_arc.2 (Or.inl rfl))])
  have hTne : (D \ S).Nonempty := hne (by
    rw [hTb _ hchordD, if_pos (mem_sideEdges_arc.2 (Or.inl (Finset.pair_comm _ _)))])
  refine ⟨S, ⟨hS, fun e => ?_⟩, Finset.sdiff_ssubset hS hSne, hS₁, hS₂, hT₁, hT₂,
    fun t ht s hs y hyt hys => ?_⟩
  · obtain ⟨s, hs⟩ := hTne
    exact (Finset.mem_sdiff.1 hs).2 (e (Finset.mem_sdiff.1 hs).1)
  · obtain ⟨hsD, hsS⟩ := Finset.mem_sdiff.1 hs
    exact hmix y ⟨t, ht, hyt⟩ ⟨s, hsD, hsS, hys⟩

omit [DecidableEq U] in
theorem nodup_cons_reverse {v : U} {L : List U} (h : (v :: L).Nodup) :
    (v :: L.reverse).Nodup :=
  ((List.reverse_perm L).cons v).nodup_iff.2 h

/-- A fan loses its first triangle with the only triangle at its first edge. -/
theorem erase_fan_head {v q z : U} {L : List U} (hn : (v :: q :: L).Nodup) (hL : L ≠ [])
    (hf : D.filter (v ∈ ·) = fan v (q :: L))
    (hu : D.filter (fun t => v ∈ t ∧ q ∈ t) = {{v, q, z}}) :
    L.head? = some z ∧ (D.erase {v, q, z}).filter (v ∈ ·) = fan v L := by
  obtain ⟨y, M, rfl⟩ := List.exists_cons_of_ne_nil hL
  simp only [List.nodup_cons, List.mem_cons, not_or] at hn
  have hy : ({v, q, y} : Finset U) ∈ D.filter fun t => v ∈ t ∧ q ∈ t := by
    have : ({v, q, y} : Finset U) ∈ D.filter (v ∈ ·) := by
      rw [hf, fan_cons_cons]
      exact Finset.mem_insert_self _ _
    exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 this).1, by simp⟩
  rw [hu, Finset.mem_singleton] at hy
  obtain rfl : y = z := by
    have : y ∈ ({v, q, z} : Finset U) := hy ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with e | e | e
    exacts [absurd e.symm hn.1.2.1, absurd e.symm hn.2.1.1, e]
  refine ⟨rfl, ?_⟩
  rw [Finset.filter_erase, hf, fan_cons_cons, Finset.erase_insert]
  intro e
  rcases (mem_of_mem_fan e).2 q (by simp) with e | e
  · exact hn.1.1 e.symm
  · rcases List.mem_cons.1 e with e | e
    exacts [hn.2.1.1 e, hn.2.1.2 e]

/-- **The triangle at a side with its third vertex off the rim** leaves a starred set when it is
removed. -/
theorem erase_notch {a b z : U} {l : List U} (h : IsStarred (a :: b :: l) D)
    (hu : D.filter (fun t => a ∈ t ∧ b ∈ t) = {{a, b, z}}) (hz : z ∉ a :: b :: l) :
    IsStarred (a :: z :: b :: l) (D.erase {a, b, z}) := by
  have hnw := h.nodup
  have hz' := hz
  simp only [List.mem_cons, not_or] at hz'
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnw
  have htD : ({a, b, z} : Finset U) ∈ D := (Finset.mem_filter.1
    (hu.symm ▸ Finset.mem_singleton_self _ : _ ∈ D.filter fun t => a ∈ t ∧ b ∈ t)).1
  have hn' : (a :: z :: b :: l).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨Ne.symm hz'.1, hnw.1.1, hnw.1.2⟩, ⟨hz'.2.1, hz'.2.2⟩, hnw.2.1, hnw.2.2⟩
  have hab : (a, b) ∈ sides (a :: b :: l) := by simp [sides_cons_cons]
  have haz : (a, z) ∈ sides (a :: z :: b :: l) := by simp [sides_cons_cons]
  have hzb : (z, b) ∈ sides (a :: z :: b :: l) := by
    simp [sides_cons_cons, pairs_cons_cons]
  have hother : ∀ {p : U × U}, p ∈ sides (a :: z :: b :: l) → p.1 ≠ a → p.1 ≠ z →
      p ∈ sides (a :: b :: l) := by
    intro p hp h1 h2
    rw [sides_cons_cons, List.mem_cons, List.cons_append, List.cons_append, pairs_cons_cons,
      List.mem_cons] at hp
    rcases hp with rfl | rfl | hp
    · exact absurd rfl h1
    · exact absurd rfl h2
    · rw [sides_cons_cons]
      exact List.mem_cons_of_mem _ hp
  refine ⟨hn', by simp, fun t ht => h.card_eq t (Finset.mem_of_mem_erase ht), ?_, ?_⟩
  · intro p v j hp hj
    by_cases hva : v = a
    · -- at `a` the fan loses its last triangle
      subst hva
      obtain rfl : j = z := congrArg Prod.snd (sides_inj hn' hj haz (Or.inl rfl))
      have hpv : p ≠ v ∧ p ≠ j := by
        refine ⟨fun e => ?_, fun e => ?_⟩
        · subst e
          exact side_swap_notMem hn' (by simp) hp hp
        · subst e
          exact side_swap_notMem hn' (by simp) hp hj
      obtain ⟨L, h₀, h₁, h₂, h₃, h₄⟩ := h.star_rim (hother hp hpv.1 hpv.2) hab
      obtain ⟨K, rfl⟩ := List.getLast?_eq_some_iff.1 h₁
      have hK : K ≠ [] := fun e => by simp [e] at h₃
      have hn₂ : (v :: b :: K.reverse).Nodup := by
        simpa using nodup_cons_reverse h₂
      obtain ⟨hK₀, hK₁⟩ := erase_fan_head hn₂ (by simpa using hK)
        (by rw [h₄, ← fan_reverse]; simp) hu
      rw [List.head?_reverse] at hK₀
      refine ⟨K, ?_, hK₀, ?_, ?_, ?_⟩
      · rwa [List.head?_append_of_ne_nil _ hK] at h₀
      · exact h₂.sublist ((List.sublist_append_left K [b]).cons_cons v)
      · by_contra hlt
        have hK₂ : K.length = 1 := by
          have := List.length_pos_iff.2 hK
          omega
        obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 hK₂
        simp only [List.getLast?_singleton, Option.some.injEq] at hK₀
        simp only [List.cons_append, List.head?_cons, Option.some.injEq] at h₀
        exact hpv.2 (h₀.symm.trans hK₀)
      · rw [hK₁, fan_reverse]
    · by_cases hvz : v = z
      · -- at `z` the cycle opens
        subst hvz
        obtain rfl : p = a := congrArg Prod.fst (sides_inj hn' hp haz (Or.inr rfl))
        obtain rfl : j = b := congrArg Prod.snd (sides_inj hn' hj hzb (Or.inl rfl))
        obtain ⟨L, hn, hlen, hf⟩ := h.star_inner htD (by simp) hz
        obtain ⟨M, hM₀, hM₁, hperm, hc⟩ : ∃ M : List U, M.head? = some p ∧
            M.getLast? = some j ∧ L.Perm M ∧ cone v L = insert {p, j, v} (fan v M) := by
          have ht : ({p, j, v} : Finset U) ∈ cone v L := hf ▸ Finset.mem_filter.2 ⟨htD, by simp⟩
          obtain ⟨⟨x, y⟩, hxy, e⟩ := Finset.mem_image.1 ht
          rw [List.mem_toFinset] at hxy
          have hp' : p = x ∨ p = y := by
            have : p ∈ ({v, x, y} : Finset U) := e ▸ by simp
            simpa [Ne.symm hz'.1] using this
          have hj' : j = x ∨ j = y := by
            have : j ∈ ({v, x, y} : Finset U) := e ▸ by simp
            simpa [Ne.symm hz'.2.1] using this
          rw [← e]
          rcases hp' with rfl | rfl
          · obtain rfl : j = y := hj'.resolve_left (Ne.symm hnw.1.1)
            obtain ⟨M, hM₀, hM₁, hperm, hc, hc'⟩ := exists_cone_split v hxy
            refine ⟨M.reverse, by simpa using hM₁, by simpa using hM₀,
              hperm.trans (List.reverse_perm M).symm, ?_⟩
            rw [hc, hc', fan_reverse]
          · obtain rfl : j = x := hj'.resolve_right (Ne.symm hnw.1.1)
            obtain ⟨M, hM₀, hM₁, hperm, hc, hc'⟩ := exists_cone_split v hxy
            exact ⟨M, hM₀, hM₁, hperm, hc.trans hc'⟩
        have hnM : (v :: M).Nodup := (hperm.cons v).nodup_iff.1 hn
        have hlenM : 3 ≤ M.length := hperm.length_eq ▸ hlen
        refine ⟨M, hM₀, hM₁, hnM, by omega, ?_⟩
        rw [Finset.filter_erase, hf, hc, Finset.erase_insert]
        intro e
        obtain ⟨hvp, hvj⟩ : p ≠ v ∧ j ≠ v := ⟨Ne.symm hz'.1, Ne.symm hz'.2.1⟩
        have hM := mem_pairs_of_mem_fan e (x := p) (y := j) (by simp) (by simp) hnw.1.1 hvp hvj
        obtain ⟨c, M', rfl⟩ : ∃ c M', M = p :: c :: M' := by
          match M, hM₀, hlenM with
          | x :: c :: M', hM₀, _ => exact ⟨c, M', by simpa using hM₀⟩
        simp only [List.nodup_cons, List.mem_cons, not_or] at hnM
        rcases hM with hM | hM
        · have hcj : c = j := by
            simpa using eq_head_of_mem_pairs (List.mem_cons.not.2 (not_or.2 hnM.2.1)) hM
          subst hcj
          have hne : M' ≠ [] := fun e => by simp [e] at hlenM
          obtain ⟨K, hK⟩ := List.getLast?_eq_some_iff.1
            (by rwa [List.getLast?_cons_cons, List.getLast?_cons_of_ne_nil hne] at hM₁ :
              M'.getLast? = some c)
          exact hnM.2.2.1 (hK ▸ by simp)
        · have := snd_mem_tail_of_mem_pairs hM
          simp only [List.tail_cons, List.mem_cons] at this
          exact this.elim hnM.2.1.1 hnM.2.1.2
      · by_cases hvb : v = b
        · -- at `b` the fan loses its first triangle
          subst hvb
          obtain rfl : p = z := congrArg Prod.fst (sides_inj hn' hp hzb (Or.inr rfl))
          obtain ⟨L, h₀, h₁, h₂, h₃, h₄⟩ := h.star_rim hab (hother hj hva hvz)
          cases L with
          | nil => simp at h₃
          | cons y K =>
            obtain rfl : y = a := by simpa using h₀
            have hK : K ≠ [] := fun e => by simp [e] at h₃
            have e₁ : ({y, v, p} : Finset U) = {v, y, p} := by ext; simp; tauto
            have hu' : D.filter (fun t => v ∈ t ∧ y ∈ t) = {{v, y, p}} := by
              rw [← e₁, ← hu]
              exact Finset.filter_congr fun t _ => and_comm
            obtain ⟨hK₀, hK₁⟩ := erase_fan_head h₂ hK h₄ hu'
            refine ⟨K, hK₀, ?_, h₂.sublist ((List.sublist_cons_self y K).cons_cons v), ?_, ?_⟩
            · rwa [List.getLast?_cons_of_ne_nil hK] at h₁
            · by_contra hlt
              have hK₂ : K.length = 1 := by
                have := List.length_pos_iff.2 hK
                omega
              obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 hK₂
              simp only [List.head?_cons, Option.some.injEq] at hK₀
              simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at h₁
              have hjw := (mem_of_mem_sides (hother hj hva hvz)).2
              exact hz (hK₀ ▸ h₁.symm ▸ hjw)
            · rw [e₁, hK₁]
        · have hpa : p ≠ a := fun e => hvz (by
            subst e
            exact congrArg Prod.snd (sides_inj hn' hp haz (Or.inl rfl)))
          have hpz : p ≠ z := fun e => hvb (by
            subst e
            exact congrArg Prod.snd (sides_inj hn' hp hzb (Or.inl rfl)))
          obtain ⟨L, h₀, h₁, h₂, h₃, h₄⟩ :=
            h.star_rim (hother hp hpa hpz) (hother hj hva hvz)
          refine ⟨L, h₀, h₁, h₂, h₃, ?_⟩
          rw [Finset.filter_erase, Finset.erase_eq_of_notMem, h₄]
          simp [hva, hvz, hvb]
  · intro t v ht hv hvw
    simp only [List.mem_cons, not_or] at hvw
    obtain ⟨hva, hvz, hvb, hvl⟩ := hvw
    obtain ⟨L, hn, hlen, hf⟩ := h.star_inner (Finset.mem_of_mem_erase ht) hv (by
      simp [hva, hvb, hvl])
    refine ⟨L, hn, hlen, ?_⟩
    rw [Finset.filter_erase, Finset.erase_eq_of_notMem, hf]
    simp [hva, hvz, hvb]

end IsStarred

/-- The only triangle at an edge may be removed from an acyclic set. -/
theorem IsAcyclic.erase {D : Finset (Finset U)} (h : IsAcyclic D) {a b : U} {t : Finset U}
    (hab : a ≠ b) (hu : D.filter (fun t => a ∈ t ∧ b ∈ t) = {t}) : IsAcyclic (D.erase t) := by
  have ht : t ∈ D ∧ a ∈ t ∧ b ∈ t := Finset.mem_filter.1
    (hu.symm ▸ Finset.mem_singleton_self t : t ∈ D.filter fun t => a ∈ t ∧ b ∈ t)
  have hsub : edges (D.erase t) ⊆ edges D :=
    Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.erase_subset _ _)
  refine ⟨fun S hS hz => h.eq_empty S (hS.trans (Finset.erase_subset _ _)) fun e he => ?_,
    fun Z hZ heven => ?_⟩
  · by_cases he' : e ∈ edges (D.erase t)
    · exact hz e he'
    · rw [boundarySum, Finset.filter_false_of_mem, Finset.card_empty, Nat.cast_zero]
      exact fun s hs hse => he' (Finset.mem_biUnion.2
        ⟨s, hS hs, Finset.mem_powersetCard.2 ⟨hse, card_of_mem_edges he⟩⟩)
  · obtain ⟨T, hT, hTb⟩ := h.exists_bounding Z (hZ.trans hsub) heven
    refine ⟨T, fun s hs => Finset.mem_erase.2 ⟨?_, hT hs⟩, fun e he => hTb e (hsub he)⟩
    rintro rfl
    have hb := hTb _ ((mem_edges_pair hab).2 ⟨s, ht⟩)
    have hT' : T.filter (fun t => a ∈ t ∧ b ∈ t) = {s} := by
      ext r
      rw [Finset.mem_filter, ← hu, Finset.mem_filter]
      exact ⟨fun e => ⟨hT e.1, e.2⟩, fun e => by
        have : r ∈ ({s} : Finset (Finset U)) := hu ▸ Finset.mem_filter.2 e
        rw [Finset.mem_singleton] at this
        exact ⟨this ▸ hs, e.2⟩⟩
    rw [boundarySum_pair, hT', Finset.card_singleton, Nat.cast_one, if_neg] at hb
    · exact one_ne_zero hb
    · intro e
      obtain ⟨r, hr, har, hbr⟩ := (mem_edges_pair hab).1 (hZ e)
      have : r ∈ ({s} : Finset (Finset U)) :=
        hu ▸ Finset.mem_filter.2 ⟨Finset.mem_of_mem_erase hr, har, hbr⟩
      rw [Finset.mem_singleton] at this
      exact Finset.notMem_erase s D (this ▸ hr)

/-- **An acyclic set of triangles whose stars are fans at a rim and cycles elsewhere is a
disc.** -/
theorem disc_of_isStarred_isAcyclic {w : List U} {D : Finset (Finset U)} (h : IsStarred w D)
    (hac : IsAcyclic D) : Disc w D := by
  induction D using Finset.strongInduction generalizing w with
  | _ D ih =>
    have hglue : ∀ {a x : U} {l m : List U}, IsStarred (x :: l ++ a :: m) D → l ≠ [] → m ≠ [] →
        (∃ t ∈ D, a ∈ t ∧ x ∈ t) → Disc (x :: l ++ a :: m) D := by
      intro a x l m h' hl hm hedge
      obtain ⟨S, hS, hT, hS₁, hS₂, hT₁, hT₂, hmeet⟩ := h'.exists_split hac hl hm hedge
      have d₁ : Disc (a :: x :: l) S :=
        Disc.rotate_append (x :: l) [a] (ih S hS (by simpa using hS₁) hS₂)
      have d₂ : Disc (x :: a :: m) (D \ S) :=
        Disc.rotate_append (a :: m) [x] (ih _ hT (by simpa using hT₁) hT₂)
      have := Disc.glue d₁ d₂ hmeet
      rw [Finset.union_sdiff_of_subset hS.1] at this
      exact Disc.rotate_append (a :: m) (x :: l) this
    match w, h with
    | [], h => exact absurd h.three_le_length (by simp)
    | [_], h => exact absurd h.three_le_length (by simp)
    | [_, _], h => exact absurd h.three_le_length (by simp)
    | a :: b :: c :: r, h =>
      have hab : (a, b) ∈ sides (a :: b :: c :: r) := by simp [sides_cons_cons]
      obtain ⟨z, hza, hzb, hu⟩ := h.filter_side hab
      obtain ⟨htD, -, -⟩ := Finset.mem_filter.1 (hu.symm ▸ Finset.mem_singleton_self _ :
        ({a, b, z} : Finset U) ∈ D.filter fun t => a ∈ t ∧ b ∈ t)
      have hne : a ≠ b := fun e => by
        have := h.nodup
        simp [e] at this
      by_cases hz : z ∈ a :: b :: c :: r
      · have hz' : z ∈ c :: r := by simpa [hza, hzb] using hz
        obtain ⟨m, n, hmn⟩ := List.append_of_mem hz'
        by_cases hm : m = []
        · subst hm
          obtain ⟨rfl, rfl⟩ : c = z ∧ r = n := by simpa using hmn
          by_cases hn : r = []
          · subst hn
            have e : D = {{a, b, c}} := by
              refine (Finset.sdiff_eq_empty_iff_subset.1 (hac.eq_empty _ Finset.sdiff_subset
                fun e he => ?_)).antisymm (by simpa using htD)
              rw [boundarySum_sdiff (by simpa using htD), h.boundarySum_self he]
              obtain ⟨x, y, hxy, rfl⟩ := exists_of_mem_edges he
              rw [boundarySum_pair, Finset.filter_singleton]
              have key : IsSide [a, b, c] x y ↔ x ∈ ({a, b, c} : Finset U) ∧ y ∈
                  ({a, b, c} : Finset U) := by
                simp only [IsSide, sides_cons_cons, List.cons_append, List.nil_append,
                  pairs_cons_cons, pairs_singleton, List.mem_cons, List.not_mem_nil, or_false,
                  Prod.mk.injEq, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
                    (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) <;> simp
                · rintro ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩ <;> first | exact absurd rfl hxy | simp
              simp only [mem_sideEdges, key]
              split_ifs <;> simp [CharTwo.add_self_eq_zero]
            exact e ▸ Disc.triangle h.nodup
          · exact hglue (l := [b]) h (by simp) hn ⟨_, htD, by simp, by simp⟩
        · have e : a :: b :: c :: r = [a] ++ (b :: m ++ z :: n) := by rw [hmn]; simp
          rw [e] at h
          have h' : IsStarred (b :: m ++ z :: (n ++ [a])) D := by
            simpa using h.rotate_append
          have := hglue h' hm (by simp) ⟨_, htD, by simp, by simp⟩
          rw [e]
          exact Disc.rotate_append (b :: m ++ z :: n) [a] (by simpa using this)
      · have d := ih (D.erase {a, b, z}) (Finset.erase_ssubset htD) (h.erase_notch hu hz)
          (hac.erase hne hu)
        have := Disc.notch d (by simp) fun t ht hat hbt => by
          have e : t ∈ ({({a, b, z} : Finset U)} : Finset (Finset U)) :=
            hu ▸ Finset.mem_filter.2 ⟨Finset.mem_of_mem_erase ht, hat, hbt⟩
          exact Finset.notMem_erase _ D (Finset.mem_singleton.1 e ▸ ht)
        rwa [show ({a, z, b} : Finset U) = {a, b, z} by rw [Finset.pair_comm z b],
          Finset.insert_erase htD] at this

end ShortProofs.TuraevViroExtended.DiscMoves
