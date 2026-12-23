import Canon.WFoam.ArrowFoam
import Canon.WFoam.ChordSKTG
import Canon.Lemmas.WFoam.ArrowSplit
import Canon.Lemmas.WFoam.ArrowCoproduct
import Canon.Lemmas.WFoam.ArrowOperationSame
import Canon.Lemmas.WFoam.ToFoamMove
import Canon.Lemmas.WFoam.ChordRel.Basic

/-!
# Directing the chords carries the relations of chord diagrams to relations of arrow diagrams

A chord diagram on a foam skeleton is sent to the sum over all ways to direct its chords. This
sends two ways to write one chord diagram, the chord 4T relation and the chord VI relation to
combinations that vanish among arrow diagrams: for 4T the moved arrow end is a head, which is the
arrow 4T relation, or a tail, where TC and two arrow 4T relations with opposite directions of
the second chord cancel.

## Main results

* `WFoamB.Orientation.mk_orientSum_same`, `mk_orientSum_renumber`, `orientSum_swap`: the
  ways to write one chord diagram.
* `WFoamB.Orientation.mk_orientSum_fourT`, `mk_orientSum_vi`: the relations.
* `WFoamB.Orientation.respects_orientSum`: all of them, on relabelled diagrams.
-/

namespace WFoamB.Orientation

open Diagram SKTG ArrowFlow

/-- Substituting twice is substituting the composite. -/
theorem bindMarks_bindMarks {σ : Type} (f h : Mark → List Mark) (d : Diagram σ) :
    (d.bindMarks f).bindMarks h = d.bindMarks fun z => (f z).flatMap h := by
  simp only [bindMarks, setStrands, setLoops, mk, strands, loops, ends, vertices, caps, chords,
    List.map_map, Function.comp_def, List.flatMap_assoc]
  rfl

/-- An injective renaming commutes with placing a mark next to another. -/
theorem mapMarks_reattach {ρ : Mark → Mark} (hρ : Function.Injective ρ) (d : Diagram Unit)
    (m m' : Mark) (t : Bool) :
    (ArrowRel.reattach d m m' t).mapMarks ρ =
      ArrowRel.reattach (d.mapMarks ρ) (ρ m) (ρ m') t := by
  rw [ArrowRel.reattach, ArrowRel.reattach, ChordRel.mapMarks_eq_bindMarks,
    ChordRel.mapMarks_eq_bindMarks, bindMarks_bindMarks,
    bindMarks_bindMarks]
  congr 1
  funext z
  rw [List.flatMap_singleton]
  simp only [hρ.eq_iff]
  split_ifs <;> rfl

/-- An injective renaming commutes with taking a mark out. -/
theorem mapMarks_drop {ρ : Mark → Mark} (hρ : Function.Injective ρ) (d : Diagram Unit)
    (m : Mark) :
    (d.bindMarks fun e => if e = m then [] else [e]).mapMarks ρ =
      (d.mapMarks ρ).bindMarks fun e => if e = ρ m then [] else [e] := by
  rw [ChordRel.mapMarks_eq_bindMarks, ChordRel.mapMarks_eq_bindMarks, bindMarks_bindMarks,
    bindMarks_bindMarks]
  congr 1
  funext z
  rw [List.flatMap_singleton]
  simp only [hρ.eq_iff]
  split_ifs <;> rfl

/-- Renaming commutes with putting a mark next to an end. -/
theorem mapMarks_insertAt {σ : Type} (ρ : Mark → Mark) (ε : End) (x : Mark) (d : Diagram σ) :
    (d.insertAt ε x).mapMarks ρ = (d.mapMarks ρ).insertAt ε (ρ x) := by
  simp only [insertAt, mapMarks, setStrands, setLoops, mk, strands, loops, ends, vertices, caps,
    chords, List.map_map, Function.comp_def]
  congr 4
  refine List.map_congr_left fun s _ => ?_
  split_ifs <;> simp

/-! ### Directions of the chords -/

/-- Exchanging the two marks of the chords of a set twice gives them back. -/
theorem flipMark_flipMark (T : Finset ℕ) (z : Mark) : flipMark T (flipMark T z) = z := by
  rcases z with (k | k) | _
  · change flipMark T (if k ∈ T then Mark.under k else Mark.over k) = Mark.over k
    by_cases h : k ∈ T <;> simp [h, flipMark]
  · change flipMark T (if k ∈ T then Mark.over k else Mark.under k) = Mark.under k
    by_cases h : k ∈ T <;> simp [h, flipMark]
  · rfl

theorem flipMark_injective (T : Finset ℕ) : Function.Injective (flipMark T) :=
  Function.LeftInverse.injective (flipMark_flipMark T)

/-- A wen is the only mark sent to a wen. -/
theorem flipMark_ne_wen (T : Finset ℕ) {z : Mark} (h : z ≠ Mark.wen) :
    flipMark T z ≠ Mark.wen := fun e =>
  h (flipMark_injective T (show flipMark T z = flipMark T Mark.wen from e))

/-- A diagram stays valid when some of its chords change direction. -/
theorem valid_flip {f : Diagram Unit} (hf : f.Valid) (T : Finset ℕ) :
    (f.mapMarks (flipMark T)).Valid := by
  have hw : ∀ l : List Mark, (l.map (flipMark T)).filter (fun x => x ≠ Mark.wen) =
      (l.filter fun x => x ≠ Mark.wen).map (flipMark T) := by
    intro l
    rw [List.filter_map]
    refine congrArg (List.map _) (List.filter_congr fun z _ => decide_eq_decide.2 ?_)
    exact ⟨fun h e => h (by rw [e]; rfl), flipMark_ne_wen T⟩
  refine ⟨?_, ?_⟩
  · rw [ChordRel.mapMarks_eq_bindMarks]
    have e : (f.bindMarks fun z => [flipMark T z]).strandEnds = f.strandEnds := by
      simp [strandEnds, bindMarks, setStrands, setLoops, mk, strands, List.flatMap_map]
    rw [e]
    exact hf.1
  · rw [marks_mapMarks, hw]
    refine (hf.2.map _).trans ?_
    rw [List.map_flatMap]
    refine List.Perm.flatMap_left _ fun k _ => ?_
    change List.Perm [flipMark T (Mark.over k), flipMark T (Mark.under k)] _
    by_cases h : k ∈ T
    · simp only [flipMark, h, if_true]
      exact List.Perm.swap _ _ _
    · simp only [flipMark, h, if_false]
      exact List.Perm.refl _

variable (K : Type*) [Field K] (o : Bool)

/-- The sum of the arrow diagrams that directing the chords of `f` gives. -/
noncomputable def orientSum (f : Diagram Unit) : Diagram Unit →₀ K :=
  ∑ T ∈ (Finset.range f.chords.length).powerset, Finsupp.single (f.mapMarks (flipMark T)) 1

/-- The sums for the terms of a combination with integer coefficients. -/
noncomputable def orientTerms (ts : List (ℤ × Diagram Unit)) : Diagram Unit →₀ K :=
  (ts.map fun t => (t.1 : K) • orientSum K t.2).sum

variable {K o}

theorem mk_eq_of_rel {d d' : Diagram Unit} (hd : d.Valid) (hd' : d'.Valid)
    (h : Same d d' ∨ ∃ σ : ℕ → ℕ, d' = d.mapMarks (Mark.map σ)) :
    ArrowSpace.of K o d = ArrowSpace.of K o d' := by
  rw [ArrowSpace.of, ArrowSpace.of, ← sub_eq_zero, ← map_sub]
  refine (Submodule.Quotient.mk_eq_zero _).2 (ArrowSpace.subset_ideal K o ?_)
  unfold ArrowRel
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨d, d', hd, hd', h, rfl⟩)))))

theorem mk_orientSum (f : Diagram Unit) :
    ArrowSpace.mk K o (orientSum K f) =
      ∑ T ∈ (Finset.range f.chords.length).powerset,
        ArrowSpace.of K o (f.mapMarks (flipMark T)) := by
  rw [orientSum, map_sum]
  rfl

/-- Diagrams equal as diagrams on a skeleton have equal sums. -/
theorem mk_orientSum_same {f f' : Diagram Unit} (hf : f.Valid) (hf' : f'.Valid)
    (h : Same f f') :
    ArrowSpace.mk K o (orientSum K f) = ArrowSpace.mk K o (orientSum K f') := by
  rw [mk_orientSum, mk_orientSum, h.2.2.2.1]
  exact Finset.sum_congr rfl fun T _ =>
    mk_eq_of_rel (valid_flip hf T) (valid_flip hf' T) (Or.inl (h.mapMarks _))

/-- The renumbering of a valid diagram into a valid diagram permutes the numbers. -/
theorem image_range_of_renumber {f : Diagram Unit} (hf : f.Valid) {σ : ℕ → ℕ}
    (hf' : (f.mapMarks (Mark.map σ)).Valid) :
    Set.InjOn σ (Finset.range f.chords.length) ∧
      (Finset.range f.chords.length).image σ = Finset.range f.chords.length := by
  set N := f.chords.length with hN
  have hlen : (f.mapMarks (Mark.map σ)).chords.length = N := rfl
  have hwf : ∀ l : List Mark, (l.map (Mark.map σ)).filter (fun x => x ≠ Mark.wen) =
      (l.filter fun x => x ≠ Mark.wen).map (Mark.map σ) := by
    intro l
    rw [List.filter_map]
    refine congrArg (List.map _) (List.filter_congr fun z _ => decide_eq_decide.2 ?_)
    rcases z with (k | k) | _
    · exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
    · exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
    · exact Iff.rfl
  have hp : ((f.marks.filter fun x => x ≠ Mark.wen).map (Mark.map σ)).Perm
      ((List.range N).flatMap fun c => [Mark.over c, Mark.under c]) := by
    have := hf'.2
    rwa [marks_mapMarks, hwf, hlen] at this
  have hnd : ((f.marks.filter fun x => x ≠ Mark.wen).map (Mark.map σ)).Nodup :=
    hp.nodup_iff.2 (nodup_flatMap_passages List.nodup_range)
  have hmem : ∀ i < N, Mark.over i ∈ f.marks.filter fun x => x ≠ Mark.wen := fun i hi =>
    hf.2.mem_iff.2 (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩)
  have hinj : Set.InjOn σ (Finset.range N) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    exact SKTG.over_inj (List.inj_on_of_nodup_map hnd (hmem i hi) (hmem j hj)
      (congrArg Mark.over hij))
  refine ⟨hinj, Finset.eq_of_subset_of_card_le (fun x hx => ?_)
    (by rw [Finset.card_image_of_injOn hinj])⟩
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨k, hk, h⟩ := List.mem_flatMap.1
    (hp.mem_iff.1 (List.mem_map.2 ⟨_, hmem i (Finset.mem_range.1 hi), rfl⟩))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · rw [SKTG.over_inj (a := σ i) h]
    exact Finset.mem_range.2 (List.mem_range.1 hk)
  · exact absurd h (SKTG.over_ne _ _)

/-- Renumbering the chords gives equal sums. -/
theorem mk_orientSum_renumber {f : Diagram Unit} (hf : f.Valid) {σ : ℕ → ℕ}
    (hf' : (f.mapMarks (Mark.map σ)).Valid) :
    ArrowSpace.mk K o (orientSum K f) =
      ArrowSpace.mk K o (orientSum K (f.mapMarks (Mark.map σ))) := by
  obtain ⟨hinj, him⟩ := image_range_of_renumber hf hf'
  rw [mk_orientSum, mk_orientSum]
  set N := f.chords.length with hN
  rw [show (f.mapMarks (Mark.map σ)).chords.length = N from rfl]
  conv_rhs => rw [← him, Finset.powerset_image]
  rw [Finset.sum_image]
  · refine Finset.sum_congr rfl fun T hT => ?_
    have hval : (f.mapMarks (flipMark T)).Valid := valid_flip hf T
    have e : (f.mapMarks (Mark.map σ)).mapMarks (flipMark (T.image σ)) =
        (f.mapMarks (flipMark T)).mapMarks (Mark.map σ) := by
      rw [ChordRel.mapMarks_eq_bindMarks, ChordRel.mapMarks_eq_bindMarks,
        ChordRel.mapMarks_eq_bindMarks, ChordRel.mapMarks_eq_bindMarks, bindMarks_bindMarks,
        bindMarks_bindMarks]
      have hmark : ∀ z ∈ f.marks, ∀ k, z.chord = some k →
          (σ k ∈ T.image σ ↔ k ∈ T) := by
        intro z hz k hk
        refine ⟨fun h => ?_, Finset.mem_image_of_mem σ⟩
        obtain ⟨i, hi, hik⟩ := Finset.mem_image.1 h
        have hkN : k < N := by
          rcases hf.mark_lt hz with rfl | ⟨j, hj, rfl | rfl⟩
          · cases hk
          · cases hk; exact hj
          · cases hk; exact hj
        rwa [← hinj (Finset.mem_coe.2 (Finset.mem_powerset.1 hT hi))
          (by simpa using hkN) hik]
      have hw : ∀ w ∈ f.words,
          (w.flatMap fun z => List.flatMap (fun y => [flipMark (T.image σ) y]) [z.map σ]) =
            w.flatMap fun z => List.flatMap (fun y => [Mark.map σ y]) [flipMark T z] := by
        intro w hw
        refine List.flatMap_congr fun z hz => ?_
        have hzm : z ∈ f.marks := List.mem_flatten.2 ⟨w, hw, hz⟩
        rcases z with (k | k) | _
        · have := hmark _ hzm k rfl
          change [if σ k ∈ T.image σ then Mark.under (σ k) else Mark.over (σ k)] =
            [(if k ∈ T then Mark.under k else Mark.over k).map σ]
          by_cases hk : k ∈ T
          · rw [if_pos (this.2 hk), if_pos hk]; rfl
          · rw [if_neg (fun h => hk (this.1 h)), if_neg hk]; rfl
        · have := hmark _ hzm k rfl
          change [if σ k ∈ T.image σ then Mark.over (σ k) else Mark.under (σ k)] =
            [(if k ∈ T then Mark.over k else Mark.under k).map σ]
          by_cases hk : k ∈ T
          · rw [if_pos (this.2 hk), if_pos hk]; rfl
          · rw [if_neg (fun h => hk (this.1 h)), if_neg hk]; rfl
        · rfl
      simp only [bindMarks, setStrands, setLoops, mk, strands, loops, ends, vertices, caps,
        chords]
      congr 4
      · exact List.map_congr_left fun s hs => by
          rw [hw _ (List.mem_append_left _ (List.mem_map.2 ⟨s, hs, rfl⟩))]
      · congr 1
        exact List.map_congr_left fun w hs => hw _ (List.mem_append_right _ hs)
    rw [e]
    refine mk_eq_of_rel hval ?_ (Or.inr ⟨σ, rfl⟩)
    rw [← e]
    exact valid_flip hf' _
  · intro T hT S hS h
    refine Finset.ext fun i => ?_
    have key : ∀ {A B : Finset ℕ}, A ⊆ Finset.range N → B ⊆ Finset.range N →
        A.image σ = B.image σ → i ∈ A → i ∈ B := by
      intro A B hA hB hAB hi
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 (hAB ▸ Finset.mem_image_of_mem σ hi)
      rwa [← hinj (Finset.mem_coe.2 (hB hj)) (Finset.mem_coe.2 (hA hi)) hji]
    exact ⟨key (Finset.mem_powerset.1 hT) (Finset.mem_powerset.1 hS) h,
      key (Finset.mem_powerset.1 hS) (Finset.mem_powerset.1 hT) h.symm⟩

/-- Adding `b` to a set or taking it away. -/
def toggle (b : ℕ) (T : Finset ℕ) : Finset ℕ := if b ∈ T then T.erase b else insert b T

theorem mem_toggle {b k : ℕ} {T : Finset ℕ} :
    k ∈ toggle b T ↔ if k = b then k ∉ T else k ∈ T := by
  unfold toggle
  by_cases hb : b ∈ T <;> by_cases hk : k = b <;> simp [hb, hk]

theorem toggle_toggle (b : ℕ) (T : Finset ℕ) : toggle b (toggle b T) = T := by
  ext k
  rw [mem_toggle, mem_toggle]
  split_ifs <;> simp_all

theorem toggle_mem_powerset {b N : ℕ} (hb : b < N) {T : Finset ℕ}
    (hT : T ∈ (Finset.range N).powerset) : toggle b T ∈ (Finset.range N).powerset := by
  rw [Finset.mem_powerset] at hT ⊢
  intro k hk
  rw [mem_toggle] at hk
  split_ifs at hk with h
  · exact h ▸ Finset.mem_range.2 hb
  · exact hT hk

/-- Directing the chord `b` the other way, and then the chords of `T`. -/
theorem flipMark_swap (b : ℕ) (T : Finset ℕ) (z : Mark) :
    flipMark (toggle b T) z =
      if flipMark T z = Mark.over b then Mark.under b
      else if flipMark T z = Mark.under b then Mark.over b else flipMark T z := by
  have hou : ∀ p q, Mark.under p ≠ Mark.over q := fun p q h => SKTG.over_ne q p h.symm
  rcases z with (k | k) | _
  · change (if k ∈ toggle b T then Mark.under k else Mark.over k) =
      if (if k ∈ T then Mark.under k else Mark.over k) = Mark.over b then Mark.under b
      else if (if k ∈ T then Mark.under k else Mark.over k) = Mark.under b then Mark.over b
      else if k ∈ T then Mark.under k else Mark.over k
    by_cases hk : k = b
    · subst hk
      by_cases hT : k ∈ T <;> simp [mem_toggle, hT, hou]
    · have h1 : Mark.over k ≠ Mark.over b := fun h => hk (SKTG.over_inj h)
      have h2 : Mark.under k ≠ Mark.under b := fun h => hk (SKTG.under_inj h)
      by_cases hT : k ∈ T <;> simp [mem_toggle, hk, hT, hou, SKTG.over_ne, h1, h2]
  · change (if k ∈ toggle b T then Mark.over k else Mark.under k) =
      if (if k ∈ T then Mark.over k else Mark.under k) = Mark.over b then Mark.under b
      else if (if k ∈ T then Mark.over k else Mark.under k) = Mark.under b then Mark.over b
      else if k ∈ T then Mark.over k else Mark.under k
    by_cases hk : k = b
    · subst hk
      by_cases hT : k ∈ T <;> simp [mem_toggle, hT, hou]
    · have h1 : Mark.over k ≠ Mark.over b := fun h => hk (SKTG.over_inj h)
      have h2 : Mark.under k ≠ Mark.under b := fun h => hk (SKTG.under_inj h)
      by_cases hT : k ∈ T <;> simp [mem_toggle, hk, hT, hou, SKTG.over_ne, h1, h2]
  · rfl

/-- Exchanging the two ends of a chord gives the same sum. -/
theorem orientSum_swap {f : Diagram Unit} (hf : f.Valid) (c : ℕ) :
    orientSum K (f.swapMarks (Mark.over c) (Mark.under c)) = orientSum K f := by
  set N := f.chords.length with hN
  by_cases hc : c < N
  · refine Finset.sum_nbij' (toggle c) (toggle c) (fun T hT => toggle_mem_powerset hc hT)
      (fun T hT => toggle_mem_powerset hc hT) (fun T _ => toggle_toggle c T)
      (fun T _ => toggle_toggle c T) fun T _ => ?_
    rw [swapMarks, ChordRel.mapMarks_eq_bindMarks, ChordRel.mapMarks_eq_bindMarks,
      bindMarks_bindMarks, ChordRel.mapMarks_eq_bindMarks]
    congr 2
    funext z
    rw [List.flatMap_singleton]
    refine congrArg (fun x => [x]) ?_
    have h := flipMark_swap c T z
    have hi : ∀ y, flipMark T z = flipMark T y ↔ z = y := fun y => (flipMark_injective T).eq_iff
    by_cases hT : c ∈ T
    · have ho : flipMark T (Mark.over c) = Mark.under c := by simp [flipMark, hT]
      have hu : flipMark T (Mark.under c) = Mark.over c := by simp [flipMark, hT]
      by_cases h1 : z = Mark.over c
      · subst h1
        rw [if_pos rfl, h, ho, hu]
        simp [fun p q : ℕ => (SKTG.over_ne q p).symm]
      · by_cases h2 : z = Mark.under c
        · subst h2
          rw [if_neg h1, if_pos rfl, h, ho, hu]
          simp
        · have n1 : flipMark T z ≠ Mark.over c := fun e => h2 ((hi _).1 (e.trans hu.symm))
          have n2 : flipMark T z ≠ Mark.under c := fun e => h1 ((hi _).1 (e.trans ho.symm))
          rw [if_neg h1, if_neg h2, h, if_neg n1, if_neg n2]
    · have ho : flipMark T (Mark.over c) = Mark.over c := by simp [flipMark, hT]
      have hu : flipMark T (Mark.under c) = Mark.under c := by simp [flipMark, hT]
      by_cases h1 : z = Mark.over c
      · subst h1
        rw [if_pos rfl, h, ho, hu]
        simp
      · by_cases h2 : z = Mark.under c
        · subst h2
          rw [if_neg h1, if_pos rfl, h, ho, hu]
          simp [fun p q : ℕ => (SKTG.over_ne q p).symm]
        · have n1 : flipMark T z ≠ Mark.over c := fun e => h1 ((hi _).1 (e.trans ho.symm))
          have n2 : flipMark T z ≠ Mark.under c := fun e => h2 ((hi _).1 (e.trans hu.symm))
          rw [if_neg h1, if_neg h2, h, if_neg n1, if_neg n2]
  · have hid : f.swapMarks (Mark.over c) (Mark.under c) = f := by
      have hne : ∀ z ∈ f.marks, z ≠ Mark.over c ∧ z ≠ Mark.under c := by
        intro z hz
        rcases hf.mark_lt hz with rfl | ⟨j, hj, rfl | rfl⟩
        · exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
        · exact ⟨fun h => hc (SKTG.over_inj h ▸ hj), SKTG.over_ne _ _⟩
        · exact ⟨fun h => SKTG.over_ne _ _ h.symm, fun h => hc (SKTG.under_inj h ▸ hj)⟩
      have hw : ∀ w ∈ f.words, (w.map fun z => if z = Mark.over c then Mark.under c
          else if z = Mark.under c then Mark.over c else z) = w := fun w hw =>
        (List.map_congr_left (g := id) fun z hz => by
          obtain ⟨h1, h2⟩ := hne z (List.mem_flatten.2 ⟨w, hw, hz⟩)
          rw [if_neg h1, if_neg h2]
          rfl).trans (List.map_id w)
      obtain ⟨E, V, C, S, L, X⟩ := f
      simp only [swapMarks, mapMarks, setStrands, setLoops, mk, strands, loops, ends, vertices,
        caps, chords]
      refine congrArg₂ (fun a b => (E, V, C, a, b, X)) ?_ ?_
      · exact (List.map_congr_left (g := id) fun s hs => by
          rw [hw _ (List.mem_append_left _ (List.mem_map.2 ⟨s, hs, rfl⟩))]
          rfl).trans (List.map_id S)
      · exact (List.map_congr_left (g := id) fun w hs =>
          hw _ (List.mem_append_right _ hs)).trans (List.map_id L)
    rw [hid]

/-! ### The relations -/

theorem mk_formalSum_rel {ts : List (ℤ × Diagram Unit)}
    (h : ArrowRel.formalSum K ts ∈ ArrowRel K o) :
    (ts.map fun t => (t.1 : K) • ArrowSpace.of K o t.2).sum = 0 := by
  have e : ArrowSpace.mk K o (ArrowRel.formalSum K ts) =
      (ts.map fun t => (t.1 : K) • ArrowSpace.of K o t.2).sum := by
    rw [ArrowRel.formalSum, map_list_sum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    rw [Function.comp_apply, ArrowSpace.of, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [← e]
  exact (Submodule.Quotient.mk_eq_zero _).2 (ArrowSpace.subset_ideal K o h)

theorem mk_orientTerms {ts : List (ℤ × Diagram Unit)} {N : ℕ}
    (hN : ∀ t ∈ ts, t.2.chords.length = N) :
    ArrowSpace.mk K o (orientTerms K ts) =
      ∑ T ∈ (Finset.range N).powerset,
        (ts.map fun t => (t.1 : K) • ArrowSpace.of K o (t.2.mapMarks (flipMark T))).sum := by
  rw [orientTerms, map_list_sum, List.map_map]
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [List.map_cons, List.sum_cons, ih fun u hu => hN u (List.mem_cons_of_mem _ hu)]
    simp only [Function.comp_apply, List.map_cons, List.sum_cons]
    rw [Finset.sum_add_distrib, map_smul, mk_orientSum, hN t List.mem_cons_self, Finset.smul_sum]

/-- **The chord VI relation** becomes arrow VI relations. -/
theorem mk_orientSum_vi {f : Diagram Unit} (hf : f.Valid) {v : ℕ} (hv : v < f.vertices.length)
    {m : Mark} (hm : m ∈ f.marks) (hw : m ≠ Mark.wen) :
    ArrowSpace.mk K o (orientTerms K (ArrowRel.viTerms f v m)) = 0 := by
  rw [mk_orientTerms (N := f.chords.length) (fun t ht => by
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 ht; rfl)]
  refine Finset.sum_eq_zero fun T _ => ?_
  have hρ := flipMark_injective T
  have e : (ArrowRel.viTerms f v m).map (fun t => (t.1, t.2.mapMarks (flipMark T))) =
      ArrowRel.viTerms (f.mapMarks (flipMark T)) v (flipMark T m) := by
    unfold ArrowRel.viTerms
    rw [List.map_map]
    refine List.map_congr_left fun l _ => ?_
    have ho : (f.mapMarks (flipMark T)).isOut (End.leg v l) = f.isOut (End.leg v l) := by
      unfold isOut strandInto
      change (List.find? _ (f.strands.map _)).isSome = _
      rw [List.find?_map, Option.isSome_map]
      rfl
    simp only [Function.comp_apply, ho, mapMarks_insertAt, mapMarks_drop hρ]
  have := mk_formalSum_rel (K := K) (o := o) (ts := ArrowRel.viTerms (f.mapMarks (flipMark T)) v
    (flipMark T m)) ?_
  · rw [← e, List.map_map] at this
    exact this
  · unfold ArrowRel
    refine Or.inl (Or.inl (Or.inl (Or.inr ⟨_, v, _, valid_flip hf T, Finset.mem_range.2 hv, ?_,
      flipMark_ne_wen T hw, rfl⟩)))
    rw [marks_mapMarks]
    exact List.mem_map_of_mem hm

/-- The difference of the two placements of the mark `m` next to the mark `m'`. -/
noncomputable def around (g : Diagram Unit) (m m' : Mark) : ArrowSpace.Raw K o :=
  ArrowSpace.of K o (ArrowRel.reattach g m m' true) -
    ArrowSpace.of K o (ArrowRel.reattach g m m' false)

theorem around_add_eq_zero {g : Diagram Unit} (hg : g.Valid) {a b : ℕ} (ha : a < g.chords.length)
    (hb : b < g.chords.length) (hab : a ≠ b) :
    around (K := K) (o := o) g (Mark.under a) (Mark.over b) +
      around g (Mark.under a) (Mark.under b) = 0 := by
  have := mk_formalSum_rel (K := K) (o := o) (ts := ArrowRel.fourTTerms g a b) (by
    unfold ArrowRel
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨g, a, b, hg, Finset.mem_range.2 ha,
      Finset.mem_range.2 hb, hab, Or.inr rfl⟩))))))
  simp only [ArrowRel.fourTTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_one, Int.cast_neg, one_smul, neg_smul, add_zero] at this
  rw [← this, around, around]
  abel

theorem around_tc {g : Diagram Unit} (hg : g.Valid) {a b : ℕ} (ha : a < g.chords.length)
    (hb : b < g.chords.length) (hab : a ≠ b) :
    around (K := K) (o := o) g (Mark.over a) (Mark.over b) = 0 := by
  have := mk_formalSum_rel (K := K) (o := o) (ts := ArrowRel.tcTerms g a b) (by
    unfold ArrowRel
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨g, a, b, hg, Finset.mem_range.2 ha,
      Finset.mem_range.2 hb, hab, Or.inl rfl⟩))))))
  simp only [ArrowRel.tcTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_one, Int.cast_neg, one_smul, neg_smul, add_zero] at this
  rw [← this, around]
  abel

/-- The tail of `a` moved next to the head of `b`, with `b` in its two directions: the two
differences cancel. -/
theorem around_swap {g : Diagram Unit} (hg : g.Valid) {a b : ℕ} (ha : a < g.chords.length)
    (hb : b < g.chords.length) (hab : a ≠ b)
    (hg' : (g.swapMarks (Mark.over b) (Mark.under b)).Valid) :
    around (K := K) (o := o) g (Mark.over a) (Mark.under b) +
      around (g.swapMarks (Mark.over b) (Mark.under b)) (Mark.over a) (Mark.under b) = 0 := by
  set g' := g.swapMarks (Mark.over b) (Mark.under b) with hg'def
  have hou : ∀ p q, Mark.under p ≠ Mark.over q := fun p q h => SKTG.over_ne q p h.symm
  have hoo : Mark.over a ≠ Mark.over b := fun h => hab (SKTG.over_inj h)
  have huu : Mark.under a ≠ Mark.under b := fun h => hab (SKTG.under_inj h)
  -- the tail of `a` next to the head of `b`, exchanged for the head of `b` next to the one of `a`
  have key : ∀ x : Diagram Unit, x.Valid → a < x.chords.length → b < x.chords.length →
      around (K := K) (o := o) x (Mark.over a) (Mark.under b) =
        around (ArrowRel.reattach x (Mark.over a) (Mark.under b) true) (Mark.under b)
          (Mark.under a) := by
    intro x hx hxa hxb
    set A := ArrowRel.reattach x (Mark.over a) (Mark.under b) true with hA
    have hAv : A.Valid := valid_reattach hx (SKTG.over_ne a b) (fun h => (by cases h))
      (fun h => (by cases h)) (over_mem_marks hx hxa) (under_mem_marks hx hxb) true
    have h1 := around_add_eq_zero (K := K) (o := o) hAv (a := b) (b := a) hxb hxa hab.symm
    have e1 : ArrowRel.reattach A (Mark.under b) (Mark.over a) true =
        ArrowRel.reattach x (Mark.over a) (Mark.under b) false := by
      rw [hA, ArrowRel.reattach, ArrowRel.reattach, bindMarks_bindMarks, ArrowRel.reattach]
      congr 1
      funext z
      by_cases h1 : z = Mark.over a
      · simp [h1]
      · by_cases h2 : z = Mark.under b <;> simp [h1, h2, hou, SKTG.over_ne]
    have e2 : ArrowRel.reattach A (Mark.under b) (Mark.over a) false = A := by
      rw [hA, ArrowRel.reattach, ArrowRel.reattach, bindMarks_bindMarks]
      congr 1
      funext z
      by_cases h1 : z = Mark.over a
      · simp [h1]
      · by_cases h2 : z = Mark.under b <;> simp [h1, h2, hou, SKTG.over_ne]
    have h2 : around (K := K) (o := o) A (Mark.under b) (Mark.over a) =
        -around x (Mark.over a) (Mark.under b) := by
      rw [around, around, e1, e2, neg_sub]
    rw [h2, neg_add_eq_zero] at h1
    exact h1
  rw [key g hg ha hb, key g' hg' ha hb]
  set A := ArrowRel.reattach g (Mark.over a) (Mark.under b) true with hA
  set A' := ArrowRel.reattach g' (Mark.over a) (Mark.under b) true with hA'
  have hAv : A.Valid := valid_reattach hg (SKTG.over_ne a b) (fun h => (by cases h))
    (fun h => (by cases h)) (over_mem_marks hg ha) (under_mem_marks hg hb) true
  have hA'v : A'.Valid := valid_reattach hg' (SKTG.over_ne a b) (fun h => (by cases h))
    (fun h => (by cases h)) (over_mem_marks hg' ha) (under_mem_marks hg' hb) true
  have hr : ∀ (y : Diagram Unit) (t : Bool), y.Valid → a < y.chords.length →
      b < y.chords.length →
      (ArrowRel.reattach y (Mark.under b) (Mark.under a) t).Valid := fun y t hy hya hyb =>
    valid_reattach hy huu.symm (fun h => (by cases h)) (fun h => (by cases h))
      (under_mem_marks hy hyb) (under_mem_marks hy hya) t
  have hsw : ∀ t : Bool, ArrowRel.reattach A' (Mark.under b) (Mark.under a) (!t) =
      (ArrowRel.reattach A (Mark.under b) (Mark.under a) t).mapMarks
        (Mark.map fun k => if k = a then b else if k = b then a else k) := by
    intro t
    rw [hA, hA', hg'def, swapMarks, ArrowRel.reattach, ArrowRel.reattach, ArrowRel.reattach,
      ArrowRel.reattach, ChordRel.mapMarks_eq_bindMarks, ChordRel.mapMarks_eq_bindMarks,
        bindMarks_bindMarks, bindMarks_bindMarks,
      bindMarks_bindMarks, bindMarks_bindMarks]
    congr 1
    funext z
    have hba := Ne.symm hab
    by_cases h1 : z = Mark.over a
    · subst h1
      cases t <;> simp [hoo, SKTG.over_ne, Mark.map]
    by_cases h2 : z = Mark.under a
    · subst h2
      cases t <;> simp [hou, huu, Mark.map, hba]
    by_cases h3 : z = Mark.over b
    · subst h3
      cases t <;> simp [hoo.symm, hou, SKTG.over_ne, Mark.map, hba]
    by_cases h4 : z = Mark.under b
    · subst h4
      cases t <;> simp [hoo.symm, hou, SKTG.over_ne, Mark.map]
    have hfix : z.map (fun k => if k = a then b else if k = b then a else k) = z := by
      rcases z with (k | k) | _
      · change Mark.over (if k = a then b else if k = b then a else k) = Mark.over k
        rw [if_neg fun h => h1 (by subst h; rfl), if_neg fun h => h3 (by subst h; rfl)]
      · change Mark.under (if k = a then b else if k = b then a else k) = Mark.under k
        rw [if_neg fun h => h2 (by subst h; rfl), if_neg fun h => h4 (by subst h; rfl)]
      · rfl
    simp [h1, h2, h3, h4, hfix]
  have e : ∀ t : Bool, ArrowSpace.of K o (ArrowRel.reattach A' (Mark.under b) (Mark.under a) (!t)) =
      ArrowSpace.of K o (ArrowRel.reattach A (Mark.under b) (Mark.under a) t) := fun t =>
    (mk_eq_of_rel (hr A t hAv ha hb) (hr A' (!t) hA'v ha hb) (Or.inr ⟨_, hsw t⟩)).symm
  have et := e true
  have ef := e false
  simp only [Bool.not_true, Bool.not_false] at et ef
  rw [around, around, et, ef]
  abel

/-- **The chord 4T relation** becomes zero among arrow diagrams. -/
theorem mk_orientSum_fourT {f : Diagram Unit} (hf : f.Valid) {a b : ℕ} (ha : a < f.chords.length)
    (hb : b < f.chords.length) (hab : a ≠ b) :
    ArrowSpace.mk K o (orientTerms K (ArrowRel.fourTTerms f a b)) = 0 := by
  rw [mk_orientTerms (N := f.chords.length) (fun t ht => by
    simp only [ArrowRel.fourTTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> rfl)]
  -- only the tail of `a` moved next to the head of `b` remains
  set F : Finset ℕ → ArrowSpace.Raw K o := fun T =>
    if a ∈ T then around (f.mapMarks (flipMark T)) (Mark.over a) (Mark.under b) else 0 with hF
  rw [Finset.sum_congr rfl (g := F)]
  · refine Finset.sum_involution (fun T _ => toggle b T) (fun T hT => ?_) (fun T _ _ h => ?_)
      (fun T hT => toggle_mem_powerset hb hT) fun T _ => toggle_toggle b T
    · have hiff : a ∈ toggle b T ↔ a ∈ T := by simp [mem_toggle, hab]
      simp only [hiff]
      by_cases haT : a ∈ T
      · rw [if_pos haT, if_pos haT]
        have e : f.mapMarks (flipMark (toggle b T)) =
            (f.mapMarks (flipMark T)).swapMarks (Mark.over b) (Mark.under b) := by
          rw [swapMarks, ChordRel.mapMarks_eq_bindMarks, ChordRel.mapMarks_eq_bindMarks,
            ChordRel.mapMarks_eq_bindMarks, bindMarks_bindMarks]
          congr 1
          funext z
          rw [List.flatMap_singleton, flipMark_swap]
        rw [e]
        exact around_swap (valid_flip hf T) ha hb hab (e ▸ valid_flip hf _)
      · rw [if_neg haT, if_neg haT, add_zero]
    · have := congrArg (b ∈ ·) h
      simp [mem_toggle] at this
  intro T _
  have hρ := flipMark_injective T
  have hv := valid_flip hf T
  simp only [ArrowRel.fourTTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_one, Int.cast_neg, one_smul, neg_smul, add_zero, mapMarks_reattach hρ, hF]
  set g := f.mapMarks (flipMark T) with hgdef
  by_cases haT : a ∈ T <;> by_cases hbT : b ∈ T <;>
    simp only [flipMark, haT, hbT, if_true, if_false]
  · have := around_tc (K := K) (o := o) hv ha hb hab
    rw [around, sub_eq_zero] at this
    rw [around, this]
    abel
  · have := around_tc (K := K) (o := o) hv ha hb hab
    rw [around, sub_eq_zero] at this
    rw [around, this]
    abel
  · rw [← around_add_eq_zero (K := K) (o := o) hv ha hb hab, around, around]
    abel
  · rw [← around_add_eq_zero (K := K) (o := o) hv ha hb hab, around, around]
    abel

/-! ### Relations on relabelled diagrams -/

/-- Relabelling commutes with the placements of 4T. -/
theorem relabel_fourTTerms (T : ℕ → Bool) (d : Diagram Unit) (a b : ℕ) :
    (ArrowRel.fourTTerms d a b).map (fun t => (t.1, relabel T t.2)) =
      ArrowRel.fourTTerms (relabel T d) a b := by
  simp only [ArrowRel.fourTTerms, ArrowRel.reattach, List.map_cons, List.map_nil,
    relabel_bindMarks]

/-- Relabelling permutes the placements of VI. -/
theorem relabel_viTerms_perm (T : ℕ → Bool) (d : Diagram Unit) (v : ℕ) (m : Mark) :
    ((ArrowRel.viTerms d v m).map fun t => (t.1, relabel T t.2)).Perm
      (ArrowRel.viTerms (relabel T d) v m) := by
  unfold ArrowRel.viTerms
  rw [List.map_map]
  have hperm : ((List.finRange 3).map fun l => flipLeg (T v) l).Perm (List.finRange 3) := by
    cases T v <;> decide
  refine List.Perm.trans (List.Perm.of_eq ?_) (hperm.map _)
  rw [List.map_map]
  refine List.map_congr_left fun l _ => ?_
  have ho : (relabel T d).isOut (flipEnd T (End.leg v l)) = d.isOut (End.leg v l) :=
    isOut_mapEnds (flipEnd_injective T) (End.leg v l) d
  simp only [Function.comp_apply, relabel_insertAt, relabel_bindMarks]
  rw [show End.leg v (flipLeg (T v) l) = flipEnd T (End.leg v l) from rfl, ho]

/-- Diagrams of one shape have edges starting at the same ends. -/
theorem isSome_strandFrom_of_sameShape {d d' : Diagram Unit} (h : ChordRel.SameShape d d')
    (ε : End) : (d'.strandFrom ε).isSome = (d.strandFrom ε).isSome := by
  have e : ∀ x : Diagram Unit, (x.strandFrom ε).isSome = true ↔
      ε ∈ (x.strands.map fun s => (s.1, s.2.2)).map Prod.fst := fun x => by
    simp [strandFrom, List.find?_isSome]
  exact Bool.eq_iff_iff.2 (((e d').trans (h.2.2.1.map Prod.fst).mem_iff).trans (e d).symm)

/-- **Directing the chords respects the relations of chord diagrams**: on the diagrams whose
legs are exchanged by types that depend only on the vertices and on the ends at which the edges
start, two writings of one chord diagram have one sum, and 4T and VI give zero. -/
theorem respects_orientSum (F : Diagram Unit → ℕ → Bool)
    (hF : ∀ d d' : Diagram Unit, d'.vertices = d.vertices →
      (∀ ε, (d'.strandFrom ε).isSome = (d.strandFrom ε).isSome) → F d' = F d) :
    ChordRel.Respects K fun d => ArrowSpace.mk K o (orientSum K (relabel (F d) d)) := by
  have hshape : ∀ {d d' : Diagram Unit}, ChordRel.SameShape d d' → F d' = F d := fun {d d'} h =>
    hF d d' h.2.1 (isSome_strandFrom_of_sameShape h)
  have hsum : ∀ (T : ℕ → Bool) (ts : List (ℤ × Diagram Unit)),
      ChordRel.evalTerms K (fun e => ArrowSpace.mk K o (orientSum K (relabel T e))) ts =
        ArrowSpace.mk K o (orientTerms K (ts.map fun t => (t.1, relabel T t.2))) := by
    intro T ts
    rw [orientTerms, map_list_sum, ChordRel.evalTerms, List.map_map, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun t _ => (map_smul _ _ _).symm)
  have hmap : ∀ (T : ℕ → Bool) (g : Mark → Mark) (d : Diagram Unit),
      relabel T (d.mapMarks g) = (relabel T d).mapMarks g := fun T g d => by
    rw [ChordRel.mapMarks_eq_bindMarks, ChordRel.mapMarks_eq_bindMarks, relabel_bindMarks]
  refine ⟨fun d d' _ hd hd' h => ?_, fun d a b _ hd ha hb hab => ?_,
    fun d v m _ hd hv hm => ?_⟩
  · show ArrowSpace.mk K o (orientSum K (relabel (F d) d)) =
      ArrowSpace.mk K o (orientSum K (relabel (F d') d'))
    rw [hshape h.sameShape]
    have hf := valid_relabel (F d) hd.1
    have hf' := valid_relabel (F d) hd'.1
    rcases h with h | ⟨σ, rfl⟩ | ⟨c, rfl⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      refine mk_orientSum_same hf hf' ⟨h1, ?_, h3, h4, h5.map _, List.Perm.of_eq h6⟩
      exact congrArg (fun V : List Bool => (List.range V.length).map (F d)) h2
    · rw [hmap] at hf' ⊢
      exact mk_orientSum_renumber hf hf'
    · rw [swapMarks, hmap]
      exact congrArg (ArrowSpace.mk K o) (orientSum_swap hf c).symm
  · rw [ChordRel.evalTerms_congr
      (G := fun e => ArrowSpace.mk K o (orientSum K (relabel (F d) e))) fun t ht => by
        rw [hshape (ChordRel.of_mem_fourTTerms hd ha hb hab ht).2],
      hsum, relabel_fourTTerms]
    exact mk_orientSum_fourT (valid_relabel _ hd.1) ha hb hab
  · rw [ChordRel.evalTerms_congr
      (G := fun e => ArrowSpace.mk K o (orientSum K (relabel (F d) e))) fun t ht => by
        rw [hshape (ChordRel.of_mem_viTerms hd hv hm ht).2],
      hsum]
    have hperm : orientTerms K ((ArrowRel.viTerms d v m).map fun t => (t.1, relabel (F d) t.2)) =
        orientTerms K (ArrowRel.viTerms (relabel (F d) d) v m) :=
      ((relabel_viTerms_perm (F d) d v m).map _).sum_eq
    rw [hperm]
    refine mk_orientSum_vi (valid_relabel _ hd.1) ?_ ?_ (hd.ne_wen hm)
    · change v < ((List.range d.vertices.length).map (F d)).length
      simpa using hv
    · have e : (relabel (F d) d).marks = d.marks :=
        congrArg List.flatten (words_mapEnds (flipEnd (F d)) d)
      rwa [e]

end WFoamB.Orientation
