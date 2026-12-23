/-
A bead on a strand becomes a connected sum under the closure to circles.
-/
import Canon.Lemmas.ChordDiagram.Completion
import Canon.Lemmas.StrandChord.CircleClosure
import Canon.Lemmas.StrandChord.ClosuresCap
import Canon.Lemmas.StrandChord.GlueBead
import Canon.Lemmas.StrandChord.GluePull
import Canon.Lemmas.StrandChord.PlatHump

/-!
# Beads under the closure to circles

A bead on the strand `s` is an element on one strand placed on `s`.  It commutes with every
diagram, and the closure to circles turns it into the connected sum, along the circle of `s`, with
the closure of the element to one circle.

## Main results

* `StrandChord.ChordAlgebra.closures_of_eq_of`: the closure of a diagram as the class of its
  words, strand by strand, with the chords named without repetition.
* `StrandChord.ChordAlgebra.closures_mul_pull_beadOn`: a bead becomes a connected sum.
* `StrandChord.closures_component_mul_pull_beadOn`: the same for formal sums, degree by degree.
-/

open Finset

namespace StrandChord

open ChordDiagram

variable {ι : Type*} [DecidableEq ι] {k : ℕ}

namespace Diagram

/-- The word of a strand, read from the top, with the chords named by `e`. -/
theorem map_strandLetters (D : Diagram ι) (e : Sym2 (ι × ℕ) → ℕ) (x : ι) :
    (D.strandLetters x).map (fun L => (L.image e).sup id) =
      (List.range (D.count x)).reverse.map fun h =>
        ((chordsAt D.chords (x, h)).image e).sup id := by
  rw [strandLetters, List.map_map]
  rfl

/-- At an end point of a diagram ends exactly one chord. -/
theorem exists_chordsAt_eq (D : Diagram ι) {z : ι × ℕ} (hz : z ∈ chordPoints D.chords) :
    ∃ c ∈ D.chords, z ∈ c ∧ chordsAt D.chords z = {c} := by
  obtain ⟨c, hc, hzc⟩ := Raw.mem_points.mp hz
  refine ⟨c, hc, hzc, Finset.ext fun c' => ?_⟩
  simp only [chordsAt, mem_filter, mem_singleton]
  exact ⟨fun h => D.isValid_chords.eq_of_mem h.1 hc h.2 hzc, fun h => h ▸ ⟨hc, hzc⟩⟩

/-- The words of the circles of a diagram, read strand by strand with the chords named without
repetition, form a Gauss code. -/
theorem isCode_flatMap_strandLetters {comp : ι → Fin k} {o : Fin k → List ι}
    (ho : ∀ s i, s ∈ o i ↔ comp s = i) (hnd : ∀ i, (o i).Nodup) (D : Diagram ι)
    {e : Sym2 (ι × ℕ) → ℕ} (he : Set.InjOn e (D.chords : Set (Sym2 (ι × ℕ)))) :
    IsCode fun i => (o i).flatMap fun x =>
      (D.strandLetters x).map fun L => (L.image e).sup id := by
  set g : ι × ℕ → ℕ := fun z => ((chordsAt D.chords z).image e).sup id with hg
  set l : Fin k → List (ι × ℕ) := fun i =>
    (o i).flatMap fun s => (List.range (D.count s)).reverse.map fun h => (s, h) with hl
  have hw : (fun i => (o i).flatMap fun x =>
      (D.strandLetters x).map fun L => (L.image e).sup id) = fun i => (l i).map g := by
    funext i
    simp only [hl, hg, map_strandLetters, List.map_flatMap, List.map_map]
    rfl
  have hmem : ∀ i z, z ∈ l i ↔ z ∈ chordPoints D.chords ∧ comp z.1 = i := by
    intro i z
    simp only [hl, List.mem_flatMap, List.mem_map, List.mem_reverse, List.mem_range]
    constructor
    · rintro ⟨s, hs, h, hh, rfl⟩
      exact ⟨(D.mem_points_iff s h).mpr hh, (ho s i).mp hs⟩
    · rintro ⟨hz, hzi⟩
      exact ⟨z.1, (ho z.1 i).mpr hzi, z.2, (D.mem_points_iff z.1 z.2).mp hz, rfl⟩
  have hlnd : ∀ i, (l i).Nodup := by
    intro i
    rw [hl, List.nodup_flatMap]
    refine ⟨fun s _ => (List.nodup_reverse.mpr List.nodup_range).map fun p q h =>
      (Prod.mk.inj h).2, (hnd i).imp fun {s s'} hne z hz hz' => ?_⟩
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hz
    obtain ⟨q, -, hq⟩ := List.mem_map.mp hz'
    exact hne (Prod.mk.inj hq).1.symm
  rw [hw]
  intro i p hp
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hp
  obtain ⟨c, hc, hzc, hce⟩ := D.exists_chordsAt_eq ((hmem i z).mp hz).1
  have hset : ∀ j,
      ((l j).map g).count (g z) = (c.toFinset.filter fun y => comp y.1 = j).card := by
    intro j
    rw [List.count, List.countP_map, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((hlnd j).filter _)]
    refine congrArg Finset.card (Finset.ext fun y => ?_)
    simp only [List.mem_toFinset, List.mem_filter, Function.comp_apply, beq_iff_eq, hmem,
      mem_filter, Sym2.mem_toFinset]
    constructor
    · rintro ⟨⟨hy, hyj⟩, hgy⟩
      refine ⟨?_, hyj⟩
      obtain ⟨c', hc', hyc', hce'⟩ := D.exists_chordsAt_eq hy
      simp only [hg, hce, hce', image_singleton, sup_singleton, id] at hgy
      rw [← he hc' hc hgy]
      exact hyc'
    · rintro ⟨hyc, hyj⟩
      have hy : y ∈ chordPoints D.chords := Raw.mem_points.mpr ⟨c, hc, hyc⟩
      obtain ⟨c', hc', hyc', hce'⟩ := D.exists_chordsAt_eq hy
      exact ⟨⟨hy, hyj⟩, by
        simp only [hg, hce, hce', D.isValid_chords.eq_of_mem hc' hc hyc' hyc]⟩
  rw [Finset.sum_congr rfl fun j _ => hset j,
    ← Finset.card_eq_sum_card_fiberwise fun y _ => Finset.mem_coe.mpr (Finset.mem_univ _)]
  exact Sym2.card_toFinset_of_not_isDiag _ (D.not_isDiag c hc)

/-- A diagram on one strand, moved to the strand `s`: its chords. -/
theorem chords_glue_single (s : ι) (D : Diagram (Fin 1)) :
    (D.glue (fun _ => (s, 0)) fun _ => false).chords =
      D.chords.image (Sym2.map fun z : Fin 1 × ℕ => (s, z.2)) := by
  have e : gluePt (fun _ : Fin 1 => (s, 0)) (fun _ => false) (2 * D.degree) =
      fun z : Fin 1 × ℕ => (s, z.2) := by
    funext z
    simp [gluePt]
  have hv := isValid_image_gluePt (p := fun _ : Fin 1 => (s, 0))
    (fun a b _ => Subsingleton.elim a b) (fun _ => false) D
  rw [e] at hv
  unfold glue
  rw [e]
  refine chords_ofRaw hv ?_
  intro x hx m hm
  rw [Raw.points_image, Finset.mem_image] at hx ⊢
  obtain ⟨z, hz, rfl⟩ := hx
  exact ⟨(z.1, m), D.isLower_points z hz m hm, rfl⟩

/-- A diagram on one strand, moved to the strand `s`: the number of end points on a strand. -/
theorem count_glue_single (s : ι) (D : Diagram (Fin 1)) (x : ι) :
    (D.glue (fun _ => (s, 0)) fun _ => false).count x = if x = s then D.count 0 else 0 := by
  unfold count
  rw [chords_glue_single, Raw.points_image, Finset.filter_image]
  by_cases h : x = s
  · subst h
    rw [if_pos rfl, Finset.card_image_of_injective _ fun a b h =>
      Prod.ext (Subsingleton.elim _ _) (Prod.mk.inj h).2]
    exact congrArg Finset.card (Finset.filter_congr fun z _ => by simp [Subsingleton.elim z.1 0])
  · rw [if_neg h, Finset.filter_false_of_mem fun z _ => fun e => h e.symm, Finset.image_empty,
      Finset.card_empty]

/-- A diagram on one strand, moved to the strand `s`: the letters of the strands. -/
theorem strandLetters_glue_single (s : ι) (D : Diagram (Fin 1)) (x : ι) :
    (D.glue (fun _ => (s, 0)) fun _ => false).strandLetters x =
      if x = s then (D.strandLetters 0).map
        (Finset.image (Sym2.map fun z : Fin 1 × ℕ => (s, z.2))) else [] := by
  unfold strandLetters
  rw [count_glue_single, chords_glue_single]
  by_cases h : x = s
  · subst h
    rw [if_pos rfl, if_pos rfl, List.map_map]
    refine List.map_congr_left fun m hm => ?_
    rw [List.mem_reverse, List.mem_range] at hm
    exact chordsAt_image (φ := fun z : Fin 1 × ℕ => (x, z.2))
      (fun a _ b _ h => Prod.ext (Subsingleton.elim _ _) (Prod.mk.inj h).2)
      ((D.mem_points_iff 0 m).mpr hm)
  · rw [if_neg h, if_neg h]
    rfl

end Diagram

namespace ChordAlgebra

open Diagram

variable (R : Type*) [CommRing R]

/-- The closure of a diagram is the class of the words of the circles, read strand by strand with
the chords named without repetition. -/
theorem closures_of_eq_of {comp : ι → Fin k} {o : Fin k → List ι}
    (ho : ∀ s i, s ∈ o i ↔ comp s = i) (hnd : ∀ i, (o i).Nodup) (D : Diagram ι)
    {e : Sym2 (ι × ℕ) → ℕ} (he : Set.InjOn e (D.chords : Set (Sym2 (ι × ℕ)))) :
    closures R comp o (of R ι D) = Space.of R (OnCircles.mk _
      (D.isCode_flatMap_strandLetters ho hnd he)) := by
  have ha : ∀ x ∈ chordPoints D.chords, ∀ y ∈ chordPoints D.chords,
      ((chordsAt D.chords x).image e).sup id = ((chordsAt D.chords y).image e).sup id →
        chordsAt D.chords x = chordsAt D.chords y := by
    intro x hx y hy h
    obtain ⟨c, hc, -, hce⟩ := D.exists_chordsAt_eq hx
    obtain ⟨c', hc', -, hce'⟩ := D.exists_chordsAt_eq hy
    simp only [hce, hce', image_singleton, sup_singleton, id] at h
    rw [hce, hce', he hc hc' h]
  have h := closuresClass_glue_turn R ho hnd (fun _ => false) D
    (fun L => (L.image e).sup id) ha
  rw [Diagram.glue_eq_self fun _ _ => ⟨rfl, rfl⟩] at h
  rw [closures_of R (fun s => (ho s _).mpr rfl), h, ← Space.ofWords_of_isCode]
  simp only [Bool.false_eq_true, if_false, List.map_flatMap]

/-- A diagram with a bead, on a circle whose list begins with the strand of the bead. -/
theorem closures_pull_beadOn_mul_of [Fintype ι] {comp : ι → Fin k} {o : Fin k → List ι}
    (ho : ∀ s i, s ∈ o i ↔ comp s = i) (hnd : ∀ i, (o i).Nodup) {s : ι} {l : List ι}
    (hs : o (comp s) = s :: l) (D : Diagram (Fin 1)) (E : Diagram ι) :
    closures R comp o (pull R (beadOn s) (of R (Fin 1) D) * of R ι E) =
      Space.connectedSum (comp s) (closure R [0] (of R (Fin 1) D))
        (closures R comp o (of R ι E)) := by
  classical
  have hp : Function.Injective (fun _ : Fin 1 => (s, 0)) := fun a b _ => Subsingleton.elim a b
  rw [pull_eq_glue_of_injective (e := fun _ : Fin 1 => s) (fun a i => by
      rw [Subsingleton.elim i 0]
      simp [beadOn, eq_comm]),
    glue_of R hp, glueSign_eq_one fun _ _ => rfl, one_smul, ← map_mul]
  set D' := D.glue (fun _ : Fin 1 => (s, 0)) fun _ => false with hD'
  set σ : ι × ℕ → ι × ℕ := fun z => (z.1, z.2 + E.count z.1) with hσ
  set ψ : Fin 1 × ℕ → ι × ℕ := fun z => (s, z.2 + E.count s) with hψ
  set eD : Sym2 (Fin 1 × ℕ) → ℕ := D.chords.toList.idxOf with heD
  set eE : Sym2 (ι × ℕ) → ℕ := E.chords.toList.idxOf with heE
  set eP : Sym2 (ι × ℕ) → ℕ := fun c => if c ∈ E.chords then 2 * eE c
    else 2 * (D.chords.toList.map (Sym2.map ψ)).idxOf c + 1 with heP
  have hψinj : Function.Injective ψ := fun a b h =>
    Prod.ext (Subsingleton.elim _ _) (Nat.add_right_cancel (Prod.mk.inj h).2)
  have hD : Set.InjOn eD (D.chords : Set (Sym2 (Fin 1 × ℕ))) := fun c hc _ _ h =>
    (List.idxOf_inj (Finset.mem_toList.mpr hc)).1 h
  have hE : Set.InjOn eE (E.chords : Set (Sym2 (ι × ℕ))) := fun c hc _ _ h =>
    (List.idxOf_inj (Finset.mem_toList.mpr hc)).1 h
  have hch : (D' * E).chords = E.chords ∪ D.chords.image (Sym2.map ψ) := by
    rw [chords_mul, hD', chords_glue_single, Finset.image_image, ← Sym2.map_comp]
    rfl
  have hP : Set.InjOn eP ((D' * E).chords : Set (Sym2 (ι × ℕ))) := by
    intro c hc c' hc' h
    rw [hch, Finset.coe_union, Set.mem_union] at hc hc'
    simp only [heP] at h
    split_ifs at h with h1 h2 h2
    · exact hE h1 h2 (show eE c = eE c' by omega)
    · omega
    · omega
    · refine (List.idxOf_inj (l := D.chords.toList.map (Sym2.map ψ)) ?_).1 (by omega)
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp (hc.resolve_left h1)
      exact List.mem_map_of_mem (Finset.mem_toList.mpr hd)
  -- the names of the letters of the two factors in the product
  have hidx : ∀ L : List (Sym2 (Fin 1 × ℕ)), ∀ d,
      (L.map (Sym2.map ψ)).idxOf (Sym2.map ψ d) = L.idxOf d := by
    intro L d
    induction L with
    | nil => rfl
    | cons c L ih =>
      rw [List.map_cons]
      by_cases h : c = d
      · subst h
        rw [List.idxOf_cons_self, List.idxOf_cons_self]
      · rw [List.idxOf_cons_ne _ h,
          List.idxOf_cons_ne _ fun e => h ((Sym2.map.injective hψinj) e), ih]
  have hdisj : ∀ d ∈ D.chords, Sym2.map ψ d ∉ E.chords := by
    intro d hd he
    induction d using Sym2.ind with
    | _ a b =>
      have := (E.mem_points_iff s (a.2 + E.count s)).mp
        (Raw.mem_points.mpr ⟨_, he, Sym2.mem_mk_left (ψ a) (ψ b)⟩)
      omega
  have hup : ((D'.strandLetters s).map (Finset.image (Sym2.map σ))).map
      (fun L => (L.image eP).sup id) =
      ((D.strandLetters 0).map fun L => (L.image eD).sup id).map fun a => 2 * a + 1 := by
    rw [hD', strandLetters_glue_single, if_pos rfl]
    simp only [List.map_map]
    refine List.map_congr_left fun L hL => ?_
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hL
    rw [List.mem_reverse, List.mem_range] at hm
    obtain ⟨c, hc, -, hce⟩ := D.exists_chordsAt_eq ((D.mem_points_iff 0 m).mpr hm)
    simp only [Function.comp_apply, hce, image_singleton, sup_singleton, id, Sym2.map_map]
    show eP (Sym2.map ψ c) = _
    simp only [heP, if_neg (hdisj c hc), hidx, heD]
  have hlow : ∀ x, (E.strandLetters x).map (fun L => (L.image eP).sup id) =
      ((E.strandLetters x).map fun L => (L.image eE).sup id).map fun a => 2 * a := by
    intro x
    simp only [List.map_map]
    refine List.map_congr_left fun L hL => ?_
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hL
    rw [List.mem_reverse, List.mem_range] at hm
    obtain ⟨c, hc, -, hce⟩ := E.exists_chordsAt_eq ((E.mem_points_iff x m).mpr hm)
    simp only [Function.comp_apply, hce, image_singleton, sup_singleton, id]
    simp only [heP, if_pos hc]
  have ho1 : ∀ a i : Fin 1, a ∈ (fun _ : Fin 1 => [(0 : Fin 1)]) i ↔ (fun _ => 0) a = i :=
    fun a i => by simp [Subsingleton.elim a 0, Subsingleton.elim i 0]
  rw [closures_of_eq_of R ho hnd _ hP, closures_of_eq_of R ho hnd E hE,
    ← closures_eq_closure R (comp := fun _ : Fin 1 => (0 : Fin 1))
      (o := fun _ : Fin 1 => [(0 : Fin 1)]) (fun s => List.mem_singleton.2 (Subsingleton.elim s 0)),
    closures_of_eq_of R ho1 (fun _ => List.nodup_singleton 0) D hD,
    Space.connectedSum_of_mk, ← Space.ofWords_of_isCode]
  congr 1
  funext i
  simp only [strandLetters_mul, List.map_append]
  by_cases hi : i = comp s
  · subst hi
    rw [sumWords, spliceWords, prependAt_self, hs]
    have hl : ∀ x ∈ l, (D'.strandLetters x) = [] := by
      intro x hx
      rw [hD', strandLetters_glue_single, if_neg]
      rintro rfl
      have := hnd (comp x)
      rw [hs, List.nodup_cons] at this
      exact this.1 hx
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hlow,
      List.map_append, List.append_assoc]
    congr 2
    rw [List.map_flatMap]
    exact List.flatMap_congr fun x hx => by rw [hl x hx]; rfl
  · rw [sumWords, spliceWords, prependAt_of_ne _ hi, List.map_flatMap]
    refine List.flatMap_congr fun x hx => ?_
    rw [hD', strandLetters_glue_single, if_neg, hlow]
    · rfl
    · rintro rfl
      exact hi ((ho x i).mp hx).symm

/-- **A bead becomes a connected sum.**  The closure of the product of an element and a bead on
the strand `s` is the connected sum, along the circle of `s`, of the closure of the bead to a
circle and the closure of the element. -/
theorem closures_mul_pull_beadOn [Fintype ι] {comp : ι → Fin k} {o : Fin k → List ι}
    (ho : ∀ s i, s ∈ o i ↔ comp s = i) (hnd : ∀ i, (o i).Nodup) (s : ι)
    (X : ChordAlgebra R ι) (b : ChordAlgebra R (Fin 1)) :
    closures R comp o (X * pull R (beadOn s) b) =
      Space.connectedSum (comp s) (closure R [0] b) (closures R comp o X) := by
  classical
  rw [(commute_of_mem_supportedOn_singleton s X (pull_beadOn_mem_supportedOn s b)).eq]
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem ((ho s (comp s)).mpr rfl)
  set o' := Function.update o (comp s) (s :: (l₂ ++ l₁)) with ho'
  have hrot : ∀ i, o i ~r o' i := by
    intro i
    rw [ho']
    rcases eq_or_ne i (comp s) with rfl | hi
    · rw [Function.update_self, hl]
      exact ⟨l₁.length, List.rotate_append_length_eq _ _⟩
    · rw [Function.update_of_ne hi]
  rw [← closures_of_isRotated R ho hnd hrot]
  have hmem : ∀ x i, x ∈ o' i ↔ comp x = i := fun x i => (hrot i).mem_iff.symm.trans (ho x i)
  have hnd' : ∀ i, (o' i).Nodup := fun i => (hrot i).nodup_iff.mp (hnd i)
  have hb : b ∈ Submodule.span R (Set.range (of R (Fin 1))) := by
    rw [span_range_of]
    exact Submodule.mem_top
  induction hb using Submodule.span_induction with
  | zero => simp
  | add a c _ _ ha hc => simp only [map_add, add_mul, LinearMap.add_apply, ha, hc]
  | smul r a _ ha => simp only [map_smul, smul_mul_assoc, LinearMap.smul_apply, ha]
  | mem a ha =>
    obtain ⟨D, rfl⟩ := ha
    have hX : X ∈ Submodule.span R (Set.range (of R ι)) := by
      rw [span_range_of]
      exact Submodule.mem_top
    induction hX using Submodule.span_induction with
    | zero => simp
    | add a c _ _ ha hc => simp only [map_add, mul_add, ha, hc]
    | smul r a _ ha => simp only [map_smul, mul_smul_comm, ha]
    | mem y hy =>
      obtain ⟨E, rfl⟩ := hy
      exact closures_pull_beadOn_mul_of R hmem hnd' (Function.update_self ..) D E

end ChordAlgebra

/-- A bead becomes a connected sum, for formal sums: the series of the closures of the terms of
`X` times a bead on `s` is the connected sum along the circle of `s` with the closure of the
bead. -/
theorem closures_component_mul_pull_beadOn (R : Type*) [CommRing R] [Fintype ι]
    {comp : ι → Fin k} {o : Fin k → List ι} (ho : ∀ s i, s ∈ o i ↔ comp s = i)
    (hnd : ∀ i, (o i).Nodup) (s : ι) (X : CompletedChordAlgebra R ι)
    (b : CompletedChordAlgebra R (Fin 1)) (G : Space.Completed R k)
    (hG : ∀ d, (G d : Space R k) = ChordAlgebra.closures R comp o
      (GradedCompletion.component (ChordAlgebra.degreePart R ι) d X)) (d : ℕ) :
    ChordAlgebra.closures R comp o (GradedCompletion.component (ChordAlgebra.degreePart R ι) d
        (X * CompletedChordAlgebra.pull R (beadOn s) b)) =
      (Space.Completed.connectedSum (comp s) (circleClosure R b) G d : Space R k) := by
  rw [GradedCompletion.component_mul, map_sum, Space.Completed.connectedSum_apply,
    ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Prod.fst_swap, Prod.snd_swap, CompletedChordAlgebra.component_pull,
    ChordAlgebra.closures_mul_pull_beadOn R ho hnd, circleClosure_apply, hG]

end StrandChord
