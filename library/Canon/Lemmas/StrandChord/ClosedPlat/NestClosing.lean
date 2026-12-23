/-
The closing of the nested pairs of a plat, read along the strands.
-/
import Canon.Lemmas.StrandChord.ClosedPlat.Folds
import Canon.Lemmas.StrandChord.ClosedPlat.Reduction
import Canon.Lemmas.StrandChord.ClosuresIsolated
import Canon.Lemmas.StrandChord.PlatRegularise

/-!
# Closing the nested pairs of a plat

`n` pairs of places are each closed to a circle by a cap and a cup, the strand at the even
place running downwards and the strand at the odd place back upwards.

* `StrandChord.ChordAlgebra.closures_mul_comm`: closing each strand to its own circle does not see
  the order of two factors.
* `StrandChord.ClosedPlat.nestClose`, `StrandChord.ClosedPlat.nestCloseC`: the closing map, and
  the closing map of formal sums.
* `StrandChord.ClosedPlat.isClosing_nestCloseC`: it closes the plat.
* `StrandChord.ClosedPlat.nestCloseC_cut`: cut at the top of the even strands.
* `StrandChord.ClosedPlat.nestCloseC_nest`: between the image of the nesting and its inverse, an
  element on the first places closes to the element times the inverse zigzag cabled on all
  strands times one zigzag on each strand.
* `StrandChord.ClosedPlat.nestCloseC_regularise`: regularising factors are not seen.
-/

namespace StrandChord

open ChordDiagram

namespace ChordAlgebra

/-- **Closing each strand to its own circle is a trace.** -/
theorem closures_mul_comm {R : Type*} [CommRing R] {n : ℕ} (x y : ChordAlgebra R (Fin n)) :
    closures R (id : Fin n → Fin n) (fun i => [i]) (x * y) =
      closures R (id : Fin n → Fin n) (fun i => [i]) (y * x) := by
  let p : Fin n ⊕ Fin n → Fin n × ℕ := Sum.elim (fun a => (a, 1)) fun a => (a, 0)
  let q : Fin n ⊕ Fin n → Fin n × ℕ := Sum.elim (fun a => (a, 0)) fun a => (a, 1)
  have hp : Function.Injective p := by rintro (a | a) (b | b) h <;> simp_all [p]
  have hq : Function.Injective q := by rintro (a | a) (b | b) h <;> simp_all [q]
  let eL : Fin n ⊕ Fin n → Option (Fin n) := Sum.elim some fun _ => none
  let eR : Fin n ⊕ Fin n → Option (Fin n) := Sum.elim (fun _ => none) some
  let z : ChordAlgebra R (Fin n ⊕ Fin n) := pull R eL x * pull R eR y
  have hsL : ∀ w : ChordAlgebra R (Fin n),
      pull R eL w ∈ supportedOn R (Set.range (Sum.inl : Fin n → Fin n ⊕ Fin n)) := fun w =>
    supportedOn_mono (R := R) (by
      rintro (a | a) ha
      · exact ⟨a, rfl⟩
      · exact absurd rfl ha) (pull_mem_supportedOn eL w)
  have hsR : ∀ w : ChordAlgebra R (Fin n),
      pull R eR w ∈ supportedOn R (Set.range (Sum.inr : Fin n → Fin n ⊕ Fin n)) := fun w =>
    supportedOn_mono (R := R) (by
      rintro (a | a) ha
      · exact absurd rfl ha
      · exact ⟨a, rfl⟩) (pull_mem_supportedOn eR w)
  have hz : z = pull R eR y * pull R eL x :=
    (commute_of_supportedOn_of_disjoint (Set.disjoint_left.mpr (by
      rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
      exact Sum.inr_ne_inl hb)) (hsL x) (hsR y)).eq
  have e1 : glue R p (fun _ => false) z = x * y := by
    rw [glue_mul_of_supportedOn hp (by
        rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
        refine Or.inl ?_
        simp [p]) (hsL x) (hsR y),
      glue_pull_of_injective (e := Sum.inl) (by rintro (c | c) i <;> simp [eL, eq_comm]) hp,
      glue_pull_of_injective (e := Sum.inr) (by rintro (c | c) i <;> simp [eR, eq_comm]) hp]
    exact congrArg₂ (· * ·) (glue_self R (fun _ => 1) x) (glue_self R (fun _ => 0) y)
  have e2 : glue R q (fun _ => false) z = y * x := by
    rw [hz, glue_mul_of_supportedOn hq (by
        rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
        refine Or.inl ?_
        simp [q]) (hsR y) (hsL x),
      glue_pull_of_injective (e := Sum.inr) (by rintro (c | c) i <;> simp [eR, eq_comm]) hq,
      glue_pull_of_injective (e := Sum.inl) (by rintro (c | c) i <;> simp [eL, eq_comm]) hq]
    exact congrArg₂ (· * ·) (glue_self R (fun _ => 1) y) (glue_self R (fun _ => 0) x)
  have hl : ∀ s i : Fin n, s ∈ [i] ↔ id s = i := fun s i => by simp
  have hg1 : ∀ a c, a ∈ ([Sum.inl c, Sum.inr c] : List (Fin n ⊕ Fin n)) ↔ (p a).1 = c := by
    rintro (a | a) c <;> simp [p]
  have hg2 : ∀ a c, a ∈ ([Sum.inr c, Sum.inl c] : List (Fin n ⊕ Fin n)) ↔ (q a).1 = c := by
    rintro (a | a) c <;> simp [q]
  have hd1 : ∀ c, ([Sum.inl c, Sum.inr c] : List (Fin n ⊕ Fin n)).Pairwise
      fun a b => (p b).2 < (p a).2 := fun c => by simp [p]
  have hd2 : ∀ c, ([Sum.inr c, Sum.inl c] : List (Fin n ⊕ Fin n)).Pairwise
      fun a b => (q b).2 < (q a).2 := fun c => by simp [q]
  rw [← e1, ← e2, closures_glue_flatMap R hl (fun i => List.nodup_singleton i) hp _ _ hg1 hd1,
    closures_glue_flatMap R hl (fun i => List.nodup_singleton i) hq _ _ hg2 hd2]
  have hcomp : (fun a => id (p a).1) = fun a => id (q a).1 := by
    funext a
    rcases a with a | a <;> rfl
  rw [hcomp]
  obtain ⟨hm, hn⟩ := flatMap_lists hl (fun i => List.nodup_singleton i) (p := q) _ hg2 hd2
  refine DFunLike.congr_fun (closures_of_isRotated R hm hn (o₂ := fun i => [i].flatMap fun c =>
    [Sum.inl c, Sum.inr c]) fun i => ?_) _
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact ⟨1, rfl⟩

end ChordAlgebra

namespace ClosedPlat

open Plat

variable (R : Type*) [CommRing R] (n : ℕ)

variable {n} in
/-- The two strands of each pair, in the order of its circle, the pair `j` forming the circle
`ν j`. -/
def pairList (ν : Equiv.Perm (Fin n)) : Fin n → List (Fin (2 * n)) :=
  fun i => [even (ν.symm i), odd (ν.symm i)]

variable {n} in
/-- A place lies in list `i` exactly when its pair is sent to `i`. -/
theorem mem_pairList_iff (ν : Equiv.Perm (Fin n)) (s : Fin (2 * n)) (i : Fin n) :
    s ∈ pairList ν i ↔ ν (slot s) = i := by
  rw [← Equiv.eq_symm_apply]
  constructor
  · intro hs
    simp only [pairList, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> simp
  · intro hs
    rcases Nat.mod_two_eq_zero_or_one s.val with h | h
    · simp [pairList, ← hs, even_slot h]
    · simp [pairList, ← hs, odd_slot h]

variable {n} in
/-- The list of a pair has no repetition. -/
theorem nodup_pairList (ν : Equiv.Perm (Fin n)) (i : Fin n) : (pairList ν i).Nodup := by
  simp [pairList, even_ne_odd]

variable {n} in
/-- The list of the pair of an odd place is, up to rotation, that place and its partner. -/
theorem isRotated_pairList (ν : Equiv.Perm (Fin n)) (j : Fin n) :
    pairList ν (ν (slot (odd j))) ~r odd j :: even j :: [] := by
  rw [slot_odd, pairList, Equiv.symm_apply_apply]
  exact ⟨1, rfl⟩

variable {n} in
/-- The list of the pair of an even place is, up to rotation, that place and its partner. -/
theorem isRotated_pairList_cup (ν : Equiv.Perm (Fin n)) (j : Fin n) :
    pairList ν (ν (slot (even j))) ~r even j :: odd j :: [] := by
  rw [slot_even, pairList, Equiv.symm_apply_apply]

/-- The closing map of nested pairs: the strand at the odd place of each pair is turned upside
down and follows the strand at the even place around their circle; the class is taken in the
space of unframed chord diagrams, the pair `j` forming the circle `ν j`. -/
noncomputable def nestClose (ν : Equiv.Perm (Fin n)) :
    ChordAlgebra R (Fin (2 * n)) →ₗ[R] ReducedSpace R n :=
  Space.toReduced R n ∘ₗ ChordAlgebra.closures R (fun a => ν (slot a)) (pairList ν) ∘ₗ
    ChordAlgebra.glue R (fun a => (a, 0)) (pairTurned n)

/-- The closing map of nested pairs on formal sums, term by term. -/
noncomputable def nestCloseC (ν : Equiv.Perm (Fin n)) :
    CompletedChordAlgebra R (Fin (2 * n)) →ₗ[R] ChordDiagram.Completed R n where
  toFun X d := ⟨nestClose R n ν
      (GradedCompletion.component (ChordAlgebra.degreePart R (Fin (2 * n))) d X),
    ChordAlgebra.toReduced_closures_glue_mem_degree R _ _ _ _
      (GradedCompletion.component_mem d X)⟩
  map_add' X Y := by
    funext d
    exact Subtype.ext (by simp only [map_add]; rfl)
  map_smul' c X := by
    funext d
    exact Subtype.ext (by simp only [map_smul]; rfl)

variable {R n} (ν : Equiv.Perm (Fin n))

/-- The completed closing map acts degree by degree. -/
theorem nestCloseC_apply (X : CompletedChordAlgebra R (Fin (2 * n))) (d : ℕ) :
    (nestCloseC R n ν X d : ReducedSpace R n) = nestClose R n ν
      (GradedCompletion.component (ChordAlgebra.degreePart R (Fin (2 * n))) d X) :=
  rfl

/-- The rule for caps. -/
theorem nestClose_cap (j : Fin n) {ι₀ : Type*} [DecidableEq ι₀]
    {g : Fin (2 * n) → Option ι₀}
    (hg : g (even j) = g (odd j)) (C : ChordAlgebra R ι₀) (X : ChordAlgebra R (Fin (2 * n))) :
    nestClose R n ν (ChordAlgebra.pull R g C * X) = nestClose R n ν
      (ChordAlgebra.pull R (fun a => if a = even j ∨ a = odd j then none else g a) C * X) := by
  have e : (fun a => if a = odd j ∨ a = even j then none else g a) =
      fun a => if a = even j ∨ a = odd j then none else g a :=
    funext fun a => if_congr or_comm rfl rfl
  unfold nestClose
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    ChordAlgebra.closures_glue_pull_mul_of_cap R (mem_pairList_iff ν) (nodup_pairList ν)
      (pairTurned n)
      (u := odd j) (y := even j) (by simp [pairTurned]) (by simp [pairTurned])
      (isRotated_pairList ν j) hg.symm C X, e]

/-- The rule for cups. -/
theorem nestClose_cup (j : Fin n) {ι₀ : Type*} [DecidableEq ι₀]
    {g : Fin (2 * n) → Option ι₀}
    (hg : g (even j) = g (odd j)) (X : ChordAlgebra R (Fin (2 * n))) (C : ChordAlgebra R ι₀) :
    nestClose R n ν (X * ChordAlgebra.pull R g C) = nestClose R n ν
      (X * ChordAlgebra.pull R (fun a => if a = even j ∨ a = odd j then none else g a) C) := by
  unfold nestClose
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    ChordAlgebra.closures_glue_mul_pull_of_cup R (mem_pairList_iff ν) (nodup_pairList ν)
      (pairTurned n)
      (u := even j) (y := odd j) (by simp [pairTurned]) (by simp [pairTurned])
      (l := []) (isRotated_pairList_cup ν j) hg X C]

/-- The chord of a cap on top is killed. -/
theorem nestClose_chord_top (j : Fin n) (X : ChordAlgebra R (Fin (2 * n))) :
    nestClose R n ν
      (ChordAlgebra.of R (Fin (2 * n)) (Diagram.chord (even j) (odd j)) * X) = 0 := by
  unfold nestClose
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← Diagram.chord_comm (even_ne_odd j j).symm]
  exact ChordAlgebra.toReduced_closures_glue_chord_mul R (mem_pairList_iff ν) (nodup_pairList ν) _
    (even_ne_odd j j).symm (by simp [pairTurned]) (by simp [pairTurned]) (isRotated_pairList ν j) X

/-- The chord of a cup at the bottom is killed. -/
theorem nestClose_chord_bot (j : Fin n) (X : ChordAlgebra R (Fin (2 * n))) :
    nestClose R n ν
      (X * ChordAlgebra.of R (Fin (2 * n)) (Diagram.chord (even j) (odd j))) = 0 := by
  unfold nestClose
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  exact ChordAlgebra.toReduced_closures_glue_mul_chord R (mem_pairList_iff ν) (nodup_pairList ν) _
    (even_ne_odd j j) (by simp [pairTurned]) (by simp [pairTurned])
    (l := []) (isRotated_pairList_cup ν j) X

open CompletedChordAlgebra GradedCompletion SlicedPlat

variable [Algebra ℚ R]

/-- The closing map of nested pairs closes the plat. -/
theorem isClosing_nestCloseC : IsClosing (nestCloseC R n ν) 1 where
  cap j ι _ g hg y X := by
    funext d
    refine Subtype.ext ?_
    rw [nestCloseC_apply, nestCloseC_apply, component_mul, component_mul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [val_pullU, val_pullU, component_pull, component_pull]
    exact nestClose_cap ν j hg _ _
  cup j ι _ g hg y X := by
    funext d
    refine Subtype.ext ?_
    rw [nestCloseC_apply, nestCloseC_apply, component_mul, component_mul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [val_pullU, val_pullU, component_pull, component_pull]
    exact nestClose_cup ν j hg _ _
  capChord j X := by
    funext d
    refine Subtype.ext ?_
    rw [nestCloseC_apply, nestCloseC_apply]
    refine map_component_exp_mul _ (component_zero_halfChord R _ _)
      (map_component_mul_eq_zero_of_left _ (fun e he => ?_) fun a => ?_) X d
    · rw [component_halfChord, if_neg he]
    · rw [component_halfChord, if_pos rfl, smul_mul_assoc, map_smul, (nestClose_chord_top ν),
        smul_zero]
  cupChord j X := by
    funext d
    refine Subtype.ext ?_
    rw [nestCloseC_apply, nestCloseC_apply]
    refine map_component_mul_exp _ (component_zero_halfChord R _ _)
      (map_component_mul_eq_zero_of_right _ (fun e he => ?_) fun a => ?_) X d
    · rw [component_halfChord, if_neg he]
    · rw [component_halfChord, if_pos rfl, mul_smul_comm, map_smul, Equiv.Perm.one_apply,
        Equiv.Perm.one_apply, (nestClose_chord_bot ν), smul_zero]

/-- The regularising factors above and below are not seen. -/
theorem nestCloseC_regularise (lam mu : Fin (2 * n) → R)
    (X : CompletedChordAlgebra R (Fin (2 * n))) :
    nestCloseC R n ν (GradedCompletion.exp (∑ j, lam j • chordSum R j) * X *
        GradedCompletion.exp (∑ j, mu j • chordSum R j)) = nestCloseC R n ν X := by
  funext d
  refine Subtype.ext ?_
  rw [nestCloseC_apply, nestCloseC_apply]
  have h := map_component_regularise (nestClose R n ν) 1
    (ChordAlgebra.map_chordSum_mul_eq_zero (nestClose R n ν) even odd val_even val_odd
      (fun k _ hg C X => nestClose_cap ν k hg C X) (nestClose_chord_top (R := R) ν))
    (ChordAlgebra.map_mul_pull_chordSum_eq_zero (nestClose R n ν) even odd val_even val_odd 1
      (fun k _ hg X C => nestClose_cup ν k hg X C) (fun k X => nestClose_chord_bot ν k X))
    lam mu X d
  have hperm : ∀ w : CompletedChordAlgebra R (Fin (2 * n)), permute R 1 w = w := fun w =>
    pull_some R w
  rwa [hperm] at h

omit [Algebra ℚ R] in
/-- **Cutting the nested pairs at the top of the even strands.** -/
theorem nestCloseC_cut (U Z : CompletedChordAlgebra R (Fin (2 * n)))
    (y : CompletedChordAlgebra R (Fin n)) (d : ℕ) :
    (nestCloseC R n ν (U * pull R (evenPlaces n) y * Z) d : ReducedSpace R n) =
      Space.toReduced R n (ChordAlgebra.closures R ν (fun i => [ν.symm i])
        (component (ChordAlgebra.degreePart R (Fin n)) d
          (y * glue R (cupPiece n) (pairTurned n) Z *
            glue R (capPiece n) (pairTurned n) U))) := by
  have hU : U * pull R (evenPlaces n) y * Z =
      glue R (stackPiece (1 : Equiv.Perm (Fin (2 * n))) (1 : Equiv.Perm (Fin n))) (fun _ => false)
        (pull R (onTop n) U * (pull R (onMiddle n) y * pull R (onBottom n) Z)) := by
    rw [glue_stackPiece]
    exact congrArg₂ (· * ·) rfl (pull_some R Z).symm
  rw [nestCloseC_apply, hU, ← glue_cutPiece, component_glue, component_glue]
  generalize component (ChordAlgebra.degreePart R (CutStrand n)) d
    (pull R (onTop n) U * (pull R (onMiddle n) y * pull R (onBottom n) Z)) = x
  refine congrArg (Space.toReduced R n) ?_
  rw [LinearMap.comp_apply]
  -- the pieces of a strand of the plat, turned at the odd places
  let sp : CutStrand n → Fin (2 * n) × ℕ := fun a => ((stackPiece 1 1 a).1,
    if pairTurned n (stackPiece 1 1 a).1 then 2 - (stackPiece 1 1 a).2 else (stackPiece 1 1 a).2)
  have hb : ∀ a : CutStrand n, (stackPiece 1 1 a).2 ≤ 2 := by
    rintro (a | a | a) <;> simp [stackPiece]
  have hsp : Function.Injective sp := by
    intro a b hab
    have h1 : (stackPiece 1 1 a).1 = (stackPiece 1 1 b).1 := (Prod.mk.inj hab).1
    have h2 := (Prod.mk.inj hab).2
    rw [h1] at h2
    refine stackPiece_injective 1 1 (Prod.ext h1 ?_)
    have := hb a
    have := hb b
    split_ifs at h2 <;> omega
  have hstack : ChordAlgebra.glue R (fun a : Fin (2 * n) => (a, 0)) (pairTurned n)
      (ChordAlgebra.glue R (stackPiece 1 1) (fun _ => false) x) =
        ChordAlgebra.glue R sp (cutTurned n) x := by
    refine ChordAlgebra.glue_glue R (stackPiece_injective 1 1)
      (fun _ _ h => (Prod.mk.inj h).1) _ _ hsp (fun _ => rfl) (fun a b h1 h2 => Or.inr ⟨h1, ?_⟩)
      (fun a => ?_) x
    · have e : (stackPiece 1 1 a).1 = (stackPiece 1 1 b).1 := h1
      simp only [sp, ← e] at h2
      split_ifs at h2 ⊢ <;> omega
    · rw [Bool.false_xor]
      rcases a with a | a | b <;> simp [cutTurned, stackPiece, pairTurned]
  rw [hstack]
  let g1 : Fin (2 * n) → List (CutStrand n) := fun s =>
    if isUp s then [.inl s, .inr (.inl (slot s)), .inr (.inr s)] else [.inr (.inr s), .inl s]
  let g2 : Fin n → List (CutStrand n) := fun c =>
    [.inr (.inl c), .inr (.inr (even c)), .inr (.inr (odd c)), .inl (odd c), .inl (even c)]
  have hg1 : ∀ a c, a ∈ g1 c ↔ (sp a).1 = c := by
    intro a c
    rcases Nat.mod_two_eq_zero_or_one c.val with hc | hc
    · obtain ⟨j, rfl⟩ : ∃ j, even j = c := ⟨slot c, even_slot hc⟩
      rcases a with a | a | b <;> simp [g1, sp, stackPiece, even_injective.eq_iff]
    · obtain ⟨j, rfl⟩ : ∃ j, odd j = c := ⟨slot c, odd_slot hc⟩
      rcases a with a | a | b <;> simp [g1, sp, stackPiece, even_ne_odd]
  have hd1 : ∀ c, (g1 c).Pairwise fun a b => (sp b).2 < (sp a).2 := by
    intro c
    rcases Nat.mod_two_eq_zero_or_one c.val with hc | hc
    · obtain ⟨j, rfl⟩ : ∃ j, even j = c := ⟨slot c, even_slot hc⟩
      simp [g1, sp, stackPiece, pairTurned]
    · obtain ⟨j, rfl⟩ : ∃ j, odd j = c := ⟨slot c, odd_slot hc⟩
      simp [g1, sp, stackPiece, pairTurned]
  have hg2 : ∀ a c, a ∈ g2 c ↔ (cutPiece n a).1 = c := by
    intro a c
    have hsl : ∀ a : Fin (2 * n), slot a = c ↔ a = even c ∨ a = odd c := fun a => by
      simp only [Fin.ext_iff, val_slot, val_even, val_odd]
      omega
    rcases a with a | a | b <;> simp [g2, cutPiece, hsl, or_comm]
  have hd2 : ∀ c, (g2 c).Pairwise fun a b => (cutPiece n b).2 < (cutPiece n a).2 := fun c => by
    simp [g2, cutPiece]
  have hl2 : ∀ s i : Fin n, s ∈ [ν.symm i] ↔ ν s = i := fun s i => by
    simp [Equiv.eq_symm_apply]
  rw [ChordAlgebra.closures_glue_flatMap R (mem_pairList_iff ν) (nodup_pairList ν) hsp _ _ hg1
      hd1,
    ChordAlgebra.closures_glue_flatMap R hl2 (fun i => List.nodup_singleton _) cutPiece_injective
      _ _ hg2 hd2]
  obtain ⟨hm, hnd⟩ := ChordAlgebra.flatMap_lists hl2 (fun i => List.nodup_singleton _)
    (p := cutPiece n) g2 hg2 hd2
  have hcomp : (fun a : CutStrand n => ν (slot (sp a).1)) = fun a => ν (cutPiece n a).1 := by
    funext a
    rcases a with a | a | b <;> simp [sp, stackPiece, cutPiece]
  rw [hcomp]
  refine DFunLike.congr_fun (ChordAlgebra.closures_of_isRotated R hm hnd
    (o₂ := fun i => (pairList ν i).flatMap g1) fun i => ?_) _
  simp only [pairList, g1, g2, List.flatMap_cons, List.flatMap_nil, List.append_nil, isUp_even,
    isUp_odd, slot_even, if_true, Bool.false_eq_true, if_false, List.cons_append, List.nil_append]
  exact ⟨4, rfl⟩

open SemidirectProduct in
/-- **An element between the nesting and its inverse.** -/
theorem nestCloseC_nest {Φ : CompletedChordAlgebra R (Fin 3)} (h : IsAssociator R Φ)
    (z : (CompletedChordAlgebra R (Fin n))ˣ) (d : ℕ) :
    (nestCloseC R n ν (braidRep h (2 * n) (nestBraid (2 * n) n) *
        inl (pullU R (firstPlaces (2 * n) n) z) *
        (braidRep h (2 * n) (nestBraid (2 * n) n))⁻¹).left.val d : ReducedSpace R n) =
      Space.toReduced R n (ChordAlgebra.closures R ν (fun i => [ν.symm i])
        (component (ChordAlgebra.degreePart R (Fin n)) d
          (z.val * (pull R (fun _ => some 0) (Ring.inverse (zigzag R Φ)) *
            (List.ofFn fun s : Fin n =>
              pull R (fun a => if a = s then some 0 else none) (zigzag R Φ)).prod)))) := by
  have hK := isClosing_nestCloseC (R := R) ν
  set Q := braidRep h (2 * n) (nestBraid (2 * n) n) with hQ
  set W : Strands R (2 * n) := inl (pullU R (firstPlaces (2 * n) n) z) with hW
  set A := nestImage h (2 * n) n with hA
  have hrA : A.right = Q.right := right_nestImage h n
  rw [mul_assoc, hQ, map_nest h hK le_rfl, ← mul_assoc, map_nest_inv h hK le_rfl _ (by
    rw [← hQ, ← hA, mul_right, inv_right, mul_right, hrA, hW, right_inl, mul_one,
      mul_inv_cancel]), ← hA]
  have hA' : A = inl (nestFactor h (2 * n) n) * inr (nestPerm (2 * n) n) := nestImage_eq h le_rfl
  have hsplit : A * W * A⁻¹ = inl (nestFactor h (2 * n) n) *
      (inr (nestPerm (2 * n) n) * W * inr (nestPerm (2 * n) n)⁻¹) *
        inl (nestFactor h (2 * n) n)⁻¹ := by
    rw [hA', map_inv, map_inv]
    group
  have hrmid : (inr (nestPerm (2 * n) n) * W * inr (nestPerm (2 * n) n)⁻¹).right = 1 := by
    simp [hW]
  have hmid : (inr (nestPerm (2 * n) n) * W * inr (nestPerm (2 * n) n)⁻¹).left =
      pullU R (evenPlaces n) z := by
    rw [mul_left, mul_left, left_inr, left_inr, map_one, mul_one, one_mul, right_inr, hW,
      left_inl]
    refine permAut_pullU_eq R _ _ _ (fun a => ?_) _
    set e := (nestPerm (2 * n) n).symm a with he
    have hv : a.val = (nestPerm (2 * n) n e).val := by rw [he, Equiv.apply_symm_apply]
    rw [nestPerm_val le_rfl] at hv
    unfold firstPlaces evenPlaces
    split_ifs at hv ⊢ <;> first
      | rfl
      | omega
      | exact congrArg some (Fin.ext (by simp only [Plat.val_slot]; omega))
  rw [hsplit, mul_left, mul_left, mul_right, left_inl, left_inl, right_inl, one_mul, map_one,
    MulAut.one_apply, hmid, hrmid, map_one, MulAut.one_apply, Units.val_mul, Units.val_mul,
    val_pullU, nestCloseC_cut, ← cupFolds_mul_capFolds h, mul_assoc]
  rfl

end ClosedPlat

end StrandChord
