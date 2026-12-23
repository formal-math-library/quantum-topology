/-
The surface left by a surgery gains Euler characteristic with its components.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Surgery.Folds

/-!
# The inequality for folded flags

The surface after a surgery exceeds the folded surface in Euler characteristic by at least twice
the components that it has more. The proof uses that three involutions without fixed points form
a closed surface, so that its closed curves are at most half the flags and twice its components,
and that joining classes of two partitions loses no more classes of their join than of the
smaller one.

## Main results

* `Knottedness.IsFolding.eulerChar_add_le`: **the inequality**.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles FlagSurface FlagMove

namespace IsFolding

variable {X : Type*} {a b c g : Perm X} (h : IsFolding a b c g)

include h

variable [Finite X] {e : Perm {x // c x = x}}

omit h in
/-- The pairing, and the side at the kept flags: round the chains and the folds. -/
private noncomputable def chainFlip (h : IsFolding a b c g) : Perm X :=
  open Classical in
  Function.Involutive.toPerm (fun x => if c x = x then b x else c x) fun x => by
    by_cases hx : c x = x
    · simp [hx, (h.flip_kept x).2 hx, h.flip_flip]
    · simp [hx, h.pair_pair, Ne.symm hx]

omit [Finite X] in
/-- At a kept flag it changes the side. -/
private theorem chainFlip_of_kept {x : X} (hx : c x = x) : h.chainFlip x = b x :=
  if_pos hx

omit [Finite X] in
/-- At a paired flag it is the pairing. -/
private theorem chainFlip_of_moved {x : X} (hx : c x ≠ x) : h.chainFlip x = c x :=
  if_neg hx

omit [Finite X] in
/-- It is an involution. -/
private theorem chainFlip_chainFlip (x : X) : h.chainFlip (h.chainFlip x) = x := by
  by_cases hx : c x = x
  · rw [h.chainFlip_of_kept hx, h.chainFlip_of_kept ((h.flip_kept x).2 hx), h.flip_flip]
  · rw [h.chainFlip_of_moved hx, h.chainFlip_of_moved (fun e => hx (c.injective e)), h.pair_pair]

omit [Finite X] in
/-- It moves every flag. -/
private theorem chainFlip_ne (x : X) : h.chainFlip x ≠ x := by
  by_cases hx : c x = x
  · rw [h.chainFlip_of_kept hx]; exact h.flip_ne x
  · rw [h.chainFlip_of_moved hx]; exact hx

omit [Finite X] in
/-- It carries kept flags to kept ones. -/
private theorem chainFlip_kept (x : X) : c (h.chainFlip x) = h.chainFlip x ↔ c x = x := by
  by_cases hx : c x = x
  · rw [h.chainFlip_of_kept hx]; exact h.flip_kept x
  · rw [h.chainFlip_of_moved hx]; exact iff_of_false (fun e' => hx (c.injective e')) hx

/-- **The edges of the chains**: a kept edge counts twice, a paired one once. -/
private theorem four_mul_numCircles_chainFlip :
    2 * Nat.card {x // c x = x} + Nat.card {x // c x ≠ x} = 4 * numCircles b h.chainFlip := by
  classical
  have := Fintype.ofFinite X
  let σ := h.chainFlip
  have hσk : ∀ {x}, c x = x → σ x = b x := h.chainFlip_of_kept
  have hσm : ∀ {x}, c x ≠ x → σ x = c x := h.chainFlip_of_moved
  have hσσ : ∀ x, σ (σ x) = x := h.chainFlip_chainFlip
  have hσne : ∀ x, σ x ≠ x := h.chainFlip_ne
  have hsK : ∀ x, c (σ x) = σ x ↔ c x = x := h.chainFlip_kept
  rw [FlagMove.numCircles_eq_add (K := {x | c x = x}) h.flip_kept hsK]
  let σK : Perm {x // c x = x} := σ.subtypePerm hsK
  have e1 : numCircles h.keptFlip σK = numCircles h.keptFlip (1 : Perm {x // c x = x}) := by
    have : circleSetoid h.keptFlip σK = circleSetoid h.keptFlip (1 : Perm {x // c x = x}) := by
      refine le_antisymm (circleSetoid_le (fun z => circleSetoid_left _ _ z) fun z => ?_)
        (circleSetoid_le (fun z => circleSetoid_left _ _ z) fun z => by simp)
      rw [show σK z = h.keptFlip z from Subtype.ext (hσk z.2)]
      exact circleSetoid_left _ _ z
    unfold numCircles
    rw [this]
  have e2 : 4 * numCircles h.keptFlip (1 : Perm {x // c x = x}) =
      Nat.card {x // c x = x} + Nat.card {x // c x = x} := by
    have := four_mul_numCircles (a := h.keptFlip) (g := 1)
      (fun z => Subtype.ext (h.flip_flip z.1))
      (fun z e' => h.flip_ne z.1 (congrArg Subtype.val e')) (fun _ => rfl) (fun _ => rfl)
      (fun z e' => h.flip_ne z.1 (congrArg Subtype.val e'))
    rw [this]
    exact congrArg _ (Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => rfl))
  let σM : Perm {x // c x ≠ x} := σ.subtypePerm fun x => not_congr (hsK x)
  have e3 : 4 * numCircles h.movedFlip σM = Nat.card {x // c x ≠ x} := by
    have := four_mul_numCircles (a := h.movedFlip) (g := σM)
      (fun z => Subtype.ext (h.flip_flip z.1))
      (fun z e' => h.flip_ne z.1 (congrArg Subtype.val e')) (fun z => Subtype.ext (hσσ z.1))
      (fun z => Subtype.ext (by
        show b (σ z.1) = σ (b z.1)
        rw [hσm z.2, hσm ((not_congr (h.flip_kept _)).2 z.2), h.pair_flip]))
      (fun z e' => h.pair_ne_flip z.1 ((hσm z.2).symm.trans (congrArg Subtype.val e').symm))
    have hempty : IsEmpty {z // σM z = z} := ⟨fun z => hσne _ (congrArg Subtype.val z.2)⟩
    rwa [Nat.card_of_isEmpty (α := {z // σM z = z}), Nat.add_zero] at this
  change _ = 4 * (numCircles h.keptFlip σK + numCircles h.movedFlip σM)
  omega

omit h in
/-- A loop: its class of arcs and chains has no kept flag. -/
private def IsLoop (h : IsFolding a b c g) (z : X) : Prop :=
  ∀ y, circleSetoid a h.chainFlip z y → c y ≠ y

/-- The classes of arcs and chains at one loop are those of the loop and of the glued one. -/
private theorem isLoop_of_flagSetoid {z y : X} (hzy : flagSetoid a h.chainFlip g z y)
    (hz : h.IsLoop z) : h.IsLoop y ∧
      (circleSetoid a h.chainFlip z y ∨ circleSetoid a h.chainFlip (g z) y) := by
  classical
  have := Fintype.ofFinite X
  let σ := h.chainFlip
  have hσm : ∀ {x}, c x ≠ x → σ x = c x := h.chainFlip_of_moved
  let q := circleSetoid a σ
  let r := flagSetoid a σ g
  have hsK : ∀ x, c (σ x) = σ x ↔ c x = x := h.chainFlip_kept
  let W : X → Prop := h.IsLoop
  have hWq : ∀ {z y}, q z y → (W z ↔ W y) := fun hzy =>
    ⟨fun hz u hu => hz u (Setoid.trans' q hzy hu),
      fun hy u hu => hy u (Setoid.trans' q (Setoid.symm' q hzy) hu)⟩
  have himage : ∀ {z}, W z → ∀ y, q (g z) y → q z (g y) := by
    intro z hz y hy
    have hmoved : ∀ {u}, q z (g u) → c u ≠ u := fun hu => (not_congr (h.glue_kept _)).1 (hz _ hu)
    have key : q ≤ Setoid.ker fun u => q z (g u) := circleSetoid_le
      (fun u => propext (by
        show q z (g u) ↔ q z (g (a u))
        rw [← h.arc_glue]
        exact ⟨fun e' => Setoid.trans' q e' (circleSetoid_left _ _ _),
          fun e' => Setoid.trans' q e' (Setoid.symm' q (circleSetoid_left _ _ _))⟩))
      fun u => propext (by
        have hstep : c u ≠ u → (q z (g u) ↔ q z (g (σ u))) := fun hu => by
          rw [hσm hu, ← h.pair_glue, ← hσm ((not_congr (h.glue_kept _)).2 hu)]
          exact ⟨fun e' => Setoid.trans' q e' (circleSetoid_right _ _ _),
            fun e' => Setoid.trans' q e' (Setoid.symm' q (circleSetoid_right _ _ _))⟩
        exact ⟨fun e' => (hstep (hmoved e')).1 e',
          fun e' => (hstep ((not_congr (hsK u)).1 (hmoved e'))).2 e'⟩)
    exact cast (key hy) (show q z (g (g z)) by rw [h.glue_glue])
  have hWg : ∀ {z}, W z → W (g z) := fun hz y hy =>
    (not_congr (h.glue_kept y)).1 (hz _ (himage hz y hy))
  -- and each class of `r` without kept flags holds at most two of them
  let pair : X → Set (Quotient q) := fun z =>
    if W z then {Quotient.mk q z, Quotient.mk q (g z)} else ∅
  have hrW : r ≤ Setoid.ker pair := by
    have hq' : ∀ {z y}, q z y → pair z = pair y := fun {z y} hzy => by
      by_cases hz : W z
      · have hy := (hWq hzy).1 hz
        have h1 : q (g z) (g y) := by
          refine Setoid.symm' q ?_
          have := himage (hWg hy) z
          rw [h.glue_glue] at this
          exact this (Setoid.symm' q hzy)
        simp only [pair, if_pos hz, if_pos hy, Quotient.sound hzy, Quotient.sound h1]
      · simp only [pair, if_neg hz, if_neg (mt (hWq hzy).2 hz)]
    refine flagSetoid_le (fun z => hq' (circleSetoid_left _ _ z))
      (fun z => hq' (circleSetoid_right _ _ z)) fun z => ?_
    show pair z = pair (g z)
    by_cases hz : W z
    · simp only [pair, if_pos hz, if_pos (hWg hz), h.glue_glue, Set.pair_comm]
    · have : ¬ W (g z) := fun hg => hz (h.glue_glue z ▸ hWg hg)
      simp only [pair, if_neg hz, if_neg this]
  have e' : pair z = pair y := hrW hzy
  replace hz : W z := hz
  have hy : W y := by
    by_contra hy
    simp only [pair, if_pos hz, if_neg hy] at e'
    exact absurd e' (Set.insert_nonempty _ _).ne_empty
  refine ⟨hy, ?_⟩
  simp only [pair, if_pos hz, if_pos hy] at e'
  have : Quotient.mk q y ∈ ({Quotient.mk q z, Quotient.mk q (g z)} : Set _) :=
    e'.symm ▸ Or.inl rfl
  exact this.imp (fun e => Setoid.symm' q (Quotient.exact e))
    fun e => Setoid.symm' q (Quotient.exact e)

/-- Being a loop belongs to the component. -/
private theorem isLoop_congr {z y : X} (hzy : flagSetoid a h.chainFlip g z y) :
    h.IsLoop z ↔ h.IsLoop y :=
  ⟨fun hz => (h.isLoop_of_flagSetoid hzy hz).1,
    fun hy => (h.isLoop_of_flagSetoid (Setoid.symm' _ hzy) hy).1⟩

omit [Finite X] in
/-- Arcs and pairs stay within the circles of arcs and chains. -/
private theorem circleSetoid_pair_le : circleSetoid a c ≤ circleSetoid a h.chainFlip :=
  circleSetoid_le (fun z => circleSetoid_left _ _ z) fun z => by
    by_cases hz : c z = z
    · rw [hz]
    · exact h.chainFlip_of_moved hz ▸ circleSetoid_right a h.chainFlip z

omit [Finite X] in
/-- A fold is on a loop of four flags. -/
private theorem eq_of_circleSetoid_fold {x : X} (hfx : g x = c x) (hx : c x ≠ x) {y : X}
    (hy : circleSetoid a h.chainFlip x y) : y = x ∨ y = a x ∨ y = c x ∨ y = a (c x) := by
  let σ := h.chainFlip
  have hσm : ∀ {x}, c x ≠ x → σ x = c x := h.chainFlip_of_moved
  have hσσ : ∀ x, σ (σ x) = x := h.chainFlip_chainFlip
  let q := circleSetoid a σ
  have hcomm : a (c x) = c (a x) := by rw [← hfx, h.arc_glue, h.fold_arc x hx hfx]
  have hax : c (a x) ≠ a x := by
    rw [← hcomm]
    exact fun e' => hx (a.injective e')
  have hσ1 : σ x = c x := hσm hx
  have hσ2 : σ (a x) = a (c x) := (hσm hax).trans hcomm.symm
  have hσ3 : σ (c x) = x := by rw [← hσ1, hσσ]
  have hσ4 : σ (a (c x)) = a x := by rw [← hσ2, hσσ]
  have key : q ≤ Setoid.ker fun u => u = x ∨ u = a x ∨ u = c x ∨ u = a (c x) :=
    circleSetoid_le (fun u => propext (by
        constructor <;> rintro (e' | e' | e' | e') <;>
          first
            | (rw [e']; simp [h.arc_arc])
            | (have := congrArg a e'; simp only [h.arc_arc] at this; simp [this])))
      fun u => propext (by
        constructor <;> rintro (e' | e' | e' | e') <;>
          first
            | (rw [e']; simp [hσ1, hσ2, hσ3, hσ4])
            | (have := congrArg σ e'; simp only [hσσ, hσ1, hσ2, hσ3, hσ4] at this; simp [this]))
  exact cast (key hy) (Or.inl rfl)

omit [Finite X] in
/-- The flags of the loop of a fold are folds. -/
private theorem fold_of_circleSetoid {x y : X} (hfx : g x = c x) (hx : c x ≠ x)
    (hy : circleSetoid a h.chainFlip x y) : g y = c y ∧ c y ≠ y := by
  have hca : g (a x) = c (a x) := h.fold_arc x hx hfx
  have hax : c (a x) ≠ a x := by
    rw [← hca, ← h.arc_glue, hfx]
    exact fun e' => hx (a.injective e')
  rcases h.eq_of_circleSetoid_fold hfx hx hy with rfl | rfl | rfl | rfl
  · exact ⟨hfx, hx⟩
  · exact ⟨hca, hax⟩
  · exact ⟨by rw [← h.pair_glue, hfx], by rw [h.pair_pair]; exact Ne.symm hx⟩
  · rw [← hfx, h.arc_glue, hca, h.pair_pair]
    exact ⟨by rw [← h.pair_glue, hca, h.pair_pair], Ne.symm hax⟩

/-- Folds come four to a loop. -/
private theorem four_mul_card_fold_classes :
    4 * Nat.card
        {Q : Quotient (circleSetoid a h.chainFlip) // g Q.out = c Q.out ∧ c Q.out ≠ Q.out} =
      Nat.card {x // c x ≠ x ∧ g x = c x} := by
  classical
  have := Fintype.ofFinite X
  let σ := h.chainFlip
  let q := circleSetoid a σ
  have hac : circleSetoid a c ≤ q := h.circleSetoid_pair_le
  let Fq : Finset (Quotient q) :=
    Finset.univ.filter fun Q => g Q.out = c Q.out ∧ c Q.out ≠ Q.out
  have hfold : ∀ {x y}, g x = c x → c x ≠ x → q x y → g y = c y ∧ c y ≠ y :=
    h.fold_of_circleSetoid
  have hfoldloop : ∀ {x}, g x = c x → c x ≠ x → ∀ y, q x y →
      y = x ∨ y = a x ∨ y = c x ∨ y = a (c x) := fun hfx hx _ => h.eq_of_circleSetoid_fold hfx hx
  have hmemf : ∀ z, Quotient.mk q z ∈ Fq ↔ (g z = c z ∧ c z ≠ z) := fun z => by
    simp only [Fq, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun e' => hfold e'.1 e'.2 (Quotient.mk_out z),
      fun e' => hfold e'.1 e'.2 (Setoid.symm' q (Quotient.mk_out z))⟩
  have hcountF : 4 * Fq.card = Nat.card {x // c x ≠ x ∧ g x = c x} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.card_eq_sum_card_fiberwise (f := Quotient.mk q) (t := Fq) fun x hx => (hmemf x).2
        ⟨(Finset.mem_filter.1 hx).2.2, (Finset.mem_filter.1 hx).2.1⟩,
      Finset.sum_congr rfl (g := fun _ => 4) fun Q hQ => ?_, Finset.sum_const, smul_eq_mul,
      mul_comm]
    induction Q using Quotient.inductionOn with
    | _ x =>
      obtain ⟨hfx, hx⟩ := (hmemf x).1 hQ
      have hset : (Finset.univ.filter fun u => c u ≠ u ∧ g u = c u).filter
          (fun u => Quotient.mk q u = Quotient.mk q x) = {x, a x, c x, a (c x)} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Quotient.eq]
        refine ⟨fun e' => hfoldloop hfx hx u (Setoid.symm' q e'.2), fun e' => ?_⟩
        have hu : q x u := by
          rcases e' with rfl | rfl | rfl | rfl
          · exact Setoid.refl' q _
          · exact circleSetoid_left _ _ _
          · exact hac (circleSetoid_right _ _ _)
          · exact Setoid.trans' q (hac (circleSetoid_right _ _ _)) (circleSetoid_left _ _ _)
        exact ⟨(hfold hfx hx hu).symm, Setoid.symm' q hu⟩
      rw [hset]
      have n1 := h.arc_ne x
      have n2 := h.pair_ne_arc x
      have n3 : a (c x) ≠ x := fun e' => n2 (by rw [← h.arc_arc (c x), e'])
      have n4 : a (c x) ≠ a x := fun e' => hx (a.injective e')
      have n5 := h.arc_ne (c x)
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton] <;>
        simp [n1.symm, Ne.symm hx, n2.symm, n3.symm, n4.symm, n5.symm]
  rwa [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The loops, those of folds counted twice, are at most twice their components. -/
private theorem card_loop_classes_le :
    Nat.card {Q : Quotient (circleSetoid a h.chainFlip) // h.IsLoop Q.out} +
        Nat.card
          {Q : Quotient (circleSetoid a h.chainFlip) // g Q.out = c Q.out ∧ c Q.out ≠ Q.out} ≤
      2 * Nat.card {R : Quotient (flagSetoid a h.chainFlip g) // h.IsLoop R.out} := by
  classical
  have := Fintype.ofFinite X
  let σ := h.chainFlip
  let q := circleSetoid a σ
  let r := flagSetoid a σ g
  have hac : circleSetoid a c ≤ q := h.circleSetoid_pair_le
  have hqr : q ≤ r := le_sup_left
  let Lq : Finset (Quotient q) := Finset.univ.filter fun Q => h.IsLoop Q.out
  let Fq : Finset (Quotient q) :=
    Finset.univ.filter fun Q => g Q.out = c Q.out ∧ c Q.out ≠ Q.out
  let Lr : Finset (Quotient r) := Finset.univ.filter fun R => h.IsLoop R.out
  have hmemq : ∀ z, Quotient.mk q z ∈ Lq ↔ h.IsLoop z := fun z => by
    simp only [Lq, Finset.mem_filter, Finset.mem_univ, true_and]
    exact h.isLoop_congr (hqr (Quotient.mk_out z))
  have hmemr : ∀ z, Quotient.mk r z ∈ Lr ↔ h.IsLoop z := fun z => by
    simp only [Lr, Finset.mem_filter, Finset.mem_univ, true_and]
    exact h.isLoop_congr (Quotient.mk_out z)
  have hfold : ∀ {x y}, g x = c x → c x ≠ x → q x y → g y = c y ∧ c y ≠ y :=
    h.fold_of_circleSetoid
  have hmemf : ∀ z, Quotient.mk q z ∈ Fq ↔ (g z = c z ∧ c z ≠ z) := fun z => by
    simp only [Fq, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun e' => hfold e'.1 e'.2 (Quotient.mk_out z),
      fun e' => hfold e'.1 e'.2 (Setoid.symm' q (Quotient.mk_out z))⟩
  have hFW : ∀ {z}, g z = c z → c z ≠ z → h.IsLoop z := fun hfz hz y hy => (hfold hfz hz hy).2
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  change Lq.card + Fq.card ≤ 2 * Lr.card
  let f : Quotient q → Quotient r := Quotient.map' id fun _ _ e' => hqr e'
  have hmap : ∀ Q ∈ Lq, f Q ∈ Lr := fun Q => by
    induction Q using Quotient.inductionOn with
    | _ z => exact fun hz => (hmemr z).2 ((hmemq z).1 hz)
  have hFsub : Fq ⊆ Lq := fun Q => by
    induction Q using Quotient.inductionOn with
    | _ z => exact fun hz => (hmemq z).2 (hFW ((hmemf z).1 hz).1 ((hmemf z).1 hz).2)
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Lr) hmap,
    Finset.card_eq_sum_card_fiberwise (f := f) (t := Lr) fun Q hQ => hmap Q (hFsub hQ),
    ← Finset.sum_add_distrib]
  refine (Finset.sum_le_card_nsmul _ _ 2 fun R hR => ?_).trans_eq (mul_comm _ _)
  induction R using Quotient.inductionOn with
  | _ z =>
    have hz := (hmemr z).1 hR
    have hfib : ∀ Q, f Q = Quotient.mk r z → Q ∈ Lq →
        Q = Quotient.mk q z ∨ Q = Quotient.mk q (g z) := fun Q => by
      induction Q using Quotient.inductionOn with
      | _ u =>
        intro hu _
        exact (h.isLoop_of_flagSetoid (Setoid.symm' r (Quotient.exact hu)) hz).2.imp
          (fun e => Quotient.sound (Setoid.symm' q e)) fun e => Quotient.sound (Setoid.symm' q e)
    have hsub : ∀ t : Finset (Quotient q), t ⊆ Lq → (t.filter fun Q => f Q = Quotient.mk r z) ⊆
        ({Quotient.mk q z, Quotient.mk q (g z)} : Finset _) := fun t ht Q hQ => by
      obtain ⟨hQ1, hQ2⟩ := Finset.mem_filter.1 hQ
      simpa using hfib Q hQ2 (ht hQ1)
    by_cases hzg : Quotient.mk q (g z) = Quotient.mk q z
    · have h1 := Finset.card_le_card (hsub Lq (Finset.Subset.refl _))
      have h2 := Finset.card_le_card (hsub Fq hFsub)
      simp only [hzg, Finset.pair_eq_singleton, Finset.card_singleton] at h1 h2
      omega
    · have h1 := (Finset.card_le_card (hsub Lq (Finset.Subset.refl _))).trans Finset.card_le_two
      have h2 : (Fq.filter fun Q => f Q = Quotient.mk r z) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun Q => ?_
        induction Q using Quotient.inductionOn with
        | _ u =>
          intro hu hu'
          obtain ⟨hfu, hcu⟩ := (hmemf u).1 hu
          refine hzg (Quotient.sound ?_)
          rcases hfib _ hu' (hFsub hu) with e' | e'
          · obtain ⟨hfz, hcz⟩ := hfold hfu hcu (Quotient.exact e')
            rw [hfz]
            exact Setoid.symm' q (hac (circleSetoid_right _ _ _))
          · obtain ⟨hfz, hcz⟩ := hfold hfu hcu (Quotient.exact e')
            have hgz := hac (circleSetoid_right a c (g z))
            rwa [← hfz, h.glue_glue] at hgz
      simp only [h2, Finset.card_empty]
      omega

/-- The other classes of arcs and chains hold kept flags. -/
private theorem card_not_isLoop_le (he : h.IsChainEnd e) :
    Nat.card {Q : Quotient (circleSetoid a h.chainFlip) // ¬ h.IsLoop Q.out} ≤
      numCircles e h.keptFlip := by
  classical
  have := Fintype.ofFinite X
  let σ := h.chainFlip
  have hσk : ∀ {x}, c x = x → σ x = b x := h.chainFlip_of_kept
  let q := circleSetoid a σ
  have hac : circleSetoid a c ≤ q := h.circleSetoid_pair_le
  let W : X → Prop := h.IsLoop
  let Lq : Finset (Quotient q) := Finset.univ.filter fun Q => W Q.out
  have hmemq : ∀ z, Quotient.mk q z ∈ Lq ↔ W z := fun z => by
    simp only [Lq, Finset.mem_filter, Finset.mem_univ, true_and]
    exact h.isLoop_congr ((le_sup_left : q ≤ flagSetoid a σ g) (Quotient.mk_out z))
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.compl_filter]
  change Lqᶜ.card ≤ _
  have hle : circleSetoid e h.keptFlip ≤ q.comap Subtype.val :=
    circleSetoid_le (fun z => hac (he.chain z))
      fun z => by
        show q z.1 (b z.1)
        exact hσk z.2 ▸ circleSetoid_right a σ z.1
  let f : Quotient (circleSetoid e h.keptFlip) → Quotient q :=
    Quotient.map' Subtype.val fun _ _ e' => hle e'
  rw [numCircles, Nat.card_eq_fintype_card, ← Finset.card_univ]
  refine Finset.card_le_card_of_surjOn f fun Q => ?_
  induction Q using Quotient.inductionOn with
  | _ z =>
    intro hQ
    have hz : ¬ W z := fun e' => (Finset.mem_compl.1 hQ) ((hmemq z).2 e')
    obtain ⟨y, hzy, hy⟩ : ∃ y, q z y ∧ c y = y := by
      simpa only [W, IsLoop, not_forall, ne_eq, not_not, exists_prop] using hz
    exact ⟨Quotient.mk _ ⟨y, hy⟩, Finset.mem_coe.2 (Finset.mem_univ _),
      Quotient.sound (Setoid.symm' q hzy)⟩

/-- The components after the surgery are no more than the components that are no loops. -/
private theorem card_components_le (he : h.IsChainEnd e) :
    Nat.card (Quotient (flagSetoid e h.keptFlip h.keptGlue)) ≤
      Nat.card {R : Quotient (flagSetoid a h.chainFlip g) // ¬ h.IsLoop R.out} := by
  classical
  have := Fintype.ofFinite X
  let σ := h.chainFlip
  have hσk : ∀ {x}, c x = x → σ x = b x := h.chainFlip_of_kept
  have hσm : ∀ {x}, c x ≠ x → σ x = c x := h.chainFlip_of_moved
  let q := circleSetoid a σ
  let r := flagSetoid a σ g
  let Lr : Finset (Quotient r) := Finset.univ.filter fun R => h.IsLoop R.out
  have hmemr : ∀ z, Quotient.mk r z ∈ Lr ↔ h.IsLoop z := fun z => by
    simp only [Lr, Finset.mem_filter, Finset.mem_univ, true_and]
    exact h.isLoop_congr (Quotient.mk_out z)
  rw [Nat.card_eq_fintype_card (α := {R : Quotient r // ¬ h.IsLoop R.out}), Fintype.card_subtype,
    ← Finset.compl_filter]
  change _ ≤ Lrᶜ.card
  let G := flagSetoid e h.keptFlip h.keptGlue
  let φ : X → Set (Quotient G) := fun z =>
    {Q | ∃ k : {x // c x = x}, circleSetoid a c z k.1 ∧ Quotient.mk G k = Q}
  have hφ : ∀ {z y}, circleSetoid a c z y → φ z = φ y := fun {z y} hzy => Set.ext fun Q =>
    ⟨fun ⟨k, hk, hQ⟩ => ⟨k, Setoid.trans' _ (Setoid.symm' _ hzy) hk, hQ⟩,
      fun ⟨k, hk, hQ⟩ => ⟨k, Setoid.trans' _ hzy hk, hQ⟩⟩
  have hkept : ∀ k : {x // c x = x}, φ k.1 = {Quotient.mk G k} := fun k => Set.ext fun Q => by
    refine ⟨fun ⟨k', hk, hQ⟩ => ?_, fun hQ => ⟨k, Setoid.refl' _ _, hQ.symm⟩⟩
    rcases IsChainEnd.eq_or_eq h he hk with rfl | rfl
    · exact hQ.symm
    · exact hQ.symm.trans (Quotient.sound (Setoid.symm' G (flagSetoid_apply₀ _ _ _ k)))
  have hle : r ≤ Setoid.ker φ := by
    refine flagSetoid_le (fun z => hφ (circleSetoid_left _ _ z)) (fun z => ?_) fun z => ?_
    · show φ z = φ (σ z)
      by_cases hz : c z = z
      · rw [hσk hz]
        have e1 := hkept ⟨z, hz⟩
        have e2 := hkept (h.keptFlip ⟨z, hz⟩)
        simp only [keptFlip, Perm.subtypePerm_apply] at e2
        rw [e1, e2]
        exact congrArg (fun Q => ({Q} : Set _))
          (Quotient.sound (flagSetoid_apply₁ e h.keptFlip h.keptGlue ⟨z, hz⟩))
      · rw [hσm hz]
        exact hφ (circleSetoid_right _ _ z)
    · show φ z = φ (g z)
      have hgle : circleSetoid a c ≤ (circleSetoid a c).comap g :=
        circleSetoid_le (fun u => by
            show circleSetoid a c (g u) (g (a u))
            rw [← h.arc_glue]
            exact circleSetoid_left a c _)
          fun u => by
            show circleSetoid a c (g u) (g (c u))
            rw [← h.pair_glue]
            exact circleSetoid_right a c _
      ext Q
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨h.keptGlue k, hgle hk,
          Quotient.sound (Setoid.symm' G (flagSetoid_apply₂ _ _ _ k))⟩
      · rintro ⟨k, hk, rfl⟩
        refine ⟨h.keptGlue k, ?_, Quotient.sound (Setoid.symm' G (flagSetoid_apply₂ _ _ _ k))⟩
        have e' : circleSetoid a c (g (g z)) (g k.1) := hgle hk
        rwa [h.glue_glue] at e'
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun Q => Quotient.mk r Q.out.1) (fun Q _ => ?_)
    fun Q _ Q' _ e' => ?_
  · exact Finset.mem_coe.2 (Finset.mem_compl.2 fun hQ =>
      (hmemr _).1 hQ Q.out.1 (Setoid.refl' q _) Q.out.2)
  · have hp : φ Q.out.1 = φ Q'.out.1 := hle (Quotient.exact e')
    rw [hkept, hkept, Quotient.out_eq, Quotient.out_eq] at hp
    exact Set.singleton_injective hp

/-- **The surgery gains twice the components that it adds.** -/
theorem eulerChar_add_le (he : h.IsChainEnd e) :
    FlagSurface.eulerChar a b g + 2 * Nat.card (Quotient (flagSetoid e h.keptFlip h.keptGlue)) ≤
      FlagSurface.eulerChar e h.keptFlip h.keptGlue +
        2 * Nat.card (Quotient (flagSetoid a b g)) := by
  classical
  have := Fintype.ofFinite X
  let σ := h.chainFlip
  have hσm : ∀ {x}, c x ≠ x → σ x = c x := h.chainFlip_of_moved
  have hσσ : ∀ x, σ (σ x) = x := h.chainFlip_chainFlip
  have hσne : ∀ x, σ x ≠ x := h.chainFlip_ne
  let q := circleSetoid a σ
  let r := flagSetoid a σ g
  let s := circleSetoid b c
  have hqr : q ≤ r := le_sup_left
  -- components of the three involutions
  have hqs : q ⊔ s ≤ flagSetoid a b σ :=
    sup_le (circleSetoid_le (flagSetoid_apply₀ _ _ _) (flagSetoid_apply₂ _ _ _))
      (circleSetoid_le (flagSetoid_apply₁ _ _ _) fun z => by
        by_cases hz : c z = z
        · rw [hz]
        · exact hσm hz ▸ flagSetoid_apply₂ a b σ z)
  have hrs : flagSetoid a b g ≤ r ⊔ s :=
    flagSetoid_le (fun z => (le_sup_left : r ≤ r ⊔ s) (flagSetoid_apply₀ _ _ _ z))
      (fun z => (le_sup_right : s ≤ r ⊔ s) (circleSetoid_left _ _ z))
      fun z => (le_sup_left : r ≤ r ⊔ s) (flagSetoid_apply₂ _ _ _ z)
  have h1 := card_quotient_add_sup_le s hqr
  have h2 := Setoid.card_quotient_le_of_le hqs
  have h3 := Setoid.card_quotient_le_of_le hrs
  have h4 := numCircles_add_le h.arc_arc h.arc_ne h.flip_flip h.flip_ne hσσ hσne
  have hX : Nat.card X = Nat.card {x // c x = x} + Nat.card {x // c x ≠ x} := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl fun x : X => c x = x).symm
  have h5 := h.four_mul_numCircles_chainFlip
  have hcountF := h.four_mul_card_fold_classes
  have hloops := h.card_loop_classes_le
  have hF := h.card_not_isLoop_le he
  have hcomp := h.card_components_le he
  have hsum : ∀ {Y : Type _} [Finite Y] (p : Y → Prop),
      Nat.card Y = Nat.card {y // p y} + Nat.card {y // ¬ p y} := fun p => by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl p).symm
  have hq := hsum fun Q : Quotient q => h.IsLoop Q.out
  have hr := hsum fun R : Quotient r => h.IsLoop R.out
  have hE := h.four_mul_eulerChar_sub he
  have h4' : 2 * numCircles a b + 2 * numCircles b σ + 2 * Nat.card (Quotient q) ≤
      Nat.card X + 4 * Nat.card (Quotient (flagSetoid a b σ)) := h4
  simp only [q, r, σ] at *
  omega

end IsFolding

end NormalSurfaces.Knottedness
