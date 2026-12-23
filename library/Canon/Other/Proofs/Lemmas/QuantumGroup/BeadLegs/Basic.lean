import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.Finsupp.Basic

/-!
# Beads on legs and their normal forms

A ring stands for a tensor power of an algebra with many legs, with a bead `bead a b` (an R-matrix
in the legs `a`, `b`, or the inverse ribbon element in the leg `a` when `a = b`), a map merging one
leg behind another, and a core: a subring normalised by the beads that contains their commutators.
Modulo the core a product of beads is determined by the signed number of beads of each pair, so it
lies in the core when these numbers vanish.

## Main definitions

* `Canon.BeadLegs`: the data and their rules.
* `Canon.BeadLegs.InClass`: products of beads with given signed numbers times the core.

## Main statements

* `Canon.BeadLegs.exists_of_perm`: the order of the beads does not matter modulo the core.
* `Canon.BeadLegs.InClass.mem_core`: beads with vanishing numbers give an element of the core.
-/

noncomputable section

namespace Canon

/-- A ring with legs: beads on pairs of legs, merging of legs, and a core normalised by the
beads that contains their commutators. -/
structure BeadLegs (ι A : Type*) [DecidableEq ι] [Ring A] where
  /-- The elements that are `1` outside a set of legs. -/
  supp : Finset ι → Subring A
  /-- The core. -/
  core : Subring A
  /-- The bead of a pair of legs. -/
  bead : ι → ι → Aˣ
  /-- The leg `b` written behind the leg `a`. -/
  merge : ι → ι → A →+ A
  supp_mono : Monotone supp
  bead_mem : ∀ a b, (bead a b : A) ∈ supp {a, b}
  bead_inv_mem : ∀ a b, (↑(bead a b)⁻¹ : A) ∈ supp {a, b}
  commute_of_disjoint : ∀ {S T : Finset ι} {x y : A}, Disjoint S T → x ∈ supp S → y ∈ supp T →
    Commute x y
  conj_mem : ∀ a b, ∀ x ∈ core, (bead a b : A) * x * ↑(bead a b)⁻¹ ∈ core
  conj_inv_mem : ∀ a b, ∀ x ∈ core, (↑(bead a b)⁻¹ : A) * x * bead a b ∈ core
  commutator_mem : ∀ p q : ι × ι,
    ((bead p.1 p.2 * bead q.1 q.2 * (bead p.1 p.2)⁻¹ * (bead q.1 q.2)⁻¹ : Aˣ) : A) ∈ core
  merge_one : ∀ a b, merge a b 1 = 1
  merge_mem_supp : ∀ {a b : ι} {S : Finset ι} {x : A}, a ≠ b → x ∈ supp S →
    merge a b x ∈ supp (insert a (S.erase b))
  merge_mem_core : ∀ {a b : ι} {x : A}, a ≠ b → x ∈ core → merge a b x ∈ core
  merge_mul_left : ∀ {a b : ι} {S : Finset ι} {y : A} (z : A), a ≠ b → y ∈ supp S → b ∉ S →
    merge a b (y * z) = y * merge a b z
  merge_mul_right : ∀ {a b : ι} {S : Finset ι} {y : A} (z : A), a ≠ b → y ∈ supp S → a ∉ S →
    merge a b (z * y) = merge a b z * merge a b y
  merge_bead_fst : ∀ {a b c : ι}, a ≠ b → c ≠ a → c ≠ b → merge a b (bead b c) = bead a c
  merge_bead_snd : ∀ {a b c : ι}, a ≠ b → c ≠ a → c ≠ b → merge a b (bead c b) = bead c a
  merge_bead_self : ∀ {a b : ι}, a ≠ b → merge a b (bead b b) = bead a a
  merge_assoc : ∀ {a b c : ι} (z : A), a ≠ b → a ≠ c → b ≠ c →
    merge a c (merge a b z) = merge a b (merge b c z)
  merge_merge : ∀ {a b : ι} {S : Finset ι} {z : A}, a ≠ b → z ∈ supp S → b ∉ S →
    merge a b (merge b a z) = z
  merge_crossing : ∀ {a b : ι} {S : Finset ι} {x : A} (p : ι × ι) (e : Bool), a ≠ b →
    p = (a, b) ∨ p = (b, a) → x ∈ core → x ∈ supp S → b ∉ S →
      ∃ y ∈ core, merge a b ((if e then bead p.1 p.2 else (bead p.1 p.2)⁻¹ : Aˣ) * x) =
        (if e then bead a a else (bead a a)⁻¹ : Aˣ) * y

namespace BeadLegs

variable {ι A : Type*} [DecidableEq ι] [Ring A] (B : BeadLegs ι A)

/-- The unit of a signed bead. -/
def signedBead (f : (ι × ι) × Bool) : Aˣ :=
  if f.2 then B.bead f.1.1 f.1.2 else (B.bead f.1.1 f.1.2)⁻¹

/-- The product of a list of signed beads. -/
def beadProd (L : List ((ι × ι) × Bool)) : Aˣ := (L.map B.signedBead).prod

/-- The signed number of beads of each pair in a list. -/
def numBeads (L : List ((ι × ι) × Bool)) : ι × ι →₀ ℤ :=
  (L.map fun f ↦ Finsupp.single f.1 (if f.2 then 1 else -1)).sum

/-- The beads of a list lie on the legs `S`. -/
def LiesIn (S : Finset ι) (L : List ((ι × ι) × Bool)) : Prop :=
  ∀ f ∈ L, f.1.1 ∈ S ∧ f.1.2 ∈ S

variable {B} {S T : Finset ι} {x y : A}

@[simp]
theorem beadProd_nil (B : BeadLegs ι A) : B.beadProd [] = 1 := rfl

@[simp]
theorem beadProd_cons (f : (ι × ι) × Bool) (L : List ((ι × ι) × Bool)) :
    B.beadProd (f :: L) = B.signedBead f * B.beadProd L := by
  simp [beadProd]

@[simp]
theorem beadProd_append (L L' : List ((ι × ι) × Bool)) :
    B.beadProd (L ++ L') = B.beadProd L * B.beadProd L' := by
  simp [beadProd]

theorem signedBead_mem (f : (ι × ι) × Bool) (h₁ : f.1.1 ∈ S) (h₂ : f.1.2 ∈ S) :
    (B.signedBead f : A) ∈ B.supp S := by
  refine B.supp_mono (show ({f.1.1, f.1.2} : Finset ι) ≤ S by simp [Finset.insert_subset_iff, *]) ?_
  unfold signedBead
  split_ifs
  · exact B.bead_mem _ _
  · exact B.bead_inv_mem _ _

theorem signedBead_inv (f : (ι × ι) × Bool) : (B.signedBead f)⁻¹ = B.signedBead (f.1, !f.2) := by
  obtain ⟨p, e⟩ := f
  cases e <;> simp [signedBead]

theorem beadProd_mem {L : List ((ι × ι) × Bool)} (hL : LiesIn S L) :
    (B.beadProd L : A) ∈ B.supp S ∧ (↑(B.beadProd L)⁻¹ : A) ∈ B.supp S := by
  induction L with
  | nil => simp [beadProd, (B.supp S).one_mem]
  | cons f L ih =>
    obtain ⟨h, h'⟩ := ih fun g hg ↦ hL g (List.mem_cons_of_mem _ hg)
    obtain ⟨hf₁, hf₂⟩ := hL f List.mem_cons_self
    refine ⟨?_, ?_⟩
    · rw [beadProd_cons, Units.val_mul]
      exact mul_mem (signedBead_mem f hf₁ hf₂) h
    · rw [beadProd_cons, mul_inv_rev, Units.val_mul, signedBead_inv]
      exact mul_mem h' (signedBead_mem (f.1, !f.2) hf₁ hf₂)

theorem conj_signedBead_mem (f : (ι × ι) × Bool) (hx : x ∈ B.core) :
    (B.signedBead f : A) * x * ↑(B.signedBead f)⁻¹ ∈ B.core := by
  unfold signedBead
  split_ifs
  · exact B.conj_mem _ _ x hx
  · simpa using B.conj_inv_mem _ _ x hx

theorem conj_beadProd_mem (L : List ((ι × ι) × Bool)) (hx : x ∈ B.core) :
    (B.beadProd L : A) * x * ↑(B.beadProd L)⁻¹ ∈ B.core ∧
      (↑(B.beadProd L)⁻¹ : A) * x * B.beadProd L ∈ B.core := by
  induction L generalizing x with
  | nil => simp [beadProd, hx]
  | cons f L ih =>
    refine ⟨?_, ?_⟩
    · simpa [mul_assoc] using conj_signedBead_mem f (ih hx).1
    · have := (ih (conj_signedBead_mem (f.1, !f.2) hx)).2
      rw [← signedBead_inv] at this
      simpa [mul_assoc] using this

theorem commutator_signedBead_mem (f g : (ι × ι) × Bool) :
    ((B.signedBead f * B.signedBead g * (B.signedBead f)⁻¹ * (B.signedBead g)⁻¹ : Aˣ) : A) ∈
      B.core := by
  obtain ⟨p, e⟩ := f
  obtain ⟨q, e'⟩ := g
  cases e <;> cases e' <;> simp only [signedBead, if_true, Bool.false_eq_true, if_false]
  · have h := B.conj_inv_mem p.1 p.2 _ (B.conj_inv_mem q.1 q.2 _ (B.commutator_mem p q))
    simpa [mul_assoc] using h
  · have h := B.conj_inv_mem p.1 p.2 _ (B.commutator_mem q p)
    simpa [mul_assoc] using h
  · have h := B.conj_inv_mem q.1 q.2 _ (B.commutator_mem q p)
    simpa [mul_assoc] using h
  · exact B.commutator_mem p q

/-- The order of the beads of a product does not matter modulo the core. -/
theorem exists_of_perm {L L' : List ((ι × ι) × Bool)} (h : L.Perm L') (hL : LiesIn S L)
    (hx : x ∈ B.core) (hxS : x ∈ B.supp S) :
    ∃ y ∈ B.core, y ∈ B.supp S ∧ (B.beadProd L : A) * x = B.beadProd L' * y := by
  induction h generalizing x with
  | nil => exact ⟨x, hx, hxS, rfl⟩
  | cons f h ih =>
    obtain ⟨y, hy, hyS, e⟩ := ih (fun g hg ↦ hL g (List.mem_cons_of_mem _ hg)) hx hxS
    exact ⟨y, hy, hyS, by rw [beadProd_cons, beadProd_cons, Units.val_mul, Units.val_mul,
      mul_assoc, e, mul_assoc]⟩
  | swap f g L =>
    set c : Aˣ := (B.signedBead g)⁻¹ * (B.signedBead f)⁻¹ * B.signedBead g * B.signedBead f
      with hc_def
    have hc : (c : A) ∈ B.core := by
      have := B.commutator_signedBead_mem (g.1, !g.2) (f.1, !f.2)
      rw [← signedBead_inv, ← signedBead_inv, inv_inv, inv_inv] at this
      exact this
    have hmem : ∀ a ∈ g :: f :: L, (B.signedBead a : A) ∈ B.supp S ∧
        (↑(B.signedBead a)⁻¹ : A) ∈ B.supp S := fun a ha ↦
      ⟨signedBead_mem a (hL a ha).1 (hL a ha).2,
        signedBead_inv (B := B) a ▸ signedBead_mem (a.1, !a.2) (hL a ha).1 (hL a ha).2⟩
    have hcS : (c : A) ∈ B.supp S := by
      simp only [hc_def, Units.val_mul]
      exact mul_mem (mul_mem (mul_mem (hmem g (by simp)).2 (hmem f (by simp)).2)
        (hmem g (by simp)).1) (hmem f (by simp)).1
    have hP := B.beadProd_mem (S := S) (L := L) fun a ha ↦ hL a (by simp [ha])
    refine ⟨↑(B.beadProd L)⁻¹ * (↑c : A) * B.beadProd L * x,
      mul_mem (conj_beadProd_mem L hc).2 hx, mul_mem (mul_mem (mul_mem hP.2 hcS) hP.1) hxS, ?_⟩
    simp [hc_def, mul_assoc]
  | trans h₁ h₂ ih₁ ih₂ =>
    obtain ⟨y, hy, hyS, e⟩ := ih₁ hL hx hxS
    obtain ⟨z, hz, hzS, e'⟩ := ih₂ (fun g hg ↦ hL g (h₁.mem_iff.2 hg)) hy hyS
    exact ⟨z, hz, hzS, e.trans e'⟩

omit [DecidableEq ι] in
@[simp]
theorem numBeads_cons (f : (ι × ι) × Bool) (L : List ((ι × ι) × Bool)) :
    numBeads (f :: L) = Finsupp.single f.1 (if f.2 then 1 else -1) + numBeads L := by
  simp [numBeads]

omit [DecidableEq ι] in
@[simp]
theorem numBeads_append (L L' : List ((ι × ι) × Bool)) :
    numBeads (L ++ L') = numBeads L + numBeads L' := by
  simp [numBeads]

omit [DecidableEq ι] in
theorem numBeads_perm {L L' : List ((ι × ι) × Bool)} (h : L.Perm L') : numBeads L = numBeads L' :=
  (h.map _).sum_eq

omit [DecidableEq ι] in
/-- A pair with signed number zero that occurs in a list occurs with both signs. -/
theorem mem_not_of_numBeads_eq_zero {L : List ((ι × ι) × Bool)} {p : ι × ι} {e : Bool}
    (h : numBeads L p = 0) (hf : (p, e) ∈ L) : (p, !e) ∈ L := by
  classical
  have key : ∀ L : List ((ι × ι) × Bool),
      numBeads L p = (L.count (p, true) : ℤ) - L.count (p, false) := by
    intro L
    induction L with
    | nil => simp [numBeads]
    | cons f L ih =>
      obtain ⟨q, b⟩ := f
      rw [numBeads_cons, Finsupp.add_apply, ih, List.count_cons, List.count_cons]
      rcases eq_or_ne q p with rfl | hq
      · cases b <;> simp <;> omega
      · simp [hq, hq.symm]
  have h' := key L
  rw [h] at h'
  have hp := List.count_pos_iff.2 hf
  refine List.count_pos_iff.1 ?_
  cases e <;> simp only [Bool.not_false, Bool.not_true] <;> omega

/-- Beads whose signed numbers all vanish give an element of the core. -/
theorem beadProd_mul_mem_core : ∀ (m : ℕ) {L : List ((ι × ι) × Bool)}, L.length = m →
    LiesIn S L → numBeads L = 0 → ∀ {x : A}, x ∈ B.core → x ∈ B.supp S →
      (B.beadProd L : A) * x ∈ B.core := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro L hm hL h0 x hx hxS
  match L with
  | [] => simpa using hx
  | (p, e) :: L =>
    have hmem : (p, !e) ∈ L := by
      have := mem_not_of_numBeads_eq_zero (L := (p, e) :: L) (p := p) (e := e) (by rw [h0]; rfl)
        List.mem_cons_self
      exact (List.mem_cons.1 this).resolve_left (by simp)
    classical
    obtain ⟨y, hy, hyS, e'⟩ := B.exists_of_perm
      ((List.perm_cons_erase hmem).cons (p, e)) hL hx hxS
    rw [e', beadProd_cons, beadProd_cons, ← signedBead_inv (B := B) (p, e), mul_inv_cancel_left]
    refine ih _ (by rw [← hm, List.length_cons, List.length_erase_of_mem hmem]
                    have := List.length_pos_of_mem hmem
                    omega) rfl (fun g hg ↦ hL g (List.mem_cons_of_mem _ (List.mem_of_mem_erase hg)))
      ?_ hy hyS
    have := numBeads_perm ((List.perm_cons_erase hmem).cons (p, e))
    rw [h0, numBeads_cons, numBeads_cons, ← add_assoc, ← Finsupp.single_add] at this
    cases e <;> simpa using this.symm

variable (B) in
/-- The elements on the legs `S` that are a product of beads on `S` with the signed numbers `M`
times an element of the core on `S`. -/
def InClass (S : Finset ι) (M : ι × ι →₀ ℤ) (y : A) : Prop :=
  ∃ L, LiesIn S L ∧ numBeads L = M ∧
    ∃ x ∈ B.core, x ∈ B.supp S ∧ y = B.beadProd L * x

namespace InClass

variable {M M' : ι × ι →₀ ℤ}

theorem of_mem (hx : x ∈ B.core) (hxS : x ∈ B.supp S) : B.InClass S 0 x :=
  ⟨[], by simp [LiesIn], rfl, x, hx, hxS, by simp⟩

theorem mem_core (h : B.InClass S 0 y) : y ∈ B.core := by
  obtain ⟨L, hL, h0, x, hx, hxS, rfl⟩ := h
  exact B.beadProd_mul_mem_core _ rfl hL h0 hx hxS

theorem mono (h : B.InClass S M y) (hST : S ⊆ T) : B.InClass T M y := by
  obtain ⟨L, hL, hM, x, hx, hxS, rfl⟩ := h
  exact ⟨L, fun f hf ↦ ⟨hST (hL f hf).1, hST (hL f hf).2⟩, hM, x, hx, B.supp_mono hST hxS, rfl⟩

theorem mul (h : B.InClass S M x) (h' : B.InClass S M' y) : B.InClass S (M + M') (x * y) := by
  obtain ⟨L, hL, hM, a, ha, haS, rfl⟩ := h
  obtain ⟨L', hL', hM', b, hb, hbS, rfl⟩ := h'
  refine ⟨L ++ L', ?_, by rw [numBeads_append, hM, hM'],
    ↑(B.beadProd L')⁻¹ * a * B.beadProd L' * b, mul_mem (conj_beadProd_mem L' ha).2 hb,
    mul_mem (mul_mem (mul_mem (B.beadProd_mem hL').2 haS) (B.beadProd_mem hL').1) hbS,
    by simp [mul_assoc]⟩
  intro f hf
  exact (List.mem_append.1 hf).elim (hL f) (hL' f)

theorem signedBead (f : (ι × ι) × Bool) (h₁ : f.1.1 ∈ S) (h₂ : f.1.2 ∈ S) :
    B.InClass S (Finsupp.single f.1 (if f.2 then 1 else -1)) (B.signedBead f) :=
  ⟨[f], by simp [LiesIn, h₁, h₂], by simp [numBeads], 1, B.core.one_mem, one_mem _, by simp⟩

end InClass

end BeadLegs

end Canon

end
