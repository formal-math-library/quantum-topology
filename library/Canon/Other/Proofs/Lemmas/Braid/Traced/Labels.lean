import Canon.Other.Proofs.Lemmas.Braid.Traced.Congruence
import Mathlib.Algebra.Group.Commute.Hom
import Mathlib.Algebra.Group.End
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Traced braids with labels at the tops of the strands

A labelling gives every top position of a traced braid a label, and it is consistent when each
closed strand carries one label at its two ends. The elementary changes of traced braids carry
consistent labellings along, so an equivalence of traced braids turns every consistent labelling
of one into one of the other, with the same labels at the open ends.

## Main definitions

* `Canon.TracedBraid.strandPerm`: the permutation of the positions under a braid.
* `Canon.TracedBraid.LabelEquiv`: equivalence of labelled traced braids.

## Main statements

* `Canon.TracedBraid.Equiv.exists_labelEquiv`: an equivalence carries labellings along.
-/

namespace Canon.TracedBraid

open BraidGroup

variable {κ : Type*} {n p q i j l : ℕ}

/-- The permutation of the natural numbers under a braid, fixed from `n` on. -/
def strandPerm (n : ℕ) : BraidGroup n →* Equiv.Perm ℕ :=
  (Equiv.Perm.extendDomainHom (Fin.equivSubtype (n := n))).comp toPerm

theorem strandPerm_apply (β : BraidGroup n) (h : q < n) :
    strandPerm n β q = toPerm β ⟨q, h⟩ := by
  exact (Equiv.Perm.extendDomain_apply_subtype (b := q) (toPerm β)
    (Fin.equivSubtype (n := n)) h).trans rfl

theorem strandPerm_apply_of_le (β : BraidGroup n) (h : n ≤ q) : strandPerm n β q = q :=
  Equiv.Perm.extendDomain_apply_not_subtype _ _ (not_lt.2 h)

theorem strandPerm_lt (β : BraidGroup n) (h : q < n) : strandPerm n β q < n := by
  rw [strandPerm_apply β h]
  exact Fin.isLt _

theorem strandPerm_gen (h : i + 1 < n) : strandPerm n (gen n i) = Equiv.swap i (i + 1) := by
  refine Equiv.ext fun x => ?_
  rcases Nat.lt_or_ge x n with hx | hx
  · rw [gen_of_lt h, strandPerm_apply _ hx, toPerm_σ]
    simp only [Equiv.swap_apply_def, left, right, Fin.ext_iff]
    split_ifs <;> simp_all
  · rw [strandPerm_apply_of_le _ hx, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]

theorem strandPerm_gen_apply_of_lt (hp : p ≤ l) (hq : q < p) : strandPerm n (gen n l) q = q := by
  rcases Nat.lt_or_ge (l + 1) n with h | h
  · rw [strandPerm_gen h, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  · simp [gen_eq_one h]

theorem strandPerm_gen_apply_self (x : ℕ) :
    strandPerm n (gen n l) (strandPerm n (gen n l) x) = x := by
  rcases Nat.lt_or_ge (l + 1) n with h | h
  · simp [strandPerm_gen h]
  · simp [gen_eq_one h]

theorem strandPerm_gen_mem (hp : p ≤ l) (hq : p ≤ q) (hqn : q < n) :
    p ≤ strandPerm n (gen n l) q ∧ strandPerm n (gen n l) q < n := by
  refine ⟨?_, strandPerm_lt _ hqn⟩
  by_contra h
  have := strandPerm_gen_apply_of_lt (n := n) hp (not_le.1 h)
  rw [strandPerm_gen_apply_self] at this
  omega

theorem strandPerm_letter (h : i + 1 < n) (o : Bool) :
    strandPerm n (letter n i o) = Equiv.swap i (i + 1) := by
  cases o <;> simp [letter, strandPerm_gen h, Equiv.Perm.inv_def]

theorem strandPerm_widen (β : BraidGroup n) : strandPerm (n + 1) (widen β) = strandPerm n β := by
  induction β using induction_gen with
  | one => simp
  | gen_mul i β hi ih => simp [hi, ih, strandPerm_gen, show i + 1 < n + 1 by omega]
  | inv_gen_mul i β hi ih => simp [hi, ih, strandPerm_gen, show i + 1 < n + 1 by omega]

theorem strandPerm_shift_zero (h : 1 + n ≤ n + 1) (β : BraidGroup n) :
    strandPerm (n + 1) (shift 1 h β) 0 = 0 := by
  induction β using induction_gen with
  | one => simp
  | gen_mul i β hi ih =>
    simp [shift_gen _ hi, ih, strandPerm_gen, show 1 + i + 1 < n + 1 by omega,
      Equiv.swap_apply_of_ne_of_ne, show 0 ≠ 1 + i by omega]
  | inv_gen_mul i β hi ih =>
    simp [shift_gen _ hi, ih, strandPerm_gen, show 1 + i + 1 < n + 1 by omega,
      Equiv.Perm.inv_def, Equiv.swap_apply_of_ne_of_ne, show 0 ≠ 1 + i by omega]

theorem strandPerm_shift_succ (h : 1 + n ≤ n + 1) (β : BraidGroup n) (x : ℕ) :
    strandPerm (n + 1) (shift 1 h β) (x + 1) = strandPerm n β x + 1 := by
  induction β using induction_gen generalizing x with
  | one => simp
  | gen_mul i β hi ih =>
    simp only [map_mul, shift_gen _ hi, Equiv.Perm.mul_apply, ih, strandPerm_gen hi,
      strandPerm_gen (show 1 + i + 1 < n + 1 by omega), Equiv.swap_apply_def]
    split_ifs <;> omega
  | inv_gen_mul i β hi ih =>
    simp only [map_mul, map_inv, shift_gen _ hi, Equiv.Perm.mul_apply, ih, strandPerm_gen hi,
      strandPerm_gen (show 1 + i + 1 < n + 1 by omega), Equiv.Perm.inv_def, Equiv.symm_swap,
      Equiv.swap_apply_def]
    split_ifs <;> omega

/-- A path takes its first position to its last and moves those between one down. -/
theorem strandPerm_path {a b : ℕ} (hab : a ≤ b) (hb : b < n) (x : ℕ) :
    strandPerm n (path n a b) x = if x = a then b else if a < x ∧ x ≤ b then x - 1 else x := by
  induction b, hab using Nat.le_induction generalizing x with
  | base =>
    simp only [path_self, map_one, Equiv.Perm.one_apply]
    split_ifs <;> omega
  | succ b hab ih =>
    rw [path_succ hab, map_mul, Equiv.Perm.mul_apply, ih (by omega), strandPerm_gen hb]
    simp only [Equiv.swap_apply_def]
    split_ifs <;> omega

/-- A traced braid with a label at the top of each position. -/
abbrev Labelled (κ : Type*) : Type _ := (Σ n, BraidGroup n) × (ℕ → κ)

/-- The labelling gives the two ends of each closed strand one label. -/
def IsConsistent (p : ℕ) (x : Labelled κ) : Prop :=
  ∀ q, p ≤ q → q < x.1.1 → x.2 (strandPerm x.1.1 x.1.2 q) = x.2 q

/-- Multiplication on the two sides, with the labels carried to the new top. -/
def mulBoth (L R : ∀ n, BraidGroup n) (x : Labelled κ) : Labelled κ :=
  (⟨x.1.1, L x.1.1 * x.1.2 * R x.1.1⟩, x.2 ∘ ((strandPerm x.1.1 (L x.1.1))⁻¹ : Equiv.Perm ℕ))

/-- A new pair of ends with the label `c`. -/
def cupLabelled (i j : ℕ) (c : κ) (x : Labelled κ) : Labelled κ :=
  (cup i j x.1, (fun q => Nat.casesOn q c x.2) ∘
    ((strandPerm (x.1.1 + 1) (path _ 0 i))⁻¹ : Equiv.Perm ℕ))

/-- The elementary changes of labelled traced braids. -/
inductive LabelStep (p : ℕ) : Labelled κ → Labelled κ → Prop
  | conj {n : ℕ} (l : ℕ) (hl : p ≤ l) (β : BraidGroup n) (f : ℕ → κ) :
      LabelStep p (⟨n, β⟩, f)
        (⟨n, (gen n l)⁻¹ * β * gen n l⟩, f ∘ (strandPerm n (gen n l) : Equiv.Perm ℕ))
  | stab {n : ℕ} (hp : p ≤ n) (hn : 0 < n) (α β : BraidGroup n) (o : Bool) (f : ℕ → κ) :
      LabelStep p (⟨n, α * β⟩, f) (⟨n + 1, widen α * letter (n + 1) (n - 1) o * widen β⟩,
        Function.update f n (f (strandPerm n α (n - 1))))
  | relabel {n : ℕ} (β : BraidGroup n) {f g : ℕ → κ} (h : ∀ x < n, f x = g x) :
      LabelStep p (⟨n, β⟩, f) (⟨n, β⟩, g)

/-- Equivalence of labelled traced braids with `p` open strands. -/
def LabelEquiv (p : ℕ) : Labelled κ → Labelled κ → Prop := Relation.EqvGen (LabelStep p)

variable {x y z : Labelled κ}

theorem LabelEquiv.refl (x : Labelled κ) : LabelEquiv p x x := Relation.EqvGen.refl x

theorem LabelEquiv.symm (h : LabelEquiv p x y) : LabelEquiv p y x := Relation.EqvGen.symm _ _ h

theorem LabelEquiv.trans (h : LabelEquiv p x y) (h' : LabelEquiv p y z) : LabelEquiv p x z :=
  Relation.EqvGen.trans _ _ _ h h'

theorem LabelEquiv.mk_congr {β γ : BraidGroup n} {f g : ℕ → κ} (h : β = γ)
    (hfg : ∀ x < n, f x = g x) : LabelEquiv p (⟨n, β⟩, f) (⟨n, γ⟩, g) :=
  h ▸ .rel _ _ (.relabel β hfg)

theorem LabelEquiv.map {F : Labelled κ → Labelled κ} (h : LabelEquiv p x y)
    (hF : ∀ x y, LabelStep p x y → LabelEquiv q (F x) (F y)) : LabelEquiv q (F x) (F y) := by
  induction h with
  | rel x y h => exact hF x y h
  | refl x => exact .refl _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

theorem LabelEquiv.mono (hqp : q ≤ p) (h : LabelEquiv p x y) : LabelEquiv q x y :=
  h.map (F := fun x => x) fun x y h => by
    cases h with
    | conj l hl β f => exact .rel _ _ (.conj l (hqp.trans hl) β f)
    | stab hp hn α β o f => exact .rel _ _ (.stab (hqp.trans hp) hn α β o f)
    | relabel β h => exact .rel _ _ (.relabel β h)

/-- Labelled equivalence is equivalence. -/
theorem LabelEquiv.equiv (h : LabelEquiv p x y) : Equiv p x.1 y.1 := by
  induction h with
  | rel x y h =>
    cases h with
    | conj l hl β f => exact .rel _ _ (.conj l hl β)
    | stab hp hn α β o f => exact .rel _ _ (.stab hp hn α β o)
    | relabel β h => exact .refl _
  | refl x => exact .refl _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

theorem strandPerm_stab (hn : 0 < n) (α β : BraidGroup n) (o : Bool) (x : ℕ) :
    strandPerm (n + 1) (widen α * letter (n + 1) (n - 1) o * widen β) x =
      strandPerm n α (Equiv.swap (n - 1) n (strandPerm n β x)) := by
  rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, strandPerm_widen,
    strandPerm_widen, strandPerm_letter (show n - 1 + 1 < n + 1 by omega),
    show n - 1 + 1 = n by omega]

/-- A stabilisation does not move the labels at the bottom. -/
theorem label_stab_bottom (hn : 0 < n) (α β : BraidGroup n) (o : Bool) (f : ℕ → κ) (hq : q < n) :
    Function.update f n (f (strandPerm n α (n - 1)))
        (strandPerm (n + 1) (widen α * letter (n + 1) (n - 1) o * widen β) q) =
      f (strandPerm n (α * β) q) := by
  rw [strandPerm_stab hn, map_mul, Equiv.Perm.mul_apply]
  rcases eq_or_ne (strandPerm n β q) (n - 1) with h | h
  · rw [h, Equiv.swap_apply_left, strandPerm_apply_of_le _ le_rfl, Function.update_self]
  · have := strandPerm_lt β hq
    rw [Equiv.swap_apply_of_ne_of_ne h (by omega), Function.update_of_ne]
    exact (strandPerm_lt α this).ne

/-- A stabilisation puts the new bottom end below the label it continues. -/
theorem label_stab_last (hn : 0 < n) (α β : BraidGroup n) (o : Bool) (f : ℕ → κ) :
    Function.update f n (f (strandPerm n α (n - 1)))
        (strandPerm (n + 1) (widen α * letter (n + 1) (n - 1) o * widen β) n) =
      f (strandPerm n α (n - 1)) := by
  rw [strandPerm_stab hn, strandPerm_apply_of_le β le_rfl, Equiv.swap_apply_right,
    Function.update_of_ne (strandPerm_lt α (by omega)).ne]

theorem LabelStep.isConsistent_iff (h : LabelStep p x y) :
    IsConsistent p x ↔ IsConsistent p y := by
  cases h with
  | @conj n l hl β f =>
    have key : ∀ z, strandPerm n ((gen n l)⁻¹ * β * gen n l) z =
        strandPerm n (gen n l) (strandPerm n β (strandPerm n (gen n l) z)) := fun z => by
      simp only [map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
        Equiv.symm_apply_eq, strandPerm_gen_apply_self]
    refine ⟨fun hx q hq hqn => ?_, fun hy q hq hqn => ?_⟩
    · have hm := strandPerm_gen_mem (n := n) hl hq hqn
      simpa [key, strandPerm_gen_apply_self] using hx _ hm.1 hm.2
    · have hm := strandPerm_gen_mem (n := n) hl hq hqn
      simpa [key, strandPerm_gen_apply_self] using hy _ hm.1 hm.2
  | @stab n hp hn α β o f =>
    refine ⟨fun hx q hq hqn => ?_, fun hy q hq hqn => ?_⟩
    · rcases Nat.lt_or_ge q n with h | h
      · exact (label_stab_bottom hn α β o f h).trans ((hx q hq h).trans
          (Function.update_of_ne h.ne _ _).symm)
      · obtain rfl : q = n := by
          have : q < n + 1 := hqn
          omega
        exact (label_stab_last hn α β o f).trans
          (Function.update_self (f := f) q (f (strandPerm q α (q - 1)))).symm
    · have h := hy q hq (Nat.lt_succ_of_lt hqn)
      exact ((label_stab_bottom hn α β o f hqn).symm.trans h).trans
        (Function.update_of_ne (show q ≠ n from ne_of_lt hqn) _ _)
  | @relabel n β f g hfg =>
    exact forall₃_congr fun q _ hq => by
      show f (strandPerm n β q) = f q ↔ g (strandPerm n β q) = g q
      rw [hfg q hq, hfg _ (strandPerm_lt β hq)]

/-- Two labelled traced braids have the same labels at the open ends. -/
def SameEnds (p : ℕ) (x y : Labelled κ) : Prop :=
  ∀ q < p, x.2 q = y.2 q ∧
    x.2 (strandPerm x.1.1 x.1.2 q) = y.2 (strandPerm y.1.1 y.1.2 q)

theorem LabelEquiv.isConsistent_iff (h : LabelEquiv p x y) :
    IsConsistent p x ↔ IsConsistent p y := by
  induction h with
  | rel x y h => exact h.isConsistent_iff
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

theorem LabelEquiv.sameEnds (h : LabelEquiv p x y) (hp : p ≤ x.1.1) : SameEnds p x y := by
  have key : ∀ {x y}, LabelEquiv (κ := κ) p x y → (p ≤ x.1.1 → SameEnds p x y) := by
    intro x y h
    induction h with
    | refl x => exact fun _ q _ => ⟨rfl, rfl⟩
    | symm x y hxy ih =>
      exact fun hy q hq =>
        ⟨((ih ((LabelEquiv.equiv hxy).le_iff.2 hy)) q hq).1.symm,
          ((ih ((LabelEquiv.equiv hxy).le_iff.2 hy)) q hq).2.symm⟩
    | trans x y z hxy hyz ih ih' =>
      exact fun hx q hq =>
        ⟨((ih hx) q hq).1.trans (ih' ((LabelEquiv.equiv hxy).le_iff.1 hx) q hq).1,
          ((ih hx) q hq).2.trans (ih' ((LabelEquiv.equiv hxy).le_iff.1 hx) q hq).2⟩
    | rel x y h =>
      intro hx q hq
      cases h with
      | @conj n l hl β f =>
        refine ⟨by simp [strandPerm_gen_apply_of_lt (n := n) hl hq], ?_⟩
        simp [strandPerm_gen_apply_of_lt (n := n) hl hq, Equiv.Perm.inv_def]
      | @stab n hp hn α β o f =>
        exact ⟨(Function.update_of_ne (show q ≠ n by omega) _ _).symm,
          (label_stab_bottom hn α β o f (by omega)).symm⟩
      | @relabel n β f g hfg =>
        have : q < n := hq.trans_le hx
        exact ⟨hfg q this, hfg _ (strandPerm_lt β this)⟩
  exact key h hp

/-- An equivalence of traced braids carries consistent labellings along. -/
theorem Equiv.exists_labelEquiv {x y : Σ n, BraidGroup n} (h : Equiv p x y) {f : ℕ → κ}
    (hf : IsConsistent p (x, f)) : ∃ g, LabelEquiv p (x, f) (y, g) := by
  suffices key : (∀ f : ℕ → κ, IsConsistent p (x, f) → ∃ g, LabelEquiv p (x, f) (y, g)) ∧
      ∀ g : ℕ → κ, IsConsistent p (y, g) → ∃ f, LabelEquiv p (x, f) (y, g) from key.1 f hf
  clear hf f
  induction h with
  | refl x => exact ⟨fun f _ => ⟨f, .refl _⟩, fun f _ => ⟨f, .refl _⟩⟩
  | symm x y _ ih =>
    exact ⟨fun f hf => (ih.2 f hf).imp fun _ h => h.symm,
      fun f hf => (ih.1 f hf).imp fun _ h => h.symm⟩
  | trans x y z _ _ ih ih' =>
    refine ⟨fun f hf => ?_, fun g hg => ?_⟩
    · obtain ⟨g, hg⟩ := ih.1 f hf
      obtain ⟨k, hk⟩ := ih'.1 g (hg.isConsistent_iff.1 hf)
      exact ⟨k, hg.trans hk⟩
    · obtain ⟨k, hk⟩ := ih'.2 g hg
      obtain ⟨f, hf⟩ := ih.2 k (hk.isConsistent_iff.2 hg)
      exact ⟨f, hf.trans hk⟩
  | rel x y h =>
    cases h with
    | @conj n l hl β =>
      refine ⟨fun f _ => ⟨_, .rel _ _ (.conj l hl β f)⟩,
        fun g _ => ⟨g ∘ (strandPerm n (gen n l) : Equiv.Perm ℕ), ?_⟩⟩
      refine LabelEquiv.trans (.rel _ _ (.conj l hl β _)) (.mk_congr rfl fun x _ => ?_)
      simp [strandPerm_gen_apply_self]
    | @stab n hp hn α β o =>
      refine ⟨fun f _ => ⟨_, .rel _ _ (.stab hp hn α β o f)⟩, fun g hg => ⟨g, ?_⟩⟩
      refine LabelEquiv.trans (.rel _ _ (.stab hp hn α β o g)) (.mk_congr rfl fun x hx => ?_)
      rcases eq_or_ne x n with rfl | hxn
      · have h := hg x hp (Nat.lt_succ_self x)
        rw [Function.update_self]
        change g (strandPerm (x + 1) _ x) = g x at h
        rwa [strandPerm_stab hn, strandPerm_apply_of_le β le_rfl, Equiv.swap_apply_right] at h
      · rw [Function.update_of_ne hxn]

/-- A path in the closed strands slides round them with its labels. -/
theorem labelEquiv_path_conj {a : ℕ} (ha : p ≤ a) (b : ℕ) (x : Labelled κ) :
    LabelEquiv p (mulBoth (fun n => path n a b) (fun n => (path n a b)⁻¹) x) x := by
  obtain ⟨⟨n, β⟩, f⟩ := x
  induction b generalizing β f with
  | zero => exact .mk_congr (by simp [path]) fun x _ => by simp [path]
  | succ b ih =>
    rcases Nat.lt_or_ge b a with h | h
    · refine .mk_congr ?_ fun x _ => ?_ <;> simp [path_of_le (show b + 1 ≤ a by omega)]
    · refine LabelEquiv.trans (LabelEquiv.trans (.rel _ _ (.conj b (ha.trans h) _ _))
        (.mk_congr ?_ fun x _ => ?_)) (ih f β)
      · simp only [path_succ h, mul_inv_rev]
        group
      · simp only [path_succ h, Function.comp_apply, map_mul, mul_inv_rev, Equiv.Perm.mul_apply,
          Equiv.Perm.inv_def]
        rw [Equiv.symm_apply_apply]

variable {L R : ∀ n, BraidGroup n}

theorem IsOpen.strandPerm_apply_of_le (hL : IsOpen p L) (hn : p ≤ n) :
    strandPerm (n + 1) (L (n + 1)) n = n := by
  rw [← hL.widen_eq n hn, strandPerm_widen, TracedBraid.strandPerm_apply_of_le _ le_rfl]

theorem LabelEquiv.mulBoth (h : LabelEquiv p x y) (hL : IsOpen p L) (hR : IsOpen p R) :
    LabelEquiv p (mulBoth L R x) (mulBoth L R y) :=
  h.map fun x y h => by
    cases h with
    | @conj n l hl β f =>
      refine LabelEquiv.trans (.rel _ _ (.conj l hl _ _)) (.mk_congr ?_ fun x _ => ?_)
      · have h₁ := (Commute.inv_left (hL.commute n l hl)).eq
        have h₂ := (hR.commute n l hl).eq
        simp only [mul_assoc]
        rw [← mul_assoc, h₁, ← h₂]
        simp only [mul_assoc]
      · have h := (Commute.map (hL.commute n l hl) (strandPerm n)).inv_right.eq
        exact congrArg f (DFunLike.congr_fun h x).symm
    | @stab n hp hn α β o f =>
      refine LabelEquiv.trans (.mk_congr (show L n * (α * β) * R n = L n * α * (β * R n) by group)
        fun x _ => rfl) (LabelEquiv.trans (.rel _ _ (.stab hp hn (L n * α) (β * R n) o _))
          (.mk_congr ?_ fun x hx => ?_))
      · simp only [map_mul, hL.widen_eq n hp, hR.widen_eq n hp, mul_assoc]
      · have hLn := hL.strandPerm_apply_of_le hp
        simp only [Function.comp_apply, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
          Equiv.symm_apply_apply]
        rw [← hL.widen_eq n hp, strandPerm_widen]
        rcases eq_or_ne x n with rfl | hxn
        · rw [Function.update_self, (Equiv.symm_apply_eq _).2
            (TracedBraid.strandPerm_apply_of_le (L x) le_rfl).symm, Function.update_self]
        · rw [Function.update_of_ne hxn, Function.update_of_ne fun e => hxn
            (((Equiv.symm_apply_eq (strandPerm n (L n))).1 e).trans
              (TracedBraid.strandPerm_apply_of_le (L n) le_rfl))]
          rfl
    | @relabel n β f g hfg =>
      refine .mk_congr rfl fun x hx => hfg _ ?_
      rw [← map_inv]
      exact strandPerm_lt _ hx

theorem LabelEquiv.cupLabelled (hi : i ≤ p) (hj : j ≤ p) (c : κ) (h : LabelEquiv p x y) :
    LabelEquiv (p + 1) (cupLabelled i j c x) (cupLabelled i j c y) :=
  h.map fun x y h => by
    cases h with
    | @conj n l hl β f =>
      rcases Nat.lt_or_ge (l + 1) n with hn | hn
      · refine LabelEquiv.trans (.rel _ _ (.conj (l + 1) (by omega) _ _))
            (.mk_congr ?_ fun x _ => ?_)
        · have h₁ : Commute (gen (n + 1) (l + 1)) (path (n + 1) 0 i) :=
            commute_gen_path (Or.inr (by omega))
          have h₂ : Commute (gen (n + 1) (l + 1)) (path (n + 1) 0 j) :=
            commute_gen_path (Or.inr (by omega))
          simp only [map_mul, map_inv, shift_gen _ hn, add_comm 1 l]
          simp only [mul_assoc]
          rw [← mul_assoc, (Commute.inv_left h₁).eq, ← (Commute.inv_right h₂).eq]
          simp only [mul_assoc]
        · have h₁ := (((commute_gen_path (n := n + 1) (l := l + 1) (a := 0) (b := i)
            (Or.inr (by omega))).map (strandPerm (n + 1))).inv_right).eq
          simp only [Function.comp_apply]
          rw [← Equiv.Perm.mul_apply, ← h₁, Equiv.Perm.mul_apply]
          generalize ((strandPerm (n + 1)) (path (n + 1) 0 i))⁻¹ x = z
          rw [strandPerm_gen (show l + 1 + 1 < n + 1 by omega), strandPerm_gen hn]
          rcases z with _ | z
          · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
            rfl
          · simp only [Equiv.swap_apply_def]
            split_ifs <;> first | rfl | omega
      · refine .mk_congr (by simp [gen_eq_one hn]) fun x _ => ?_
        simp [gen_eq_one hn]
    | @stab n hp hn α β o f =>
      refine LabelEquiv.trans ?_ (LabelEquiv.trans (.rel _ _ (.stab (p := p + 1)
        (Nat.add_le_add_right hp 1) (Nat.succ_pos n) (path _ 0 i * shift 1 (by omega) α)
        (shift 1 (by omega) β * (path _ 0 j)⁻¹) o
        (TracedBraid.cupLabelled i j c (⟨n, α * β⟩, f)).2)) (.mk_congr ?_ fun x hx => ?_))
      · exact .mk_congr (by simp only [mul_assoc, map_mul]) fun _ _ => rfl
      · have hl : shift 1 (by omega : 1 + (n + 1) ≤ n + 1 + 1) (letter (n + 1) (n - 1) o) =
            letter (n + 1 + 1) n o := by
          cases o <;> simp [letter, shift_gen _ (show n - 1 + 1 < n + 1 by omega),
            show 1 + (n - 1) = n by omega]
        simp only [map_mul, hl, widen_path (show i < n + 1 ∨ i ≤ 0 by omega), map_inv,
          widen_path (show j < n + 1 ∨ j ≤ 0 by omega), Nat.add_sub_cancel,
          shift_one_widen (h' := le_of_eq (add_comm 1 n)), mul_assoc]
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        simp only [TracedBraid.cupLabelled, TracedBraid.cup, Nat.add_sub_cancel, map_mul,
          Equiv.Perm.mul_apply, Function.comp_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply,
          strandPerm_shift_succ]
        rw [← widen_path (n := m + 1 + 1) (a := 0) (b := i) (by omega), strandPerm_widen]
        have hlast := strandPerm_apply_of_le (path (m + 1 + 1) 0 i) (le_refl (m + 1 + 1))
        rcases eq_or_ne x (m + 1 + 1) with rfl | hxn
        · rw [Function.update_self, (Equiv.symm_apply_eq _).2 hlast.symm]
          simp
        · rw [Function.update_of_ne hxn]
          simp only [Function.comp_apply]
          have hz : (strandPerm (m + 1 + 1) (path (m + 1 + 1) 0 i)).symm x ≠ m + 1 + 1 :=
            fun e => hxn (((Equiv.symm_apply_eq _).1 e).trans hlast)
          generalize (strandPerm (m + 1 + 1) (path (m + 1 + 1) 0 i)).symm x = z at hz
          rcases z with _ | z
          · rfl
          · exact (Function.update_of_ne (show z ≠ m + 1 by omega) _ _).symm
    | @relabel n β f g hfg =>
      refine .mk_congr rfl fun x hx => ?_
      simp only [Function.comp_apply]
      have := strandPerm_lt (path (n + 1) 0 i)⁻¹ hx
      rw [map_inv] at this
      generalize ((strandPerm (n + 1)) (path (n + 1) 0 i))⁻¹ x = z at this
      rcases z with _ | z
      · rfl
      · exact hfg z (by omega)

end Canon.TracedBraid
