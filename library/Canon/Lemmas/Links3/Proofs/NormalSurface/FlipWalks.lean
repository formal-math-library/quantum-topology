import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.Cochain
import Canon.Published3.Surface.FlagSimplyConnected
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group

/-!
# Simply connected surfaces of flags, twice

A proof about normal surfaces calls a surface of flags simply connected when every cochain on the
flips has value one on every closed walk.  The official notion asks that the walks round the
vertices, the edges and the faces generate the closed walks.  The two agree: the closed walks modulo
the small ones are the values of a cochain.

## Main result

* `Published3.Links.FlipWalks.isFlipSimplyConnected_iff`
-/

open Equiv NormalSurfaces.Haken
open FreeGroup (of)

namespace Published3.Links.FlipWalks

/-! ### Walks as words -/

/-- The word of a walk: the first flip stands on the right. -/
def walkWord : List (Fin 3) → FreeGroup (Fin 3)
  | [] => 1
  | k :: l => walkWord l * of k

/-- The word of a walk round a point. -/
theorem walkWord_roundList (i j : Fin 3) (n : ℕ) :
    walkWord (roundList i j n) = (of j * of i) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [roundList, walkWord, walkWord, ih, mul_assoc, pow_succ]

/-- The word of two walks, one after the other. -/
theorem walkWord_append (l m : List (Fin 3)) : walkWord (l ++ m) = walkWord m * walkWord l := by
  induction l with
  | nil => simp [walkWord]
  | cons k l ih => rw [List.cons_append, walkWord, walkWord, ih, mul_assoc]

/-- Modulo conjugates of squares of letters every word is the word of a walk. -/
theorem exists_walkWord (w : FreeGroup (Fin 3)) :
    ∃ l, (walkWord l)⁻¹ * w ∈ Subgroup.normalClosure (Set.range fun k : Fin 3 => of k * of k) := by
  induction w using FreeGroup.induction_on with
  | C1 => exact ⟨[], by simp [walkWord]⟩
  | of k => exact ⟨[k], by simp [walkWord]⟩
  | inv_of k _ =>
    refine ⟨[k], ?_⟩
    rw [walkWord, walkWord, one_mul, ← mul_inv_rev]
    exact inv_mem (Subgroup.subset_normalClosure ⟨k, rfl⟩)
  | mul v w hv hw =>
    obtain ⟨l, hl⟩ := hv
    obtain ⟨m, hm⟩ := hw
    refine ⟨m ++ l, ?_⟩
    have h := mul_mem (Subgroup.normalClosure_normal.conj_mem _ hl (walkWord m)⁻¹) hm
    rw [walkWord_append]
    convert h using 1
    group

variable {Φ : Type} {r : Fin 3 → Perm Φ}

/-- The word of a walk acts by the walk. -/
theorem lift_walkWord (φ : Φ) (l : List (Fin 3)) :
    FreeGroup.lift r (walkWord l) φ = flipEnd r φ l := by
  induction l generalizing φ with
  | nil => simp [walkWord]
  | cons k l ih => rw [walkWord, map_mul, Perm.mul_apply, FreeGroup.lift_apply_of, ih, flipEnd_cons]

/-! ### Cochains vanish on small walks -/

section Cochain

variable {H : Type} [Group H] (hr : ∀ k, Function.Involutive (r k)) (c : FlipCochain r H)

/-- A flip, on the flags with an element of the group: it multiplies by its value. -/
def flipPerm (k : Fin 3) : Perm (H × Φ) :=
  Function.Involutive.toPerm (fun p => (p.1 * c.val k p.2, r k p.2)) fun p => by
    simp [c.val_flip, hr k p.2]

/-- The values of `flipPerm`. -/
theorem flipPerm_apply (k : Fin 3) (p : H × Φ) :
    flipPerm hr c k p = (p.1 * c.val k p.2, r k p.2) :=
  rfl

/-- A walk multiplies by its value. -/
theorem lift_flipPerm_walkWord (p : H × Φ) (l : List (Fin 3)) :
    FreeGroup.lift (flipPerm hr c) (walkWord l) p = (p.1 * c.value p.2 l, flipEnd r p.2 l) := by
  induction l generalizing p with
  | nil => simp [walkWord, flipValue]
  | cons k l ih =>
    rw [walkWord, map_mul, Perm.mul_apply, FreeGroup.lift_apply_of, ih]
    simp [flipPerm_apply, flipValue, mul_assoc]

/-- The flags move as they do without the group. -/
theorem lift_flipPerm_snd (w : FreeGroup (Fin 3)) (p : H × Φ) :
    (FreeGroup.lift (flipPerm hr c) w p).2 = FreeGroup.lift r w p.2 := by
  induction w using FreeGroup.induction_on generalizing p with
  | C1 => simp
  | of k => simp [flipPerm_apply]
  | inv_of k ih =>
    rw [map_inv, map_inv, Perm.eq_inv_iff_eq, ← ih, ← Perm.mul_apply,
      mul_inv_cancel, Perm.one_apply]
  | mul v w hv hw => rw [map_mul, Perm.mul_apply, hv, hw, map_mul, Perm.mul_apply]

/-- The small closed walks at a flag move no element of the group. -/
theorem lift_flipPerm_eq {x : Φ} {w : FreeGroup (Fin 3)}
    (hw : w ∈ Subgroup.closure {g | FreeGroup.lift r g x = x ∧
      ∃ (u : FreeGroup (Fin 3)) (i j : Fin 3) (n : ℕ), g = u⁻¹ * (of i * of j) ^ n * u}) :
    ∀ a : H, FreeGroup.lift (flipPerm hr c) w (a, x) = (a, x) := by
  induction hw using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨hgx, u, i, j, n, rfl⟩ := hg
    intro a
    rw [map_mul, map_mul, map_inv, Perm.mul_apply, Perm.mul_apply, Perm.inv_eq_iff_eq] at hgx ⊢
    set p := FreeGroup.lift (flipPerm hr c) u (a, x) with hp
    rw [← lift_flipPerm_snd hr c u (a, x), ← hp] at hgx
    rcases eq_or_ne j i with rfl | hij
    · have h : FreeGroup.lift (flipPerm hr c) (of j * of j) = 1 := by
        ext1 q
        simp [flipPerm_apply, c.val_flip, hr j q.2]
      rw [map_pow, h, one_pow, Perm.one_apply]
    · rw [← walkWord_roundList, lift_walkWord] at hgx
      have h : c.value p.2 (roundList j i n) = 1 := c.round j i p.2 n hij hgx
      rw [← walkWord_roundList, lift_flipPerm_walkWord, hgx, h, mul_one]
  | one => simp
  | mul v w _ _ hv hw => exact fun a => by rw [map_mul, Perm.mul_apply, hw, hv]
  | inv v _ hv => exact fun a => by rw [map_inv, Perm.inv_eq_iff_eq, hv]

include hr in
/-- **Cochains have value one on closed walks** of a simply connected surface. -/
theorem value_eq_one (h : IsFlagSimplyConnected r) {x : Φ} {l : List (Fin 3)}
    (hl : flipEnd r x l = x) : c.value x l = 1 := by
  have key := lift_flipPerm_eq hr c (h x (walkWord l) (by rw [lift_walkWord, hl])) 1
  rw [lift_flipPerm_walkWord] at key
  simpa using congrArg Prod.fst key

end Cochain

/-! ### The cochain of the closed walks modulo the small ones -/

section Quotient

variable (r) (x : Φ)

/-- The closed walks at a flag. -/
def closedWords : Subgroup (FreeGroup (Fin 3)) :=
  (MulAction.stabilizer (Perm Φ) x).comap (FreeGroup.lift r)

/-- The closed walks that are made of small ones. -/
def smallWords : Subgroup (FreeGroup (Fin 3)) :=
  Subgroup.closure {g | FreeGroup.lift r g x = x ∧
    ∃ (u : FreeGroup (Fin 3)) (i j : Fin 3) (n : ℕ), g = u⁻¹ * (of i * of j) ^ n * u}

variable {r x}

/-- Small walks are closed. -/
theorem smallWords_le : smallWords r x ≤ closedWords r x :=
  (Subgroup.closure_le _).2 fun _ hg => hg.1

/-- The small walks are normal among the closed ones. -/
theorem conj_mem_smallWords {g s : FreeGroup (Fin 3)} (hg : g ∈ smallWords r x)
    (hs : s ∈ closedWords r x) : s * g * s⁻¹ ∈ smallWords r x := by
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    refine Subgroup.subset_closure ⟨mul_mem (mul_mem hs hg.1) (inv_mem hs), ?_⟩
    obtain ⟨-, u, i, j, n, rfl⟩ := hg
    exact ⟨u * s⁻¹, i, j, n, by group⟩
  | one => simp
  | mul v w _ _ hv hw =>
    convert mul_mem hv hw using 1
    group
  | inv v _ hv =>
    convert inv_mem hv using 1
    group

instance : ((smallWords r x).subgroupOf (closedWords r x)).Normal :=
  ⟨fun _ hg s => conj_mem_smallWords hg s.2⟩

variable (r x) in
/-- The group of the closed walks modulo the small ones. -/
abbrev WalkGroup : Type :=
  closedWords r x ⧸ (smallWords r x).subgroupOf (closedWords r x)

open Classical in
variable (r x) in
/-- The class of a closed walk. -/
noncomputable def walkClass (g : FreeGroup (Fin 3)) : WalkGroup r x :=
  if hg : g ∈ closedWords r x then QuotientGroup.mk ⟨g, hg⟩ else 1

/-- The class of a product. -/
theorem walkClass_mul {g h : FreeGroup (Fin 3)} (hg : g ∈ closedWords r x)
    (hh : h ∈ closedWords r x) : walkClass r x (g * h) = walkClass r x g * walkClass r x h := by
  rw [walkClass, walkClass, walkClass, dif_pos hg, dif_pos hh, dif_pos (mul_mem hg hh)]
  rfl

/-- Only the small walks have the trivial class. -/
theorem walkClass_eq_one_iff {g : FreeGroup (Fin 3)} (hg : g ∈ closedWords r x) :
    walkClass r x g = 1 ↔ g ∈ smallWords r x := by
  rw [walkClass, dif_pos hg, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]

open Classical in
variable (r x) in
/-- A walk from the flag to another flag, if there is one. -/
noncomputable def base (φ : Φ) : FreeGroup (Fin 3) :=
  if h : ∃ t, FreeGroup.lift r t x = φ then h.choose else 1

/-- The chosen walk ends at the flag. -/
theorem lift_base {φ : Φ} (h : ∃ t, FreeGroup.lift r t x = φ) :
    FreeGroup.lift r (base r x φ) x = φ := by
  rw [base, dif_pos h]
  exact h.choose_spec

variable (r x) in
/-- The closed walk that goes backwards along a given one. -/
noncomputable def loopWord (g : FreeGroup (Fin 3)) (φ : Φ) : FreeGroup (Fin 3) :=
  (base r x φ)⁻¹ * g⁻¹ * base r x (FreeGroup.lift r g φ)

/-- It is closed. -/
theorem loopWord_mem {φ : Φ} (h : ∃ t, FreeGroup.lift r t x = φ) (g : FreeGroup (Fin 3)) :
    loopWord r x g φ ∈ closedWords r x := by
  have h' : ∃ t, FreeGroup.lift r t x = FreeGroup.lift r g φ :=
    h.imp' (g * ·) fun t ht => by rw [map_mul, Perm.mul_apply, ht]
  change FreeGroup.lift r _ x = x
  rw [loopWord, map_mul, map_mul, map_inv, map_inv, Perm.mul_apply, Perm.mul_apply, lift_base h',
    Perm.inv_eq_iff_eq, Perm.inv_eq_iff_eq, lift_base h]

/-- Closed walks follow each other. -/
theorem loopWord_mul (g h : FreeGroup (Fin 3)) (φ : Φ) :
    loopWord r x (g * h) φ = loopWord r x h φ * loopWord r x g (FreeGroup.lift r h φ) := by
  simp only [loopWord, map_mul, Perm.mul_apply]
  group

/-- Going round a point is small. -/
theorem loopWord_mem_smallWords {φ : Φ} (h : ∃ t, FreeGroup.lift r t x = φ) (i j : Fin 3) (n : ℕ)
    (hφ : FreeGroup.lift r ((of i * of j) ^ n) φ = φ) :
    loopWord r x ((of i * of j) ^ n) φ ∈ smallWords r x := by
  have hmem := inv_mem (loopWord_mem h ((of i * of j) ^ n))
  have heq : (loopWord r x ((of i * of j) ^ n) φ)⁻¹ =
      (base r x φ)⁻¹ * (of i * of j) ^ n * base r x φ := by
    rw [loopWord, hφ]
    group
  rw [← inv_mem_iff]
  exact Subgroup.subset_closure ⟨hmem, base r x φ, i, j, n, heq⟩

open Classical in
variable (r x) in
/-- The class of a flip, on the flags that can be reached. -/
noncomputable def flipClass (k : Fin 3) (φ : Φ) : WalkGroup r x :=
  if ∃ t, FreeGroup.lift r t x = φ then walkClass r x (loopWord r x (of k) φ) else 1

/-- A flip leads to flags that can be reached. -/
theorem reach_flip {φ : Φ} (k : Fin 3) :
    (∃ t, FreeGroup.lift r t x = r k φ) ↔ ∃ t, FreeGroup.lift r t x = φ := by
  refine ⟨fun ⟨t, ht⟩ => ⟨(of k)⁻¹ * t, ?_⟩, fun ⟨t, ht⟩ => ⟨of k * t, ?_⟩⟩
  · rw [map_mul, Perm.mul_apply, ht, map_inv, FreeGroup.lift_apply_of, Perm.inv_eq_iff_eq]
  · rw [map_mul, Perm.mul_apply, ht, FreeGroup.lift_apply_of]

/-- The class of a walk of flips. -/
theorem flipValue_flipClass {φ : Φ} (h : ∃ t, FreeGroup.lift r t x = φ) (l : List (Fin 3)) :
    flipValue r (flipClass r x) φ l = walkClass r x (loopWord r x (walkWord l) φ) := by
  induction l generalizing φ with
  | nil =>
    have := loopWord_mem_smallWords h 0 0 0 (by simp)
    rw [pow_zero] at this
    rw [flipValue, walkWord, (walkClass_eq_one_iff (smallWords_le this)).2 this]
  | cons k l ih =>
    have h' := (reach_flip k).2 h
    rw [flipValue, ih h', flipClass, if_pos h, walkWord, loopWord_mul,
      walkClass_mul (loopWord_mem h _) (by rw [FreeGroup.lift_apply_of]; exact loopWord_mem h' _),
      FreeGroup.lift_apply_of]

/-- Flags that cannot be reached do not count. -/
theorem flipValue_flipClass_of_not {φ : Φ} (h : ¬ ∃ t, FreeGroup.lift r t x = φ)
    (l : List (Fin 3)) : flipValue r (flipClass r x) φ l = 1 := by
  induction l generalizing φ with
  | nil => rfl
  | cons k l ih => rw [flipValue, ih (mt (reach_flip k).1 h), flipClass, if_neg h, one_mul]

variable (x) in
/-- The cochain of the closed walks modulo the small ones. -/
noncomputable def walkCochain (hr : ∀ k, Function.Involutive (r k)) :
    FlipCochain r (WalkGroup r x) where
  val := flipClass r x
  val_flip k φ := by
    by_cases h : ∃ t, FreeGroup.lift r t x = φ
    · have h2 : flipValue r (flipClass r x) φ [k, k] = 1 := by
        have := loopWord_mem_smallWords h k k 1 (by simp [hr k φ])
        rw [flipValue_flipClass h, walkWord, walkWord, walkWord, one_mul]
        rw [pow_one] at this
        exact (walkClass_eq_one_iff (smallWords_le this)).2 this
      rw [flipValue, flipValue, flipValue, mul_one] at h2
      exact (inv_eq_of_mul_eq_one_right h2).symm
    · rw [flipClass, flipClass, if_neg h, if_neg (mt (reach_flip k).1 h), inv_one]
  round i j φ n _ hn := by
    by_cases h : ∃ t, FreeGroup.lift r t x = φ
    · rw [← lift_walkWord, walkWord_roundList] at hn
      have := loopWord_mem_smallWords h j i n hn
      rw [flipValue_flipClass h, walkWord_roundList]
      exact (walkClass_eq_one_iff (smallWords_le this)).2 this
    · exact flipValue_flipClass_of_not h _

/-- Conjugates of squares of letters are small. -/
theorem normalClosure_le_smallWords (hr : ∀ k, Function.Involutive (r k)) :
    Subgroup.normalClosure (Set.range fun k : Fin 3 => of k * of k) ≤ smallWords r x := by
  refine (Subgroup.closure_le _).2 fun g hg => ?_
  obtain ⟨-, ⟨k, rfl⟩, hg⟩ := Group.mem_conjugatesOfSet_iff.1 hg
  obtain ⟨u, rfl⟩ := isConj_iff.1 hg
  have h : FreeGroup.lift r (of k * of k) = 1 := by
    ext1 φ
    simp [hr k φ]
  refine Subgroup.subset_closure ⟨?_, u⁻¹, k, k, 1, by rw [inv_inv, pow_one]⟩
  rw [map_mul, map_mul, h, mul_one, map_inv, mul_inv_cancel, Perm.one_apply]

end Quotient

/-- **Simply connected surfaces of flags are the same**, for three involutions: every cochain has
value one on every closed walk exactly when the small closed walks generate the closed ones. -/
theorem isFlipSimplyConnected_iff (hr : ∀ k, Function.Involutive (r k)) :
    IsFlipSimplyConnected r ↔ IsFlagSimplyConnected r := by
  refine ⟨fun h x w hw => ?_, fun h H _ c x l hl => value_eq_one hr c h hl⟩
  obtain ⟨l, hl⟩ := exists_walkWord w
  have hl := normalClosure_le_smallWords (x := x) hr hl
  have hx : ∃ t, FreeGroup.lift r t x = x := ⟨1, by simp⟩
  have hlx : FreeGroup.lift r (walkWord l) x = x := by
    have h1 : FreeGroup.lift r ((walkWord l)⁻¹ * w) x = x := smallWords_le hl
    rw [map_mul, Perm.mul_apply, hw, map_inv, Perm.inv_eq_iff_eq] at h1
    exact h1.symm
  have key := h _ (walkCochain x hr) x l (by rw [← lift_walkWord, hlx])
  change flipValue r (flipClass r x) x l = 1 at key
  rw [flipValue_flipClass hx, walkClass_eq_one_iff (loopWord_mem hx _), loopWord, hlx] at key
  have hb : base r x x ∈ closedWords r x := lift_base hx
  have hs := inv_mem (conj_mem_smallWords key hb)
  have heq : w = (base r x x * ((base r x x)⁻¹ * (walkWord l)⁻¹ * base r x x) *
      (base r x x)⁻¹)⁻¹ * ((walkWord l)⁻¹ * w) := by group
  rw [heq]
  exact mul_mem hs hl

end Published3.Links.FlipWalks
