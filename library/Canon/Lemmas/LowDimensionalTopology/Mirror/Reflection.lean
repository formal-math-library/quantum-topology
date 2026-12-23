/-
Reduced words in the conjugates of the mirrors, and their action.
-/
import Canon.Lemmas.LowDimensionalTopology.Mirror.Group
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Group

/-!
# Normal form in a mirror group

The conjugates of the mirrors by elements of `G` are indexed by pairs of a member `j` and a left
coset of `H j`.  A word in these letters is reduced when neighbours differ.  The mirror group acts
on reduced words, and every element is uniquely a reduced word followed by an element of `G`:
the kernel of the retraction is a free product of groups of order two.

## Main definitions

* `LowDimensionalTopology.MirrorGroup.reflection`: the conjugate of a mirror named by a coset.
* `LowDimensionalTopology.MirrorGroup.word`: the reduced word of an element.

## Main results

* `LowDimensionalTopology.MirrorGroup.wordVal_word_mul_incl`: the normal form.
* `LowDimensionalTopology.MirrorGroup.word_wordVal_mul_incl`: its uniqueness.
-/

noncomputable section

namespace LowDimensionalTopology.MirrorGroup

variable {G ι : Type*} [Group G] {H : ι → Subgroup G}

/-- A letter names a mirror and a left coset of its subgroup. -/
abbrev Letter (H : ι → Subgroup G) : Type _ :=
  Σ j, G ⧸ H j

/-- The letter of a mirror itself. -/
abbrev baseLetter (H : ι → Subgroup G) (j : ι) : Letter H :=
  ⟨j, ((1 : G) : G ⧸ H j)⟩

/-- `G` moves a letter by moving its coset. -/
def smulLetter (g : G) (s : Letter H) : Letter H :=
  ⟨s.1, g • s.2⟩

/-- The identity moves no letter. -/
@[simp] theorem one_smulLetter (s : Letter H) : smulLetter 1 s = s := by
  simp [smulLetter]

/-- Moving letters is an action. -/
theorem mul_smulLetter (g g' : G) (s : Letter H) :
    smulLetter (g * g') s = smulLetter g (smulLetter g' s) := by
  simp only [smulLetter, mul_smul]
  rfl

/-- An element of `G` moves letters injectively. -/
theorem injective_smulLetter (g : G) : Function.Injective (smulLetter (H := H) g) :=
  Function.LeftInverse.injective (g := smulLetter g⁻¹) fun s => by
    rw [← mul_smulLetter, inv_mul_cancel, one_smulLetter]

/-- Moving the letter of a mirror by an element of its subgroup fixes it. -/
theorem smulLetter_baseLetter {j : ι} {h : G} (hh : h ∈ H j) :
    smulLetter h (baseLetter H j) = baseLetter H j := by
  simp only [smulLetter, baseLetter, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
  congr 1
  exact QuotientGroup.eq.2 (by simpa using hh)

/-- The conjugate of a mirror named by a letter. -/
def reflection (H : ι → Subgroup G) (s : Letter H) : MirrorGroup H :=
  incl H s.2.out * mirror H s.1 * (incl H s.2.out)⁻¹

/-- The reflection of a coset is the mirror conjugated by any of its members. -/
theorem reflection_mk (j : ι) (g : G) :
    reflection H ⟨j, (g : G ⧸ H j)⟩ = incl H g * mirror H j * (incl H g)⁻¹ := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (H j) g
  simp only [reflection, hh, map_mul]
  calc incl H g * incl H (h : G) * mirror H j * (incl H g * incl H (h : G))⁻¹
      = incl H g * (incl H (h : G) * mirror H j) * (incl H (h : G))⁻¹ * (incl H g)⁻¹ := by group
    _ = incl H g * mirror H j * (incl H g)⁻¹ := by
      rw [(commute_mirror H h.2).eq]; group

/-- The reflection of the letter of a mirror is that mirror. -/
@[simp] theorem reflection_baseLetter (j : ι) : reflection H (baseLetter H j) = mirror H j := by
  simp [baseLetter, reflection_mk]

/-- Reflections are involutions. -/
@[simp] theorem reflection_mul_self (s : Letter H) : reflection H s * reflection H s = 1 := by
  calc reflection H s * reflection H s
      = incl H s.2.out * (mirror H s.1 * mirror H s.1) * (incl H s.2.out)⁻¹ := by
        simp only [reflection]; group
    _ = 1 := by simp

/-- The retraction kills reflections. -/
@[simp] theorem toBase_reflection (s : Letter H) : toBase H (reflection H s) = 1 := by
  simp [reflection]

/-- Reflections are odd. -/
@[simp] theorem parity_reflection (s : Letter H) :
    parity H (reflection H s) = Multiplicative.ofAdd 1 := by
  simp [reflection]

/-- Conjugation by `G` moves the reflections as it moves their letters. -/
theorem incl_mul_reflection (g : G) (s : Letter H) :
    incl H g * reflection H s = reflection H (smulLetter g s) * incl H g := by
  obtain ⟨j, q⟩ := s
  induction q using QuotientGroup.induction_on with
  | H x =>
    simp only [smulLetter, MulAction.Quotient.smul_coe, smul_eq_mul, reflection_mk, map_mul]
    group

/-- The product of the reflections of a word. -/
def wordVal (H : ι → Subgroup G) (l : List (Letter H)) : MirrorGroup H :=
  (l.map (reflection H)).prod

/-- The empty word has value one. -/
@[simp] theorem wordVal_nil : wordVal H [] = 1 :=
  rfl

/-- The value of a word with a first letter. -/
@[simp] theorem wordVal_cons (s : Letter H) (l : List (Letter H)) :
    wordVal H (s :: l) = reflection H s * wordVal H l :=
  rfl

/-- The value of a concatenation. -/
theorem wordVal_append (l l' : List (Letter H)) :
    wordVal H (l ++ l') = wordVal H l * wordVal H l' := by
  simp [wordVal]

/-- The retraction kills the values of words. -/
@[simp] theorem toBase_wordVal (l : List (Letter H)) : toBase H (wordVal H l) = 1 := by
  induction l with
  | nil => simp
  | cons s l ih => simp [ih]

/-- The reversed word has the inverse value. -/
theorem wordVal_reverse (l : List (Letter H)) : wordVal H l.reverse = (wordVal H l)⁻¹ := by
  induction l with
  | nil => simp
  | cons s l ih =>
    rw [List.reverse_cons, wordVal_append, ih, wordVal_cons, wordVal_cons, wordVal_nil, mul_one,
      mul_inv_rev, inv_eq_of_mul_eq_one_right (reflection_mul_self s)]

/-- Moving the value of a word past an element of `G` moves its letters. -/
theorem incl_mul_wordVal (g : G) (l : List (Letter H)) :
    incl H g * wordVal H l = wordVal H (l.map (smulLetter g)) * incl H g := by
  induction l with
  | nil => simp
  | cons s l ih =>
    rw [wordVal_cons, List.map_cons, wordVal_cons, ← mul_assoc, incl_mul_reflection, mul_assoc,
      ih, mul_assoc]

/-- A word is reduced when neighbouring letters differ. -/
def IsReducedWord (l : List (Letter H)) : Prop :=
  l.IsChain (· ≠ ·)

open Classical in
/-- Multiplying a reduced word by a letter on the left. -/
def toggle (s : Letter H) : List (Letter H) → List (Letter H)
  | [] => [s]
  | t :: l => if t = s then l else s :: t :: l

/-- Toggling keeps a word reduced. -/
theorem IsReducedWord.toggle {s : Letter H} {l : List (Letter H)} (hl : IsReducedWord l) :
    IsReducedWord (toggle s l) := by
  cases l with
  | nil => exact List.isChain_singleton s
  | cons t l =>
    simp only [MirrorGroup.toggle]
    split
    · exact hl.tail
    · next h => exact List.isChain_cons_cons.2 ⟨Ne.symm h, hl⟩

/-- Toggling twice restores a reduced word. -/
theorem toggle_toggle (s : Letter H) {l : List (Letter H)} (hl : IsReducedWord l) :
    toggle s (toggle s l) = l := by
  cases l with
  | nil => simp [toggle]
  | cons t l =>
    by_cases h : t = s
    · subst h
      cases l with
      | nil => simp [toggle]
      | cons u l =>
        have : t ≠ u := (List.isChain_cons_cons.1 hl).1
        simp [toggle, Ne.symm this]
    · simp [toggle, h]

/-- Toggling a letter that differs from the first one puts it in front. -/
theorem toggle_of_isReducedWord {s : Letter H} {l : List (Letter H)}
    (hl : IsReducedWord (s :: l)) : toggle s l = s :: l := by
  cases l with
  | nil => rfl
  | cons t l => simp [toggle, Ne.symm (List.isChain_cons_cons.1 hl).1]

/-- The value of a toggled word. -/
theorem wordVal_toggle (s : Letter H) (l : List (Letter H)) :
    wordVal H (toggle s l) = reflection H s * wordVal H l := by
  cases l with
  | nil => simp [toggle]
  | cons t l =>
    simp only [toggle]
    split
    · next h => subst h; simp [← mul_assoc]
    · simp

/-- Moving the letters commutes with toggling. -/
theorem map_smulLetter_toggle (g : G) (s : Letter H) (l : List (Letter H)) :
    (toggle s l).map (smulLetter g) = toggle (smulLetter g s) (l.map (smulLetter g)) := by
  cases l with
  | nil => rfl
  | cons t l =>
    by_cases h : t = s
    · subst h; simp [toggle]
    · simp [toggle, h, (injective_smulLetter g).ne h]

/-- Moving the letters keeps a word reduced. -/
theorem IsReducedWord.map_smulLetter {l : List (Letter H)} (hl : IsReducedWord l) (g : G) :
    IsReducedWord (l.map (smulLetter g)) :=
  (List.isChain_map _).2 (hl.imp fun _ _ h => (injective_smulLetter g).ne h)

/-- Reduced words. -/
abbrev ReducedWord (H : ι → Subgroup G) : Type _ :=
  {l : List (Letter H) // IsReducedWord l}

/-- `G` acts on reduced words by moving the letters. -/
def basePerm (H : ι → Subgroup G) : G →* Equiv.Perm (ReducedWord H) :=
  MonoidHom.mk'
    (fun g =>
      { toFun := fun w => ⟨w.1.map (smulLetter g), w.2.map_smulLetter g⟩
        invFun := fun w => ⟨w.1.map (smulLetter g⁻¹), w.2.map_smulLetter g⁻¹⟩
        left_inv := fun w => Subtype.ext (by
          simp [List.map_map, Function.comp_def, ← mul_smulLetter])
        right_inv := fun w => Subtype.ext (by
          simp [List.map_map, Function.comp_def, ← mul_smulLetter]) })
    fun g g' => Equiv.ext fun w => Subtype.ext (by
      simp [List.map_map, Function.comp_def, mul_smulLetter])

/-- A mirror acts on reduced words by toggling its letter. -/
def mirrorPerm (H : ι → Subgroup G) (j : ι) : Equiv.Perm (ReducedWord H) :=
  Function.Involutive.toPerm (fun w => ⟨toggle (baseLetter H j) w.1, w.2.toggle⟩)
    fun w => Subtype.ext (toggle_toggle _ w.2)

/-- The mirror group acts on reduced words. -/
def wordPerm (H : ι → Subgroup G) : MirrorGroup H →* Equiv.Perm (ReducedWord H) :=
  lift (basePerm H) (mirrorPerm H)
    (fun _ => Equiv.ext fun w => Subtype.ext (toggle_toggle _ w.2))
    fun j h hh => Equiv.ext fun w => Subtype.ext (by
      change (toggle (baseLetter H j) w.1).map (smulLetter h) =
        toggle (baseLetter H j) (w.1.map (smulLetter h))
      rw [map_smulLetter_toggle, smulLetter_baseLetter hh])

/-- The reduced word of an element of the mirror group. -/
def word (x : MirrorGroup H) : List (Letter H) :=
  (wordPerm H x ⟨[], List.isChain_nil⟩).1

/-- The word of an element is reduced. -/
theorem isReducedWord_word (x : MirrorGroup H) : IsReducedWord (word x) :=
  (wordPerm H x ⟨[], List.isChain_nil⟩).2

/-- The word of an element times one of `G` on the left. -/
theorem word_incl_mul (g : G) (x : MirrorGroup H) :
    word (incl H g * x) = (word x).map (smulLetter g) := by
  simp only [word, map_mul, Equiv.Perm.mul_apply]
  rfl

/-- The word of an element times a mirror on the left. -/
theorem word_mirror_mul (j : ι) (x : MirrorGroup H) :
    word (mirror H j * x) = toggle (baseLetter H j) (word x) := by
  simp only [word, map_mul, Equiv.Perm.mul_apply]
  rfl

/-- The word of an element of `G` is empty. -/
@[simp] theorem word_incl (g : G) : word (incl H g) = [] := by
  rw [← mul_one (incl H g), word_incl_mul]
  simp [word]

/-- The word of an element times a reflection on the left. -/
theorem word_reflection_mul (s : Letter H) (x : MirrorGroup H) :
    word (reflection H s * x) = toggle s (word x) := by
  obtain ⟨j, q⟩ := s
  induction q using QuotientGroup.induction_on with
  | H g =>
    rw [reflection_mk, mul_assoc, mul_assoc, word_incl_mul, word_mirror_mul, ← map_inv,
      word_incl_mul, map_smulLetter_toggle, List.map_map]
    congr 1
    · simp [smulLetter, baseLetter]
    · conv_rhs => rw [← List.map_id (word x)]
      exact congrFun (congrArg List.map (funext fun t => by
        simp [← mul_smulLetter])) _

/-- The word of the value of a reduced word is that word. -/
theorem word_wordVal_mul_incl {l : List (Letter H)} (hl : IsReducedWord l) (g : G) :
    word (wordVal H l * incl H g) = l := by
  induction l with
  | nil => simp
  | cons s l ih =>
    rw [wordVal_cons, mul_assoc, word_reflection_mul, ih hl.tail, toggle_of_isReducedWord hl]

/-- Normal form: every element is the value of its word followed by its image in `G`. -/
theorem wordVal_word_mul_incl (x : MirrorGroup H) :
    wordVal H (word x) * incl H (toBase H x) = x := by
  induction x using induction_left H with
  | one =>
    rw [← map_one (incl H), word_incl, toBase_incl, map_one]
    simp
  | incl_mul g x ih =>
    rw [word_incl_mul, map_mul, toBase_incl, map_mul, ← mul_assoc, ← incl_mul_wordVal, mul_assoc,
      ih]
  | mirror_mul j x ih =>
    rw [word_mirror_mul, map_mul, toBase_mirror, one_mul, wordVal_toggle, reflection_baseLetter,
      mul_assoc, ih]

/-- An element killed by the retraction is the value of its word. -/
theorem wordVal_word_of_toBase_eq_one {x : MirrorGroup H} (hx : toBase H x = 1) :
    wordVal H (word x) = x := by
  simpa [hx] using wordVal_word_mul_incl x

end LowDimensionalTopology.MirrorGroup
