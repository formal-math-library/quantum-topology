/-
Automorphisms of free groups computed on lists of letters.
-/
import Canon.Lemmas.StableMappingClass.Torelli.HandleEmbedding

/-!
# Word tables

A word is a list of letters; `2 i` stands for the element `x i` and `2 i + 1` for its inverse.
A table lists the images of `x 0, x 1, …` as words.  Tables compose by substitution with free
reduction, which the kernel can evaluate, so identities between automorphisms that are given by
tables are checked by `decide`.

## Main results

* `StableMappingClass.WordTable.Represents.comp`: tables compose as automorphisms do.
* `StableMappingClass.WordTable.Represents.eq`: equal tables give equal automorphisms.
* `StableMappingClass.WordTable.represents_extTable`: the table of an extension along handles.
-/

open scoped commutatorElement
open Surface Surface.Johnson

noncomputable section

namespace StableMappingClass.WordTable

/-- The opposite letter. -/
def flip (c : ℕ) : ℕ := if c % 2 = 0 then c + 1 else c - 1

/-- Puts a letter before a word, cancelling if possible. -/
def consReduced (c : ℕ) : List ℕ → List ℕ
  | [] => [c]
  | d :: w => if flip c = d then w else c :: d :: w

/-- The reduced product of two words. -/
def cat (u v : List ℕ) : List ℕ := u.foldr consReduced v

/-- The inverse word. -/
def invWord (u : List ℕ) : List ℕ := (u.map flip).reverse

/-- The word that a table gives for a letter. -/
def image (t : List (List ℕ)) (c : ℕ) : List ℕ :=
  if c % 2 = 0 then t.getD (c / 2) [] else invWord (t.getD (c / 2) [])

/-- Substitution of a table into a word. -/
def subst (t : List (List ℕ)) (w : List ℕ) : List ℕ :=
  w.foldr (fun c r => cat (image t c) r) []

/-- The table of a composition. -/
def comp (t s : List (List ℕ)) : List (List ℕ) := s.map (subst t)

/-- The table of the identity. -/
def idTable (n : ℕ) : List (List ℕ) := (List.range n).map fun i => [2 * i]

/-- The table of a product of tabled automorphisms, given by their places in a list. -/
def programTable (n : ℕ) (ts : List (List (List ℕ))) : List ℕ → List (List ℕ)
  | [] => idTable n
  | i :: l => comp (ts.getD i (idTable n)) (programTable n ts l)

variable {G : Type*} [Group G] (x : ℕ → G)

/-- The element of a letter. -/
def letter (c : ℕ) : G := if c % 2 = 0 then x (c / 2) else (x (c / 2))⁻¹

/-- The element of a word. -/
def eval (w : List ℕ) : G := (w.map (letter x)).prod

/-- The empty word is the unit. -/
@[simp] theorem eval_nil : eval x [] = 1 := rfl

/-- A word begins with its first letter. -/
@[simp] theorem eval_cons (c : ℕ) (w : List ℕ) : eval x (c :: w) = letter x c * eval x w := rfl

/-- The opposite letter is the inverse. -/
theorem letter_flip (c : ℕ) : letter x (flip c) = (letter x c)⁻¹ := by
  rcases Nat.mod_two_eq_zero_or_one c with h | h
  · have h₁ : (c + 1) % 2 ≠ 0 := by omega
    have h₂ : (c + 1) / 2 = c / 2 := by omega
    simp [letter, flip, h, h₁, h₂]
  · have h₁ : (c - 1) % 2 = 0 := by omega
    have h₂ : (c - 1) / 2 = c / 2 := by omega
    simp [letter, flip, h, h₁, h₂]

/-- Cancelling does not change the element. -/
theorem eval_consReduced (c : ℕ) (w : List ℕ) :
    eval x (consReduced c w) = letter x c * eval x w := by
  cases w with
  | nil => simp [consReduced]
  | cons d w =>
    by_cases h : flip c = d
    · subst h
      simp [consReduced, letter_flip]
    · simp [consReduced, h]

/-- The reduced product is the product. -/
theorem eval_cat (u v : List ℕ) : eval x (cat u v) = eval x u * eval x v := by
  induction u with
  | nil => simp [cat]
  | cons c u ih =>
    rw [cat, List.foldr_cons, eval_consReduced, ← cat, ih, eval_cons, mul_assoc]

/-- The inverse word is the inverse. -/
theorem eval_invWord (u : List ℕ) : eval x (invWord u) = (eval x u)⁻¹ := by
  induction u with
  | nil => simp [invWord]
  | cons c u ih =>
    simp only [invWord, eval, List.map_reverse, List.map_map] at ih
    simp only [invWord, List.map_cons, List.reverse_cons, eval, List.map_append, List.prod_append,
      List.map_reverse, List.map_map, ih]
    simp [letter_flip]

/-- The table `t` gives the images of all `x i` under `φ`. -/
def Represents (t : List (List ℕ)) (φ : G →* G) : Prop :=
  ∀ i, φ (x i) = eval x (t.getD i [])

variable {x}

/-- Substitution computes the image of a word. -/
theorem Represents.eval_subst {t : List (List ℕ)} {φ : G →* G} (h : Represents x t φ)
    (w : List ℕ) : eval x (subst t w) = φ (eval x w) := by
  induction w with
  | nil => simp [subst]
  | cons c w ih =>
    rw [subst, List.foldr_cons, eval_cat, ← subst, ih, eval_cons, map_mul]
    congr 1
    rcases Nat.mod_two_eq_zero_or_one c with hc | hc <;>
      simp [image, letter, hc, h _, eval_invWord]

/-- Tables compose as the maps do. -/
theorem Represents.comp {t s : List (List ℕ)} {φ ψ : G →* G} (h : Represents x t φ)
    (h' : Represents x s ψ) : Represents x (WordTable.comp t s) (φ.comp ψ) := fun i => by
  have e : (WordTable.comp t s).getD i [] = subst t (s.getD i []) := by
    simp only [WordTable.comp, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases s[i]? <;> rfl
  rw [MonoidHom.comp_apply, h' i, e, h.eval_subst]

/-- Tables of automorphisms compose as products. -/
theorem Represents.mul {t s : List (List ℕ)} {φ ψ : MulAut G}
    (h : Represents x t φ.toMonoidHom) (h' : Represents x s ψ.toMonoidHom) :
    Represents x (WordTable.comp t s) (φ * ψ).toMonoidHom :=
  h.comp h'

/-- Equal tables give equal automorphisms, when the `x i` generate. -/
theorem Represents.eq (hx : Subgroup.closure (Set.range x) = ⊤) {t : List (List ℕ)}
    {φ ψ : MulAut G} (h : Represents x t φ.toMonoidHom) (h' : Represents x t ψ.toMonoidHom) :
    φ = ψ := by
  have e : φ.toMonoidHom = ψ.toMonoidHom :=
    MonoidHom.eq_of_eqOn_dense hx fun _ ⟨i, hi⟩ => hi ▸ (h i).trans (h' i).symm
  exact MulEquiv.ext fun a => DFunLike.congr_fun e a

/-- The table of the identity. -/
theorem represents_idTable {n : ℕ} (hx : ∀ i, n ≤ i → x i = 1) :
    Represents x (idTable n) (1 : MulAut G).toMonoidHom := fun i => by
  change x i = _
  by_cases h : i < n
  · simp [idTable, List.getD_eq_getElem?_getD, h, letter]
  · simp [idTable, List.getD_eq_getElem?_getD, h, hx i (not_lt.1 h)]

/-- A table that undoes one of an automorphism represents the inverse. -/
theorem Represents.inv {n : ℕ} (hx : ∀ i, n ≤ i → x i = 1) {t t' : List (List ℕ)} {φ : MulAut G}
    (h : Represents x t φ.toMonoidHom) (he : WordTable.comp t t' = idTable n) :
    Represents x t' φ⁻¹.toMonoidHom := fun i => by
  change φ.symm (x i) = _
  rw [MulEquiv.symm_apply_eq, ← MulEquiv.coe_toMonoidHom, ← h.eval_subst]
  have e : (WordTable.comp t t').getD i [] = subst t (t'.getD i []) := by
    simp only [WordTable.comp, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases t'[i]? <;> rfl
  rw [← e, he]
  exact represents_idTable hx i

/-- The product of tabled automorphisms, given by their places in a list. -/
def program (φs : List (MulAut G)) : List ℕ → MulAut G
  | [] => 1
  | i :: l => φs.getD i 1 * program φs l

/-- The table of a program represents its product. -/
theorem represents_programTable {n : ℕ} (hx : ∀ i, n ≤ i → x i = 1) {ts : List (List (List ℕ))}
    {φs : List (MulAut G)}
    (h : ∀ i, Represents x (ts.getD i (idTable n)) (φs.getD i 1).toMonoidHom) :
    ∀ l, Represents x (programTable n ts l) (program φs l).toMonoidHom
  | [] => represents_idTable hx
  | i :: l => (h i).mul (represents_programTable hx h l)

/-- Programs with the same table have the same product. -/
theorem program_eq {n : ℕ} (hx : ∀ i, n ≤ i → x i = 1)
    (hgen : Subgroup.closure (Set.range x) = ⊤) {ts : List (List (List ℕ))} {φs : List (MulAut G)}
    (h : ∀ i, Represents x (ts.getD i (idTable n)) (φs.getD i 1).toMonoidHom) {l l' : List ℕ}
    (he : programTable n ts l = programTable n ts l') : program φs l = program φs l' :=
  Represents.eq hgen (represents_programTable hx h l) (he ▸ represents_programTable hx h l')

/-- A program of a concatenation is the product. -/
theorem program_append (φs : List (MulAut G)) :
    ∀ l l', program φs (l ++ l') = program φs l * program φs l'
  | [], _ => (one_mul _).symm
  | i :: l, l' => by rw [List.cons_append, program, program, program_append φs l l', mul_assoc]

/-- A program lies in every subgroup that holds the tabled automorphisms. -/
theorem program_mem {H : Subgroup (MulAut G)} {φs : List (MulAut G)}
    (h : ∀ φ ∈ φs, φ ∈ H) : ∀ l, program φs l ∈ H
  | [] => one_mem H
  | i :: l => by
    refine mul_mem ?_ (program_mem h l)
    rw [List.getD_eq_getElem?_getD]
    cases hi : φs[i]? with
    | none => exact one_mem H
    | some φ => exact h φ (List.mem_of_getElem? hi)

section FreeGroup

variable {k g : ℕ}

/-- The place of a generator. -/
def index (k : ℕ) : Fin k ⊕ Fin k → ℕ := Sum.elim (fun i => i) fun i => k + i

/-- The generators, in the order `a 0, a 1, …, b 0, b 1, …`. -/
def gen (k : ℕ) (i : ℕ) : FreeGroup (Fin k ⊕ Fin k) :=
  if h : i < k then genA ⟨i, h⟩ else if h' : i - k < k then genB ⟨i - k, h'⟩ else 1

/-- The generator at the place of a generator. -/
theorem gen_index (y : Fin k ⊕ Fin k) : gen k (index k y) = FreeGroup.of y := by
  rcases y with i | i <;> simp [gen, index]

/-- Beyond the last place all elements are trivial. -/
theorem gen_eq_one {i : ℕ} (h : 2 * k ≤ i) : gen k i = 1 := by
  rw [gen, dif_neg (by omega), dif_neg (by omega)]

/-- The listed elements generate. -/
theorem closure_range_gen : Subgroup.closure (Set.range (gen k)) = ⊤ := by
  rw [eq_top_iff, ← FreeGroup.closure_range_of]
  exact Subgroup.closure_mono (Set.range_subset_iff.2 fun y => ⟨_, gen_index y⟩)

/-- A place below the end is that of a generator. -/
theorem exists_index {i : ℕ} (h : i < 2 * k) : ∃ y : Fin k ⊕ Fin k, index k y = i := by
  by_cases h' : i < k
  · exact ⟨.inl ⟨i, h'⟩, rfl⟩
  · exact ⟨.inr ⟨i - k, by omega⟩, by simp [index]; omega⟩

/-- The exponent of the generator at a place in a word. -/
def netExponent (w : List ℕ) (i : ℕ) : ℤ := (w.count (2 * i) : ℤ) - w.count (2 * i + 1)

/-- The exponent vector of a word counts its letters. -/
theorem expo_eval_apply (w : List ℕ) (y : Fin k ⊕ Fin k) :
    expo (eval (gen k) w) y = netExponent w (index k y) := by
  unfold netExponent
  induction w with
  | nil => simp
  | cons c w ih =>
    have hg : ∀ i, expo (gen k i) y = if i = index k y then 1 else 0 := by
      intro i
      by_cases hi : i < 2 * k
      · obtain ⟨z, rfl⟩ := exists_index hi
        have hinj : index k z = index k y ↔ z = y := by
          refine ⟨fun e => ?_, fun e => e ▸ rfl⟩
          rcases z with a | a <;> rcases y with b | b <;> simp [index] at e ⊢ <;>
            first
              | exact Fin.ext e
              | omega
        simp only [gen_index, expo_of, Finsupp.single_apply, hinj]
      · have h2 : index k y < 2 * k := by rcases y with a | a <;> simp [index] <;> omega
        rw [gen_eq_one (not_lt.1 hi), expo_one, if_neg (by omega)]
        rfl
    rw [eval_cons, expo_mul, Finsupp.add_apply, ih, List.count_cons, List.count_cons]
    rcases Nat.mod_two_eq_zero_or_one c with hc | hc
    · have h₁ : (c == 2 * index k y + 1) = false := by simp; omega
      rw [letter, if_pos hc, hg]
      by_cases h : c = 2 * index k y
      · simp [h]
        omega
      · simp [h, h₁, show c / 2 ≠ index k y by omega]
    · have h₁ : (c == 2 * index k y) = false := by simp; omega
      rw [letter, if_neg (by omega), expo_inv, Finsupp.neg_apply, hg]
      by_cases h : c = 2 * index k y + 1
      · simp [h, show (2 * index k y + 1) / 2 = index k y by omega]
        omega
      · simp [h, h₁, show c / 2 ≠ index k y by omega]

/-- A table of length at most twice the rank is right if it is right on the generators. -/
theorem represents_of_forall {t : List (List ℕ)}
    {φ : FreeGroup (Fin k ⊕ Fin k) →* FreeGroup (Fin k ⊕ Fin k)} (hl : t.length ≤ 2 * k)
    (h : ∀ y, φ (FreeGroup.of y) = eval (gen k) (t.getD (index k y) [])) :
    Represents (gen k) t φ := fun i => by
  by_cases hi : i < 2 * k
  · obtain ⟨y, rfl⟩ := exists_index hi
    rw [gen_index, h]
  · rw [gen_eq_one (not_lt.1 hi), map_one, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by omega)]
    rfl

/-- The commutator of a handle as a word. -/
def commWord (g : ℕ) (i : Fin g) : List ℕ :=
  [2 * (i : ℕ), 2 * (g + i), 2 * (i : ℕ) + 1, 2 * (g + i) + 1]

/-- What `T` passes over, as a word. -/
def skipTable (T : Fin k ↪o Fin g) : ℕ → List ℕ
  | 0 => []
  | m + 1 => cat (skipTable T m)
      (if h : m < g then (if ∃ j, T j = ⟨m, h⟩ then [] else commWord g ⟨m, h⟩) else [])

/-- The inclusion along `T` as a table. -/
def inclTable (T : Fin k ↪o Fin g) : List (List ℕ) :=
  List.ofFn fun i : Fin (k + k) =>
    let y := finSumFinEquiv.symm i
    let P := skipTable T (T (Sum.elim id id y))
    cat P (cat [2 * index g (Sum.map T T y)] (invWord P))

/-- The table of the extension along `T` of a tabled automorphism. -/
def extTable (T : Fin k ↪o Fin g) (t : List (List ℕ)) : List (List ℕ) :=
  List.ofFn fun i : Fin (g + g) =>
    let x := finSumFinEquiv.symm i
    match (List.finRange k).find? fun j => T j = Sum.elim id id x with
    | none => [2 * index g x]
    | some j =>
      let P := skipTable T (T j)
      let y := Sum.map (fun _ => j) (fun _ => j) x
      cat (invWord P) (cat (subst (inclTable T) (t.getD (index k y) [])) P)

/-- The place of a generator as a place in the joined range. -/
theorem index_eq_finSumFinEquiv (y : Fin k ⊕ Fin k) : index k y = (finSumFinEquiv y : ℕ) := by
  rcases y with i | i <;> simp [index, Nat.add_comm]

/-- The value of an even letter at a generator. -/
theorem eval_singleton_index (y : Fin k ⊕ Fin k) :
    eval (gen k) [2 * index k y] = FreeGroup.of y := by
  simp [eval, letter, gen_index]

/-- The commutator word is the commutator. -/
theorem eval_commWord (i : Fin g) : eval (gen g) (commWord g i) = Handles.comm i := by
  have e₁ : (2 * (i : ℕ) + 1) / 2 = i := by omega
  have e₂ : (2 * (g + (i : ℕ)) + 1) / 2 = g + i := by omega
  have e₃ : gen g (i : ℕ) = genA i := by simp [gen]
  have e₄ : gen g (g + i : ℕ) = genB i := by simp [gen]
  simp [eval, commWord, letter, e₁, e₂, e₃, e₄, commutatorElement_def, mul_assoc,
    Nat.add_mod]

/-- The word of what is passed over. -/
theorem eval_skipTable (T : Fin k ↪o Fin g) (m : ℕ) :
    eval (gen g) (skipTable T m) = Handles.skip T m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [skipTable, eval_cat, ih, Handles.skip]
    congr 1
    by_cases h : m < g
    · by_cases h' : ∃ j, T j = ⟨m, h⟩
      · rw [dif_pos h, dif_pos h, if_pos h', if_pos (by exact h'), eval_nil]
      · rw [dif_pos h, dif_pos h, if_neg h', if_neg (by exact h'), eval_commWord]
    · rw [dif_neg h, dif_neg h, eval_nil]

/-- An entry of a table given by a function. -/
theorem getD_ofFn_index (f : Fin (k + k) → List ℕ) (y : Fin k ⊕ Fin k) :
    (List.ofFn f).getD (index k y) [] = f (finSumFinEquiv y) := by
  rw [index_eq_finSumFinEquiv, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact Fin.isLt _), Option.getD_some,
    List.getElem_ofFn]

/-- Substitution into the table of the inclusion is the inclusion. -/
theorem eval_subst_inclTable (T : Fin k ↪o Fin g) (w : List ℕ) :
    eval (gen g) (subst (inclTable T) w) = Handles.incl T (eval (gen k) w) := by
  have hc : ∀ i, eval (gen g) ((inclTable T).getD i []) = Handles.incl T (gen k i) := by
    intro i
    by_cases hi : i < 2 * k
    · obtain ⟨y, rfl⟩ := exists_index hi
      rw [gen_index, inclTable, getD_ofFn_index, Equiv.symm_apply_apply, Handles.incl_of,
        eval_cat, eval_cat, eval_singleton_index, eval_invWord, eval_skipTable,
        Handles.inclGen, mul_assoc]
    · rw [gen_eq_one (not_lt.1 hi), map_one, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simp [inclTable]; omega)]
      rfl
  induction w with
  | nil => simp [subst]
  | cons c w ih =>
    rw [subst, List.foldr_cons, eval_cat, ← subst, ih, eval_cons, map_mul]
    congr 1
    have hc' := hc (c / 2)
    rw [List.getD_eq_getElem?_getD] at hc'
    rcases Nat.mod_two_eq_zero_or_one c with h | h <;>
      simp [image, letter, h, eval_invWord, hc']

/-- The table of an extension of an endomorphism along handles. -/
theorem represents_extTable_extHom (T : Fin k ↪o Fin g) {t : List (List ℕ)}
    {φ : FreeGroup (Fin k ⊕ Fin k) →* FreeGroup (Fin k ⊕ Fin k)} (h : Represents (gen k) t φ) :
    Represents (gen g) (extTable T t) (Handles.extHom T φ) := by
  refine represents_of_forall (by simp [extTable]; omega) (Handles.forall_gen T (fun y => ?_)
    fun x hx => ?_)
  · have hf : (List.finRange k).find? (fun j => T j = Sum.elim id id (Sum.map T T y)) =
        some (Sum.elim id id y) := by
      obtain ⟨j, hj⟩ : ∃ j, (List.finRange k).find?
          (fun j => T j = Sum.elim id id (Sum.map T T y)) = some j :=
        Option.isSome_iff_exists.1 (List.find?_isSome.2
          ⟨Sum.elim id id y, List.mem_finRange _, by rcases y with i | i <;> simp⟩)
      have := List.find?_some hj
      simp only [decide_eq_true_eq] at this
      rw [hj]
      congr 1
      rcases y with i | i <;> exact T.injective this
    rw [extTable, getD_ofFn_index]
    simp only [Equiv.symm_apply_apply, hf]
    rw [Handles.extHom_of_map, eval_cat, eval_cat,
      eval_invWord, eval_subst_inclTable, eval_skipTable, ← mul_assoc]
    have e : Sum.map (fun _ => Sum.elim id id y) (fun _ => Sum.elim id id y)
        (Sum.map T T y) = y := by
      rcases y with i | i <;> rfl
    rw [e, ← h, gen_index]
  · have hf : (List.finRange k).find? (fun j => T j = Sum.elim id id x) = none := by
      refine List.find?_eq_none.2 fun j _ => ?_
      simpa using fun e => hx ⟨j, e⟩
    rw [extTable, getD_ofFn_index]
    simp only [Equiv.symm_apply_apply, hf]
    rw [Handles.extHom_of_notMem T φ hx, eval_singleton_index]

/-- The table of an extension along handles. -/
theorem represents_extTable (T : Fin k ↪o Fin g) {t : List (List ℕ)}
    {α : MulAut (FreeGroup (Fin k ⊕ Fin k))} (h : Represents (gen k) t α.toMonoidHom) :
    Represents (gen g) (extTable T t) (Handles.ext T α).toMonoidHom := fun i => by
  rw [MulEquiv.coe_toMonoidHom, Handles.ext_apply, represents_extTable_extHom T h i]

end FreeGroup

end StableMappingClass.WordTable
