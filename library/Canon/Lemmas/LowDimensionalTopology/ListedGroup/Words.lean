/-
Walks along the edges of a listed complex as words.
-/
import Canon.Lemmas.NormalSurfaces.Conjugacy.EdgeImage
import Canon.Lemmas.NormalSurfaces.Conjugacy.WordProblem

/-!
# Walk words of a listed complex

The numbered pair of two labels is a generator, and each three labels of one member give a relator.
A walk of labels, each two consecutive ones in one member, is then a word; composing and reversing
walks multiply and invert their values.  All of this is primitive recursive in the list.

## Main definitions

* `LowDimensionalTopology.ListedGroup.faceWords`: the relators of the three labels of a member.
* `LowDimensionalTopology.ListedGroup.isWalk`, `walkWord`: walks and their words.
* `LowDimensionalTopology.ListedGroup.treeHom`: the substitution that replaces each pair by the closed walk
  through it along given walks from a base label.
-/

open NormalSurfaces.Conjugacy (GenWord wordGroup wordVal walkVal relatorSet)

namespace LowDimensionalTopology.ListedGroup

variable {c : ℕ × List (List ℕ)} {a b e : ℕ} {l : List ℕ}

/-- Two labels up to the bound that lie in one member. -/
def SameMember (c : ℕ × List (List ℕ)) (a b : ℕ) : Prop :=
  a ≤ c.1 ∧ b ≤ c.1 ∧ ∃ m ∈ c.2, a ∈ m ∧ b ∈ m

instance : Decidable (SameMember c a b) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem SameMember.symm (h : SameMember c a b) : SameMember c b a :=
  ⟨h.2.1, h.1, h.2.2.imp fun _ ⟨hm, ha, hb⟩ => ⟨hm, hb, ha⟩⟩

theorem SameMember.left (h : SameMember c a b) : SameMember c a a :=
  ⟨h.1, h.1, h.2.2.imp fun _ ⟨hm, ha, _⟩ => ⟨hm, ha, ha⟩⟩

theorem SameMember.right (h : SameMember c a b) : SameMember c b b := h.symm.left

/-- The relator of three labels of a member. -/
def faceWord (a b e : ℕ) : GenWord :=
  [(Nat.pair a b, true), (Nat.pair b e, true), (Nat.pair a e, false)]

/-- The relators of the three labels up to the bound of each member. -/
def faceWords (c : ℕ × List (List ℕ)) : List GenWord :=
  c.2.flatMap fun m => m.flatMap fun a => m.flatMap fun b => m.flatMap fun e =>
    bif decide (a ≤ c.1) && decide (b ≤ c.1) && decide (e ≤ c.1) then [faceWord a b e] else []

theorem mem_faceWords {r : GenWord} : r ∈ faceWords c ↔ ∃ m ∈ c.2, ∃ a ∈ m, ∃ b ∈ m, ∃ e ∈ m,
    (a ≤ c.1 ∧ b ≤ c.1 ∧ e ≤ c.1) ∧ r = faceWord a b e := by
  simp only [faceWords, List.mem_flatMap]
  refine exists_congr fun m => and_congr_right fun _ => exists_congr fun a => and_congr_right
    fun _ => exists_congr fun b => and_congr_right fun _ => exists_congr fun e => and_congr_right
      fun _ => ?_
  by_cases h : a ≤ c.1 ∧ b ≤ c.1 ∧ e ≤ c.1
  · simp [h.1, h.2.1, h.2.2]
  · simp only [h, false_and, iff_false]
    rw [not_and_or, not_and_or] at h
    rcases h with h | h | h <;> simp [h]

/-- A complex each member of which lies in a member of another has fewer relators. -/
theorem faceWords_subset {c' : ℕ × List (List ℕ)} (hn : c'.1 ≤ c.1)
    (h : ∀ m ∈ c'.2, ∃ M ∈ c.2, m ⊆ M) : faceWords c' ⊆ faceWords c := fun r hr => by
  obtain ⟨m, hm, a, ha, b, hb, e, he, ⟨h1, h2, h3⟩, rfl⟩ := mem_faceWords.1 hr
  obtain ⟨M, hM, hsub⟩ := h m hm
  exact mem_faceWords.2 ⟨M, hM, a, hsub ha, b, hsub hb, e, hsub he,
    ⟨h1.trans hn, h2.trans hn, h3.trans hn⟩, rfl⟩

/-- The value of the step between two labels. -/
def stepVal (c : ℕ × List (List ℕ)) (a b : ℕ) : wordGroup (faceWords c) :=
  PresentedGroup.of (Nat.pair a b)

/-- Along three labels of a member the steps multiply. -/
theorem stepVal_mul {m : List ℕ} (hm : m ∈ c.2) (ha : a ∈ m) (hb : b ∈ m) (he : e ∈ m)
    (hac : a ≤ c.1) (hbc : b ≤ c.1) (hec : e ≤ c.1) :
    stepVal c a b * stepVal c b e = stepVal c a e := by
  have h : wordVal (faceWords c) (faceWord a b e) = 1 := PresentedGroup.one_of_mem
    (List.mem_map.2 ⟨_, mem_faceWords.2 ⟨m, hm, a, ha, b, hb, e, he, ⟨hac, hbc, hec⟩, rfl⟩, rfl⟩)
  rw [wordVal, show FreeGroup.mk (faceWord a b e) = FreeGroup.of (Nat.pair a b) *
    FreeGroup.of (Nat.pair b e) * (FreeGroup.of (Nat.pair a e))⁻¹ from rfl, map_mul, map_mul,
    map_inv, mul_inv_eq_one] at h
  exact h

/-- The step from a label to itself is trivial. -/
theorem stepVal_self (h : SameMember c a a) : stepVal c a a = 1 :=
  let ⟨ha, _, _, hm, ham, _⟩ := h
  mul_eq_left.1 (stepVal_mul hm ham ham ham ha ha ha)

/-- The step back inverts. -/
theorem stepVal_symm (h : SameMember c a b) : stepVal c b a = (stepVal c a b)⁻¹ :=
  let ⟨ha, hb, _, hm, ham, hbm⟩ := h
  eq_inv_of_mul_eq_one_right ((stepVal_mul hm ham hbm ham ha hb ha).trans (stepVal_self h.left))

/-- The word of a walk. -/
def walkWord (l : List ℕ) : GenWord :=
  (l.zip l.tail).map fun p => (Nat.pair p.1 p.2, true)

/-- The value of the word of a walk is the product of its steps. -/
theorem wordVal_walkWord :
    ∀ l, wordVal (faceWords c) (walkWord l) = walkVal (stepVal c) l
  | [] => map_one _
  | [_] => map_one _
  | a :: b :: l => by
    rw [show walkWord (a :: b :: l) = [(Nat.pair a b, true)] ++ walkWord (b :: l) from rfl,
      wordVal, ← FreeGroup.mul_mk, map_mul]
    exact congrArg (_ * ·) (wordVal_walkWord (b :: l))

/-- A walk in the complex from `a` to `b`. -/
def isWalk (c : ℕ × List (List ℕ)) (a b : ℕ) (l : List ℕ) : Bool :=
  decide (l.head? = some a) && decide (l.getLast? = some b) && decide (SameMember c a a) &&
    (l.zip l.tail).all fun p => decide (SameMember c p.1 p.2)

@[simp]
theorem isWalk_singleton : isWalk c a b [e] ↔ e = a ∧ e = b ∧ SameMember c a a := by
  simp [isWalk, and_assoc]

theorem isWalk_cons_cons {x : ℕ} :
    isWalk c a b (e :: x :: l) ↔ e = a ∧ SameMember c a x ∧ isWalk c x b (x :: l) := by
  simp only [isWalk, Bool.and_eq_true, decide_eq_true_eq, List.head?_cons, Option.some.injEq,
    List.getLast?_cons_cons, List.tail_cons, List.zip_cons_cons, List.all_cons]
  constructor
  · rintro ⟨⟨⟨rfl, hlast⟩, -⟩, hex, hr⟩
    exact ⟨rfl, hex, ⟨⟨trivial, hlast⟩, hex.right⟩, hr⟩
  · rintro ⟨rfl, hex, ⟨⟨-, hlast⟩, -⟩, hr⟩
    exact ⟨⟨⟨rfl, hlast⟩, hex.left⟩, hex, hr⟩

/-- Induction along a walk. -/
theorem walk_induction {P : ∀ a l, isWalk c a b l → Prop} (base : ∀ h, P b [b] h)
    (step : ∀ a x r h, SameMember c a x → ∀ hr : isWalk c x b (x :: r), P x (x :: r) hr →
      P a (a :: x :: r) h) :
    ∀ {a : ℕ} {l : List ℕ} (h : isWalk c a b l), P a l h
  | a, [], h => absurd h (by simp [isWalk])
  | a, [e], h => by
    obtain ⟨rfl, rfl, -⟩ := isWalk_singleton.1 h
    exact base h
  | a, e :: x :: r, h => by
    obtain ⟨rfl, hax, hr⟩ := isWalk_cons_cons.1 h
    exact step _ x r h hax hr (walk_induction base step hr)

theorem sameMember_left (h : isWalk c a b l) : SameMember c a a := by
  simp only [isWalk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

theorem sameMember_right (h : isWalk c a b l) : SameMember c b b :=
  walk_induction (P := fun _ _ _ => SameMember c b b) (fun h => sameMember_left h)
    (fun _ _ _ _ _ _ ih => ih) h

/-- A walk followed by a step. -/
theorem isWalk_concat (h : isWalk c a b l) (hbe : SameMember c b e) :
    isWalk c a e (l ++ [e]) ∧ walkVal (stepVal c) (l ++ [e]) =
      walkVal (stepVal c) l * stepVal c b e := by
  induction h using walk_induction with
  | base hb => simp [isWalk_cons_cons, hbe, hbe.right, walkVal]
  | step a x r ha hax hr ih =>
    simp only [List.cons_append] at ih ⊢
    exact ⟨isWalk_cons_cons.2 ⟨rfl, hax, ih.1⟩, by simp [walkVal, ih.2, mul_assoc]⟩

/-- Two walks compose. -/
theorem isWalk_append {l' : List ℕ} (h : isWalk c a b l) (h' : isWalk c b e l') :
    isWalk c a e (l ++ l'.tail) ∧ walkVal (stepVal c) (l ++ l'.tail) =
      walkVal (stepVal c) l * walkVal (stepVal c) l' := by
  induction h' using walk_induction generalizing l with
  | base hb => simpa [walkVal] using h
  | step b x r hb hbx hr ih =>
    obtain ⟨hw, hv⟩ := isWalk_concat h hbx
    have := ih hw
    simp only [List.tail_cons, List.append_assoc, List.singleton_append] at this ⊢
    exact ⟨this.1, by rw [this.2, hv, walkVal, mul_assoc]⟩

/-- The walk backwards inverts. -/
theorem isWalk_reverse (h : isWalk c a b l) :
    isWalk c b a l.reverse ∧ walkVal (stepVal c) l.reverse = (walkVal (stepVal c) l)⁻¹ := by
  induction h using walk_induction with
  | base hb => simp [walkVal, hb]
  | step a x r ha hax hr ih =>
    obtain ⟨hw, hv⟩ := isWalk_concat ih.1 hax.symm
    rw [List.reverse_cons]
    exact ⟨hw, by rw [hv, ih.2, stepVal_symm hax, walkVal, mul_inv_rev]⟩

/-- A homomorphism takes a walk to the product of the images of its steps. -/
theorem map_walkVal {G : Type*} [Group G] {H : Type*} [Group H] (f : G →* H) (σ : ℕ → ℕ → G) :
    ∀ l, f (walkVal σ l) = walkVal (fun a b => f (σ a b)) l
  | [] => map_one _
  | [_] => map_one _
  | _ :: x :: r => by simp [walkVal, map_walkVal f σ (x :: r)]

section SubHom

variable {R R' : List GenWord}

/-- The homomorphism to a group with more relators. -/
def subHom (h : R' ⊆ R) : wordGroup R' →* wordGroup R :=
  PresentedGroup.toGroup (f := PresentedGroup.of) fun r hr => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hr
    rw [show FreeGroup.lift PresentedGroup.of = PresentedGroup.mk (relatorSet R) from
      FreeGroup.ext_hom _ _ fun k => FreeGroup.lift_apply_of]
    exact PresentedGroup.one_of_mem (List.mem_map.2 ⟨w, h hw, rfl⟩)

@[simp]
theorem subHom_of (h : R' ⊆ R) (k : ℕ) : subHom h (PresentedGroup.of k) = PresentedGroup.of k :=
  PresentedGroup.toGroup.of _

/-- The homomorphism to a group with more relators keeps walks. -/
theorem subHom_walkVal {c' : ℕ × List (List ℕ)} (h : faceWords c' ⊆ faceWords c) (l : List ℕ) :
    subHom h (walkVal (stepVal c') l) = walkVal (stepVal c) l := by
  rw [map_walkVal]
  exact congrArg (walkVal · l) (funext fun a => funext fun b => subHom_of h _)

end SubHom

/-- The value of a pair closed up along given values from a base, for the labels of `S`. -/
noncomputable def treeVal (c : ℕ × List (List ℕ)) (π : ℕ → wordGroup (faceWords c)) (S : Set ℕ)
    (k : ℕ) :
    wordGroup (faceWords c) :=
  open scoped Classical in
  if SameMember c k.unpair.1 k.unpair.2 ∧ k.unpair.1 ∈ S then
    π k.unpair.1 * PresentedGroup.of k * (π k.unpair.2)⁻¹ else 1

variable {S : Set ℕ}

/-- The substitution of the closed-up pairs, for a set of labels closed under common members. -/
noncomputable def treeHom (π : ℕ → wordGroup (faceWords c))
    (hS : ∀ x y, SameMember c x y → x ∈ S → y ∈ S) :
    wordGroup (faceWords c) →* wordGroup (faceWords c) :=
  PresentedGroup.toGroup (f := treeVal c π S) fun r hr => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hr
    obtain ⟨m, hm, a, ha, b, hb, e, he, ⟨h1, h2, h3⟩, rfl⟩ := mem_faceWords.1 hw
    rw [show FreeGroup.mk (faceWord a b e) = FreeGroup.of (Nat.pair a b) *
      FreeGroup.of (Nat.pair b e) * (FreeGroup.of (Nat.pair a e))⁻¹ from rfl]
    have hab : SameMember c a b := ⟨h1, h2, m, hm, ha, hb⟩
    have hbe : SameMember c b e := ⟨h2, h3, m, hm, hb, he⟩
    have hae : SameMember c a e := ⟨h1, h3, m, hm, ha, he⟩
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, treeVal]
    by_cases haS : a ∈ S
    · rw [if_pos (by simp [hab, haS]), if_pos (by simp [hbe, hS a b hab haS]),
        if_pos (by simp [hae, haS]), mul_inv_eq_one]
      simp only [Nat.unpair_pair]
      change π a * stepVal c a b * (π b)⁻¹ * (π b * stepVal c b e * (π e)⁻¹) =
        π a * stepVal c a e * (π e)⁻¹
      rw [← stepVal_mul hm ha hb he h1 h2 h3]
      group
    · rw [if_neg (by simp [haS]), if_neg (by simp [mt (hS b a hab.symm) haS]),
        if_neg (by simp [haS]), inv_one, mul_one, mul_one]

/-- The substitution closes up every walk in the set. -/
theorem treeHom_walkVal (π : ℕ → wordGroup (faceWords c))
    (hS : ∀ x y, SameMember c x y → x ∈ S → y ∈ S) (h : isWalk c a b l) (ha : a ∈ S) :
    treeHom π hS (walkVal (stepVal c) l) = π a * walkVal (stepVal c) l * (π b)⁻¹ := by
  induction h using walk_induction with
  | base hb => simp [walkVal]
  | step a x r hw hax hr ih =>
    simp only [walkVal, map_mul, ih (hS a x hax ha)]
    rw [treeHom, stepVal, PresentedGroup.toGroup.of, treeVal, if_pos (by simp [hax, ha]),
      Nat.unpair_pair]
    group

section Primrec

open Primrec

/-- The test for a common member is primitive recursive. -/
theorem primrecPred_sameMember {α : Type*} [Primcodable α] {d : α → ℕ × List (List ℕ)}
    {f g : α → ℕ} (hd : Primrec d) (hf : Primrec f) (hg : Primrec g) :
    PrimrecPred fun x => SameMember (d x) (f x) (g x) := by
  have hmem : PrimrecRel fun (v : ℕ) (m : List ℕ) => v ∈ m :=
    ((PrimrecRel.exists_mem_list Primrec.eq).comp snd fst).of_eq fun p => by simp
  have hrel : PrimrecRel fun (m : List ℕ) (p : ℕ × ℕ) => p.1 ∈ m ∧ p.2 ∈ m :=
    (hmem.comp (fst.comp snd) fst).and (hmem.comp (snd.comp snd) fst)
  exact (Primrec.nat_le.comp hf (fst.comp hd)).and ((Primrec.nat_le.comp hg (fst.comp hd)).and
    ((PrimrecRel.exists_mem_list hrel).comp (snd.comp hd) (hf.pair hg)))

/-- The word of a walk is primitive recursive. -/
theorem primrec_walkWord : Primrec walkWord := by
  have hz : Primrec fun l : List ℕ => l.zip l.tail := by
    refine (list_map (list_range.comp (list_length.comp list_tail))
      ((((list_getD 0).comp fst snd).pair ((list_getD 0).comp (list_tail.comp fst) snd)).to₂)).of_eq
        fun l => List.ext_getElem ?_ fun i h1 h2 => ?_
    · simp
    · simp only [List.length_map, List.length_range, List.length_tail] at h1
      simp [List.getD_eq_getElem?_getD, show i < l.length by omega, show i + 1 < l.length by omega]
  exact list_map hz ((Primrec.pair (Primrec₂.natPair.comp (fst.comp snd) (snd.comp snd))
    (const true)).to₂)

/-- The relators are primitive recursive. -/
theorem primrec_faceWords : Primrec faceWords := by
  have hw : Primrec fun p : (((ℕ × List (List ℕ)) × List ℕ) × ℕ) × ℕ × ℕ =>
      faceWord p.1.2 p.2.1 p.2.2 := by
    have ha := snd.comp (fst (α := ((ℕ × List (List ℕ)) × List ℕ) × ℕ) (β := ℕ × ℕ))
    have hb := fst.comp (snd (α := ((ℕ × List (List ℕ)) × List ℕ) × ℕ) (β := ℕ × ℕ))
    have he := snd.comp (snd (α := ((ℕ × List (List ℕ)) × List ℕ) × ℕ) (β := ℕ × ℕ))
    exact list_cons.comp ((Primrec₂.natPair.comp ha hb).pair (const true)) (list_cons.comp
      ((Primrec₂.natPair.comp hb he).pair (const true)) (list_cons.comp
      ((Primrec₂.natPair.comp ha he).pair (const false)) (const [])))
  have hle : Primrec fun p : (((ℕ × List (List ℕ)) × List ℕ) × ℕ) × ℕ × ℕ =>
      decide (p.1.2 ≤ p.1.1.1.1) && decide (p.2.1 ≤ p.1.1.1.1) && decide (p.2.2 ≤ p.1.1.1.1) := by
    have hn := fst.comp (fst.comp (fst.comp (fst (α := ((ℕ × List (List ℕ)) × List ℕ) × ℕ)
      (β := ℕ × ℕ))))
    exact Primrec.and.comp (Primrec.and.comp (Primrec.nat_le.comp (snd.comp fst) hn).decide
      (Primrec.nat_le.comp (fst.comp snd) hn).decide)
      (Primrec.nat_le.comp (snd.comp snd) hn).decide
  have hp : Primrec fun q : ((((ℕ × List (List ℕ)) × List ℕ) × ℕ) × ℕ) × ℕ =>
      (q.1.1, q.1.2, q.2) :=
    (fst.comp fst).pair ((snd.comp fst).pair snd)
  exact list_flatMap snd (list_flatMap snd (list_flatMap (snd.comp fst) (list_flatMap
    (snd.comp (fst.comp fst)) (Primrec.cond (hle.comp hp) (list_cons.comp (hw.comp hp) (const []))
      (const [])).to₂).to₂).to₂).to₂

/-- The test for walks is primitive recursive. -/
theorem primrec_isWalk : Primrec fun p : (ℕ × List (List ℕ)) × (ℕ × ℕ) × List ℕ =>
    isWalk p.1 p.2.1.1 p.2.1.2 p.2.2 := by
  have hc : Primrec fun p : (ℕ × List (List ℕ)) × (ℕ × ℕ) × List ℕ => p.1 := fst
  have hl : Primrec fun p : (ℕ × List (List ℕ)) × (ℕ × ℕ) × List ℕ => p.2.2 := snd.comp snd
  have hpairs : Primrec fun p : (ℕ × List (List ℕ)) × (ℕ × ℕ) × List ℕ =>
      (walkWord p.2.2).map fun q => q.1.unpair :=
    list_map (primrec_walkWord.comp hl) ((Primrec.unpair.comp (fst.comp snd)).to₂)
  refine (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.eq.comp (list_head?.comp hl) (option_some.comp (fst.comp (fst.comp snd)))).decide
    (Primrec.eq.comp (list_head?.comp (list_reverse.comp hl))
      (option_some.comp (snd.comp (fst.comp snd)))).decide)
    (primrecPred_sameMember hc (fst.comp (fst.comp snd)) (fst.comp (fst.comp snd))).decide)
    (NormalSurfaces.Conjugacy.primrec_all_list hpairs
      (primrecPred_sameMember (fst.comp fst) (fst.comp snd) (snd.comp snd)).decide.to₂)).of_eq
    fun p => ?_
  simp [isWalk, walkWord, Function.comp_def]

end Primrec

end LowDimensionalTopology.ListedGroup
