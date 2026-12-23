/-
The standard diagram of a list of handles, and free systems of values.
-/
import Canon.Lemmas.StableMappingClass.Generation.Nondegenerate
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# The standard diagram and free systems of values

The standard word of pairs `(a, b)` of generators is the product of the words `a b a⁻¹ b⁻¹`.  It
reduces to these pairs.  Values of chords are free when every assignment into the Heisenberg
group modulo two extends to a homomorphism; free values whose word is the standard one make a
diagram non-degenerate.

## Main definitions

* `StableMappingClass.Generation.blocks`: the standard word.
* `StableMappingClass.Generation.IsFree`: free values.

## Main results

* `StableMappingClass.Generation.nondegenerate_of_isFree`
-/

open FreeGroup

namespace StableMappingClass.Generation

variable {α ι G : Type*}

/-- The standard word of pairs of generators. -/
def blocks (hs : List (α × α)) : List (α × Bool) :=
  hs.flatMap fun p => [(p.1, true), (p.2, true), (p.1, false), (p.2, false)]

/-- The generators of pairs. -/
def blockNames (hs : List (α × α)) : List α := hs.flatMap fun p => [p.1, p.2]

/-- The standard word of a first pair and the others. -/
theorem blocks_cons (p : α × α) (hs : List (α × α)) :
    blocks (p :: hs) =
      (p.1, true) :: (p.2, true) :: (p.1, false) :: (p.2, false) :: blocks hs := rfl

/-- The generators of a first pair and the others. -/
theorem blockNames_cons (p : α × α) (hs : List (α × α)) :
    blockNames (p :: hs) = p.1 :: p.2 :: blockNames hs := rfl

/-- The length of the standard word. -/
theorem length_blocks (hs : List (α × α)) : (blocks hs).length = 4 * hs.length := by
  induction hs with
  | nil => rfl
  | cons p hs ih =>
    rw [blocks_cons]
    simp only [List.length_cons, ih]
    omega

/-- The letters of the standard word. -/
theorem mem_blocks {hs : List (α × α)} {z : α × Bool} : z ∈ blocks hs ↔ z.1 ∈ blockNames hs := by
  rcases z with ⟨a, b⟩
  induction hs with
  | nil => simp [blocks, blockNames]
  | cons p hs ih =>
    rw [blocks_cons, blockNames_cons]
    cases b <;> simp [ih]

/-- The standard word of different generators is quadratic. -/
theorem quadratic_blocks : ∀ {hs : List (α × α)}, (blockNames hs).Nodup → Quadratic (blocks hs)
  | [], _ => ⟨by simp [blocks], by simp [blocks]⟩
  | p :: hs, h => by
    rw [blockNames_cons] at h
    simp only [List.nodup_cons, List.mem_cons, not_or] at h
    obtain ⟨hnd, hclosed⟩ := quadratic_blocks h.2.2
    refine ⟨?_, fun z hz => ?_⟩
    · rw [blocks_cons]
      simp [List.nodup_cons, mem_blocks, h.1.1, Ne.symm h.1.1, h.1.2, h.2.1, hnd]
    · rw [mem_blocks] at hz ⊢
      exact hz

/-- The value of a standard word. -/
theorem wordValue_blocks [Group G] (f : α → G) (hs : List (α × α)) :
    wordValue f (blocks hs) =
      (hs.map fun p => f p.1 * f p.2 * (f p.1)⁻¹ * (f p.2)⁻¹).prod := by
  induction hs with
  | nil => rfl
  | cons p hs ih =>
    rw [blocks_cons]
    simp [ih, letterValue, mul_assoc]

/-- The standard word reduces to its handles. -/
theorem reduces_blocks [Group G] (f : α → G) :
    ∀ hs : List (α × α), Reduces f (blocks hs) (hs.map fun p => (f p.1, f p.2))
  | [] => .nil
  | p :: hs => by
    let e : Cut α := ⟨(p.1, true), (p.2, true), [], [], [], [], blocks hs⟩
    have hh : e.handle f = (f p.1, f p.2) := by simp [e, Cut.handle, letterValue]
    rw [List.map_cons, ← hh]
    exact .cons e (reduces_blocks f hs)

/-- The standard word is reduced. -/
theorem isReduced_blocks [DecidableEq α] : ∀ {hs : List (α × α)}, (blockNames hs).Nodup →
    IsReduced (blocks hs) := by
  intro hs
  induction hs with
  | nil => intro; exact IsReduced.nil
  | cons p hs ih =>
    intro h
    rw [blockNames_cons] at h
    simp only [List.nodup_cons, List.mem_cons, not_or] at h
    rw [blocks_cons]
    simp only [isReduced_cons_cons]
    refine ⟨fun he => absurd he h.1.1, fun he => absurd he (Ne.symm h.1.1),
      fun he => absurd he h.1.1, ?_⟩
    rcases hs with - | ⟨q, hs⟩
    · exact IsReduced.singleton
    · rw [blocks_cons, isReduced_cons_cons]
      refine ⟨fun he => absurd ?_ h.2.1, by rw [← blocks_cons]; exact ih h.2.2⟩
      simp only at he
      simp [blockNames_cons, he]

/-- A functional that is non-zero on a generator of the pairs is seen by the standard word. -/
theorem exists_wordValue_blocks_ne_one : ∀ {hs : List (α × α)}, (blockNames hs).Nodup →
    ∀ φ : α → ZMod 2, (∃ a ∈ blockNames hs, φ a ≠ 0) →
      ∃ f : α → Heisenberg, (∀ a, (f a).a = φ a) ∧ wordValue f (blocks hs) ≠ 1
  | [], _, _, h => by simp [blockNames] at h
  | p :: hs, hnd, φ, hφ => by
    classical
    rw [blockNames_cons] at hnd hφ
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    have hzero : ∀ f : α → Heisenberg, (∀ a ∈ blockNames hs, (f a).b = 0) →
        wordValue f (blocks hs) = 1 := by
      intro f hf
      rw [wordValue_blocks]
      refine List.prod_eq_one fun v hv => ?_
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hv
      have h₁ := hf q.1 (List.mem_flatMap.2 ⟨q, hq, by simp⟩)
      have h₂ := hf q.2 (List.mem_flatMap.2 ⟨q, hq, by simp⟩)
      simp only [Heisenberg.mul_def, Heisenberg.inv_def, Heisenberg.one_def, h₁, h₂]
      ext <;> ring
    by_cases h₁ : φ p.1 = 0
    · by_cases h₂ : φ p.2 = 0
      · obtain ⟨a, ha, haφ⟩ := hφ
        obtain ⟨f, hf, hne⟩ := exists_wordValue_blocks_ne_one hnd.2.2 φ
          ⟨a, by rcases List.mem_cons.1 ha with rfl | ha
                 · exact absurd h₁ haφ
                 rcases List.mem_cons.1 ha with rfl | ha
                 · exact absurd h₂ haφ
                 exact ha, haφ⟩
        refine ⟨f, hf, fun hv => hne ?_⟩
        rw [blocks_cons] at hv
        simp only [wordValue_cons, letterValue, cond_true, cond_false] at hv
        rw [← hv, ← mul_assoc, ← mul_assoc, ← mul_assoc]
        rw [Heisenberg.commute_of_a_eq_zero ((hf p.1).trans h₁) ((hf p.2).trans h₂)]
        group
      · refine ⟨fun a => ⟨φ a, if a = p.1 then 1 else 0, 0⟩, fun a => rfl, ?_⟩
        rw [blocks_cons]
        simp only [wordValue_cons, hzero (fun a => ⟨φ a, if a = p.1 then 1 else 0, 0⟩)
          fun a ha => if_neg fun h : a = p.1 => hnd.1.2 (h ▸ ha)]
        simp only [letterValue, cond_true, cond_false, Heisenberg.mul_def, Heisenberg.inv_def,
          Heisenberg.one_def, h₁, Ne.symm hnd.1.1, if_true, if_false]
        simp [Heisenberg.ext_iff, ZMod.neg_eq_self_mod_two, h₂]
    · refine ⟨fun a => ⟨φ a, if a = p.2 then 1 else 0, 0⟩, fun a => rfl, ?_⟩
      rw [blocks_cons]
      simp only [wordValue_cons, hzero (fun a => ⟨φ a, if a = p.2 then 1 else 0, 0⟩)
        fun a ha => if_neg fun h : a = p.2 => hnd.2.1 (h ▸ ha)]
      simp only [letterValue, cond_true, cond_false, Heisenberg.mul_def, Heisenberg.inv_def,
        Heisenberg.one_def, hnd.1.1, if_true, if_false]
      simp only [ne_eq, Heisenberg.ext_iff]
      revert h₁
      generalize φ p.1 = u
      generalize φ p.2 = v
      decide +revert

/-- Every assignment of the values into the Heisenberg group modulo two comes from a
homomorphism. -/
def IsFree [Group G] (f : ι → G) : Prop :=
  ∀ v : ι → Heisenberg, ∃ ρ : G →* Heisenberg, ∀ i, ρ (f i) = v i

/-- The images of the generators under an automorphism are free. -/
theorem isFree_aut (θ : MulAut (FreeGroup α)) : IsFree fun a => θ (of a) :=
  fun v => ⟨(lift v).comp θ.symm.toMonoidHom, fun i => by
    show lift v (θ.symm (θ (of i))) = v i
    simp⟩

/-- Free values are not trivial. -/
theorem IsFree.letterValue_ne_one [Group G] {f : ι → G} (hf : IsFree f) (x : ι × Bool) :
    letterValue f x ≠ 1 := by
  intro h
  obtain ⟨ρ, hρ⟩ := hf fun _ => ⟨1, 0, 0⟩
  have hx := congrArg ρ h
  rcases x with ⟨i, b⟩
  cases b <;> simp [letterValue, hρ, Heisenberg.inv_def, Heisenberg.one_def,
    ZMod.neg_eq_self_mod_two] at hx

/-- The value of the standard word is the element that it represents. -/
theorem wordValue_of (W : List (α × Bool)) : wordValue of W = mk W := by
  rw [mk_eq_prod_letterVal, wordValue_eq_prod]
  refine congrArg _ (List.map_congr_left fun x _ => ?_)
  rcases x with ⟨a, b⟩
  cases b <;> rfl

/-- A quadratic word of free values with the value of the standard word is non-degenerate. -/
theorem nondegenerate_of_isFree {hs : List (α × α)} (hnd : (blockNames hs).Nodup)
    (hcover : ∀ a, a ∈ blockNames hs) {f : ι → FreeGroup α} {W : List (ι × Bool)}
    (hW : Quadratic W) (hf : IsFree f) (hv : wordValue f W = mk (blocks hs)) :
    Nondegenerate W := by
  classical
  refine ⟨hW, fun φ ⟨z, hz, hzφ⟩ => ?_⟩
  obtain ⟨ρ₁, hρ₁⟩ := hf fun i => ⟨φ i, 0, 0⟩
  have ha : ∃ a, (ρ₁ (of a)).a ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    let A : Heisenberg →* Multiplicative (ZMod 2) :=
      { toFun := fun u => Multiplicative.ofAdd u.a, map_one' := rfl, map_mul' := fun _ _ => rfl }
    have h0 : A.comp ρ₁ = 1 := ext_hom _ _ fun a => by simp [A, hcon a]
    have := DFunLike.congr_fun h0 (f z.1)
    exact hzφ (by simpa [A, hρ₁] using this)
  obtain ⟨a, ha⟩ := ha
  obtain ⟨h, hh, hne⟩ := exists_wordValue_blocks_ne_one hnd (fun a => (ρ₁ (of a)).a)
    ⟨a, hcover a, ha⟩
  refine ⟨fun i => lift h (f i), fun i => ?_, ?_⟩
  · let A : Heisenberg →* Multiplicative (ZMod 2) :=
      { toFun := fun u => Multiplicative.ofAdd u.a, map_one' := rfl, map_mul' := fun _ _ => rfl }
    have h0 : A.comp (lift h) = A.comp ρ₁ := ext_hom _ _ fun a => by simp [A, hh]
    have := DFunLike.congr_fun h0 (f i)
    simpa [A, hρ₁] using this
  · intro h1
    refine hne ?_
    have key : ∀ {κ : Type _} (v : κ → FreeGroup α) (V : List (κ × Bool)),
        lift h (wordValue v V) = wordValue (fun i => lift h (v i)) V := by
      intro κ v V
      induction V with
      | nil => simp
      | cons x V ih =>
        rw [wordValue_cons, _root_.map_mul, ih, wordValue_cons]
        rcases x with ⟨k, b⟩
        cases b <;> simp [letterValue]
    rw [← key, hv, ← wordValue_of] at h1
    have h2 : ∀ V : List (α × Bool), lift h (wordValue of V) = wordValue h V := by
      intro V
      induction V with
      | nil => simp
      | cons x V ih =>
        rw [wordValue_cons, _root_.map_mul, ih, wordValue_cons]
        rcases x with ⟨k, b⟩
        cases b <;> simp [letterValue]
    rwa [h2] at h1

end StableMappingClass.Generation
