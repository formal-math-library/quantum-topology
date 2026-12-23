/-
Chords and the element `R` at the caps of a gluing.
-/
import Canon.Lemmas.RingTheory.GradedCompletionExpMul
import Canon.Lemmas.StrandChord.BraidRep
import Canon.Lemmas.StrandChord.ChordSum
import Canon.Lemmas.StrandChord.GlueCap
import Canon.Lemmas.StrandChord.GlueSupport

/-!
# Chords and the element `R` at the caps of a gluing

At a cap of a gluing, where a strand going up is followed by a strand going down, a chord between
the two strands that lies above everything else has neighbouring end points on the glued strand.
Moving the end point on the strand going down over the cap gives the chord with both end points
on the strand going up, with the opposite sign (`ChordAlgebra.glue_of_chord_mul_of_isCap`).

The chord with both end points on one strand is central, so this rule passes to the
exponentials: under a gluing, the element `R = exp(u / 2)` between the two strands of a cap, as
an upper factor, may be replaced by the inverse of the element `R` of the strand going up
(`CompletedChordAlgebra.glue_rMatrix_mul_of_isCap`,
`CompletedChordAlgebra.glue_rMatrix_inv_mul_of_isCap`).  The element `R` of one strand that is not
turned is glued to the element `R` of the glued strand
(`CompletedChordAlgebra.glue_rMatrix_self`), and when the strand going up of a cap is the first
piece of its glued strand, the element `R` of the cap comes out of the gluing
(`CompletedChordAlgebra.glue_rMatrix_mul_of_isCap_of_first`,
`CompletedChordAlgebra.glue_rMatrix_inv_mul_of_isCap_of_first`).
-/

namespace StrandChord

open Diagram

namespace ChordAlgebra

variable (R : Type*) [CommRing R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- At a cap, a chord between the two strands of the cap, above everything else, is glued to
minus the chord with both end points on the strand going up. -/
theorem glue_of_chord_mul_of_isCap {p : ι → κ × ℕ} (hp : Function.Injective p) {r : ι → Bool}
    {u y : ι} (hc : IsCap p r u y) (E : Diagram ι) :
    glue R p r (of R ι (chord u y * E)) = -glue R p r (of R ι (chord u u * E)) := by
  have huy : u ≠ y := by
    rintro rfl
    exact absurd hc.snd_lt (lt_irrefl _)
  have hS : Raw.IsValid ({s((u, 0), (u, 1))} : Finset (Sym2 (ι × ℕ))) :=
    Raw.isValid_singleton (by simp)
  have e : ({s((u, 0), (u, 1))} : Finset (Sym2 (ι × ℕ))).image
      (Sym2.map (Equiv.swap ((u, 1) : ι × ℕ) (y, 1))) = {s((u, 0), (y, 1))} := by
    rw [Finset.image_singleton, Sym2.map_mk, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
  have hS' : Raw.IsValid (({s((u, 0), (u, 1))} : Finset (Sym2 (ι × ℕ))).image
      (Sym2.map (Equiv.swap ((u, 1) : ι × ℕ) (y, 1)))) := by
    rw [e]
    exact Raw.isValid_singleton (by simp)
  have key := glue_of_image_swap_mul_of_isCap R hp hc (h₀ := 1) hS hS'
    (by rw [Raw.points_singleton]; simp)
    (by rw [Raw.points_singleton]; simp [huy.symm])
    (by
      intro z hz _
      rw [Raw.points_singleton, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp) E
  rw [e] at key
  exact key

/-- At a cap, a chord between the two strands of the cap, as an upper factor, is glued to minus
the chord with both end points on the strand going up. -/
theorem glue_chord_mul_of_isCap {p : ι → κ × ℕ} (hp : Function.Injective p) {r : ι → Bool}
    {u y : ι} (hc : IsCap p r u y) (x : ChordAlgebra R ι) :
    glue R p r (of R ι (chord u y) * x) = -glue R p r (of R ι (chord u u) * x) := by
  have hx : x ∈ Submodule.span R (Set.range (of R ι)) := by
    rw [span_range_of]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨E, rfl⟩ := hx
    rw [← map_mul, ← map_mul]
    exact glue_of_chord_mul_of_isCap R hp hc E
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add, mul_add, map_add, map_add, ha, hb, neg_add]
  | smul c a _ ha => rw [mul_smul_comm, mul_smul_comm, map_smul, map_smul, ha, smul_neg]

end ChordAlgebra

namespace CompletedChordAlgebra

variable (R : Type*) [CommRing R] [Algebra ℚ R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- A product with half a chord as upper factor has no term of degree `0`. -/
theorem component_zero_halfChord_mul (i j : ι) (Y : CompletedChordAlgebra R ι) :
    GradedCompletion.component (ChordAlgebra.degreePart R ι) 0 (halfChord R i j * Y) = 0 := by
  rw [GradedCompletion.component_zero_mul, component_zero_halfChord, zero_mul]

/-- The terms of a product with half a chord as upper factor. -/
theorem component_succ_halfChord_mul (i j : ι) (Y : CompletedChordAlgebra R ι) (d : ℕ) :
    GradedCompletion.component (ChordAlgebra.degreePart R ι) (d + 1) (halfChord R i j * Y) =
      algebraMap ℚ R 2⁻¹ • (ChordAlgebra.of R ι (chord i j) *
        GradedCompletion.component (ChordAlgebra.degreePart R ι) d Y) := by
  rw [GradedCompletion.component_mul, Finset.sum_eq_single (1, d)]
  · rw [component_halfChord, if_pos rfl, smul_mul_assoc]
  · intro q hq hne
    rw [component_halfChord, if_neg, zero_mul]
    intro h1
    rw [Finset.mem_antidiagonal] at hq
    exact hne (Prod.ext h1 (by simp only; omega))
  · intro h
    exact absurd (Finset.mem_antidiagonal.mpr (Nat.add_comm 1 d)) h

/-- At a cap, half a chord between the two strands of the cap, as an upper factor, is glued to
minus half the chord with both end points on the strand going up. -/
theorem glue_halfChord_mul_of_isCap {p : ι → κ × ℕ} (hp : Function.Injective p) {r : ι → Bool}
    {u y : ι} (hc : IsCap p r u y) (Y : CompletedChordAlgebra R ι) :
    glue R p r (halfChord R u y * Y) = -glue R p r (halfChord R u u * Y) := by
  apply GradedCompletion.ext
  intro d
  rw [map_neg, component_glue, component_glue]
  cases d with
  | zero => rw [component_zero_halfChord_mul, component_zero_halfChord_mul, map_zero, neg_zero]
  | succ d =>
    rw [component_succ_halfChord_mul, component_succ_halfChord_mul, map_smul, map_smul,
      ChordAlgebra.glue_chord_mul_of_isCap R hp hc, smul_neg]

/-- At a cap, the element `R` between the two strands of the cap, as an upper factor, is glued
as the inverse of the element `R` of the strand going up. -/
theorem glue_rMatrix_mul_of_isCap [Fintype ι] {p : ι → κ × ℕ} (hp : Function.Injective p)
    {r : ι → Bool} {u y : ι} (hc : IsCap p r u y) (Y : CompletedChordAlgebra R ι) :
    glue R p r ((rMatrix R u y).val * Y) = glue R p r (((rMatrix R u u)⁻¹).val * Y) := by
  refine GradedCompletion.mapL_exp_mul_congr _ _ (component_zero_halfChord R u y) ?_ ?_ ?_ Y
  · rw [map_neg, component_zero_halfChord, neg_zero]
  · exact ((commute_halfChord_self R u (halfChord R u y)).neg_left).symm
  · intro (Y : CompletedChordAlgebra R ι)
    have e : -halfChord R u u * Y = -(halfChord R u u * Y) := neg_mul (halfChord R u u) Y
    rw [e, map_neg]
    exact glue_halfChord_mul_of_isCap R hp hc Y

/-- At a cap, the inverse of the element `R` between the two strands of the cap, as an upper
factor, is glued as the element `R` of the strand going up. -/
theorem glue_rMatrix_inv_mul_of_isCap [Fintype ι] {p : ι → κ × ℕ} (hp : Function.Injective p)
    {r : ι → Bool} {u y : ι} (hc : IsCap p r u y) (Y : CompletedChordAlgebra R ι) :
    glue R p r (((rMatrix R u y)⁻¹).val * Y) = glue R p r ((rMatrix R u u).val * Y) := by
  refine GradedCompletion.mapL_exp_mul_congr _ _ ?_ (component_zero_halfChord R u u) ?_ ?_ Y
  · rw [map_neg, component_zero_halfChord, neg_zero]
  · exact ((commute_halfChord_self R u (halfChord R u y)).symm.neg_left)
  · intro (Y : CompletedChordAlgebra R ι)
    have e : -halfChord R u y * Y = -(halfChord R u y * Y) := neg_mul (halfChord R u y) Y
    rw [e, map_neg, neg_eq_iff_eq_neg]
    exact glue_halfChord_mul_of_isCap R hp hc Y

/-- A cabling map along which the strand `i` has a single copy `a` sends `R_ii` to `R_aa`. -/
theorem pullU_rMatrix_self_of_filter [Fintype κ] (f : κ → Option ι) {i : ι} {a : κ}
    (ha : Finset.univ.filter (fun c => f c = some i) = {a}) :
    pullU R f (rMatrix R i i) = rMatrix R a a := by
  apply Units.ext
  show pull R f (rMatrix R i i).val = (rMatrix R a a).val
  rw [pull_rMatrix, pull_halfChord, ha, Finset.sum_singleton, Finset.sum_singleton]
  rfl

/-- A cabling map along which one of the strands `i` and `j` has no copy sends `R_ij` to `1`. -/
theorem pullU_rMatrix_eq_one [Fintype κ] (f : κ → Option ι) {i j : ι}
    (h : (∀ c, f c ≠ some i) ∨ ∀ c, f c ≠ some j) : pullU R f (rMatrix R i j) = 1 := by
  apply Units.ext
  show pull R f (rMatrix R i j).val = 1
  rw [pull_rMatrix, pull_halfChord]
  have e : ∑ a ∈ Finset.univ.filter (fun a => f a = some i),
      ∑ b ∈ Finset.univ.filter (fun b => f b = some j), halfChord R a b = 0 := by
    refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
    rcases h with h | h
    · exact absurd (Finset.mem_filter.mp ha).2 (h a)
    · exact absurd (Finset.mem_filter.mp hb).2 (h b)
  rw [e, GradedCompletion.exp_zero]

omit [Algebra ℚ R] in
/-- An element on one strand, placed on a strand that is not turned, is glued to the same element
placed on the glued strand. -/
theorem glue_pull_single [Fintype ι] [Fintype κ] {p : ι → κ × ℕ} (hp : Function.Injective p)
    {r : ι → Bool} {s : ι} (hs : r s = false) (x : CompletedChordAlgebra R (Fin 1)) :
    glue R p r (pull R (fun a => if a = s then some 0 else none) x) =
      pull R (fun k => if k = (p s).1 then some 0 else none) x := by
  have key := pull_glue R (p := fun s₀ : Fin 1 => (s₀, (p s).2)) (r := fun _ => false)
    (p' := p) (r' := r) (f := fun a => if a = s then some 0 else none)
    (g := fun k => if k = (p s).1 then some 0 else none)
    (fun a b hab => (Prod.mk.inj hab).1) hp
    (fun a s₀ ha => by
      by_cases has : a = s
      · subst has
        refine ⟨?_, rfl, hs⟩
        rw [if_pos rfl]
        exact congrArg some (Subsingleton.elim _ _)
      · rw [if_neg has] at ha
        exact absurd ha (by simp))
    (fun s₀ k hk => by
      by_cases hks : k = (p s).1
      · exact ⟨s, by rw [if_pos rfl]; exact congrArg some (Subsingleton.elim _ _), hks.symm⟩
      · rw [if_neg hks] at hk
        exact absurd hk (by simp)) x
  rw [← key, glue_self R (fun _ => (p s).2) x]

/-- The element `R` of a strand that is not turned is glued to the element `R` of its glued
strand. -/
theorem glue_rMatrix_self [Fintype ι] [Fintype κ] {p : ι → κ × ℕ} (hp : Function.Injective p)
    {r : ι → Bool} {s : ι} (hs : r s = false) :
    glue R p r (rMatrix R s s).val = (rMatrix R (p s).1 (p s).1).val := by
  have e1 := pullU_rMatrix_self_of_filter R (fun a : ι => if a = s then some (0 : Fin 1) else none)
    (i := 0) (a := s) (by ext a; by_cases h : a = s <;> simp [h])
  have e2 := pullU_rMatrix_self_of_filter R
    (fun k : κ => if k = (p s).1 then some (0 : Fin 1) else none)
    (i := 0) (a := (p s).1) (by ext a; by_cases h : a = (p s).1 <;> simp [h])
  rw [← e1, ← e2]
  exact glue_pull_single R hp hs _

/-- The inverse of the element `R` of a strand that is not turned is glued to the inverse of the
element `R` of its glued strand. -/
theorem glue_rMatrix_self_inv [Fintype ι] [Fintype κ] {p : ι → κ × ℕ}
    (hp : Function.Injective p) {r : ι → Bool} {s : ι} (hs : r s = false) :
    glue R p r ((rMatrix R s s)⁻¹).val = ((rMatrix R (p s).1 (p s).1)⁻¹).val := by
  have e1 := pullU_rMatrix_self_of_filter R (fun a : ι => if a = s then some (0 : Fin 1) else none)
    (i := 0) (a := s) (by ext a; by_cases h : a = s <;> simp [h])
  have e2 := pullU_rMatrix_self_of_filter R
    (fun k : κ => if k = (p s).1 then some (0 : Fin 1) else none)
    (i := 0) (a := (p s).1) (by ext a; by_cases h : a = (p s).1 <;> simp [h])
  rw [← e1, ← e2, ← map_inv, ← map_inv]
  exact glue_pull_single R hp hs _

/-- The element `R` of a strand is supported on this strand. -/
theorem supportedOn_rMatrix_self [Fintype ι] (s : ι) : SupportedOn R {s} (rMatrix R s s).val := by
  have e1 := pullU_rMatrix_self_of_filter R (fun a : ι => if a = s then some (0 : Fin 1) else none)
    (i := 0) (a := s) (by ext a; by_cases h : a = s <;> simp [h])
  rw [← e1]
  refine SupportedOn.mono ?_ (supportedOn_pull _ _)
  intro a ha
  by_cases h : a = s
  · exact h
  · exact absurd (if_neg h) ha

/-- The inverse of the element `R` of a strand is supported on this strand. -/
theorem supportedOn_rMatrix_self_inv [Fintype ι] (s : ι) :
    SupportedOn R {s} ((rMatrix R s s)⁻¹).val := by
  have e1 := pullU_rMatrix_self_of_filter R (fun a : ι => if a = s then some (0 : Fin 1) else none)
    (i := 0) (a := s) (by ext a; by_cases h : a = s <;> simp [h])
  rw [← e1, ← map_inv]
  refine SupportedOn.mono ?_ (supportedOn_pull _ _)
  intro a ha
  by_cases h : a = s
  · exact h
  · exact absurd (if_neg h) ha

/-- The element `R` of a strand is central. -/
theorem commute_rMatrix_self [Fintype ι] (s : ι) (Y : CompletedChordAlgebra R ι) :
    Commute (rMatrix R s s).val Y :=
  GradedCompletion.commute_exp_left (component_zero_halfChord R s s)
    (commute_halfChord_self R s Y)

/-- The inverse of the element `R` of a strand is central. -/
theorem commute_rMatrix_self_inv [Fintype ι] (s : ι) (Y : CompletedChordAlgebra R ι) :
    Commute ((rMatrix R s s)⁻¹).val Y :=
  GradedCompletion.commute_exp_left (by rw [map_neg, component_zero_halfChord, neg_zero])
    (commute_halfChord_self R s Y).neg_left

/-- At a cap whose strand going up is the first piece of its glued strand, the inverse of the
element `R` between the two strands of the cap, as an upper factor, comes out of the gluing as
the element `R` of the glued strand. -/
theorem glue_rMatrix_inv_mul_of_isCap_of_first [Fintype ι] [Fintype κ] {p : ι → κ × ℕ}
    (hp : Function.Injective p) {r : ι → Bool} {u y : ι} (hc : IsCap p r u y)
    (hu : ∀ a, a ≠ u → (p a).1 = (p u).1 → (p u).2 < (p a).2) (Y : CompletedChordAlgebra R ι) :
    glue R p r (((rMatrix R u y)⁻¹).val * Y) =
      (rMatrix R (p u).1 (p u).1).val * glue R p r Y := by
  have hS : ∀ b ∈ ({u} : Set ι), r b = false ∧
      ∀ a, a ≠ b → (p a).1 = (p b).1 → (p b).2 < (p a).2 := by
    intro b hb
    rw [Set.mem_singleton_iff] at hb
    subst hb
    exact ⟨hc.up, hu⟩
  rw [glue_rMatrix_inv_mul_of_isCap R hp hc, (commute_rMatrix_self R u Y).eq,
    glue_mul_of_first hp hS Y (supportedOn_rMatrix_self R u), glue_rMatrix_self R hp hc.up]
  exact ((commute_rMatrix_self R (p u).1 _).eq).symm

/-- At a cap whose strand going up is the first piece of its glued strand, the element `R`
between the two strands of the cap, as an upper factor, comes out of the gluing as the inverse of
the element `R` of the glued strand. -/
theorem glue_rMatrix_mul_of_isCap_of_first [Fintype ι] [Fintype κ] {p : ι → κ × ℕ}
    (hp : Function.Injective p) {r : ι → Bool} {u y : ι} (hc : IsCap p r u y)
    (hu : ∀ a, a ≠ u → (p a).1 = (p u).1 → (p u).2 < (p a).2) (Y : CompletedChordAlgebra R ι) :
    glue R p r ((rMatrix R u y).val * Y) =
      ((rMatrix R (p u).1 (p u).1)⁻¹).val * glue R p r Y := by
  have hS : ∀ b ∈ ({u} : Set ι), r b = false ∧
      ∀ a, a ≠ b → (p a).1 = (p b).1 → (p b).2 < (p a).2 := by
    intro b hb
    rw [Set.mem_singleton_iff] at hb
    subst hb
    exact ⟨hc.up, hu⟩
  rw [glue_rMatrix_mul_of_isCap R hp hc, (commute_rMatrix_self_inv R u Y).eq,
    glue_mul_of_first hp hS Y (supportedOn_rMatrix_self_inv R u),
    glue_rMatrix_self_inv R hp hc.up]
  exact ((commute_rMatrix_self_inv R (p u).1 _).eq).symm

end CompletedChordAlgebra

end StrandChord
