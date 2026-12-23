/-
Gluing strands end to end: supports and commutation.
-/
import Canon.Lemmas.StrandChord.GlueCabling
import Canon.Lemmas.StrandChord.GlueSlide

/-!
# Gluing strands: supports and commutation

Further rules for the gluing maps of `Canon.Lemmas.StrandChord.GlueLinear`, in terms of the
supports of `Canon.Lemmas.StrandChord.GlueAlgebra`.

* The elements supported on a set of strands are closed under products, and elements with
  disjoint supports commute.
* `glue_mul_of_supportedOn`: a gluing is multiplicative on two factors when the pieces carrying
  the support of the lower factor lie below those carrying the support of the upper one on the
  glued strands.
* `glue_self`: a gluing that glues nothing is the identity.
-/

namespace StrandChord

namespace ChordAlgebra

open Diagram

variable {R : Type*} [CommRing R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The elements supported on a set of strands are closed under products. -/
theorem mul_mem_supportedOn {S : Set ι} {x y : ChordAlgebra R ι} (hx : x ∈ supportedOn R S)
    (hy : y ∈ supportedOn R S) : x * y ∈ supportedOn R S := by
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨D, hD, rfl⟩ := hx
    obtain ⟨E, hE, rfl⟩ := hy
    rw [← map_mul]
    refine of_mem_supportedOn fun a ha => ?_
    rw [count_mul] at ha
    by_cases h : D.count a = 0
    · exact hE a (by omega)
    · exact hD a h
  | zero_left y hy => rw [zero_mul]; exact zero_mem _
  | zero_right x hx => rw [mul_zero]; exact zero_mem _
  | add_left x y z _ _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
  | add_right x y z _ _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
  | smul_left c x y _ _ h1 => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h1
  | smul_right c x y _ _ h1 => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h1

/-- Elements supported on disjoint sets of strands commute. -/
theorem commute_of_supportedOn_of_disjoint {S S' : Set ι} (h : Disjoint S S')
    {x y : ChordAlgebra R ι} (hx : x ∈ supportedOn R S) (hy : y ∈ supportedOn R S') :
    Commute x y := by
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨D, hD, rfl⟩ := hx
    obtain ⟨E, hE, rfl⟩ := hy
    show of R ι D * of R ι E = of R ι E * of R ι D
    rw [← map_mul, ← map_mul, mul_comm_of_count D E fun i => ?_]
    by_contra hcon
    rw [not_or] at hcon
    exact Set.disjoint_left.mp h (hD i hcon.1) (hE i hcon.2)
  | zero_left y hy => exact Commute.zero_left _
  | zero_right x hx => exact Commute.zero_right _
  | add_left x y z _ _ _ h1 h2 => exact h1.add_left h2
  | add_right x y z _ _ _ h1 h2 => exact h1.add_right h2
  | smul_left c x y _ _ h1 => exact h1.smul_left c
  | smul_right c x y _ _ h1 => exact h1.smul_right c

/-- A gluing is multiplicative on two factors when on every glued strand the pieces that carry
the support of the lower factor lie below those that carry the support of the upper one, a piece
that carries both not being turned. -/
theorem glue_mul_of_supportedOn {p : ι → κ × ℕ} (hp : Function.Injective p) {r : ι → Bool}
    {S S' : Set ι}
    (h : ∀ a ∈ S, ∀ b ∈ S', (p a).1 = (p b).1 → (p b).2 < (p a).2 ∨ (a = b ∧ r a = false))
    {x y : ChordAlgebra R ι} (hx : x ∈ supportedOn R S) (hy : y ∈ supportedOn R S') :
    glue R p r (x * y) = glue R p r x * glue R p r y :=
  glue_mul_of_forall (S := {D | ∀ a, D.count a ≠ 0 → a ∈ S})
    (T := {E | ∀ b, E.count b ≠ 0 → b ∈ S'})
    (fun _ hD _ hE => glue_of_mul_of_of_below hp r fun a b ha hb =>
      h a (hD a ha) b (hE b hb)) hx hy

/-- The gluing of a diagram in which every strand is the only piece of its glued strand and is
not turned has the end points of the diagram, moved to the glued strands. -/
theorem _root_.StrandChord.Diagram.glue_of_injective_fst {p : ι → κ × ℕ}
    (he : Function.Injective fun s => (p s).1) (D : Diagram ι) :
    D.glue p (fun _ => false) =
      ofRaw (D.chords.image (Sym2.map (fun z : ι × ℕ => ((p z.1).1, z.2)))) := by
  have hp : Function.Injective p := fun a b hab => he (congrArg Prod.fst hab)
  conv_lhs => rw [← ofRaw_chords D]
  refine glue_ofRaw D.isValid_chords hp _ (fun _ _ => rfl) ?_ ?_
  · intro x _ y _ hs hlt
    rw [he hs] at hlt
    exact absurd hlt (lt_irrefl _)
  · intro x _ y _ _ hlt
    exact hlt

variable (R)

/-- A gluing in which every strand is the only piece of itself, not turned, is the identity. -/
theorem glue_self (c : ι → ℕ) (x : ChordAlgebra R ι) :
    glue R (fun s : ι => (s, c s)) (fun _ => false) x = x := by
  have he : Function.Injective fun s : ι => ((s, c s) : ι × ℕ).1 := fun _ _ h => h
  have hp : Function.Injective (fun s : ι => ((s, c s) : ι × ℕ)) := fun a b hab =>
    (Prod.mk.inj hab).1
  have key : glue R (fun s : ι => (s, c s)) (fun _ => false) = LinearMap.id := by
    refine LinearMap.ext_on (span_range_of R) ?_
    rintro _ ⟨D, rfl⟩
    rw [glue_of R hp, Diagram.glueSign_eq_one fun _ _ => rfl, one_smul,
      Diagram.glue_of_injective_fst he]
    have e : D.chords.image (Sym2.map (fun z : ι × ℕ => (z.1, z.2))) = D.chords :=
      Raw.image_map_eq_self fun _ _ => rfl
    rw [e, ofRaw_chords]
    rfl
  rw [key]
  rfl

end ChordAlgebra

namespace CompletedChordAlgebra

variable {R : Type*} [CommRing R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The formal sums supported on a set of strands are closed under products. -/
theorem SupportedOn.mul {S : Set ι} {x y : CompletedChordAlgebra R ι} (hx : SupportedOn R S x)
    (hy : SupportedOn R S y) : SupportedOn R S (x * y) := by
  intro d
  rw [GradedCompletion.component_mul]
  exact Submodule.sum_mem _ fun q _ => ChordAlgebra.mul_mem_supportedOn (hx q.1) (hy q.2)

/-- Formal sums supported on disjoint sets of strands commute. -/
theorem commute_of_supportedOn_of_disjoint {S S' : Set ι} (h : Disjoint S S')
    {x y : CompletedChordAlgebra R ι} (hx : SupportedOn R S x) (hy : SupportedOn R S' y) :
    Commute x y :=
  GradedCompletion.commute_of_forall_component fun i k =>
    ChordAlgebra.commute_of_supportedOn_of_disjoint h (hx i) (hy k)

/-- A gluing is multiplicative on two factors when on every glued strand the pieces that carry
the support of the lower factor lie below those that carry the support of the upper one, a piece
that carries both not being turned. -/
theorem glue_mul_of_supportedOn {p : ι → κ × ℕ} (hp : Function.Injective p) {r : ι → Bool}
    {S S' : Set ι}
    (h : ∀ a ∈ S, ∀ b ∈ S', (p a).1 = (p b).1 → (p b).2 < (p a).2 ∨ (a = b ∧ r a = false))
    {x y : CompletedChordAlgebra R ι} (hx : SupportedOn R S x) (hy : SupportedOn R S' y) :
    glue R p r (x * y) = glue R p r x * glue R p r y := by
  apply GradedCompletion.ext
  intro d
  rw [component_glue, GradedCompletion.component_mul, GradedCompletion.component_mul, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [component_glue, component_glue]
  exact ChordAlgebra.glue_mul_of_supportedOn hp h (hx q.1) (hy q.2)

variable (R)

/-- A gluing in which every strand is the only piece of itself, not turned, is the identity, on
the completed algebras. -/
theorem glue_self (c : ι → ℕ) (x : CompletedChordAlgebra R ι) :
    glue R (fun s : ι => (s, c s)) (fun _ => false) x = x := by
  apply GradedCompletion.ext
  intro d
  rw [component_glue, ChordAlgebra.glue_self]

end CompletedChordAlgebra

end StrandChord
