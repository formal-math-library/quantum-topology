import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic

/-!
# A cocycle of decorated triangles

Vertices come in classes, each with a scalar, and two classes have a pairing; written additively,
the pairing of two vertices is the sum of the scalars and of the pairing of their classes. For an
alternating biadditive form the cyclic sum over a triangle of the form on consecutive pairings,
corrected at edges inside a class, is unchanged by a change of the scalars, and its alternating
sum over the faces of a tetrahedron is the form on the two cross ratios.

## Main results

* `Canon.TriangleDecoration.sum_faceValue`, `Canon.TriangleDecoration.crossValue_eq_zero`
* `Canon.TriangleDecoration.faceValue_rescale`
-/

namespace Canon

/-- Vertices with a class and a scalar, and a symmetric pairing of classes. -/
structure TriangleDecoration (ι C A : Type*) [AddCommGroup A] where
  /-- The class of a vertex. -/
  cls : ι → C
  /-- The scalar of a vertex. -/
  scalar : ι → A
  /-- The pairing of two classes. -/
  pairing : C → C → A
  pairing_comm : ∀ c d, pairing c d = pairing d c
  pairing_self : ∀ c, pairing c c = 0

namespace TriangleDecoration

variable {ι C A : Type*} [AddCommGroup A] [DecidableEq C] (S : TriangleDecoration ι C A)
  (η : A →+ A →+ ℝ) (hη : ∀ x, η x x = 0)

/-- The pairing of two vertices. -/
def edge (a b : ι) : A := S.scalar a + S.scalar b + S.pairing (S.cls a) (S.cls b)

/-- The correction at an edge inside a class. -/
def correction (a b : ι) : ℝ :=
  if S.cls a = S.cls b then 2 * η (S.scalar a) (S.scalar b) else 0

/-- The value at a triangle. -/
def faceValue (a b c : ι) : ℝ :=
  η (S.edge a b) (S.edge b c) + η (S.edge b c) (S.edge c a) + η (S.edge c a) (S.edge a b) -
    (S.correction η a b + S.correction η b c + S.correction η c a)

/-- The form on the two cross ratios of four classes. -/
def crossValue (a b c d : C) : ℝ :=
  η (S.pairing a c + S.pairing b d - S.pairing a d - S.pairing b c)
    (S.pairing a b + S.pairing c d - S.pairing a d - S.pairing b c)

include hη in
/-- An alternating form changes sign when its arguments are exchanged. -/
theorem form_swap (x y : A) : η x y = -η y x := by
  have h := hη (x + y)
  simp only [map_add, AddMonoidHom.add_apply, hη] at h
  linarith

include hη in
/-- The correction changes sign when the edge is reversed. -/
theorem correction_swap (a b : ι) : S.correction η b a = -S.correction η a b := by
  rw [correction, correction]
  by_cases h : S.cls a = S.cls b
  · rw [if_pos h, if_pos h.symm, form_swap η hη (S.scalar a)]
    ring
  · rw [if_neg h, if_neg (Ne.symm h), neg_zero]

include hη in
/-- The alternating sum over the faces of a tetrahedron. -/
theorem sum_faceValue (a b c d : ι) :
    S.faceValue η b c d - S.faceValue η a c d + S.faceValue η a b d - S.faceValue η a b c =
      -S.crossValue η (S.cls a) (S.cls b) (S.cls c) (S.cls d) := by
  have sw := correction_swap S η hη
  simp only [faceValue, crossValue, edge]
  rw [sw b d, sw a c, sw a d, S.pairing_comm (S.cls d) (S.cls b),
    S.pairing_comm (S.cls c) (S.cls a), S.pairing_comm (S.cls d) (S.cls a)]
  have e := form_swap η hη
  set x := S.scalar a; set y := S.scalar b; set z := S.scalar c; set w := S.scalar d
  set p := S.pairing (S.cls a) (S.cls b); set q := S.pairing (S.cls a) (S.cls c)
  set r := S.pairing (S.cls a) (S.cls d); set s := S.pairing (S.cls b) (S.cls c)
  set t := S.pairing (S.cls b) (S.cls d); set u := S.pairing (S.cls c) (S.cls d)
  simp only [map_add, map_sub, AddMonoidHom.add_apply, AddMonoidHom.sub_apply, hη]
  linarith [e x y, e x z, e x w, e y z, e y w, e z w, e x p, e x q, e x r, e x s, e x t, e x u,
    e y p, e y q, e y r, e y s, e y t, e y u, e z p, e z q, e z r, e z s, e z t, e z u,
    e w p, e w q, e w r, e w s, e w t, e w u, e p q, e p r, e p s, e p t, e p u, e q r, e q s,
    e q t, e q u, e r s, e r t, e r u, e s t, e s u, e t u]

omit [DecidableEq C] in
include hη in
/-- The cross value vanishes unless the four classes are distinct. -/
theorem crossValue_eq_zero {a b c d : C} (h : a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d) :
    S.crossValue η a b c d = 0 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [crossValue, S.pairing_self]
  · simp [crossValue, S.pairing_self, S.pairing_comm b a]
  · rw [crossValue, S.pairing_comm c a, S.pairing_comm b a, S.pairing_self]
    convert hη _ using 3
    abel
  · rw [crossValue, S.pairing_self]
    convert hη _ using 3
  · simp [crossValue, S.pairing_self, S.pairing_comm c b]
  · simp [crossValue, S.pairing_self]

variable {ι' C' : Type*} [DecidableEq C'] {S} {S' : TriangleDecoration ι' C' A}

include hη in
/-- Vertices with the same pattern of classes, scalars shifted by a function of the class and the
pairings shifted back have the same value. -/
theorem faceValue_rescale {f : C → C'} (hf : Function.Injective f) (k : C → A) {g : ι → ι'}
    (hcls : ∀ i, S'.cls (g i) = f (S.cls i))
    (hscalar : ∀ i, S'.scalar (g i) = k (S.cls i) + S.scalar i) (a b c : ι)
    (hD : ∀ i ∈ [a, b, c], ∀ j ∈ [a, b, c], S.cls i ≠ S.cls j →
      S'.pairing (f (S.cls i)) (f (S.cls j)) =
        S.pairing (S.cls i) (S.cls j) - k (S.cls i) - k (S.cls j)) :
    S'.faceValue η (g a) (g b) (g c) = S.faceValue η a b c := by
  have e := form_swap η hη
  have hab := hD a (by simp) b (by simp)
  have hbc := hD b (by simp) c (by simp)
  have hca := hD c (by simp) a (by simp)
  simp only [faceValue, edge, correction, hcls, hscalar, hf.eq_iff]
  set x := S.scalar a; set y := S.scalar b; set z := S.scalar c
  set u := S.cls a; set v := S.cls b; set w := S.cls c
  have same : ∀ {i j : C}, i = j →
      k i = k j ∧ S.pairing i j = 0 ∧ S'.pairing (f i) (f j) = 0 := fun h =>
    ⟨congrArg k h, by rw [h, S.pairing_self], by rw [h, S'.pairing_self]⟩
  have hR : ∀ {i j : C}, i = j → ∀ l, S.pairing l i = S.pairing j l := fun h l => by
    rw [h, S.pairing_comm]
  by_cases h₁ : u = v <;> by_cases h₂ : v = w <;> by_cases h₃ : w = u
  all_goals first
    | exact absurd (h₁.trans h₂).symm h₃
    | exact absurd (h₂.trans h₃).symm h₁
    | exact absurd (h₃.trans h₁).symm h₂
    | skip
  all_goals first
    | rw [if_pos h₁, if_pos h₁, (same h₁).2.1, (same h₁).2.2]
    | rw [if_neg h₁, if_neg h₁, hab h₁]
  all_goals first
    | rw [if_pos h₂, if_pos h₂, (same h₂).2.1, (same h₂).2.2]
    | rw [if_neg h₂, if_neg h₂, hbc h₂]
  all_goals first
    | rw [if_pos h₃, if_pos h₃, (same h₃).2.1, (same h₃).2.2]
    | rw [if_neg h₃, if_neg h₃, hca h₃]
  all_goals (try rw [(same h₁).1]); (try rw [(same h₂).1]); (try rw [(same h₃).1])
  all_goals (try rw [hR h₁ w]); (try rw [hR h₂ u]); (try rw [hR h₃ v])
  all_goals simp only [map_add, map_sub, map_zero, AddMonoidHom.add_apply, AddMonoidHom.sub_apply,
    AddMonoidHom.zero_apply, hη]
  all_goals
    linarith [e x y, e x z, e x (k u), e x (k v), e x (k w), e x (S.pairing u v),
      e x (S.pairing v w), e x (S.pairing w u), e y z, e y (k u), e y (k v), e y (k w),
      e y (S.pairing u v), e y (S.pairing v w), e y (S.pairing w u), e z (k u), e z (k v),
      e z (k w), e z (S.pairing u v), e z (S.pairing v w), e z (S.pairing w u), e (k u) (k v),
      e (k u) (k w), e (k u) (S.pairing u v), e (k u) (S.pairing v w), e (k u) (S.pairing w u),
      e (k v) (k w), e (k v) (S.pairing u v), e (k v) (S.pairing v w), e (k v) (S.pairing w u),
      e (k w) (S.pairing u v), e (k w) (S.pairing v w), e (k w) (S.pairing w u),
      e (S.pairing u v) (S.pairing v w), e (S.pairing u v) (S.pairing w u),
      e (S.pairing v w) (S.pairing w u)]

end TriangleDecoration

end Canon
