import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternPosition
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Prod.Lex

/-!
# Families of framed points on the surface of a gluing pattern and their order

A family is a tuple of distinct points, each with a non-zero vector. It is ordered by the positions
of its points, first by the real and then by the imaginary part.

## Main definitions

* `Canon.FramedPoints`, `Canon.GluingPattern.PointFamily`: the spaces of families.
* `Canon.GluingPattern.order`: the numbers of the points in increasing order.

## Main results

* `Canon.GluingPattern.order_eq_iff`: the order is the only increasing one.
* `Canon.GluingPattern.eventually_order_eq`: the order is stable while no point is on a cocore and
  no two are above each other.
-/

open Set Topology Filter Complex

noncomputable section

namespace Canon

/-- A point of the plane read in the lexicographic order of the real and the imaginary part. -/
def lexKey (z : ℂ) : ℝ ×ₗ ℝ := toLex (z.re, z.im)

theorem lexKey_injective : Function.Injective lexKey := fun _ _ h =>
  Complex.ext (congrArg (fun p : ℝ ×ₗ ℝ => (ofLex p).1) h)
    (congrArg (fun p : ℝ ×ₗ ℝ => (ofLex p).2) h)

theorem lexKey_lt_lexKey {z w : ℂ} :
    lexKey z < lexKey w ↔ z.re < w.re ∨ z.re = w.re ∧ z.im < w.im :=
  Prod.Lex.lt_iff (x := lexKey z) (y := lexKey w)

/-- The lexicographic order of two points is kept by a common translation. -/
theorem lexKey_add_lt_lexKey_add {z w : ℂ} (v : ℂ) :
    lexKey (z + v) < lexKey (w + v) ↔ lexKey z < lexKey w := by
  simp [lexKey_lt_lexKey]

/-- Families of `r` distinct points of a space, each with a non-zero complex number. -/
abbrev FramedPoints (S : Type*) [TopologicalSpace S] (r : ℕ) :=
  {c : Fin r → S × ℂ // Function.Injective (fun i => (c i).1) ∧ ∀ i, (c i).2 ≠ 0}

namespace GluingPattern

variable {n : ℕ} (P : GluingPattern n)

/-- Families of `r` distinct framed points of the surface, a framing being a non-zero vector. -/
abbrev PointFamily (r : ℕ) : Type :=
  FramedPoints P.Surface r

/-- The topology of families of framed points of the surface, fixed here so that every module
elaborates the same instance term. -/
instance PointFamily.instTopologicalSpace (r : ℕ) : TopologicalSpace (P.PointFamily r) :=
  instTopologicalSpaceSubtype

variable {P} {r : ℕ}

/-- A point of a family. -/
abbrev PointFamily.point (c : P.PointFamily r) (i : Fin r) : P.Surface := (c.1 i).1

/-- The framing of a point of a family. -/
abbrev PointFamily.framing (c : P.PointFamily r) (i : Fin r) : ℂ := (c.1 i).2

theorem PointFamily.continuous_point (i : Fin r) :
    Continuous fun c : P.PointFamily r => c.point i :=
  continuous_fst.comp ((continuous_apply i).comp continuous_subtype_val)

theorem PointFamily.continuous_framing (i : Fin r) :
    Continuous fun c : P.PointFamily r => c.framing i :=
  continuous_snd.comp ((continuous_apply i).comp continuous_subtype_val)

variable (P)

/-- The place of a point of a family in the lexicographic order of positions. -/
def key (c : P.PointFamily r) (i : Fin r) : ℝ ×ₗ ℝ := lexKey (P.position (c.point i))

theorem injective_key (c : P.PointFamily r) : Function.Injective (P.key c) := fun _ _ h =>
  c.2.1 (P.injective_position (lexKey_injective h))

/-- The `k`-th point in the lexicographic order of positions, ascending. -/
def order (c : P.PointFamily r) : Equiv.Perm (Fin r) := Tuple.sort (P.key c)

theorem strictMono_key_order (c : P.PointFamily r) : StrictMono (P.key c ∘ P.order c) :=
  (Tuple.monotone_sort _).strictMono_of_injective ((P.injective_key c).comp (Equiv.injective _))

/-- The order is the only numbering in which the keys increase. -/
theorem order_eq_iff {c : P.PointFamily r} {σ : Equiv.Perm (Fin r)} :
    P.order c = σ ↔ StrictMono (P.key c ∘ σ) := by
  refine ⟨fun h => h ▸ P.strictMono_key_order c, fun h => Equiv.ext fun k => P.injective_key c ?_⟩
  exact congrFun ((StrictMono.range_inj (P.strictMono_key_order c) h).1 (by simp [range_comp])) k

/-- Families with the same comparisons have the same order. -/
theorem order_eq_order {c c' : P.PointFamily r}
    (h : ∀ i j, P.key c i < P.key c j → P.key c' i < P.key c' j) : P.order c' = P.order c :=
  P.order_eq_iff.2 fun _ _ hk => h _ _ (P.strictMono_key_order c hk)

/-- Renumbering the points renumbers the order. -/
theorem order_eq_of_point_eq {c c' : P.PointFamily r} {τ : Equiv.Perm (Fin r)}
    (h : ∀ i, c'.point i = c.point (τ i)) : P.order c' = τ⁻¹ * P.order c :=
  P.order_eq_iff.2 fun a b hab => by
    simpa [key, h] using P.strictMono_key_order c hab

/-- A pair of points with different real parts keeps its comparison while neither is on a cocore. -/
theorem eventually_key_lt {c : P.PointFamily r} {i j : Fin r}
    (hi : ∀ a, c.point i ∉ P.cocore a) (hj : ∀ a, c.point j ∉ P.cocore a)
    (h : (P.position (c.point i)).re < (P.position (c.point j)).re) :
    ∀ᶠ c' in 𝓝 c, P.key c' i < P.key c' j := by
  have ci : ContinuousAt (fun c' : P.PointFamily r => (P.position (c'.point i)).re) c :=
    continuous_re.continuousAt.comp <| ContinuousAt.comp (g := P.position) (x := c)
      (P.continuousAt_position hi) (PointFamily.continuous_point i).continuousAt
  have cj : ContinuousAt (fun c' : P.PointFamily r => (P.position (c'.point j)).re) c :=
    continuous_re.continuousAt.comp <| ContinuousAt.comp (g := P.position) (x := c)
      (P.continuousAt_position hj) (PointFamily.continuous_point j).continuousAt
  exact (ci.eventually_lt cj h).mono fun c' hc' => lexKey_lt_lexKey.2 (.inl hc')

/-- The order is stable while no point is on a cocore and no two are above each other. -/
theorem eventually_order_eq {c : P.PointFamily r} (hc : ∀ i a, c.point i ∉ P.cocore a)
    (hre : Function.Injective fun i => (P.position (c.point i)).re) :
    ∀ᶠ c' in 𝓝 c, P.order c' = P.order c := by
  have : ∀ᶠ c' in 𝓝 c, ∀ i j, P.key c i < P.key c j → P.key c' i < P.key c' j := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases h : P.key c i < P.key c j
    · refine (P.eventually_key_lt (hc i) (hc j) ?_).mono fun _ hc' _ => hc'
      rcases lexKey_lt_lexKey.1 h with h' | ⟨h', -⟩
      · exact h'
      · exact absurd (hre h') fun e => h.ne (congrArg (P.key c) e)
    · exact Eventually.of_forall fun _ h' => absurd h' h
  exact this.mono fun c' hc' => P.order_eq_order hc'

end GluingPattern

end Canon

end
