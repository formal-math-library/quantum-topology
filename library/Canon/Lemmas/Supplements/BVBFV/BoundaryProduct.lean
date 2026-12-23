/-
Operators on boundary fields on products.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Product
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.SortingSign
import Canon.FieldTheoryResults.BVBFV.ChangeOfData

/-!
# The operator `u ⊗ 1` on products

An operator `u` on functionals of boundary fields is extended to functionals of residual and
boundary fields.  The extension is determined by its values on products: it sends `f g` to `u(f) g`
if `f` is a functional of the boundary fields and `g` one of the residual fields.

## Main definitions

* `Supplements.BVBFV.fromBoundary`: a functional of boundary fields as one of all fields.

## Main results

* `Supplements.BVBFV.onBoundaryFields_mul`
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ} {R : Type} [CommRing R]

/-- A functional of boundary fields, as one of residual and boundary fields. -/
def fromBoundary (f : List (compositeSpace n N ι Empty aPart Empty.elim).Point → R)
    (l : List (compositeSpace n N ι ρ aPart deg).Point) : R :=
  if ∀ x ∈ l, (toBoundary? x).isSome then f (l.filterMap toBoundary?) else 0

/-- The degree of a boundary field. -/
theorem degree_of_toBoundary? {x : (compositeSpace n N ι ρ aPart deg).Point}
    {b : (compositeSpace n N ι Empty aPart Empty.elim).Point} (h : toBoundary? x = some b) :
    (compositeSpace n N ι Empty aPart Empty.elim).degree b.1 =
      (compositeSpace n N ι ρ aPart deg).degree x.1 := by
  obtain ⟨i | c, v⟩ := x
  · exact absurd h nofun
  · rw [← Option.some.inj h]
    rfl

/-- The degree of boundary fields. -/
theorem listDegree_filterMap {l : List (compositeSpace n N ι ρ aPart deg).Point}
    (hl : ∀ x ∈ l, (toBoundary? x).isSome) :
    (compositeSpace n N ι Empty aPart Empty.elim).listDegree (l.filterMap toBoundary?) =
      (compositeSpace n N ι ρ aPart deg).listDegree l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (hl x List.mem_cons_self)
    rw [List.filterMap_cons_some hb, listDegree_cons, listDegree_cons, degree_of_toBoundary? hb,
      ih fun y hy => hl y (List.mem_cons_of_mem x hy)]

/-- So the exponent of the sign of moving a residual field past those of a list. -/
theorem crossParity_residual (a : ℤ) (l : List (compositeSpace n N ι ρ aPart deg).Point) :
    crossParity [(a, 1)] (l.map fun x => ((compositeSpace n N ι ρ aPart deg).degree x.1,
        if (toBoundary? x).isSome then (0 : ℕ) else 1)) =
      a * (compositeSpace n N ι Empty aPart Empty.elim).listDegree (l.filterMap toBoundary?) := by
  refine (add_zero _).trans (congrArg (a * ·) ?_)
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons]
    cases hx : toBoundary? x with
    | none => rwa [List.filterMap_cons_none hx, List.filter_cons_of_neg (by simp)]
    | some b =>
      rw [List.filterMap_cons_some hx, List.filter_cons_of_pos (by simp), List.map_cons,
        List.sum_cons, ih, listDegree_cons, degree_of_toBoundary? hx]

/-- A product of a functional of the boundary fields and one of the residual fields. -/
theorem mul_fromBoundary (f : List (compositeSpace n N ι Empty aPart Empty.elim).Point → R)
    {g : List (compositeSpace n N ι ρ aPart deg).Point → R}
    (hg : ∀ l, (∃ x ∈ l, (toBoundary? x).isSome) → g l = 0)
    (l : List (compositeSpace n N ι ρ aPart deg).Point) :
    mul (fromBoundary f) g l =
      (((sortingSign (l.map fun x => ((compositeSpace n N ι ρ aPart deg).degree x.1,
        if (toBoundary? x).isSome then (0 : ℕ) else 1)) : ℤˣ) : ℤ) : R) *
          (f (l.filterMap toBoundary?) * g (l.filter fun x => (toBoundary? x).isNone)) := by
  induction l generalizing f g with
  | nil => simp [fromBoundary, sortingSign, sortingParity]
  | cons x l ih =>
    rw [mul_cons, List.map_cons, sortingSign_cons]
    cases hx : toBoundary? x with
    | none =>
      have h₁ : insertion x (fromBoundary f) = 0 := funext fun m => if_neg fun h => by
        simpa [hx] using h x List.mem_cons_self
      have h₂ : ∀ a, twist a (fromBoundary (deg := deg) f) = fromBoundary (twist a f) := fun a =>
        funext fun m => by
          simp only [twist, fromBoundary, mul_ite, mul_zero]
          exact ite_congr rfl (fun h => by rw [listDegree_filterMap h]) fun _ => rfl
      rw [h₁, zero_mul', Pi.zero_apply, zero_add, h₂,
        ih _ (g := insertion x g) fun m ⟨y, hy, h⟩ => hg _ ⟨y, List.mem_cons_of_mem x hy, h⟩,
        List.filterMap_cons_none hx, List.filter_cons_of_pos (by simp [hx]), if_neg (by simp),
        crossParity_residual]
      simp [twist, insertion, koszulSign, mul_assoc]
    | some b =>
      have h₁ : insertion x g = 0 := funext fun m => hg _ ⟨x, List.mem_cons_self, by simp [hx]⟩
      have h₂ : insertion x (fromBoundary f) = fromBoundary (insertion b f) := funext fun m => by
        simp [insertion, fromBoundary, hx]
      rw [h₁, mul_zero', Pi.zero_apply, add_zero, h₂, ih _ hg, List.filterMap_cons_some hx,
        List.filter_cons_of_neg (by simp [hx]), if_pos Option.isSome_some,
        crossParity_eq_zero (by simp), Int.negOnePow_zero, mul_one]
      rfl

variable [Algebra ℝ R]

/-- **The operator `u ⊗ 1` on products**: it sends `f g` to `u(f) g`. -/
theorem onBoundaryFields_mul
    {u : (List (compositeSpace n N ι Empty aPart Empty.elim).Point → R) →
      List (compositeSpace n N ι Empty aPart Empty.elim).Point → R}
    (hu : ∀ F ∈ boundaryFunctionals n N ι Empty aPart Empty.elim R,
      ∀ F' ∈ boundaryFunctionals n N ι Empty aPart Empty.elim R, ∀ z : R,
        u (z • F + F') = z • u F + u F')
    {f : List (compositeSpace n N ι Empty aPart Empty.elim).Point → R}
    (hf : f ∈ boundaryFunctionals n N ι Empty aPart Empty.elim R)
    {g : List (compositeSpace n N ι ρ aPart deg).Point → R}
    (hg : ∀ l, (∃ x ∈ l, (toBoundary? x).isSome) → g l = 0) :
    onBoundaryFields u (mul (fromBoundary f) g) = mul (fromBoundary (u f)) g := by
  have h₀ : u 0 = 0 := by simpa using hu 0 (zero_mem _) 0 (zero_mem _) 1
  have h₁ : ∀ b : (compositeSpace n N ι Empty aPart Empty.elim).Point,
      toBoundary? (ofBoundary (deg := deg) b) = some b := by
    rintro ⟨⟨-, -, r⟩ | c, α⟩
    exacts [r.elim, rfl]
  funext l
  have h₂ : (fun b => mul (fromBoundary f) g (b.map ofBoundary ++
      l.filter fun x => (toBoundary? x).isNone)) =
        g (l.filter fun x => (toBoundary? x).isNone) • f + 0 := funext fun b => by
    have h₃ : b.filterMap (toBoundary? ∘ ofBoundary (deg := deg)) = b :=
      (congrArg (List.filterMap · b) (funext h₁)).trans List.filterMap_some
    have h₄ : (l.filter fun x => (toBoundary? x).isNone).filterMap toBoundary? = [] :=
      List.filterMap_eq_nil_iff.2 fun x hx => by simpa using (List.mem_filter.1 hx).2
    have h₅ : (b.map (ofBoundary (deg := deg))).filter (fun x => (toBoundary? x).isNone) = [] :=
      List.filter_eq_nil_iff.2 fun x hx => by
        obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
        simp [h₁]
    rw [mul_fromBoundary f hg, List.filterMap_append, List.filterMap_map, h₃, h₄, List.append_nil,
      List.filter_append, h₅, List.nil_append, List.filter_filter, sortingSign_eq_one]
    · simp [mul_comm]
    · have h₆ : ∀ x, (if (toBoundary? (ofBoundary (deg := deg) x)).isSome then (0 : ℕ) else 1) =
          0 := fun x => if_pos (by rw [h₁]; rfl)
      refine List.pairwise_map.2 (List.pairwise_append.2 ⟨List.pairwise_map.2
        (List.pairwise_of_forall fun x y => (h₆ x).trans_le (Nat.zero_le _)),
          List.pairwise_of_forall_mem_list fun x _ y hy => ?_, fun x hx y _ => ?_⟩)
      · have h₇ : toBoundary? y = none := by simpa using (List.mem_filter.1 hy).2
        rw [h₇]
        split_ifs <;> simp_all
      · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hx
        exact (h₆ x).trans_le (Nat.zero_le _)
  rw [mul_fromBoundary (u f) hg, onBoundaryFields, h₂, hu f hf 0 (zero_mem _), h₀, add_zero,
    Pi.smul_apply, smul_eq_mul, mul_comm (g _)]

end Supplements.BVBFV
