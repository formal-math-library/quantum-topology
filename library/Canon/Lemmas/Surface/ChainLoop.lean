/-
The value of a multiplicative function of paths on a loop cut into a chain of arcs.
-/
import Canon.Lemmas.FundamentalGroup.VanKampen

/-!
# A loop cut into a chain of arcs

A function `Ψ` on the paths of a space with values in a group which is multiplicative on
composable paths and invariant under homotopy is computed on a loop, or on any path, by cutting
it into pieces: if the path runs through the arcs of a list, the arc number `i` on the `i`-th of
the equal parts of the unit interval, and `Ψ` has the value `val c` on every path that traces
the arc `c`, then the value of `Ψ` on the path is the product of the values on the arcs
(`Surface.map_loop_eq_prod_of_chain`).

The proof is an induction over the number of pieces: the value on the part of the path up to the
`k`-th division point is the product over the first `k` arcs.
-/

open Set unitInterval

namespace Surface

variable {Y : Type*} [TopologicalSpace Y] {G : Type*} [Group G]

/-- A multiplicative function of paths is trivial on the constant paths. -/
private theorem map_refl (Ψ : ∀ a b : Y, Path a b → G)
    (hmul : ∀ {a b c : Y} (p : Path a b) (r : Path b c),
      Ψ _ _ (p.trans r) = Ψ _ _ p * Ψ _ _ r) (a : Y) : Ψ _ _ (Path.refl a) = 1 := by
  have h := hmul (Path.refl a) (Path.refl a)
  rw [Path.refl_trans_refl] at h
  exact mul_eq_left.1 h.symm

/-- A multiplicative, homotopy invariant function of paths is multiplicative along the division
of a piece of a path. -/
private theorem map_subpath_mul (Ψ : ∀ a b : Y, Path a b → G)
    (hmul : ∀ {a b c : Y} (p : Path a b) (r : Path b c),
      Ψ _ _ (p.trans r) = Ψ _ _ p * Ψ _ _ r)
    (hhom : ∀ {a b : Y} (p r : Path a b), p.Homotopic r → Ψ _ _ p = Ψ _ _ r) {a b : Y}
    (γ : Path a b) (u r v : I) :
    Ψ _ _ (γ.subpath u v) = Ψ _ _ (γ.subpath u r) * Ψ _ _ (γ.subpath r v) := by
  rw [← hmul, hhom _ _ ⟨Path.Homotopy.subpathTransSubpath γ u r v⟩]

/-- The `k`-th of the division points of the unit interval into `n` equal parts. -/
private noncomputable def divPoint (n k : ℕ) : I :=
  projIcc 0 1 zero_le_one ((k : ℝ) / n)

/-- The `k`-th division point is `k / n`. -/
private theorem coe_divPoint {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    (divPoint n k : ℝ) = (k : ℝ) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
  rw [divPoint, projIcc_of_mem zero_le_one ⟨by positivity, (div_le_one hn').2 hk'⟩]

/-- **A loop cut into arcs.**  Let `Ψ` be a multiplicative, homotopy invariant function on the
paths of a subspace `A`, and let the loop or path `γ` run through the arcs of the non-empty list
`l`,
the arc number `i` on the `i`-th of the `l.length` equal parts of the unit interval.  Then the
value of `Ψ` on `γ` is the product of its values on the arcs. -/
theorem map_loop_eq_prod_of_chain {X : Type*} [TopologicalSpace X] {A : Set X} {G : Type*}
    [Group G] (Ψ : ∀ a b : ↥A, Path a b → G)
    (hmul : ∀ {a b c : ↥A} (p : Path a b) (r : Path b c),
      Ψ _ _ (p.trans r) = Ψ _ _ p * Ψ _ _ r)
    (hhom : ∀ {a b : ↥A} (p r : Path a b), p.Homotopic r → Ψ _ _ p = Ψ _ _ r)
    (l : List C(unitInterval, X)) (hl : l ≠ []) (val : C(unitInterval, X) → G)
    (hval : ∀ c ∈ l, ∀ {a b : ↥A} (p : Path a b), (∀ t, (p t : X) = c t) → Ψ _ _ p = val c)
    {x y : ↥A} (γ : Path x y)
    (hγ : ∀ (i : ℕ) (hi : i < l.length) (s t : unitInterval),
      (t : ℝ) = (i + s) / l.length → (γ t : X) = l[i] s) :
    Ψ _ _ γ = (l.map val).prod := by
  have hn : 0 < l.length := List.length_pos_iff.2 hl
  have hn' : (0 : ℝ) < l.length := by exact_mod_cast hn
  -- the value on the part of the loop up to the `k`-th division point
  have key : ∀ k, k ≤ l.length →
      Ψ _ _ (γ.subpath 0 (divPoint l.length k)) = ((l.take k).map val).prod := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : divPoint l.length 0 = 0 := by
        apply Subtype.ext
        rw [coe_divPoint hn (Nat.zero_le _)]
        simp
      rw [h0, Path.subpath_self, map_refl Ψ hmul]
      simp
    | succ k ih =>
      intro hk
      have hk' : k < l.length := hk
      have hpiece : Ψ _ _ (γ.subpath (divPoint l.length k) (divPoint l.length (k + 1))) =
          val l[k] := by
        refine hval _ (List.getElem_mem hk') _ fun s => ?_
        refine hγ k hk' s _ ?_
        show ((Icc.convexComb (divPoint l.length k) (divPoint l.length (k + 1)) s : I) : ℝ) = _
        rw [Icc.coe_convexComb, coe_divPoint hn hk'.le, coe_divPoint hn hk]
        push_cast
        field_simp
        ring
      rw [map_subpath_mul Ψ hmul hhom γ 0 (divPoint l.length k) (divPoint l.length (k + 1)),
        ih hk'.le, hpiece, List.take_succ_eq_append_getElem hk', List.map_append, List.prod_append,
        List.map_singleton, List.prod_singleton]
  have h1 : divPoint l.length l.length = 1 := by
    apply Subtype.ext
    rw [coe_divPoint hn le_rfl, div_self hn'.ne']
    rfl
  have h2 := key l.length le_rfl
  rw [h1, List.take_length] at h2
  rw [← h2]
  refine VanKampen.congr_of_forall_eq Ψ _ _ fun t => ?_
  rw [Path.subpath_zero_one]
  rfl

end Surface
