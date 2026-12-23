/-
Positive pairs of vectors for an orientation of a plane.
-/
import Mathlib.LinearAlgebra.Orientation
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Positive pairs for an orientation  An orientation `o` of a real vector space `V`, indexed by `Fin d`, is
a ray of alternating forms of degree `d`.  The ordered pair `(u, v)` is *positive* for `o` when
some form `ω` on the ray is positive on the tuple `k ↦ if k = 0 then u else v`; for `d = 2` this
tuple is `(u, v)`.  The lemmas are stated for that condition written out, so that they apply to
any definition that unfolds to it.  For `d = 2`:

* `Virtual.not_positivePair_swap`: `(u, v)` and `(v, u)` are not both positive;
* `Virtual.linearIndependent_of_positivePair`: a positive pair is linearly independent;
* `Virtual.positivePair_or_swap`: in a plane, of a linearly independent pair `(u, v)` and its swap
  `(v, u)` one is positive;
* `Virtual.positivePair_neg_iff`: `(u, v)` is positive for `-o` exactly when `(v, u)` is positive
  for `o`;
* `Virtual.positivePair_basis_orientation_iff`: for the orientation of a basis `b`, the pair
  `(u, v)` is positive exactly when `b.det ![u, v]` is positive.

For every `d`:

* `Virtual.positivePair_map_iff`, `Virtual.positivePair_reindex_iff`: positivity is carried along
  linear equivalences and along renumberings `Fin d ≃ Fin d'` of the index set.
-/

open Module

namespace Virtual

/-- For two indices, the tuple `k ↦ if k = 0 then u else v` is the pair `(u, v)`. -/
theorem pairFun_eq {V : Type*} (u v : V) :
    (fun k : Fin 2 => if (k : ℕ) = 0 then u else v) = ![u, v] := by
  funext k
  fin_cases k <;> simp

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- An alternating form of degree two changes sign when its two arguments are exchanged. -/
theorem alternating_pair_swap (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (u v : V) : ω ![v, u] = -ω ![u, v] := by
  have h : (![v, u] : Fin 2 → V) = ![u, v] ∘ Equiv.swap 0 1 := by
    funext k
    fin_cases k <;> simp
  rw [h]
  exact ω.map_swap ![u, v] (i := 0) (j := 1) Fin.zero_ne_one

/-- Two forms on the same ray have the same sign on every tuple: if one is positive there, so is
the other. -/
theorem pos_of_ray_eq {d : ℕ} {ω ω' : V [⋀^Fin d]→ₗ[ℝ] ℝ} (hω : ω ≠ 0) (hω' : ω' ≠ 0)
    (h : rayOfNeZero ℝ ω hω = rayOfNeZero ℝ ω' hω') {w : Fin d → V} (hw : 0 < ω w) : 0 < ω' w := by
  obtain ⟨r₁, r₂, h₁, h₂, hr⟩ := ((ray_eq_iff hω hω').mp h).exists_pos hω hω'
  have h3 : r₁ * ω w = r₂ * ω' w := by
    have := congrArg (fun φ : V [⋀^Fin d]→ₗ[ℝ] ℝ => φ w) hr
    simpa using this
  have h4 : 0 < r₂ * ω' w := by rw [← h3]; exact mul_pos h₁ hw
  exact (mul_pos_iff_of_pos_left h₂).mp h4

/-- For an orientation of degree two, the pairs `(u, v)` and `(v, u)` are not both positive. -/
theorem not_positivePair_swap {d : ℕ} (hd : d = 2) (o : Orientation ℝ V (Fin d)) (u v : V)
    (h : ∃ (ω : V [⋀^Fin d]→ₗ[ℝ] ℝ) (hω : ω ≠ 0),
      o = rayOfNeZero ℝ ω hω ∧ 0 < ω fun k => if (k : ℕ) = 0 then u else v) :
    ¬ ∃ (ω : V [⋀^Fin d]→ₗ[ℝ] ℝ) (hω : ω ≠ 0),
      o = rayOfNeZero ℝ ω hω ∧ 0 < ω fun k => if (k : ℕ) = 0 then v else u := by
  subst hd
  rintro ⟨ω', hω', ho', hpos'⟩
  obtain ⟨ω, hω, ho, hpos⟩ := h
  have h1 := pos_of_ray_eq hω' hω (ho'.symm.trans ho) hpos'
  rw [pairFun_eq] at h1 hpos
  rw [alternating_pair_swap] at h1
  linarith

/-- For an orientation of degree two, a positive pair is linearly independent. -/
theorem linearIndependent_of_positivePair {d : ℕ} (hd : d = 2) (o : Orientation ℝ V (Fin d))
    (u v : V)
    (h : ∃ (ω : V [⋀^Fin d]→ₗ[ℝ] ℝ) (hω : ω ≠ 0),
      o = rayOfNeZero ℝ ω hω ∧ 0 < ω fun k => if (k : ℕ) = 0 then u else v) :
    LinearIndependent ℝ ![u, v] := by
  subst hd
  obtain ⟨ω, hω, -, hpos⟩ := h
  rw [pairFun_eq] at hpos
  by_contra hli
  rw [ω.map_linearDependent _ hli] at hpos
  exact lt_irrefl _ hpos

/-- In a real vector space of dimension two with an orientation, of a linearly independent pair
`(u, v)` and its swap `(v, u)` one is positive. -/
theorem positivePair_or_swap {d : ℕ} (hd : d = 2) (hV : finrank ℝ V = 2)
    (o : Orientation ℝ V (Fin d)) (u v : V) (hli : LinearIndependent ℝ ![u, v]) :
    (∃ (ω : V [⋀^Fin d]→ₗ[ℝ] ℝ) (hω : ω ≠ 0),
        o = rayOfNeZero ℝ ω hω ∧ 0 < ω fun k => if (k : ℕ) = 0 then u else v) ∨
      ∃ (ω : V [⋀^Fin d]→ₗ[ℝ] ℝ) (hω : ω ≠ 0),
        o = rayOfNeZero ℝ ω hω ∧ 0 < ω fun k => if (k : ℕ) = 0 then v else u := by
  subst hd
  induction o using Module.Ray.ind with
  | h ω hω =>
    have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos (by omega)
    let b : Basis (Fin 2) ℝ V := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hV])
    have hb : (b : Fin 2 → V) = ![u, v] := coe_basisOfLinearIndependentOfCardEqFinrank hli _
    have hne : ω ![u, v] ≠ 0 := by
      rw [← hb]
      exact (ω.map_basis_ne_zero_iff b).mpr hω
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · right
      refine ⟨ω, hω, rfl, ?_⟩
      rw [pairFun_eq, alternating_pair_swap]
      linarith
    · left
      refine ⟨ω, hω, rfl, ?_⟩
      rw [pairFun_eq]
      exact hgt

/-- For an orientation `o` of degree two, the pair `(u, v)` is positive for the opposite
orientation `-o` exactly when the swapped pair `(v, u)` is positive for `o`. -/
theorem positivePair_neg_iff {d : ℕ} (hd : d = 2) (o : Orientation ℝ V (Fin d)) (u v : V) :
    (∃ (ω : V [⋀^Fin d]→ₗ[ℝ] ℝ) (hω : ω ≠ 0),
        -o = rayOfNeZero ℝ ω hω ∧ 0 < ω fun k => if (k : ℕ) = 0 then u else v) ↔
      ∃ (ω : V [⋀^Fin d]→ₗ[ℝ] ℝ) (hω : ω ≠ 0),
        o = rayOfNeZero ℝ ω hω ∧ 0 < ω fun k => if (k : ℕ) = 0 then v else u := by
  subst hd
  constructor
  · rintro ⟨ω, hω, ho, hpos⟩
    refine ⟨-ω, neg_ne_zero.mpr hω, ?_, ?_⟩
    · have h1 : -(-o) = rayOfNeZero ℝ (-ω) (neg_ne_zero.mpr hω) := by
        rw [ho, neg_rayOfNeZero]
      exact (neg_neg o).symm.trans h1
    · rw [pairFun_eq] at hpos ⊢
      rw [AlternatingMap.neg_apply, alternating_pair_swap, neg_neg]
      exact hpos
  · rintro ⟨ω, hω, ho, hpos⟩
    refine ⟨-ω, neg_ne_zero.mpr hω, ?_, ?_⟩
    · rw [ho, neg_rayOfNeZero]
    · rw [pairFun_eq] at hpos ⊢
      rw [AlternatingMap.neg_apply, alternating_pair_swap, neg_neg]
      exact hpos

/-- A linear equivalence `A` carries positive pairs to positive pairs: `(A u, A v)` is positive
for the image orientation exactly when `(u, v)` is positive for `o`. -/
theorem positivePair_map_iff {W : Type*} [AddCommGroup W] [Module ℝ W] {d : ℕ}
    (A : V ≃ₗ[ℝ] W) (o : Orientation ℝ V (Fin d)) (u v : V) :
    (∃ (ω : W [⋀^Fin d]→ₗ[ℝ] ℝ) (hω : ω ≠ 0),
        Orientation.map (Fin d) A o = rayOfNeZero ℝ ω hω ∧
          0 < ω fun k => if (k : ℕ) = 0 then A u else A v) ↔
      ∃ (ω : V [⋀^Fin d]→ₗ[ℝ] ℝ) (hω : ω ≠ 0),
        o = rayOfNeZero ℝ ω hω ∧ 0 < ω fun k => if (k : ℕ) = 0 then u else v := by
  have htuple : ∀ a b : V, (fun k : Fin d => if (k : ℕ) = 0 then A a else A b) =
      (A : V →ₗ[ℝ] W) ∘ fun k : Fin d => if (k : ℕ) = 0 then a else b := by
    intro a b
    funext k
    by_cases hk : (k : ℕ) = 0 <;> simp [hk]
  constructor
  · rintro ⟨ω, hω, ho, hpos⟩
    have hω' : ω.compLinearMap (A : V →ₗ[ℝ] W) ≠ 0 :=
      mt (ω.compLinearEquiv_eq_zero_iff A).mp hω
    refine ⟨ω.compLinearMap (A : V →ₗ[ℝ] W), hω', ?_, ?_⟩
    · have h1 : o = Orientation.map (Fin d) A.symm (Orientation.map (Fin d) A o) := by
        rw [← Orientation.map_symm, Equiv.symm_apply_apply]
      rw [h1, ho, Orientation.map_apply]
      rfl
    · rw [htuple] at hpos
      exact hpos
  · rintro ⟨ω, hω, ho, hpos⟩
    refine ⟨ω.compLinearMap (A.symm : W →ₗ[ℝ] V),
      mt (ω.compLinearEquiv_eq_zero_iff A.symm).mp hω, ?_, ?_⟩
    · rw [ho, Orientation.map_apply]
    · have h2 : (ω.compLinearMap (A.symm : W →ₗ[ℝ] V))
          (fun k : Fin d => if (k : ℕ) = 0 then A u else A v) =
            ω fun k : Fin d => if (k : ℕ) = 0 then u else v := by
        rw [AlternatingMap.compLinearMap_apply]
        congr 1
        funext k
        by_cases hk : (k : ℕ) = 0 <;> simp [hk]
      rw [h2]
      exact hpos

/-- Renumbering the index set `Fin d` along an equality `d = d'` does not change which pairs are
positive. -/
theorem positivePair_reindex_iff {d d' : ℕ} (h : d = d') (o : Orientation ℝ V (Fin d)) (u v : V) :
    (∃ (ω : V [⋀^Fin d']→ₗ[ℝ] ℝ) (hω : ω ≠ 0),
        Orientation.reindex ℝ V (finCongr h) o = rayOfNeZero ℝ ω hω ∧
          0 < ω fun k => if (k : ℕ) = 0 then u else v) ↔
      ∃ (ω : V [⋀^Fin d]→ₗ[ℝ] ℝ) (hω : ω ≠ 0),
        o = rayOfNeZero ℝ ω hω ∧ 0 < ω fun k => if (k : ℕ) = 0 then u else v := by
  subst h
  have h1 : Orientation.reindex ℝ V (finCongr (rfl : d = d)) o = o := by
    have : finCongr (rfl : d = d) = Equiv.refl (Fin d) := by
      ext k
      simp
    rw [this, Orientation.reindex_refl]
    rfl
  rw [h1]

/-- For the orientation of a basis `b` of a plane, the pair `(u, v)` is positive exactly when the
determinant of `(u, v)` in the basis `b` is positive. -/
theorem positivePair_basis_orientation_iff (b : Basis (Fin 2) ℝ V) (u v : V) :
    (∃ (ω : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (hω : ω ≠ 0),
        b.orientation = rayOfNeZero ℝ ω hω ∧ 0 < ω fun k => if (k : ℕ) = 0 then u else v) ↔
      0 < b.det ![u, v] := by
  rw [pairFun_eq]
  constructor
  · rintro ⟨ω, hω, ho, hpos⟩
    exact pos_of_ray_eq hω b.det_ne_zero ho.symm hpos
  · intro hpos
    exact ⟨b.det, b.det_ne_zero, rfl, hpos⟩

end Virtual
