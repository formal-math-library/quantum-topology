/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.GeneratorStages

/-!
# The torus weights of the components of a stabilisation

The component of a root subgroup between two monomials is a multiple of a power of the parameter,
and their characters differ by that power of the root; one of the derivative of the representation
only by the root itself.  At a point fixed by an element of the torus a component of the field
obeys the same rule, and one homogeneous of degree zero depends only on the frames.  Wherever the
equations outside `P` vanish the part raising `|A|` without forms is the wedge with the dual
functions, also above monomials outside `P`.

## Main results

* `OblomkovRozansky.IsSplitBasis.exists_coord_rootSubgroup_weight`.
* `OblomkovRozansky.IsSplitBasis.rootPart_weight`, `OblomkovRozansky.IsSplitBasis.diff_weight`.
* `OblomkovRozansky.IsSplitBasis.diff_congr`.
* `OblomkovRozansky.IsSplitBasis.entry_insert`: the raising part.
-/

noncomputable section

open Matrix MatrixFactorization

namespace OblomkovRozansky

-- subsets of equations are compared through their order, as in `IsKoszulColumns`
attribute [local instance 1100] LinearOrder.toDecidableEq

variable {n ℓ : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι]
  {F : (configurationSpace n ℓ).Point → ℂ}
  {X : MixedFactorization (configurationSpace n ℓ) F}
  {row : ι → (configurationSpace n ℓ).Point → ℂ}
  {χ : ι → StrongGroup (GL (Fin n) ℂ) n ℓ → ℂˣ} {χ₀ : StrongGroup (GL (Fin n) ℂ) n ℓ → ℂˣ}
  {p₀ : ℕ} {P : Finset ι} {e : Module.Basis (Finset ι) ℂ X.carrier}

/-- The multiplier of the parameter of a root subgroup under an element of the torus. -/
abbrev rootValue (b : Root n ℓ) (s : StrongGroup (GL (Fin n) ℂ) n ℓ) : ℂˣ :=
  s.2.1 b.copy b.row * (s.2.1 b.copy b.col)⁻¹

namespace IsSplitBasis

variable (hS : IsSplitBasis row χ χ₀ p₀ P e)
include hS

omit [Fintype ι] in
/-- The coordinates of a translate by the torus. -/
theorem coord_rep (s : StrongGroup (GL (Fin n) ℂ) n ℓ) (A' : Finset ι) (v : X.carrier) :
    e.coord A' (X.rep (strongIncl (GL (Fin n) ℂ) n ℓ s) v) =
      ((χ₀ s * ∏ a ∈ A', χ a s : ℂˣ) : ℂ) * e.coord A' v :=
  LinearMap.congr_fun (f := e.coord A' ∘ₗ X.rep (strongIncl (GL (Fin n) ℂ) n ℓ s))
    (g := ((χ₀ s * ∏ a ∈ A', χ a s : ℂˣ) : ℂ) • e.coord A') (e.ext fun B => by
      rcases eq_or_ne A' B with rfl | hB
      · simp [hS.rep]
      · simp [hS.rep, hB]) v

omit [Fintype ι] in
/-- The component of a root subgroup under the torus. -/
theorem coord_rootSubgroup_scale (s : StrongGroup (GL (Fin n) ℂ) n ℓ) (b : Root n ℓ)
    (A A' : Finset ι) (t : ℂ) :
    ((∏ a ∈ A, χ a s : ℂˣ) : ℂ) *
        e.coord A' (X.rep (rootSubgroup b ((rootValue b s : ℂ) * t)) (e A)) =
      ((∏ a ∈ A', χ a s : ℂˣ) : ℂ) * e.coord A' (X.rep (rootSubgroup b t) (e A)) := by
  have h := hS.coord_rep s A' (X.rep (rootSubgroup b t) (e A))
  rw [← Module.End.mul_apply, ← map_mul, strongIncl_mul_rootSubgroup, map_mul,
    Module.End.mul_apply, hS.rep, map_smul, map_smul, smul_eq_mul] at h
  simp only [Units.val_mul, mul_assoc] at h ⊢
  exact mul_left_cancel₀ (χ₀ s).ne_zero h

omit [Fintype ι] [LinearOrder ι] hS in
theorem coord_rootSubgroup_mem (b : Root n ℓ) (k : ℂ) (A A' : Finset ι) :
    (fun t => e.coord A' (X.rep (rootSubgroup b (k * t)) (e A))) ∈ polyRing :=
  regularMaps_complex.1 (linearMap_comp_mem_regularMaps (e.coord A')
    (comp_mem_regularMaps (R' := polyRing) (fun t : ℂ => rootSubgroup b (k * t))
      (fun _ hf => comp_rootSubgroup_mem_polyRing b k hf) (X.rational (e A))))

omit [Fintype ι] in
/-- **A component of a root subgroup moves the weight by a power of the root.** -/
theorem exists_coord_rootSubgroup_weight {b : Root n ℓ} {A A' : Finset ι} {t₀ : ℂ}
    (h : e.coord A' (X.rep (rootSubgroup b t₀) (e A)) ≠ 0) :
    ∃ k : ℕ, ∀ s, ∏ a ∈ A', χ a s = rootValue b s ^ k * ∏ a ∈ A, χ a s := by
  obtain ⟨p, hp⟩ := exists_polynomial_of_mem_polyRing (coord_rootSubgroup_mem (e := e) b 1 A A')
  simp only [one_mul] at hp
  obtain ⟨k, hk⟩ : ∃ k, p.coeff k ≠ 0 := by
    by_contra hp0
    simp only [not_exists, not_not] at hp0
    exact h (by rw [hp t₀, show p = 0 from Polynomial.ext fun k => by simp [hp0 k],
      Polynomial.eval_zero])
  refine ⟨k, fun s => ?_⟩
  have hpoly : Polynomial.C ((∏ a ∈ A, χ a s : ℂˣ) : ℂ) *
        p.comp (Polynomial.C (rootValue b s : ℂ) * Polynomial.X) =
      Polynomial.C ((∏ a ∈ A', χ a s : ℂˣ) : ℂ) * p := Polynomial.funext fun t => by
    rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
      Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, ← hp, ← hp]
    exact hS.coord_rootSubgroup_scale s b A A' t
  have hc := congrArg (Polynomial.coeff · k) hpoly
  simp only [Polynomial.coeff_C_mul, Polynomial.comp_C_mul_X_coeff] at hc
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_pow_eq_pow_val]
  exact mul_right_cancel₀ hk (by linear_combination -hc)

omit [Fintype ι] in
/-- **The derivative moves the weight by the root.** -/
theorem rootPart_weight {b : Root n ℓ} {A A' : Finset ι} (h : rootPart e b A A' ≠ 0)
    (s : StrongGroup (GL (Fin n) ℂ) n ℓ) :
    ∏ a ∈ A', χ a s = rootValue b s * ∏ a ∈ A, χ a s := by
  set c : ℂ → ℂ := fun t => e.coord A' (X.rep (rootSubgroup b t) (e A)) with hc
  have hcm : c ∈ regularMaps polyRing ℂ := regularMaps_complex.2 (by
    simpa [hc] using coord_rootSubgroup_mem (e := e) b 1 A A')
  have hcm' : (fun t => c ((rootValue b s : ℂ) * t)) ∈ regularMaps polyRing ℂ :=
    regularMaps_complex.2 (coord_rootSubgroup_mem (e := e) b _ A A')
  have hd := congrArg curveDeriv (show (((∏ a ∈ A, χ a s : ℂˣ) : ℂ) • fun t =>
      c ((rootValue b s : ℂ) * t)) = ((∏ a ∈ A', χ a s : ℂˣ) : ℂ) • c from
    funext fun t => hS.coord_rootSubgroup_scale s b A A' t)
  rw [curveDeriv_smul _ hcm', curveDeriv_scale _ hcm, curveDeriv_smul _ hcm, smul_eq_mul,
    smul_eq_mul, smul_eq_mul] at hd
  refine Units.ext ?_
  rw [Units.val_mul]
  exact mul_right_cancel₀ (show curveDeriv c ≠ 0 from h) (by linear_combination -hd)

omit [Fintype ι] in
/-- **At a fixed point the field moves the weight by its forms.** -/
theorem diff_weight {T : Finset (Root n ℓ)} {z : (configurationSpace n ℓ).Point} {A A' : Finset ι}
    (h : e.repr (X.diff T z (e A)) A' ≠ 0) {s : StrongGroup (GL (Fin n) ℂ) n ℓ}
    (hs : strongIncl (GL (Fin n) ℂ) n ℓ s • z = z) :
    ∏ a ∈ A, χ a s = monomialWeight (GL (Fin n) ℂ) T s * s.2.2.2 * ∏ a ∈ A', χ a s := by
  have h' := congrArg (fun v => e.coord A' v) (X.homogeneous.equivariant s T z (e A))
  simp only [hs, hS.rep, map_smul, hS.coord_rep, smul_eq_mul, zpow_one, Units.val_mul,
    Module.Basis.coord_apply] at h'
  refine Units.ext (mul_left_cancel₀ (χ₀ s).ne_zero (mul_right_cancel₀ h ?_))
  simp only [Units.val_mul]
  linear_combination h'

omit [Fintype ι] in
/-- A component of degree zero in `X` and the `Y_k` depends only on the frames. -/
theorem diff_congr {T : Finset (Root n ℓ)} {A A' : Finset ι}
    (h : A'.card + 1 = A.card + T.card)
    (h' : (A' ∩ P).card = (A ∩ P).card)
    {z z' : (configurationSpace n ℓ).Point} (hg : z.g = z'.g) :
    e.repr (X.diff T z (e A)) A' = e.repr (X.diff T z' (e A)) A' := by
  rcases diff_component_bidegree e hS.rep hS.weight T A A' with h0 | ⟨a, b, ha, hb, hhom⟩
  · rw [h0, h0]
  obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by omega, by omega⟩
  have key : ∀ w, e.repr (X.diff T w (e A)) A' =
      e.repr (X.diff T (scaleX 0 (scaleY 0 w)) (e A)) A' := fun w => by
    simpa using (hhom 0 0 w).symm
  rw [key z, key z', show scaleX 0 (scaleY 0 z) = scaleX 0 (scaleY 0 z') from
    ConfigPoint.ext (by simp [scaleX]) hg (funext fun k => by simp [scaleX, scaleY])]

/-- **The raising part**, above any monomial outside `P`. -/
theorem entry_insert (hX : X.LeftTrivial) {q : {a // a ∈ P} → (configurationSpace n ℓ).Point → ℂ}
    {z : (configurationSpace n ℓ).Point} (hq : HasDualAt F row P q z) {A A' : Finset ι}
    (h : A.card + 1 = A'.card) (hout : (A' \ P).card = (A \ P).card) {a₀ : ι} (hP : a₀ ∈ P)
    (ha : a₀ ∈ A') (ha' : a₀ ∉ A) :
    columnEntry hX e ∅ z A A' =
      if A' = insert a₀ A then Forms.shuffle {a₀} A * q ⟨a₀, hP⟩ z else 0 := by
  obtain ⟨z', hg, hY, hrow, hF⟩ := hq ⟨a₀, hP⟩
  rw [hS.entry_congr hX ∅ (by
    have := Finset.card_sdiff_add_card_inter A P
    have := Finset.card_sdiff_add_card_inter A' P
    simp only [Finset.card_empty]
    omega) hg hY]
  have hz : ∀ {B B' : Finset ι}, B'.card < B.card → (B' ≠ B.erase a₀ ∨ a₀ ∉ B) →
      columnEntry hX e ∅ z' B B' = 0 := fun {B B'} hlt h => by
    rw [hS.entry_contraction hX z' hlt, koszulCoeff]
    refine Finset.sum_eq_zero fun a hb => ?_
    rw [hrow]
    rcases eq_or_ne a a₀ with rfl | hne
    · rw [if_neg (h.resolve_right (not_not.2 hb))]
    · simp [hne]
  have hsum := sum_entry_mul_entry hX (e := e) z' A (A'.erase a₀)
  rw [Finset.sum_eq_single A' (fun B _ hB => ?_) fun hn => absurd (Finset.mem_univ _) hn] at hsum
  swap
  · have hc : (A'.erase a₀).card = A.card := by
      rw [Finset.card_erase_of_mem ha]
      omega
    rcases lt_trichotomy B.card A.card with hlt | heq | hgt
    · rw [hz hlt (Or.inr ha'), zero_mul]
    · rw [hS.entry_empty_eq_zero hX z' heq, zero_mul]
    · by_cases hh : a₀ ∈ B ∧ A'.erase a₀ = B.erase a₀
      · exact absurd (by rw [← Finset.insert_erase hh.1, ← hh.2, Finset.insert_erase ha]) hB
      · rw [hz (B := B) (by omega) ((not_and_or.1 hh).symm.imp id id), mul_zero]
  rw [hS.entry_contraction hX z' (Finset.card_erase_lt_of_mem ha), koszulCoeff,
    Finset.sum_eq_single_of_mem a₀ ha fun b _ hb => by simp [hrow, hb],
    if_pos rfl, hrow, if_pos rfl, mul_one, hF] at hsum
  have hsq := Forms.shuffle_mul_self {a₀} (A'.erase a₀)
  by_cases hA : A' = insert a₀ A
  · subst hA
    rw [if_pos rfl]
    rw [Finset.erase_insert ha'] at hsum hsq
    rw [if_pos rfl] at hsum
    linear_combination Forms.shuffle {a₀} A * hsum -
      columnEntry hX e ∅ z' A (insert a₀ A) * hsq
  · rw [if_neg hA]
    rw [if_neg fun he => hA (by rw [he, Finset.insert_erase ha])] at hsum
    linear_combination Forms.shuffle {a₀} (A'.erase a₀) * hsum -
      columnEntry hX e ∅ z' A A' * hsq

end IsSplitBasis

end OblomkovRozansky
