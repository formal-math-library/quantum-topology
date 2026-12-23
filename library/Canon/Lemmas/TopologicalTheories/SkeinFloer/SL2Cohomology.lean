/-
Singular cohomology of the special linear group of two-by-two complex matrices and its quotient.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.DeckInvariant
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Orbit.SphereValues
import Canon.Lemmas.SingularHomology.SphereTopology
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# Cohomology of `SL₂(ℂ)` and `PSL₂(ℂ)`

The first column is a homotopy equivalence from `SL₂(ℂ)` to `ℂ² ∖ 0`, its fibres being lines, so
`SL₂(ℂ)` has the cohomology of the three-sphere.  The sign is homotopic to the identity, so
every quotient of `SL₂(ℂ)` by `±1` has the same cohomology over a ring in which `2` is
invertible.

## Main results

* `FarTopology.SkeinFloer.nonempty_linearEquiv_singularCohomology_sl_three`,
  `FarTopology.SkeinFloer.subsingleton_singularCohomology_sl`: the cohomology of `SL₂(ℂ)`.
* `FarTopology.SkeinFloer.bijective_map_of_sign_quotient`: that of a quotient by `±1`.
* `FarTopology.SkeinFloer.nonempty_linearEquiv_singularCohomology_signQuotient_three`,
  `FarTopology.SkeinFloer.subsingleton_singularCohomology_signQuotient`: the values.
-/

open Matrix AlgebraicTopology Metric
open scoped MatrixGroups

universe w

noncomputable section

namespace FarTopology.SkeinFloer

variable (R : Type w) [CommRing R]

/-- The nonzero vectors of `ℂ²`. -/
abbrev NonzeroVector : Type := ↥({0}ᶜ : Set (Fin 2 → ℂ))

/-- The first column of an element of `SL₂(ℂ)`. -/
def firstColumn : C(SL(2, ℂ), NonzeroVector) where
  toFun g := ⟨fun i => g.1 i 0, fun h => by
    have h0 := congrFun (Set.mem_singleton_iff.1 h) 0
    have h1 := congrFun (Set.mem_singleton_iff.1 h) 1
    have hd := g.2
    rw [det_fin_two] at hd
    simp only [Pi.zero_apply] at h0 h1
    simp [h0, h1] at hd⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact (continuous_apply 0).comp ((continuous_apply i).comp continuous_subtype_val)

/-- The squared length of a vector of `ℂ²`. -/
def normSqSum (v : Fin 2 → ℂ) : ℂ := v 0 * star (v 0) + v 1 * star (v 1)

/-- The squared length of a nonzero vector does not vanish. -/
theorem normSqSum_ne_zero (v : NonzeroVector) : normSqSum v.1 ≠ 0 := by
  intro h
  apply v.2
  have h' : Complex.normSq (v.1 0) + Complex.normSq (v.1 1) = 0 := by
    have := congrArg Complex.re h
    simpa [normSqSum, Complex.normSq_apply, Complex.mul_re] using this
  have h0 := Complex.normSq_nonneg (v.1 0)
  have h1 := Complex.normSq_nonneg (v.1 1)
  rw [Set.mem_singleton_iff]
  funext i
  fin_cases i
  · exact Complex.normSq_eq_zero.1 (show Complex.normSq (v.1 0) = 0 by linarith)
  · exact Complex.normSq_eq_zero.1 (show Complex.normSq (v.1 1) = 0 by linarith)

/-- The element of `SL₂(ℂ)` with given first column and orthogonal second column. -/
def columnSection : C(NonzeroVector, SL(2, ℂ)) where
  toFun v := ⟨!![v.1 0, -star (v.1 1) / normSqSum v.1; v.1 1, star (v.1 0) / normSqSum v.1], by
    have := normSqSum_ne_zero v
    rw [det_fin_two_of]
    field_simp
    rw [normSqSum]
    ring⟩
  continuous_toFun := by
    have hv : ∀ i, Continuous fun v : NonzeroVector => v.1 i := fun i =>
      (continuous_apply i).comp continuous_subtype_val
    have hn : Continuous fun v : NonzeroVector => normSqSum v.1 :=
      ((hv 0).mul (hv 0).star).add ((hv 1).mul (hv 1).star)
    refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
    fin_cases i <;> fin_cases j
    · exact hv 0
    · exact (hv 1).star.neg.div hn normSqSum_ne_zero
    · exact hv 1
    · exact (hv 0).star.div hn normSqSum_ne_zero

/-- The point at the time `t` on the line from the orthogonal element to `g` among the elements
with the first column of `g`. -/
def columnLine (t : ℂ) (g : SL(2, ℂ)) : SL(2, ℂ) :=
  ⟨!![g.1 0 0, (1 - t) * (columnSection (firstColumn g)).1 0 1 + t * g.1 0 1;
      g.1 1 0, (1 - t) * (columnSection (firstColumn g)).1 1 1 + t * g.1 1 1], by
    have h := g.2
    have h' := (columnSection (firstColumn g)).2
    rw [det_fin_two] at h h' ⊢
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
    have e0 : (columnSection (firstColumn g)).1 0 0 = g.1 0 0 := rfl
    have e1 : (columnSection (firstColumn g)).1 1 0 = g.1 1 0 := rfl
    rw [e0, e1] at h'
    linear_combination (1 - t) * h' + t * h⟩

/-- The entries of an element depend continuously on it. -/
theorem continuous_entry (i j : Fin 2) : Continuous fun g : SL(2, ℂ) => g.1 i j :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

/-- The point on the line depends continuously on the time and the element. -/
theorem continuous_columnLine : Continuous fun q : ℂ × SL(2, ℂ) => columnLine q.1 q.2 := by
  have hg : ∀ i j, Continuous fun q : ℂ × SL(2, ℂ) => q.2.1 i j := fun i j =>
    (continuous_entry i j).comp continuous_snd
  have hc : ∀ i j, Continuous fun q : ℂ × SL(2, ℂ) =>
      (columnSection (firstColumn q.2)).1 i j := fun i j =>
    (continuous_entry i j).comp
      ((columnSection.continuous.comp firstColumn.continuous).comp continuous_snd)
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  fin_cases i <;> fin_cases j
  · exact hg 0 0
  · exact ((continuous_const.sub continuous_fst).mul (hc 0 1)).add
      (continuous_fst.mul (hg 0 1))
  · exact hg 1 0
  · exact ((continuous_const.sub continuous_fst).mul (hc 1 1)).add
      (continuous_fst.mul (hg 1 1))

/-- The first column is a homotopy equivalence from `SL₂(ℂ)` to the nonzero vectors: its fibres
are affine lines. -/
def columnHomotopyEquiv : ContinuousMap.HomotopyEquiv SL(2, ℂ) NonzeroVector where
  toFun := firstColumn
  invFun := columnSection
  left_inv := by
    refine ⟨{ toFun := fun q => columnLine (q.1 : ℝ) q.2
              continuous_toFun := continuous_columnLine.comp
                ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp
                  continuous_fst)).prodMk
                  continuous_snd)
              map_zero_left := ?_
              map_one_left := ?_ }⟩
    · intro g
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [columnLine] <;> rfl
    · intro g
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [columnLine]
  right_inv := by
    have h : firstColumn.comp columnSection = ContinuousMap.id _ :=
      ContinuousMap.ext fun v => Subtype.ext (funext fun i => by
        fin_cases i <;> rfl)
    rw [h]

/-- `SL₂(ℂ)` is homotopy equivalent to the three-sphere. -/
theorem nonempty_homotopyEquiv_sl_sphere :
    Nonempty (ContinuousMap.HomotopyEquiv SL(2, ℂ)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  let c : (Fin 2 → ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    ContinuousLinearEquiv.ofFinrankEq
      (by simp [Module.finrank_pi_fintype, Complex.finrank_real_complex])
  obtain ⟨e⟩ := nonempty_homotopyEquiv_compl_zero_sphere (F := EuclideanSpace ℝ (Fin 4))
  refine ⟨(columnHomotopyEquiv.trans (c.toHomeomorph.subtype fun v => ?_).toHomotopyEquiv).trans e⟩
  simp

/-- The third cohomology of `SL₂(ℂ)` is free of rank one. -/
theorem nonempty_linearEquiv_singularCohomology_sl_three :
    Nonempty (singularCohomologyB R SL(2, ℂ) R 3 ≃ₗ[R] R) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_sl_sphere
  obtain ⟨x, b, hx⟩ := exists_isSphereClass_sphere R 3
  obtain ⟨f⟩ := nonempty_equiv_of_isSphereClass three_ne_zero hx
  exact ⟨(singularCohomologyB.equivOfHomotopyEquiv R R 3 e).symm.trans f⟩

/-- `SL₂(ℂ)` has no cohomology outside the degrees `0` and `3`. -/
theorem subsingleton_singularCohomology_sl {n : ℕ} (h0 : n ≠ 0) (h3 : n ≠ 3) :
    Subsingleton (singularCohomologyB R SL(2, ℂ) R n) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_sl_sphere
  obtain ⟨x, b, hx⟩ := exists_isSphereClass_sphere R 3
  have := subsingleton_of_isSphereClass hx h0 h3
  exact (singularCohomologyB.equivOfHomotopyEquiv R R n e).toEquiv.symm.subsingleton

/-- `SL₂(ℂ)` is path connected. -/
theorem pathConnectedSpace_sl : PathConnectedSpace SL(2, ℂ) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_sl_sphere
  have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isPathConnected_iff_pathConnectedSpace.1
      (isPathConnected_sphere (by rw [← Module.finrank_eq_rank]; simp) 0 zero_le_one)
  refine ⟨⟨1⟩, fun g h => ?_⟩
  obtain ⟨H⟩ := e.left_inv
  exact (Joined.symm (⟨H.evalAt g⟩ : Joined (e.invFun (e g)) g) |>.trans
    ((PathConnectedSpace.joined (e g) (e h)).map e.invFun.continuous)).trans ⟨H.evalAt h⟩

variable {X : Type} [TopologicalSpace X] {p : C(SL(2, ℂ), X)}

/-- A quotient of `SL₂(ℂ)` by signs has the cohomology of `SL₂(ℂ)` over a ring in which `2` is
invertible. -/
theorem bijective_map_of_sign_quotient (hp : Topology.IsQuotientMap p)
    (hfib : ∀ g h, p g = p h ↔ g = h ∨ g = -h) (h2 : IsUnit (2 : R)) (n : ℕ) :
    Function.Bijective (singularCohomologyB.map R R n p) := by
  have hne : (-1 : SL(2, ℂ)) ≠ 1 := by
    intro h
    have := congrArg (fun g : SL(2, ℂ) => g.1 0 0) h
    simp at this
    exact absurd this (by norm_num)
  let Z : Subgroup SL(2, ℂ) :=
    { carrier := {1, -1}
      one_mem' := Or.inl rfl
      mul_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> simp
      inv_mem' := by rintro a (rfl | rfl) <;> simp }
  have hZ : (Z : Set SL(2, ℂ)).Finite := Set.toFinite ({1, -1} : Set SL(2, ℂ))
  have hcov : IsQuotientCoveringMap p Z := by
    refine hp.isQuotientCoveringMap_of_subgroup Z hZ.isDiscrete fun {a b} => ?_
    rw [hfib]
    change _ ↔ b * a⁻¹ = 1 ∨ b * a⁻¹ = -1
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul, neg_one_mul, eq_comm (a := a) (b := b)]
    exact or_congr Iff.rfl (by rw [← neg_eq_iff_eq_neg, eq_comm])
  have : Finite Z := hZ.to_subtype
  refine bijective_map_of_homotopic_deck hcov ?_ (fun g => ?_) n
  · have : Nat.card Z = 2 := by
      change Nat.card ↥({1, -1} : Set SL(2, ℂ)) = 2
      rw [Nat.card_coe_set_eq]
      exact Set.ncard_pair hne.symm
    rw [this]
    exact_mod_cast h2
  · have := pathConnectedSpace_sl
    let γ := (PathConnectedSpace.joined (g : SL(2, ℂ)) 1).somePath
    exact ⟨{ toFun := fun q => γ q.1 * q.2
             continuous_toFun :=
               (γ.continuous.comp continuous_fst).mul continuous_snd
             map_zero_left := fun x => by simp [deckMap_apply]; rfl
             map_one_left := fun x => by simp }⟩

/-- The third cohomology of a quotient of `SL₂(ℂ)` by signs is free of rank one. -/
theorem nonempty_linearEquiv_singularCohomology_signQuotient_three (hp : Topology.IsQuotientMap p)
    (hfib : ∀ g h, p g = p h ↔ g = h ∨ g = -h) (h2 : IsUnit (2 : R)) :
    Nonempty (singularCohomologyB R X R 3 ≃ₗ[R] R) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_singularCohomology_sl_three R
  exact ⟨(LinearEquiv.ofBijective _ (bijective_map_of_sign_quotient R hp hfib h2 3)).trans e⟩

/-- A quotient of `SL₂(ℂ)` by signs has no cohomology outside the degrees `0` and `3`. -/
theorem subsingleton_singularCohomology_signQuotient (hp : Topology.IsQuotientMap p)
    (hfib : ∀ g h, p g = p h ↔ g = h ∨ g = -h) (h2 : IsUnit (2 : R)) {n : ℕ} (h0 : n ≠ 0)
    (h3 : n ≠ 3) : Subsingleton (singularCohomologyB R X R n) :=
  have := subsingleton_singularCohomology_sl R h0 h3
  (bijective_map_of_sign_quotient R hp hfib h2 n).1.subsingleton

end FarTopology.SkeinFloer
