import Canon.Vassiliev.Symbol
import Canon.Lemmas.Vassiliev.Rose
import Canon.Lemmas.Vassiliev.OrderZero
import Canon.Lemmas.Knot.SingularCurvesLinking
import Canon.Lemmas.ChordDiagram.Endpoints

/-!
# The symbol of a knot invariant has at most one value at a chord diagram

Every chord diagram on the circle is the chord diagram of a singular knot in `ℝ³`, and every
singular link in `ℝ³` has a positive complete resolution. Hence the relation
`Vassiliev.IsSymbolAt v D r` determines `r` for a knot invariant `v`.

## Main results

* `Vassiliev.exists_chordDiagram_eq`: every chord diagram on the circle is the chord diagram of
  a singular knot.
* `Vassiliev.exists_isPositiveResolution`: every singular link has a positive resolution.
* `Vassiliev.isSymbolAt_unique`: the value of the symbol at a chord diagram on the circle is
  unique.
-/

namespace Vassiliev

open scoped Manifold ContDiff

open Knot Knot.MarkedSingularLink ChordDiagram

/-- Singular knots with prescribed preimages of their double points exist: for `2k` different
points `a j`, `b j` of `[0, 2π)` there is a singular knot in `ℝ³` with `k` double points whose
`j`-th double point is the image of the parameters `a j` and `b j`. -/
theorem exists_singularLink_branch_eq {k : ℕ} (a b : Fin k → ℝ)
    (ha : ∀ j, 0 ≤ a j ∧ a j < 2 * Real.pi) (hb : ∀ j, 0 ≤ b j ∧ b j < 2 * Real.pi)
    (haa : ∀ j j', a j = a j' → j = j') (hbb : ∀ j j', b j = b j' → j = j')
    (hab : ∀ j j', a j ≠ b j') :
    ∃ K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k,
      ∀ j, K.branch j true = (0, a j) ∧ K.branch j false = (0, b j) := by
  have key : ∀ x y : ℝ, 0 ≤ x ∧ x < 2 * Real.pi → 0 ≤ y ∧ y < 2 * Real.pi → SamePt x y →
      x = y := by
    intro x y hx hy h
    refine h.eq_of_abs_sub_lt ?_
    rw [abs_lt]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hP : IsChordParams a b :=
    ⟨fun j j' h => haa j j' (key _ _ (ha j) (ha j') h),
      fun j j' h => hbb j j' (key _ _ (hb j) (hb j') h),
      fun j j' h => hab j j' (key _ _ (ha j) (hb j') h)⟩
  obtain ⟨κ, hκ⟩ := exists_isSingCurve hP
  exact ⟨hκ.singularLink hP, fun j => ⟨rfl, rfl⟩⟩

/-- Every chord diagram on the circle is the chord diagram of a singular knot in `ℝ³`. -/
theorem exists_chordDiagram_eq (D : OnCircles 1) :
    ∃ (k : ℕ) (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) 1 k),
      K.chordDiagram = D := by
  obtain ⟨m, a, b, ha, hb, haa, hbb, hab, hD⟩ := exists_ofEndpoints_eq_circle D
  obtain ⟨K, hK⟩ := exists_singularLink_branch_eq a b (fun j => ⟨(ha j).1, (ha j).2⟩)
    (fun j => ⟨(hb j).1, (hb j).2⟩) haa hbb hab
  refine ⟨m, K, ?_⟩
  rw [← hD]
  unfold MarkedSingularLink.chordDiagram
  congr 1
  funext j c
  cases c
  · rw [(hK j).2]
    exact Prod.ext rfl ((toIcoMod_eq_self Real.two_pi_pos).2 ⟨(hb j).1, by simpa using (hb j).2⟩)
  · rw [(hK j).1]
    exact Prod.ext rfl ((toIcoMod_eq_self Real.two_pi_pos).2 ⟨(ha j).1, by simpa using (ha j).2⟩)

/-- Every singular link in `ℝ³` has a positive complete resolution: the first branch through
each double point is pushed off the second one in the direction of the cross product of their
velocities. -/
theorem exists_isPositiveResolution {n k : ℕ}
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n k) :
    ∃ T : (Fin k → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      K.IsPositiveResolution T := by
  have hvel : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ),
      velocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ t = deriv γ t := mfderiv_apply_one_eq_deriv
  have hmf : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ),
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ t ≠ 0 ↔ deriv γ t ≠ 0 := by
    intro γ t
    refine ⟨fun h h0 => h ?_, mfderiv_ne_zero_of_deriv_ne_zero⟩
    rw [mfderiv_eq_fderiv, ← toSpanSingleton_deriv, h0, ContinuousLinearMap.toSpanSingleton_zero]
    rfl
  -- the singular link in terms of ordinary derivatives
  have h1 : ∀ i, ContDiff ℝ ∞ (K i) := fun i => contMDiff_iff_contDiff.1 (K.contMDiff i)
  have h2 : ∀ i t, deriv (K i) t ≠ 0 := fun i t => (hmf _ _).1 (K.mfderiv_ne_zero i t)
  have h5 : ∀ j, LinearIndependent ℝ ![deriv (K (K.branch j true).1) (K.branch j true).2,
      deriv (K (K.branch j false).1) (K.branch j false).2] := by
    intro j
    have h := K.transversal j
    simp only [hvel] at h
    exact h
  -- push the first branch off in the direction of the cross product
  have hpos : ∀ j, 0 < tripleProduct (deriv (K (K.branch j true).1) (K.branch j true).2)
      (deriv (K (K.branch j false).1) (K.branch j false).2)
      (cross (deriv (K (K.branch j true).1) (K.branch j true).2)
        (deriv (K (K.branch j false).1) (K.branch j false).2)) :=
    fun j => tripleProduct_cross_pos (h5 j)
  obtain ⟨Γ, hs, h0, himm, heq, hfr⟩ := Pushoff.exists_unfolding h1 h2 K.eq_iff K.branch_injective
    fun j => linearIndependent_of_tripleProduct_ne_zero (hpos j).ne'
  have hwall : ∀ (u : Fin k → ℝ) (j : Fin k),
      deriv (fun s => Γ (Function.update u j s) (K.branch j true).1 (K.branch j true).2) 0 -
        deriv (fun s => Γ (Function.update u j s) (K.branch j false).1 (K.branch j false).2) 0 =
      cross (deriv (K (K.branch j true).1) (K.branch j true).2)
        (deriv (K (K.branch j false).1) (K.branch j false).2) := by
    intro u j
    obtain ⟨-, ht, hf⟩ := hfr u j
    rw [ht, hf, sub_zero]
  have hΓ : K.IsUnfolding Γ := by
    unfold IsUnfolding
    simp only [hvel, hmf, contMDiff_pi_prod_iff_contDiff]
    refine ⟨hs, h0, himm, heq, fun u j _ => ?_⟩
    rw [(hfr u j).1 true, (hfr u j).1 false, hwall u j]
    exact linearIndependent_of_tripleProduct_ne_zero (hpos j).ne'
  have hne : ∀ (ε : Fin k → Bool) (j : Fin k), (if ε j then (1 : ℝ) else -1) ≠ 0 := fun ε j => by
    split_ifs <;> norm_num
  refine ⟨fun ε =>
    { toFun := Γ fun j => if ε j then 1 else -1
      contMDiff' := fun i => (hΓ.1 i).comp (contMDiff_const.prodMk contMDiff_id)
      periodic' := fun i t => (heq _ (i, t + 2 * Real.pi) (i, t)).2 (Or.inl ⟨rfl, 1, by simp⟩)
      mfderiv_ne_zero' := fun i t => hΓ.2.2.1 _ i t
      injective' := fun i j s t h => by
        rcases (heq _ (i, s) (j, t)).1 h with h1 | ⟨l, -, hl, -⟩
        · exact h1
        · exact absurd hl (hne ε l) }, Γ, hΓ, fun u j _ => ?_, fun _ _ _ => rfl⟩
  simp only [hvel]
  rw [(hfr u j).1 true, (hfr u j).1 false, hwall u j]
  exact hpos j

section Symbol

variable {n : ℕ} {A : Type*} [AddCommGroup A]

/-- The symbol of an invariant has at most one value at the chord diagram of a singular link in
`ℝ³`: every singular link has a positive complete resolution, and the value is the alternating
sum over it. -/
theorem isSymbolAt_unique_of_chordDiagram_eq {k : ℕ}
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n k)
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n → A}
    {D : ChordDiagram.OnCircles n} (hD : K.chordDiagram = D) {r r' : A}
    (h : IsSymbolAt v D r) (h' : IsSymbolAt v D r') : r = r' := by
  obtain ⟨T, hT⟩ := exists_isPositiveResolution K
  rw [← h.2 k K T hD hT, ← h'.2 k K T hD hT]

end Symbol

/-- The symbol of a knot invariant has at most one value at every chord diagram on the circle:
every such diagram is the chord diagram of a singular knot. -/
theorem isSymbolAt_unique {A : Type*} [AddCommGroup A]
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A}
    {D : OnCircles 1} {r r' : A} (h : IsSymbolAt v D r) (h' : IsSymbolAt v D r') : r = r' := by
  obtain ⟨k, K, hK⟩ := exists_chordDiagram_eq D
  exact isSymbolAt_unique_of_chordDiagram_eq K hK h h'

end Vassiliev
