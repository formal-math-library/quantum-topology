/-
Graded bases made, up to signs, of the coordinates of residual fields.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.FibreIntegral.Coordinates
import Canon.Lemmas.FieldTheory.BVBFV.TorsionHalfDensity
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.BasisBerezinian

/-!
# Coordinates as members of graded bases

The basis vectors of coordinates are, up to sign, the members of a basis made of dual classes, at
which a torsion half-density is the phase times the torsion.  Vectors naming the members of a
graded basis up to sign have the coefficients of that basis as coordinates, up to the same signs.

## Main results

* `QuantisationTheory.BVBFV.GluedState.exists_signedEquiv`: naming the members.
* `QuantisationTheory.BVBFV.GluedState.exists_readingEquiv`: the coordinates.
* `QuantisationTheory.BVBFV.GluedState.exists_torsionBasis`: the basis of the coordinates.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical
open Module BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.GluedState

section General

variable {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)] {s : Finset ℤ}
  {Y : Type} [Fintype Y] {v : Y → Σ g, V g} (a : GradedBasis V)

/-- A member of a basis is, up to sign, one member only. -/
theorem eq_of_smul_member_eq {g g' : ℤ} {j : Fin (finrank ℝ (V g))}
    {j' : Fin (finrank ℝ (V g'))} {e e' : ℝ} (he : |e| = 1)
    (h : (⟨g, e • a g j⟩ : Σ g, V g) = ⟨g', e' • a g' j'⟩) :
    (⟨g, j⟩ : Σ g, Fin (finrank ℝ (V g))) = ⟨g', j'⟩ := by
  obtain ⟨rfl, h'⟩ := Sigma.mk.inj h
  by_contra hne
  have h1 := congrArg (fun x => (a g).repr x j) (eq_of_heq h')
  have hj : j' ≠ j := fun e => hne (by rw [e])
  simp [hj] at h1
  simp [h1] at he

/-- **Vectors among which every member is found up to sign name the members**, when there are
as many. -/
theorem exists_signedEquiv
    (hsurj : ∀ (g : s) (j : Fin (finrank ℝ (V g.1))),
      ∃ y e, |e| = (1 : ℝ) ∧ v y = ⟨g.1, e • a g.1 j⟩)
    (hcard : Fintype.card Y = Fintype.card (BasisIndex V s)) :
    ∃ (η : Y ≃ BasisIndex V s) (ε : Y → ℝ), (∀ y, |ε y| = 1) ∧
      ∀ y, v y = ⟨(η y).1.1, ε y • a (η y).1.1 (η y).2⟩ := by
  choose f e he hf using fun x : BasisIndex V s => hsurj x.1 x.2
  have hinj : Function.Injective f := fun x x' h => by
    have h' := eq_of_smul_member_eq a (he x) ((hf x).symm.trans ((congrArg v h).trans (hf x')))
    obtain ⟨⟨g, hg⟩, j⟩ := x
    obtain ⟨⟨g', hg'⟩, j'⟩ := x'
    obtain ⟨rfl, hj⟩ := Sigma.mk.inj h'
    obtain rfl := eq_of_heq hj
    rfl
  let F := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hcard.symm⟩)
  refine ⟨F.symm, fun y => e (F.symm y), fun y => he _, fun y => ?_⟩
  rw [← hf]
  exact congrArg v (F.apply_symm_apply y).symm

/-- **Coordinates dual to vectors that are members up to sign read the coefficients of the
members**, up to the same sign. -/
theorem exists_readingEquiv {r : Y → ∀ g, V g →ₗ[ℝ] ℝ}
    (hr : ∀ y y', r y (v y').1 (v y').2 = if y = y' then 1 else 0)
    (hmem : ∀ y, ∃ (g : s) (j : Fin (finrank ℝ (V g.1))) (e : ℝ),
      |e| = 1 ∧ v y = ⟨g.1, e • a g.1 j⟩)
    (hsurj : ∀ (g : s) (j : Fin (finrank ℝ (V g.1))),
      ∃ y e, |e| = (1 : ℝ) ∧ v y = ⟨g.1, e • a g.1 j⟩) :
    ∃ (η : Y ≃ BasisIndex V s) (ε : Y → ℝ), (∀ y, |ε y| = 1) ∧
      (∀ y, v y = ⟨(η y).1.1, ε y • a (η y).1.1 (η y).2⟩) ∧
      ∀ (w : GradedBasis V) (y : Y) (z : BasisIndex V s),
        r y z.1.1 (w z.1.1 z.2) = ε y * basisMatrix a w s z (η y) := by
  choose g j e he hv using hmem
  have hinj : Function.Injective fun y => (⟨g y, j y⟩ : BasisIndex V s) := fun y y' h => by
    have key : ∀ (p p' : BasisIndex V s), p = p' → ∀ c c' : ℝ, |c'| = 1 →
        ∀ x x' : Σ g, V g, x = ⟨p.1.1, c • a p.1.1 p.2⟩ → x' = ⟨p'.1.1, c' • a p'.1.1 p'.2⟩ →
          ∀ L : ∀ g, V g →ₗ[ℝ] ℝ, L x'.1 x'.2 = 0 → L x.1 x.2 = 0 := by
      rintro p _ rfl c c' hc' x x' rfl rfl L h0
      have hne : c' ≠ 0 := fun h => by simp [h] at hc'
      simp only [map_smul, smul_eq_mul] at h0 ⊢
      rw [(mul_eq_zero.1 h0).resolve_left hne, mul_zero]
    by_contra hne
    have h0 : r y (v y').1 (v y').2 = 0 := by rw [hr, if_neg hne]
    have h1 := key _ _ h (e y) (e y') (he y') _ _ (hv y) (hv y') (r y) h0
    simp [hr] at h1
  have hsurj' : Function.Surjective fun y => (⟨g y, j y⟩ : BasisIndex V s) := fun z => by
    obtain ⟨y, c, hc, hy⟩ := hsurj z.1 z.2
    refine ⟨y, ?_⟩
    have h := eq_of_smul_member_eq a (he y) ((hv y).symm.trans hy)
    obtain ⟨⟨g', hg'⟩, j'⟩ := z
    obtain ⟨h1, h2⟩ := Sigma.mk.inj h
    obtain rfl : g' = (g y).1 := h1.symm
    obtain rfl := eq_of_heq h2
    rfl
  obtain ⟨η, ε, hε, hη⟩ := exists_signedEquiv a hsurj
    (Fintype.card_of_bijective ⟨hinj, hsurj'⟩)
  refine ⟨η, ε, hε, hη, fun w y z => ?_⟩
  obtain ⟨k, i⟩ := z
  have hLG : ∀ i' : Fin (finrank ℝ (V k.1)), r y k.1 (a k.1 i') =
      if η y = ⟨k, i'⟩ then ε y else 0 := by
    intro i'
    obtain ⟨y', hy'⟩ := η.surjective ⟨k, i'⟩
    have h := hr y y'
    rw [hη y', hy'] at h
    simp only [map_smul, smul_eq_mul] at h
    by_cases hyy : y = y'
    · subst hyy
      rw [if_pos rfl] at h
      rw [if_pos hy']
      have hsq : ε y * ε y = 1 := by rw [← abs_mul_abs_self, hε, one_mul]
      linear_combination ε y * h - r y k.1 (a k.1 i') * hsq
    · rw [if_neg hyy] at h
      rw [if_neg fun e => hyy (η.injective (e.trans hy'.symm))]
      exact (mul_eq_zero.1 h).resolve_left fun h0 => by simpa [h0] using hε y'
  rw [← (a k.1).sum_repr (w k.1 i), map_sum]
  simp only [map_smul, smul_eq_mul, hLG]
  obtain ⟨k', i'⟩ := η y
  rw [basisMatrix]
  by_cases hk : k = k'
  · subst hk
    rw [Matrix.blockDiagonal'_apply_eq, Matrix.transpose_apply, Basis.toMatrix_apply,
      Finset.sum_eq_single i' (fun i'' _ hne => by
        rw [if_neg fun e : (⟨k, i'⟩ : BasisIndex V s) = ⟨k, i''⟩ =>
          hne (eq_of_heq (Sigma.mk.inj e).2).symm, mul_zero]) (by simp),
      if_pos rfl, mul_comm]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hk, mul_zero]
    exact Finset.sum_eq_zero fun i'' _ => by
      rw [if_neg fun e => hk (Sigma.mk.inj e).1.symm, mul_zero]

end General

variable {n : ℕ} {P : PolarisedManifold n} {gf : GaugeFixing P} (c : ResidualBases gf)

/-- **The coordinates make, up to sign, a basis at which the torsion half-density is the phase
times the torsion.** -/
theorem exists_torsionBasis {k : ℕ → ℕ}
    {h : ∀ p, Basis (Fin (k p)) ℝ (P.cohomologyA p)} {t : ℝ}
    (hk : ∀ p : Fin (n + 2), ∃ e : k p = c.rank p, ∀ j, h p j = c.basisA p (Fin.cast e j))
    (ht : IsRelativeTorsion P h t) :
    ∃ a : GradedBasis (ResidualFields P),
      (∀ y, ∃ g j e, |e| = (1 : ℝ) ∧ c.coordinateVector y = ⟨g, e • a g j⟩) ∧
      (∀ g j, ∃ y e, |e| = (1 : ℝ) ∧ c.coordinateVector y = ⟨g, e • a g j⟩) ∧
      ∀ ħ : ℝ, ∃ T, IsTorsionHalfDensity P ħ T ∧ T a = phase (n + 1) ħ k * t := by
  choose e he using hk
  let sg : ℕ → ℝ := fun p => (-1) ^ (1 + n * (1 + p))
  have hsg : ∀ p, |sg p| = 1 := fun p => abs_neg_one_pow _
  let hB : ∀ p, Fin (k p) → P.cohomologyB (n + 1 - p) := fun p i =>
    if hp : p < n + 2 then sg p • c.basisB ⟨p, hp⟩ (Fin.cast (e ⟨p, hp⟩) i) else 0
  have hBp : ∀ (p : Fin (n + 2)) i, hB p i = sg p • c.basisB p (Fin.cast (e p) i) :=
    fun p i => dif_pos p.2
  have hdual : IsDualClasses P h hB := by
    intro p hp i j
    obtain ⟨p, rfl⟩ : ∃ q : Fin (n + 2), (q : ℕ) = p := ⟨⟨p, by omega⟩, rfl⟩
    rw [residualPairing_residualB_residualA P hp, hBp, he, LinearMap.smul_apply,
      LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
      show classPairing P (p : ℕ) (n + 1 - p) (c.basisB p (Fin.cast (e p) i))
          (c.basisA p (Fin.cast (e p) j)) = if i = j then 1 else 0 from ?_]
    · simp only [smul_eq_mul, sg, ← mul_assoc, ← pow_add, ← two_mul]
      simp [pow_mul]
    · refine Eq.trans ?_ ((c.duality p (Fin.cast (e p) i) (Fin.cast (e p) j)).trans ?_)
      · rw [← classPairing_apply, gf.classB_repB, gf.classA_repA]
      · simp [Fin.ext_iff]
  obtain ⟨a, ha⟩ := exists_isMadeOf hdual
  have hA : ∀ (p : Fin (n + 2)) i,
      (⟨1 - ((p : ℕ) : ℤ), residualA P p (h p i)⟩ : Σ g, ResidualFields P g) =
        c.coordinateVector (true, ⟨p, Fin.cast (e p) i⟩) := fun p i => by
    rw [he]
    rfl
  have hB' : ∀ (p : Fin (n + 2)) i,
      c.coordinateVector (false, ⟨p, Fin.cast (e p) i⟩) =
        ⟨(n : ℤ) - 1 - (n + 1 - (p : ℕ) : ℕ), sg p • residualB P (n + 1 - p) (hB p i)⟩ :=
    fun p i => by
      rw [hBp, map_smul, smul_smul, ← abs_mul_abs_self, hsg, one_mul, one_smul]
      rfl
  refine ⟨a, fun y => ?_, fun g j => ?_, fun ħ => ?_⟩
  · obtain ⟨_ | _, p, j⟩ := y <;> obtain ⟨i, rfl⟩ : ∃ i, j = Fin.cast (e p) i :=
      ⟨Fin.cast (e p).symm j, by simp⟩
    · obtain ⟨i', hi'⟩ := (ha _ (residualB P (n + 1 - p) (hB p i))).2
        (.inr ⟨p, by omega, i, rfl⟩)
      exact ⟨_, i', sg p, hsg p, by rw [hB', hi']⟩
    · obtain ⟨i', hi'⟩ := (ha _ (residualA P p (h p i))).2 (.inl ⟨p, by omega, i, rfl⟩)
      exact ⟨_, i', 1, abs_one, by rw [← hA, hi', one_smul]⟩
  · rcases (ha g (a g j)).1 ⟨j, rfl⟩ with ⟨p, hp, i, hi⟩ | ⟨p, hp, i, hi⟩
    · obtain ⟨p, rfl⟩ : ∃ q : Fin (n + 2), (q : ℕ) = p := ⟨⟨p, by omega⟩, rfl⟩
      exact ⟨_, 1, abs_one, by rw [← hA p i, ← hi, one_smul]⟩
    · obtain ⟨p, rfl⟩ : ∃ q : Fin (n + 2), (q : ℕ) = p := ⟨⟨p, by omega⟩, rfl⟩
      refine ⟨(false, ⟨p, Fin.cast (e p) i⟩), sg p, hsg p, ?_⟩
      obtain ⟨rfl, hv⟩ := Sigma.mk.inj hi
      rw [hB', eq_of_heq hv]
  · obtain ⟨T₀, Z, hcl, hcov, -⟩ := id ht
    obtain ⟨T, hT⟩ := exists_isTorsionHalfDensity_of_triangulation (ħ := ħ) hcl hcov
    exact ⟨T, hT, hT.apply_eq hdual ha ht⟩

end QuantisationTheory.BVBFV.GluedState

end
