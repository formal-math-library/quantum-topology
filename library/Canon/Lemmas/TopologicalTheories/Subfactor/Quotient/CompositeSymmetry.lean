import Canon.Lemmas.TopologicalTheories.Subfactor.Quotient.SymmetryFree
import Canon.Lemmas.SmallIndexSubfactors.FixedPoints.Index

/-!
# Symmetries of a composite with a fixed point inclusion

Let a finite group act outerly on `R` and let `R ⊆ M` be irreducible with no element other than `1`
of the group implemented in `M`. An automorphism of `M` that fixes the fixed points restricts to
`R` as an element of the group. If none but `1` extends and the index of `R` in `M` is below `3`
and not `2`, the automorphism is the identity.

## Main results

* `FarTopology.Subfactor.exists_restrict_eq_action`
* `FarTopology.Subfactor.eq_self_of_fixes_fixedPoints`
-/

open Subfactor SmallIndexSubfactors
open VonNeumannAlgebra (jonesIndex)

universe u v

namespace FarTopology.Subfactor

section Coordinates

variable {A : Type*} {C : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [Ring C] [StarRing C]
  [Algebra ℂ C] [StarModule ℂ C] {G : Type v} [Group G] [Fintype G] [DecidableEq G]

/-- With coordinates for an action on an irreducible subalgebra in which no element other than `1`
is implemented, an automorphism of the larger algebra fixing the sums over the group undoes an
element of it. -/
theorem exists_comp_eq_of_coordinates (ι : A →⋆ₐ[ℂ] C) (θ : C ≃⋆ₐ[ℂ] C)
    (α : G →* (A ≃⋆ₐ[ℂ] A)) {n : ℕ} {u v : Fin n → A}
    (huv : ∀ g, ∑ i, α g (v i) * u i = if g = 1 then 1 else 0)
    (hfix : ∀ y, θ (ι (∑ h, α h y)) = ι (∑ h, α h y))
    (hno : ∀ g, g ≠ 1 → ∀ x : C, (∀ z, x * ι z = ι (α g z) * x) → x = 0)
    (hirr : ∀ x : C, (∀ z, ι z * x = x * ι z) → ∃ l : ℂ, x = l • 1) :
    ∃ g, ∀ z, θ (ι (α g z)) = ι z := by
  have hmul : ∀ g h x, α (g * h) x = α g (α h x) := fun g h x => by rw [map_mul]; rfl
  have hone : ∀ x, α 1 x = x := fun x => by rw [map_one]; rfl
  have huv' : ∀ g h, ∑ i, α g (v i) * α h (u i) = if g = h then 1 else 0 := fun g h => by
    have e := congrArg (α h) (huv (h⁻¹ * g))
    simp only [map_sum, ← hmul, mul_inv_cancel_left, apply_ite (α h), map_one, map_zero,
      inv_mul_eq_one, map_mul (α h)] at e
    simpa only [eq_comm] using e
  let c : G → C := fun g => ∑ i, θ (ι (α g (v i))) * ι (u i)
  have hexpand : ∀ y : A, y = ∑ j, (∑ h, α h (y * v j)) * u j := fun y => by
    calc y = ∑ h, α h y * ∑ j, α h (v j) * u j := by simp [huv]
      _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_mul, map_mul, mul_assoc]
        exact Finset.sum_comm
  have hint : ∀ g z, c g * ι z = θ (ι (α g z)) * c g := fun g z => by
    have hcoef : ∀ j, ∑ i, α g (v i) * ∑ h, α h (u i * z * v j) = α g z * α g (v j) := fun j => by
      simp only [Finset.mul_sum, map_mul, ← mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, huv', ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
    calc c g * ι z = ∑ i, θ (ι (α g (v i))) * ι (u i * z) := by
          simp only [c, Finset.sum_mul, map_mul, mul_assoc]
      _ = ∑ i, ∑ j, θ (ι (α g (v i) * ∑ h, α h (u i * z * v j))) * ι (u j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          conv_lhs => rw [hexpand (u i * z), map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, map_mul, map_mul, hfix, ← mul_assoc]
      _ = ∑ j, θ (ι (α g z * α g (v j))) * ι (u j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_mul, ← map_sum θ, ← map_sum ι, hcoef]
      _ = _ := by simp only [c, Finset.mul_sum, map_mul, mul_assoc]
  have hsum : ∑ g, c g = 1 := by
    calc ∑ g, c g = ∑ i, θ (ι (∑ g, α g (v i))) * ι (u i) := by
          simp only [c, map_sum, Finset.sum_mul]
          exact Finset.sum_comm
      _ = ι (∑ i, (∑ g, α g (v i)) * u i) := by
          rw [map_sum ι]
          exact Finset.sum_congr rfl fun i _ => by rw [map_mul, hfix]
      _ = 1 := by
          rw [← show (1 : A) = ∑ i, (∑ h, α h (v i)) * u i by
            simpa only [one_mul] using hexpand 1, map_one]
  have hintStar : ∀ g z, ι z * star (c g) = star (c g) * θ (ι (α g z)) := fun g z => by
    have e := congrArg star (hint g (star z))
    rwa [star_mul, star_mul, ← map_star ι, star_star, ← map_star θ, ← map_star ι,
      ← map_star (α g), star_star] at e
  have horth : ∀ g k, g ≠ k → star (c g) * c k = 0 := fun g k hgk => by
    refine hno (g⁻¹ * k) (by rwa [Ne, inv_mul_eq_one]) _ fun z => ?_
    rw [mul_assoc, hint, ← mul_assoc, ← mul_assoc, hintStar, ← hmul, mul_inv_cancel_left]
  have hsa : ∀ g, star (c g) = star (c g) * c g := fun g => by
    calc star (c g) = star (c g) * ∑ k, c k := by rw [hsum, mul_one]
      _ = star (c g) * c g := by
        rw [Finset.mul_sum]
        exact Finset.sum_eq_single g (fun k _ hk => horth g k (Ne.symm hk))
          (fun h => absurd (Finset.mem_univ g) h)
  have hscal : ∀ g, ∃ l : ℂ, c g = l • 1 := fun g => by
    obtain ⟨l, hl⟩ := hirr (star (c g) * c g) fun z => by
      rw [← mul_assoc, hintStar, mul_assoc, ← hint, mul_assoc]
    refine ⟨star l, ?_⟩
    have e := congrArg star ((hsa g).trans hl)
    rwa [star_star, star_smul, star_one] at e
  rcases subsingleton_or_nontrivial C with _ | _
  · exact ⟨1, fun z => Subsingleton.elim _ _⟩
  obtain ⟨g, hg⟩ : ∃ g, c g ≠ 0 := by
    by_contra hc
    push Not at hc
    simp only [hc, Finset.sum_const_zero] at hsum
    exact zero_ne_one hsum
  refine ⟨g, fun z => ?_⟩
  obtain ⟨l, hl⟩ := hscal g
  have hl0 : l ≠ 0 := fun e => hg (by rw [hl, e, zero_smul])
  have e := hint g z
  rw [hl, smul_mul_assoc, one_mul, mul_smul_comm, mul_one] at e
  have e' := congrArg (l⁻¹ • ·) e
  simp only [smul_smul, inv_mul_cancel₀ hl0, one_smul] at e'
  exact e'.symm

end Coordinates

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {R P M : VonNeumannAlgebra H} {G : Type v} [Group G] [Finite G]
  {α : G →* (R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra)}
  (hα : IsOuterAction R α) (hR : R.IsIIOneFactor) (hRM : IsIrreducible R M)
  (hno : ∀ g, g ≠ 1 → ∀ x ∈ M,
    (∀ z : R.toStarSubalgebra, x * (z : H →L[ℂ] H) = (α g z : H →L[ℂ] H) * x) → x = 0)
  (hP : IsFixedPointAlgebra R α Set.univ P)
  (θ : M.toStarSubalgebra ≃⋆ₐ[ℂ] M.toStarSubalgebra)
  (hθ : ∀ x : M.toStarSubalgebra, (x : H →L[ℂ] H) ∈ P → θ x = x)
include hα hR hRM hno hP hθ

/-- An automorphism fixing the fixed points undoes the action of an element of the group. -/
theorem exists_restrict_eq_action :
    ∃ g, ∀ z : R.toStarSubalgebra, (θ ⟨α g z, hRM.1 (α g z).2⟩ : H →L[ℂ] H) = z := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨n, u, v, huv⟩ := exists_groupCoordinates hα hR
  obtain ⟨g, hg⟩ := exists_comp_eq_of_coordinates (StarSubalgebra.inclusion hRM.1) θ α huv
    (fun y => hθ _ ((hP.2 _).2 fun g _ => action_sum_univ y g))
    (fun g hg x hx => Subtype.ext (hno g hg _ x.2 fun z => congrArg Subtype.val (hx z)))
    fun x hx => by
      obtain ⟨l, hl⟩ := hRM.2 _ x.2 (VonNeumannAlgebra.mem_commutant_iff.2 fun z hz =>
        congrArg Subtype.val (hx ⟨z, hz⟩))
      exact ⟨l, Subtype.ext hl⟩
  exact ⟨g, fun z => congrArg Subtype.val (hg z)⟩

/-- **No symmetries of the composite.** If no element other than `1` extends to `M` and the index
of `R` in `M` is below `3` and not `2`, only the identity fixes the fixed points. -/
theorem eq_self_of_fixes_fixedPoints (hM : M.IsIIOneFactor)
    (hext : ∀ g, g ≠ 1 → ∀ φ : M.toStarSubalgebra ≃⋆ₐ[ℂ] M.toStarSubalgebra,
      (∀ z : R.toStarSubalgebra, (φ ⟨z, hRM.1 z.2⟩ : H →L[ℂ] H) = α g z) → False)
    {r : ℝ} (hr : 1 < r) (hr3 : r < 3) (hr2 : r ≠ 2) (hidx : jonesIndex R M = ENNReal.ofReal r)
    (x : M.toStarSubalgebra) : θ x = x := by
  obtain ⟨g, hg⟩ := exists_restrict_eq_action hα hR hRM hno hP θ hθ
  have hg1 : g = 1 := by
    by_contra hne
    refine hext g⁻¹ (by rwa [Ne, inv_eq_one]) θ fun z => ?_
    have e := hg (α g⁻¹ z)
    rwa [show α g (α g⁻¹ z) = z by rw [← action_mul_apply, mul_inv_cancel, action_one_apply]] at e
  subst hg1
  refine eq_self_of_fixes_bottom hR hM hRM hr hr3 hr2 hidx θ (fun y hy => Subtype.ext ?_) x
  simpa only [action_one_apply] using hg ⟨y, hy⟩

end FarTopology.Subfactor
