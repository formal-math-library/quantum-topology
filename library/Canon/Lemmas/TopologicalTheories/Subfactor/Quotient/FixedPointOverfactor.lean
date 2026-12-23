import Canon.Lemmas.SmallIndexSubfactors.FixedPoints.Index

/-!
# Fixed points inside an overfactor

Let a finite group act outerly on a factor `R` of type II₁ and let `R ⊆ M` have scalar relative
commutant. If no nonzero element of `M` intertwines the action of an element other than `1`, the
fixed points have scalar relative commutant in `M`. So the inclusion of the fixed points of `G` in
`M` is an irreducible composite of the fixed point inclusion with `R ⊆ M`.

## Main result

* `FarTopology.Subfactor.isIrreducible_fixedPoints_overfactor`
-/

open Subfactor SmallIndexSubfactors

universe u v

namespace FarTopology.Subfactor

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {R P M : VonNeumannAlgebra H} {G : Type v} [Group G]
  {α : G →* (R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra)}

/-- **The fixed points in an overfactor.** For an outer action on `R` and an irreducible
`R ⊆ M` in which no element other than `1` of the group is implemented, the fixed points of the
group have trivial relative commutant in `M`. -/
theorem isIrreducible_fixedPoints_overfactor [Finite G] (hα : IsOuterAction R α)
    (hR : R.IsIIOneFactor) (hRM : IsIrreducible R M)
    (hno : ∀ g, g ≠ 1 → ∀ x ∈ M,
      (∀ z : R.toStarSubalgebra, x * (z : H →L[ℂ] H) = (α g z : H →L[ℂ] H) * x) → x = 0)
    (hP : IsFixedPointAlgebra R α Set.univ P) : IsIrreducible P M := by
  classical
  have := Fintype.ofFinite G
  refine ⟨fun x hx => hRM.1 (hP.1 hx), fun x hx hx' => ?_⟩
  obtain ⟨n, u, v, huv⟩ := exists_groupCoordinates hα hR
  have huv' : ∀ g h, ∑ i, α g (v i) * α h (u i) = if g = h then 1 else 0 := fun g h => by
    have e := congrArg (α h) (huv (h⁻¹ * g))
    simp only [map_sum, ← action_mul_apply, mul_inv_cancel_left, apply_ite (α h), map_one,
      map_zero, inv_mul_eq_one, map_mul (α h)] at e
    simpa only [eq_comm] using e
  have hfix : ∀ y : R.toStarSubalgebra,
      x * ((∑ h, α h y : R.toStarSubalgebra) : H →L[ℂ] H) =
        ((∑ h, α h y : R.toStarSubalgebra) : H →L[ℂ] H) * x := fun y =>
    (VonNeumannAlgebra.mem_commutant_iff.1 hx' _
      ((hP.2 _).2 fun g _ => action_sum_univ y g)).symm
  let c : G → H →L[ℂ] H := fun g => ∑ i, (α g (v i) : H →L[ℂ] H) * x * (u i : H →L[ℂ] H)
  have hcM : ∀ g, c g ∈ M := fun g =>
    sum_mem fun i _ => mul_mem (mul_mem (hRM.1 (α g (v i)).2) hx) (hRM.1 (u i).2)
  have hexpand : ∀ y : R.toStarSubalgebra, y = ∑ j, (∑ h, α h (y * v j)) * u j := fun y => by
    calc y = ∑ h, α h y * ∑ j, α h (v j) * u j := by simp [huv]
      _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_mul, map_mul, mul_assoc]
        exact Finset.sum_comm
  have hint : ∀ g (z : R.toStarSubalgebra), c g * (z : H →L[ℂ] H) = (α g z : H →L[ℂ] H) * c g := by
    intro g z
    have hcoef : ∀ j, ∑ i, α g (v i) * ∑ h, α h (u i * z * v j) = α g z * α g (v j) := fun j => by
      simp only [Finset.mul_sum, map_mul, ← mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, huv', ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
    let t : Fin n → Fin n → R.toStarSubalgebra := fun i j => ∑ h, α h (u i * z * v j)
    have hzi : ∀ i, (u i : H →L[ℂ] H) * (z : H →L[ℂ] H) =
        ∑ j, (t i j : H →L[ℂ] H) * (u j : H →L[ℂ] H) := fun i => by
      have e := congrArg Subtype.val (hexpand (u i * z))
      simpa only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, t] using e
    have hcoef' : ∀ j, ∑ i, (α g (v i) : H →L[ℂ] H) * (t i j : H →L[ℂ] H) =
        (α g z : H →L[ℂ] H) * (α g (v j) : H →L[ℂ] H) := fun j => by
      have e := congrArg Subtype.val (hcoef j)
      simpa only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, t] using e
    calc c g * (z : H →L[ℂ] H)
        = ∑ i, ∑ j, (α g (v i) : H →L[ℂ] H) * (x * (t i j : H →L[ℂ] H)) * (u j : H →L[ℂ] H) := by
          simp only [c, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_assoc _ (u i : H →L[ℂ] H), hzi, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by simp only [mul_assoc]
      _ = ∑ j, (∑ i, (α g (v i) : H →L[ℂ] H) * (t i j : H →L[ℂ] H)) * x *
            (u j : H →L[ℂ] H) := by
          rw [Finset.sum_comm]
          simp only [t, hfix, Finset.sum_mul, mul_assoc]
      _ = _ := by
          simp only [hcoef', c, Finset.mul_sum, mul_assoc]
  have hsum : ∑ g, c g = x := by
    calc ∑ g, c g
        = ∑ i, ((∑ h, α h (v i) : R.toStarSubalgebra) : H →L[ℂ] H) * x * (u i : H →L[ℂ] H) := by
          simp only [c, AddSubmonoidClass.coe_finsetSum, Finset.sum_mul]
          exact Finset.sum_comm
      _ = x * ((∑ i, (∑ h, α h (v i)) * u i : R.toStarSubalgebra) : H →L[ℂ] H) := by
          simp only [← hfix]
          rw [AddSubmonoidClass.coe_finsetSum, Finset.mul_sum]
          simp only [MulMemClass.coe_mul, mul_assoc]
      _ = x := by
          rw [← show (1 : R.toStarSubalgebra) = ∑ i, (∑ h, α h (v i)) * u i by
            simpa only [one_mul] using hexpand 1, OneMemClass.coe_one, mul_one]
  obtain ⟨r, hr⟩ := hRM.2 (c 1) (hcM 1) (VonNeumannAlgebra.mem_commutant_iff.2 fun z hz => by
    have e := hint 1 ⟨z, hz⟩
    rw [action_one_apply] at e
    exact e.symm)
  refine ⟨r, ?_⟩
  rw [← hsum, Finset.sum_eq_single 1 (fun g _ hg => hno g hg _ (hcM g) (hint g))
    (fun h => absurd (Finset.mem_univ _) h), hr]

end FarTopology.Subfactor
