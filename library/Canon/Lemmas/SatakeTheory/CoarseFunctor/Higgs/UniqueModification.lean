import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.Modification

/-!
# Frames and the modification singled out by a Higgs field

A Higgs field that is not nilpotent singles out a modification.  This does not depend on the frame
in which the modification is described.

## Main results

* `HopfAlgebra.velocity_mul`
* `HopfAlgebra.IsUniqueModification.exists_eq_mul`
-/

noncomputable section

open AlgebraicGeometry (LoopGroup ArcGroup)
open scoped PowerSeries LaurentSeries

universe u

namespace HopfAlgebra

section Velocity

variable {k H R S : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing S] [Algebra k S]

/-- The velocity of a product. -/
theorem velocity_mul (D : Derivation k R R) (g g' : Points k H R) :
    velocity D (g * g') = velocity D g + tangentAdjoint g (velocity D g') := by
  refine tangentPoint_injective ?_
  rw [tangentPoint_add, tangentPoint_tangentAdjoint, tangentPoint_velocity, tangentPoint_velocity,
    tangentPoint_velocity, map_mul, map_mul]
  group

/-- Velocities are natural for maps that are compatible with the derivations. -/
theorem velocity_map (f : R →ₐ[k] S) {D : Derivation k R R} {D' : Derivation k S S}
    (h : ∀ r, D' (f r) = f (D r)) (g : Points k H R) :
    velocity D' (pointsMap k H f g) = tangentBaseChange f (velocity D g) := by
  have h1 : (flowAlgHom D').comp f = (dualNumberMap f).comp (flowAlgHom D) :=
    AlgHom.ext fun r ↦ TrivSqZeroExt.ext (by simp [dualNumberMap_apply])
      (by simp [dualNumberMap_apply, h])
  have h2 : (inlAlgHom k S).comp f = (dualNumberMap f).comp (inlAlgHom k R) :=
    AlgHom.ext fun r ↦ TrivSqZeroExt.ext (by simp [dualNumberMap_apply])
      (by simp [dualNumberMap_apply])
  refine tangentPoint_injective ?_
  rw [tangentPoint_tangentBaseChange, tangentPoint_velocity, tangentPoint_velocity, map_mul,
    map_inv, pointsMap_pointsMap, pointsMap_pointsMap, pointsMap_pointsMap, pointsMap_pointsMap,
    h1, h2]

end Velocity

variable {k H K : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Field K] [Algebra k K]
  {ι : Type*} {X : Type u} {Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y}
  {b : D.P.Base}

/-- Arcs have integral velocities. -/
theorem exists_integral_eq_velocity (a : ArcGroup k H K) : ∃ v, integral v =
    velocity (LaurentSeries.derivationT k K) (ArcGroup.toLoopGroup k H K a) :=
  ⟨velocity (PowerSeries.derivationT k K) a, (velocity_map _ (fun f ↦ HahnSeries.ext
    (funext fun n ↦ by
      rw [LaurentSeries.derivationT_apply, LaurentSeries.derivative_apply,
        LaurentSeries.hasseDeriv_coeff]
      refine Eq.trans (congrArg (Ring.choose (n + (1 : ℕ)) 1 • ·)
        (PowerSeries.coeff_coe f (n + (1 : ℕ)))) (Eq.trans ?_ (PowerSeries.coeff_coe _ n).symm)
      rw [Ring.choose_one_right]
      obtain hn | hn := lt_or_ge n 0
      · rw [if_pos hn]
        split_ifs with h
        · exact smul_zero _
        · rw [show n + (1 : ℕ) = 0 by omega, zero_smul]
      · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
        rw [if_neg (by omega), if_neg (by omega)]
        refine Eq.trans ?_ (PowerSeries.coeff_derivative f m).symm
        rw [show ((m : ℤ) + (1 : ℕ)).natAbs = m + 1 by omega, zsmul_eq_mul, mul_comm]
        simp)) a).symm⟩

theorem tangentAdjoint_toLoopGroup (a : ArcGroup k H K) (v : tangentSpace k H K⟦X⟧) :
    tangentAdjoint (ArcGroup.toLoopGroup k H K a) (integral v) = integral (tangentAdjoint a v) :=
  (tangentMap_tangentAdjoint _ a v).symm

/-- **The modification singled out by a Higgs field, in another frame.** -/
theorem IsUniqueModification.exists_eq_mul {θ : tangentSpace k H K⸨X⸩ →+ K} {l : Y}
    {c : ArcGroup k H K}
    (hu : IsUniqueModification D b θ l (ArcGroup.toLoopGroup k H K c * (D.power K l)⁻¹))
    {F : Type u} [Field F] [Algebra k F] (j : K →ₐ[k] F) {θ' : tangentSpace k H F⸨X⸩ →+ F}
    (hθ' : IsHiggsForm θ')
    (hj : ∀ v, θ' (tangentBaseChange (LaurentSeries.mapCoeffAlgHom j) v) = j (θ v))
    {e : LoopGroup k H F} {c' : ArcGroup k H F}
    (hc' : ArcGroup.toLoopGroup k H F c' =
      pointsMap k H (LaurentSeries.mapCoeffAlgHom j) (ArcGroup.toLoopGroup k H K c))
    (he : e = ArcGroup.toLoopGroup k H F c' * (D.power F l)⁻¹)
    (h0 : ∀ v, θ' (tangentAdjoint e (integral v)) = 0) {r h q : ArcGroup k H F}
    (hq : ArcGroup.toLoopGroup k H F (r * h) * D.power F l =
      D.power F l * ArcGroup.toLoopGroup k H F q)
    {m : Y} (hm : b.IsDominantCoweight m) (hlm : l - m ∈ b.corootCone) {γ : LoopGroup k H F}
    {h₁ h₂ : ArcGroup k H F} (hγ : γ = ArcGroup.toLoopGroup k H F h₁ * D.power F m *
      ArcGroup.toLoopGroup k H F h₂)
    (hA : ∀ v, θ' (tangentAdjoint (e * ArcGroup.toLoopGroup k H F r * γ) (integral v)) = 0)
    (hB : θ' (tangentAdjoint (e * ArcGroup.toLoopGroup k H F r)
        (velocity (LaurentSeries.derivationT k F) γ)) =
      θ' (tangentAdjoint (e * ArcGroup.toLoopGroup k H F r)
        (velocity (LaurentSeries.derivationT k F)
          (ArcGroup.toLoopGroup k H F h * D.power F l)))) :
    ∃ a, γ = ArcGroup.toLoopGroup k H F h * D.power F l * ArcGroup.toLoopGroup k H F a := by
  have hmul (x : LoopGroup k H F) (v) :
      tangentAdjoint e (tangentAdjoint x v) = tangentAdjoint (e * x) v := by
    rw [tangentAdjoint_mul]
    rfl
  obtain ⟨w, hw⟩ := exists_integral_eq_velocity r
  obtain ⟨w', hw'⟩ := exists_integral_eq_velocity q
  have hr (x : LoopGroup k H F) : θ' (tangentAdjoint e (velocity (LaurentSeries.derivationT k F)
      (ArcGroup.toLoopGroup k H F r * x))) =
        θ' (tangentAdjoint (e * ArcGroup.toLoopGroup k H F r)
          (velocity (LaurentSeries.derivationT k F) x)) := by
    rw [velocity_mul, map_add, map_add, ← hw, h0, zero_add, hmul]
  have hq' : θ' (tangentAdjoint (e * D.power F l) (integral w')) = 0 := by
    rw [he, inv_mul_cancel_right, tangentAdjoint_toLoopGroup, hθ'.integral_eq_zero]
  have he' : pointsMap k H (LaurentSeries.mapCoeffAlgHom j)
      (ArcGroup.toLoopGroup k H K c * (D.power K l)⁻¹) = e := by
    rw [map_mul, map_inv, D.map_power, he, hc']
  have hg : ArcGroup.toLoopGroup k H F (r * h₁) * D.power F m * ArcGroup.toLoopGroup k H F h₂ =
      ArcGroup.toLoopGroup k H F r * γ := by
    rw [hγ, map_mul, mul_assoc, mul_assoc, mul_assoc]
  obtain ⟨a, ha⟩ := hu F _ _ j θ' hθ' hj m (r * h₁) h₂ hm hlm (fun v ↦ by
    rw [he', hg, ← mul_assoc]
    exact hA v) (by
    rw [he', hg, hr, hB, ← hr, ← mul_assoc, ← map_mul, hq, velocity_mul, map_add, map_add, ← hw',
      hmul, hq', add_zero])
  rw [hg] at ha
  refine ⟨q⁻¹ * a, ?_⟩
  have hq₁ : ArcGroup.toLoopGroup k H F h * D.power F l * (ArcGroup.toLoopGroup k H F q)⁻¹ =
      (ArcGroup.toLoopGroup k H F r)⁻¹ * D.power F l := by
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, ← hq, map_mul, mul_assoc, inv_mul_cancel_left]
  rw [map_mul, ha, map_inv, ← mul_assoc, hq₁]
  group

end HopfAlgebra

end
