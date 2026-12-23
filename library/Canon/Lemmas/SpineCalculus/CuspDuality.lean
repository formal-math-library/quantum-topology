/-
Poincaré duality on the cusp triangulations of an ideal triangulation.
-/
import Canon.Lemmas.SpineCalculus.CuspPairing
import Canon.Lemmas.SpineCalculus.ShapePairing
import Canon.Lemmas.SpineCalculus.Peripheral.CycleLaws
import Canon.Lemmas.ThreeDIndex.Homology.CuspDarts
import Canon.Lemmas.ThreeDIndex.EssentialRep

/-!
# Duality on the cusps

A cycle `φ` of fluxes and weights `w` of the corners whose flux is again a cycle pair to the sum
of `φ t a b * w t a b`.  This is twice the intersection number of the two cycles, up to sign.  It
is even, it vanishes on boundaries, it is non-degenerate on the peripheral homology and half of it
is unimodular; the cusps need not be tori and may be several.

## Main results

* `SpineCalculus.mem_peripheralBoundaries_of_sum_mul_eq_zero`: non-degeneracy.
* `SpineCalculus.exists_weight_sum_mul_eq_two_mul`: unimodularity.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- Corner weights read at the wedges. -/
def wedgeWeight (w : T.Tet → Fin 4 → Fin 4 → ℤ) (s : T.Wedge) : ℤ :=
  w s.1 (s.2.1 0) (s.2.1 1)

/-- Every weight of wedges comes from weights of corners. -/
theorem wedgeWeight_surjective (g : T.Wedge → ℤ) : ∃ w, wedgeWeight w = g := by
  classical
  let e := Equiv.ofBijective _ (Wedge.corner_bijective T)
  refine ⟨fun t a c => if h : a ≠ c then g (e.symm ⟨(t, a, c), h⟩) else 0, funext fun s => ?_⟩
  rw [wedgeWeight, dif_pos (s.2.1.injective.ne (by decide : (0 : Fin 4) ≠ 1))]
  exact congrArg g (e.symm_apply_apply s)

/-- The flux of wedge weights is the side flux of the corner weights. -/
theorem sideFluxMap_wedgeWeight (h : T.IsOrientedIdeal) (w : T.Tet → Fin 4 → Fin 4 → ℤ)
    (s : T.Wedge) : sideFluxMap (cuspDarts h) (wedgeWeight w) s =
      T.sideFlux w s.1 (s.2.1 0) (s.2.1 1) := by
  rw [sideFlux_eq w s.1 s.2.1 s.2.2, sideFluxMap_apply]
  simp [wedgeWeight, cuspDarts, turnWedge, Perm.mul_apply]

/-- Closed wedge weights are those with a cycle as side flux. -/
theorem wedgeWeight_mem_closedWeights_iff (h : T.IsOrientedIdeal)
    (w : T.Tet → Fin 4 → Fin 4 → ℤ) :
    wedgeWeight w ∈ closedWeights (cuspDarts h) ↔ T.sideFlux w ∈ T.peripheralCycles := by
  simp only [mem_closedWeights_iff, sideFluxMap_wedgeWeight]
  constructor
  · intro hc
    refine peripheralCycle_of_laws (sideFlux_self w) (sum_sideFlux w) (fun f a ha => ?_)
      fun t a _ hta => absurd (h.1 t a) hta
    obtain ⟨π, hπ, rfl, hb⟩ := exists_even_ordering a _ ha
    have := hc ((T.side (f, false)).1, ⟨π, hπ⟩)
    simpa [cuspDarts, crossWedge, hb, neighbourSide_side_false, gluingPerm_side_false,
      Perm.mul_apply, T.perm_apex, show swap (2 : Fin 4) 3 0 = 0 by decide,
      show swap (2 : Fin 4) 3 1 = 1 by decide] using this
  · intro hw ⟨t, π, hπ⟩
    obtain ⟨f, β, hf⟩ := T.exists_side_eq (t, π 1)
    obtain ⟨rfl, hb⟩ : (T.side (f, β)).1 = t ∧ (T.side (f, β)).2 = π 1 := by simp [hf]
    have h01 : π 0 ≠ π 1 := π.injective.ne (by decide)
    cases β
    · have := peripheralCycle_glue hw f (a := π 0) (hb ▸ h01)
      simpa [cuspDarts, crossWedge, ← hb, neighbourSide_side_false, gluingPerm_side_false,
        Perm.mul_apply, T.perm_apex, show swap (2 : Fin 4) 3 0 = 0 by decide,
        show swap (2 : Fin 4) 3 1 = 1 by decide] using this
    · have hne : (T.perm f).symm (π 0) ≠ (T.side (f, false)).2 := by
        rw [Ne, Equiv.symm_apply_eq, T.perm_apex, hb]
        exact h01
      have hg := peripheralCycle_glue hw f hne
      rw [Equiv.apply_symm_apply] at hg
      have hapex : (T.perm f).symm (T.side (f, true)).2 = (T.side (f, false)).2 := by
        rw [Equiv.symm_apply_eq, T.perm_apex]
      simp [cuspDarts, crossWedge, ← hb, neighbourSide_side_true, gluingPerm_side_true,
        Perm.mul_apply, hapex, hg, show swap (2 : Fin 4) 3 0 = 0 by decide,
        show swap (2 : Fin 4) 3 1 = 1 by decide]

/-- The pairing of wedge weights is the sum over all sides of weight times flux. -/
theorem cuspPairing_wedgeWeight (h : T.IsOrientedIdeal) (w w' : T.Tet → Fin 4 → Fin 4 → ℤ) :
    cuspPairing (cuspDarts h) (wedgeWeight w) (wedgeWeight w') =
      ∑ t, ∑ a, ∑ b, w t a b * T.sideFlux w' t a b := by
  classical
  simp only [cuspPairing_apply, sideFluxMap_wedgeWeight]
  calc ∑ s : T.Wedge, wedgeWeight w s * T.sideFlux w' s.1 (s.2.1 0) (s.2.1 1)
      = ∑ x : T.Corner, w x.1.1 x.1.2.1 x.1.2.2 * T.sideFlux w' x.1.1 x.1.2.1 x.1.2.2 :=
        Fintype.sum_bijective _ (Wedge.corner_bijective T) _ _ fun _ => rfl
    _ = ∑ x ∈ ({x | x.2.1 ≠ x.2.2} : Finset (T.Tet × Fin 4 × Fin 4)),
          w x.1 x.2.1 x.2.2 * T.sideFlux w' x.1 x.2.1 x.2.2 :=
        (Finset.sum_subtype _ (by simp) fun x : T.Tet × Fin 4 × Fin 4 =>
          w x.1 x.2.1 x.2.2 * T.sideFlux w' x.1 x.2.1 x.2.2).symm
    _ = ∑ x : T.Tet × Fin 4 × Fin 4, w x.1 x.2.1 x.2.2 * T.sideFlux w' x.1 x.2.1 x.2.2 := by
        refine Finset.sum_subset (subset_univ _) fun x _ hx => ?_
        simp only [mem_filter, mem_univ, true_and, not_not] at hx
        rw [← hx, sideFlux_self, mul_zero]
    _ = _ := by simp only [Fintype.sum_prod_type]

/-- Every cycle is the side flux of corner weights. -/
theorem exists_sideFlux_eq {φ : T.Tet → Fin 4 → Fin 4 → ℤ} (hφ : φ ∈ T.peripheralCycles) :
    ∃ v, T.sideFlux v = φ := by
  refine ⟨coherentTurning φ, funext fun t => funext fun a => funext fun b => ?_⟩
  by_cases hab : a = b
  · subst hab
    rw [peripheralCycle_self hφ, sideFlux_self]
  · obtain ⟨π, hπ, rfl, rfl⟩ := exists_even_ordering a b hab
    rw [sideFlux_eq _ t π hπ]
    exact (coherentTurning_side hφ t π hπ).1

/-- Exchanging the two cycles changes the sign of the pairing. -/
theorem sum_mul_sideFlux_comm (h : T.IsOrientedIdeal) (w w' : T.Tet → Fin 4 → Fin 4 → ℤ) :
    ∑ t, ∑ a, ∑ b, w t a b * T.sideFlux w' t a b =
      -∑ t, ∑ a, ∑ b, w' t a b * T.sideFlux w t a b := by
  rw [← cuspPairing_wedgeWeight h, ← cuspPairing_wedgeWeight h, cuspPairing_comm]

/-- Boundaries pair to zero with weights whose flux is a cycle. -/
theorem sum_mul_eq_zero_of_mem_peripheralBoundaries (h : T.IsOrientedIdeal)
    {φ w : T.Tet → Fin 4 → Fin 4 → ℤ} (hφ : φ ∈ T.peripheralBoundaries)
    (hw : T.sideFlux w ∈ T.peripheralCycles) : ∑ t, ∑ a, ∑ b, φ t a b * w t a b = 0 := by
  obtain ⟨u, rfl⟩ := hφ
  have hu : wedgeWeight (T.vertexWeight u) = fun s => u ((cuspDarts h).vert s) :=
    funext fun s => dif_pos (s.2.1.injective.ne (by decide : (0 : Fin 4) ≠ 1))
  have h' := cuspPairing_comp_vert (K := cuspDarts h) u
    ((wedgeWeight_mem_closedWeights_iff h w).2 hw)
  rw [← hu, cuspPairing_comm, neg_eq_zero, cuspPairing_wedgeWeight] at h'
  simpa only [mul_comm] using h'

/-- A cycle pairs evenly with weights whose flux is a cycle. -/
theorem two_dvd_sum_mul (h : T.IsOrientedIdeal) {φ w : T.Tet → Fin 4 → Fin 4 → ℤ}
    (hφ : φ ∈ T.peripheralCycles) (hw : T.sideFlux w ∈ T.peripheralCycles) :
    (2 : ℤ) ∣ ∑ t, ∑ a, ∑ b, φ t a b * w t a b := by
  obtain ⟨v, rfl⟩ := exists_sideFlux_eq hφ
  have h' := two_dvd_cuspPairing ((wedgeWeight_mem_closedWeights_iff h w).2 hw)
    ((wedgeWeight_mem_closedWeights_iff h v).2 hφ)
  rw [cuspPairing_wedgeWeight] at h'
  simpa only [mul_comm] using h'

/-- **Non-degeneracy:** a cycle that pairs to zero with all weights of cyclic flux is a
boundary. -/
theorem mem_peripheralBoundaries_of_sum_mul_eq_zero (h : T.IsOrientedIdeal)
    {φ : T.Tet → Fin 4 → Fin 4 → ℤ} (hφ : φ ∈ T.peripheralCycles)
    (h0 : ∀ w, T.sideFlux w ∈ T.peripheralCycles → ∑ t, ∑ a, ∑ b, φ t a b * w t a b = 0) :
    φ ∈ T.peripheralBoundaries := by
  classical
  obtain ⟨v, rfl⟩ := exists_sideFlux_eq hφ
  obtain ⟨u, κ, huκ⟩ := exists_eq_add_of_cuspPairing_eq_zero
    ((wedgeWeight_mem_closedWeights_iff h v).2 hφ) fun g hg => by
      obtain ⟨w, rfl⟩ := wedgeWeight_surjective g
      rw [cuspPairing_wedgeWeight]
      simpa only [mul_comm] using h0 w ((wedgeWeight_mem_closedWeights_iff h w).1 hg)
  refine ⟨u, funext fun t => funext fun a => funext fun b => ?_⟩
  by_cases hab : a = b
  · subst hab
    exact (sideFlux_self _ t a).trans (peripheralCycle_self hφ t a).symm
  obtain ⟨π, hπ, rfl, rfl⟩ := exists_even_ordering a b hab
  set s : T.Wedge := (t, ⟨π, hπ⟩)
  have e2 := congrFun huκ ((cuspDarts h).next s)
  have e3 := congrFun huκ ((cuspDarts h).next ((cuspDarts h).next s))
  simp only [DartSurface.tri_next] at e2 e3
  simp only [s, wedgeWeight, cuspDarts, turnWedge, Equiv.coe_fn_mk, Perm.mul_apply, turnCycle_zero,
    turnCycle_one, turnCycle_two, Wedge.corner] at e2 e3
  show T.sideFlux (T.vertexWeight u) t (π 0) (π 1) = _
  rw [sideFlux_eq _ t π hπ, sideFlux_eq _ t π hπ, vertexWeight, vertexWeight,
    dif_pos (π.injective.ne (by decide : (0 : Fin 4) ≠ 2)),
    dif_pos (π.injective.ne (by decide : (0 : Fin 4) ≠ 3)), e2, e3]
  ring

/-- **Unimodularity:** every integral functional on the peripheral homology is half the pairing
with some weights of cyclic flux. -/
theorem exists_weight_sum_mul_eq_two_mul (h : T.IsOrientedIdeal)
    (f : T.PeripheralHomology →+ ℤ) :
    ∃ w, T.sideFlux w ∈ T.peripheralCycles ∧ ∀ φ : T.peripheralCycles,
      ∑ t, ∑ a, ∑ b, φ.1 t a b * w t a b = 2 * f (QuotientAddGroup.mk φ) := by
  classical
  choose e he using fun g : closedWeights (cuspDarts h) => wedgeWeight_surjective (T := T) g.1
  let cyc : closedWeights (cuspDarts h) → T.peripheralCycles := fun g =>
    ⟨T.sideFlux (e g), (wedgeWeight_mem_closedWeights_iff h _).1 ((he g).symm ▸ g.2)⟩
  have hcyc : ∀ (g : closedWeights (cuspDarts h)) t (π : Perm (Fin 4)) (hπ : Perm.sign π = 1),
      (cyc g).1 t (π 0) (π 1) = sideFluxMap (cuspDarts h) g.1 (t, ⟨π, hπ⟩) := fun g t π hπ => by
    rw [← he g, sideFluxMap_wedgeWeight]
  have hext : ∀ a b : T.peripheralCycles, (∀ t (π : Perm (Fin 4)), Perm.sign π = 1 →
      a.1 t (π 0) (π 1) = b.1 t (π 0) (π 1)) → a = b := fun a b hab => by
    refine Subtype.ext (funext fun t => funext fun x => funext fun y => ?_)
    by_cases hxy : x = y
    · rw [hxy, peripheralCycle_self a.2, peripheralCycle_self b.2]
    · obtain ⟨π, hπ, rfl, rfl⟩ := exists_even_ordering x y hxy
      exact hab t π hπ
  let ℓ : closedWeights (cuspDarts h) →ₗ[ℤ] ℤ := AddMonoidHom.toIntLinearMap
    (AddMonoidHom.mk' (fun g => f (QuotientAddGroup.mk (cyc g))) fun a b => by
      rw [← map_add, ← QuotientAddGroup.mk_add]
      refine congrArg (fun x : T.peripheralCycles => f (QuotientAddGroup.mk x))
        (hext _ _ fun t π hπ => ?_)
      rw [hcyc _ _ _ hπ, AddSubgroup.coe_add, Pi.add_apply, Pi.add_apply, Pi.add_apply,
        hcyc _ _ _ hπ, hcyc _ _ _ hπ, Submodule.coe_add, map_add, Pi.add_apply])
  have hℓ : ∀ g, ℓ g = f (QuotientAddGroup.mk (cyc g)) := fun g => rfl
  obtain ⟨g, hg, hpair⟩ := exists_cuspPairing_eq_two_mul ℓ
    (fun u => by
      rw [hℓ, (QuotientAddGroup.eq_zero_iff _).2, map_zero]
      refine AddSubgroup.mem_addSubgroupOf.2 ⟨u, funext fun t => funext fun x =>
        funext fun y => ?_⟩
      by_cases hxy : x = y
      · subst hxy
        rw [peripheralCycle_self (cyc _).2]
        exact sideFlux_self _ t x
      obtain ⟨π, hπ, rfl, rfl⟩ := exists_even_ordering x y hxy
      show T.sideFlux (T.vertexWeight u) t (π 0) (π 1) = _
      rw [hcyc _ _ _ hπ, sideFlux_eq _ t π hπ, sideFluxMap_apply]
      simp [vertexWeight, cuspDarts, turnWedge, Perm.mul_apply, Wedge.corner])
    (fun κ => by
      rw [hℓ]
      have : cyc ⟨_, comp_tri_mem_closedWeights κ⟩ = 0 := hext _ _ fun t π hπ => by
        rw [hcyc _ _ _ hπ, sideFluxMap_comp_tri]
        rfl
      rw [this, QuotientAddGroup.mk_zero, map_zero])
  obtain ⟨w, rfl⟩ := wedgeWeight_surjective g
  refine ⟨-w, ?_, fun φ => ?_⟩
  · refine (wedgeWeight_mem_closedWeights_iff h _).1 ?_
    exact neg_mem hg
  · obtain ⟨v, hv⟩ := exists_sideFlux_eq φ.2
    have hvc := (wedgeWeight_mem_closedWeights_iff h v).2 (hv ▸ φ.2)
    have h' := hpair ⟨_, hvc⟩
    have hphi : cyc ⟨_, hvc⟩ = φ := hext _ _ fun t π hπ => by
      rw [hcyc _ _ _ hπ, sideFluxMap_wedgeWeight, hv]
    rw [hℓ, hphi, cuspPairing_comm, cuspPairing_wedgeWeight, hv] at h'
    simpa [Pi.neg_apply, mul_comm] using h'

end SpineCalculus

end
