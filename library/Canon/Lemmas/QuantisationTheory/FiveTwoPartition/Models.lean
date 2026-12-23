import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.Triangulations

/-!
# The tables of the triangulations of `5₂` are realised

For both signs the two tables are ordered triangulations.  That of the ideal triangulation is
fully balanced by the angles `π/4, π/2, π/4` on two tetrahedra and
`π/2, π/4, π/4` on the third, and the weights of that of the H-triangulation come arbitrarily
near to `0` on the edge of the knot and `2π` on the others.

## Main results

* `QuantisationTheory.FiveTwo.exists_isIdealTriangulation_isFullyBalanced`
* `QuantisationTheory.FiveTwo.exists_isHTriangulation_neBot`
-/

noncomputable section

open QuantumTeichmuller TuraevViro Filter
open scoped Real Topology

namespace QuantisationTheory.FiveTwo

/-- For both signs there is a copy of the ideal triangulation, fully balanced by some shape. -/
theorem exists_isIdealTriangulation_isFullyBalanced (s : ℤˣ) :
    ∃ (X : OrderedTriangulation) (τ : Fin 3 ≃ X.Tet), IsIdealTriangulation X τ s ∧
      ∃ α : X.Shape, α.IsFullyBalanced := by
  let X : OrderedTriangulation :=
    { Tet := Fin 3
      sign := fun _ => s
      partner := fun x => idealPartner x.1 x.2
      partner_involutive := by unfold Function.Involutive; decide
      sign_partner := by rcases Int.units_eq_one_or s with rfl | rfl <;> decide }
  have h : IsIdealTriangulation X (Equiv.refl (Fin 3)) s := ⟨fun _ => rfl, fun _ _ => rfl⟩
  obtain ⟨E, hE⟩ := h.exists_edges
  let α : X.Shape :=
    { angle := ![![π / 4, π / 2, π / 4], ![π / 2, π / 4, π / 4], ![π / 4, π / 2, π / 4]]
      angle_pos := fun (t : Fin 3) j => by fin_cases t <;> fin_cases j <;> simp <;> positivity
      sum_angle := fun (t : Fin 3) => by
        fin_cases t <;> simp [Fin.sum_univ_three] <;> ring }
  refine ⟨X, Equiv.refl (Fin 3), h, α, fun d => ⟨fun t i q hb => absurd hb
    ((by decide : ∀ (t : Fin 3) (i : Fin 4), idealPartner t i ≠ (t, i)) t i), ?_⟩⟩
  obtain ⟨c, rfl⟩ := E.surjective d
  rw [weight_eq_sum _ hE]
  fin_cases c <;>
    simp [α, Fin.sum_univ_succ, idealEdges, pairNumber] <;>
    ring

open Classical in
/-- For both signs there is a copy of the H-triangulation with shapes whose weights tend to `0` on
the edge of the knot and to `2π` on the others. -/
theorem exists_isHTriangulation_neBot (s : ℤˣ) :
    ∃ (Y : OrderedTriangulation) (τ : Fin 4 ≃ Y.Tet), IsHTriangulation Y τ s ∧
      (comap OrderedTriangulation.Shape.weight
        (𝓝 (Function.update (fun _ : Y.Edge => 2 * π) (Y.edge (τ 0) (tetEdge 5)) 0))).NeBot := by
  let Y : OrderedTriangulation :=
    { Tet := Fin 4
      sign := ![-s, s, s, s]
      partner := fun x => hPartner x.1 x.2
      partner_involutive := by unfold Function.Involutive; decide
      sign_partner := by rcases Int.units_eq_one_or s with rfl | rfl <;> decide }
  have h : IsHTriangulation Y (Equiv.refl (Fin 4)) s :=
    ⟨rfl, fun k => by fin_cases k <;> rfl, fun _ _ => rfl⟩
  obtain ⟨E, hE⟩ := h.exists_edges
  let u : ℕ → ℝ := fun n => π / ((n : ℝ) + 2)
  have hu : ∀ n, 0 < u n ∧ u n < π := fun n => by
    refine ⟨by positivity, ?_⟩
    simp only [u]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos, (n.cast_nonneg : (0 : ℝ) ≤ n)]
  let α : ℕ → Y.Shape := fun n =>
    { angle := ![![u n, (π - u n) / 2, (π - u n) / 2], ![π / 4, π / 2, π / 4],
        ![π / 2, π / 4, π / 4], ![π / 4, π / 2, π / 4]]
      angle_pos := fun (t : Fin 4) j => by
        fin_cases t <;> fin_cases j <;> simp <;> linarith [hu n, Real.pi_pos]
      sum_angle := fun (t : Fin 4) => by
        fin_cases t <;> simp [Fin.sum_univ_three] <;> ring }
  refine ⟨Y, Equiv.refl (Fin 4), h,
    ((Filter.tendsto_comap_iff (f := α) (a := atTop)).2 ?_).neBot⟩
  have hu0 : Tendsto u atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  refine tendsto_pi_nhds.2 fun d => ?_
  obtain ⟨c, rfl⟩ := E.surjective d
  have hk : Y.edge ((Equiv.refl (Fin 4)) 0) (tetEdge 5) = E 0 := hE 0 5
  rw [hk, Function.update_apply]
  simp only [Function.comp_def, weight_eq_sum _ hE, E.injective.eq_iff]
  have hp := (tendsto_const_nhds (x := 2 * π)).add hu0
  have hm := (tendsto_const_nhds (x := 2 * π)).sub hu0
  rw [add_zero] at hp
  rw [sub_zero] at hm
  fin_cases c <;> simp [α, Fin.sum_univ_succ, hEdges, pairNumber]
  exacts [hu0, hp.congr fun n => by ring, hm.congr fun n => by ring, hm.congr fun n => by ring,
    by ring]

end QuantisationTheory.FiveTwo

end
