import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CoreCoverExists
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CoreSimplyConnected
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CuspClass
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.Primitive

/-!
# The nerve of a cover of the core

Every point of the closed core is a limit of the open one, so a cover of the core can be chosen
with all its cells non-empty. Then its nerve is connected, and as the core is simply connected
every cocycle on it has a primitive.

## Main results

* `Canon.IsCuspData.exists_isCoreCover_cell_nonempty`
* `Canon.IsCoreCover.exists_isMeetingPath`
* `Canon.IsCoreCover.exists_cell_primitive`
-/

noncomputable section

open Set Topology Metric
open scoped MatrixGroups

namespace Canon

open UpperHalfSpace3 CoreCover

variable {ι V : Type*} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g : ι → SL(2, ℂ)}
  {h : ι → ℝ} {m l : ι → Γ} {τ : ι → ℂ} {c : V → UpperHalfSpace3} {r : ℝ}

/-- The open core is dense in the closed one. -/
theorem IsCoreCover.exists_mem_coreRegion_dist_lt (hC : IsCoreCover Γ g h c r)
    (hpos : ∀ i, 0 < h i) {p : UpperHalfSpace3} (hp : p ∈ closedCoreRegion Γ g h) {ε : ℝ}
    (hε : 0 < ε) : ∃ q ∈ coreRegion Γ g h, dist q p < ε := by
  by_cases hlt : p ∈ coreRegion Γ g h
  · exact ⟨p, hlt, by simpa using hε⟩
  obtain ⟨i, γ, hi⟩ : ∃ (i : ι) (γ : Γ), ((g i)⁻¹ • γ • p).height = h i := by
    simp only [coreRegion, mem_ofPred_eq, not_forall, not_lt] at hlt
    obtain ⟨i, γ, hiγ⟩ := hlt
    exact ⟨i, γ, le_antisymm (hp i γ) hiγ⟩
  set δ := min ε r / 2 with hδ
  have hr := hC.radius_pos
  have hδ0 : 0 < δ := half_pos (lt_min hε hr)
  have ht : 0 < h i * Real.exp (-δ) := mul_pos (hpos i) (Real.exp_pos _)
  set w := atHeight ((g i)⁻¹ • γ • p) (h i * Real.exp (-δ)) ht with hw
  set q := γ⁻¹ • g i • w with hq
  have hqw : (g i)⁻¹ • γ • q = w := by rw [hq, smul_inv_smul, inv_smul_smul]
  have hdist : dist q p = δ := by
    rw [← dist_isometry_smul γ, ← dist_smul (g i)⁻¹, hqw, hw, dist_comm, dist_atHeight, hi,
      mul_div_cancel_left₀ _ (hpos i).ne', Real.log_exp, abs_neg, abs_of_pos hδ0]
  have hδε : δ < ε := (half_lt_self (lt_min hε hr)).trans_le (min_le_left _ _)
  have hδr : δ < r := (half_lt_self (lt_min hε hr)).trans_le (min_le_right _ _)
  refine ⟨q, fun j δ' => not_le.1 fun hj => ?_, hdist.trans_lt hδε⟩
  obtain ⟨rfl, hsame⟩ := hC.eq_of_dist_le i j γ δ' p q hi.ge hj
    (by rw [dist_comm, hdist]; linarith)
  rw [← hsame, hqw] at hj
  exact absurd hj (not_le.2 (mul_lt_of_lt_one_right (hpos i) (Real.exp_lt_one_iff.2 (by linarith))))

/-- A cover of the core by finitely many orbits of cells, none of which is empty. -/
theorem IsCuspData.exists_isCoreCover_cell_nonempty [Finite ι] (hD : IsCuspData Γ g h m l τ) :
    ∃ (W : Type) (_ : Fintype W) (c : W → UpperHalfSpace3) (r : ℝ),
      IsCoreCover Γ g h c r ∧ ∀ x : Γ × W, (cell g h c r x).Nonempty := by
  classical
  obtain ⟨n, c, r, hC⟩ := hD.exists_isCoreCover
  refine ⟨{v : Fin n // (cell g h c r ((1 : Γ), v)).Nonempty}, inferInstance, fun v => c v, r,
    ⟨hC.radius_pos, fun p hp => ?_, hC.eq_of_dist_le⟩, fun x => ?_⟩
  · obtain ⟨⟨γ, v⟩, hball⟩ := hC.exists_mem_ball p hp
    obtain ⟨q, hq, hqp⟩ := hC.exists_mem_coreRegion_dist_lt hD.height_pos hp
      (sub_pos.2 (mem_ball.1 hball))
    have hmem : q ∈ cell g h c r (γ, v) :=
      ⟨mem_ball.2 ((dist_triangle _ p _).trans_lt (by linarith)), hq⟩
    refine ⟨(γ, ⟨v, γ⁻¹ • q, ?_⟩), hball⟩
    rw [← smul_mem_cell_iff γ, mul_one, smul_inv_smul]
    exact hmem
  · obtain ⟨q, hq⟩ := x.2.2
    have := (smul_mem_cell_iff x.1 ((1 : Γ), (x.2 : Fin n))).2 hq
    rw [mul_one] at this
    exact ⟨_, this⟩

/-- Any two indices of non-empty cells are joined by a path of meeting cells. -/
theorem IsCoreCover.exists_isMeetingPath [Finite ι] (hC : IsCoreCover Γ g h c r)
    (hD : IsCuspData Γ g h m l τ) {x y : Γ × V} (hx : (cell g h c r x).Nonempty)
    (hy : (cell g h c r y).Nonempty) : ∃ P, IsMeetingPath g h c r x y P := by
  obtain ⟨L, hL, hlast⟩ := List.exists_isChain_cons_of_relationReflTransGen
    (hC.reflTransGen_meets hD.isOpen_coreRegion hD.height_pos hx hy)
  refine ⟨x :: L, hL.imp fun a b hab => ?_, rfl, ?_⟩
  · obtain ⟨q, ha, hb⟩ := hab
    exact ⟨q, mem_iInter.2 (Fin.forall_fin_two.2 ⟨ha, hb⟩)⟩
  · rw [List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil _ _), hlast]

/-- Every cocycle on the cells has a primitive. -/
theorem IsCoreCover.exists_cell_primitive [Finite ι] {G : Type*} [Group G]
    (hC : IsCoreCover Γ g h c r) (hD : IsCuspData Γ g h m l τ) (a : Γ × V → Γ × V → G)
    (ha : ∀ x y z, Meets g h c r ![x, y, z] → a x y * a y z = a x z) :
    ∃ b : Γ × V → G, ∀ x y, Meets g h c r ![x, y] → a x y = b x * (b y)⁻¹ := by
  have := hC.simplyConnectedSpace_coreRegion hD.height_pos
  have : LocallyPathConnectedSpace UpperHalfSpace3 :=
    isOpenEmbedding_toEuclidean.locallyPathConnectedSpace
  obtain ⟨b, hb⟩ := exists_primitive (U := cell g h c r) hD.isOpen_coreRegion
    (IsCoreCover.isOpen_cell hD) (hC.isPreconnected_cell) (fun _ => inter_subset_right)
    (hC.coreRegion_subset_iUnion_cell) a fun x y z ⟨q, ⟨hx, hy⟩, hz⟩ =>
      ha x y z ⟨q, mem_iInter.2 fun j => by fin_cases j <;> assumption⟩
  exact ⟨b, fun x y ⟨q, hq⟩ => hb x y ⟨q, mem_iInter.1 hq 0, mem_iInter.1 hq 1⟩⟩

end Canon

end
