import Canon.Other.Proofs.Lemmas.Manifold.Torsion.DifferentialUniqueness
import Canon.Other.Proofs.Lemmas.Topology.CWComplex.CellularChains
import Canon.Other.Proofs.Manifold.Torsion.EulerStructure

/-!
# Lifts into one lifted open cell

A lifted cell meets each fibre over its open cell once. A lift of a ball that stays over an open
cell and starts in a lift of that cell stays in it, and the lift of a segment in an open cell is
the segment in the lifted cell.
-/

noncomputable section

open Metric Set Topology

namespace Canon

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)] {x : X}
  {P : MaximalAbelianCover X x} {n : ℕ} {a : Cell X n}

namespace CellLift

variable (L : CellLift P n a)

omit [T2Space X] in
/-- The point of a lifted cell over a point of its open cell. -/
def pointOver {p : X} (hp : p ∈ RelCWComplex.openCell n a) : P.Total :=
  L.map ⟨cellCoord ⟨n, a⟩ p, ball_subset_closedBall (cellCoord_mem_ball (a := ⟨n, a⟩) hp)⟩

omit [T2Space X] in
theorem proj_pointOver {p : X} (hp : p ∈ RelCWComplex.openCell n a) :
    P.proj (L.pointOver hp) = p :=
  (L.proj_map _).trans (cellMap_cellCoord (a := ⟨n, a⟩) hp _)

/-- The only point of a lifted cell over a point of its open cell. -/
theorem eq_pointOver {y : P.Total} (hy : y ∈ range L.map)
    (hp : P.proj y ∈ RelCWComplex.openCell n a) : y = L.pointOver hp := by
  obtain ⟨v, rfl⟩ := hy
  have hv : ‖(v : Fin n → ℝ)‖ < 1 := by
    refine (mem_closedBall_zero_iff.1 v.2).lt_of_ne fun h => ?_
    rw [L.proj_map] at hp
    exact (RelCWComplex.disjoint_skeletonLT_openCell le_rfl).le_bot
      ⟨cellMap_mem_skeletonLT_of_norm_eq a h, hp⟩
  refine congrArg L.map (Subtype.ext ?_)
  show (v : Fin n → ℝ) = cellCoord ⟨n, a⟩ (P.proj (L.map v))
  rw [L.proj_map]
  exact ((RelCWComplex.map (C := (univ : Set X)) n a).left_inv
    (by rw [RelCWComplex.source_eq]; exact mem_ball_zero_iff.2 hv)).symm

/-- A translate of a lifted cell meets it over the open cell only when it is the same. -/
theorem eq_one_of_smul_mem {y : P.Total} (hy : y ∈ range L.map)
    {h : Abelianization (FundamentalGroup X x)} (hh : h • y ∈ range L.map)
    (hp : P.proj y ∈ RelCWComplex.openCell n a) : h = 1 := by
  have hp' : P.proj (h • y) ∈ RelCWComplex.openCell n a := by
    rwa [P.isQuotientCoveringMap.map_smul]
  have e : h • y = y := by
    rw [L.eq_pointOver hh hp']
    conv_rhs => rw [L.eq_pointOver hy hp]
    refine congrArg L.map (Subtype.ext ?_)
    exact congrArg (cellCoord ⟨n, a⟩) (P.isQuotientCoveringMap.map_smul h)
  exact MaximalAbelianCover.smul_injective P y (e.trans (one_smul _ y).symm)

/-- A lift of a ball over the open cell that starts in the lifted cell stays in it. -/
theorem mem_range_of_proj_mem {m : ℕ} (g : C(closedBall (0 : Fin m → ℝ) 1, P.Total))
    (hg : ∀ v : closedBall (0 : Fin m → ℝ) 1, ‖(v : Fin m → ℝ)‖ < 1 →
      P.proj (g v) ∈ RelCWComplex.openCell n a)
    (h0 : g ⟨0, mem_closedBall_self zero_le_one⟩ ∈ range L.map) : range g ⊆ range L.map := by
  have hT2 := t2Space_of_isCoveringMap P.isQuotientCoveringMap.isCoveringMap
  have hball : ∀ v : closedBall (0 : Fin m → ℝ) 1, ‖(v : Fin m → ℝ)‖ < 1 → g v ∈ range L.map := by
    let ι : C(ball (0 : Fin m → ℝ) 1, closedBall (0 : Fin m → ℝ) 1) :=
      ⟨inclusion ball_subset_closedBall, continuous_inclusion _⟩
    have hι : ∀ v, P.proj (g (ι v)) ∈ RelCWComplex.openCell n a := fun v =>
      hg _ (mem_ball_zero_iff.1 v.2)
    have hc : Continuous fun v => L.pointOver (hι v) := by
      refine L.map.continuous.comp (Continuous.subtype_mk ?_ _)
      exact (RelCWComplex.continuousOn_symm (C := (univ : Set X)) n a).comp_continuous
        (P.isQuotientCoveringMap.isCoveringMap.continuous.comp (g.continuous.comp ι.continuous))
        fun v => mem_target_of_mem_openCell (a := ⟨n, a⟩) (hι v)
    have := isPreconnected_iff_preconnectedSpace.1 (convex_ball (0 : Fin m → ℝ) 1).isPreconnected
    have e := P.isQuotientCoveringMap.isCoveringMap.eq_of_comp_eq
      (g.continuous.comp ι.continuous) hc (funext fun v => (L.proj_pointOver (hι v)).symm)
      ⟨0, mem_ball_self one_pos⟩ (L.eq_pointOver h0 (hι ⟨0, mem_ball_self one_pos⟩))
    intro v hv
    exact ⟨_, (congrFun e ⟨v, mem_ball_zero_iff.2 hv⟩).symm⟩
  rintro _ ⟨v, rfl⟩
  have hdense : v ∈ closure {v : closedBall (0 : Fin m → ℝ) 1 | ‖(v : Fin m → ℝ)‖ < 1} := by
    rw [closure_subtype]
    refine closure_mono (s := ball (0 : Fin m → ℝ) 1) ?_
      (by rw [closure_ball _ one_ne_zero]; exact v.2)
    exact fun w hw => ⟨⟨w, ball_subset_closedBall hw⟩, mem_ball_zero_iff.1 hw, rfl⟩
  refine (isCompact_range L.map.continuous).isClosed.closure_subset
    (closure_mono ?_ (image_closure_subset_closure_image g.continuous (mem_image_of_mem g hdense)))
  rintro _ ⟨w, hw, rfl⟩
  exact hball w hw

/-- The lift of a segment in an open cell is the segment in the lifted cell. -/
theorem monodromy_cellSegment {p q : X} (hp : p ∈ RelCWComplex.openCell n a)
    (hq : q ∈ RelCWComplex.openCell n a) {e : P.proj ⁻¹' {p}} (he : (e : P.Total) ∈ range L.map) :
    (P.isQuotientCoveringMap.isCoveringMap.monodromy
      (Path.Homotopic.Quotient.mk (cellSegment (a := ⟨n, a⟩) hp hq)) e : P.Total) =
        L.pointOver hq := by
  have hcov := P.isQuotientCoveringMap.isCoveringMap
  have hv : ∀ t : unitInterval,
      (1 - (t : ℝ)) • cellCoord ⟨n, a⟩ p + (t : ℝ) • cellCoord ⟨n, a⟩ q ∈
        closedBall (0 : Fin n → ℝ) 1 := fun t =>
    ball_subset_closedBall ((convex_ball (0 : Fin n → ℝ) 1) (cellCoord_mem_ball (a := ⟨n, a⟩) hp)
      (cellCoord_mem_ball (a := ⟨n, a⟩) hq) (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel 1 _))
  let Γ : C(unitInterval, P.Total) :=
    ⟨fun t => L.map ⟨_, hv t⟩, L.map.continuous.comp (Continuous.subtype_mk (by fun_prop) _)⟩
  have hΓ : Γ = hcov.liftPath (cellSegment (a := ⟨n, a⟩) hp hq) e
      ((cellSegment (a := ⟨n, a⟩) hp hq).source.trans e.2.symm) :=
    (hcov.eq_liftPath_iff' _).mpr ⟨funext fun t => L.proj_map _, by
      have hpe : P.proj e = p := e.2
      refine Eq.trans ?_ (L.eq_pointOver he (hpe.symm ▸ hp)).symm
      refine congrArg L.map (Subtype.ext ?_)
      simp [hpe]⟩
  refine (congrFun (congrArg DFunLike.coe hΓ) 1).symm.trans ?_
  refine congrArg L.map (Subtype.ext ?_)
  simp

end CellLift

end Canon
