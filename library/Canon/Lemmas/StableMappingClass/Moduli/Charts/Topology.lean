/-
Local topology of a space with orbifold charts and the locus of smooth curves.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Basic.Isomorphism
import Canon.Lemmas.StableMappingClass.Moduli.Basic.OrbifoldChart
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Deformation.Continuity

/-!
# Topology from charts

A space with orbifold charts centred at all points is first countable and every point has a
compact neighbourhood; if it is Hausdorff, it is locally compact and regular.  In the space of
stable curves the smooth curves form an open set, because a curve deformed onto a smooth curve is
smooth, and a dense set when every class is the limit of the model curves at parameters tending
to zero, because the model curve is smooth when no node parameter vanishes.

## Main results

* `StableMappingClass.Moduli.OrbifoldChart.firstCountableTopology`,
  `StableMappingClass.Moduli.OrbifoldChart.locallyCompactSpace`,
  `StableMappingClass.Moduli.OrbifoldChart.regularSpace`.
* `StableMappingClass.Moduli.isOpen_smooth`, `StableMappingClass.Moduli.dense_smooth`.
-/

open Set Metric Filter Topology

universe u

noncomputable section

namespace StableMappingClass.Moduli

namespace OrbifoldChart

variable {d : ℕ} {X : Type u} [TopologicalSpace X]

/-- A chart map carries the neighbourhoods of a point onto those of its image. -/
theorem nhds_eq_map (c : OrbifoldChart d X) {v : Fin d → ℂ} (hv : v ∈ c.source) :
    𝓝 (c.toFun v) = map c.toFun (𝓝 v) := by
  refine le_antisymm (fun s hs => ?_)
    (c.continuousOn.continuousAt (c.isOpen_source.mem_nhds hv))
  obtain ⟨U, hUs, hU, hvU⟩ := _root_.mem_nhds_iff.1 (inter_mem hs (c.isOpen_source.mem_nhds hv))
  exact mem_of_superset
    ((c.isOpen_image U (fun x hx => (hUs hx).2) hU).mem_nhds (mem_image_of_mem _ hvU))
    (image_subset_iff.2 fun x hx => (hUs hx).1)

/-- A space with charts centred at all points is first countable. -/
theorem firstCountableTopology (h : ∀ x, ∃ c : OrbifoldChart d X, c.toFun 0 = x) :
    FirstCountableTopology X := ⟨fun x => by
  obtain ⟨c, rfl⟩ := h x
  rw [c.nhds_eq_map c.zero_mem]
  infer_instance⟩

/-- In a space with charts centred at all points every point has a compact neighbourhood. -/
theorem weaklyLocallyCompactSpace (h : ∀ x, ∃ c : OrbifoldChart d X, c.toFun 0 = x) :
    WeaklyLocallyCompactSpace X := ⟨fun x => by
  obtain ⟨c, rfl⟩ := h x
  obtain ⟨ε, hε, hsub⟩ :=
    (nhds_basis_closedBall.mem_iff).1 (c.isOpen_source.mem_nhds c.zero_mem)
  refine ⟨c.toFun '' closedBall 0 ε,
    (isCompact_closedBall _ _).image_of_continuousOn (c.continuousOn.mono hsub), ?_⟩
  rw [c.nhds_eq_map c.zero_mem]
  exact image_mem_map (closedBall_mem_nhds _ hε)⟩

/-- A Hausdorff space with charts centred at all points is locally compact. -/
theorem locallyCompactSpace [T2Space X] (h : ∀ x, ∃ c : OrbifoldChart d X, c.toFun 0 = x) :
    LocallyCompactSpace X :=
  have := weaklyLocallyCompactSpace h
  inferInstance

/-- A Hausdorff space with charts centred at all points is regular. -/
theorem regularSpace [T2Space X] (h : ∀ x, ∃ c : OrbifoldChart d X, c.toFun 0 = x) :
    RegularSpace X :=
  have := locallyCompactSpace h
  inferInstance

end OrbifoldChart

variable {g n : ℕ}

/-- Curves with the same class have the same number of nodes. -/
theorem nodes_eq_of_mk_eq_mk {C D : StableNodalCurve g n}
    (h : StableNodalCurve.Moduli.mk C = StableNodalCurve.Moduli.mk D) : C.nodes = D.nodes := by
  obtain ⟨e, he⟩ := mk_eq_mk_iff.1 h
  obtain ⟨σ, -⟩ := he.exists_equiv
  simpa using Fintype.card_congr σ

/-- A curve with a deformation onto a smooth curve is smooth. -/
theorem nodes_eq_zero_of_isDeformationWithin {C D : StableNodalCurve g n} {K : Set C.carrier}
    {ε : ℝ} (hC : C.nodes = 0) (h : C.IsDeformationWithin K ε D) : D.nodes = 0 := by
  obtain ⟨f, -, -, hf, -⟩ := h
  by_contra hD
  obtain ⟨k, -⟩ := hf ⟨⟨0, Nat.pos_of_ne_zero hD⟩, rfl⟩
  exact (hC ▸ k).elim0

/-- **The smooth curves form an open set.** -/
theorem isOpen_smooth : IsOpen {x : StableNodalCurve.Moduli g n |
    ∃ C : StableNodalCurve g n, C.nodes = 0 ∧ StableNodalCurve.Moduli.mk C = x} := by
  intro C hC
  obtain ⟨C', hC', he⟩ := hC
  have h0 : C.nodes = 0 := (nodes_eq_of_mk_eq_mk he).symm.trans hC'
  exact ⟨∅, isCompact_empty, empty_disjoint _, 1, one_pos, fun D hD =>
    ⟨D, nodes_eq_zero_of_isDeformationWithin h0 hD, rfl⟩⟩

namespace CoverDiscs

variable {C : StableNodalCurve g n} {F : CoverDiscs C}

/-- A model curve at parameters whose node parameters do not vanish is smooth. -/
theorem IsModelCurve.nodes_eq_zero {w : Param F.crit C.nodes n} {hw : ‖w‖ < 1 / 8}
    {D : StableNodalCurve g n} {e : F.Carrier w hw ≃ₜ D.carrier}
    {ι : Fin D.nodes ≃ F.keptNode w} (_ : F.IsModelCurve w hw D e ι)
    (ht : ∀ k, (w.2.1 k).2 ≠ 0) : D.nodes = 0 := by
  by_contra hD
  exact ht _ (ι ⟨0, Nat.pos_of_ne_zero hD⟩).2

/-- A class to which the model curves tend is a limit of smooth curves. -/
theorem mk_mem_closure_smooth {D : Param F.crit C.nodes n → StableNodalCurve g n}
    (hD : ∀ᶠ w in 𝓝 (0 : Param F.crit C.nodes n), ∃ (hw : ‖w‖ < 1 / 8)
      (e : F.Carrier w hw ≃ₜ (D w).carrier) (ι : Fin (D w).nodes ≃ F.keptNode w),
      F.IsModelCurve w hw (D w) e ι)
    (h0 : StableNodalCurve.Moduli.mk (D 0) = StableNodalCurve.Moduli.mk C) :
    StableNodalCurve.Moduli.mk C ∈ closure {x : StableNodalCurve.Moduli g n |
      ∃ C' : StableNodalCurve g n, C'.nodes = 0 ∧ StableNodalCurve.Moduli.mk C' = x} := by
  obtain ⟨hw, e, ι, h⟩ := hD.self_of_nhds
  let s : ℂ → Param F.crit C.nodes n := fun t => (0, fun _ => (0, t), 0)
  have hs : Tendsto s (𝓝[≠] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      ((by fun_prop : Continuous s).tendsto' 0 0 (by ext <;> simp [s]))
  rw [← h0]
  refine mem_closure_of_tendsto ((h.continuousAt_mk hD rfl).tendsto.comp hs) ?_
  filter_upwards [hs.eventually hD, eventually_mem_nhdsWithin] with t ht ht0
  obtain ⟨_, _, _, hmodel⟩ := ht
  exact ⟨_, hmodel.nodes_eq_zero fun _ => ht0, rfl⟩

end CoverDiscs

/-- **The smooth curves are dense**, if at every curve some family of model curves passes through
its class at zero. -/
theorem dense_smooth (h : ∀ C : StableNodalCurve g n, ∃ (F : CoverDiscs C)
      (D : Param F.crit C.nodes n → StableNodalCurve g n),
      (∀ᶠ w in 𝓝 (0 : Param F.crit C.nodes n), ∃ (hw : ‖w‖ < 1 / 8)
        (e : F.Carrier w hw ≃ₜ (D w).carrier) (ι : Fin (D w).nodes ≃ F.keptNode w),
        F.IsModelCurve w hw (D w) e ι) ∧
      StableNodalCurve.Moduli.mk (D 0) = StableNodalCurve.Moduli.mk C) :
    Dense {x : StableNodalCurve.Moduli g n |
      ∃ C : StableNodalCurve g n, C.nodes = 0 ∧ StableNodalCurve.Moduli.mk C = x} := fun x => by
  obtain ⟨C, rfl⟩ := exists_mk_eq x
  obtain ⟨F, D, hD, h0⟩ := h C
  exact CoverDiscs.mk_mem_closure_smooth hD h0

end StableMappingClass.Moduli
