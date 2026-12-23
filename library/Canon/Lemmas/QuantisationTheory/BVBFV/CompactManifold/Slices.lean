/-
Corner parametrisations of the compactified configurations of a closed manifold.
-/
import Canon.Lemmas.Jacobi.Compactification.Slice
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.CornerCoordinates
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.CornerCharts

/-!
# Corners of the compactified configurations

The compactified configurations of a closed manifold are the closure of the configurations of
distinct points with their normalised clusters.  Near each of their points the tree coordinates,
whose relative scales are not negative, are inverse to the extended blow-up.  Moved away from zero
where they are not scales, they are corner parametrisations.

## Main definitions

* `QuantisationTheory.BVBFV.compactified`: the compactified configurations in the blow-up space.

## Main results

* `QuantisationTheory.BVBFV.exists_cornerSlice`: the corner parametrisations.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n m D : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  {ε : N → EuclideanSpace ℝ (Fin D)}

/-- **The compactified configurations** of `m` points of `N`: the closure of the configurations of
distinct points with their normalised clusters. -/
def compactified (ε : N → EuclideanSpace ℝ (Fin D)) (m : ℕ) : Set (BlowupSpace D m) :=
  closure ((fun y => blowupMap (ε ∘ y)) '' {y : Fin m → N | Injective y})

namespace TreeChart

variable (C : TreeChart (n := n) ε m)

variable {C}

/-- The relative scales of limits of configurations are not negative. -/
theorem toCoords_mem_corner {z : BlowupSpace D m} (hz : z ∈ compactified ε m)
    (hzC : z ∈ C.domain) : C.toCoords z ∈ C.corner := by
  refine ⟨C.mapsTo_toCoords hzC, fun S => ?_⟩
  have h := eq_of_mem_closure_image hz C.isOpen_domain hzC
    (F := fun z => C.tree.scaleFunctional S (C.toCoords z))
    (G := fun z => |C.tree.scaleFunctional S (C.toCoords z)|)
    ((C.tree.scaleFunctional S).continuous.comp_continuousOn C.contDiffOn_toCoords.continuousOn)
    ((C.tree.scaleFunctional S).continuous.comp_continuousOn C.contDiffOn_toCoords.continuousOn).abs
    fun y hy hyC => (abs_of_pos ((C.toCoords_spec hy hyC).2.1 S)).symm
  exact (abs_nonneg _).trans_eq h.symm

/-- A limit of configurations is the blow-up of its coordinates. -/
theorem blowup_toCoords {z : BlowupSpace D m} (hz : z ∈ compactified ε m) (hzC : z ∈ C.domain) :
    C.blowup (C.toCoords z) = z :=
  eq_of_mem_closure_image hz C.isOpen_domain hzC (G := id)
    (C.contDiffOn_blowup.continuousOn.comp C.contDiffOn_toCoords.continuousOn C.mapsTo_toCoords)
    continuousOn_id fun _ hy hyC => (C.toCoords_spec hy hyC).2.2.2.2

/-- Coordinates without negative scales are limits of coordinates of configurations. -/
theorem mem_closure_inner {q : PowerVector n m} (hq : q ∈ C.corner) : q ∈ closure C.inner :=
  C.isOpen_coords.inter_closure ⟨hq.1, ClusterTree.mem_closure_posCoords hq.2⟩

/-- The blow-up of coordinates without negative scales is a limit of configurations. -/
theorem blowup_mem_compactified {q : PowerVector n m} (hq : q ∈ C.corner) :
    C.blowup q ∈ compactified ε m := by
  refine closure_mono ?_ ((C.contDiffOn_blowup.continuousOn.continuousAt
    (C.isOpen_coords.mem_nhds hq.1)).continuousWithinAt.mem_closure_image (mem_closure_inner hq))
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨C.point q, injective_point hq, (blowup_eq_blowupMap hq).symm⟩

/-- Coordinates without negative scales are the coordinates of their blow-up. -/
theorem toCoords_blowup_of_mem_corner {q : PowerVector n m} (hq : q ∈ C.corner)
    (hd : C.blowup q ∈ C.domain) : C.toCoords (C.blowup q) = q :=
  eq_of_mem_closure_image (b := id) (s := C.inner) (by simpa using mem_closure_inner hq)
    (C.contDiffOn_blowup.continuousOn.isOpen_inter_preimage C.isOpen_coords C.isOpen_domain)
    ⟨hq.1, hd⟩ (F := C.toCoords ∘ C.blowup) (G := id)
    (C.contDiffOn_toCoords.continuousOn.comp (C.contDiffOn_blowup.continuousOn.mono
      inter_subset_left) fun _ h => h.2)
    continuousOn_id fun _ hq hd => toCoords_blowup hq hd.2

end TreeChart

/-- The components of vectors at the points, in one row. -/
def flatten (n m : ℕ) : PowerVector n m ≃L[ℝ] EuclideanSpace ℝ (Fin (m * n)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun q := WithLp.toLp 2 fun l => q (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2
      invFun w i := WithLp.toLp 2 fun a => w (finProdFinEquiv (i, a))
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv q := funext fun i => PiLp.ext fun a =>
        congrArg (fun p : Fin m × Fin n => q p.1 p.2) (finProdFinEquiv.symm_apply_apply (i, a))
      right_inv w := PiLp.ext fun l => congrArg w (finProdFinEquiv.apply_symm_apply l) }

theorem flatten_apply (q : PowerVector n m) (i : Fin m) (a : Fin n) :
    flatten n m q (finProdFinEquiv (i, a)) = q i a :=
  congrArg (fun p : Fin m × Fin n => q p.1 p.2) (finProdFinEquiv.symm_apply_apply (i, a))

variable [IsManifold (𝓡 n) ∞ N] [CompactSpace N] [T2Space N]

open TreeChart in
/-- **Corner parametrisations** exist about every compactified configuration.  At its centre the
coordinates are positive exactly for the configurations of distinct points. -/
theorem exists_cornerSlice (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε)
    (h₂ : Topology.IsEmbedding ε)
    (h₃ : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y))
    {z₀ : BlowupSpace D m} (hz₀ : z₀ ∈ compactified ε m) :
    ∃ S : Jacobi.Compactification.CornerSlice (m * n) (compactified ε m) z₀,
      (∀ l, 0 < S.g z₀ l) ↔ ∃ y : Fin m → N, Injective y ∧ blowupMap (ε ∘ y) = z₀ := by
  choose c hc using exists_eq_of_mem_closure h₁.continuous hz₀
  obtain ⟨T, hnodes, haxes, -⟩ := exists_tree h₁ h₂ h₃ hz₀ hc
  obtain ⟨C, hz, -⟩ := exists_treeChart h₁ h₂ h₃ hz₀ hc T hnodes haxes
  let slot (S : C.tree.Node) : Fin (m * n) :=
    finProdFinEquiv (C.tree.axisPoint S, C.tree.axisComp S)
  have hslot (q : PowerVector n m) (S : C.tree.Node) :
      flatten n m q (slot S) = C.tree.relScale q S := flatten_apply q _ _
  classical
  let t : EuclideanSpace ℝ (Fin (m * n)) := WithLp.toLp 2 fun l =>
    if l ∈ range slot then 0 else 1 - flatten n m (C.toCoords z₀) l
  have ht (S : C.tree.Node) : t (slot S) = 0 := if_pos (mem_range_self S)
  let P : Set (EuclideanSpace ℝ (Fin (m * n))) := {w | ∀ l, l ∉ range slot → 0 < w l}
  have hP : IsOpen P := by
    simp only [P, ofPred_forall]
    exact isOpen_iInter_of_finite fun l => isOpen_iInter_of_finite fun _ =>
      isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) l).continuous
  let g (z : BlowupSpace D m) : EuclideanSpace ℝ (Fin (m * n)) := flatten n m (C.toCoords z) + t
  let r (w : EuclideanSpace ℝ (Fin (m * n))) : PowerVector n m := (flatten n m).symm (w - t)
  have hr : ContDiff ℝ ∞ r := (flatten n m).symm.contDiff.comp (contDiff_id.sub contDiff_const)
  have hg : ContDiffOn ℝ ∞ g C.domain :=
    ((flatten n m).contDiff.comp_contDiffOn C.contDiffOn_toCoords).add contDiffOn_const
  have hrg (z : BlowupSpace D m) : r (g z) = C.toCoords z := by simp [r, g]
  have hgr (w : EuclideanSpace ℝ (Fin (m * n))) : flatten n m (r w) + t = w := by simp [r]
  have hscale (w : EuclideanSpace ℝ (Fin (m * n))) (S : C.tree.Node) :
      C.tree.relScale (r w) S = w (slot S) := by
    rw [← hslot, ← congrArg (fun w : EuclideanSpace ℝ (Fin (m * n)) => w (slot S)) (hgr w)]
    simp [ht]
  have hgP : g z₀ ∈ P := fun l hl => by
    have : t l = 1 - flatten n m (C.toCoords z₀) l := if_neg hl
    simp [g, this]
  refine ⟨{
    g := g
    e := C.blowup ∘ r
    O := C.domain ∩ g ⁻¹' P
    U := (r ⁻¹' C.coords ∩ (C.blowup ∘ r) ⁻¹' C.domain) ∩ P
    isOpen_O := hg.continuousOn.isOpen_inter_preimage C.isOpen_domain hP
    mem_O := ⟨hz, hgP⟩
    isOpen_U := ((C.contDiffOn_blowup.comp hr.contDiffOn fun _ h => h).continuousOn
      |>.isOpen_inter_preimage (C.isOpen_coords.preimage hr.continuous) C.isOpen_domain).inter hP
    contDiffOn_g := hg.mono inter_subset_left
    contDiffOn_e := C.contDiffOn_blowup.comp hr.contDiffOn fun w hw => hw.1.1
    g_mem := fun z hz => by
      have hq := toCoords_mem_corner hz.1 hz.2.1
      refine ⟨⟨⟨?_, ?_⟩, hz.2.2⟩, fun l => ?_⟩
      · rw [mem_preimage, hrg]
        exact hq.1
      · rw [mem_preimage, comp_apply, hrg, blowup_toCoords hz.1 hz.2.1]
        exact hz.2.1
      · by_cases hl : l ∈ range slot
        · obtain ⟨S, rfl⟩ := hl
          rw [← hscale, hrg]
          exact hq.2 S
        · exact (hz.2.2 l hl).le
    e_g := fun z hz => by rw [comp_apply, hrg, blowup_toCoords hz.1 hz.2.1]
    e_mem := fun w hw h0 => by
      have hq : r w ∈ C.corner := ⟨hw.1.1, fun S => (h0 _).trans_eq (hscale w S).symm⟩
      have hgw : g (C.blowup (r w)) = w := by
        show flatten n m (C.toCoords (C.blowup (r w))) + t = w
        rw [toCoords_blowup_of_mem_corner hq hw.1.2, hgr]
      have hgP : g (C.blowup (r w)) ∈ P := by
        rw [hgw]
        exact hw.2
      exact ⟨⟨blowup_mem_compactified hq, hw.1.2, hgP⟩, hgw⟩ }, fun h => ?_, ?_⟩
  · have hq : C.toCoords z₀ ∈ C.inner := ⟨C.mapsTo_toCoords hz, fun S => by
      rw [← hrg, hscale]
      exact h _⟩
    exact ⟨C.point (C.toCoords z₀), injective_point hq,
      (blowup_eq_blowupMap hq).symm.trans (blowup_toCoords hz₀ hz)⟩
  · rintro ⟨y, hy, rfl⟩ l
    by_cases hl : l ∈ range slot
    · obtain ⟨S, rfl⟩ := hl
      show 0 < g (blowupMap (ε ∘ y)) (slot S)
      rw [← hscale, hrg]
      exact (C.toCoords_spec hy hz).2.1 S
    · exact hgP l hl

end QuantisationTheory.BVBFV

end
