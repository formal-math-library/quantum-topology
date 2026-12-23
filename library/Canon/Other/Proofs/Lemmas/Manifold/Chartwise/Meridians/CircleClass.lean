import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Meridians.EndModel
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Meridians.Fibre
import Canon.Other.Proofs.Lemmas.Topology.LoopClass

/-!
# The classes of the slice circles

Beside its band a slice circle is pushed into the layer on that side of the middle slice of its
edge, so it becomes a power of the side meridian there, and the map carries the circle to the same
power of the meridian in the shell.

## Main results

* `Canon.GraphThickening.SliceCircles.exists_exponent`
-/

noncomputable section

open Set Function Topology
open scoped Manifold Real unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → cls

namespace Canon

namespace GraphThickening

variable {X : Type*} [TopologicalSpace X] {T : GraphThickening X} {S : ClosedOrientedManifold 2}
  {p : C(S.carrier, T.shell)} {E : Finset (Fin T.edgeCount)}

/-- The side meridian as a loop of the cut shell. -/
def sideMeridian (T : GraphThickening X) (E : Finset (Fin T.edgeCount))
    (e : Fin T.edgeCount × Bool) :
    Quotient (⟨T.meridian e.1 (sideProgress e.2) 0, meridian_side_mem_cutShell (i := e.1) e.2 0⟩ :
      T.cutShell (E : Set (Fin T.edgeCount)))
      ⟨T.meridian e.1 (sideProgress e.2) 0, meridian_side_mem_cutShell (i := e.1) e.2 0⟩ :=
  cls (T.meridianLoop e.1 (sideProgress_mem e.2).1 (meridian_side_mem_cutShell e.2))

namespace SliceCircles

variable (C : SliceCircles p E)

/-- The circle on a side of a slice circle at height one, as a loop off the cores. -/
def sideLoop (c : Fin C.count) (s : Bool) :
    Path (⟨C.band c (0, coreSide s), apply_mem_coreCompl C.isAnnularBand C.disjoint c
      (coreSide_ne_zero s)⟩ : coreCompl C.band)
      ⟨C.band c (0, coreSide s), apply_mem_coreCompl C.isAnnularBand C.disjoint c
        (coreSide_ne_zero s)⟩ :=
  coreEdge C.isAnnularBand C.disjoint c (coreSide_ne_zero s)

/-- The pushed side of a circle is a power of the side meridian, and the map carries the circle to
the same power of it in the shell. -/
theorem exists_exponent (c : Fin C.count) (s : Bool) :
    ∃ k : ℤ,
      (∀ (x : T.cutShell (E : Set (Fin T.edgeCount)))
        (z : FundamentalGroup (T.cutShell (E : Set (Fin T.edgeCount))) x),
          IsLoopClass z ((cls (C.sideLoop c s)).map C.push) → IsLoopClass z
            (FundamentalGroup.toPath
              (FundamentalGroup.fromPath (T.sideMeridian E ((C.label c).1, s)) ^ k))) ∧
      ∀ (x : S.carrier) (a : FundamentalGroup S.carrier x),
        IsLoopClass a (cls (bandEdge (C.isAnnularBand c) (coreSide s))) →
          IsLoopClass (FundamentalGroup.map p x a) (FundamentalGroup.toPath
            (FundamentalGroup.fromPath ((T.sideMeridian E ((C.label c).1, s)).map
              (setInclusion (B := T.shell) sdiff_subset)) ^ k)) := by
  set i := (C.label c).1
  set J : Set ℝ := cond s (Ioo (1 / 2 : ℝ) 1) (Ioo 0 (1 / 2))
  have hJ : Convex ℝ J := by cases s <;> exact convex_Ioo _ _
  have hJ0 : J ⊆ Ioo 0 1 \ {1 / 2} := by
    cases s <;> intro t ht <;> simp only [J, cond_true, cond_false, mem_Ioo] at ht <;>
      refine ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, fun h => ?_⟩ <;>
      rw [mem_singleton_iff.1 h] at ht <;> linarith [ht.1, ht.2]
  have hsP : sideProgress s ∈ J := by cases s <;> norm_num [J, sideProgress]
  have hq : ∀ t : ℝ, C.band c (t, coreSide s) ∈ coreCompl C.band := fun t =>
    apply_mem_coreCompl C.isAnnularBand C.disjoint c (q := (t, coreSide s)) (coreSide_ne_zero s)
  have hmem : ∀ t : ℝ, (C.push ⟨_, hq t⟩ : X) ∈ T.layer i J := fun t => by
    refine image_mono (prod_mono subset_rfl ?_) (?_ : (C.push ⟨_, hq t⟩ : X) ∈
      T.layer i (cond s (Ico (7 / 8 : ℝ) 1) (Ioc 0 (1 / 8))))
    · cases s <;> intro t ht <;>
        simp only [J, cond_true, cond_false, mem_Ico, mem_Ioc, mem_Ioo] at * <;>
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · cases s
      · exact (C.push_mem c _ (hq t)).2 (by simp [coreSide])
      · exact (C.push_mem c _ (hq t)).1 (by simp [coreSide])
  let L : Path (⟨_, hmem 0⟩ : T.layer i J) ⟨_, hmem 0⟩ :=
    pathInSet (((C.sideLoop c s).map C.push.continuous).map continuous_subtype_val) fun t => hmem t
  obtain ⟨w⟩ := (isPathConnected_layer (T := T) (i := i) hJ (hJ0.trans sdiff_subset)
    ⟨_, hsP⟩).joinedIn _ (meridian_mem_layer hsP 0) _ (hmem 0) |>.joined_subtype
  obtain ⟨k, hk⟩ := exists_zpow_meridianLoop hJ (hJ0.trans sdiff_subset) hsP
    (FundamentalGroup.fromPath (cls L)) w
  let f : C(T.layer i J, T.cutShell (E : Set (Fin T.edgeCount))) :=
    setInclusion (layer_subset_cutShell hJ0)
  set M := T.sideMeridian E (i, s)
  have hR : (cls (C.sideLoop c s)).map C.push =
      ((cls w).map f).symm.trans ((FundamentalGroup.toPath
        (FundamentalGroup.fromPath M ^ k)).trans ((cls w).map f)) := by
    have h := congrArg (FundamentalGroup.map f _) hk
    rw [show FundamentalGroup.map f _ (FundamentalGroup.fromPath (cls L)) =
      FundamentalGroup.fromPath ((cls (C.sideLoop c s)).map C.push) from rfl] at h
    refine h.trans ?_
    rw [show ∀ g, FundamentalGroup.map f _ (FundamentalGroup.fundamentalGroupMulEquivOfPath w g) =
        FundamentalGroup.fundamentalGroupMulEquivOfPath (w.map f.continuous)
          (FundamentalGroup.map f _ g) from fun g => by
      induction g using Path.Homotopic.Quotient.ind with | mk g => ?_
      change ((cls w).symm.trans ((cls g).trans (cls w))).map f = _
      simp only [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
        ← Path.Homotopic.Quotient.mk_map, Path.map_trans]
      rfl, map_zpow]
    rfl
  have hRtr : ∀ (x : T.cutShell (E : Set (Fin T.edgeCount)))
      (z : FundamentalGroup (T.cutShell (E : Set (Fin T.edgeCount))) x),
      IsLoopClass z ((cls (C.sideLoop c s)).map C.push) → IsLoopClass z
        (FundamentalGroup.toPath (FundamentalGroup.fromPath M ^ k)) := fun x z hz => by
    refine hz.trans_loop ((cls w).map f).symm ?_
    rw [hR, Path.Homotopic.Quotient.trans_assoc]
    congr 2
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_symm,
      ← Path.Homotopic.Quotient.mk_symm, Path.symm_symm]
  refine ⟨k, hRtr, fun x a ha => ?_⟩
  -- in the shell the pushed loop is the mapped one
  let ι : C(T.cutShell (E : Set (Fin T.edgeCount)), T.shell) := setInclusion sdiff_subset
  let F : C(ℝ × ℝ, T.shell) := ⟨fun q => C.motion (projIcc 0 1 zero_le_one q.1, ⟨_, hq q.2⟩), by
    refine C.motion.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk
      (Continuous.subtype_mk ((C.isAnnularBand c).contMDiff.continuous.comp
        (continuous_snd.prodMk continuous_const)) _))⟩
  obtain ⟨r, hr⟩ := exists_transport_of_periodic F
    (fun u => congrArg (fun y => C.motion (projIcc 0 1 zero_le_one u, y))
      (Subtype.ext (by simpa using (C.isAnnularBand c).periodic 0 (coreSide s))))
    (a := p (C.band c (0, coreSide s))) (b := ι (C.push ⟨_, hq 0⟩))
    (by change C.motion (projIcc 0 1 zero_le_one 0, _) = _
        rw [projIcc_left]; exact C.motion_zero _)
    (by change C.motion (projIcc 0 1 zero_le_one 1, _) = _
        rw [projIcc_right]; exact Subtype.ext (C.motion_one _))
    ((bandEdge (C.isAnnularBand c) (coreSide s)).map p.continuous)
    (((C.sideLoop c s).map C.push.continuous).map ι.continuous)
    (fun t => by
      change p _ = C.motion (projIcc 0 1 zero_le_one 0, _)
      rw [projIcc_left]; exact (C.motion_zero ⟨_, hq t⟩).symm)
    (fun t => by
      change ι _ = C.motion (projIcc 0 1 zero_le_one 1, _)
      rw [projIcc_right]; exact Subtype.ext (C.motion_one _).symm)
  have h1 := (ha.map p).trans_loop r hr
  -- a class of the pushed loop in the cut shell
  obtain ⟨z, hz⟩ : ∃ z : FundamentalGroup (T.cutShell (E : Set (Fin T.edgeCount)))
      (C.push ⟨_, hq 0⟩), IsLoopClass z ((cls (C.sideLoop c s)).map C.push) :=
    ⟨_, Quotient.refl _, .inl rfl⟩
  have h2 := (hRtr _ z hz).map ι
  have h3 := hz.map ι
  obtain ⟨r', hr'⟩ : ∃ r' : Quotient (ι (C.push ⟨_, hq 0⟩)) (ι ⟨_, meridian_side_mem_cutShell s 0⟩),
      (cls (((C.sideLoop c s).map C.push.continuous).map ι.continuous)) =
        (r'.trans ((FundamentalGroup.toPath (FundamentalGroup.fromPath M ^ k)).map ι)).trans
          r'.symm := by
    refine ⟨((cls w).map f).symm.map ι, ?_⟩
    rw [Path.Homotopic.Quotient.mk_map, Path.Homotopic.Quotient.mk_map, hR]
    induction FundamentalGroup.toPath (FundamentalGroup.fromPath M ^ k) using
      Path.Homotopic.Quotient.ind with | mk g => ?_
    simp only [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.mk_map, Path.map_trans, Path.map_symm, Path.symm_symm]
    simp only [Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.trans_assoc]
  have h4 := h1.trans_loop r' hr'
  convert h4 using 2
  exact (map_zpow (FundamentalGroup.map ι _) (FundamentalGroup.fromPath M) k).symm

end SliceCircles

end GraphThickening

end Canon
