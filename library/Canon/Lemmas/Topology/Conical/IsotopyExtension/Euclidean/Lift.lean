/-
Lifting partial families along local diffeomorphisms of a Euclidean coordinate.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Euclidean.Basic
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Euclidean.Glue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Lifts along local diffeomorphisms of the coordinate

Let `q` be a local diffeomorphism on an open set `D` of coordinates which is injective at distances
less than `ρ`.  A point with coordinate `v` in `D` lies over the point translated to the
coordinate `q v`.  A partial family whose values have coordinates close to a value of `q` lifts to
one of the part over `D`; the lift of the inverse is the inverse of the lift, and a translation
which keeps `q` commutes with the lift.

## Main definitions

* `Topology.IsLocalDiffeoCoordinate q D ρ`, `Topology.branch`.
* `Topology.EuclideanFactor.lift`: the lift.

## Main results

* `Topology.EuclideanFactor.lift_eq`: the lift at a point whose target branch is known.
* `Topology.EuclideanFactor.mem_lift_source_shift`, `Topology.EuclideanFactor.lift_fn_shift`: the
  lift commutes with translations which keep `q`.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : ConicallySmoothStratifiedSpace}

/-- The map `q` is a local diffeomorphism on the open set `D`, injective at distances less than
`ρ`. -/
structure IsLocalDiffeoCoordinate (q : V → V) (D : Set V) (ρ : ℝ) : Prop where
  /-- The set is open. -/
  isOpen : IsOpen D
  /-- The map is smooth. -/
  contDiffOn : ContDiffOn ℝ (⊤ : ℕ∞) q D
  /-- Its derivative is invertible. -/
  bijective_fderiv : ∀ v ∈ D, Function.Bijective (fderiv ℝ q v)
  /-- It is injective at small distances. -/
  eq_of_dist_lt : ∀ v ∈ D, ∀ w ∈ D, dist v w < ρ → q v = q w → v = w

open Classical in
/-- The point of `D` within `ρ / 2` of `v` which `q` takes to `u`. -/
def branch (q : V → V) (D : Set V) (ρ : ℝ) (v u : V) : V :=
  if h : ∃ w ∈ D, dist w v < ρ / 2 ∧ q w = u then h.choose else v

namespace IsLocalDiffeoCoordinate

variable {q : V → V} {D : Set V} {ρ : ℝ} (hq : IsLocalDiffeoCoordinate q D ρ)

include hq

theorem branch_eq {v w u : V} (hw : w ∈ D) (hd : dist w v < ρ / 2) (hu : q w = u) :
    branch q D ρ v u = w := by
  have hex : ∃ w ∈ D, dist w v < ρ / 2 ∧ q w = u := ⟨w, hw, hd, hu⟩
  obtain ⟨hcD, hcd, hcu⟩ := hex.choose_spec
  rw [branch, dif_pos hex]
  refine hq.eq_of_dist_lt _ hcD _ hw ((dist_triangle_right _ _ v).trans_lt ?_) (hcu.trans hu.symm)
  linarith

/-- Near each point of `D` the map has a smooth right inverse. -/
theorem exists_localInverse [FiniteDimensional ℝ V] {w : V} (hw : w ∈ D) :
    ∃ (O : Set V) (s : V → V), IsOpen O ∧ q w ∈ O ∧ ContDiffOn ℝ (⊤ : ℕ∞) s O ∧
      s (q w) = w ∧ ∀ u ∈ O, s u ∈ D ∧ q (s u) = u := by
  have hd : ∀ v ∈ D, ∃ L : V ≃L[ℝ] V, HasFDerivAt q (L : V →L[ℝ] V) v ∧
      ContDiffAt ℝ (⊤ : ℕ∞) q v := fun v hv => by
    have hc : ContDiffAt ℝ (⊤ : ℕ∞) q v := hq.contDiffOn.contDiffAt (hq.isOpen.mem_nhds hv)
    refine ⟨(LinearEquiv.ofBijective (fderiv ℝ q v : V →ₗ[ℝ] V)
      (hq.bijective_fderiv v hv)).toContinuousLinearEquiv, ?_, hc⟩
    exact (hc.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨L, hL, hc⟩ := hd w hw
  let P := hc.toOpenPartialHomeomorph q hL (by simp)
  have hP : ⇑P = q := hc.toOpenPartialHomeomorph_coe hL (by simp)
  have hPw : w ∈ P.source := hc.mem_toOpenPartialHomeomorph_source hL (by simp)
  refine ⟨P.target ∩ P.symm ⁻¹' D, P.symm,
    P.continuousOn_symm.isOpen_inter_preimage P.open_target hq.isOpen, ?_, fun u hu => ?_, ?_,
    fun u hu => ⟨hu.2, hP ▸ P.right_inv hu.1⟩⟩
  · have h := P.map_source hPw
    rw [hP] at h
    refine ⟨h, ?_⟩
    rw [mem_preimage, show P.symm (q w) = w from hP ▸ P.left_inv hPw]
    exact hw
  · obtain ⟨L', hL', hc'⟩ := hd _ hu.2
    exact (P.contDiffAt_symm hu.1 (hP.symm ▸ hL') (hP.symm ▸ hc')).contDiffWithinAt
  · exact hP ▸ P.left_inv hPw

end IsLocalDiffeoCoordinate

namespace EuclideanFactor

variable (P : EuclideanFactor V Y)

/-- The point over which a point lies. -/
def down (q : V → V) (y : Y.carrier) : Y.carrier := P.shift (q (P.coord y) - P.coord y) y

/-- Where a partial family lifts. -/
def liftSource (q : V → V) (D : Set V) (ρ : ℝ) (F : PartialFamily E Y) : Set (E × Y.carrier) :=
  {z | z.2 ∈ P.over D ∧ (z.1, P.down q z.2) ∈ F.source ∧ F.fn (z.1, P.down q z.2) ∈ P.domain ∧
    ∃ w ∈ D, dist w (P.coord z.2) < ρ / 2 ∧ q w = P.coord (F.fn (z.1, P.down q z.2))}

/-- The lift of the map of a partial family. -/
def liftFn (q : V → V) (D : Set V) (ρ : ℝ) (F : PartialFamily E Y) (z : E × Y.carrier) :
    Y.carrier :=
  let x := F.fn (z.1, P.down q z.2)
  P.shift (branch q D ρ (P.coord z.2) (P.coord x) - P.coord x) x

variable {P} {q : V → V} {D : Set V} {ρ : ℝ}

theorem down_mem {y : Y.carrier} (hy : y ∈ P.domain) : P.down q y ∈ P.domain :=
  P.shift_mem _ hy

theorem coord_down {y : Y.carrier} (hy : y ∈ P.domain) : P.coord (P.down q y) = q (P.coord y) := by
  rw [down, P.coord_shift _ hy, add_sub_cancel]

theorem height_down {y : Y.carrier} (hy : y ∈ P.domain) : P.height (P.down q y) = P.height y :=
  P.height_shift _ hy

/-- A translation which keeps `q` does not change the point below. -/
theorem down_shift {γ : V} {y : Y.carrier} (hy : y ∈ P.domain)
    (hγ : q (P.coord y + γ) = q (P.coord y)) : P.down q (P.shift γ y) = P.down q y := by
  rw [down, down, P.coord_shift _ hy, hγ, P.shift_shift _ _ hy]
  congr 1
  abel

variable (hq : IsLocalDiffeoCoordinate q D ρ)

include hq

theorem continuousOn_down : ContinuousOn (P.down q) (P.over D) :=
  P.continuousOn_shift.comp
    (((hq.contDiffOn.continuousOn.comp (P.continuousOn_coord.mono inter_subset_left)
      fun _ hy => hy.2).sub (P.continuousOn_coord.mono inter_subset_left)).prodMk continuousOn_id)
    fun _ hy => ⟨trivial, hy.1⟩

theorem lift_fn_eq {F : PartialFamily E Y} {z : E × Y.carrier} {w : V} (hw : w ∈ D)
    (hd : dist w (P.coord z.2) < ρ / 2) (hwq : q w = P.coord (F.fn (z.1, P.down q z.2))) :
    P.liftFn q D ρ F z =
      P.shift (w - P.coord (F.fn (z.1, P.down q z.2))) (F.fn (z.1, P.down q z.2)) := by
  rw [liftFn, hq.branch_eq hw hd hwq]

theorem symm_liftFn_liftFn {F : PartialFamily E Y} {z : E × Y.carrier}
    (hz : z ∈ P.liftSource q D ρ F) :
    (z.1, P.liftFn q D ρ F z) ∈ P.liftSource q D ρ F.symm ∧
      P.liftFn q D ρ F.symm (z.1, P.liftFn q D ρ F z) = z.2 := by
  obtain ⟨⟨hy, hyD⟩, hs, hm, w, hw, hd, hwq⟩ := hz
  rw [lift_fn_eq hq hw hd hwq]
  set x := F.fn (z.1, P.down q z.2) with hx
  have hc : P.coord (P.shift (w - P.coord x) x) = w := by
    rw [P.coord_shift _ hm, add_sub_cancel]
  have hdown : P.down q (P.shift (w - P.coord x) x) = x := by
    rw [down, hc, P.shift_shift _ _ hm, hwq]
    simpa using P.shift_zero hm
  have hback : F.symm.fn (z.1, x) = P.down q z.2 := F.symm_fn_fn hs
  refine ⟨⟨⟨P.shift_mem _ hm, show P.coord _ ∈ D by rw [hc]; exact hw⟩, ?_, ?_,
    P.coord z.2, hyD, ?_, ?_⟩, ?_⟩
  · rw [hdown]
    exact F.mk_fn_mem_target hs
  · simp only [hdown, hback]
    exact down_mem hy
  · simp only [hc]
    rwa [dist_comm]
  · simp only [hdown, hback, coord_down hy]
  · rw [lift_fn_eq hq hyD (by simp only [hc]; rwa [dist_comm])
      (by simp only [hdown, hback, coord_down hy])]
    simp only [hdown, hback, coord_down hy]
    rw [down, P.shift_shift _ _ hy]
    simpa using P.shift_zero hy

variable [FiniteDimensional ℝ V]

theorem exists_lift_local {F : PartialFamily E Y} {z : E × Y.carrier}
    (hz : z ∈ P.liftSource q D ρ F) :
    ∃ N, IsOpen N ∧ z ∈ N ∧ N ⊆ P.liftSource q D ρ F ∧
      ContinuousOn (P.liftFn q D ρ F) N ∧ IsConicallySmoothFamilyOn E N (P.liftFn q D ρ F) := by
  obtain ⟨hy, hs, hm, w, hw, hd, hwq⟩ := hz
  obtain ⟨O, s, hO, hwO, hsO, hsw, hsD⟩ := hq.exists_localInverse hw
  let G : E × Y.carrier → Y.carrier := fun a => F.fn (a.1, P.down q a.2)
  let inner : Set (E × Y.carrier) :=
    (univ ×ˢ P.over D) ∩ (fun a => (a.1, P.down q a.2)) ⁻¹' F.source
  have hdown : ContinuousOn (fun a : E × Y.carrier => (a.1, P.down q a.2)) (univ ×ˢ P.over D) :=
    continuousOn_fst.prodMk ((continuousOn_down hq).comp continuousOn_snd fun a ha => ha.2)
  have hinner : IsOpen inner :=
    hdown.isOpen_inter_preimage (isOpen_univ.prod (isOpen_over hq.isOpen)) F.open_source
  have hG : ContinuousOn G inner :=
    F.continuousOn_fn.comp (hdown.mono inter_subset_left) fun a ha => ha.2
  let mid : Set (E × Y.carrier) := inner ∩ G ⁻¹' P.over O
  have hmid : IsOpen mid := hG.isOpen_inter_preimage hinner (isOpen_over hO)
  have hcoordG : ContinuousOn (fun a => P.coord (G a)) mid :=
    P.continuousOn_coord.comp (hG.mono inter_subset_left) fun a ha => ha.2.1
  have hbr : ContinuousOn (fun a => (s (P.coord (G a)), P.coord a.2)) mid :=
    (hsO.continuousOn.comp hcoordG fun a ha => ha.2.2).prodMk
      (P.continuousOn_coord.comp continuousOn_snd fun a ha => ha.1.1.2.1)
  let N : Set (E × Y.carrier) :=
    mid ∩ (fun a => (s (P.coord (G a)), P.coord a.2)) ⁻¹' {p | dist p.1 p.2 < ρ / 2}
  have hN : IsOpen N :=
    hbr.isOpen_inter_preimage hmid (isOpen_lt (by fun_prop) continuous_const)
  have heq : EqOn (P.liftFn q D ρ F)
      (fun a => P.shift (s (P.coord (G a)) - P.coord (G a)) (G a)) N := fun a ha =>
    lift_fn_eq hq (hsD _ ha.1.2.2).1 ha.2 (hsD _ ha.1.2.2).2
  refine ⟨N, hN, ⟨⟨⟨⟨trivial, hy⟩, hs⟩, hm, ?_⟩, ?_⟩, fun a ha => ?_, ?_, ?_⟩
  · show P.coord (G z) ∈ O
    exact hwq ▸ hwO
  · show dist (s (P.coord (G z))) (P.coord z.2) < ρ / 2
    rw [show P.coord (G z) = q w from hwq.symm, hsw]
    exact hd
  · exact ⟨ha.1.1.1.2, ha.1.1.2, ha.1.2.1, _, (hsD _ ha.1.2.2).1, ha.2, (hsD _ ha.1.2.2).2⟩
  · refine (P.continuousOn_shift.comp (((hsO.continuousOn.comp hcoordG fun a ha => ha.2.2).sub
      hcoordG).prodMk (hG.mono inter_subset_left)) fun a ha => ⟨trivial, ha.2.1⟩).mono
      inter_subset_left |>.congr heq
  · have h1 : IsConicallySmoothFamilyOn E (univ ×ˢ P.over D) fun a => P.down q a.2 :=
      (P.smooth_shift E (univ ×ˢ D) (fun p => q p.2 - p.2) (isOpen_univ.prod hq.isOpen)
        ((hq.contDiffOn.comp contDiff_snd.contDiffOn fun p hp => hp.2).sub
          contDiff_snd.contDiffOn)).mono fun a ha => ⟨ha.2.1, trivial, ha.2.2⟩
    have h2 : IsConicallySmoothFamilyOn E inner G :=
      F.smooth.comp (h1.mono inter_subset_left)
        (continuous_snd.comp_continuousOn (hdown.mono inter_subset_left)) fun a ha => ha.2
    have h3 : IsConicallySmoothFamilyOn E N
        fun a => P.shift (s (P.coord (G a)) - P.coord (G a)) (G a) :=
      (P.smooth_shift E (univ ×ˢ O) (fun p => s p.2 - p.2) (isOpen_univ.prod hO)
        ((hsO.comp contDiff_snd.contDiffOn fun p hp => hp.2).sub contDiff_snd.contDiffOn)).comp
        (h2.mono fun a ha => ha.1.1) (hG.mono fun a ha => ha.1.1)
        fun a ha => ⟨ha.1.2.1, trivial, ha.1.2.2⟩
    exact h3.congr heq

theorem isOpen_liftSource (F : PartialFamily E Y) : IsOpen (P.liftSource q D ρ F) :=
  isOpen_iff_forall_mem_open.2 fun _ hz =>
    let ⟨N, hN, hzN, hsub, _⟩ := exists_lift_local hq hz
    ⟨N, hsub, hN, hzN⟩

theorem continuousOn_liftFn (F : PartialFamily E Y) :
    ContinuousOn (P.liftFn q D ρ F) (P.liftSource q D ρ F) := fun _ hz =>
  let ⟨_, hN, hzN, _, hc, _⟩ := exists_lift_local hq hz
  (hc.continuousAt (hN.mem_nhds hzN)).continuousWithinAt

theorem isConicallySmoothFamilyOn_liftFn (F : PartialFamily E Y) :
    IsConicallySmoothFamilyOn E (P.liftSource q D ρ F) (P.liftFn q D ρ F) :=
  .of_eventuallyEq fun _ hz =>
    let ⟨N, hN, hzN, _, _, hs⟩ := exists_lift_local hq hz
    ⟨N, _, hN.mem_nhds hzN, fun _ _ => rfl, hs⟩

variable (P) in
/-- The lift of a partial family. -/
def lift (F : PartialFamily E Y) : PartialFamily E Y :=
  PartialFamily.ofMaps (P.liftFn q D ρ F) (P.liftFn q D ρ F.symm) (P.liftSource q D ρ F)
    (P.liftSource q D ρ F.symm) (isOpen_liftSource hq F) (isOpen_liftSource hq F.symm)
    (fun _ hz => symm_liftFn_liftFn hq hz)
    (fun _ hz => by simpa using symm_liftFn_liftFn hq hz)
    (continuousOn_liftFn hq F) (continuousOn_liftFn hq F.symm)
    (isConicallySmoothFamilyOn_liftFn hq F) (isConicallySmoothFamilyOn_liftFn hq F.symm)

/-- The lift at a point whose target branch is known. -/
theorem lift_eq {F : PartialFamily E Y} {z : E × Y.carrier} {w : V} (hy : z.2 ∈ P.over D)
    (hs : (z.1, P.down q z.2) ∈ F.source) (hm : F.fn (z.1, P.down q z.2) ∈ P.domain) (hw : w ∈ D)
    (hd : dist w (P.coord z.2) < ρ / 2) (hwq : q w = P.coord (F.fn (z.1, P.down q z.2))) :
    z ∈ (P.lift hq F).source ∧ (P.lift hq F).fn z =
      P.shift (w - P.coord (F.fn (z.1, P.down q z.2))) (F.fn (z.1, P.down q z.2)) :=
  ⟨⟨hy, hs, hm, w, hw, hd, hwq⟩, lift_fn_eq hq hw hd hwq⟩

/-- A translation which keeps `D` and `q` keeps the source of the lift. -/
theorem mem_lift_source_shift {F : PartialFamily E Y} {γ : V} (hD : ∀ v ∈ D, v + γ ∈ D)
    (hγ : ∀ v ∈ D, q (v + γ) = q v) {e : E} {y : Y.carrier} (hz : (e, y) ∈ (P.lift hq F).source) :
    (e, P.shift γ y) ∈ (P.lift hq F).source := by
  obtain ⟨⟨hy, hyD⟩, hs, hm, w, hw, hd, hwq⟩ := hz
  have hdn : P.down q (P.shift γ y) = P.down q y := down_shift hy (hγ _ hyD)
  refine ⟨⟨P.shift_mem _ hy, ?_⟩, ?_, ?_, w + γ, hD _ hw, ?_, ?_⟩
  · rw [mem_preimage, P.coord_shift _ hy]
    exact hD _ hyD
  · rw [hdn]; exact hs
  · rw [hdn]; exact hm
  · rw [P.coord_shift _ hy, dist_add_right]
    exact hd
  · rw [hdn, hγ _ hw]
    exact hwq

/-- The lift commutes with translations which keep `D` and `q`. -/
theorem lift_fn_shift {F : PartialFamily E Y} {γ : V} (hD : ∀ v ∈ D, v + γ ∈ D)
    (hγ : ∀ v ∈ D, q (v + γ) = q v) {e : E} {y : Y.carrier} (hz : (e, y) ∈ (P.lift hq F).source) :
    (P.lift hq F).fn (e, P.shift γ y) = P.shift γ ((P.lift hq F).fn (e, y)) := by
  obtain ⟨⟨hy, hyD⟩, hs, hm, w, hw, hd, hwq⟩ := hz
  have hdn : P.down q (P.shift γ y) = P.down q y := down_shift hy (hγ _ hyD)
  show P.liftFn q D ρ F _ = P.shift γ (P.liftFn q D ρ F _)
  rw [lift_fn_eq hq hw hd hwq, lift_fn_eq hq (w := w + γ) (hD _ hw)
    (by rw [P.coord_shift _ hy, dist_add_right]; exact hd)
    (by simp only [hdn]; rw [hγ _ hw]; exact hwq)]
  simp only [hdn]
  rw [P.shift_shift _ _ hm]
  congr 1
  abel

end EuclideanFactor

end Topology
