import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscRetreat
import Canon.Other.Proofs.Lemmas.Manifold.LevelSurfaceEuler
import Canon.Other.Proofs.Lemmas.Manifold.Regular.Pair
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Puncture
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Base.EdgeTopology
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.CoverSheet
import Canon.Other.Proofs.Lemmas.Topology.CircleMapLoop
import Mathlib.Analysis.Complex.Tietze

/-!
# The edge of the part of a core in the piece

The part of a core in the piece is bounded by the edge of the core there and the mouth. This edge
is connected, and a loop of it that bounds a disc in the part bounds one in it.

Route: the rim of the mouth is the circle of the disc. A loop of the edge is moved off a point of
the mouth and from there radially into the edge of the core, which is injective in the core and
retracts onto the edge of the part.

## Main results

* `Canon.Sutured.Frame.exists_mouth_map`
* `Canon.Sutured.Frame.isConnected_coreEdge`
* `Canon.Sutured.Frame.discsRetreat_coreEdge`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- Next to a regular common zero the second function takes either sign on the zeros of the
first. -/
theorem frequently_eq_zero_and_pos {f g : N → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) {x : N} (hfx : f x = 0) (hgx : g x = 0)
    (hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, g y)) x)) {s : ℝ} (hne : s ≠ 0) :
    ∃ᶠ y in 𝓝 x, f y = 0 ∧ 0 < s * g y := by
  obtain ⟨e, hxe, he⟩ := exists_regularPairChart hf hg hs
  have hex : e x = ((0, 0), (e x).2) := Prod.ext (by rw [he x hxe, hfx, hgx]) rfl
  set γ : ℝ → (ℝ × ℝ) × ℝ := fun r => ((0, r * s), (e x).2)
  have hγ : Continuous γ := by fun_prop
  have hγ0 : γ 0 = e x := by rw [hex]; simp [γ]
  have ht : Tendsto (fun r => e.symm (γ r)) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have h := ((e.continuousAt_symm (e.map_source hxe)).comp_of_eq hγ.continuousAt hγ0).tendsto
    rw [comp_apply, hγ0, e.left_inv hxe] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine ht.frequently (Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hγ.continuousAt.eventually_mem
    (e.open_target.mem_nhds (hγ0 ▸ e.map_source hxe)))] with r (hr : 0 < r) hrt
  have h := he _ (e.map_target hrt)
  rw [e.right_inv hrt] at h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  refine ⟨h1.symm, ?_⟩
  rw [← show r * s = g (e.symm (γ r)) from h2, show s * (r * s) = r * (s * s) by ring]
  exact mul_pos hr (mul_self_pos.2 hne)

namespace Sutured.Frame

variable [T2Space N] [NormalSpace N] {O : Set N} {P : Piece N} (F : Frame O P) (i : Fin F.card)

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [NormalSpace N] in
/-- The zeros of the lesser of the height and a core. -/
theorem min_height_core_eq_zero_iff {x : N} : min (P.height x) (F.core i x) = 0 ↔
    P.height x = 0 ∧ 0 ≤ F.core i x ∨ F.core i x = 0 ∧ 0 ≤ P.height x := by
  rcases le_total (P.height x) (F.core i x) with h | h
  · rw [min_eq_left h]
    exact ⟨fun h0 => .inl ⟨h0, h0 ▸ h⟩,
      fun h' => h'.elim (·.1) fun ⟨h0, h1⟩ => le_antisymm (h0 ▸ h) h1⟩
  · rw [min_eq_right h]
    exact ⟨fun h0 => .inr ⟨h0, h0 ▸ h⟩,
      fun h' => h'.elim (fun ⟨h0, h1⟩ => le_antisymm (h0 ▸ h) h1) (·.1)⟩

omit [T2Space N] in
/-- The mouth is a disc with the rim on the circle. -/
theorem exists_mouth_map :
    ∃ (a : N → ℂ) (b : ℂ → N), Continuous a ∧ Continuous b ∧
      (∀ z, P.height (b z) = 0 ∧ 0 ≤ F.core i (b z)) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → a (b z) = z) ∧
      ∀ x, P.height x = 0 → 0 ≤ F.core i x →
        b (a x) = x ∧ ‖a x‖ ≤ 1 ∧ (F.core i x = 0 ↔ ‖a x‖ = 1) := by
  obtain ⟨m⟩ := F.mouth i
  set M := {x | P.height x = 0 ∧ 0 ≤ F.core i x}
  have hM : IsClosed M := (isClosed_eq P.continuous_height continuous_const).inter
    (isClosed_le continuous_const (F.isStage i).isCompactSide.contMDiff.continuous)
  obtain ⟨a, ha⟩ := ContinuousMap.exists_restrict_eq hM
    ⟨fun x => (m x : ℂ), continuous_subtype_val.comp m.continuous⟩
  have ha' : ∀ x : M, a x = m x := fun x => DFunLike.congr_fun ha x
  let b : ℂ → N := fun z => m.symm ⟨Chartwise.discRetraction z, Chartwise.discRetraction_mem z⟩
  have hb : Continuous b := continuous_subtype_val.comp (m.symm.continuous.comp
    (Chartwise.continuous_discRetraction.subtype_mk _))
  have hab : ∀ z : ℂ, ‖z‖ ≤ 1 → a (b z) = z := fun z hz => by
    rw [ha' (m.symm _), m.apply_symm_apply]
    exact Chartwise.discRetraction_of_mem (mem_closedBall_zero_iff.2 hz)
  have hba : ∀ x : M, b (a x) = x := fun x => by
    have h : (⟨Chartwise.discRetraction (a x), Chartwise.discRetraction_mem _⟩ :
        closedBall (0 : ℂ) 1) = m x := Subtype.ext (by
      show Chartwise.discRetraction (a x) = _
      rw [ha' x, Chartwise.discRetraction_of_mem (m x).2])
    show (m.symm _ : N) = x
    rw [h, m.symm_apply_apply]
  have hle : ∀ x : M, ‖a x‖ ≤ 1 := fun x => by
    rw [ha' x]
    exact mem_closedBall_zero_iff.1 (m x).2
  refine ⟨a, b, a.continuous, hb, fun z => (m.symm _).2, hab, fun x h0 hk =>
    ⟨hba ⟨x, h0, hk⟩, hle ⟨x, h0, hk⟩, ?_⟩⟩
  have hk' : Continuous fun y : P.edge => F.core i y :=
    (F.isStage i).isCompactSide.contMDiff.continuous.comp continuous_subtype_val
  obtain ⟨ψ, hψ⟩ := Piece.hasPlaneCharts_edge (P := P) ⟨x, h0⟩
  constructor
  · intro hx0
    by_contra hne
    -- inside the disc the mouth is a neighbourhood in the edge
    set W := ball (0 : ℂ) 1 ∩ (fun z => (⟨b z, (m.symm _).2.1⟩ : P.edge)) ⁻¹' ψ.source
    have hW : IsOpen W :=
      isOpen_ball.inter (ψ.open_source.preimage (hb.subtype_mk _))
    have hopen : IsOpen ((fun z => ψ ⟨b z, (m.symm _).2.1⟩) '' W) :=
      isOpen_image_of_continuousOn_injOn hW
        (ψ.continuousOn.comp (hb.subtype_mk _).continuousOn fun z hz => hz.2)
        fun u hu v hv e => by
          rw [← hab u (mem_ball_zero_iff.1 hu.1).le, ← hab v (mem_ball_zero_iff.1 hv.1).le,
            show b u = b v from congrArg (fun y : P.edge => (y : N)) (ψ.injOn hu.2 hv.2 e)]
    have hmem : ψ ⟨x, h0⟩ ∈ (fun z => ψ ⟨b z, (m.symm _).2.1⟩) '' W :=
      ⟨a x, ⟨mem_ball_zero_iff.2 ((hle ⟨x, h0, hk⟩).lt_of_ne hne),
        show (⟨b (a x), _⟩ : P.edge) ∈ ψ.source from by simpa only [hba ⟨x, h0, hk⟩] using hψ⟩,
        congrArg ψ (Subtype.ext (hba ⟨x, h0, hk⟩))⟩
    obtain ⟨U, hU, hxU, hUM⟩ : ∃ U, IsOpen U ∧ x ∈ U ∧
        ∀ y ∈ U, P.height y = 0 → 0 ≤ F.core i y := by
      obtain ⟨U, hU, heq⟩ := isOpen_induced_iff.1 (ψ.isOpen_inter_preimage hopen)
      refine ⟨U, hU, heq.ge (show (⟨x, h0⟩ : P.edge) ∈ _ from ⟨hψ, hmem⟩), fun y hyU hy => ?_⟩
      obtain ⟨hys, z, hz, e⟩ := heq.le (show (⟨y, hy⟩ : P.edge) ∈ Subtype.val ⁻¹' U from hyU)
      have e' : b z = y := congrArg (fun u : P.edge => (u : N)) (ψ.injOn hz.2 hys e)
      exact e' ▸ (m.symm _).2.2
    obtain ⟨y, hy, hy0, hy1⟩ := ((frequently_eq_zero_and_pos P.isCompactSide.contMDiff
      (F.isStage i).isCompactSide.contMDiff h0 hx0 (F.core_transverse i x h0 hx0)
      (neg_ne_zero.2 (one_ne_zero (α := ℝ)))).and_eventually (hU.eventually_mem hxU)).exists.imp
        fun y hy => And.intro hy.2 hy.1
    linarith [hUM y hy hy0]
  · intro h1
    by_contra hne
    -- off the rim the mouth has an open image in the plane
    set W := ψ.target ∩ ψ.symm ⁻¹' {y : P.edge | 0 < F.core i y}
    have hW : IsOpen W :=
      ψ.isOpen_inter_preimage_symm (isOpen_lt continuous_const hk')
    have hWM : ∀ v ∈ W, (ψ.symm v : N) ∈ M := fun v hv => ⟨(ψ.symm v).2, le_of_lt hv.2⟩
    have hopen : IsOpen ((fun v => a (ψ.symm v)) '' W) :=
      isOpen_image_of_continuousOn_injOn hW (a.continuous.comp_continuousOn
        (continuous_subtype_val.comp_continuousOn (ψ.continuousOn_symm.mono inter_subset_left)))
        fun u hu v hv e => ψ.symm.injOn hu.1 hv.1 (Subtype.ext (by
          rw [← hba ⟨_, hWM u hu⟩, ← hba ⟨_, hWM v hv⟩]
          exact congrArg b e))
    have hsub : (fun v => a (ψ.symm v)) '' W ⊆ closedBall (0 : ℂ) 1 :=
      image_subset_iff.2 fun v hv => mem_closedBall_zero_iff.2 (hle ⟨_, hWM v hv⟩)
    have hxW : a x ∈ (fun v => a (ψ.symm v)) '' W :=
      ⟨ψ ⟨x, h0⟩, ⟨ψ.map_source hψ, show 0 < F.core i (ψ.symm _ : N) by
        rw [ψ.left_inv hψ]; exact hk.lt_of_ne' hne⟩, by simp only [ψ.left_inv hψ]⟩
    have h2 := interior_maximal hsub hopen hxW
    rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff, h1] at h2
    exact lt_irrefl _ h2

omit [T2Space N] [NormalSpace N] in
/-- The edge of a core in the piece is in the closure of its part off the discs. -/
private theorem mem_closure_collar {x : N} (hx : F.core i x = 0) (h0 : 0 ≤ P.height x) :
    x ∈ closure {y | 0 < P.height y ∧ F.core i y = 0 ∧ F.disc y ≠ 1} := by
  have hh := P.isCompactSide.contMDiff
  have hk := (F.isStage i).isCompactSide.contMDiff
  have hin : ∀ {y}, F.core i y = 0 → 0 < P.height y →
      y ∈ closure {z | 0 < P.height z ∧ F.core i z = 0 ∧ F.disc z ≠ 1} := fun {y} hy hy0 => by
    by_cases hd : F.disc y = 1
    swap
    · exact subset_closure ⟨hy0, hy, hd⟩
    have hoff : y ∈ offCores P F.core := ⟨hy0.le, fun j => by
      by_cases hj : j = i
      · exact hj ▸ hy.le
      · exact le_of_not_gt fun h => (F.disjoint hj).le_bot ⟨h.le, hy.ge⟩⟩
    have hs := F.transverse_core i y ⟨hoff, hd⟩ hy
    refine mem_closure_iff_frequently.2 (((frequently_eq_zero_and_pos hk
      (Complex.imCLM.contMDiff.comp F.contMDiff) hy (by simp [hd]) hs one_ne_zero).and_eventually
        (P.continuous_height.continuousAt.eventually (lt_mem_nhds hy0))).mono fun z hz =>
          ⟨hz.2, hz.1.1, fun h => ?_⟩)
    simpa [h] using hz.1.2
  rcases h0.eq_or_lt with h | h
  · refine closure_minimal (fun y (hy : F.core i y = 0 ∧ 0 < P.height y) => hin hy.1 hy.2)
      isClosed_closure (mem_closure_iff_frequently.2 ?_)
    refine (frequently_eq_zero_and_pos hk hh hx h.symm (Canon.surjective_mfderiv_swap_pair
      ((hk x).mdifferentiableAt (by simp)) ((hh x).mdifferentiableAt (by simp))
      (F.core_transverse i x h.symm hx)) one_ne_zero).mono fun y hy => ⟨hy.1, ?_⟩
    simpa using hy.2
  · exact hin hx h

omit [T2Space N] in
/-- The edge of the part of a core in the piece is connected. -/
theorem isConnected_coreEdge : IsConnected {x | min (P.height x) (F.core i x) = 0} := by
  obtain ⟨a, b, -, hb, hbM, hab, hM⟩ := F.exists_mouth_map i
  set C := {y | 0 < P.height y ∧ F.core i y = 0 ∧ F.disc y ≠ 1}
  have hCc : closure C ⊆ {y | F.core i y = 0 ∧ 0 ≤ P.height y} :=
    closure_minimal (fun y hy => ⟨hy.2.1, hy.1.le⟩)
      ((isClosed_eq (F.isStage i).isCompactSide.contMDiff.continuous continuous_const).inter
        (isClosed_le continuous_const P.continuous_height))
  have hrim : F.core i (b 1) = 0 :=
    ((hM _ (hbM 1).1 (hbM 1).2).2.2).2 (by rw [hab 1 (by simp)]; simp)
  have heq : {x | min (P.height x) (F.core i x) = 0} = range b ∪ closure C := by
    ext x
    rw [mem_ofPred_eq, F.min_height_core_eq_zero_iff i]
    refine ⟨fun h => h.imp (fun h' => ⟨a x, (hM x h'.1 h'.2).1⟩)
      fun h' => F.mem_closure_collar i h'.1 h'.2, fun h => h.imp ?_ fun h' => hCc h'⟩
    rintro ⟨z, rfl⟩
    exact hbM z
  rw [heq]
  exact IsConnected.union ⟨b 1, mem_range_self 1, F.mem_closure_collar i hrim (hbM 1).1.ge⟩
    (isConnected_range hb) (⟨⟨b 1, F.mem_closure_collar i hrim (hbM 1).1.ge⟩,
      (F.isPreconnected_collar i).closure⟩)

/-- A loop of the edge of the part of a core in the piece that bounds a disc in the part bounds
one in the edge, if this edge is a surface. -/
theorem discsRetreat_coreEdge
    (hY : HasPlaneCharts {x | min (P.height x) (F.core i x) = 0}) :
    Chartwise.DiscsRetreat {x | 0 ≤ P.height x ∧ 0 ≤ F.core i x}
      {x | min (P.height x) (F.core i x) = 0} := by
  classical
  obtain ⟨a, b, ha, hb, hbM, hab, hM⟩ := F.exists_mouth_map i
  set E := {x | min (P.height x) (F.core i x) = 0}
  have hEiff : ∀ {x}, x ∈ E ↔
      P.height x = 0 ∧ 0 ≤ F.core i x ∨ F.core i x = 0 ∧ 0 ≤ P.height x :=
    fun {x} => F.min_height_core_eq_zero_iff i
  have hk := (F.isStage i).isCompactSide.contMDiff.continuous
  have := hY.locallyPathConnectedSpace
  have := isConnected_iff_connectedSpace.1 (F.isConnected_coreEdge i)
  have : PathConnectedSpace E := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let p : E := ⟨b 0, hEiff.2 (.inl (hbM 0))⟩
  have hp : p ∈ manifoldInterior 2 E := by
    obtain ⟨e, he⟩ := hY p
    exact ⟨e.trans Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph,
      by simpa using he⟩
  obtain ⟨hpath, hsurj⟩ := isPathConnected_compl_point_and_surjective hp
  -- from the rest of the edge radially into the edge of the core
  have hne : ∀ y : ({p}ᶜ : Set E), P.height y.1.1 = 0 → a y.1.1 ≠ 0 := fun y hy h => y.2
    (Subtype.ext (show (y.1 : N) = b 0 by
      rw [← h, (hM _ hy ((hEiff.1 y.1.2).elim (·.2) (·.1.ge))).1]))
  let G : unitInterval × ({p}ᶜ : Set E) → N := fun q =>
    if P.height q.2.1.1 = 0 then
      b (((1 - (q.1 : ℝ)) + (q.1 : ℝ) / ‖a q.2.1.1‖) • a q.2.1.1)
    else q.2.1.1
  have hval : Continuous fun q : unitInterval × ({p}ᶜ : Set E) => (q.2.1.1 : N) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
  have hfix : ∀ q : unitInterval × ({p}ᶜ : Set E),
      F.core i q.2.1.1 = 0 → G q = q.2.1.1 := fun q hq => by
    simp only [G]
    split_ifs with h
    · obtain ⟨h1, -, h2⟩ := hM _ h hq.ge
      rw [h2.1 hq, div_one, sub_add_cancel, one_smul, h1]
    · rfl
  have hG : Continuous G := by
    refine continuousOn_univ.1 ?_
    rw [show (univ : Set (unitInterval × ({p}ᶜ : Set E))) =
      {q | P.height q.2.1.1 = 0} ∪ {q | F.core i q.2.1.1 = 0} from
        (eq_univ_of_forall fun q => (hEiff.1 q.2.1.2).imp (·.1) (·.1)).symm]
    refine ContinuousOn.union_of_isClosed ?_ (hval.continuousOn.congr hfix)
      (isClosed_eq (P.continuous_height.comp hval) continuous_const)
      (isClosed_eq (hk.comp hval) continuous_const)
    refine ContinuousOn.congr (f := fun q : unitInterval × ({p}ᶜ : Set E) =>
      b (((1 - (q.1 : ℝ)) + (q.1 : ℝ) / ‖a q.2.1.1‖) • a q.2.1.1))
      (hb.comp_continuousOn (ContinuousOn.fun_smul ?_ (ha.comp hval).continuousOn))
      fun q (hq : P.height q.2.1.1 = 0) => if_pos hq
    have hfst : Continuous fun q : unitInterval × ({p}ᶜ : Set E) => (q.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact (continuous_const.sub hfst).continuousOn.add (hfst.continuousOn.div
      (ha.comp hval).norm.continuousOn fun q hq => norm_ne_zero_iff.2 (hne q.2 hq))
  have hGE : ∀ q, G q ∈ E := fun q => by
    simp only [G]
    split_ifs with h
    exacts [hEiff.2 (.inl (hbM _)), q.2.1.2]
  have hG0 : ∀ y, G (0, y) = y.1.1 := fun y => by
    simp only [G]
    split_ifs with h
    · simp [(hM _ h ((hEiff.1 y.1.2).elim (·.2) (·.1.ge))).1]
    · rfl
  have hG1 : ∀ y, F.core i (G (1, y)) = 0 ∧ 0 ≤ P.height (G (1, y)) := fun y => by
    simp only [G]
    split_ifs with h
    · refine ⟨((hM _ (hbM _).1 (hbM _).2).2.2).2 ?_, (hbM _).1.ge⟩
      have hz : ‖((1 - ((1 : unitInterval) : ℝ)) + ((1 : unitInterval) : ℝ) / ‖a y.1.1‖) •
          a y.1.1‖ = 1 := by
        simp [hne y h]
      rw [hab _ hz.le, hz]
    · exact (hEiff.1 y.1.2).elim (fun h' => absurd h'.1 h) id
  -- the retraction of the edge of the core
  let r : {x | F.core i x = 0} → N := fun y => if 0 ≤ P.height y.1 then y.1 else b (a y.1)
  have hr : Continuous r := by
    refine continuous_if_le continuous_const (P.continuous_height.comp continuous_subtype_val)
      continuous_subtype_val.continuousOn
      ((hb.comp ha).comp continuous_subtype_val).continuousOn fun y hy => ?_
    exact ((hM _ hy.symm (show F.core i y.1 = 0 from y.2).ge).1).symm
  have hrE : ∀ y, r y ∈ E := fun y => by
    simp only [r]
    split_ifs with h
    exacts [hEiff.2 (.inr ⟨y.2, h⟩), hEiff.2 (.inl (hbM _))]
  let rE : C({x | F.core i x = 0}, E) := ⟨fun y => ⟨r y, hrE y⟩, hr.subtype_mk _⟩
  have hEA : E ⊆ {x | 0 ≤ P.height x ∧ 0 ≤ F.core i x} := fun x hx =>
    (hEiff.1 hx).elim (fun h => ⟨h.1.ge, h.2⟩) fun h => ⟨h.2, h.1.ge⟩
  let inc : C(E, {x | 0 ≤ F.core i x}) :=
    ⟨fun y => ⟨y.1, (hEA y.2).2⟩, continuous_subtype_val.subtype_mk _⟩
  refine .of_nullhomotopic fun γ γ' he hnull => ?_
  have hcore : (inc.comp γ).Nullhomotopic := by
    rw [show inc.comp γ = (⟨fun x => ⟨x.1, x.2.2⟩, continuous_subtype_val.subtype_mk _⟩ :
        C({x | 0 ≤ P.height x ∧ 0 ≤ F.core i x}, {x | 0 ≤ F.core i x})).comp γ' from
      ContinuousMap.ext fun z => Subtype.ext (he z)]
    exact hnull.comp_right _
  by_cases hall : ∀ z, γ z = p
  · exact ⟨p, by rw [show γ = ContinuousMap.const _ p from ContinuousMap.ext hall]⟩
  push Not at hall
  obtain ⟨z₀, hz₀⟩ := hall
  let R : C(Circle, Circle) := ⟨fun z => z₀ * z, continuous_const.mul continuous_id⟩
  let R' : C(Circle, Circle) := ⟨fun z => z₀⁻¹ * z, continuous_const.mul continuous_id⟩
  suffices h : (γ.comp R).Nullhomotopic by
    rw [show γ = (γ.comp R).comp R' from ContinuousMap.ext fun z => by simp [R, R']]
    exact h.comp_left _
  set δ := γ.comp R
  have hδ : δ 1 ≠ p := by simpa [δ, R] using hz₀
  obtain ⟨l, hl, hlhom⟩ := exists_path_homotopic_of_surjective hpath
    (hsurj ⟨δ 1, hδ⟩) hδ hδ (turnLoop.map δ.continuous)
  have hloop : δ.Homotopic l.circleCurve := by
    convert homotopic_circleCurve hlhom using 1
    refine ContinuousMap.ext fun z => ?_
    obtain ⟨t, rfl⟩ := surjective_exp_two_pi z
    simp [Path.circleCurve_exp, turnLoop]
  have hoff : ∀ z, l.circleCurve z ∈ ({p}ᶜ : Set E) := fun z => by
    obtain ⟨t, rfl⟩ := surjective_exp_two_pi z
    rw [Path.circleCurve_exp]
    exact hl t
  let l' : C(Circle, ({p}ᶜ : Set E)) := ⟨fun z => ⟨l.circleCurve z, hoff z⟩,
    l.circleCurve.continuous.subtype_mk _⟩
  let δE : C(Circle, {x | F.core i x = 0}) :=
    ⟨fun z => ⟨G (1, l' z), (hG1 _).1⟩,
      (hG.comp (continuous_const.prodMk l'.continuous)).subtype_mk _⟩
  have hradial : l.circleCurve.Homotopic (rE.comp δE) := ⟨{
    toFun := fun q => ⟨G (q.1, l' q.2), hGE _⟩
    continuous_toFun :=
      (hG.comp (continuous_fst.prodMk (l'.continuous.comp continuous_snd))).subtype_mk _
    map_zero_left := fun z => Subtype.ext (hG0 _)
    map_one_left := fun z => Subtype.ext (if_pos (hG1 (l' z)).2).symm }⟩
  have hEnull : δE.Nullhomotopic := by
    refine (F.isStage i).hasInjectiveEdge.discsRetreat.nullhomotopic δE
      (inc.comp (rE.comp δE)) (fun z => (if_pos (hG1 (l' z)).2).symm) ?_
    obtain ⟨c, hc⟩ := hcore.comp_left R
    refine ⟨c, ?_⟩
    exact (((ContinuousMap.Homotopic.refl inc).comp (hloop.trans hradial)).symm).trans hc
  obtain ⟨c, hc⟩ := hEnull.comp_right rE
  exact ⟨c, (hloop.trans hradial).trans hc⟩

end Sutured.Frame

end Canon

end
