import Canon.Other.Proofs.FactorizationHomology.PunctureInterval
import Canon.Other.Proofs.Lemmas.FactorizationHomology.OpenSubsurface
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# The loop round a puncture contracts in the filled surface

In the surface with the puncture filled in, the disc looping round the puncture can be moved across
it while the pushed family of discs rests, so the loop is null-homotopic there.

## Main results

* `Canon.DiscEmbeddings.homotopic_punctureLoop_includeOpen`: the loop is homotopic to the constant
  loop in the filled surface.
-/

open Set Metric Topology
open scoped unitInterval

noncomputable section

namespace Canon.DiscEmbeddings

universe u

variable {S : Type u} [TopologicalSpace S] [T2Space S] {o : SurfaceOrientation S}
  (d : DiscEmbeddings o 1) {r : ℕ}
  (e : DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r)

theorem crossingPoint_mem {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : ‖-(1 / 4 * w) + 1 / 8 * z‖ < 3 / 8 := by
  rw [mem_closedBall_zero_iff] at hw
  rw [mem_ball_zero_iff] at hz
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_neg, norm_mul, norm_mul]
  norm_num
  linarith

theorem crossingPoint_mem_ball {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : -(1 / 4 * w) + 1 / 8 * z ∈ ball (0 : ℂ) 1 :=
  mem_ball_zero_iff.2 ((crossingPoint_mem hw hz).trans (by norm_num))

/-- A pushed disc stays out of the round region through which the marked disc crosses. -/
theorem coord_symm_ne_push {z : ℂ} (hz : ‖z‖ < 3 / 8) (y : ({d.centrePoint}ᶜ : Set S)) :
    d.coord.symm z ≠ (d.punctureInterval.push y : S) := by
  intro h
  have hz1 : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (hz.trans (by norm_num))
  have h' : d.coord.symm z = d.pushPoint 1 (y : S) := h
  by_cases hy : (y : S) ∈ d.coord.source
  · rw [d.pushPoint_of_mem 1 hy] at h'
    have := d.injOn_coord_symm hz1 (radialPush_mem (by simp) (d.coord_mem_ball hy)) h'
    rw [this, norm_radialPush zero_le_one (d.coord_ne_zero hy y.2)] at hz
    linarith [lt_pushRadius_one (norm_pos_iff.2 (d.coord_ne_zero hy y.2))]
  · rw [d.pushPoint_of_notMem 1 hy] at h'
    exact hy (h' ▸ d.coord.map_target (d.coord_target.symm ▸ hz1))

/-- The crossing disc followed by the pushed family, as a map into the filled surface. -/
def crossingMap (w : closedBall (0 : ℂ) 1) : C(Fin (r + 1) × PlaneDisc, S) where
  toFun q := Fin.cases (d.coord.symm (-(1 / 4 * (w : ℂ)) + 1 / 8 * (q.2 : ℂ)))
    (fun i => (d.punctureInterval.push (e.1 (i, q.2)) : S)) q.1
  continuous_toFun := continuous_prod_of_discrete_left.2 <| Fin.cases
    (d.continuousOn_coord_symm.comp_continuous (by fun_prop)
      fun z => crossingPoint_mem_ball w.2 z.2)
    fun i => continuous_subtype_val.comp (d.punctureInterval.push.continuous.comp
      (e.1.continuous.comp (Continuous.prodMk_right i)))

theorem crossingMap_zero (w : closedBall (0 : ℂ) 1) (z : PlaneDisc) :
    d.crossingMap e w (0, z) = d.coord.symm (-(1 / 4 * (w : ℂ)) + 1 / 8 * (z : ℂ)) :=
  rfl

theorem crossingMap_succ (w : closedBall (0 : ℂ) 1) (i : Fin r) (z : PlaneDisc) :
    d.crossingMap e w (i.succ, z) = (d.punctureInterval.push (e.1 (i, z)) : S) :=
  rfl

theorem isOpenEmbedding_crossingMap_zero (w : closedBall (0 : ℂ) 1) :
    IsOpenEmbedding fun z : PlaneDisc => d.crossingMap e w (0, z) := by
  refine .of_continuous_injective_isOpenMap
    ((d.crossingMap e w).continuous.comp (Continuous.prodMk_right 0)) (fun z z' h => ?_)
    fun V hV => ?_
  · rw [crossingMap_zero, crossingMap_zero] at h
    have := d.injOn_coord_symm (crossingPoint_mem_ball w.2 z.2)
      (crossingPoint_mem_ball w.2 z'.2) h
    exact Subtype.ext (by linear_combination 8 * this)
  · have hW := ((Homeomorph.mulLeft₀ (1 / 8 : ℂ) (by norm_num)).trans
      (Homeomorph.addLeft (-(1 / 4 * (w : ℂ))))).isOpenMap _
        (isOpen_ball.isOpenMap_subtype_val _ hV)
    convert d.coord.symm.isOpen_image_of_subset_source hW (by
      rintro _ ⟨_, ⟨z, -, rfl⟩, rfl⟩
      rw [OpenPartialHomeomorph.symm_source, coord_target]
      exact crossingPoint_mem_ball w.2 z.2) using 1
    simp only [image_image]
    rfl

theorem isOpenEmbedding_crossingMap_succ (w : closedBall (0 : ℂ) 1) (i : Fin r) :
    IsOpenEmbedding fun z : PlaneDisc => d.crossingMap e w (i.succ, z) := by
  have hincl : IsOpenEmbedding (Prod.mk i : PlaneDisc → Fin r × PlaneDisc) :=
    .of_continuous_injective_isOpenMap (Continuous.prodMk_right i)
      (fun _ _ h => congrArg Prod.snd h) fun V hV => by
        rw [← singleton_prod]
        exact (isOpen_discrete _).prod hV
  exact (isClosed_singleton.isOpen_compl).isOpenEmbedding_subtypeVal.comp
    ((d.punctureInterval.isOpenEmbedding_pushBy 1).comp (e.2.1.comp hincl))

theorem injective_crossingMap (w : closedBall (0 : ℂ) 1) :
    Function.Injective (d.crossingMap e w) := by
  rintro ⟨i, z⟩ ⟨j, z'⟩ h
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => exact Prod.ext rfl ((d.isOpenEmbedding_crossingMap_zero e w).injective h)
    | succ j =>
      rw [crossingMap_zero, crossingMap_succ] at h
      exact absurd h (d.coord_symm_ne_push (crossingPoint_mem w.2 z.2) _)
  | succ i =>
    induction j using Fin.cases with
    | zero =>
      rw [crossingMap_zero, crossingMap_succ] at h
      exact absurd h.symm (d.coord_symm_ne_push (crossingPoint_mem w.2 z'.2) _)
    | succ j =>
      rw [crossingMap_succ, crossingMap_succ] at h
      have h' := e.2.1.injective (a₁ := (i, z)) (a₂ := (j, z'))
        ((d.punctureInterval.isOpenEmbedding_pushBy 1).injective (Subtype.ext h))
      exact Prod.ext (congrArg Fin.succ (Prod.ext_iff.1 h').1) (Prod.ext_iff.1 h').2

theorem isPositiveEmbedding_crossingMap (w : closedBall (0 : ℂ) 1) :
    IsPositiveEmbedding o (d.crossingMap e w) := by
  refine ⟨.of_continuous_injective_isOpenMap (ContinuousMap.continuous _)
    (d.injective_crossingMap e w) fun V hV => ?_, fun i z hz => ?_⟩
  · rw [show V = ⋃ i, Prod.mk i '' (Prod.mk i ⁻¹' V) by ext ⟨i, z⟩; simp, image_iUnion]
    refine isOpen_iUnion fun i => ?_
    rw [image_image]
    induction i using Fin.cases with
    | zero =>
      exact (d.isOpenEmbedding_crossingMap_zero e w).isOpenMap _
        (hV.preimage (Continuous.prodMk_right 0))
    | succ i =>
      exact (d.isOpenEmbedding_crossingMap_succ e w i).isOpenMap _
        (hV.preimage (Continuous.prodMk_right i.succ))
  · induction i using Fin.cases with
    | zero =>
      refine ((d.isPositiveAt_coord_symm (crossingPoint_mem_ball w.2 hz)).comp
        ((isPlaneOrientationPreservingAt_affine (a := 1 / 8) (by norm_num)
            (-(1 / 4 * (w : ℂ))) z).congr (g := fun v => -(1 / 4 * (w : ℂ)) + 1 / 8 * v)
          (Filter.Eventually.of_forall fun v => add_comm _ _))
        (f := fun v => -(1 / 4 * (w : ℂ)) + 1 / 8 * v)
        (by fun_prop) (isOpen_ball.mem_nhds (crossingPoint_mem_ball w.2 hz))
        d.continuousOn_coord_symm d.injOn_coord_symm).congr ?_
      filter_upwards [isOpen_ball.eventually_mem hz] with u hu
      simp only [Function.comp_apply, discToPlane, dif_pos hu]
      rfl
    | succ i =>
      refine (SurfaceOrientation.isPositiveAt_coe
        (d.punctureInterval.isPositiveAt_pushBy_comp 1 (e.2.2 i z hz))).congr ?_
      filter_upwards [isOpen_ball.eventually_mem hz] with u hu
      simp only [discToPlane, dif_pos hu]
      rfl

/-- The marked disc at a place of the round region round the puncture, beside the pushed family, in
the filled surface. -/
def crossingFamily (w : closedBall (0 : ℂ) 1) : DiscEmbeddings o (r + 1) :=
  ⟨d.crossingMap e w, d.isPositiveEmbedding_crossingMap e w⟩

theorem continuous_crossingFamily : Continuous (d.crossingFamily e) := by
  refine continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
  have h : Continuous fun q : Fin (r + 1) × (closedBall (0 : ℂ) 1 × PlaneDisc) =>
      (Fin.cases (d.coord.symm (-(1 / 4 * (q.2.1 : ℂ)) + 1 / 8 * (q.2.2 : ℂ)))
        (fun i => (d.punctureInterval.push (e.1 (i, q.2.2)) : S)) q.1 : S) :=
    continuous_prod_of_discrete_left.2 <| Fin.cases
      (d.continuousOn_coord_symm.comp_continuous (by fun_prop)
        fun q => crossingPoint_mem_ball q.1.2 q.2.2)
      fun i => continuous_subtype_val.comp (d.punctureInterval.push.continuous.comp
        (e.1.continuous.comp (continuous_const.prodMk continuous_snd)))
  refine (h.comp ((continuous_fst.comp continuous_snd).prodMk
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)) :
      Continuous fun p : closedBall (0 : ℂ) 1 × (Fin (r + 1) × PlaneDisc) =>
        (p.2.1, (p.1, p.2.2)))).congr ?_
  rintro ⟨w, i, z⟩
  induction i using Fin.cases with
  | zero => exact (d.crossingMap_zero e w z).symm
  | succ i => exact (d.crossingMap_succ e w i z).symm

/-- The circle of directions as a loop in the closed unit disc. -/
def directionLoop : Path (⟨1, by simp⟩ : closedBall (0 : ℂ) 1) ⟨1, by simp⟩ where
  toFun t := ⟨Complex.exp ((2 * Real.pi * (t : ℝ) : ℝ) * Complex.I),
    mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I _).le⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp [Complex.exp_two_pi_mul_I])

/-- In the filled surface the loop of the marked disc round the puncture is null-homotopic. -/
theorem homotopic_punctureLoop_includeOpen :
    ((d.punctureLoop e).map (includeOpen (o := o) (U := {d.centrePoint}ᶜ)
      isClosed_singleton.isOpen_compl).continuous).Homotopic (Path.refl _) := by
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have h1 : d.crossingFamily e ⟨1, by simp⟩ = includeOpen (o := o)
      isClosed_singleton.isOpen_compl (d.punctureInterval.join r e) := by
    refine Subtype.ext (ContinuousMap.ext ?_)
    rintro ⟨i, z⟩
    induction i using Fin.cases with
    | zero => simp [crossingFamily, PushOffDisc.join]; rfl
    | succ i => rfl
  have h := (SimplyConnectedSpace.paths_homotopic directionLoop (Path.refl _)).map
    ⟨d.crossingFamily e, d.continuous_crossingFamily e⟩
  refine Eq.mp ?_ (h.pathCast h1.symm h1.symm)
  congr 1 <;> refine Path.ext (funext fun t => Subtype.ext (ContinuousMap.ext ?_)) <;>
    rintro ⟨i, z⟩
  · induction i using Fin.cases <;> rfl
  · exact congrArg (fun f : DiscEmbeddings o (r + 1) => f.1 (i, z)) h1

end Canon.DiscEmbeddings

end
