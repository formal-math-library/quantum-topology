import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Boundary
import Canon.Other.Proofs.Lemmas.Topology.CollarHom
import Canon.Other.Proofs.Lemmas.Manifold.JordanDisc
import Canon.Other.Proofs.Lemmas.Topology.EdgeLoop
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Cutting a surface along a circle and capping the two sides

The data of a surgery of a surface along a collared circle, and its first consequences: loops
pushed off the circle die after capping, and the boundary does not change.
-/

noncomputable section

open Set Function Topology Filter Metric

namespace Canon

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- An open embedding whose range holds all boundary points matches the boundaries. -/
def boundaryHomeomorphOfIsOpenEmbedding {n : ℕ} {f : X → Y} (hf : IsOpenEmbedding f)
    (hcov : manifoldBoundary n Y ⊆ range f) : manifoldBoundary n X ≃ₜ manifoldBoundary n Y :=
  (hf.isEmbedding.homeomorphImage (manifoldBoundary n X)).trans (Homeomorph.setCongr (by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (mem_manifoldBoundary_iff_of_isOpenEmbedding hf x).2 hx
    · intro hy
      obtain ⟨x, rfl⟩ := hcov hy
      exact ⟨x, (mem_manifoldBoundary_iff_of_isOpenEmbedding hf x).1 hy, rfl⟩))

/-- The filter of the points of a collar side that approach the middle level. -/
def towardWall (J : Set ℝ) : Filter (Circle × J) :=
  comap (fun z => (z.2 : ℝ)) (𝓝 0)

/-- `Y` with the points `p` and `q` arises from `X` by cutting along the collared circle and
capping: outside the circle `X` is `Y` without the two points, and the positive side of the
collar runs into `p`, the negative one into `q`. -/
structure IsCutAndCap {e : C(Circle × ℝ, X)} (he : IsOpenEmbedding e) (j : C(Collar.rest e, Y))
    (p q : Y) : Prop where
  /-- The map is an open embedding. -/
  isOpenEmbedding : IsOpenEmbedding j
  /-- The two points differ. -/
  ne : p ≠ q
  /-- The first point is inside the surface. -/
  mem_interior_left : p ∈ manifoldInterior 2 Y
  /-- The second point is inside the surface. -/
  mem_interior_right : q ∈ manifoldInterior 2 Y
  /-- Only the two points are not reached. -/
  range_eq : range j = {p, q}ᶜ
  /-- The positive side runs into the first point. -/
  tendsto_left : Tendsto (fun z => j (Collar.side he (J := Ioi 0) (by simp) z))
    (towardWall (Ioi 0)) (𝓝 p)
  /-- The negative side runs into the second point. -/
  tendsto_right : Tendsto (fun z => j (Collar.side he (J := Iio 0) (by simp) z))
    (towardWall (Iio 0)) (𝓝 q)

/-- A point of the cylinder `S¹ × ℝ` is interior. -/
theorem mem_manifoldInterior_circle_prod_real (z : Circle × ℝ) :
    z ∈ manifoldInterior 2 (Circle × ℝ) := by
  let c := chartAt (EuclideanSpace ℝ (Fin 1)) z.1
  let L : (EuclideanSpace ℝ (Fin 1) × ℝ) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    ((((PiLp.homeomorph 2 (fun _ : Fin 1 => ℝ)).trans (Homeomorph.funUnique (Fin 1) ℝ)).prodCongr
      (Homeomorph.refl ℝ)).trans Homeomorph.finTwoArrow.symm).trans
      (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).symm
  exact ⟨(c.prod (OpenPartialHomeomorph.refl ℝ)).trans L.toOpenPartialHomeomorph,
    by simp [c]⟩

variable {e : C(Circle × ℝ, X)}

/-- A point on the middle circle of a collar is interior. -/
theorem mem_manifoldInterior_collar (he : IsOpenEmbedding e) (z : Circle × ℝ) :
    e z ∈ manifoldInterior 2 X := by
  by_contra hb
  exact (mem_manifoldBoundary_iff_of_isOpenEmbedding he z).1 hb
    (mem_manifoldInterior_circle_prod_real z)

/-- The boundary of a surface lies off the middle circle of a collar. -/
theorem manifoldBoundary_subset_rest (he : IsOpenEmbedding e) :
    manifoldBoundary 2 X ⊆ Collar.rest e := by
  rintro x hx ⟨z, -, rfl⟩
  exact hx (mem_manifoldInterior_collar he z)

/-- The middle circle of a collar in a Hausdorff space is closed. -/
theorem isClosed_wall [T2Space X] (e : C(Circle × ℝ, X)) : IsClosed (e '' (univ ×ˢ {0})) := by
  have : IsCompact (univ ×ˢ {0} : Set (Circle × ℝ)) := isCompact_univ.prod isCompact_singleton
  exact (this.image e.continuous).isClosed

/-- Loops of a surface are small in every open part. -/
theorem IsTopologicalManifoldWithBoundary.exists_nhds_loops_null {n : ℕ} [NeZero n]
    (h : IsTopologicalManifoldWithBoundary n X) (U : Set X) (hU : IsOpen U) (x : U) :
    ∃ V ∈ 𝓝 x, ∀ (a : U) (l : Path a a), (∀ t, l t ∈ V) → l.Homotopic (Path.refl a) := by
  obtain ⟨V, -, hVo, hxV, hV⟩ :=
      (h.of_isOpenEmbedding hU.isOpenEmbedding_subtypeVal).exists_isSimplyConnected_nhds
        x univ univ_mem
  refine ⟨V, hVo.mem_nhds hxV, fun a l hl => hV.path_homotopic (range_subset_iff.2 hl) ?_⟩
  rw [Path.refl_range]
  exact singleton_subset_iff.2 (l.source ▸ hl 0)

/-- A circle that runs into a point through a family of circles is null-homotopic: every loop in
it dies. -/
theorem loop_eq_refl_of_tendsto (g : C(Circle × Ioi (0 : ℝ), Y)) {p : Y}
    (hg : Tendsto g (towardWall (Ioi 0)) (𝓝 p)) (s : C(Circle, Y))
    (hs : ∀ u, s u = g (u, ⟨1, by simp⟩)) {y₀ : Circle} (c : Path y₀ y₀) :
    Path.Homotopic.Quotient.mk (c.map s.continuous) = Path.Homotopic.Quotient.refl (s y₀) := by
  classical
  let dir : ℂ → Circle := fun v => Circle.exp (Complex.arg v)
  have hdir : ∀ v : ℂ, v ≠ 0 → (dir v : ℂ) = v / ‖v‖ := fun v hv => by
    rw [eq_div_iff (by simpa using hv), mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I v
  let F : ℂ → Y := fun v => if hv : v = 0 then p else g (dir v, ⟨‖v‖, norm_pos_iff.2 hv⟩)
  have hF : Continuous F := by
    refine continuous_iff_continuousAt.2 fun v => ?_
    rcases eq_or_ne v 0 with rfl | hv
    · intro V hV
      rw [show F 0 = p from dif_pos rfl] at hV
      obtain ⟨A, hA, hAV⟩ := hg hV
      obtain ⟨ε, hε, hεA⟩ := Metric.mem_nhds_iff.1 hA
      refine Metric.mem_nhds_iff.2 ⟨ε, hε, fun w hw => ?_⟩
      show F w ∈ V
      by_cases h0 : w = 0
      · rw [show F w = p from dif_pos h0]
        exact mem_of_mem_nhds hV
      · rw [show F w = g (dir w, ⟨‖w‖, norm_pos_iff.2 h0⟩) from dif_neg h0]
        exact hAV (hεA (by simpa [dist_eq_norm] using hw))
    · refine ContinuousOn.continuousAt ?_ (isOpen_compl_singleton.mem_nhds hv)
      rw [continuousOn_iff_continuous_domRestrict]
      have hd : Continuous fun w : ({0}ᶜ : Set ℂ) => dir w := by
        refine (Topology.IsEmbedding.subtypeVal.continuous_iff).2 ?_
        have : Continuous fun w : ({0}ᶜ : Set ℂ) => (w : ℂ) / ‖(w : ℂ)‖ :=
          continuous_subtype_val.div (by fun_prop) fun w => by
            simp only [ne_eq, Complex.ofReal_eq_zero, norm_eq_zero]
            exact w.2
        exact this.congr fun w => (hdir w w.2).symm
      refine Continuous.congr (f := fun w : ({0}ᶜ : Set ℂ) =>
        g (dir w, ⟨‖(w : ℂ)‖, norm_pos_iff.2 w.2⟩))
        (g.continuous.comp (hd.prodMk ((continuous_norm.comp continuous_subtype_val).subtype_mk _)))
        fun w => ?_
      rw [Set.domRestrict_apply]
      exact (show F w = g (dir w, ⟨‖(w : ℂ)‖, norm_pos_iff.2 w.2⟩) from
        dif_neg (show (w : ℂ) ≠ 0 from w.2)).symm
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  let D : C(closedBall (0 : ℂ) 1, Y) := ⟨fun v => F v, hF.comp continuous_subtype_val⟩
  let i : C(Circle, closedBall (0 : ℂ) 1) :=
    ⟨fun u => ⟨u, by simp [Circle.norm_coe]⟩,
      continuous_subtype_val.subtype_mk fun u : Circle => (by simp [Circle.norm_coe])⟩
  have hDi : ∀ u : Circle, D (i u) = s u := fun u => by
    have hd : dir u = u := Subtype.ext (by simp [hdir _ (Circle.coe_ne_zero u), Circle.norm_coe])
    rw [hs]
    show F u = _
    rw [show F u = g (dir u, ⟨‖(u : ℂ)‖, norm_pos_iff.2 (Circle.coe_ne_zero u)⟩) from
      dif_neg (Circle.coe_ne_zero u), hd]
    congr 2
    exact Subtype.ext (Circle.norm_coe u)
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic (c.map i.continuous) (Path.refl (i y₀))
  refine Path.Homotopic.Quotient.eq.2 ⟨
    { toFun := fun z => D (H z)
      continuous_toFun := D.continuous.comp H.continuous
      map_zero_left := fun t => by simp [← hDi]
      map_one_left := fun t => by simp [← hDi]
      prop' := fun r t ht => by
        show D (H (r, t)) = _
        rw [show H (r, t) = (c.map i.continuous) t from H.prop' r t ht]
        simp [hDi] }⟩

namespace IsCutAndCap

variable {he : IsOpenEmbedding e} {j : C(Collar.rest e, Y)} {p q : Y} (h : IsCutAndCap he j p q)
include h

/-- A loop pushed to the positive side dies after capping. -/
theorem map_pushPlus (y₀ : Circle) (c : Path y₀ y₀) :
    FundamentalGroup.map j _ (Collar.pushPlus he y₀ c) = 1 :=
  loop_eq_refl_of_tendsto (j.comp (Collar.side he (J := Ioi 0) (by simp))) h.tendsto_left
    (j.comp (Collar.level he one_ne_zero)) (fun _ => rfl) c

/-- A loop pushed to the negative side dies after capping. -/
theorem map_pushMinus (y₀ : Circle)
    (β : Path (Collar.level he (neg_ne_zero.2 one_ne_zero) y₀ : Collar.rest e)
      (Collar.level he one_ne_zero y₀)) (c : Path y₀ y₀) :
    FundamentalGroup.map j _ (Collar.pushMinus he y₀ β c) = 1 := by
  let ν : C(Circle × Ioi (0 : ℝ), Circle × Iio (0 : ℝ)) :=
    ⟨fun z => (z.1, ⟨-(z.2 : ℝ), neg_lt_zero.2 (mem_Ioi.1 z.2.2)⟩), by fun_prop⟩
  have hν : Tendsto ν (towardWall (Ioi 0)) (towardWall (Iio 0)) := by
    refine tendsto_comap_iff.2 ?_
    have := (continuous_neg.tendsto (0 : ℝ)).comp
      (tendsto_comap (f := fun z : Circle × Ioi (0 : ℝ) => (z.2 : ℝ)) (x := 𝓝 0))
    simpa [towardWall, comp_def, ν] using this
  have hc := loop_eq_refl_of_tendsto
    ((j.comp (Collar.side he (J := Iio 0) (by simp))).comp ν) (h.tendsto_right.comp hν)
    (j.comp (Collar.level he (neg_ne_zero.2 one_ne_zero))) (fun _ => rfl) c
  show Path.Homotopic.Quotient.mk ((β.symm.trans ((c.map
    (Collar.level he (neg_ne_zero.2 one_ne_zero)).continuous).trans β)).map j.continuous) =
      Path.Homotopic.Quotient.refl _
  rw [Path.map_trans, Path.map_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_trans,
    show Path.Homotopic.Quotient.mk ((c.map
      (Collar.level he (neg_ne_zero.2 one_ne_zero)).continuous).map j.continuous) =
        Path.Homotopic.Quotient.refl _ from hc,
    Path.Homotopic.Quotient.refl_trans, ← Path.map_symm, Path.Homotopic.Quotient.mk_symm]
  simp

/-- Cutting and capping keeps the boundary. -/
theorem nonempty_boundary_homeomorph [T2Space X] :
    Nonempty (manifoldBoundary 2 X ≃ₜ manifoldBoundary 2 Y) := by
  have hj : manifoldBoundary 2 Y ⊆ range j := fun y hy => by
    rw [h.range_eq]
    rintro (rfl | rfl)
    exacts [hy h.mem_interior_left, hy h.mem_interior_right]
  have : IsOpen (Collar.rest e) := (isClosed_wall e).isOpen_compl
  exact ⟨(boundaryHomeomorphOfIsOpenEmbedding this.isOpenEmbedding_subtypeVal (by
    rw [Subtype.range_coe]
    exact manifoldBoundary_subset_rest he)).symm.trans
      (boundaryHomeomorphOfIsOpenEmbedding h.isOpenEmbedding hj)⟩

end IsCutAndCap

end Canon
