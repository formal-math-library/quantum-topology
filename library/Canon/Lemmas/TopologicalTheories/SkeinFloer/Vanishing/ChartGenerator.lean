/-
The vanishing class in coordinates in which the function is a sum of squares.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.LogLocus
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Quadratic.ConeClasses
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.Convex.Contractible

/-!
# The vanishing class in quadratic coordinates

Let `e` be coordinates `(x, z)` in which `f` is the quadratic function of `z`, and let the
parameters range over a convex set, `z` over a ball.  Over the image the vanishing class of the
coordinate `z` generates the cohomology of the logarithms modulo the classes of a point, and the
image has only the classes of a point.  These images are a basis of neighbourhoods.

## Main results

* `FarTopology.SkeinFloer.isReducedGenerator_vanishingClass`.
* `FarTopology.SkeinFloer.pointClasses_logLocus_eq_top`, `pointClasses_coordinateBox_eq_top`.
* `FarTopology.SkeinFloer.exists_coordinateBox_subset`: the basis of neighbourhoods.
-/

open AlgebraicTopology Metric Set Filter Topology

universe w

noncomputable section

namespace FarTopology.SkeinFloer

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {d : ℕ}
  {U : Type} [TopologicalSpace U] (e : OpenPartialHomeomorph (Y × SplitCoord d) U)

/-- The image of the parameters in `C` and the vectors shorter than `r`. -/
def coordinateBox (C : Set Y) (r : ℝ) : Set U :=
  e '' germDomain C (EuclideanSpace ℝ (Fin (d + 1))) r

variable {e} {C : Set Y} {r : ℝ}

omit [NormedSpace ℝ Y] in
/-- A point of a box comes back to the domain of the box. -/
theorem symm_mem_germDomain (h : germDomain C (EuclideanSpace ℝ (Fin (d + 1))) r ⊆ e.source)
    {u : U} (hu : u ∈ coordinateBox e C r) :
    e.symm u ∈ germDomain C (EuclideanSpace ℝ (Fin (d + 1))) r ∧ u ∈ e.target ∧
      e (e.symm u) = u := by
  obtain ⟨p, hp, rfl⟩ := hu
  rw [e.left_inv (h hp)]
  exact ⟨hp, e.map_source (h hp), rfl⟩

/-- The coordinate of the quadratic function on a box. -/
def boxCoordinate (h : germDomain C (EuclideanSpace ℝ (Fin (d + 1))) r ⊆ e.source) :
    C(coordinateBox e C r, SplitCoord d) where
  toFun u := (e.symm u).2
  continuous_toFun := continuous_snd.comp
    (e.continuousOn_symm.comp_continuous continuous_subtype_val
      fun u => (symm_mem_germDomain h u.2).2.1)

variable {f : U → ℂ}

omit [NormedSpace ℝ Y] in
/-- The square of the coordinate is the function. -/
theorem splitSquare_boxCoordinate (h : germDomain C (EuclideanSpace ℝ (Fin (d + 1))) r ⊆ e.source)
    (hf : ∀ p ∈ germDomain C (EuclideanSpace ℝ (Fin (d + 1))) r, f (e p) = splitSquare p.2)
    (u : coordinateBox e C r) : splitSquare (boxCoordinate h u) = f u := by
  obtain ⟨h1, -, h3⟩ := symm_mem_germDomain h u.2
  conv_rhs => rw [← h3, hf _ h1]
  rfl

/-- The nearby fibre in coordinates and the logarithms over the box are homeomorphic. -/
def boxHomeomorph (h : germDomain C (EuclideanSpace ℝ (Fin (d + 1))) r ⊆ e.source)
    (hf : ∀ p ∈ germDomain C (EuclideanSpace ℝ (Fin (d + 1))) r, f (e p) = splitSquare p.2) :
    quadraticCover C (EuclideanSpace ℝ (Fin (d + 1))) r ≃ₜ logLocus f (coordinateBox e C r) where
  toFun p := ⟨(e (p.1.1, p.1.2.1), p.1.2.2), ⟨_, mem_germDomain p, rfl⟩,
    by rw [hf _ (mem_germDomain p)]; exact p.2.2.2.symm⟩
  invFun q := ⟨((e.symm q.1.1).1, (e.symm q.1.1).2, q.1.2), (symm_mem_germDomain h q.2.1).1.1,
    (symm_mem_germDomain h q.2.1).1.2, by
      rw [← hf _ (symm_mem_germDomain h q.2.1).1, (symm_mem_germDomain h q.2.1).2.2]
      exact q.2.2.symm⟩
  left_inv p := Subtype.ext (by
    change ((e.symm (e (p.1.1, p.1.2.1))).1, (e.symm (e (p.1.1, p.1.2.1))).2, p.1.2.2) = p.1
    rw [e.left_inv (h (mem_germDomain p))])
  right_inv q := Subtype.ext (Prod.ext (symm_mem_germDomain h q.2.1).2.2 rfl)
  continuous_toFun := by
    have hc : Continuous fun p : quadraticCover C (EuclideanSpace ℝ (Fin (d + 1))) r =>
        e (p.1.1, p.1.2.1) :=
      e.continuousOn.comp_continuous (by fun_prop) fun p => h (mem_germDomain p)
    exact (hc.prodMk (by fun_prop)).subtype_mk _
  continuous_invFun := by
    have hc : Continuous fun q : logLocus f (coordinateBox e C r) => e.symm q.1.1 :=
      e.continuousOn_symm.comp_continuous (by fun_prop) fun q => (symm_mem_germDomain h q.2.1).2.1
    exact ((continuous_fst.comp hc).prodMk
      ((continuous_snd.comp hc).prodMk (by fun_prop))).subtype_mk _

/-- The map of the nearby fibre in coordinates to the logarithms over the box. -/
def boxMap (h : germDomain C (EuclideanSpace ℝ (Fin (d + 1))) r ⊆ e.source)
    (hf : ∀ p ∈ germDomain C (EuclideanSpace ℝ (Fin (d + 1))) r, f (e p) = splitSquare p.2) :
    C(quadraticCover C (EuclideanSpace ℝ (Fin (d + 1))) r, logLocus f (coordinateBox e C r)) :=
  ⟨boxHomeomorph h hf, (boxHomeomorph h hf).continuous⟩

/-- A homeomorphism is bijective in cohomology. -/
theorem bijective_map_homeomorph (R : Type w) [CommRing R] {A B : Type} [TopologicalSpace A]
    [TopologicalSpace B] (φ : A ≃ₜ B) (n : ℕ) :
    Function.Bijective (singularCohomologyB.map R R n (φ : C(A, B))) := by
  have h1 : (singularCohomologyB.map R R n (φ : C(A, B))).comp
      (singularCohomologyB.map R R n (φ.symm : C(B, A))) = LinearMap.id := by
    rw [← singularCohomologyB.map_comp, Homeomorph.symm_comp_toContinuousMap,
      singularCohomologyB.map_id]
  have h2 : (singularCohomologyB.map R R n (φ.symm : C(B, A))).comp
      (singularCohomologyB.map R R n (φ : C(A, B))) = LinearMap.id := by
    rw [← singularCohomologyB.map_comp, Homeomorph.toContinuousMap_comp_symm,
      singularCohomologyB.map_id]
  exact ⟨Function.LeftInverse.injective (LinearMap.congr_fun h2),
    Function.RightInverse.surjective (LinearMap.congr_fun h1)⟩

omit [NormedSpace ℝ Y] in
/-- The direction of the coordinate is the projection of the nearby fibre to the sphere. -/
theorem directionMap_comp_boxHomeomorph
    (h : germDomain C (EuclideanSpace ℝ (Fin (d + 1))) r ⊆ e.source)
    (hf : ∀ p ∈ germDomain C (EuclideanSpace ℝ (Fin (d + 1))) r, f (e p) = splitSquare p.2) :
    (directionMap (boxCoordinate h) (splitSquare_boxCoordinate h hf)).comp
        (boxMap h hf) =
      quadraticCoverProj C (EuclideanSpace ℝ (Fin (d + 1))) r := by
  rw [← quadraticDirection_comp_toSquareLog, directionMap, ContinuousMap.comp_assoc]
  refine congrArg _ (ContinuousMap.ext fun p => Subtype.ext (Prod.ext ?_ rfl))
  exact congrArg Prod.snd (e.left_inv (h (mem_germDomain p)))

variable {R : Type w} [CommRing R]

/-- **The vanishing class of the coordinate generates** modulo the classes of a point. -/
theorem isReducedGenerator_vanishingClass
    (h : germDomain C (EuclideanSpace ℝ (Fin (d + 1))) r ⊆ e.source)
    (hf : ∀ p ∈ germDomain C (EuclideanSpace ℝ (Fin (d + 1))) r, f (e p) = splitSquare p.2)
    (hC : Convex ℝ C) {x₀ : Y} (hx₀ : x₀ ∈ C) (hr : 0 < r) :
    IsReducedGenerator R
      (vanishingClass R (boxCoordinate h) (splitSquare_boxCoordinate h hf)) := by
  have hb : Function.Bijective
      (singularCohomologyB.map R R d (boxMap h hf)) :=
    bijective_map_homeomorph R (boxHomeomorph h hf) d
  have h1 := (isReducedGenerator_sphereGenerator R d).map
    (bijective_map_quadraticCoverProj R R hC hx₀ hr d)
  rw [← directionMap_comp_boxHomeomorph h hf, ← singularCohomologyB.map_map] at h1
  intro c
  obtain ⟨a, ha, hu⟩ := h1 (singularCohomologyB.map R R d (boxMap h hf) c)
  have e' : ∀ b : R, singularCohomologyB.map R R d (boxMap h hf) c -
      b • singularCohomologyB.map R R d (boxMap h hf)
        (vanishingClass R (boxCoordinate h) (splitSquare_boxCoordinate h hf)) =
      singularCohomologyB.map R R d (boxMap h hf)
        (c - b • vanishingClass R (boxCoordinate h) (splitSquare_boxCoordinate h hf)) := fun b => by
    rw [map_sub, map_smul]
  refine ⟨a, (map_mem_pointClasses_iff hb.1).1 (e' a ▸ ha), fun b hb' => hu b ?_⟩
  show singularCohomologyB.map R R d (boxMap h hf) c -
    b • singularCohomologyB.map R R d (boxMap h hf)
      (vanishingClass R (boxCoordinate h) (splitSquare_boxCoordinate h hf)) ∈ _
  rw [e']
  exact map_mem_pointClasses _ hb' 

/-- In the other degrees the logarithms over a box have only classes of a point. -/
theorem pointClasses_logLocus_eq_top
    (h : germDomain C (EuclideanSpace ℝ (Fin (d + 1))) r ⊆ e.source)
    (hf : ∀ p ∈ germDomain C (EuclideanSpace ℝ (Fin (d + 1))) r, f (e p) = splitSquare p.2)
    (hC : Convex ℝ C) {x₀ : Y} (hx₀ : x₀ ∈ C) (hr : 0 < r) {n : ℕ} (hn : n ≠ d) :
    pointClasses R (logLocus f (coordinateBox e C r)) n = ⊤ := by
  have hb : Function.Bijective
      (singularCohomologyB.map R R n (boxMap h hf)) :=
    bijective_map_homeomorph R (boxHomeomorph h hf) n
  refine eq_top_iff.2 fun c _ => (map_mem_pointClasses_iff hb.1).1 ?_
  rw [pointClasses_quadraticCover_eq_top hC hx₀ hr hn]
  exact Submodule.mem_top

omit [NormedSpace ℝ Y] in
/-- The logarithms over a box are not empty. -/
theorem nonempty_logLocus_coordinateBox
    (h : germDomain C (EuclideanSpace ℝ (Fin (d + 1))) r ⊆ e.source)
    (hf : ∀ p ∈ germDomain C (EuclideanSpace ℝ (Fin (d + 1))) r, f (e p) = splitSquare p.2)
    {x₀ : Y} (hx₀ : x₀ ∈ C) (hr : 0 < r) :
    Nonempty (logLocus f (coordinateBox e C r)) :=
  ⟨boxHomeomorph h hf (quadraticCoverSection hx₀ hr (firstPole d))⟩

/-- The domain of a box is convex. -/
theorem convex_germDomain (hC : Convex ℝ C) :
    Convex ℝ (germDomain C (EuclideanSpace ℝ (Fin (d + 1))) r) := by
  refine hC.prod (t := {z : SplitCoord d | splitNormSq z < r ^ 2}) ?_
  have h1 : ConvexOn ℝ univ fun z : SplitCoord d => splitNormSq z :=
    ((convexOn_norm convex_univ).pow (fun z _ => norm_nonneg z) 2).comp_linearMap
        (LinearMap.fst ℝ _ _) |>.add
      (((convexOn_norm convex_univ).pow (fun z _ => norm_nonneg z) 2).comp_linearMap
        (LinearMap.snd ℝ _ _))
  simpa using h1.convex_lt (r ^ 2)

/-- A box has only the classes of a point. -/
theorem pointClasses_coordinateBox_eq_top
    (h : germDomain C (EuclideanSpace ℝ (Fin (d + 1))) r ⊆ e.source) (hC : Convex ℝ C) {x₀ : Y}
    (hx₀ : x₀ ∈ C) (hr : 0 < r) {n : ℕ} : pointClasses R (coordinateBox e C r) n = ⊤ := by
  have hne : (germDomain C (EuclideanSpace ℝ (Fin (d + 1))) r).Nonempty :=
    ⟨(x₀, 0), hx₀, by simp [splitNormSq, hr.ne', pow_two_pos_of_ne_zero]⟩
  have := (convex_germDomain hC).contractibleSpace hne
  let φ : coordinateBox e C r ≃ₜ germDomain C (EuclideanSpace ℝ (Fin (d + 1))) r :=
    { toFun := fun u => ⟨e.symm u, (symm_mem_germDomain h u.2).1⟩
      invFun := fun p => ⟨e p, mem_image_of_mem e p.2⟩
      left_inv := fun u => Subtype.ext (symm_mem_germDomain h u.2).2.2
      right_inv := fun p => Subtype.ext (e.left_inv (h p.2))
      continuous_toFun := (e.continuousOn_symm.comp_continuous continuous_subtype_val
        fun u => (symm_mem_germDomain h u.2).2.1).subtype_mk _
      continuous_invFun := (e.continuousOn.comp_continuous continuous_subtype_val
        fun p => h p.2).subtype_mk _ }
  have := φ.contractibleSpace
  exact pointClasses_eq_top_of_contractibleSpace

omit [NormedSpace ℝ Y] in
/-- **Boxes form a basis of neighbourhoods** of the points on the zero set of the coordinate. -/
theorem exists_coordinateBox_subset {x₀ : Y} (h₀ : (x₀, (0 : SplitCoord d)) ∈ e.source)
    {N : Set U} (hN : N ∈ 𝓝 (e (x₀, 0))) :
    ∃ δ > 0, germDomain (ball x₀ δ) (EuclideanSpace ℝ (Fin (d + 1))) δ ⊆ e.source ∧
      coordinateBox e (ball x₀ δ) δ ⊆ N ∧ IsOpen (coordinateBox e (ball x₀ δ) δ) ∧
      e (x₀, 0) ∈ coordinateBox e (ball x₀ δ) δ := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1
    (inter_mem (e.open_source.mem_nhds h₀) ((e.continuousAt h₀).preimage_mem_nhds hN))
  have hg : germDomain (ball x₀ δ) (EuclideanSpace ℝ (Fin (d + 1))) δ ⊆
      ball (x₀, (0 : SplitCoord d)) δ := fun p hp => by
    have hz := hp.2
    simp only [splitNormSq] at hz
    rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, Prod.norm_def, max_lt_iff]
    exact ⟨mem_ball.1 hp.1,
      (pow_lt_pow_iff_left₀ (norm_nonneg _) hδ.le two_ne_zero).1 (by nlinarith [sq_nonneg ‖p.2.2‖]),
      (pow_lt_pow_iff_left₀ (norm_nonneg _) hδ.le two_ne_zero).1 (by nlinarith [sq_nonneg ‖p.2.1‖])⟩
  refine ⟨δ, hδ, fun p hp => (hsub (hg hp)).1, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (hsub (hg hp)).2
  · refine e.isOpen_image_of_subset_source ?_ fun p hp => (hsub (hg hp)).1
    exact (isOpen_ball.preimage continuous_fst).inter
      (isOpen_lt ((((continuous_fst.comp continuous_snd).norm).pow 2).add
        (((continuous_snd.comp continuous_snd).norm).pow 2)) continuous_const)
  · exact ⟨(x₀, 0), ⟨mem_ball_self hδ, by simp [splitNormSq, hδ.ne', pow_two_pos_of_ne_zero]⟩, rfl⟩

end FarTopology.SkeinFloer
