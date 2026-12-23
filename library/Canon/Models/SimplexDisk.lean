import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Topology.Category.TopCat.Sphere

universe u

noncomputable section

namespace CategoryTheory.CellSanity

open CategoryTheory Limits

open Set Metric Simplicial

/-- The corner simplex `{y | 0 ≤ yᵢ, ∑ yᵢ ≤ 1}` in `ℝⁿ`. -/
def corner (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1}

/-- Forget the `0`-th barycentric coordinate. -/
def dropZero {n : ℕ} (x : Fin (n + 1) → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => x i.succ)

/-- Forgetting the `0`-th coordinate is continuous. -/
theorem continuous_dropZero (n : ℕ) : Continuous (dropZero (n := n)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_apply _)

/-- Put back the `0`-th barycentric coordinate. -/
def addZero {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) : Fin (n + 1) → ℝ :=
  Fin.cons (1 - ∑ i, y i) (fun i => y i)

/-- Putting back the `0`-th coordinate is continuous. -/
theorem continuous_addZero (n : ℕ) : Continuous (addZero (n := n)) := by
  refine continuous_pi fun j => ?_
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [addZero, Fin.cons_zero]
    exact continuous_const.sub
      (continuous_finsetSum _ fun i _ => (EuclideanSpace.proj i).continuous)
  · simp only [addZero, Fin.cons_succ]
    exact (EuclideanSpace.proj i).continuous

/-- A point of the corner simplex gives a point of the standard simplex. -/
theorem addZero_mem {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ corner n) :
    addZero y ∈ stdSimplex ℝ (Fin (n + 1)) := by
  refine ⟨fun j => ?_, ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) j
    · simp only [addZero, Fin.cons_zero]; linarith [hy.2]
    · simp only [addZero, Fin.cons_succ]; exact hy.1 i
  · simp [addZero, Fin.sum_univ_succ]

/-- The topological `n`-simplex is homeomorphic to the corner simplex. -/
def simplexCorner (n : ℕ) : stdSimplex ℝ (Fin (n + 1)) ≃ₜ corner n where
  toFun x := ⟨dropZero x.1, fun i => x.2.1 i.succ, by
    have := x.2.2
    rw [Fin.sum_univ_succ] at this
    simp only [dropZero]
    linarith [x.2.1 0]⟩
  invFun y := ⟨addZero y.1, addZero_mem y.2⟩
  left_inv x := by
    apply Subtype.ext
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · have := x.2.2
      rw [Fin.sum_univ_succ] at this
      simp only [addZero, dropZero, Fin.cons_zero]
      linarith
    · simp [addZero, dropZero]
  right_inv y := by
    apply Subtype.ext
    ext i
    simp [addZero, dropZero]
  continuous_toFun := ((continuous_dropZero n).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_addZero n).comp continuous_subtype_val).subtype_mk _

/-- The corner simplex is the image of the standard simplex. -/
theorem corner_eq_range (n : ℕ) :
    corner n = range (fun x => (simplexCorner n x : EuclideanSpace ℝ (Fin n))) := by
  ext y
  refine ⟨fun hy => ⟨(simplexCorner n).symm ⟨y, hy⟩, by simp⟩, ?_⟩
  rintro ⟨x, rfl⟩
  exact (simplexCorner n x).2

/-- The corner simplex is compact. -/
theorem isCompact_corner (n : ℕ) : IsCompact (corner n) := by
  rw [corner_eq_range]
  exact isCompact_range ((continuous_subtype_val).comp (simplexCorner n).continuous)

/-- The open corner. -/
def openCorner (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := {y | (∀ i, 0 < y i) ∧ ∑ i, y i < 1}

/-- The open corner is open. -/
theorem isOpen_openCorner (n : ℕ) : IsOpen (openCorner n) := by
  have h1 : IsOpen (Set.ofPred fun y : EuclideanSpace ℝ (Fin n) => ∀ i, 0 < y i) := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (EuclideanSpace.proj i).continuous
  exact h1.inter (isOpen_lt (continuous_finsetSum _ fun i _ => (EuclideanSpace.proj i).continuous)
    continuous_const)

/-- The open corner lies in the corner simplex. -/
theorem openCorner_subset (n : ℕ) : openCorner n ⊆ corner n :=
  fun _ hy => ⟨fun i => (hy.1 i).le, hy.2.le⟩

/-- An interior point of the corner simplex lies in the open corner. -/
theorem mem_openCorner_of_mem_interior {n : ℕ} {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ interior (corner n)) : y ∈ openCorner n := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hy)
  have key : ∀ (i : Fin n) (c : ℝ), |c| < ε → y + EuclideanSpace.single i c ∈ corner n := by
    intro i c hc
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, PiLp.norm_single]
    simpa only [Real.norm_eq_abs] using hc
  refine ⟨fun i => ?_, ?_⟩
  · have h := (key i (-(ε / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)).1 i
    simp only [PiLp.add_apply, PiLp.single_eq_same, le_add_neg_iff_add_le, zero_add] at h
    linarith
  · rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨i⟩⟩
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_lt_one]
    · have h := (key i (ε / 2) (by rw [abs_of_pos (by linarith)]; linarith)).2
      simp [Finset.sum_add_distrib] at h
      linarith

/-- The interior of the corner simplex is the open corner. -/
theorem interior_corner (n : ℕ) : interior (corner n) = openCorner n :=
  Subset.antisymm (fun _ hy => mem_openCorner_of_mem_interior hy)
    (interior_maximal (openCorner_subset n) (isOpen_openCorner n))

/-- The open corner is nonempty. -/
theorem nonempty_openCorner (n : ℕ) : (openCorner n).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun _ => 1 / (n + 1)),
    fun i => by simp only [one_div, inv_pos]; positivity, ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_one_div, div_lt_one (by positivity)]
  linarith

/-- The corner simplex is convex. -/
theorem convex_corner (n : ℕ) : Convex ℝ (corner n) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    nlinarith [hx.2, hy.2]

/-- A point of the simplex is on the frontier of the corner iff a barycentric coordinate
vanishes. -/
theorem mem_frontier_iff {n : ℕ} (x : stdSimplex ℝ (Fin (n + 1))) :
    (simplexCorner n x : EuclideanSpace ℝ (Fin n)) ∈ frontier (corner n) ↔ ∃ j, x.1 j = 0 := by
  rw [frontier, (isCompact_corner n).isClosed.closure_eq, interior_corner]
  simp only [mem_sdiff, (simplexCorner n x).2, true_and]
  have hs := x.2.2
  rw [Fin.sum_univ_succ] at hs
  have h0 := x.2.1
  change ¬ ((∀ i : Fin n, 0 < x.1 i.succ) ∧ ∑ i : Fin n, x.1 i.succ < 1) ↔ _
  rw [Fin.exists_fin_succ]
  constructor
  · intro h
    by_contra h'
    push Not at h'
    exact h ⟨fun i => lt_of_le_of_ne (h0 _) (Ne.symm (h'.2 i)),
      by linarith [lt_of_le_of_ne (h0 0) (Ne.symm h'.1)]⟩
  · rintro (h | ⟨i, h⟩) ⟨h1, h2⟩
    · linarith
    · linarith [h1 i]

/-- The topological `n`-simplex is homeomorphic to the closed unit ball of `ℝⁿ`, its boundary
going to the unit sphere. -/
theorem exists_simplexDisk (n : ℕ) : ∃ e : stdSimplex ℝ (Fin (n + 1)) ≃ₜ
    closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
    ∀ x, (e x : EuclideanSpace ℝ (Fin n)) ∈ sphere 0 1 ↔ ∃ j, x.1 j = 0 := by
  obtain ⟨h, -, hcl, hfr⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (convex_corner n) ((interior_corner n).symm ▸ nonempty_openCorner n)
    (isCompact_corner n).isBounded
  rw [(isCompact_corner n).isClosed.closure_eq] at hcl
  refine ⟨(simplexCorner n).trans ((h.image _).trans (Homeomorph.setCongr hcl)), fun x => ?_⟩
  rw [← mem_frontier_iff, ← hfr]
  exact h.injective.mem_set_image

/-- Along an injective map, the pushed point has the old coordinate at an image vertex. -/
theorem stdSimplexMap_apply_of_injective {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    {f : X → Y} (hf : Function.Injective f) (w : stdSimplex ℝ X) (x : X) :
    stdSimplex.map f w (f x) = w x := by
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  have : Finset.univ.filter (fun x' => f x' = f x) = {x} := by
    ext x'; simp [hf.eq_iff]
  rw [this, Finset.sum_singleton]

/-- Along a map, the pushed point has coordinate zero off the image. -/
theorem stdSimplexMap_apply_of_notMem_range {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    {f : X → Y} (w : stdSimplex ℝ X) {y : Y} (hy : ∀ x, f x ≠ y) :
    stdSimplex.map f w y = 0 := by
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  have : Finset.univ.filter (fun x' => f x' = y) = ∅ := by
    ext x'; simp [hy x']
  rw [this, Finset.sum_empty]

/-- Pushing points of a simplex along an injective map is injective. -/
theorem stdSimplexMap_injective {X Y : Type*} [Fintype X] [Fintype Y] {f : X → Y}
    (hf : Function.Injective f) : Function.Injective (stdSimplex.map (S := ℝ) f) := by
  classical
  intro v w h
  ext x
  have := congrArg (fun s : stdSimplex ℝ Y => s (f x)) h
  simpa only [stdSimplexMap_apply_of_injective hf] using this

/-- A point of the simplex with a vanishing coordinate lies on the corresponding face. -/
theorem exists_stdSimplexMap_succAbove {k : ℕ} (q : stdSimplex ℝ (Fin (k + 2))) (l : Fin (k + 2))
    (hq : q l = 0) : ∃ w : stdSimplex ℝ (Fin (k + 1)), stdSimplex.map l.succAbove w = q := by
  refine ⟨⟨fun r => q (l.succAbove r), fun r => q.2.1 _, ?_⟩, ?_⟩
  · have := q.2.2
    rw [Fin.sum_univ_succAbove _ l] at this
    change q l + _ = 1 at this
    rw [hq, zero_add] at this
    exact this
  · ext y
    rcases Fin.eq_self_or_eq_succAbove l y with rfl | ⟨r, rfl⟩
    · rw [stdSimplexMap_apply_of_notMem_range _ (Fin.succAbove_ne y), hq]
    · rw [stdSimplexMap_apply_of_injective (Fin.succAbove_right_injective)]
      rfl

/-- The image of a codimension-two face inclusion misses exactly two vertices. -/
theorem mem_range_succAbove_comp {k : ℕ} (i : Fin (k + 3)) (j' : Fin (k + 2)) (y : Fin (k + 3)) :
    y ∈ range (i.succAbove ∘ j'.succAbove) ↔ y ≠ i ∧ y ≠ i.succAbove j' := by
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨Fin.succAbove_ne _ _, fun h => Fin.succAbove_ne j' r
      (Fin.succAbove_right_injective h)⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq h1
    have hz : z ≠ j' := fun h => h2 (h ▸ rfl)
    obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hz
    exact ⟨r, rfl⟩

/-- The two ways of including a codimension-two face agree. -/
theorem succAbove_comm {k : ℕ} {i j : Fin (k + 3)} {i' j' : Fin (k + 2)}
    (hj : i.succAbove j' = j) (hi : j.succAbove i' = i) :
    i.succAbove ∘ j'.succAbove = j.succAbove ∘ i'.succAbove := by
  rw [← (Fin.strictMono_succAbove i |>.comp (Fin.strictMono_succAbove j')).range_inj
    (Fin.strictMono_succAbove j |>.comp (Fin.strictMono_succAbove i'))]
  ext y
  rw [mem_range_succAbove_comp, mem_range_succAbove_comp, hj, hi, and_comm]

open SSet

/-- The chosen homeomorphism of the topological `n`-simplex with `𝔻 n`. -/
def simplexDisk (n : ℕ) :
    stdSimplex ℝ (Fin (n + 1)) ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  (exists_simplexDisk n).choose

/-- The chosen homeomorphism sends exactly the boundary points to the sphere. -/
theorem simplexDisk_mem_sphere_iff {n : ℕ} (x : stdSimplex ℝ (Fin (n + 1))) :
    (simplexDisk n x : EuclideanSpace ℝ (Fin n)) ∈ sphere 0 1 ↔ ∃ j, x.1 j = 0 :=
  (exists_simplexDisk n).choose_spec x

/-- Maps out of `|∂Δ[m + 1]|` are determined on the realized faces. -/
theorem toTop_boundary_hom_ext {m : ℕ} {T : TopCat.{u}} {f g : toTop.obj (∂Δ[m + 1] : SSet.{u}) ⟶ T}
    (h : ∀ i, toTop.map (boundary.ι i) ≫ f = toTop.map (boundary.ι i) ≫ g) : f = g := by
  apply (sSetTopAdj.homEquiv _ _).injective
  apply boundary.hom_ext
  intro i
  rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_left, h]

/-- Every point of `|∂Δ[m + 1]|` lies on a realized face. -/
theorem exists_face {m : ℕ} (x : toTop.obj (∂Δ[m + 1] : SSet.{u})) :
    ∃ (i : Fin (m + 2)) (a : toTop.obj (Δ[m] : SSet.{u})), toTop.map (boundary.ι i) a = x := by
  let e : TopCat.of (Σ _ : Fin (m + 2), toTop.obj (Δ[m] : SSet.{u})) ⟶
      toTop.obj (∂Δ[m + 1] : SSet.{u}) :=
    TopCat.ofHom ⟨fun p => toTop.map (boundary.ι p.1) p.2,
      continuous_sigma fun i => (toTop.map (boundary.ι i)).hom.continuous⟩
  have he : Epi e := by
    constructor
    intro T f g hfg
    apply toTop_boundary_hom_ext
    intro i
    refine ConcreteCategory.hom_ext _ _ fun a => ?_
    have h2 := ConcreteCategory.congr_hom hfg ⟨i, a⟩
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h2 ⊢
    exact h2
  obtain ⟨⟨i, a⟩, h⟩ := (TopCat.epi_iff_surjective e).1 he x
  exact ⟨i, a, h⟩

/-- The realization of `∂Δ[0]` is empty. -/
theorem isEmpty_toTop_boundary_zero : IsEmpty (toTop.obj (∂Δ[0] : SSet.{u})) := by
  refine ⟨fun x => ?_⟩
  let B : TopCat.{u} := TopCat.of (ULift.{u} Bool)
  have h : TopCat.const (X := toTop.obj (∂Δ[0] : SSet.{u})) (Y := B) (ULift.up true) =
      TopCat.const (Y := B) (ULift.up false) :=
    (sSetTopAdj.homEquiv _ _).injective boundary.hom_ext₀
  have := ConcreteCategory.congr_hom h x
  exact Bool.noConfusion (congrArg ULift.down this)

/-- The realized boundary inclusion `|∂Δ[n]| → |Δ[n]|`, read in the simplex. -/
def bdSimplex (n : ℕ) (x : toTop.obj (∂Δ[n] : SSet.{u})) : stdSimplex ℝ (Fin (n + 1)) :=
  ⦋n⦌.toTopHomeo (toTop.map (∂Δ[n]).ι x)

/-- The realized boundary inclusion, read in the simplex, is continuous. -/
theorem continuous_bdSimplex (n : ℕ) : Continuous (bdSimplex.{u} n) :=
  (⦋n⦌.toTopHomeo).continuous.comp (toTop.map (∂Δ[n]).ι).hom.continuous

/-- On the realized face `i`, the boundary inclusion is the face map `δᵢ` of simplices. -/
theorem bdSimplex_face {m : ℕ} (i : Fin (m + 2)) (a : toTop.obj (Δ[m] : SSet.{u})) :
    bdSimplex (m + 1) (toTop.map (boundary.ι i) a) =
      stdSimplex.map i.succAbove (⦋m⦌.toTopHomeo a) := by
  have := SimplexCategory.toTopHomeo_naturality_apply (SimplexCategory.δ i) a
  rw [bdSimplex, ← ConcreteCategory.comp_apply, ← Functor.map_comp, boundary.ι_ι]
  exact this

/-- A point of the realized boundary has a vanishing barycentric coordinate. -/
theorem bdSimplex_exists_zero {n : ℕ} (x : toTop.obj (∂Δ[n] : SSet.{u})) :
    ∃ j, (bdSimplex n x).1 j = 0 := by
  cases n with
  | zero => exact (isEmpty_toTop_boundary_zero.false x).elim
  | succ m =>
    obtain ⟨i, a, rfl⟩ := exists_face x
    refine ⟨i, ?_⟩
    rw [bdSimplex_face]
    exact stdSimplexMap_apply_of_notMem_range _ (Fin.succAbove_ne i)

/-- Every point with a vanishing barycentric coordinate lies on the realized boundary. -/
theorem bdSimplex_surj {n : ℕ} (q : stdSimplex ℝ (Fin (n + 1))) (hq : ∃ j, q.1 j = 0) :
    ∃ x : toTop.obj (∂Δ[n] : SSet.{u}), bdSimplex n x = q := by
  obtain ⟨j, hj⟩ := hq
  cases n with
  | zero =>
    have := q.2.2
    have hj0 : j = 0 := Fin.ext (by have := j.isLt; simp only [Fin.val_zero]; omega)
    rw [Fin.sum_univ_one, ← hj0, hj] at this
    exact absurd this zero_ne_one
  | succ m =>
    obtain ⟨w, rfl⟩ := exists_stdSimplexMap_succAbove q j hj
    refine ⟨toTop.map (boundary.ι j) (⦋m⦌.toTopHomeo.symm w), ?_⟩
    rw [bdSimplex_face, Homeomorph.apply_symm_apply]

/-- The realized boundary inclusion is injective. -/
theorem bdSimplex_injective (n : ℕ) : Function.Injective (bdSimplex.{u} n) := by
  intro x y hxy
  cases n with
  | zero => exact (isEmpty_toTop_boundary_zero.false x).elim
  | succ m =>
  obtain ⟨i, a, rfl⟩ := exists_face x
  obtain ⟨j, b, rfl⟩ := exists_face y
  rw [bdSimplex_face, bdSimplex_face] at hxy
  by_cases hij : i = j
  · subst hij
    rw [(⦋m⦌.toTopHomeo).injective (stdSimplexMap_injective Fin.succAbove_right_injective hxy)]
  · obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
    obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hij
    have ha : (⦋m⦌.toTopHomeo a) j' = 0 := by
      rw [← stdSimplexMap_apply_of_injective Fin.succAbove_right_injective _ j', hxy, hj']
      exact stdSimplexMap_apply_of_notMem_range _ (Fin.succAbove_ne j)
    have hb : (⦋m⦌.toTopHomeo b) i' = 0 := by
      rw [← stdSimplexMap_apply_of_injective Fin.succAbove_right_injective _ i', ← hxy, hi']
      exact stdSimplexMap_apply_of_notMem_range _ (Fin.succAbove_ne i)
    cases m with
    | zero =>
      have := (⦋0⦌.toTopHomeo a).2.2
      have hj0 : j' = 0 := Fin.ext (by have := j'.isLt; simp only [Fin.val_zero]; omega)
      rw [Fin.sum_univ_one, ← hj0] at this
      change (⦋0⦌.toTopHomeo a) j' = 1 at this
      rw [ha] at this
      exact absurd this zero_ne_one
    | succ l =>
    obtain ⟨c, hc⟩ := exists_stdSimplexMap_succAbove _ j' ha
    obtain ⟨d, hd⟩ := exists_stdSimplexMap_succAbove _ i' hb
    have hcomm := succAbove_comm hj' hi'
    rw [← hc, ← hd, stdSimplex.map_comp_apply, stdSimplex.map_comp_apply, hcomm] at hxy
    obtain rfl := stdSimplexMap_injective ((Fin.succAbove_right_injective).comp
      Fin.succAbove_right_injective) hxy
    have hδ : stdSimplex.δ j' ≫ boundary.ι i = stdSimplex.δ i' ≫ boundary.ι (n := l + 1) j := by
      rw [← cancel_mono (∂Δ[l + 2]).ι, Category.assoc, Category.assoc, boundary.ι_ι,
        boundary.ι_ι]
      change SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _ =
        SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _
      rw [← SSet.stdSimplex.map_comp, ← SSet.stdSimplex.map_comp]
      congr 1
      ext r : 3
      exact congrFun hcomm r
    have e1 : ⦋l + 1⦌.toTopHomeo.symm (stdSimplex.map j'.succAbove c) =
        toTop.map (SSet.stdSimplex.δ j') (⦋l⦌.toTopHomeo.symm c) :=
      SimplexCategory.toTopHomeo_symm_naturality_apply (SimplexCategory.δ j') c
    have e2 : ⦋l + 1⦌.toTopHomeo.symm (stdSimplex.map i'.succAbove c) =
        toTop.map (SSet.stdSimplex.δ i') (⦋l⦌.toTopHomeo.symm c) :=
      SimplexCategory.toTopHomeo_symm_naturality_apply (SimplexCategory.δ i') c
    rw [← (⦋l + 1⦌.toTopHomeo).symm_apply_apply a, ← (⦋l + 1⦌.toTopHomeo).symm_apply_apply b,
      ← hc, ← hd, e1, e2, ← ConcreteCategory.comp_apply,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (fun f => toTop.map f _) hδ

/-- The realization of `∂Δ[n]` is compact. -/
theorem compactSpace_toTop_boundary (n : ℕ) : CompactSpace (toTop.obj (∂Δ[n] : SSet.{u})) := by
  cases n with
  | zero =>
    have := isEmpty_toTop_boundary_zero.{u}
    infer_instance
  | succ m =>
    have : CompactSpace (toTop.obj (Δ[m] : SSet.{u})) := (⦋m⦌.toTopHomeo).symm.compactSpace
    exact Function.Surjective.compactSpace (f := fun p : Σ _ : Fin (m + 2),
        toTop.obj (Δ[m] : SSet.{u}) => toTop.map (boundary.ι p.1) p.2)
      (continuous_sigma fun i => (toTop.map (boundary.ι i)).hom.continuous)
      (fun x => by obtain ⟨i, a, h⟩ := exists_face x; exact ⟨⟨i, a⟩, h⟩)

attribute [local instance] compactSpace_toTop_boundary

/-- `|∂Δ[n]| → ∂𝔻 n`. -/
def bdSphere (n : ℕ) (x : toTop.obj (∂Δ[n] : SSet.{u})) :
    sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ⟨simplexDisk n (bdSimplex n x), (simplexDisk_mem_sphere_iff _).2 (bdSimplex_exists_zero x)⟩

/-- The map from the realized boundary to the sphere is bijective. -/
theorem bijective_bdSphere (n : ℕ) : Function.Bijective (bdSphere.{u} n) := by
  refine ⟨fun x y h => ?_, fun z => ?_⟩
  · apply bdSimplex_injective n
    apply (simplexDisk n).injective
    apply Subtype.ext
    have := congrArg Subtype.val h
    exact this
  obtain ⟨q, hq⟩ := (simplexDisk n).surjective ⟨z.1, sphere_subset_closedBall z.2⟩
  have h0 : ∃ j, q.1 j = 0 := (simplexDisk_mem_sphere_iff q).1 (by rw [hq]; exact z.2)
  obtain ⟨x, rfl⟩ := bdSimplex_surj q h0
  refine ⟨x, Subtype.ext ?_⟩
  have := congrArg Subtype.val hq
  exact this

/-- `|∂Δ[n]| ≃ₜ ∂𝔻 n`. -/
def bdHomeo (n : ℕ) : toTop.obj (∂Δ[n] : SSet.{u}) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (bijective_bdSphere n))
    ((continuous_subtype_val.comp ((simplexDisk n).continuous.comp
      (continuous_bdSimplex n))).subtype_mk _)

/-- `|Δ[n]| ≅ 𝔻 n`. -/
def simplexDiskIso (n : ℕ) : toTop.obj (Δ[n] : SSet.{u}) ≅ TopCat.disk.{u} n :=
  TopCat.isoOfHomeo (((⦋n⦌.toTopHomeo).trans (simplexDisk n)).trans Homeomorph.ulift.symm)

/-- `|∂Δ[n]| ≅ ∂𝔻 n`. -/
def simplexBoundaryIso (n : ℕ) : toTop.obj (∂Δ[n] : SSet.{u}) ≅ TopCat.diskBoundary.{u} n :=
  TopCat.isoOfHomeo ((bdHomeo n).trans Homeomorph.ulift.symm)

/-- The realized inclusion `|∂Δ[n]| → |Δ[n]|` is the inclusion `∂𝔻 n → 𝔻 n`. -/
theorem incl_simplexDiskIso (n : ℕ) : toTop.map (∂Δ[n]).ι ≫ (simplexDiskIso.{u} n).hom =
    (simplexBoundaryIso n).hom ≫ TopCat.diskBoundaryInclusion n := by
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  have h : ∀ s : TopCat.diskBoundary.{u} n,
      ((TopCat.diskBoundaryInclusion n s).down : EuclideanSpace ℝ (Fin n)) = s.down :=
    fun ⟨⟨_, _⟩⟩ => rfl
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  apply ULift.ext
  apply Subtype.ext
  rw [h]
  rfl

end CategoryTheory.CellSanity
