/-
The maps of an excision from two three-tori to one.
-/
import Canon.AlgebraicTopology.InstantonFloer.Singular.Category
import Canon.AlgebraicTopology.InstantonFloer.Singular.Configuration
import Canon.Lemmas.TopologicalTheories.Excision.ThreeTorus
import Canon.Lemmas.Manifold.Integral.Frame
import Canon.Manifold.Orientation.Sum

/-!
# The maps that cut and reglue two three-tori into one

Each of two three-tori has the torus where the third angle vanishes and, crossing it once, the
circle where the first two vanish.  Cutting both along their tori and regluing crosswise gives one
three-torus whose third angle runs through the two copies, one half each.
-/

noncomputable section

namespace FarTopology.Excision.TorusModel

open scoped Manifold ContDiff Topology
open Set Filter Module Topology
open InstantonWeb

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ finrank_real_complex_fact'

/-- Two three-tori. -/
abbrev Pair : Type := Torus ⊕ Torus

/-- Two three-tori form a once differentiable manifold. -/
theorem isManifold_pair_one : IsManifold (𝓡 3) 1 Pair :=
  @IsManifold.disjointUnion ℝ _ _ _ _ _ _ (𝓡 3) 1 Torus _ _ Torus _ _ inferInstance inferInstance

/-- Two three-tori form a smooth manifold. -/
theorem isManifold_pair : IsManifold (𝓡 3) ∞ Pair :=
  @IsManifold.disjointUnion ℝ _ _ _ _ _ _ (𝓡 3) ∞ Torus _ _ Torus _ _ inferInstance inferInstance

attribute [local instance] isManifold_pair_one isManifold_pair

/-- The inclusion of a copy. -/
def copy (k : Fin 2) : Torus → Pair :=
  if k = 0 then Sum.inl else Sum.inr

/-- The point of the copy `k` with three angles. -/
def point (k : Fin 2) (a b u : Circle) : Pair := copy k (mk a b u)

/-- The three angles of a point of either copy. -/
def pairAngles : Pair → Circle × Circle × Circle :=
  Sum.elim angles angles

/-- The orientation of the two copies. -/
def pairOrientation : Manifold.Orientation (𝓡 3) Pair := orientation.sum orientation

/-- Each copy is included smoothly. -/
theorem contMDiff_copy (k : Fin 2) : ContMDiff (𝓡 3) (𝓡 3) ∞ (copy k) := by
  fin_cases k
  · exact ContMDiff.inl
  · exact ContMDiff.inr

/-- Each copy is an open part of the pair. -/
theorem isOpenEmbedding_copy (k : Fin 2) : IsOpenEmbedding (copy k) := by
  fin_cases k
  · exact IsOpenEmbedding.inl
  · exact IsOpenEmbedding.inr

/-- Two points of the copies agree only in the same copy at the same point. -/
theorem copy_injective_iff {k l : Fin 2} {p q : Torus} : copy k p = copy l q ↔ k = l ∧ p = q := by
  fin_cases k <;> fin_cases l <;> simp [copy]

/-- Every point lies in one of the copies. -/
theorem exists_copy (y : Pair) : ∃ k p, copy k p = y := by
  rcases y with p | p
  · exact ⟨0, p, rfl⟩
  · exact ⟨1, p, rfl⟩

/-- The angles of a point of a copy are those of the point. -/
theorem pairAngles_copy (k : Fin 2) (p : Torus) : pairAngles (copy k p) = angles p := by
  fin_cases k <;> rfl

/-- The inclusion of the first summand preserves orientation. -/
theorem preservesAt_inl {M M' : Type} [TopologicalSpace M] [ChartedSpace (Coord 3) M]
    [TopologicalSpace M'] [ChartedSpace (Coord 3) M'] [IsManifold (𝓡 3) 1 M]
    [IsManifold (𝓡 3) 1 M'] (o : Manifold.Orientation (𝓡 3) M) (o' : Manifold.Orientation (𝓡 3) M')
    (x : M) : o.PreservesAt (o.sum o') Sum.inl x := by
  refine ⟨LinearEquiv.refl ℝ (TangentSpace (𝓡 3) x), fun v => ?_, ?_⟩
  · rw [(hasMFDerivAt_inl (p := (Sum.inl x : M ⊕ M'))).mfderiv]
    rfl
  · show _root_.Orientation.reindex ℝ (Coord 3) (Equiv.refl _)
      (_root_.Orientation.map _ (LinearEquiv.refl ℝ (Coord 3)) (o.toFun x)) = o.toFun x
    simp
    rfl

/-- The inclusion of the second summand preserves orientation. -/
theorem preservesAt_inr {M M' : Type} [TopologicalSpace M] [ChartedSpace (Coord 3) M]
    [TopologicalSpace M'] [ChartedSpace (Coord 3) M'] [IsManifold (𝓡 3) 1 M]
    [IsManifold (𝓡 3) 1 M'] (o : Manifold.Orientation (𝓡 3) M) (o' : Manifold.Orientation (𝓡 3) M')
    (x : M') : o'.PreservesAt (o.sum o') Sum.inr x := by
  refine ⟨LinearEquiv.refl ℝ (TangentSpace (𝓡 3) x), fun v => ?_, ?_⟩
  · rw [(hasMFDerivAt_inr (p := (Sum.inr x : M ⊕ M'))).mfderiv]
    rfl
  · show _root_.Orientation.reindex ℝ (Coord 3) (Equiv.refl _)
      (_root_.Orientation.map _ (LinearEquiv.refl ℝ (Coord 3)) (o'.toFun x)) = o'.toFun x
    simp
    rfl

/-- Each copy is included with its orientation. -/
theorem preservesAt_copy (k : Fin 2) (p : Torus) :
    orientation.PreservesAt pairOrientation (copy k) p := by
  fin_cases k
  · exact preservesAt_inl orientation orientation p
  · exact preservesAt_inr orientation orientation p

/-! ### Positive maps of space -/

/-- Space with its first two coordinates kept and the third changed by `g`. -/
def heightMap (g : ℝ → ℝ) (q : Coord 3) : Coord 3 := WithLp.toLp 2 ![q 0, q 1, g (q 2)]

/-- A smooth change of height gives a smooth map of space. -/
theorem contMDiffAt_heightMap {g : ℝ → ℝ} {q : Coord 3} (hg : ContDiffAt ℝ ∞ g (q 2)) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (heightMap g) q := by
  refine (contDiffAt_piLp' 2 fun k => ?_).contMDiffAt
  fin_cases k
  · exact (contDiff_piLp_apply (p := 2) (i := (0 : Fin 3))).contDiffAt
  · exact (contDiff_piLp_apply (p := 2) (i := (1 : Fin 3))).contDiffAt
  · exact hg.comp (f := fun z : Coord 3 => z 2) q
      (contDiff_piLp_apply (p := 2) (i := (2 : Fin 3))).contDiffAt

/-- A change of height with positive derivative preserves the orientation of space. -/
theorem preservesAt_heightMap {g : ℝ → ℝ} {q : Coord 3} {c : ℝ} (hc : 0 < c)
    (hg : HasDerivAt g c (q 2)) :
    spaceOrientation.PreservesAt spaceOrientation (heightMap g) q := by
  let w : Fin 3 → ℝ := ![1, 1, c]
  let L : Coord 3 →L[ℝ] Coord 3 := LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun k => w k * v k
      map_add' := fun a b => by ext k; simp [mul_add]
      map_smul' := fun a b => by ext k; simp [mul_left_comm] }
  have hD : HasFDerivAt (heightMap g) L q := by
    have hp : HasFDerivAt (fun z : Coord 3 => ![z 0, z 1, g (z 2)])
        (ContinuousLinearMap.pi fun k => w k • (EuclideanSpace.proj k : Coord 3 →L[ℝ] ℝ)) q := by
      refine hasFDerivAt_pi.2 fun k => ?_
      fin_cases k
      · simpa [w] using (EuclideanSpace.proj (0 : Fin 3) : Coord 3 →L[ℝ] ℝ).hasFDerivAt (x := q)
      · simpa [w] using (EuclideanSpace.proj (1 : Fin 3) : Coord 3 →L[ℝ] ℝ).hasFDerivAt (x := q)
      · simpa [w, Function.comp_def] using hg.comp_hasFDerivAt q
          ((EuclideanSpace.proj (2 : Fin 3) : Coord 3 →L[ℝ] ℝ).hasFDerivAt (x := q))
    refine ((PiLp.hasFDerivAt_toLp 2 _).comp q hp).congr_fderiv
        (ContinuousLinearMap.ext fun v => ?_)
    ext k
    simp [L]
  have hw : ∀ k, w k ≠ 0 := fun k => by fin_cases k <;> simp [w, hc.ne']
  let A : Coord 3 ≃ₗ[ℝ] Coord 3 := LinearEquiv.ofInjectiveEndo L.toLinearMap fun v v' h => by
    ext k
    exact mul_left_cancel₀ (hw k) (congrArg (fun z : Coord 3 => z k) h)
  refine ⟨A, fun v => ?_, ?_⟩
  · rw [mfderiv_eq_fderiv, hD.fderiv]
    rfl
  · show _root_.Orientation.map _ A stdFrame.orientation = stdFrame.orientation
    rw [← Basis.orientation_map]
    refine ((Basis.orientation_eq_iff_det_pos _ _).2 ?_).symm
    have e : stdFrame.map A = stdFrame.unitsSMul
        (fun k => Units.mk0 (w (Fin.cast finrank_euclideanSpace_fin k)) (hw _)) := by
      refine Basis.eq_of_apply_eq fun k => ?_
      rw [Basis.map_apply, Basis.unitsSMul_apply, stdFrame_apply]
      ext j
      show w j * _ = _
      by_cases hj : j = Fin.cast finrank_euclideanSpace_fin k
      · subst hj; simp
      · simp [hj]
    rw [e, Basis.det_unitsSMul_self]
    refine Finset.prod_pos fun k _ => ?_
    generalize Fin.cast finrank_euclideanSpace_fin k = j
    fin_cases j <;> simp [w, hc]

/-- A map that preserves the orientation of space carries the coordinate frame to a positive
frame. -/
theorem frameSign_of_preservesAt {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {f : Coord 3 → M} {x : Coord 3}
    (h : spaceOrientation.PreservesAt o f x) :
    Manifold.frameSign (o.toFun (f x)) (fun k => mfderiv (𝓡 3) (𝓡 3) f x
      (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ))) = 1 := by
  obtain ⟨A, hA, ho⟩ := h
  refine frameSign_of_map (b := stdFrame) rfl A A.finrank_eq ho fun k => ?_
  exact ((hA _).trans (congrArg (mfderiv (𝓡 3) (𝓡 3) f x) (stdFrame_apply k))).symm

/-- A copy of the covering by three angles preserves orientation. -/
theorem preservesAt_copy_cover (k : Fin 2) (x : Coord 3) :
    spaceOrientation.PreservesAt pairOrientation (copy k ∘ cover) x :=
  (preservesAt_copy k _).comp (preservesAt_cover x)
    ((contMDiff_copy k _).mdifferentiableAt (by simp))
    ((contMDiff_cover x).mdifferentiableAt (by simp))

/-! ### The collars -/

/-- A height turned into an angle that stays in the interval of length `c * π` around `d`. -/
def heightAngle (c d h : ℝ) : ℝ := c * Real.arctan h + d

/-- The derivative of the angle of a height. -/
theorem hasDerivAt_heightAngle (c d h : ℝ) :
    HasDerivAt (heightAngle c d) (c * (1 / (1 + h ^ 2))) h :=
  ((Real.hasDerivAt_arctan h).const_mul c).add_const d

/-- The angle of a height is smooth. -/
theorem contDiff_heightAngle (c d : ℝ) : ContDiff ℝ ∞ (heightAngle c d) :=
  (contDiff_const.mul Real.contDiff_arctan).add contDiff_const

/-- The heights go onto an open arc. -/
theorem isOpenEmbedding_heightAngle {c : ℝ} (hc : 0 < c) (hc' : c ≤ 2) (d : ℝ) :
    IsOpenEmbedding fun h => Circle.exp (heightAngle c d h) := by
  have h1 : IsOpenEmbedding Real.arctan :=
    Real.tanPartialHomeomorph.symm.isOpenEmbedding (by simp [Real.tanPartialHomeomorph])
  have h2 : IsOpenEmbedding (heightAngle c d) :=
    ((Homeomorph.addRight d).isOpenEmbedding.comp
      ((Homeomorph.mulLeft₀ c hc.ne').isOpenEmbedding)).comp h1
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap
    (Circle.exp.continuous.comp h2.continuous) (fun a b hab => injective_exp hc hc' d hab)
    (isLocalHomeomorph_circleExp.isOpenMap.comp h2.isOpenMap)
where
  injective_exp {c : ℝ} (hc : 0 < c) (hc' : c ≤ 2) (d : ℝ) {a b : ℝ}
      (hab : Circle.exp (heightAngle c d a) = Circle.exp (heightAngle c d b)) : a = b := by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hab
    simp only [heightAngle] at hm
    have ha := Real.arctan_lt_pi_div_two a
    have ha' := Real.neg_pi_div_two_lt_arctan a
    have hb := Real.arctan_lt_pi_div_two b
    have hb' := Real.neg_pi_div_two_lt_arctan b
    have h1 : (m : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have h2 : (-1 : ℝ) < m := by nlinarith [Real.pi_pos]
    norm_cast at h1 h2
    obtain rfl : m = 0 := by omega
    exact Real.arctan_injective (mul_left_cancel₀ hc.ne' (by push_cast at hm; linarith))

/-- The collar of the torus in the copy `k`: heights go to the angles in `(-π, π)`. -/
def collar (k : Fin 2) (q : ((Circle × Circle) × ℝ)) : Pair :=
  point k q.1.1 q.1.2 (Circle.exp (heightAngle 2 0 q.2))

/-- The collars of the two tori in one copy: at the angles `0` and `π`. -/
def collar' (k : Fin 2) (q : ((Circle × Circle) × ℝ)) : Torus :=
  mk q.1.1 q.1.2 (Circle.exp (heightAngle 1 (if k = 0 then 0 else Real.pi) q.2))

/-- The angle `w` of the double cover over an angle `u` off `0`: in the lower half for the first
copy, in the upper one for the second. -/
def half (k : Fin 2) (u : Circle) : Circle :=
  Circle.exp ((if k = 0 then Real.pi else 0) + turn u / 2)

open Classical in
/-- The identification of two tori less the tori with one torus less two. -/
def cut : Pair → Torus :=
  Sum.elim (fun y => mk (angles y).1 (angles y).2.1 (half 0 (angles y).2.2))
    (fun y => mk (angles y).1 (angles y).2.1 (half 1 (angles y).2.2))

open Classical in
/-- Its inverse. -/
def uncut (y : Torus) : Pair :=
  point (if 0 < ((angles y).2.2 : ℂ).im then 1 else 0) (angles y).1 (angles y).2.1
    ((angles y).2.2 * (angles y).2.2)

/-- The identification on a copy halves the third angle. -/
theorem cut_copy (k : Fin 2) (p : Torus) :
    cut (copy k p) = mk (angles p).1 (angles p).2.1 (half k (angles p).2.2) := by
  fin_cases k <;> rfl

/-- The collars in the pair are smooth. -/
theorem contMDiff_collar (k : Fin 2) :
    ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (collar k) := fun q =>
  (contMDiff_copy k).contMDiffAt.comp q (contMDiff_mk (contMDiffAt_fst.comp q contMDiffAt_fst)
    (contMDiffAt_snd.comp q contMDiffAt_fst)
    (contMDiff_circleExp.contMDiffAt.comp q
      ((contDiff_heightAngle 2 0).contMDiff.contMDiffAt.comp q contMDiffAt_snd)))

/-- The collars in the one torus are smooth. -/
theorem contMDiff_collar' (k : Fin 2) :
    ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (collar' k) := fun q =>
  contMDiff_mk (contMDiffAt_fst.comp q contMDiffAt_fst)
    (contMDiffAt_snd.comp q contMDiffAt_fst)
    (contMDiff_circleExp.contMDiffAt.comp q
      ((contDiff_heightAngle 1 _).contMDiff.contMDiffAt.comp q contMDiffAt_snd))

/-- The three angles as a homeomorphism. -/
def anglesHomeomorph : Circle × Circle × Circle ≃ₜ Torus where
  toFun q := mk q.1 q.2.1 q.2.2
  invFun := angles
  left_inv _ := angles_mk _ _ _
  right_inv := mk_angles
  continuous_toFun := continuous_mk
  continuous_invFun := contMDiff_angles.continuous

/-- An open arc of third angles gives an open collar. -/
theorem isOpenEmbedding_mk {g : ℝ → Circle} (hg : IsOpenEmbedding g) :
    IsOpenEmbedding fun q : ((Circle × Circle) × ℝ) => mk q.1.1 q.1.2 (g q.2) :=
  anglesHomeomorph.isOpenEmbedding.comp
    (((IsOpenEmbedding.id).prodMap (IsOpenEmbedding.id.prodMap hg)).comp
      (Homeomorph.prodAssoc Circle Circle ℝ).isOpenEmbedding)

/-! ### The circle crossing the tori -/

/-- The circle where the first two angles vanish. -/
def axis : Set Torus := {y | (angles y).1 = 1 ∧ (angles y).2.1 = 1}

/-- In the chart the circle is the axis of the first coordinate. -/
theorem mem_axis_iff_chart (e : Circle) {y : Torus} :
    y ∈ axis ↔ (chart e y) 1 = 0 ∧ (chart e y) 2 = 0 := by
  show _ ∧ _ ↔ Complex.arg _ = 0 ∧ Complex.arg _ = 0
  rw [Circle.arg_eq_zero, Circle.arg_eq_zero]

/-- The circle is closed. -/
theorem isClosed_axis : IsClosed axis :=
  (isClosed_eq contMDiff_angle_one.continuous continuous_const).inter
    (isClosed_eq contMDiff_angle_two.continuous continuous_const)

/-- The chart belongs to the smooth structure. -/
theorem chart_mem_maximalAtlas (e : Circle) :
    chart e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ Torus :=
  OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ (contMDiffOn_chart e)
    (contMDiffOn_chart_symm e)

/-- Every point of the circle is in one of the charts. -/
theorem mem_chartDomain {y : Torus} (hy : y ∈ axis) :
    ∃ e, y ∈ (chart e).source := by
  refine ⟨(angles y).2.2 * Circle.exp Real.pi, ?_, ?_, fun h => Circle.exp_pi_ne_one ?_⟩
  · rw [hy.1]; exact Circle.exp_pi_ne_one.symm
  · rw [hy.2]; exact Circle.exp_pi_ne_one.symm
  · exact (left_eq_mul.1 h)

/-- The circle is a closed 1-manifold. -/
theorem isLinkLocus_axis : InstantonFloer.IsLinkLocus (∅ : Set Torus) axis :=
  ⟨isClosed_axis, fun _ hy =>
    let ⟨e, he⟩ := mem_chartDomain hy.1
    ⟨chart e, chart_mem_maximalAtlas e, he, fun _ _ => mem_axis_iff_chart e⟩,
    fun _ hy => absurd hy.2 (notMem_empty _)⟩

/-- The circle in each copy. -/
def pairAxis : Set Pair := copy 0 '' axis ∪ copy 1 '' axis

/-- The circles of the pair are where the first two angles vanish. -/
theorem mem_pairAxis_iff (y : Pair) :
    y ∈ pairAxis ↔ (pairAngles y).1 = 1 ∧ (pairAngles y).2.1 = 1 := by
  rcases y with p | p <;> simp [pairAxis, copy, pairAngles, axis]

/-- A chart of a copy as a chart of the pair. -/
def pairChart (k : Fin 2) (e : Circle) : OpenPartialHomeomorph Pair (Coord 3) :=
  (isOpenEmbedding_copy k).toOpenPartialHomeomorph.symm ≫ₕ chart e

/-- The chart of a copy on that copy is the chart of the torus. -/
theorem pairChart_copy (k : Fin 2) (e : Circle) (q : Torus) :
    pairChart k e (copy k q) = chart e q :=
  congrArg (chart e) ((isOpenEmbedding_copy k).toOpenPartialHomeomorph_left_inv (copy k))

/-- The domain of the chart of a copy is the domain in that copy. -/
theorem mem_pairChart_source {k : Fin 2} {e : Circle} {y : Pair} :
    y ∈ (pairChart k e).source ↔ ∃ q ∈ chartDomain e, copy k q = y := by
  constructor
  · intro h
    have h' : y ∈ range (copy k) := by
      have h1 := h.1
      simpa using h1
    obtain ⟨q, rfl⟩ := h'
    refine ⟨q, ?_, rfl⟩
    have h2 := h.2
    simp only [OpenPartialHomeomorph.symm_symm, mem_preimage] at h2
    rwa [(isOpenEmbedding_copy k).toOpenPartialHomeomorph_left_inv] at h2
  · rintro ⟨q, hq, rfl⟩
    refine ⟨?_, ?_⟩
    · simp
    · simp only [OpenPartialHomeomorph.symm_symm, mem_preimage]
      rw [(isOpenEmbedding_copy k).toOpenPartialHomeomorph_left_inv]
      exact hq

/-- The charts of the copies belong to the smooth structure of the pair. -/
theorem pairChart_mem_maximalAtlas (k : Fin 2) (e : Circle) :
    pairChart k e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ Pair := by
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
  · intro y hy
    obtain ⟨p, hp, rfl⟩ := mem_pairChart_source.1 hy
    have hb : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (Sum.elim id id : Pair → Torus) (copy k p) :=
      (ContMDiff.sumElim contMDiff_id contMDiff_id).contMDiffAt
    have hk : ∀ q, (Sum.elim id id : Pair → Torus) (copy k q) = q := fun q => by
      fin_cases k <;> rfl
    have he : (pairChart k e : Pair → Coord 3) =ᶠ[𝓝 (copy k p)] chart e ∘ Sum.elim id id := by
      filter_upwards [(isOpenEmbedding_copy k).isOpen_range.mem_nhds ⟨p, rfl⟩]
      rintro _ ⟨q, rfl⟩
      rw [pairChart_copy, Function.comp_apply, hk]
    refine (ContMDiffAt.congr_of_eventuallyEq ?_ he).contMDiffWithinAt
    refine ContMDiffAt.comp _ ?_ hb
    rw [hk]
    exact (contMDiffOn_chart e).contMDiffAt ((isOpen_chartDomain e).mem_nhds hp)
  · intro x hx
    exact ((contMDiff_copy k).comp_contMDiffOn (contMDiffOn_chart_symm e)).mono
      (fun z hz => hz.1) x hx

/-- The two circles form a closed 1-manifold. -/
theorem isLinkLocus_pairAxis : InstantonFloer.IsLinkLocus (∅ : Set Pair) pairAxis := by
  refine ⟨?_, ?_, fun _ hy => absurd hy.2 (notMem_empty _)⟩
  · rw [show pairAxis = {y | (pairAngles y).1 = 1 ∧ (pairAngles y).2.1 = 1} from
      Set.ext mem_pairAxis_iff]
    have hc : Continuous pairAngles :=
      Continuous.sumElim contMDiff_angles.continuous contMDiff_angles.continuous
    exact (isClosed_eq (continuous_fst.comp hc) continuous_const).inter
      (isClosed_eq (continuous_fst.comp (continuous_snd.comp hc)) continuous_const)
  · rintro y ⟨hy, -⟩
    obtain ⟨k, p, rfl⟩ := exists_copy y
    have hp : p ∈ axis := by
      have h := (mem_pairAxis_iff _).1 hy
      rwa [pairAngles_copy] at h
    obtain ⟨e, he⟩ := mem_chartDomain hp
    refine ⟨pairChart k e, pairChart_mem_maximalAtlas k e, mem_pairChart_source.2 ⟨p, he, rfl⟩,
      fun z hz => ?_⟩
    obtain ⟨q, -, rfl⟩ := mem_pairChart_source.1 hz
    rw [mem_pairAxis_iff, pairAngles_copy, pairChart_copy]
    exact mem_axis_iff_chart e

/-! ### The third angle off the tori -/

/-- The imaginary part of a point of the circle is the sine of its angle. -/
theorem coe_exp_im (t : ℝ) : ((Circle.exp t : Circle) : ℂ).im = Real.sin t := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-- The real part of a point of the circle is the cosine of its angle. -/
theorem coe_exp_re (t : ℝ) : ((Circle.exp t : Circle) : ℂ).re = Real.cos t := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- A whole turn more gives the same point. -/
theorem exp_add_two_pi (t : ℝ) : Circle.exp (t + 2 * Real.pi) = Circle.exp t :=
  Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩

/-- A nonzero angle less than a whole turn does not give `1`. -/
theorem exp_ne_one {t : ℝ} (h : 0 < |t|) (h' : |t| < 2 * Real.pi) : Circle.exp t ≠ 1 := fun e => by
  obtain ⟨m, rfl⟩ := Circle.exp_eq_one.1 e
  rw [abs_mul, abs_of_pos Real.two_pi_pos] at h h'
  rcases eq_or_ne m 0 with rfl | hm
  · simp at h
  · have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
    nlinarith [Real.pi_pos]

/-- A point of the circle off the real axis has an angle in one of the two open half turns. -/
theorem exists_lift {w : Circle} (h : (w : ℂ).im ≠ 0) :
    ∃ t, Circle.exp t = w ∧ t ≠ 0 ∧ -Real.pi < t ∧ t < Real.pi := by
  refine ⟨Complex.arg (w : ℂ), Circle.exp_arg w, fun e => h ?_, Complex.neg_pi_lt_arg _,
    lt_of_le_of_ne (Complex.arg_le_pi _) fun e => h ?_⟩ <;>
  · rw [← Circle.exp_arg w, coe_exp_im, e]
    simp

/-- Apart from `1` and `-1` the circle is off the real axis. -/
theorem im_ne_zero_of_ne {w : Circle} (h1 : w ≠ 1) (h2 : w ≠ Circle.exp Real.pi) :
    (w : ℂ).im ≠ 0 := by
  intro h
  rw [← Circle.exp_arg w, coe_exp_im] at h
  have ha := Complex.neg_pi_lt_arg (w : ℂ)
  rcases (Complex.arg_le_pi (w : ℂ)).lt_or_eq with hb | hb
  · have h0 := (Real.sin_eq_zero_iff_of_lt_of_lt ha hb).1 h
    exact h1 (by rw [← Circle.exp_arg w, h0, Circle.exp_zero])
  · exact h2 (by rw [← Circle.exp_arg w, hb])

/-- The half of an angle strictly between `0` and a whole turn. -/
theorem half_exp_pos (k : Fin 2) {t : ℝ} (h : 0 < t) (h' : t < 2 * Real.pi) :
    half k (Circle.exp t) = Circle.exp ((if k = 0 then Real.pi else 0) + t / 2) := by
  rw [half, turn_exp h h']

/-- The halved angle is in the lower half for the first copy, in the upper for the second. -/
theorem half_im {k : Fin 2} {u : Circle} (hu : u ≠ 1) :
    if k = 0 then (half k u : ℂ).im < 0 else 0 < (half k u : ℂ).im := by
  obtain ⟨h, h'⟩ := turn_mem hu
  have hs : 0 < Real.sin (turn u / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  fin_cases k <;>
    simp only [half, coe_exp_im, Fin.zero_eta, Fin.mk_one, if_true, Fin.one_eq_zero_iff,
      OfNat.ofNat_ne_one, if_false, zero_add, Real.sin_add, Real.sin_pi, Real.cos_pi] <;>
    linarith

/-- The halved angle doubles to the angle. -/
theorem half_mul_self (k : Fin 2) (u : Circle) : half k u * half k u = u := by
  rw [half, ← Circle.exp_add]
  conv_rhs => rw [← exp_turn u]
  fin_cases k
  · rw [if_pos (by rfl), ← exp_add_two_pi (turn u)]
    congr 1
    ring
  · rw [if_neg (by decide)]
    congr 1
    ring

/-- Off the real axis, doubling and then halving in the right copy gives back the point. -/
theorem half_mul_self_eq {w : Circle} (h : (w : ℂ).im ≠ 0) :
    half (if 0 < (w : ℂ).im then 1 else 0) (w * w) = w := by
  obtain ⟨t, rfl, h0, h1, h2⟩ := exists_lift h
  rw [coe_exp_im, ← Circle.exp_add]
  rcases lt_or_gt_of_ne h0 with ht | ht
  · rw [if_neg (Real.sin_neg_of_neg_of_neg_pi_lt ht h1).le.not_gt,
      ← exp_add_two_pi (t + t), half_exp_pos 0 (by linarith) (by linarith), if_pos rfl]
    rw [← exp_add_two_pi t]
    congr 1
    ring
  · rw [if_pos (Real.sin_pos_of_pos_of_lt_pi ht h2), half_exp_pos 1 (by linarith) (by linarith),
      if_neg (by decide)]
    congr 1
    ring

/-- Off the real axis the square is not `1`. -/
theorem mul_self_ne_one {w : Circle} (h : (w : ℂ).im ≠ 0) : w * w ≠ 1 := by
  obtain ⟨t, rfl, h0, h1, h2⟩ := exists_lift h
  rw [← Circle.exp_add]
  refine exp_ne_one (abs_pos.2 ?_) (abs_lt.2 ⟨by linarith, by linarith⟩)
  intro e
  exact h0 (by linarith)

/-! ### The tori -/

/-- The collar in terms of the copy. -/
theorem collar_eq (k : Fin 2) (q : ((Circle × Circle) × ℝ)) :
    collar k q = copy k (mk q.1.1 q.1.2 (Circle.exp (heightAngle 2 0 q.2))) := rfl

/-- The identification keeps the torus on negative sides and changes it on positive sides. -/
theorem cut_collar (i : Fin 2) (p : Circle × Circle) {s : ℝ} (hs : s ≠ 0) :
    cut (collar i (p, s)) = collar' (if s < 0 then i else i.rev) (p, s) := by
  rw [collar_eq, cut_copy, angles_mk]
  have ha := Real.arctan_lt_pi_div_two s
  have hb := Real.neg_pi_div_two_lt_arctan s
  show mk _ _ (half i _) = mk _ _ _
  congr 1
  rcases lt_or_gt_of_ne hs with h | h
  · have hn := Real.arctan_lt_zero.2 h
    rw [if_pos h, ← exp_add_two_pi, half_exp_pos i (by simp [heightAngle]; linarith)
      (by simp [heightAngle]; linarith)]
    fin_cases i
    · conv_rhs => rw [← exp_add_two_pi]
      congr 1
      simp [heightAngle]
      ring
    · congr 1
      simp [heightAngle]
      ring
  · have hn := Real.arctan_pos.2 h
    rw [if_neg h.not_gt, half_exp_pos i (by simp [heightAngle]; linarith)
      (by simp [heightAngle]; linarith)]
    fin_cases i <;> (congr 1; simp [heightAngle] <;> ring)

/-! ### The identification -/

/-- The point of a copy seen in the torus. -/
def fold : Pair → Torus := Sum.elim id id

/-- A point of a copy seen in the torus. -/
theorem fold_copy (k : Fin 2) (q : Torus) : fold (copy k q) = q := by
  fin_cases k <;> rfl

/-- The identification is smooth on a copy off its torus. -/
theorem contMDiffAt_cut_comp_copy (k : Fin 2) {p : Torus} (hp : (angles p).2.2 ≠ 1) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (cut ∘ copy k) p := by
  have h : (cut ∘ copy k) = fun z => mk (angles z).1 (angles z).2.1 (half k (angles z).2.2) :=
    funext fun z => cut_copy k z
  rw [h]
  exact contMDiff_mk contMDiff_angle_one.contMDiffAt contMDiff_angle_two.contMDiffAt
    (contMDiff_circleExp.contMDiffAt.comp p
      ((contDiff_const.add (contDiff_id.div_const 2)).contMDiff.contMDiffAt.comp p
        (ContMDiffAt.comp (f := fun z => (angles z).2.2) p (contMDiffAt_turn hp)
          contMDiff_angle_three.contMDiffAt)))

/-- The identification is smooth off the tori. -/
theorem contMDiffAt_cut (k : Fin 2) {p : Torus} (hp : (angles p).2.2 ≠ 1) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ cut (copy k p) := by
  have h : cut =ᶠ[𝓝 (copy k p)] (cut ∘ copy k) ∘ fold := by
    filter_upwards [(isOpenEmbedding_copy k).isOpen_range.mem_nhds ⟨p, rfl⟩]
    rintro _ ⟨q, rfl⟩
    show cut _ = cut (copy k (fold _))
    rw [fold_copy]
  refine ContMDiffAt.congr_of_eventuallyEq ?_ h
  exact ContMDiffAt.comp _ (by rw [fold_copy]; exact contMDiffAt_cut_comp_copy k hp)
    (ContMDiff.sumElim contMDiff_id contMDiff_id).contMDiffAt

/-- Near a point off the tori the inverse doubles the third angle into one fixed copy. -/
theorem uncut_eventuallyEq {p : Torus} (hp : ((angles p).2.2 : ℂ).im ≠ 0) :
    uncut =ᶠ[𝓝 p] fun z => copy (if 0 < ((angles p).2.2 : ℂ).im then 1 else 0)
      (mk (angles z).1 (angles z).2.1 ((angles z).2.2 * (angles z).2.2)) := by
  have hc : Continuous fun z : Torus => ((angles z).2.2 : ℂ).im :=
    Complex.continuous_im.comp (continuous_subtype_val.comp contMDiff_angle_three.continuous)
  rcases hp.lt_or_gt with h | h
  · filter_upwards [hc.continuousAt.eventually (Iio_mem_nhds h)] with z hz
    simp [uncut, point, h.not_gt, hz.not_gt]
  · filter_upwards [hc.continuousAt.eventually (Ioi_mem_nhds h)] with z hz
    simp [uncut, point, h, hz]

/-- The inverse is smooth off the tori. -/
theorem contMDiffAt_uncut {p : Torus} (hp : ((angles p).2.2 : ℂ).im ≠ 0) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ uncut p := by
  refine ContMDiffAt.congr_of_eventuallyEq ?_ (uncut_eventuallyEq hp)
  exact (contMDiff_copy _ _).comp p (contMDiff_mk contMDiff_angle_one.contMDiffAt
    contMDiff_angle_two.contMDiffAt
    (contMDiff_angle_three.contMDiffAt.mul contMDiff_angle_three.contMDiffAt))

/-- A lift of the three angles with the third in the open interval of one turn. -/
theorem exists_cover_eq (p : Torus) (hp : (angles p).2.2 ≠ 1) :
    ∃ x : Coord 3, cover x = p ∧ x 2 ∈ Ioo 0 (2 * Real.pi) := by
  refine ⟨WithLp.toLp 2 ![Complex.arg ((angles p).1 : ℂ), Complex.arg ((angles p).2.1 : ℂ),
    turn (angles p).2.2], ?_, ?_⟩
  · rw [cover_eq]
    conv_rhs => rw [← mk_angles p]
    simp [Circle.exp_arg, exp_turn]
  · exact ⟨by simpa using (turn_mem hp).1, by simpa using (turn_mem hp).2⟩

/-- The identification preserves orientation. -/
theorem preservesAt_cut (k : Fin 2) {p : Torus} (hp : (angles p).2.2 ≠ 1) :
    pairOrientation.PreservesAt orientation cut (copy k p) := by
  obtain ⟨x, rfl, hx⟩ := exists_cover_eq p hp
  have hj : ContMDiff (𝓡 3) (𝓡 3) ∞ (copy k ∘ cover) :=
    (contMDiff_copy k).comp (contMDiff_cover)
  refine Manifold.Orientation.PreservesAt.of_comp_right (j := copy k ∘ cover) (ψ := cut)
    (preservesAt_copy_cover k x) ?_ ((contMDiffAt_cut k hp).mdifferentiableAt (by simp))
    ((hj x).mdifferentiableAt (by simp))
  let g : ℝ → ℝ := fun t => (if k = 0 then Real.pi else 0) + t / 2
  have hg : ∀ t, HasDerivAt g (1 / 2) t := fun t => ((hasDerivAt_id t).div_const 2).const_add _
  have h : (cover ∘ heightMap g) =ᶠ[𝓝 x] cut ∘ (copy k ∘ cover) := by
    have hc : ContinuousAt (fun z : Coord 3 => z 2) x := by fun_prop
    filter_upwards [hc.eventually (Ioo_mem_nhds hx.1 hx.2)] with z hz
    show cover _ = cut (copy k (cover z))
    rw [cut_copy, cover_eq, cover_eq, angles_mk]
    show _ = mk _ _ (half k _)
    rw [half_exp_pos k hz.1 hz.2]
    simp [heightMap, g]
  refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_ h
  exact (preservesAt_cover _).comp (preservesAt_heightMap one_half_pos (hg _))
    ((contMDiff_cover _).mdifferentiableAt (by simp))
    ((contMDiffAt_heightMap
      (contDiff_const.add (contDiff_id.div_const 2)).contDiffAt).mdifferentiableAt (by simp))

/-- Its inverse preserves orientation. -/
theorem preservesAt_uncut {p : Torus} (hp : ((angles p).2.2 : ℂ).im ≠ 0) :
    orientation.PreservesAt pairOrientation uncut p := by
  have h1 : (angles p).2.2 ≠ 1 := fun h => hp (by simp [h])
  obtain ⟨x, rfl, -⟩ := exists_cover_eq p h1
  refine Manifold.Orientation.PreservesAt.of_comp_right (ψ := uncut) (preservesAt_cover x) ?_
    ((contMDiffAt_uncut hp).mdifferentiableAt (by simp))
    ((contMDiff_cover x).mdifferentiableAt (by simp))
  set k : Fin 2 := if 0 < ((angles (cover x)).2.2 : ℂ).im then 1 else 0
  have h : ((copy k ∘ cover) ∘ heightMap (2 * ·)) =ᶠ[𝓝 x] uncut ∘ cover := by
    filter_upwards [(contMDiff_cover).continuous.continuousAt.eventually
      (uncut_eventuallyEq hp)] with z hz
    show copy k (cover _) = uncut (cover z)
    rw [hz]
    congr 1
    simp [cover_eq, angles_mk, heightMap, ← Circle.exp_add, two_mul]
  refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_ h
  exact (preservesAt_copy_cover k _).comp (preservesAt_heightMap two_pos
      (by simpa using (hasDerivAt_id (x 2)).const_mul 2))
    (((contMDiff_copy k).comp (contMDiff_cover) _).mdifferentiableAt (by simp))
    ((contMDiffAt_heightMap (contDiff_const.mul contDiff_id).contDiffAt).mdifferentiableAt
      (by simp))

end FarTopology.Excision.TorusModel

end
