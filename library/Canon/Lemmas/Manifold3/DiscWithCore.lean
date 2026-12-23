/-
The spanning disc of the solid torus with the core circle attached: its embedded arcs and a path
round the core.
-/
import Canon.Lemmas.Manifold3.BoundaryArcs
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.PuncturedNeighbourhood

/-!
# The spanning disc with the core circle attached

In the solid torus `D² × S¹` the spanning disc `D² × {1}` and the core circle `{0} × S¹` meet in
the single point `(0, 1)`.  Their union is not a surface, but it separates embedded arcs from
paths: facts that do not mention boundary-incompressibility.

## Main statements

* `Manifold3.DiscWithCore.boundary_discWithCore`: the boundary points of the union, as a space of
  dimension `2`, are the points of the boundary circle of the disc.
* `Manifold3.DiscWithCore.snd_eq_one_of_injective`: an injective path of the union between two
  points of the disc stays in the disc, because it could only enter and leave the rest of the
  core circle through the point `(0, 1)`.
* `Manifold3.DiscWithCore.exists_path_boundary_of_injective`: an injective path between two
  boundary points is homotopic in the union, with fixed end points, to a path of the boundary
  circle.
* `Manifold3.DiscWithCore.coreLoop`: the loop at `(1, 1)` that runs along a radius to the centre,
  once round the core circle, and back.  In the solid torus it is homotopic, with fixed end
  points, to a loop of the boundary torus
  (`Manifold3.DiscWithCore.exists_homotopic_boundary_coreLoop`), but in the union it is not
  homotopic to a path of the disc (`Manifold3.DiscWithCore.not_homotopic_coreLoop`).
-/

open Set Topology unitInterval

/-- Two paths of `X` with the same end points are not homotopic, relative to their end points, if
some continuous map `ρ : X → Circle` carries them to `t ↦ exp (θ t)` and `t ↦ exp (φ t)` for
continuous real functions `θ` and `φ` that start at the same number and end at different
ones. -/
theorem Path.not_homotopic_of_circle_exp {X : Type*} [TopologicalSpace X] {x y : X}
    (p q : Path x y) (ρ : C(X, Circle)) (θ φ : C(I, ℝ)) (hp : ∀ t, ρ (p t) = Circle.exp (θ t))
    (hq : ∀ t, ρ (q t) = Circle.exp (φ t)) (h0 : θ 0 = φ 0) (h1 : θ 1 ≠ φ 1) :
    ¬ p.Homotopic q := by
  intro hpq
  have cov := Circle.isCoveringMap_exp
  have hrel : ContinuousMap.HomotopicRel (p.map ρ.continuous).toContinuousMap
      (q.map ρ.continuous).toContinuousMap {0, 1} := hpq.map ρ
  have h₀ : (p.map ρ.continuous).toContinuousMap 0 = Circle.exp (θ 0) := hp 0
  have h₁ : (q.map ρ.continuous).toContinuousMap 0 = Circle.exp (θ 0) := h0 ▸ hq 0
  have key := cov.liftPath_apply_one_eq_of_homotopicRel hrel (θ 0) h₀ h₁
  have e₀ : θ = cov.liftPath (p.map ρ.continuous).toContinuousMap (θ 0) h₀ := by
    rw [cov.eq_liftPath_iff']
    exact ⟨funext fun t => (hp t).symm, rfl⟩
  have e₁ : φ = cov.liftPath (q.map ρ.continuous).toContinuousMap (θ 0) h₁ := by
    rw [cov.eq_liftPath_iff']
    exact ⟨funext fun t => (hq t).symm, h0.symm⟩
  rw [← e₀, ← e₁] at key
  exact h1 key

namespace Manifold3

namespace DiscWithCore

/-- The spanning disc `D² × {1}` of the solid torus `D² × S¹` together with the core circle
`{0} × S¹`. -/
def discWithCore : Set (Metric.closedBall (0 : ℂ) 1 × Circle) := {p | p.2 = 1 ∨ (p.1 : ℂ) = 0}

/-- The point `(0, 1)` in which the disc and the core circle meet. -/
noncomputable def centre : discWithCore := ⟨(⟨0, by simp⟩, 1), Or.inl rfl⟩

/-- The punctured disc `{(z, 1) | z ≠ 0}`, an open subset of the union, is homeomorphic to the
punctured closed unit disc. -/
noncomputable def puncturedDiscHomeomorph :
    {z : Metric.closedBall (0 : ℂ) 1 | (z : ℂ) ≠ 0} ≃ₜ
      {s : discWithCore | ((s : Metric.closedBall (0 : ℂ) 1 × Circle).1 : ℂ) ≠ 0} where
  toFun z := ⟨⟨(z.1, 1), Or.inl rfl⟩, z.2⟩
  invFun s := ⟨(s.1 : Metric.closedBall (0 : ℂ) 1 × Circle).1, s.2⟩
  left_inv _ := rfl
  right_inv s := by
    have h : (s.1 : Metric.closedBall (0 : ℂ) 1 × Circle).2 = 1 :=
      s.1.2.resolve_right s.2
    exact Subtype.ext (Subtype.ext (Prod.ext rfl h.symm))
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop

/-- Off the core circle, the boundary points of the union are the points of norm `1`. -/
theorem mem_boundary_iff_of_ne_zero {s : discWithCore}
    (hs : ((s : Metric.closedBall (0 : ℂ) 1 × Circle).1 : ℂ) ≠ 0) :
    s ∈ TopManifold.boundary 2 discWithCore ↔
      ‖((s : Metric.closedBall (0 : ℂ) 1 × Circle).1 : ℂ)‖ = 1 := by
  have hopen : IsOpen {s : discWithCore |
      ((s : Metric.closedBall (0 : ℂ) 1 × Circle).1 : ℂ) ≠ 0} :=
    isOpen_ne_fun (by fun_prop) continuous_const
  have hopen' : IsOpen {z : Metric.closedBall (0 : ℂ) 1 | (z : ℂ) ≠ 0} :=
    isOpen_ne_fun continuous_subtype_val continuous_const
  have h1 : s ∈ TopManifold.boundary 2 discWithCore ↔
      (⟨s, hs⟩ : {s : discWithCore |
        ((s : Metric.closedBall (0 : ℂ) 1 × Circle).1 : ℂ) ≠ 0}) ∈ TopManifold.boundary 2 _ := by
    rw [TopManifold.boundary_subtype_of_isOpen hopen]
    rfl
  have h2 := Set.ext_iff.1 (TopManifold.preimage_boundary (n := 2) puncturedDiscHomeomorph)
    ⟨(s : Metric.closedBall (0 : ℂ) 1 × Circle).1, hs⟩
  have h3 : puncturedDiscHomeomorph ⟨(s : Metric.closedBall (0 : ℂ) 1 × Circle).1, hs⟩ =
      ⟨s, hs⟩ := puncturedDiscHomeomorph.right_inv ⟨s, hs⟩
  rw [mem_preimage, h3] at h2
  rw [h1, h2, TopManifold.boundary_subtype_of_isOpen hopen', mem_preimage,
    TopManifold.boundary_complexClosedBall]
  rfl

/-- The curve `t ↦ (t, 1)` of the union along a radius of the disc, for `t` cut off to
`[0, 1]`. -/
noncomputable def radiusCurve (t : ℝ) : discWithCore :=
  ⟨(⟨((max 0 (min t 1) : ℝ) : ℂ), by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor
    · linarith [le_max_left 0 (min t 1)]
    · exact max_le zero_le_one (min_le_right t 1)⟩, 1), Or.inl rfl⟩

/-- The curve `t ↦ (0, w exp (i t))` of the union along the core circle. -/
noncomputable def coreCurve (w : Circle) (t : ℝ) : discWithCore :=
  ⟨(⟨0, by simp⟩, w * Circle.exp t), Or.inr rfl⟩

/-- The curve `radiusCurve` is continuous. -/
theorem continuous_radiusCurve : Continuous radiusCurve := by
  refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk ?_ _) continuous_const) _
  fun_prop

/-- The curve `coreCurve w` is continuous. -/
theorem continuous_coreCurve (w : Circle) : Continuous (coreCurve w) := by
  refine Continuous.subtype_mk (Continuous.prodMk continuous_const ?_) _
  exact continuous_const.mul Circle.exp.continuous

/-- The curve `radiusCurve` takes the value `centre` at `0`. -/
theorem radiusCurve_zero : radiusCurve 0 = centre := by
  refine Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
  simp [radiusCurve, centre]

/-- The curve `coreCurve w` takes the value `(0, w)` at `0`. -/
theorem coreCurve_zero (w : Circle) :
    (coreCurve w 0 : Metric.closedBall (0 : ℂ) 1 × Circle) = (⟨0, by simp⟩, w) := by
  simp [coreCurve]

/-- For `0 < t < π` the point `Circle.exp t` of the unit circle has positive imaginary part. -/
theorem im_exp_pos {t : ℝ} (h0 : 0 < t) (h1 : t < Real.pi) : 0 < (Circle.exp t : ℂ).im := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_pos_of_lt_pi h0 h1

/-- The point `(0, 1)`, at which the core circle is attached to the disc, is not a boundary point
of the union: near it the union falls into the disc and the core circle. -/
theorem centre_notMem_boundary : centre ∉ TopManifold.boundary 2 discWithCore := by
  let g : discWithCore → ℝ := fun s =>
    ‖((s : Metric.closedBall (0 : ℂ) 1 × Circle).1 : ℂ)‖ -
      ‖(((s : Metric.closedBall (0 : ℂ) 1 × Circle).2 : Circle) : ℂ) - 1‖
  have hg : Continuous g := by
    refine Continuous.sub (by fun_prop) (Continuous.norm (Continuous.sub ?_ continuous_const))
    exact continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  refine TopManifold.notMem_boundary_of_sign (U := univ) Filter.univ_mem g hg.continuousOn
    (fun s _ hs hs0 => hs ?_) (by simp [g, centre]) (fun W hW => ?_) fun W hW => ?_
  · rcases s.2 with h | h
    · have h1 : ‖((s : Metric.closedBall (0 : ℂ) 1 × Circle).1 : ℂ)‖ = 0 := by
        simpa [g, h] using hs0
      exact Subtype.ext (Prod.ext (Subtype.ext (norm_eq_zero.1 h1)) h)
    · have h1 : ‖(((s : Metric.closedBall (0 : ℂ) 1 × Circle).2 : Circle) : ℂ) - 1‖ = 0 := by
        simpa [g, h] using hs0
      have h2 : (((s : Metric.closedBall (0 : ℂ) 1 × Circle).2 : Circle) : ℂ) = 1 :=
        sub_eq_zero.1 (norm_eq_zero.1 h1)
      exact Subtype.ext (Prod.ext (Subtype.ext h) (Subtype.ext h2))
  · obtain ⟨t, ht0, ht1, htW⟩ := TopManifold.exists_mem_of_continuousAt
      continuous_radiusCurve.continuousAt (radiusCurve_zero ▸ hW) one_pos
    refine ⟨_, htW, ?_⟩
    have e : max 0 (min t 1) = t := by
      rw [min_eq_left ht1.le, max_eq_right ht0.le]
    simp only [g, radiusCurve, e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0,
      Circle.coe_one, sub_self, norm_zero, sub_zero]
    exact ht0
  · have h0 : coreCurve 1 0 = centre := Subtype.ext (by rw [coreCurve_zero]; rfl)
    obtain ⟨t, ht0, ht1, htW⟩ := TopManifold.exists_mem_of_continuousAt
      (continuous_coreCurve 1).continuousAt (h0 ▸ hW) Real.pi_pos
    refine ⟨_, htW, ?_⟩
    have him := im_exp_pos ht0 ht1
    have hne : (Circle.exp t : ℂ) - 1 ≠ 0 := fun h => by
      rw [sub_eq_zero.1 h] at him
      simp at him
    simp only [g, coreCurve, one_mul, norm_zero, zero_sub, neg_lt_zero]
    exact norm_pos_iff.2 hne

/-- A point `(0, w)` of the core circle with `w ≠ 1` is not a boundary point of the union: near
it the union is the core circle, which the point cuts in two. -/
theorem notMem_boundary_of_snd_ne_one {s : discWithCore}
    (hs : (s : Metric.closedBall (0 : ℂ) 1 × Circle).2 ≠ 1) :
    s ∉ TopManifold.boundary 2 discWithCore := by
  set w₀ : Circle := (s : Metric.closedBall (0 : ℂ) 1 × Circle).2 with hw₀
  have hz₀ : ((s : Metric.closedBall (0 : ℂ) 1 × Circle).1 : ℂ) = 0 := s.2.resolve_left hs
  have hsw : (coreCurve w₀ 0 : discWithCore) = s :=
    Subtype.ext (by rw [coreCurve_zero]; exact Prod.ext (Subtype.ext hz₀.symm) rfl)
  let u : discWithCore → ℂ := fun r =>
    (((r : Metric.closedBall (0 : ℂ) 1 × Circle).2 : Circle) : ℂ) * (starRingEnd ℂ) (w₀ : ℂ)
  have hsnd : Continuous fun r : discWithCore =>
      (((r : Metric.closedBall (0 : ℂ) 1 × Circle).2 : Circle) : ℂ) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  have hu : Continuous u := hsnd.mul continuous_const
  have hus : u s = 1 := by
    simp only [u, ← hw₀, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
    norm_num
  have hucurve : ∀ t : ℝ, u (coreCurve w₀ t) = (Circle.exp t : ℂ) := fun t => by
    simp only [u, coreCurve, Circle.coe_mul]
    rw [mul_comm (w₀ : ℂ), mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Circle.norm_coe]
    norm_num
  let U : Set discWithCore :=
    {r | (r : Metric.closedBall (0 : ℂ) 1 × Circle).2 ≠ 1 ∧ 0 < (u r).re}
  have hU : IsOpen U :=
    (isOpen_ne_fun (continuous_snd.comp continuous_subtype_val) continuous_const).inter
      (isOpen_lt continuous_const (Complex.continuous_re.comp hu))
  have hsU : s ∈ U := ⟨hs, by rw [hus]; simp⟩
  refine TopManifold.notMem_boundary_of_sign (hU.mem_nhds hsU) (fun r => (u r).im)
    (Complex.continuous_im.comp hu).continuousOn (fun r hr hrs him => hrs ?_) (by rw [hus]; simp)
    (fun W hW => ?_) fun W hW => ?_
  · have hr0 : ((r : Metric.closedBall (0 : ℂ) 1 × Circle).1 : ℂ) = 0 := r.2.resolve_left hr.1
    have hnorm : ‖u r‖ = 1 := by
      simp only [u, norm_mul, Circle.norm_coe, RCLike.norm_conj, mul_one]
    have hre : (u r).re = 1 := by
      have h1 : (u r).re ^ 2 + (u r).im ^ 2 = 1 := by
        have h4 := Complex.sq_norm (u r)
        rw [hnorm, Complex.normSq_apply] at h4
        nlinarith [h4]
      have h2 : (u r).im = 0 := him
      rw [h2] at h1
      nlinarith [hr.2]
    have hur : u r = 1 := Complex.ext hre him
    have hrw : (((r : Metric.closedBall (0 : ℂ) 1 × Circle).2 : Circle) : ℂ) = (w₀ : ℂ) := by
      have h3 : u r * (w₀ : ℂ) = (w₀ : ℂ) := by rw [hur, one_mul]
      simp only [u] at h3
      rwa [mul_assoc, mul_comm ((starRingEnd ℂ) (w₀ : ℂ)), Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow, Complex.ofReal_one, mul_one] at h3
    exact Subtype.ext (Prod.ext (Subtype.ext (hr0.trans hz₀.symm)) (Subtype.ext hrw))
  · obtain ⟨t, ht0, ht1, htW⟩ := TopManifold.exists_mem_of_continuousAt
      (continuous_coreCurve w₀).continuousAt (hsw ▸ hW) Real.pi_pos
    exact ⟨_, htW, by rw [hucurve]; exact im_exp_pos ht0 ht1⟩
  · have hc : Continuous fun t : ℝ => coreCurve w₀ (-t) :=
      (continuous_coreCurve w₀).comp continuous_neg
    obtain ⟨t, ht0, ht1, htW⟩ := TopManifold.exists_mem_of_continuousAt (γ := fun t : ℝ =>
      coreCurve w₀ (-t)) hc.continuousAt (by simpa [hsw] using hW) Real.pi_pos
    refine ⟨_, htW, ?_⟩
    rw [hucurve, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    exact neg_lt_zero.2 (Real.sin_pos_of_pos_of_lt_pi ht0 ht1)

/-- The boundary points of the union, as a space of dimension `2`, are the points of the boundary
circle of the disc. -/
theorem boundary_discWithCore :
    TopManifold.boundary 2 discWithCore =
      {s : discWithCore | (s : Metric.closedBall (0 : ℂ) 1 × Circle).2 = 1 ∧
        ‖((s : Metric.closedBall (0 : ℂ) 1 × Circle).1 : ℂ)‖ = 1} := by
  ext s
  by_cases hz : ((s : Metric.closedBall (0 : ℂ) 1 × Circle).1 : ℂ) = 0
  · have hn : ¬ ‖((s : Metric.closedBall (0 : ℂ) 1 × Circle).1 : ℂ)‖ = 1 := by
      rw [hz, norm_zero]
      exact zero_ne_one
    by_cases hw : (s : Metric.closedBall (0 : ℂ) 1 × Circle).2 = 1
    · have hs : s = centre := Subtype.ext (Prod.ext (Subtype.ext hz) hw)
      simp only [mem_ofPred_eq, hn, and_false, iff_false]
      rw [hs]
      exact centre_notMem_boundary
    · simp only [mem_ofPred_eq, hn, and_false, iff_false]
      exact notMem_boundary_of_snd_ne_one hw
  · rw [mem_boundary_iff_of_ne_zero hz]
    simp only [mem_ofPred_eq, iff_and_self]
    exact fun _ => s.2.resolve_right hz

/-- An injective path of the union between two points of the disc stays in the disc: it could
enter the rest of the core circle, and leave it again, only through the point `(0, 1)`. -/
theorem snd_eq_one_of_injective {x y : discWithCore} (α : Path x y)
    (hinj : Function.Injective α) (hx : (x : Metric.closedBall (0 : ℂ) 1 × Circle).2 = 1)
    (hy : (y : Metric.closedBall (0 : ℂ) 1 × Circle).2 = 1) (t : I) :
    (α t : Metric.closedBall (0 : ℂ) 1 × Circle).2 = 1 := by
  by_contra hne
  let w : ℝ → Circle := fun r => (α.extend r : Metric.closedBall (0 : ℂ) 1 × Circle).2
  let z : ℝ → ℂ := fun r => ((α.extend r : Metric.closedBall (0 : ℂ) 1 × Circle).1 : ℂ)
  have hw : Continuous w :=
    continuous_snd.comp (continuous_subtype_val.comp α.extend.continuous)
  have hz : Continuous z :=
    continuous_subtype_val.comp
      (continuous_fst.comp (continuous_subtype_val.comp α.extend.continuous))
  have hwz : ∀ r, w r ≠ 1 → z r = 0 := fun r hr => (α.extend r).2.resolve_left hr
  have hwt : w t ≠ 1 := by
    simp only [w, α.extend_apply t.2]
    exact hne
  have hw0 : w 0 = 1 := by simp only [w, α.extend_zero]; exact hx
  have hw1 : w 1 = 1 := by simp only [w, α.extend_one]; exact hy
  have hclosed : IsClosed (w ⁻¹' {1}) := isClosed_singleton.preimage hw
  have hzclosed : IsClosed (z ⁻¹' {0}) := isClosed_singleton.preimage hz
  obtain ⟨a, haA, hamax⟩ := (isCompact_Icc.inter_right hclosed).exists_isGreatest
    (⟨0, ⟨le_rfl, t.2.1⟩, hw0⟩ : (Icc 0 (t : ℝ) ∩ w ⁻¹' {1}).Nonempty)
  obtain ⟨b, hbB, hbmin⟩ := (isCompact_Icc.inter_right hclosed).exists_isLeast
    (⟨1, ⟨t.2.2, le_rfl⟩, hw1⟩ : (Icc (t : ℝ) 1 ∩ w ⁻¹' {1}).Nonempty)
  have hat : a < t := lt_of_le_of_ne haA.1.2 fun h => hwt (h ▸ haA.2)
  have htb : (t : ℝ) < b := lt_of_le_of_ne hbB.1.1 fun h => hwt (h ▸ hbB.2)
  have hza : z a = 0 := by
    have hsub : Ioc a (t : ℝ) ⊆ z ⁻¹' {0} := fun r hr =>
      hwz r fun h => not_lt.2 (hamax ⟨⟨haA.1.1.trans hr.1.le, hr.2⟩, h⟩) hr.1
    have h := closure_minimal hsub hzclosed
    rw [closure_Ioc hat.ne] at h
    exact h ⟨le_rfl, hat.le⟩
  have hzb : z b = 0 := by
    have hsub : Ico (t : ℝ) b ⊆ z ⁻¹' {0} := fun r hr =>
      hwz r fun h => not_lt.2 (hbmin ⟨⟨hr.1, hr.2.le.trans hbB.1.2⟩, h⟩) hr.2
    have h := closure_minimal hsub hzclosed
    rw [closure_Ico htb.ne] at h
    exact h ⟨htb.le, le_rfl⟩
  have ha01 : a ∈ Icc (0 : ℝ) 1 := ⟨haA.1.1, haA.1.2.trans t.2.2⟩
  have hb01 : b ∈ Icc (0 : ℝ) 1 := ⟨t.2.1.trans hbB.1.1, hbB.1.2⟩
  have hab : α.extend a = α.extend b :=
    Subtype.ext (Prod.ext (Subtype.ext (hza.trans hzb.symm)) (haA.2.trans hbB.2.symm))
  rw [α.extend_apply ha01, α.extend_apply hb01] at hab
  have h := congrArg Subtype.val (hinj hab)
  simp only at h
  linarith

/-- The inclusion `z ↦ (z, 1)` of the closed unit disc as the disc of the union. -/
noncomputable def discInclusion : C(Metric.closedBall (0 : ℂ) 1, discWithCore) where
  toFun z := ⟨(z, 1), Or.inl rfl⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop

/-- The first coordinate `(z, w) ↦ z` on the union. -/
def discProjection : C(discWithCore, Metric.closedBall (0 : ℂ) 1) where
  toFun s := (s : Metric.closedBall (0 : ℂ) 1 × Circle).1
  continuous_toFun := continuous_fst.comp continuous_subtype_val

/-- The second coordinate `(z, w) ↦ w` on the union. -/
def coreProjection : C(discWithCore, Circle) where
  toFun s := (s : Metric.closedBall (0 : ℂ) 1 × Circle).2
  continuous_toFun := continuous_snd.comp continuous_subtype_val

/-- A point `s` of `discWithCore` with second coordinate `1` is the image under `discInclusion` of
`discProjection s`. -/
theorem discInclusion_discProjection {s : discWithCore}
    (hs : (s : Metric.closedBall (0 : ℂ) 1 × Circle).2 = 1) :
    discInclusion (discProjection s) = s :=
  Subtype.ext (Prod.ext rfl hs.symm)

/-- An injective path of the union between two of its boundary points is homotopic in the union,
with fixed end points, to a path of boundary points: it stays in the disc, which is simply
connected and has a connected boundary circle. -/
theorem exists_path_boundary_of_injective {x y : discWithCore} (α : Path x y)
    (hinj : Function.Injective α) (hx : x ∈ TopManifold.boundary 2 discWithCore)
    (hy : y ∈ TopManifold.boundary 2 discWithCore) :
    ∃ β' : Path x y, (∀ t, β' t ∈ TopManifold.boundary 2 discWithCore) ∧ α.Homotopic β' := by
  rw [boundary_discWithCore] at hx hy
  have hα : ∀ t, discInclusion (discProjection (α t)) = α t := fun t =>
    discInclusion_discProjection (snd_eq_one_of_injective α hinj hx.1 hy.1 t)
  let u : Circle := ⟨(discProjection x : ℂ), mem_sphere_zero_iff_norm.2 hx.2⟩
  let v : Circle := ⟨(discProjection y : ℂ), mem_sphere_zero_iff_norm.2 hy.2⟩
  let ι : C(Circle, Metric.closedBall (0 : ℂ) 1) :=
    ⟨fun c => ⟨(c : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe c).le⟩,
      Continuous.subtype_mk continuous_subtype_val _⟩
  let c : Path (discProjection x) (discProjection y) :=
    ((PathConnectedSpace.somePath u v).map ι.continuous).cast (Subtype.ext rfl) (Subtype.ext rfl)
  have hx' : x = discInclusion (discProjection x) := (discInclusion_discProjection hx.1).symm
  have hy' : y = discInclusion (discProjection y) := (discInclusion_discProjection hy.1).symm
  refine ⟨(c.map discInclusion.continuous).cast hx' hy', fun t => ?_, ?_⟩
  · rw [boundary_discWithCore]
    exact ⟨rfl, Circle.norm_coe _⟩
  · have := Circle.contractibleSpace_closedBall
    have h1 : (α.map discProjection.continuous).Homotopic c :=
      SimplyConnectedSpace.paths_homotopic _ _
    have h2 := h1.map discInclusion
    have e : α = ((α.map discProjection.continuous).map discInclusion.continuous).cast hx' hy' :=
      Path.ext (funext fun t => (hα t).symm)
    rw [e]
    obtain ⟨F⟩ := h2
    exact ⟨F.cast rfl rfl⟩

/-- The point `(1, 1)` of the boundary circle of the disc. -/
noncomputable def rimPoint : discWithCore := ⟨(⟨1, by simp⟩, 1), Or.inl rfl⟩

/-- The point `rimPoint` lies in the boundary of `discWithCore`. -/
theorem rimPoint_mem_boundary : rimPoint ∈ TopManifold.boundary 2 discWithCore := by
  rw [boundary_discWithCore]
  exact ⟨rfl, by simp [rimPoint]⟩

/-- The angle `2 π min (1, max (0, 3 t - 1))` of the loop `coreLoop` around the core circle. -/
noncomputable def coreAngle : C(I, ℝ) where
  toFun t := 2 * Real.pi * min 1 (max 0 (3 * (t : ℝ) - 1))
  continuous_toFun := by fun_prop

/-- The loop of the union at `(1, 1)` that runs along the radius to the centre `(0, 1)` of the
disc, once round the core circle, and back along the radius:
`t ↦ (max (0, 1 - 3 t, 3 t - 2), exp (2 π i min (1, max (0, 3 t - 1))))`. -/
noncomputable def coreLoop : Path rimPoint rimPoint where
  toFun t := ⟨(⟨((max 0 (max (1 - 3 * (t : ℝ)) (3 * (t : ℝ) - 2)) : ℝ) : ℂ), by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor
      · linarith [le_max_left 0 (max (1 - 3 * (t : ℝ)) (3 * (t : ℝ) - 2))]
      · exact max_le zero_le_one (max_le (by linarith [t.2.1]) (by linarith [t.2.2]))⟩,
      Circle.exp (coreAngle t)), by
    rcases le_total (3 * (t : ℝ) - 1) 0 with h | h
    · left
      simp [coreAngle, max_eq_left h]
    · rcases le_total 1 (3 * (t : ℝ) - 1) with h' | h'
      · left
        simp [coreAngle, max_eq_right h, min_eq_left h']
      · right
        have h1 : max (1 - 3 * (t : ℝ)) (3 * (t : ℝ) - 2) ≤ 0 := max_le (by linarith) (by linarith)
        simp [max_eq_left h1]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_) _
    · fun_prop
    · exact Circle.exp.continuous.comp coreAngle.continuous
  source' := by
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
    · simp [rimPoint]
      norm_num
    · simp [rimPoint, coreAngle]
  target' := by
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
    · simp [rimPoint]
      norm_num
    · simp [rimPoint, coreAngle]
      norm_num

/-- In the solid torus the loop `coreLoop` is homotopic, with fixed end points, to a loop of the
boundary torus: its projection to the longitude `{1} × S¹`. -/
theorem exists_homotopic_boundary_coreLoop :
    ∃ β : Path (rimPoint : Metric.closedBall (0 : ℂ) 1 × Circle) rimPoint,
      Set.range β ⊆ TopManifold.boundary 3 (Metric.closedBall (0 : ℂ) 1 × Circle) ∧
        (coreLoop.map continuous_subtype_val).Homotopic β := by
  have h1 : (((rimPoint : discWithCore) : Metric.closedBall (0 : ℂ) 1 × Circle).1 : ℂ) = 1 := rfl
  refine ⟨BoundaryArcs.longitudePath (coreLoop.map continuous_subtype_val) h1 h1, ?_,
    BoundaryArcs.homotopic_longitudePath _ h1 h1⟩
  rintro _ ⟨t, rfl⟩
  rw [TopManifold.boundary_solidTorus, BoundaryArcs.longitudePath_apply]
  simp

/-- In the union the loop `coreLoop` is not homotopic, with fixed end points, to a loop of the
disc: its angle around the core circle grows from `0` to `2 π`. -/
theorem not_homotopic_coreLoop (β' : Path rimPoint rimPoint)
    (hβ' : ∀ t, (β' t : Metric.closedBall (0 : ℂ) 1 × Circle).2 = 1) :
    ¬ coreLoop.Homotopic β' := by
  refine Path.not_homotopic_of_circle_exp coreLoop β' coreProjection coreAngle
    (ContinuousMap.const I 0) (fun t => rfl) (fun t => ?_) ?_ ?_
  · simp only [coreProjection, ContinuousMap.coe_mk, ContinuousMap.const_apply, Circle.exp_zero]
    exact hβ' t
  · simp [coreAngle]
  · simp only [coreAngle, ContinuousMap.coe_mk, ContinuousMap.const_apply]
    norm_num

end DiscWithCore

end Manifold3
