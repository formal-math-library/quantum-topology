import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.SupportedDiffeomorph
import Canon.Lemmas.Manifold.Orientation.TorusOverHalfSpace
import Canon.Lemmas.Surface.EdgeGluingPuncture
import Canon.Surface.MappingClassGroup
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# A shear that fixes the boundary

The manifold is the torus times the half line `[0, ∞)`, with the boundary points over the half
`re w ≤ 1/2` of the second circle removed.  Its fundamental group is that of the torus, and the
shear `(z, w, t) ↦ (z θ(w), w, t)`, where `θ` has degree one and is one where `re w ≥ 1/2`, fixes
the boundary pointwise and moves the homotopy class of the second circle.

## Main results

* `Surface.BoundaryShear.member`: the shear as a member of the group of diffeomorphisms.
* `Surface.BoundaryShear.exists_mapOfEq_inv_mul_notMem`: it does not act trivially on the
  fundamental group modulo its commutator subgroup.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Surface.BoundaryShear

/-- The weight: `0` on the left half of the circle and `1` where the real part is at least `1/2`. -/
def weight (w : Circle) : ℝ :=
  Real.smoothTransition (2 * (w : ℂ).re)

/-- The segment from `w` to `1`, stopped at the weight. -/
def path (w : Circle) (a : ℝ) : ℂ :=
  ((1 - a * weight w : ℝ) : ℂ) * (w : ℂ) + ((a * weight w : ℝ) : ℂ)

/-- The segment avoids the origin. -/
theorem path_ne_zero (w : Circle) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) : path w a ≠ 0 := by
  rcases le_or_gt (w : ℂ).re 0 with h | h
  · have : weight w = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [path, this]
  · intro h0
    have h1 := congrArg Complex.re h0
    have hb : a * weight w ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg ha.1 (Real.smoothTransition.nonneg _),
        mul_le_one₀ ha.2 (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩
    simp [path] at h1
    rcases hb.1.eq_or_lt with h2 | h2
    · rw [← h2] at h1
      nlinarith
    · nlinarith [mul_nonneg (sub_nonneg.2 hb.2) h.le]

/-- The map of degree one which is `1` on the right part of the circle. -/
def turn (w : Circle) : Circle :=
  ⟨(‖path w 1‖⁻¹ : ℝ) • path w 1, mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (path_ne_zero w ⟨zero_le_one, le_rfl⟩))])⟩

/-- It is `1` where the real part is at least `1/2`. -/
theorem turn_eq_one {w : Circle} (h : 1 / 2 ≤ (w : ℂ).re) : turn w = 1 := by
  have : weight w = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  exact Circle.ext (by simp [turn, path, this])

/-- It is smooth. -/
theorem contMDiff_turn : ContMDiff (𝓡 1) (𝓡 1) ∞ turn := by
  have := Fact.mk Complex.finrank_real_complex
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun w : Circle => (w : ℂ) :=
    contMDiff_coe_sphere
  have hf : ContDiffOn ℝ ∞ (fun v : ℂ =>
      (‖((1 - Real.smoothTransition (2 * v.re) : ℝ) : ℂ) * v +
          ((Real.smoothTransition (2 * v.re) : ℝ) : ℂ)‖⁻¹ : ℝ) •
        (((1 - Real.smoothTransition (2 * v.re) : ℝ) : ℂ) * v +
          ((Real.smoothTransition (2 * v.re) : ℝ) : ℂ)))
      {v : ℂ | ((1 - Real.smoothTransition (2 * v.re) : ℝ) : ℂ) * v +
          ((Real.smoothTransition (2 * v.re) : ℝ) : ℂ) ≠ 0} := by
    have hs : ContDiff ℝ ∞ fun v : ℂ => Real.smoothTransition (2 * v.re) :=
      Real.smoothTransition.contDiff.comp (contDiff_const.mul Complex.reCLM.contDiff)
    have hq : ContDiff ℝ ∞ fun v : ℂ => ((1 - Real.smoothTransition (2 * v.re) : ℝ) : ℂ) * v +
        ((Real.smoothTransition (2 * v.re) : ℝ) : ℂ) :=
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub hs)).mul contDiff_id).add
        (Complex.ofRealCLM.contDiff.comp hs)
    exact ((hq.contDiffOn.norm ℝ fun v hv => hv).inv fun v hv => norm_ne_zero_iff.2 hv).smul
      hq.contDiffOn
  refine ContMDiff.codRestrict_sphere (hf := ?_) _
  refine (hf.contMDiffOn.comp_contMDiff hc fun w => ?_).congr fun w => ?_
  · simpa [path, weight] using path_ne_zero w (a := 1) ⟨zero_le_one, le_rfl⟩
  · simp [path, weight]

/-- The ambient torus times the half line. -/
abbrev Ambient : Type := (Circle × Circle) × EuclideanHalfSpace 1

/-- The model of the ambient manifold. -/
abbrev model : ModelWithCorners ℝ
    ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1))
    (ModelProd (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
      (EuclideanHalfSpace 1)) :=
  ((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)

/-- The manifold: boundary points are kept only over the right part of the second circle. -/
def space : TopologicalSpace.Opens Ambient :=
  ⟨{p | 0 < p.2.1 0} ∪ {p | 1 / 2 < (p.1.2 : ℂ).re},
    (isOpen_lt continuous_const (by fun_prop)).union (isOpen_lt continuous_const (by fun_prop))⟩

/-- The manifold is connected. -/
theorem isPreconnected_univ_space : IsPreconnected (univ : Set space) := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, image_univ, Subtype.range_coe]
  let up : ℝ → EuclideanHalfSpace 1 := fun r => ⟨EuclideanSpace.single 0 (max r 0), by simp⟩
  have hup : Continuous up := by
    refine Continuous.subtype_mk ?_ _
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      simp only [Pi.single_apply]; split_ifs <;> fun_prop)
  have hmem : ∀ t : EuclideanHalfSpace 1, up (t.1 0) = t := fun t => by
    refine Subtype.ext ?_
    ext i
    rw [Fin.eq_zero i]
    simp [up, max_eq_left t.2]
  refine IsPreconnected.subset_closure
    ((isPreconnected_univ (α := Circle × Circle)).prod
      ((isPreconnected_Ioi (a := (0 : ℝ))).image up hup.continuousOn)) ?_ fun p _ => ?_
  · rintro ⟨q, t⟩ ⟨-, r, hr, rfl⟩
    exact Or.inl (by simpa [up] using hr)
  · rw [closure_prod_eq, closure_univ]
    refine ⟨mem_univ _, ?_⟩
    have h : p.2.1 0 ∈ closure (Ioi (0 : ℝ)) := by
      rw [closure_Ioi]
      exact p.2.2
    exact hmem p.2 ▸ image_closure_subset_closure_image hup (mem_image_of_mem up h)

/-- The shear as a diffeomorphism of the manifold. -/
def diffeo : space ≃ₘ⟮model, model⟯ space where
  toFun p := ⟨((p.1.1.1 * turn p.1.1.2, p.1.1.2), p.1.2), p.2⟩
  invFun p := ⟨((p.1.1.1 * (turn p.1.1.2)⁻¹, p.1.1.2), p.1.2), p.2⟩
  left_inv p := by simp
  right_inv p := by simp
  contMDiff_toFun := by
    have hv : ContMDiff model model ∞ (Subtype.val : space → Ambient) := contMDiff_subtype_val
    have h1 := contMDiff_fst.comp (contMDiff_fst.comp hv)
    have h2 := contMDiff_snd.comp (contMDiff_fst.comp hv)
    exact (ContMDiff.subtypeVal_comp_iff _ _).1
      (((h1.mul (contMDiff_turn.comp h2)).prodMk h2).prodMk (contMDiff_snd.comp hv))
  contMDiff_invFun := by
    have hv : ContMDiff model model ∞ (Subtype.val : space → Ambient) := contMDiff_subtype_val
    have h1 := contMDiff_fst.comp (contMDiff_fst.comp hv)
    have h2 := contMDiff_snd.comp (contMDiff_fst.comp hv)
    exact (ContMDiff.subtypeVal_comp_iff _ _).1
      (((h1.mul (contMDiff_turn.comp h2).inv).prodMk h2).prodMk (contMDiff_snd.comp hv))

/-- Off the left part of the second circle the shear is the identity. -/
theorem diffeo_eq {p : space} (h : 1 / 2 ≤ (p.1.1.2 : ℂ).re) : diffeo p = p := by
  refine Subtype.ext ?_
  change ((p.1.1.1 * turn p.1.1.2, p.1.1.2), p.1.2) = p.1
  rw [turn_eq_one h, mul_one]

/-- The base point `((1, 1), 0)`. -/
def basePoint : space :=
  ⟨((1, 1), ⟨0, by simp⟩), Or.inr (by simp; norm_num)⟩

/-- The boundary of the manifold lies over the right part of the second circle. -/
theorem mem_boundary {p : space} (hp : p ∈ model.boundary space) : p.1.2.1 0 = 0 := by
  rw [Manifold.mem_boundary_opens_iff, ModelWithCorners.boundary_of_boundaryless_left] at hp
  have h := hp.2
  change (𝓡∂ 1).IsBoundaryPoint _ at h
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace] at h
  simpa [eq_comm, chartAt_self_eq] using h

/-- The base point lies on the boundary. -/
theorem basePoint_mem : basePoint ∈ model.boundary space := by
  rw [Manifold.mem_boundary_opens_iff, ModelWithCorners.boundary_of_boundaryless_left]
  refine ⟨mem_univ _, ?_⟩
  change (𝓡∂ 1).IsBoundaryPoint _
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  simp [basePoint, chartAt_self_eq]

/-- For every orientation the shear is an orientation-preserving diffeomorphism fixing the
boundary. -/
def member (o : Manifold.Orientation model space) : diffeoGroup o (∅ : Set space) :=
  ⟨diffeo.toHomeomorph,
    ⟨⟨diffeo.contMDiff, diffeo.symm.contMDiff,
      o.preserves_diffeomorph_of_eq_off (by norm_num) diffeo isPreconnected_univ_space
        (isClosed_le (by fun_prop) continuous_const :
          IsClosed {p : space | (p.1.1.2 : ℂ).re ≤ 1 / 2})
        (subset_univ _) (fun p hp => diffeo_eq (le_of_lt (not_le.1 hp)))
        (mem_univ basePoint) (by simp [basePoint]; norm_num)⟩,
    fun p hp => diffeo_eq (p.2.resolve_left fun h : 0 < p.1.2.1 0 => (mem_boundary hp ▸ h).false).le⟩,
    Set.image_empty _⟩

/-- The manifold has an orientation. -/
def orientation : Manifold.Orientation model space :=
  (torusOrientation.prod (Manifold.Orientation.ofModel (𝓡∂ 1)
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 1))).orientation)).restrictOpens space

/-- The first circle coordinate. -/
def coord : C(space, Circle) :=
  ⟨fun p => p.1.1.1, by fun_prop⟩

/-- The first coordinate of the base point is `1`. -/
theorem coord_basePoint : coord basePoint = 1 := rfl

/-- The second circle, lifted into the interior between its ends. -/
def loop : Path basePoint basePoint where
  toFun s := ⟨((1, Circle.exp (2 * Real.pi * s)),
    ⟨EuclideanSpace.single 0 ((s : ℝ) * (1 - s)), by
      simpa using mul_nonneg s.2.1 (sub_nonneg.2 s.2.2)⟩), by
    rcases (mul_nonneg s.2.1 (sub_nonneg.2 s.2.2)).eq_or_lt with h | h
    · refine Or.inr ?_
      rcases mul_eq_zero.1 h.symm with h0 | h0
      · simp [h0]; norm_num
      · rw [sub_eq_zero] at h0
        simp [← h0]; norm_num
    · exact Or.inl (by simpa using h)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (by fun_prop) (Continuous.subtype_mk ?_ _)) _
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      simp only [Pi.single_apply]; split_ifs <;> fun_prop)
  source' := Subtype.ext (Prod.ext (by simp [basePoint]) (Subtype.ext (by simp [basePoint])))
  target' := Subtype.ext (Prod.ext (by simp [basePoint]) (Subtype.ext (by simp [basePoint])))

/-- The first circle coordinate is trivial on the commutator subgroup. -/
theorem mapOfEq_eq_one_of_mem {y : FundamentalGroup space basePoint}
    (hy : y ∈ commutator (FundamentalGroup space basePoint)) :
    FundamentalGroup.mapOfEq coord coord_basePoint y = 1 := by
  let χ := (Circle.fundamentalGroupEquiv 1).toMonoidHom.comp
    (FundamentalGroup.mapOfEq coord coord_basePoint)
  have h := Abelianization.commutator_subset_ker χ hy
  exact (Circle.fundamentalGroupEquiv 1).map_eq_one_iff.1 (MonoidHom.mem_ker.1 h)

/-- The image of the class of a loop under a map that preserves base points. -/
private theorem mapOfEq_mk {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    {x : X} {y : Y} (e : f x = y) (q : Path x x) :
    FundamentalGroup.mapOfEq f e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) =
      FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ((q.map f.continuous).cast e.symm e.symm)) :=
  FundamentalGroup.mapOfEq_apply f e _

/-- On the second circle the first coordinate of the shear is a loop of winding number one. -/
theorem fundamentalGroupEquiv_coord_diffeo_loop (h : (diffeo.toHomeomorph : C(space, space)) basePoint = basePoint) :
    Circle.fundamentalGroupEquiv 1 (FundamentalGroup.mapOfEq coord coord_basePoint
      (FundamentalGroup.mapOfEq (diffeo.toHomeomorph : C(space, space)) h
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk loop)))) =
      Multiplicative.ofAdd 1 := by
  rw [mapOfEq_mk, mapOfEq_mk]
  let c : Path (1 : Circle) 1 :=
    { toFun := fun s => Circle.exp (2 * Real.pi * s)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  let γ : Path (1 : Circle) 1 :=
    { toFun := fun s => turn (c s)
      continuous_toFun := contMDiff_turn.continuous.comp c.continuous
      source' := by rw [c.source]; exact turn_eq_one (by simp; norm_num)
      target' := by rw [c.target]; exact turn_eq_one (by simp; norm_num) }
  have hn : Continuous fun p : ℝ × Circle => path p.2 p.1 := by
    unfold path weight
    fun_prop
  have hhom : c.Homotopic γ := by
    refine ⟨{
      toFun := fun p => ⟨(‖path (c p.2) p.1‖⁻¹ : ℝ) • path (c p.2) p.1,
        mem_sphere_zero_iff_norm.2 (by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.2 (path_ne_zero _ p.1.2))])⟩
      continuous_toFun := by
        have h1 : Continuous fun p : unitInterval × unitInterval => path (c p.2) p.1 :=
          hn.comp ((continuous_subtype_val.comp continuous_fst).prodMk
            (c.continuous.comp continuous_snd))
        exact ((h1.norm.inv₀ fun p => norm_ne_zero_iff.2 (path_ne_zero _ p.1.2)).smul
          h1).subtype_mk _
      map_zero_left := fun s => ?_
      map_one_left := fun s => rfl
      prop' := ?_ }⟩
    · exact Circle.ext (by simp [path, Circle.norm_coe])
    · rintro a s (rfl | rfl) <;> refine Circle.ext ?_
      · change (‖path (c 0) a‖⁻¹ : ℝ) • path (c 0) a = ↑(c 0)
        simp [path]
      · change (‖path (c 1) a‖⁻¹ : ℝ) • path (c 1) a = ↑(c 1)
        simp [path]
  calc _ = Circle.fundamentalGroupEquiv 1
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) :=
      congrArg (fun q : Path (1 : Circle) 1 => Circle.fundamentalGroupEquiv 1
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)))
        (Path.ext (funext fun s => one_mul (turn (c s))))
    _ = Circle.fundamentalGroupEquiv 1
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c)) := by
      rw [Path.Homotopic.Quotient.eq.2 hhom]
    _ = Multiplicative.ofAdd 1 :=
      (Circle.fundamentalGroupEquiv_apply_eq_iff c ⟨fun s => 2 * Real.pi * s, by fun_prop⟩
        (fun _ => rfl) 1).2 (by simp)

/-- The shear moves the class of the second circle modulo the commutator subgroup. -/
theorem exists_mapOfEq_inv_mul_notMem (h : (diffeo.toHomeomorph : C(space, space)) basePoint = basePoint) :
    ∃ y : FundamentalGroup space basePoint,
      (FundamentalGroup.mapOfEq (diffeo.toHomeomorph : C(space, space)) h y)⁻¹ * y ∉
        commutator (FundamentalGroup space basePoint) := by
  refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk loop), fun hy => ?_⟩
  have h1 := congrArg (Circle.fundamentalGroupEquiv 1) (mapOfEq_eq_one_of_mem hy)
  rw [map_mul, map_inv, map_mul, map_inv, fundamentalGroupEquiv_coord_diffeo_loop h,
    map_one (Circle.fundamentalGroupEquiv (1 : Circle)), inv_mul_eq_one] at h1
  simp only [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_cast] at h1
  have h0 := (Circle.fundamentalGroupEquiv_apply_eq_iff _ ⟨fun _ => 0, continuous_const⟩
    (fun _ => Circle.exp_zero) 1).1 h1.symm
  simp [Real.pi_ne_zero] at h0

end Surface.BoundaryShear
