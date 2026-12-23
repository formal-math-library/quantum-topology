/-
Tests of fibred tubes, systems of tubes and sections outside them.
-/
import Canon.Lemmas.FurtherTheory.FibreMultiplicity
import Canon.Lemmas.FurtherTheory.SolidTorusSign
import Canon.Lemmas.Manifold.Orientation.BoundaryFixed
import Canon.Lemmas.Manifold3.SeifertFibred.Sphere
import Canon.Lemmas.Manifold3.SeifertFibred.TubeOfFibred
import Canon.Lemmas.Manifold3.SeifertFibred.Tubes
import Canon.Lemmas.Manifold3.SeifertInvariants.NoRegularTube
import Canon.Lemmas.Manifold3.SeifertInvariants.SphereCores
import Canon.Lemmas.Manifold3.SeifertInvariants.SphereOneTwoSections
import Canon.Lemmas.Topology.TorusLoop
import Canon.Manifold3.FibredTube
import Canon.Manifold3.Models.SeifertSolidTorus

/-!
# Tests of fibred tubes

The running example is the fibration of the 3-sphere by the orbits of `θ • (u, v) = (θ u, θ² v)`:
it has one exceptional fibre, of multiplicity 2.
-/

namespace Manifold3.FibredTubeTests

open scoped Manifold Topology ContDiff ComplexConjugate
open Set Metric

noncomputable section

open SphereOneTwo (S3 D2 E4)

/-! ### The example -/

/-- The tube of type `(-1, 2)` around the exceptional fibre `u = 0`. -/
def singularTube : SphereOneTwo.fibration.FibredTube where
  toFun := SphereOneTwo.singularMap
  p := -1
  α := 2
  isClosedEmbedding := SphereOneTwo.isClosedEmbedding_singularMap
  isCoprime := isCoprime_one_left.neg_left
  α_pos := two_pos
  comap_fibres := SphereOneTwo.comap_singularMap
  mem_range_of_rel := SphereOneTwo.mem_range_singularMap_of_rel
  range_mem_nhdsSet := SphereOneTwo.range_singularMap_mem_nhdsSet

/-- The tube of type `(0, 1)` and radius `r` around the fibre of invariant `c`. -/
def regularTube (c : ℂ) (r : ℝ) (hr : 0 < r) : SphereOneTwo.fibration.FibredTube where
  toFun := SphereOneTwo.regularMap c r
  p := 0
  α := 1
  isClosedEmbedding := SphereOneTwo.isClosedEmbedding_regularMap c hr
  isCoprime := isCoprime_one_right
  α_pos := one_pos
  comap_fibres := SphereOneTwo.comap_regularMap c hr
  mem_range_of_rel := SphereOneTwo.mem_range_regularMap_of_rel c r
  range_mem_nhdsSet := SphereOneTwo.range_regularMap_mem_nhdsSet c hr

/-- The tubes around the regular fibre `v = 0` and around the exceptional fibre. -/
def tubes : Fin 2 → SphereOneTwo.fibration.FibredTube :=
  ![regularTube 0 (1 / 2) one_half_pos, singularTube]

theorem mem_remainder_iff {x : S3} : x ∈ (⋃ i, (tubes i).openPart)ᶜ ↔
    ‖SphereOneTwo.v x‖ ≤ 2 * ‖SphereOneTwo.u x‖ ∧
      ‖SphereOneTwo.u x‖ ≤ 2 * ‖SphereOneTwo.v x‖ := by
  rw [mem_compl_iff, mem_iUnion, not_exists, Fin.forall_fin_two]
  exact SphereOneTwo.mem_remainder_iff

/-- A positive tube, which is not positive for the reversed orientation. -/
theorem isPositive_singular :
    singularTube.IsPositive (Manifold.sphereOrientation 3) ∧
      ¬singularTube.IsPositive (-Manifold.sphereOrientation 3) :=
  SphereOneTwo.chart_singularMap

theorem isPositive_regular :
    (regularTube 0 (1 / 2) one_half_pos).IsPositive (Manifold.sphereOrientation 3) :=
  SphereOneTwo.chart_regularMap

/-- In the example the meridians are `Q - H` and `2 Q + H`, not `Q + H` and `2 Q - H`. -/
theorem boundaryPair_values :
    (regularTube 0 (1 / 2) one_half_pos).HasBoundaryPair SphereOneTwo.slice (-1) ∧
      singularTube.HasBoundaryPair SphereOneTwo.slice 1 := by
  refine ⟨⟨⟨fun t => (t, t), by fun_prop⟩, 1, 1, fun s t h => congrArg Prod.fst h,
    SphereOneTwo.slice_boundary_regular, ?_, ?_, ?_, ?_⟩,
    ⟨⟨fun t => (t, t⁻¹), by fun_prop⟩, 1, -1, fun s t h => congrArg Prod.fst h,
    SphereOneTwo.slice_boundary_singular, ?_, ?_, ?_, ?_⟩⟩
  · simp only [zpow_one]; exact .refl _
  iterate 3 norm_num [regularTube]
  · simp only [zpow_one, zpow_neg_one]; exact .refl _
  all_goals norm_num [singularTube]

/-! ### Fibred tubes -/

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M}

/-- The core of a fibred tube is exactly one fibre. -/
theorem core_eq_fibre (V : S.FibredTube) {x : M} (hx : x ∈ V.core) :
    V.core = {y | S.fibres x y} := by
  obtain ⟨a, (ha : (a.1 : ℂ) = 0), rfl⟩ := hx
  have h : ∀ b, S.fibres (V.toFun a) (V.toFun b) ↔ fibredSolidTorus V.p (V.α : ℤ) a b := fun b => by
    rw [← V.comap_fibres]; rfl
  ext y
  constructor
  · rintro ⟨b, (hb : (b.1 : ℂ) = 0), rfl⟩
    obtain ⟨θ, hθ⟩ := exists_zpow_eq (q := (V.α : ℤ)) (Int.natCast_ne_zero.2 V.α_pos.ne') (b.2 / a.2)
    exact (h b).2 ⟨θ, by simp [ha, hb], by rw [hθ, div_mul_cancel]⟩
  · intro hy
    obtain ⟨b, rfl⟩ := V.mem_range_of_rel _ _ hy ⟨a, rfl⟩
    obtain ⟨θ, h1, -⟩ := (h b).1 hy
    exact ⟨b, show (b.1 : ℂ) = 0 by rw [h1, ha, mul_zero], rfl⟩

/-- Reversing the orientation destroys positivity. -/
theorem isPositive_not_neg : ∃ V : SphereOneTwo.fibration.FibredTube,
    V.IsPositive (Manifold.sphereOrientation 3) ∧ ¬V.IsPositive (-Manifold.sphereOrientation 3) :=
  ⟨singularTube, isPositive_singular⟩

/-- A tube has non-empty core, inside its open part, and the boundary torus misses the open
part. -/
theorem core_subset_openPart (V : S.FibredTube) : V.centre ∈ V.core ∧ V.core ⊆ V.openPart ∧
    ∀ x, V.boundaryPoint x ∉ V.openPart := by
  refine ⟨⟨_, rfl, rfl⟩, image_mono fun x (hx : (x.1 : ℂ) = 0) => ?_, ?_⟩
  · show ‖(x.1 : ℂ)‖ < 1
    simp [hx]
  · rintro x ⟨y, (hy : ‖(y.1 : ℂ)‖ < 1), he⟩
    rw [V.isClosedEmbedding.injective he] at hy
    exact absurd hy (by simp [Circle.norm_coe])

/-- The exceptional fibre of the example is the core of the tube of type `(-1, 2)`. -/
theorem singularTube_type :
    singularTube.p = -1 ∧ singularTube.α = 2 ∧
      singularTube.core = {x : S3 | SphereOneTwo.u x = 0} :=
  ⟨rfl, rfl, Set.ext fun _ => SphereOneTwo.mem_core_singularMap⟩

/-- The example has a tube of multiplicity 2, and each tube is embedded, its core in its open
part. -/
theorem exists_exceptional_tube : ∃ V : SphereOneTwo.fibration.FibredTube, V.α = 2 :=
  ⟨singularTube, rfl⟩

theorem toFun_injective : ∀ V : SphereOneTwo.fibration.FibredTube, Function.Injective V.toFun :=
  fun V => V.isClosedEmbedding.injective

theorem core_subset_openPart_sphere :
    ∀ V : SphereOneTwo.fibration.FibredTube, V.core ⊆ V.openPart :=
  fun V => (core_subset_openPart V).2.1

theorem exists_positive_tube :
    ∃ V : SphereOneTwo.fibration.FibredTube, V.IsPositive (Manifold.sphereOrientation 3) :=
  ⟨singularTube, isPositive_singular.1⟩

/-- No tube of multiplicity one has the exceptional fibre as its core. -/
theorem α_ne_one_of_mem_core (W : SphereOneTwo.fibration.FibredTube) {x : S3}
    (hx : SphereOneTwo.u x = 0) (hW : x ∈ W.core) : W.α ≠ 1 := by
  have hpos : ∀ q : ℝ × Circle, 0 < Complex.normSq ((q.1 : ℂ) * (q.2 : ℂ)) +
      Complex.normSq ((q.2 : ℂ) ^ 2) := fun q => by
    rw [map_pow, Circle.normSq_coe]; positivity [Complex.normSq_nonneg ((q.1 : ℂ) * (q.2 : ℂ))]
  have hkpos : ∀ w : Circle, 0 < Complex.normSq 0 + Complex.normSq (w : ℂ) := by simp
  let γ : C(ℝ × Circle, S3) :=
    ⟨fun q => SphereOneTwo.point ((q.1 : ℂ) * q.2) ((q.2 : ℂ) ^ 2) (hpos q),
      SphereOneTwo.continuous_point (by fun_prop) (by fun_prop) hpos⟩
  let k : C(Circle, S3) :=
    ⟨fun w => SphereOneTwo.point 0 w (hkpos w),
      SphereOneTwo.continuous_point (by fun_prop) (by fun_prop) hkpos⟩
  have hfac : ∀ (r : ℝ) (θ η : Circle),
      SphereOneTwo.factor ((r : ℂ) * θ) ((θ : ℂ) ^ 2) =
        SphereOneTwo.factor ((r : ℂ) * η) ((η : ℂ) ^ 2) := fun r θ η => by
    simp [SphereOneTwo.factor]
  intro hα
  refine SeifertFibration.false_of_double_cover (S := SphereOneTwo.fibration) W.toFun W.p
    W.isClosedEmbedding (W.comap_fibres.trans (by rw [hα, Nat.cast_one])) W.range_mem_nhdsSet
    γ k (fun θ => ?_) (fun w => ?_) (fun r hr θ θ' h => ?_) fun r hr θ y => ?_
  · show SphereOneTwo.point (((0 : ℝ) : ℂ) * θ) ((θ : ℂ) ^ 2) (hpos (0, θ)) =
      SphereOneTwo.point 0 ((θ ^ 2 : Circle) : ℂ) (hkpos (θ ^ 2))
    congr 1; simp
  · change k w ∈ W.core
    rw [core_eq_fibre W hW]
    have hv : SphereOneTwo.v x ≠ 0 := norm_ne_zero_iff.1 (by
      rw [SphereOneTwo.norm_v_ne_zero hx]; norm_num)
    have hk : SphereOneTwo.v (k w) = (w : ℂ) := by
      simp [k, SphereOneTwo.factor]
    obtain ⟨θ, hθ⟩ := exists_zpow_eq two_ne_zero (⟨(w : ℂ) / SphereOneTwo.v x, by
      simp [Submonoid.unitSphere, SphereOneTwo.norm_v_ne_zero hx, Circle.norm_coe]⟩ : Circle)
    refine SphereOneTwo.fibres_iff.2 ⟨θ, ?_, ?_⟩
    · simp [k, hx]
    · have h2 : (θ : ℂ) ^ 2 = (w : ℂ) / SphereOneTwo.v x := by
        simpa [zpow_ofNat] using congrArg (fun c : Circle => (c : ℂ)) hθ
      rw [h2, hk, div_mul_cancel₀ _ hv]
  · have hu := congrArg SphereOneTwo.u h
    simp only [γ, ContinuousMap.coe_mk, SphereOneTwo.u_point] at hu
    rw [hfac r θ θ'] at hu
    exact Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') (mul_left_cancel₀
      (Complex.ofReal_ne_zero.2 (SphereOneTwo.factor_pos (hpos (r, θ'))).ne') hu))
  · rw [SphereOneTwo.fibres_iff]
    constructor
    · rintro ⟨η, hu, hv⟩
      simp only [γ, ContinuousMap.coe_mk, SphereOneTwo.u_point, SphereOneTwo.v_point] at hu hv
      refine ⟨η * θ, SphereOneTwo.ext ?_ ?_⟩ <;>
        simp only [γ, ContinuousMap.coe_mk, SphereOneTwo.u_point, SphereOneTwo.v_point] <;>
        rw [hfac r (η * θ) θ] <;> simp only [hu, hv, Circle.coe_mul] <;> ring
    · rintro ⟨η, rfl⟩
      refine ⟨η / θ, ?_, ?_⟩ <;>
        simp only [γ, ContinuousMap.coe_mk, SphereOneTwo.u_point, SphereOneTwo.v_point,
          hfac r η θ, Circle.coe_div] <;> field_simp [Circle.coe_ne_zero θ]

/-- The multiplicity belongs to the core fibre: two tubes whose cores meet have the same one. -/
theorem α_eq_of_mem_core (V W : S.FibredTube) {x : M} (hV : x ∈ V.core) (hW : x ∈ W.core) :
    V.α = W.α :=
  SeifertFibration.multiplicity_unique V.isClosedEmbedding W.isClosedEmbedding V.isCoprime
    W.isCoprime V.comap_fibres W.comap_fibres W.range_mem_nhdsSet
    ((core_eq_fibre V hV).trans (core_eq_fibre W hW).symm)

/-- In the example each fibre has one multiplicity. -/
theorem α_eq_of_mem_core_sphere (V W : SphereOneTwo.fibration.FibredTube) {x : S3}
    (hV : x ∈ V.core) (hW : x ∈ W.core) : V.α = W.α :=
  α_eq_of_mem_core V W hV hW

/-! ### Positive tubes

The 3-manifold may have boundary: its model `I` is arbitrary. -/

section Positive

open FurtherTheory

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M)

/-- The point `(0, 1)` at which positivity is tested does not matter: a tube is positive exactly
when its parametrisation preserves orientation at any chosen point of the open solid torus. -/
theorem isPositive_iff_hasLocalSign (V : S.FibredTube) {f : EuclideanSpace ℝ (Fin 3) → M}
    (hf : ∀ y h, f y = V.toFun (⟨(y 0 : ℂ) + (y 1 : ℂ) * Complex.I, h⟩, Circle.exp (y 2)))
    {y : EuclideanSpace ℝ (Fin 3)} (hy : ‖(y 0 : ℂ) + (y 1 : ℂ) * Complex.I‖ < 1) :
    V.IsPositive o ↔ o.HasLocalSign f y 1 :=
  have hf' : SolidTorus.IsCoordinateMap V.toFun f := hf
  (SolidTorus.exists_chart_iff_hasLocalSign hf').trans
    ⟨hf'.hasLocalSign V.isClosedEmbedding SolidTorus.norm_planePart_zero hy,
      hf'.hasLocalSign V.isClosedEmbedding hy SolidTorus.norm_planePart_zero⟩

/-- Each tube is positive for exactly one of an orientation and the reversed one. -/
theorem isPositive_neg_iff (V : S.FibredTube) : V.IsPositive (-o) ↔ ¬V.IsPositive o := by
  obtain ⟨f, hf⟩ := SolidTorus.exists_isCoordinateMap V.toFun
  rw [isPositive_iff_hasLocalSign o V hf SolidTorus.norm_planePart_zero,
    isPositive_iff_hasLocalSign (-o) V hf SolidTorus.norm_planePart_zero]
  exact hf.hasLocalSign_neg_orientation_iff V.isClosedEmbedding SolidTorus.norm_planePart_zero

/-- Conjugating the disc changes the sign of a tube, and so does running through the circle in the
other direction. -/
theorem isPositive_mirror_iff (V W : S.FibredTube)
    (hW : (∀ x y, (y.1 : ℂ) = (starRingEnd ℂ) x.1 → y.2 = x.2 → W.toFun x = V.toFun y) ∨
      ∀ x, W.toFun x = V.toFun (x.1, x.2⁻¹)) :
    W.IsPositive o ↔ ¬V.IsPositive o := by
  obtain ⟨f, hf⟩ := SolidTorus.exists_isCoordinateMap V.toFun
  obtain ⟨g, hg⟩ := SolidTorus.exists_isCoordinateMap W.toFun
  rw [isPositive_iff_hasLocalSign o V hf SolidTorus.norm_planePart_zero,
    isPositive_iff_hasLocalSign o W hg SolidTorus.norm_planePart_zero]
  exact hW.elim (hf.hasLocalSign_conj_iff V.isClosedEmbedding hg W.isClosedEmbedding)
    (hf.hasLocalSign_inv_iff V.isClosedEmbedding hg W.isClosedEmbedding)

end Positive

/-- A manifold with boundary: the solid torus is a fibred tube in itself, of any type, and it is
positive for one of its two orientations and not for the other. -/
theorem exists_isPositive_solidTorus {p : ℤ} {α : ℕ} (h : IsCoprime p (α : ℤ)) (hα : 0 < α) :
    ∃ (S : SeifertFibration (D2 × Circle)) (V : S.FibredTube)
      (_ : ChartedSpace (EuclideanHalfSpace 3) (D2 × Circle))
      (_ : IsManifold (𝓡∂ 3) 1 (D2 × Circle)) (o : Manifold.Orientation (𝓡∂ 3) (D2 × Circle)),
      V.toFun = id ∧ V.p = p ∧ V.α = α ∧ V.IsPositive o ∧ ¬V.IsPositive (-o) := by
  obtain ⟨-, -, cs, im, ⟨o⟩⟩ := isOrientableManifold_solidTorus
  let S : SeifertFibration (D2 × Circle) :=
    .ofLocalModels isOrientableManifold_solidTorus (fibredSolidTorus p α) fun _ =>
      ⟨univ, p, α, Homeomorph.Set.univ _, Filter.univ_mem, fun _ _ _ _ => mem_univ _, h,
        Int.natCast_ne_zero.2 hα.ne', fun _ _ => Iff.rfl⟩
  let V : S.FibredTube :=
    { toFun := id
      p := p
      α := α
      isClosedEmbedding := .id
      isCoprime := h
      α_pos := hα
      comap_fibres := rfl
      mem_range_of_rel := fun _ y _ _ => ⟨y, rfl⟩
      range_mem_nhdsSet := by simp }
  by_cases hV : V.IsPositive o
  · exact ⟨S, V, cs, im, o, rfl, rfl, rfl, hV, fun h => (isPositive_neg_iff o V).1 h hV⟩
  · have hV' := (isPositive_neg_iff o V).2 hV
    exact ⟨S, V, cs, im, -o, rfl, rfl, rfl, hV', fun h => (isPositive_neg_iff (-o) V).1 h hV'⟩

/-- A tube with the parametrisation `(z, w) ↦ (z / 2, w)`, scaled to the unit sphere, around the
exceptional fibre of the example is positive: the disc is oriented counterclockwise. -/
theorem isPositive_of_toFun_eq (V : SphereOneTwo.fibration.FibredTube)
    (hV : V.toFun = SphereOneTwo.singularMap) : V.IsPositive (Manifold.sphereOrientation 3) := by
  obtain ⟨T, p, α, _, _, _, _, _, _⟩ := V
  subst hV
  exact SphereOneTwo.chart_singularMap.1

/-! ### Boundary pairs -/

/-- A point of the boundary torus has one pair of coordinates. -/
theorem boundaryPoint_injective (V : S.FibredTube) : Function.Injective V.boundaryPoint :=
  fun x y hxy => by
    have h := V.isClosedEmbedding.injective hxy
    exact Prod.ext (Circle.ext (congrArg (fun q => (q.1 : ℂ)) h)) (congrArg (fun q => q.2) h)

/-- Two points of the boundary torus lie on one fibre when an element of the circle carries the one
to the other. -/
theorem fibres_boundaryPoint_iff (V : S.FibredTube) (x y : Circle × Circle) :
    S.fibres (V.boundaryPoint x) (V.boundaryPoint y) ↔
      ∃ θ : Circle, θ ^ V.p * x.1 = y.1 ∧ θ ^ (V.α : ℤ) * x.2 = y.2 := by
  have h : ∀ a b, S.fibres (V.toFun a) (V.toFun b) ↔ fibredSolidTorus V.p (V.α : ℤ) a b :=
    fun a b => by rw [← V.comap_fibres]; rfl
  refine (h _ _).trans (exists_congr fun θ => and_congr ?_ eq_comm)
  rw [eq_comm, ← Circle.coe_mul]
  exact Circle.coe_inj

/-- The meridian is `α Q + β H` for a curve `Q` of classes `(a, -β)` with `α a + β p = 1`. -/
theorem hasBoundaryPair_iff_exists_curve {V : S.FibredTube} {σ : Set M} {β : ℤ} :
    V.HasBoundaryPair σ β ↔ ∃ (c : C(Circle, Circle × Circle)) (a : ℤ), Function.Injective c ∧
      range (fun t => V.boundaryPoint (c t)) = σ ∩ range V.boundaryPoint ∧
      c.Homotopic ⟨fun t => (t ^ a, t ^ (-β)), by fun_prop⟩ ∧ V.α * a + β * V.p = 1 := by
  constructor
  · rintro ⟨c, a, d, hc, hσ, hh, -, h, hd⟩
    obtain rfl : d = -β := mul_left_cancel₀ (Int.natCast_ne_zero.2 V.α_pos.ne') (by linarith)
    exact ⟨c, a, hc, hσ, hh, h⟩
  · rintro ⟨c, a, hc, hσ, hh, h⟩
    exact ⟨c, a, -β, hc, hσ, hh, by linarith, h, by ring⟩

/-- The section determines `β`. -/
theorem hasBoundaryPair_unique {V : S.FibredTube} {σ : Set M} {β β' : ℤ}
    (h : V.HasBoundaryPair σ β) (h' : V.HasBoundaryPair σ β') : β = β' := by
  obtain ⟨c, a, hc, hr, hh, e⟩ := hasBoundaryPair_iff_exists_curve.1 h
  obtain ⟨c', a', hc', hr', hh', e'⟩ := hasBoundaryPair_iff_exists_curve.1 h'
  have hrange : range c' = range c := by
    apply (boundaryPoint_injective V).image_injective
    rw [← range_comp, ← range_comp]
    exact hr'.trans hr.symm
  let e := Equiv.ofInjective c hc
  have hcont : Continuous fun t => (⟨c' t, hrange ▸ mem_range_self t⟩ : range c) := by fun_prop
  let ec : Circle ≃ₜ range c :=
    Continuous.homeoOfEquivCompactToT2 (f := e) (c.continuous.subtype_mk mem_range_self)
  have hbij : Function.Bijective fun t => ec.symm ⟨c' t, hrange ▸ mem_range_self t⟩ := by
    refine ⟨fun x y hxy => hc' (congrArg Subtype.val (ec.symm.injective hxy)), fun w => ?_⟩
    obtain ⟨t, ht⟩ : ((ec w : range c) : Circle × Circle) ∈ range c' := by
      rw [hrange]; exact (ec w).2
    exact ⟨t, ec.injective (by rw [ec.apply_symm_apply]; exact Subtype.ext ht)⟩
  let r : Circle ≃ₜ Circle := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ hbij) (ec.symm.continuous.comp hcont)
  have hcc : c' = c.comp (r : C(Circle, Circle)) := ContinuousMap.ext fun t => by
    have : ec (r t) = ⟨c' t, hrange ▸ mem_range_self t⟩ := ec.apply_symm_apply _
    exact (congrArg Subtype.val this).symm
  have hclass : ∀ {a d : ℤ} {f : C(Circle, Circle × Circle)},
      f.Homotopic ⟨fun t => (t ^ a, t ^ d), by fun_prop⟩ → Torus.loopClass f = ![a, d] := by
    intro a d f hf
    rw [Torus.loopClass_eq_of_homotopic hf, Torus.loopClass]
    exact congrArg₂ (fun x y => ![x, y]) (Circle.degree_zpow a) (Circle.degree_zpow d)
  have hcls := Torus.loopClass_comp_homeomorph c r
  rw [← hcc, hclass hh, hclass hh'] at hcls
  rcases hcls with hcls | hcls
  · exact (neg_injective (congrFun hcls 1)).symm
  · obtain rfl : a' = -a := by simpa using congrFun hcls 0
    obtain rfl : β = -β' := by simpa using (congrFun hcls 1).symm
    linarith

/-- The pairs of a tube are coprime, and `β` is inverse to `p` modulo `α`: the fibre through a point
`z` of the disc comes back to the disc at `exp (2 π i p / α) z`.  Every such `β` occurs. -/
theorem exists_hasBoundaryPair_iff (V : S.FibredTube) (β : ℤ) :
    (∃ σ, V.HasBoundaryPair σ β) ↔ β * V.p ≡ 1 [ZMOD (V.α : ℤ)] := by
  constructor
  · rintro ⟨σ, h⟩
    obtain ⟨c, a, -, -, -, h⟩ := hasBoundaryPair_iff_exists_curve.1 h
    exact Int.modEq_iff_dvd.2 ⟨a, by linarith⟩
  · intro h
    obtain ⟨a, ha⟩ := Int.modEq_iff_dvd.1 h
    let c : C(Circle, Circle × Circle) := ⟨fun t => (t ^ a, t ^ (-β)), by fun_prop⟩
    refine ⟨range fun t => V.boundaryPoint (c t), hasBoundaryPair_iff_exists_curve.2
      ⟨c, a, fun s t hst => ?_, ?_, .refl c, by linarith⟩⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hst
      have h3 : ∀ t : Circle, t = (t ^ a) ^ (V.α : ℤ) * (t ^ (-β)) ^ (-V.p) := fun t => by
        rw [← zpow_mul, ← zpow_mul, ← zpow_add, show a * (V.α : ℤ) + -β * -V.p = 1 by linarith,
          zpow_one]
      rw [h3 s, h3 t]
      exact congrArg₂ (fun x y => x ^ (V.α : ℤ) * y ^ (-V.p)) h1 h2
    · exact (inter_eq_left.2 (range_subset_iff.2 fun t => mem_range_self _)).symm

/-- Each tube has a pair, for some section. -/
theorem exists_hasBoundaryPair (V : SphereOneTwo.fibration.FibredTube) :
    ∃ σ β, V.HasBoundaryPair σ β := by
  obtain ⟨β, a, h⟩ := V.isCoprime
  obtain ⟨σ, hσ⟩ := (exists_hasBoundaryPair_iff V β).2 (Int.modEq_iff_dvd.2 ⟨a, by linarith⟩)
  exact ⟨σ, β, hσ⟩

/-- The multiplicity and `β` are coprime. -/
theorem hasBoundaryPair_isCoprime {V : S.FibredTube} {σ : Set M} {β : ℤ}
    (h : V.HasBoundaryPair σ β) : IsCoprime (V.α : ℤ) β := by
  obtain ⟨c, a, -, -, -, h⟩ := hasBoundaryPair_iff_exists_curve.1 h
  exact ⟨a, V.p, by linarith⟩

/-- Another section changes `β` by a multiple of `α`. -/
theorem hasBoundaryPair_modEq {V : S.FibredTube} {σ σ' : Set M} {β β' : ℤ}
    (h : V.HasBoundaryPair σ β) (h' : V.HasBoundaryPair σ' β') :
    β ≡ β' [ZMOD (V.α : ℤ)] :=
  have h1 := (exists_hasBoundaryPair_iff V β).1 ⟨σ, h⟩
  have h2 := (exists_hasBoundaryPair_iff V β').1 ⟨σ', h'⟩
  calc β = β * 1 := (mul_one β).symm
    _ ≡ β * (β' * V.p) [ZMOD (V.α : ℤ)] := h2.symm.mul_left β
    _ = β' * (β * V.p) := by ring
    _ ≡ β' * 1 [ZMOD (V.α : ℤ)] := h1.mul_left β'
    _ = β' := mul_one β'

/-- Self-maps of the circle are homotopic to the power of their degree. -/
theorem homotopic_zpow_degree (f : C(Circle, Circle)) :
    f.Homotopic ⟨fun t => t ^ Circle.degree f, by fun_prop⟩ := by
  let q : C(Circle, Circle) :=
    ⟨fun t => f t ^ (-1 : ℤ) * (t ^ (1 : ℤ)) ^ Circle.degree f, by fun_prop⟩
  have hq : Circle.degree q = 0 := by
    have h := Circle.degree_zpow_mul_zpow f (ContinuousMap.id Circle) (-1) (Circle.degree f)
    rw [Circle.degree_id] at h
    rw [← sub_self (Circle.degree f)]
    refine (congrArg Circle.degree (ContinuousMap.ext fun t => ?_)).trans (h.trans (by ring))
    simp [q]
  obtain ⟨φ, hφ⟩ := Circle.exists_eq_exp_comp_of_degree_eq_zero hq
  refine ⟨{ toFun := fun x => f x.2 * Circle.exp ((x.1 : ℝ) * φ x.2)
            continuous_toFun := by fun_prop
            map_zero_left := fun t => by simp
            map_one_left := fun t => ?_ }⟩
  simp only [Icc.coe_one, one_mul, ← hφ t]
  simp [q]

/-- Around a regular fibre the circle bundle is the product `D² × S¹`.  A section over the boundary
of the disc is the graph of a function `f` to the circle there, and `β` is minus the number of turns
of `f`, the obstruction to extending the section over the disc. -/
theorem hasBoundaryPair_graph (V : S.FibredTube) (hp : V.p = 0) (hα : V.α = 1)
    (f : C(Circle, Circle)) :
    V.HasBoundaryPair (range fun t => V.boundaryPoint (t, f t)) (-Circle.degree f) := by
  refine hasBoundaryPair_iff_exists_curve.2 ⟨⟨fun t => (t, f t), by fun_prop⟩, 1,
    fun s t h => congrArg Prod.fst h,
    (inter_eq_left.2 (range_subset_iff.2 fun t => mem_range_self _)).symm, ?_, by simp [hp, hα]⟩
  obtain ⟨F⟩ := homotopic_zpow_degree f
  exact ⟨{ toFun := fun x => (x.2, F x)
           continuous_toFun := by fun_prop
           map_zero_left := fun t => by simp
           map_one_left := fun t => by simp }⟩

/-- The fibre on the boundary torus through the point `(1, 1)` determines the type of a tube up to
a common sign. -/
theorem eq_or_eq_neg_of_zpow {p q a b : ℤ} (hpq : IsCoprime p q) (hab : IsCoprime a b)
    (h : ∀ θ : Circle, ∃ η : Circle, η ^ p = θ ^ a ∧ η ^ q = θ ^ b) :
    (a = p ∧ b = q) ∨ (a = -p ∧ b = -q) := by
  have h0 : a * q - b * p = 0 := by
    have h1 : ∀ θ : Circle, θ ^ (a * q - b * p) = 1 := fun θ => by
      obtain ⟨η, h1, h2⟩ := h θ
      rw [zpow_sub, zpow_mul, zpow_mul, ← h1, ← h2, ← zpow_mul, ← zpow_mul,
        mul_comm q p, mul_inv_cancel]
    have := Circle.degree_zpow (a * q - b * p)
    rw [← this, show (⟨fun z : Circle => z ^ (a * q - b * p), continuous_zpow _⟩ :
      C(Circle, Circle)) = .const _ 1 from ContinuousMap.ext h1, Circle.degree_const]
  have hpa : p ∣ a := hpq.dvd_of_dvd_mul_right (Dvd.intro b (by linarith))
  obtain ⟨k, rfl⟩ := hpa
  rcases eq_or_ne p 0 with rfl | hp
  · rw [isCoprime_zero_left, Int.isUnit_iff] at hpq
    rw [zero_mul, isCoprime_zero_left, Int.isUnit_iff] at hab
    rcases hpq with rfl | rfl <;> rcases hab with rfl | rfl <;> simp
  · have hb : b = k * q := mul_left_cancel₀ hp (by linarith)
    subst hb
    have hk : IsUnit k := hab.isUnit_of_dvd' (Dvd.intro_left p rfl) (Dvd.intro q rfl)
    rcases Int.isUnit_iff.1 hk with rfl | rfl <;> simp

/-- A change of the parametrisation of a tube that keeps its orientation keeps `β`, and one that
reverses the orientation changes the sign of `β`.  Up to isotopy the self-homeomorphisms of the
solid torus are `(z, w) ↦ (z ^ ε w ^ k, w ^ δ)` on the boundary, with `ε` and `δ` equal to `± 1`. -/
theorem hasBoundaryPair_reparametrise {V W : S.FibredTube} (ε δ : ℤˣ) (k : ℤ)
    (hW : ∀ x, W.boundaryPoint x = V.boundaryPoint (x.1 ^ (ε : ℤ) * x.2 ^ k, x.2 ^ (δ : ℤ)))
    (σ : Set M) (β : ℤ) : W.HasBoundaryPair σ β ↔ V.HasBoundaryPair σ (ε * δ * β) := by
  have hε := Int.units_coe_mul_self ε
  have hδ := Int.units_coe_mul_self δ
  suffices H : ∀ {V W : S.FibredTube} {k β : ℤ},
      (∀ x, W.boundaryPoint x = V.boundaryPoint (x.1 ^ (ε : ℤ) * x.2 ^ k, x.2 ^ (δ : ℤ))) →
      W.HasBoundaryPair σ β → V.HasBoundaryPair σ (ε * δ * β) by
    refine ⟨H hW, fun h => ?_⟩
    have h1 := H (V := W) (W := V) (k := -(ε * δ * k)) (fun x => ?_) h
    · rwa [show (ε * δ * (ε * δ * β) : ℤ) = β by linear_combination δ * δ * β * hε + β * hδ] at h1
    · rw [hW]
      refine congrArg V.boundaryPoint (Prod.ext ?_ ?_)
      · simp only [mul_zpow, ← zpow_mul, hε, zpow_one]
        rw [mul_assoc, ← zpow_add, show -(ε * δ * k : ℤ) * ε + δ * k = 0 by
          linear_combination -(δ * k) * hε, zpow_zero, mul_one]
      · simp only [← zpow_mul, hδ, zpow_one]
  clear hW V W
  intro V W k β hW h
  -- the types of the two tubes
  have hαV : (0 : ℤ) < V.α := Int.natCast_pos.2 V.α_pos
  have hαW : (0 : ℤ) < W.α := Int.natCast_pos.2 W.α_pos
  obtain ⟨hp, hα⟩ : W.p * ε + W.α * k = δ * V.p ∧ (W.α : ℤ) = V.α := by
    have h1 := eq_or_eq_neg_of_zpow (a := W.p * ε + W.α * k) (b := W.α * δ) V.isCoprime ?_
      fun θ => ?_
    · rcases Int.units_eq_one_or δ with rfl | rfl <;> rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp only [Units.val_one, Units.val_neg] at h1 h2 ⊢ <;> constructor <;> linarith
    · obtain ⟨x, y, hxy⟩ := W.isCoprime
      exact ⟨ε * x, δ * (y - ε * x * k), by
        linear_combination x * W.p * hε + (y - ε * x * k) * W.α * hδ + hxy⟩
    · have h2 := (fibres_boundaryPoint_iff W 1 (θ ^ W.p, θ ^ (W.α : ℤ))).2
        ⟨θ, mul_one _, mul_one _⟩
      rw [hW, hW] at h2
      obtain ⟨η, h3, h4⟩ := (fibres_boundaryPoint_iff V _ _).1 h2
      exact ⟨η, by simpa [zpow_add, zpow_mul] using h3, by simpa [zpow_mul] using h4⟩
  -- the curve in the coordinates of the other tube
  obtain ⟨c, a, hc, hσ, hh, he⟩ := hasBoundaryPair_iff_exists_curve.1 h
  let A : C(Circle × Circle, Circle × Circle) :=
    ⟨fun x => (x.1 ^ (ε : ℤ) * x.2 ^ k, x.2 ^ (δ : ℤ)), by fun_prop⟩
  let e : C(Circle, Circle) := ⟨fun t => t ^ (ε : ℤ), by fun_prop⟩
  have hee : ∀ t, e (e t) = t := fun t => by
    change (t ^ (ε : ℤ)) ^ (ε : ℤ) = t
    rw [← zpow_mul, hε, zpow_one]
  have hA : Function.Injective A := fun x y hxy => by
    refine boundaryPoint_injective W ?_
    rw [hW, hW]
    exact congrArg V.boundaryPoint hxy
  have hrange : range W.boundaryPoint = range V.boundaryPoint := by
    refine Subset.antisymm (range_subset_iff.2 fun x => ⟨_, (hW x).symm⟩)
      (range_subset_iff.2 fun y =>
        ⟨((y.1 * (y.2 ^ (δ : ℤ)) ^ (-k)) ^ (ε : ℤ), y.2 ^ (δ : ℤ)), ?_⟩)
    rw [hW]
    refine congrArg V.boundaryPoint (Prod.ext ?_ ?_)
    · simp only [← zpow_mul, hε, zpow_one, inv_mul_cancel_right, zpow_neg]
    · simp only [← zpow_mul, hδ, zpow_one]
  refine hasBoundaryPair_iff_exists_curve.2 ⟨A.comp (c.comp e), a - ε * k * β, fun s t hst => ?_,
    ?_, ?_, ?_⟩
  · rw [← hee s, hc (hA hst), hee]
  · rw [← hrange, ← hσ]
    refine (congrArg range (funext fun t => (hW (c (e t))).symm)).trans ?_
    exact (show Function.Surjective e from fun t => ⟨e t, hee t⟩).range_comp fun t =>
      W.boundaryPoint (c t)
  · have h1 : A.comp (ContinuousMap.comp ⟨fun t : Circle => (t ^ a, t ^ (-β)), by fun_prop⟩ e) =
        ⟨fun t => (t ^ (a - ε * k * β), t ^ (-(ε * δ * β))), by fun_prop⟩ := by
      refine ContinuousMap.ext fun t => Prod.ext ?_ ?_
      · change ((t ^ (ε : ℤ)) ^ a) ^ (ε : ℤ) * ((t ^ (ε : ℤ)) ^ (-β)) ^ k = t ^ (a - ε * k * β)
        rw [← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_add]
        exact congrArg (t ^ ·) (by linear_combination a * hε)
      · change ((t ^ (ε : ℤ)) ^ (-β)) ^ (δ : ℤ) = t ^ (-(ε * δ * β))
        rw [← zpow_mul, ← zpow_mul]
        exact congrArg (t ^ ·) (by ring)
    exact h1 ▸ (ContinuousMap.Homotopic.refl A).comp (hh.comp (ContinuousMap.Homotopic.refl e))
  · rw [hα] at he hp
    linear_combination he - ε * β * hp + W.p * β * hε

/-- The value for the torus oriented as the boundary of the outside is not taken. -/
theorem not_hasBoundaryPair_neg (V : SphereOneTwo.fibration.FibredTube)
    (hT : V.toFun = SphereOneTwo.singularMap) (hp : V.p = -1) (hα : V.α = 2) :
    ¬V.HasBoundaryPair SphereOneTwo.slice (-1) := by
  intro h
  obtain ⟨T, p, α, _, _, _, _, _, _⟩ := V
  subst hT hp hα
  exact absurd (hasBoundaryPair_unique h boundaryPair_values.2) (by norm_num)

theorem not_hasBoundaryPair_empty (V : S.FibredTube) (β : ℤ) : ¬V.HasBoundaryPair ∅ β := by
  rintro ⟨c, a, d, -, hr, -⟩
  rw [empty_inter, range_eq_empty_iff] at hr
  exact hr.elim (1 : Circle)

/-- A section meets the boundary torus in one closed curve: the union of a meridian and of a curve
along the circle is none. -/
theorem not_hasBoundaryPair_wedge (V : SphereOneTwo.fibration.FibredTube) (β : ℤ) :
    ¬V.HasBoundaryPair (V.boundaryPoint '' {x | x.1 = 1 ∨ x.2 = 1}) β := by
  rintro ⟨c, -, -, hc, hσ, -⟩
  have hr : range c = {x : Circle × Circle | x.1 = 1 ∨ x.2 = 1} :=
    (boundaryPoint_injective V).image_injective <|
      (range_comp V.boundaryPoint c).symm.trans
        (hσ.trans (inter_eq_left.2 (image_subset_range _ _)))
  -- the circle stays connected without the point that goes to the common point
  obtain ⟨t₀, ht₀⟩ : (1, 1) ∈ range c := hr ▸ Or.inl rfl
  have hconn : IsPreconnected ({t₀}ᶜ : Set Circle) :=
    (Circle.isPathConnected_compl_singleton t₀).isConnected.isPreconnected
  have hne : ∀ x : Circle × Circle, x ≠ (1, 1) → (x.1 = 1 ∨ x.2 = 1) →
      ∃ t ∈ ({t₀}ᶜ : Set Circle), c t = x := fun x hx h => by
    obtain ⟨t, rfl⟩ : x ∈ range c := hr ▸ h
    exact ⟨t, fun h => hx (h ▸ ht₀), rfl⟩
  have hm : (-1 : Circle) ≠ 1 := fun h => by
    have := congrArg (fun z : Circle => (z : ℂ)) h
    norm_num at this
  obtain ⟨t, ht, h1, h2⟩ := hconn {t | (c t).1 ≠ 1} {t | (c t).2 ≠ 1}
    (isOpen_ne.preimage (by fun_prop)) (isOpen_ne.preimage (by fun_prop))
    (fun t ht => by
      by_contra h
      simp only [mem_union, mem_ofPred_eq, not_or, not_not] at h
      exact ht (hc ((Prod.ext h.1 h.2).trans ht₀.symm)))
    (by
      obtain ⟨t, ht, h⟩ := hne (-1, 1) (fun h => hm (congrArg Prod.fst h)) (Or.inr rfl)
      exact ⟨t, ht, by simp [h, hm]⟩)
    (by
      obtain ⟨t, ht, h⟩ := hne (1, -1) (fun h => hm (congrArg Prod.snd h)) (Or.inl rfl)
      exact ⟨t, ht, by simp [h, hm]⟩)
  have h3 : c t ∈ {x : Circle × Circle | x.1 = 1 ∨ x.2 = 1} := hr ▸ mem_range_self t
  exact h3.elim h1 h2

/-! ### Systems of tubes and sections -/

/-- A system omitting the exceptional fibre does not serve. -/
theorem not_isTubeSystem_one (V : Fin 1 → SphereOneTwo.fibration.FibredTube) :
    ¬SphereOneTwo.fibration.IsTubeSystem V := by
  rintro ⟨-, -, -, h⟩
  exact (h singularTube le_rfl).choose.elim0

/-- The tube numbered `0` is regular. -/
theorem not_isTubeSystem_singular :
    ¬SphereOneTwo.fibration.IsTubeSystem ![singularTube] :=
  fun h => absurd h.2.1 (show (2 : ℕ) ≠ 1 by norm_num)

/-- The numbered tubes after the first are exceptional: an extra regular fibre is not numbered. -/
theorem not_isTubeSystem_extra (V : Fin 3 → SphereOneTwo.fibration.FibredTube) (h : (V 2).α = 1) :
    ¬SphereOneTwo.fibration.IsTubeSystem V := fun hV => by
  have := hV.2.2.1 1
  rw [show (V (Fin.succ (1 : Fin 2))).α = 1 from h] at this
  exact absurd this (by norm_num)

/-- A regular tube and one around the exceptional fibre, disjoint, form a system. -/
theorem isTubeSystem_of_two (V : Fin 2 → SphereOneTwo.fibration.FibredTube)
    (hd : Disjoint (range (V 0).toFun) (range (V 1).toFun)) (h0 : (V 0).α = 1) (h1 : (V 1).α = 2)
    (hc : (V 1).core = {x : S3 | SphereOneTwo.u x = 0}) :
    SphereOneTwo.fibration.IsTubeSystem V := by
  refine ⟨fun i j hij => ?_, h0, fun i => ?_, fun W hW => ⟨0, ?_⟩⟩
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hd
    · exact hd.symm
    · exact absurd rfl hij
  · fin_cases i
    exact h1.ge
  · obtain h | ⟨-, h⟩ := FurtherNotions.multiplicity_sphereOneTwo W.isClosedEmbedding W.isCoprime
      W.α_pos W.comap_fibres W.mem_range_of_rel W.range_mem_nhdsSet
    · omega
    · exact h.trans hc.symm

/-- The two tubes serve to compute invariants, and the slice is a section outside them. -/
theorem tubes_isTubeSystem :
    SphereOneTwo.fibration.IsTubeSystem tubes ∧
      SphereOneTwo.fibration.IsSectionOff tubes SphereOneTwo.slice :=
  ⟨isTubeSystem_of_two tubes SphereOneTwo.disjoint_ranges rfl rfl singularTube_type.2.2,
    SphereOneTwo.slice_isSection.1, fun _ hx => mem_remainder_iff.2 hx.1,
    fun x hx => SphereOneTwo.slice_isSection.2 x (mem_remainder_iff.1 hx)⟩

/-- Two systems of one fibration have equally many tubes and the same multiplicities: those of the
exceptional fibres. -/
theorem multiplicities_unique {r r' : ℕ} {V : Fin (r + 1) → S.FibredTube}
    {V' : Fin (r' + 1) → S.FibredTube} (hV : S.IsTubeSystem V) (hV' : S.IsTubeSystem V') :
    ∃ e : Fin r ≃ Fin r', ∀ i, (V i.succ).core = (V' (e i).succ).core ∧
      (V i.succ).α = (V' (e i).succ).α := by
  have hinj : ∀ {r : ℕ} {V : Fin (r + 1) → S.FibredTube}, S.IsTubeSystem V → ∀ {i j : Fin r},
      (V i.succ).core = (V j.succ).core → i = j := fun {r V} hV i j h => by
    by_contra hij
    have hi := (core_subset_openPart (V i.succ)).1
    refine disjoint_left.1 (hV.1 fun h => hij (Fin.succ_injective _ h))
      (image_subset_range _ _ hi) (image_subset_range _ _ (h ▸ hi))
  choose f hf using fun i => hV'.2.2.2 (V i.succ) (hV.2.2.1 i)
  choose g hg using fun i => hV.2.2.2 (V' i.succ) (hV'.2.2.1 i)
  refine ⟨⟨f, g, fun i => hinj hV ((hg _).symm.trans (hf i).symm),
    fun i => hinj hV' ((hf _).symm.trans (hg i).symm)⟩, fun i => ⟨hf i, ?_⟩⟩
  have hi := (core_subset_openPart (V i.succ)).1
  exact α_eq_of_mem_core _ _ hi (hf i ▸ hi)

/-- The closed round part of radius one of an open tube is a fibred solid torus. -/
theorem exists_tube_of_isTube {p : ℤ} {q : ℕ} {φ : ℂ × Circle → M} (h : S.IsTube p q φ) :
    ∃ W : S.FibredTube, φ (0, 1) ∈ W.core ∧ W.α = q := by
  have := S.isOrientableManifold.1
  let T : D2 × Circle → M := fun x => φ (x.1, x.2)
  have hT : Continuous T := h.isOpenEmbedding.continuous.comp (by fun_prop)
  refine ⟨⟨T, p, q, hT.isClosedEmbedding fun x y hxy => ?_, h.isCoprime,
    Nat.pos_of_ne_zero h.ne_zero, Setoid.ext fun x y => ?_, ?_, ?_⟩,
    ⟨(⟨0, by simp⟩, 1), rfl, rfl⟩, rfl⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj (h.isOpenEmbedding.injective hxy)
    exact Prod.ext (Subtype.ext h1) h2
  · refine (h.rel_iff _ _).trans (exists_congr fun θ => ?_)
    rw [h.isOpenEmbedding.injective.eq_iff, Prod.ext_iff]
    simp [tubeAct]
  · rintro _ y hy ⟨x, rfl⟩
    obtain ⟨θ, rfl⟩ := (h.rel_iff _ _).1 hy
    exact ⟨(⟨(θ ^ p : Circle) * x.1, by
      rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
      exact mem_closedBall_zero_iff.1 x.1.2⟩, θ ^ (q : ℤ) * x.2), by simp [T, tubeAct]⟩
  · refine Filter.mem_of_superset ((h.isOpenEmbedding.isOpenMap _
      (isOpen_ball.prod isOpen_univ)).mem_nhdsSet.2 ?_) (image_subset_iff.2 fun a ha =>
        ⟨(⟨a.1, ball_subset_closedBall ha.1⟩, a.2), rfl⟩)
    rintro _ ⟨x, hx, rfl⟩
    exact mem_image_of_mem φ ⟨(show (x.1 : ℂ) = 0 from hx) ▸ mem_ball_self one_pos, trivial⟩

/-- In a 3-manifold without boundary every fibre is the core of a tube. -/
theorem exists_tube_core_eq [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (x : M) :
    ∃ W : S.FibredTube, W.core = {y | S.fibres x y} :=
  let ⟨_, _, _, hφ, _, hx⟩ := S.exists_isTube
    TopManifold.boundary_eq_empty_of_chartedSpace x Filter.univ_mem
  let ⟨W, hW, _⟩ := exists_tube_of_isTube hφ
  ⟨W, core_eq_fibre W (hx ▸ hW)⟩

/-- In a 3-manifold without boundary the last condition says that every other fibre is regular: it
is the core of a tube of multiplicity 1. -/
theorem isTubeSystem_iff_regular [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {r : ℕ}
    {V : Fin (r + 1) → S.FibredTube} : S.IsTubeSystem V ↔
      Pairwise (fun i j => Disjoint (range (V i).toFun) (range (V j).toFun)) ∧
        (V 0).α = 1 ∧ (∀ i : Fin r, 2 ≤ (V i.succ).α) ∧
        ∀ x : M, (∀ i : Fin r, x ∉ (V i.succ).core) → ∃ W : S.FibredTube, x ∈ W.core ∧ W.α = 1 := by
  refine and_congr_right' (and_congr_right' (and_congr_right' ⟨fun h x hx => ?_, fun h W hW => ?_⟩))
  · obtain ⟨p, q, φ, hφ, -, rfl⟩ := S.exists_isTube
      TopManifold.boundary_eq_empty_of_chartedSpace x Filter.univ_mem
    obtain ⟨W, hxW, rfl⟩ := exists_tube_of_isTube hφ
    refine ⟨W, hxW, by_contra fun hW => ?_⟩
    obtain ⟨i, hi⟩ := h W (by have := W.α_pos; omega)
    exact hx i (hi ▸ hxW)
  · by_contra hi
    push Not at hi
    have hc := (core_subset_openPart W).1
    obtain ⟨W', hW', h1⟩ := h W.centre fun i hx =>
      hi i ((core_eq_fibre W hc).trans (core_eq_fibre _ hx).symm)
    have := α_eq_of_mem_core W W' hc hW'
    omega

/-- If near a fibre some map to the circle takes every value once on each fibre, then the fibre is
not exceptional.  The 3-manifold may have boundary. -/
theorem α_eq_one_of_existsUnique (W : S.FibredTube) {U : Set M} (hU : U ∈ 𝓝ˢ W.core)
    {g : M → Circle} (hg : ContinuousOn g U) (h : ∀ x ∈ U, ∀ w, ∃! y, S.fibres x y ∧ g y = w) :
    W.α = 1 := by
  have hW : ∀ a b, S.fibres (W.toFun a) (W.toFun b) ↔ fibredSolidTorus W.p (W.α : ℤ) a b :=
    fun a b => by rw [← W.comap_fibres]; rfl
  -- the fibres over a radius of the disc, the core counted `α` times
  let F : unitInterval × Circle → D2 × Circle := fun x =>
    (⟨((x.1 : ℝ) : ℂ) * (x.2 ^ W.p : Circle), by
      rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg x.1.2.1]
      exact x.1.2.2⟩, x.2 ^ (W.α : ℤ))
  have hF : Continuous F := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _)
      ((continuous_zpow (W.α : ℤ)).comp continuous_snd)
    exact (by fun_prop : Continuous fun x : unitInterval × Circle => ((x.1 : ℝ) : ℂ)).mul
      (continuous_subtype_val.comp ((continuous_zpow (G := Circle) W.p).comp continuous_snd))
  have hWF : Continuous fun x => W.toFun (F x) := W.isClosedEmbedding.continuous.comp hF
  have hF0 : ∀ θ, F (0, θ) = (⟨0, by simp⟩, θ ^ (W.α : ℤ)) := fun θ =>
    Prod.ext (Subtype.ext (by simp [F])) rfl
  obtain ⟨ε, hε, hεU⟩ := Metric.eventually_nhds_iff.mp
    (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : unitInterval))
      (P := fun r θ => W.toFun (F (r, θ)) ∈ U) fun θ _ => hWF.continuousAt.preimage_mem_nhds
        (mem_nhdsSet_iff_forall.1 hU _ (hF0 θ ▸ ⟨_, rfl, rfl⟩)))
  let δ : unitInterval := ⟨min (ε / 2) 1, by positivity, min_le_right _ _⟩
  have hδ : 0 < (δ : ℝ) := lt_min (half_pos hε) one_pos
  have hU' : ∀ x : unitInterval × Circle, W.toFun (F (x.1 * δ, x.2)) ∈ U := fun x => hεU (by
    have h1 : (δ : ℝ) ≤ ε / 2 := min_le_left _ _
    rw [Subtype.dist_eq, Real.dist_eq]
    simp only [Icc.coe_mul, Icc.coe_zero, sub_zero]
    rw [abs_of_nonneg (mul_nonneg x.1.2.1 hδ.le)]
    nlinarith [x.1.2.1, x.1.2.2]) x.2 (mem_univ _)
  let H : C(unitInterval × Circle, Circle) := ⟨fun x => g (W.toFun (F (x.1 * δ, x.2))),
    hg.comp_continuous (hWF.comp (by fun_prop)) hU'⟩
  let h0 : C(Circle, Circle) := H.comp ⟨fun θ => (0, θ), by fun_prop⟩
  let h1 : C(Circle, Circle) := H.comp ⟨fun θ => (1, θ), by fun_prop⟩
  have hrel : ∀ θ η, S.fibres (W.toFun (F (1 * δ, θ))) (W.toFun (F (1 * δ, η))) := fun θ η => by
    have h2 : ∀ n : ℤ, (η / θ) ^ n * θ ^ n = η ^ n := fun n => by rw [← mul_zpow, div_mul_cancel]
    refine (hW _ _).2 ⟨η / θ, ?_, (h2 _).symm⟩
    simp only [F]
    rw [mul_left_comm, ← Circle.coe_mul, h2]
  have hbij : Function.Bijective h1 := by
    refine ⟨fun θ η hθ => ?_, fun w => ?_⟩
    · have h2 := W.isClosedEmbedding.injective
        ((h _ (hU' (1, θ)) (h1 θ)).unique ⟨hrel θ θ, rfl⟩ ⟨hrel θ η, hθ.symm⟩)
      refine SeifertFibration.eq_of_zpow_eq W.isCoprime (Circle.ext ?_) (congrArg Prod.snd h2)
      refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hδ.ne') ?_
      simpa [F] using congrArg (fun x : D2 × Circle => (x.1 : ℂ)) h2
    · obtain ⟨y, ⟨hy, hyw⟩, -⟩ := h _ (hU' (1, 1)) w
      obtain ⟨b, rfl⟩ := W.mem_range_of_rel _ _ hy (mem_range_self _)
      obtain ⟨θ, hθ1, hθ2⟩ := (hW _ _).1 hy
      refine ⟨θ, (congrArg (fun x => g (W.toFun x)) (Prod.ext (Subtype.ext ?_) ?_)).trans hyw⟩
      · rw [hθ1]; simp [F, mul_comm]
      · rw [hθ2]; simp [F]
  have hd1 := Circle.degree_homeomorph
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective h1 hbij) h1.continuous)
  let k : C(Circle, Circle) := ⟨fun w => g (W.toFun (⟨0, by simp⟩, w)),
    hg.comp_continuous (W.isClosedEmbedding.continuous.comp (by fun_prop)) fun w =>
      subset_of_mem_nhdsSet hU ⟨_, rfl, rfl⟩⟩
  have hd0 : Circle.degree h0 = Circle.degree k * W.α := by
    rw [← Circle.degree_zpow (W.α : ℤ), ← Circle.degree_comp]
    refine congrArg _ (ContinuousMap.ext fun θ => congrArg (fun x => g (W.toFun x)) ?_)
    exact (congrArg (fun t => F (t, θ)) (zero_mul δ)).trans (hF0 θ)
  have hd := Circle.degree_eq_of_homotopic
    (⟨{ toContinuousMap := H, map_zero_left := fun _ => rfl, map_one_left := fun _ => rfl }⟩ :
      h0.Homotopic h1)
  exact Nat.isUnit_iff.1 (Int.ofNat_isUnit.1 (isUnit_of_dvd_unit
    (Dvd.intro_left _ (hd0.symm.trans hd)) (Int.isUnit_iff.2 hd1)))

/-- The solid torus with the fibration of type `(p, q)`. -/
def solidTorus {p q : ℤ} (h : IsCoprime p q) (hq : q ≠ 0) : SeifertFibration (D2 × Circle) :=
  .ofLocalModels isOrientableManifold_solidTorus (fibredSolidTorus p q) fun _ =>
    ⟨univ, p, q, Homeomorph.Set.univ _, Filter.univ_mem, fun _ _ _ _ => mem_univ _, h, hq,
      fun _ _ => Iff.rfl⟩

/-- A manifold with boundary: the solid torus fibred by parallel circles has no exceptional fibre,
and any one of its tubes is a system. -/
theorem isTubeSystem_solidTorus : ∃ S : SeifertFibration (D2 × Circle),
    S.fibres = fibredSolidTorus 0 1 ∧ Nonempty S.FibredTube ∧
      ∀ V : Fin 1 → S.FibredTube, S.IsTubeSystem V := by
  have h : ∀ V : (solidTorus (p := 0) isCoprime_one_right one_ne_zero).FibredTube, V.α = 1 :=
    fun V => α_eq_one_of_existsUnique V Filter.univ_mem continuous_snd.continuousOn fun x _ w =>
      ⟨(x.1, w), ⟨⟨w / x.2, by simp, by simp⟩, rfl⟩,
        fun y ⟨⟨θ, h1, _⟩, h2⟩ => Prod.ext (Subtype.ext (by simpa using h1)) h2⟩
  exact ⟨_, rfl, ⟨⟨id, 0, 1, .id, isCoprime_one_right, one_pos, rfl, fun _ y _ _ => ⟨y, rfl⟩,
    by simp⟩⟩, fun V => ⟨fun i j hij => (hij (Subsingleton.elim (α := Fin 1) i j)).elim, h _,
      fun i => i.elim0, fun W hW => absurd (h W ▸ hW) (by norm_num)⟩⟩

/-- The tubes are disjoint. -/
theorem not_isTubeSystem_overlapping :
    ¬SphereOneTwo.fibration.IsTubeSystem
      ![regularTube 0 3 three_pos, singularTube] := by
  intro h
  have hd : Disjoint (range (SphereOneTwo.regularMap 0 3)) (range SphereOneTwo.singularMap) :=
    h.1 (show (0 : Fin 2) ≠ 1 by decide)
  rw [SphereOneTwo.range_regularMap 0 three_pos, SphereOneTwo.range_singularMap] at hd
  let x : S3 := SphereOneTwo.point 1 3 (by norm_num [Complex.normSq_apply])
  have hc := SphereOneTwo.factor_pos (a := 1) (b := 3) (by norm_num [Complex.normSq_apply])
  have hu : SphereOneTwo.u x ≠ 0 := by
    simp only [x, SphereOneTwo.u_point, mul_one, Complex.ofReal_ne_zero]
    exact hc.ne'
  have hl := Set.disjoint_left.1 hd
  refine @hl x ⟨hu, ?_⟩ ?_
  · rw [sub_zero, SphereOneTwo.norm_slope hu]
    simp [x, abs_of_pos hc, hc.ne']
  · show 2 * ‖SphereOneTwo.u x‖ ≤ ‖SphereOneTwo.v x‖
    simp [x, abs_of_pos hc]
    linarith

/-- A section meets each remaining fibre: the empty set is none. -/
theorem not_isSectionOff_empty :
    ¬SphereOneTwo.fibration.IsSectionOff tubes (∅ : Set S3) := by
  rintro ⟨-, -, h⟩
  have hx : SphereOneTwo.point 1 1 (by simp) ∈ (⋃ i, (tubes i).openPart)ᶜ := by
    rw [mem_remainder_iff]
    have hc := SphereOneTwo.factor_pos (a := 1) (b := 1) (by simp)
    simp [abs_of_pos hc]
    linarith
  obtain ⟨y, ⟨hy, -⟩, -⟩ := h _ hx
  exact hy

/-- A section meets each remaining fibre once: all of the remainder is none. -/
theorem not_isSectionOff_all (V : Fin 2 → SphereOneTwo.fibration.FibredTube)
    (h0 : (V 0).toFun = SphereOneTwo.regularMap 0 (1 / 2))
    (h1 : (V 1).toFun = SphereOneTwo.singularMap) :
    ¬SphereOneTwo.fibration.IsSectionOff V (⋃ i, (V i).openPart)ᶜ := by
  rintro ⟨-, -, h⟩
  have hrem : ∀ x : S3, x ∈ (⋃ i, (V i).openPart)ᶜ ↔ ‖SphereOneTwo.v x‖ ≤ 2 * ‖SphereOneTwo.u x‖ ∧
      ‖SphereOneTwo.u x‖ ≤ 2 * ‖SphereOneTwo.v x‖ := fun x => by
    rw [mem_compl_iff, mem_iUnion, not_exists, Fin.forall_fin_two,
      SeifertFibration.FibredTube.openPart, SeifertFibration.FibredTube.openPart, h0, h1]
    exact SphereOneTwo.mem_remainder_iff
  have hc := SphereOneTwo.factor_pos (a := 1) (b := 1) (by simp)
  have hc' := SphereOneTwo.factor_pos (a := -1) (b := 1) (by simp)
  have hx : SphereOneTwo.point 1 1 (by simp) ∈ (⋃ i, (V i).openPart)ᶜ := by
    rw [hrem]
    simp [abs_of_pos hc]
    linarith
  have hy : SphereOneTwo.point (-1) 1 (by simp) ∈ (⋃ i, (V i).openPart)ᶜ := by
    rw [hrem]
    simp [abs_of_pos hc']
    linarith
  have hrel : SphereOneTwo.fibration.fibres (SphereOneTwo.point 1 1 (by simp))
      (SphereOneTwo.point (-1) 1 (by simp)) :=
    SphereOneTwo.fibres_iff.2 ⟨⟨-1, by simp [Submonoid.unitSphere]⟩,
      by simp [SphereOneTwo.factor], by simp [SphereOneTwo.factor]⟩
  obtain ⟨z, -, hz⟩ := h _ hx
  have he : SphereOneTwo.u (SphereOneTwo.point 1 1 (by simp)) =
      SphereOneTwo.u (SphereOneTwo.point (-1) 1 (by simp)) :=
    congrArg _ ((hz _ ⟨hx, SphereOneTwo.fibration.fibres.refl' _⟩).trans (hz _ ⟨hy, hrel⟩).symm)
  have hre := congrArg Complex.re he
  simp at hre
  linarith

/-- A section is closed: a set that jumps between two sections along `|u| = |v|` is none, though
it meets each remaining fibre once. -/
theorem not_isSectionOff_jump (V : Fin 2 → SphereOneTwo.fibration.FibredTube) :
    ¬SphereOneTwo.fibration.IsSectionOff V SphereOneTwo.sliceJump :=
  fun h => SphereOneTwo.not_isClosed_sliceJump h.1

/-- A section lies outside the open tubes: a section with the core of a tube added is still closed
and meets each remaining fibre once, but it is none. -/
theorem not_isSectionOff_union_core {r : ℕ} {V : Fin (r + 1) → S.FibredTube} {σ : Set M}
    (hσ : S.IsSectionOff V σ) (i : Fin (r + 1)) :
    IsClosed (σ ∪ (V i).core) ∧
      (∀ x ∈ (⋃ j, (V j).openPart)ᶜ, ∃! y, y ∈ σ ∪ (V i).core ∧ S.fibres x y) ∧
      ¬S.IsSectionOff V (σ ∪ (V i).core) := by
  have hcore : (V i).core ⊆ ⋃ j, (V j).openPart :=
    (core_subset_openPart (V i)).2.1.trans (subset_iUnion (fun j => (V j).openPart) i)
  refine ⟨hσ.1.union ((V i).isClosedEmbedding.isClosedMap _
    (isClosed_eq (by fun_prop) continuous_const)), fun x hx => ?_, fun h =>
      h.2.1 (Or.inr (core_subset_openPart (V i)).1) (hcore (core_subset_openPart (V i)).1)⟩
  obtain ⟨y, ⟨hy, hxy⟩, hu⟩ := hσ.2.2 x hx
  refine ⟨y, ⟨Or.inl hy, hxy⟩, fun z hz => hz.1.elim (fun h => hu z ⟨h, hz.2⟩) fun h => ?_⟩
  refine absurd (hcore ?_) hx
  rw [core_eq_fibre _ h]
  exact S.fibres.symm' hz.2

/-- A section lies outside the open tubes: one with a point of the exceptional fibre added is
none. -/
theorem not_isSectionOff_insert (V : Fin 2 → SphereOneTwo.fibration.FibredTube)
    (h : (V 1).toFun = SphereOneTwo.singularMap) :
    ¬SphereOneTwo.fibration.IsSectionOff V
      (insert (SphereOneTwo.point 0 1 (by simp)) SphereOneTwo.slice) := by
  refine fun hs => hs.2.1 (mem_insert _ _) (mem_iUnion.2 ⟨1, ?_⟩)
  have hc := SphereOneTwo.factor_pos (a := 0) (b := 1) (by simp)
  rw [SeifertFibration.FibredTube.openPart, h, SphereOneTwo.mem_open_singularMap]
  simp [hc.ne']

/-- A second section outside the same tubes, the set where `u` is positive. -/
theorem isSectionOff_slicePos : SphereOneTwo.fibration.IsSectionOff tubes SphereOneTwo.slicePos :=
  ⟨SphereOneTwo.isClosed_slicePos, fun _ hx => mem_remainder_iff.2 hx.1,
    fun _ hx => SphereOneTwo.existsUnique_slicePos (mem_remainder_iff.1 hx)⟩

/-! ### Tubes are topological

Composing a tube with the homeomorphism `(z, w) ↦ (‖z‖ z, w)` of the solid torus gives a tube. -/

/-- The map `z ↦ ‖z‖ z` of the disc, a homeomorphism whose inverse is not differentiable. -/
def pinch (z : D2) : D2 :=
  ⟨(‖(z : ℂ)‖ : ℂ) * z, by
    have h := mem_closedBall_zero_iff.1 z.2
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, norm_norm]
    exact mul_le_one₀ h (norm_nonneg _) h⟩

theorem norm_pinch (z : D2) : ‖(pinch z : ℂ)‖ = ‖(z : ℂ)‖ * ‖(z : ℂ)‖ := by
  simp [pinch]

theorem continuous_pinch : Continuous pinch :=
  Continuous.subtype_mk (by fun_prop) _

theorem pinch_injective : Function.Injective pinch := fun x y h => by
  have hn : ‖(x : ℂ)‖ = ‖(y : ℂ)‖ := by
    have := congrArg (fun z : D2 => ‖(z : ℂ)‖) h
    simp only [norm_pinch] at this
    exact (mul_self_inj (norm_nonneg _) (norm_nonneg _)).1 this
  rcases eq_or_ne (x : ℂ) 0 with hx | hx
  · rw [hx, norm_zero, eq_comm, norm_eq_zero] at hn
    exact Subtype.ext (hx.trans hn.symm)
  · have h' : (‖(x : ℂ)‖ : ℂ) * x = (‖(y : ℂ)‖ : ℂ) * y := congrArg Subtype.val h
    rw [← hn] at h'
    exact Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx)) h')

theorem pinch_surjective : Function.Surjective pinch := fun z => by
  have h := mem_closedBall_zero_iff.1 z.2
  rcases eq_or_ne (z : ℂ) 0 with hz | hz
  · exact ⟨z, Subtype.ext (by simp [pinch, hz])⟩
  · have hs : 0 < √‖(z : ℂ)‖ := Real.sqrt_pos.2 (norm_pos_iff.2 hz)
    have hq : √‖(z : ℂ)‖ * √‖(z : ℂ)‖ = ‖(z : ℂ)‖ := Real.mul_self_sqrt (norm_nonneg _)
    have hn : ‖(((√‖(z : ℂ)‖)⁻¹ : ℝ) : ℂ) * z‖ = √‖(z : ℂ)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hs.le)]
      nth_rewrite 2 [← hq]
      field_simp
    refine ⟨⟨(((√‖(z : ℂ)‖)⁻¹ : ℝ) : ℂ) * z, ?_⟩, Subtype.ext ?_⟩
    · rw [mem_closedBall_zero_iff, hn]
      exact Real.sqrt_le_one.2 h
    · simp only [pinch, hn]
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hs.ne', Complex.ofReal_one, one_mul]

/-- Composing a tube with the map `(z, w) ↦ (‖z‖ z, w)` of the solid torus gives a tube. -/
def pinched (V : S.FibredTube) : S.FibredTube where
  toFun x := V.toFun (pinch x.1, x.2)
  p := V.p
  α := V.α
  isClosedEmbedding := by
    refine V.isClosedEmbedding.comp (Continuous.isClosedEmbedding ?_ fun x y h => ?_)
    · exact (continuous_pinch.comp continuous_fst).prodMk continuous_snd
    · exact Prod.ext (pinch_injective (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2
  isCoprime := V.isCoprime
  α_pos := V.α_pos
  comap_fibres := by
    refine Setoid.ext fun x y => ?_
    have h : ∀ a b, S.fibres (V.toFun a) (V.toFun b) ↔
        fibredSolidTorus V.p (V.α : ℤ) a b := fun a b => by rw [← V.comap_fibres]; rfl
    refine (h _ _).trans (exists_congr fun θ => and_congr_left fun _ => ?_)
    have hθ : ∀ z : D2, ∀ (h : ((θ ^ V.p : Circle) : ℂ) * z ∈ closedBall (0 : ℂ) 1),
        (pinch ⟨((θ ^ V.p : Circle) : ℂ) * z, h⟩ : ℂ) = (θ ^ V.p : Circle) * (pinch z : ℂ) := by
      intro z h
      simp only [pinch, norm_mul, Circle.norm_coe, one_mul]
      ring
    have hm : ((θ ^ V.p : Circle) : ℂ) * x.1 ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
      exact mem_closedBall_zero_iff.1 x.1.2
    show (pinch y.1 : ℂ) = (θ ^ V.p : Circle) * (pinch x.1 : ℂ) ↔ _
    rw [← hθ x.1 hm]
    exact ⟨fun h => congrArg Subtype.val (pinch_injective (Subtype.ext h)),
      fun h => congrArg (fun z => (pinch z : ℂ)) (Subtype.ext h)⟩
  mem_range_of_rel x y hxy := by
    rintro ⟨a, rfl⟩
    obtain ⟨b, rfl⟩ := V.mem_range_of_rel _ y hxy ⟨_, rfl⟩
    obtain ⟨z, hz⟩ := pinch_surjective b.1
    exact ⟨(z, b.2), by simp [hz]⟩
  range_mem_nhdsSet := by
    have hr : range (fun x : D2 × Circle => V.toFun (pinch x.1, x.2)) = range V.toFun := by
      refine Subset.antisymm (range_subset_iff.2 fun x => ⟨_, rfl⟩) (range_subset_iff.2 fun b => ?_)
      obtain ⟨z, hz⟩ := pinch_surjective b.1
      exact ⟨(z, b.2), by simp [hz]⟩
    rw [hr]
    refine nhdsSet_mono (image_subset_iff.2 fun x hx => ?_) V.range_mem_nhdsSet
    exact ⟨_, show (pinch x.1 : ℂ) = 0 by simp [pinch, show (x.1 : ℂ) = 0 from hx], rfl⟩

/-- The two tubes have the same type, image, open part, core and boundary pairs. -/
theorem pinched_eq (V : S.FibredTube) : (pinched V).p = V.p ∧ (pinched V).α = V.α ∧
    range (pinched V).toFun = range V.toFun ∧ (pinched V).openPart = V.openPart ∧
    (pinched V).core = V.core ∧
    ∀ σ β, (pinched V).HasBoundaryPair σ β ↔ V.HasBoundaryPair σ β := by
  have h : ∀ s : Set ℝ, (∀ r : ℝ, 0 ≤ r → (r * r ∈ s ↔ r ∈ s)) →
      (pinched V).toFun '' {x | ‖(x.1 : ℂ)‖ ∈ s} = V.toFun '' {x | ‖(x.1 : ℂ)‖ ∈ s} := by
    intro s hs
    refine Subset.antisymm (image_subset_iff.2 fun x hx => ⟨(pinch x.1, x.2), ?_, rfl⟩)
      (image_subset_iff.2 fun b hb => ?_)
    · show ‖(pinch x.1 : ℂ)‖ ∈ s
      rw [norm_pinch, hs _ (norm_nonneg _)]
      exact hx
    · obtain ⟨z, hz⟩ := pinch_surjective b.1
      refine ⟨(z, b.2), ?_, show V.toFun (pinch z, b.2) = V.toFun b by rw [hz]⟩
      show ‖(z : ℂ)‖ ∈ s
      rw [← hs _ (norm_nonneg _), ← norm_pinch, hz]
      exact hb
  have hb : (pinched V).boundaryPoint = V.boundaryPoint := funext fun x =>
    congrArg V.toFun (Prod.ext (Subtype.ext (by simp [pinch, Circle.norm_coe])) rfl)
  refine ⟨rfl, rfl, ?_, ?_, ?_, fun σ β => ?_⟩
  · simpa using h univ (by simp)
  · exact h (Iio 1) fun r hr => by
      rw [mem_Iio, mem_Iio, ← pow_two, sq_lt_one_iff₀ hr]
  · simpa [SeifertFibration.FibredTube.core] using h {0} (by simp)
  · unfold SeifertFibration.FibredTube.HasBoundaryPair
    rw [hb]
    rfl

open FurtherTheory in
/-- The two tubes are positive for the same orientations. -/
theorem isPositive_pinched_iff {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} [ChartedSpace H M] [IsManifold I 1 M]
    (o : Manifold.Orientation I M) (V : S.FibredTube) :
    (pinched V).IsPositive o ↔ V.IsPositive o := by
  have key : ∀ o : Manifold.Orientation I M, V.IsPositive o → (pinched V).IsPositive o := by
    intro o h
    obtain ⟨f, hf⟩ := SolidTorus.exists_isCoordinateMap V.toFun
    let c : EuclideanSpace ℝ (Fin 3) → ℝ := fun y => ‖SolidTorus.planePart y‖
    have hc : Continuous c := SolidTorus.continuous_planePart.norm
    let G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y =>
      !₂[c y * y 0, c y * y 1, y 2]
    have hp : ∀ y, SolidTorus.planePart (G y) = (c y : ℂ) * SolidTorus.planePart y := fun y => by
      simp only [SolidTorus.planePart, G]
      simp
      ring
    have hG : IsOrientationPreservingAt G 0 := by
      refine isOrientationPreservingAt_of_segment one_pos (fun y _ => ?_) fun t ht y hy heq => ?_
      · refine Continuous.continuousWithinAt ?_
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
        fin_cases i <;> simp <;> fun_prop
      · have e0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) heq
        have e1 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 1) heq
        have e2 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) heq
        simp [G] at e0 e1 e2
        have h2 : y 2 = 0 := by linarith
        have hz : y 0 = 0 ∧ y 1 = 0 := by
          rcases (norm_nonneg (SolidTorus.planePart y)).eq_or_lt with h' | h'
          · have h3 := norm_eq_zero.1 h'.symm
            exact ⟨by simpa [SolidTorus.planePart] using congrArg Complex.re h3,
              by simpa [SolidTorus.planePart] using congrArg Complex.im h3⟩
          · have h3 : 0 < (1 - t) * c y + t := by
              rcases ht.1.eq_or_lt with h4 | h4
              · rw [← h4, sub_zero, one_mul, add_zero]
                exact h'
              · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [ht.2]) h'.le) h4
            exact ⟨(mul_eq_zero.1 (show ((1 - t) * c y + t) * y 0 = 0 by linarith)).resolve_left
              h3.ne', (mul_eq_zero.1 (show ((1 - t) * c y + t) * y 1 = 0 by linarith)).resolve_left
              h3.ne'⟩
        refine hy.2 (PiLp.ext fun i => ?_)
        fin_cases i
        exacts [hz.1, hz.2, h2]
    have h0 : G 0 = 0 := by ext i; fin_cases i <;> simp [G]
    have h1 := (isPositive_iff_hasLocalSign o V hf SolidTorus.norm_planePart_zero).1 h
    refine (isPositive_iff_hasLocalSign o (pinched V) (f := f ∘ G) (fun y hy => ?_)
      SolidTorus.norm_planePart_zero).2 ?_
    · have hq : SolidTorus.planePart (G y) = pinch ⟨_, hy⟩ := hp y
      have hm : SolidTorus.planePart (G y) ∈ closedBall (0 : ℂ) 1 := hq ▸ (pinch ⟨_, hy⟩).2
      exact (hf _ hm).trans (congrArg V.toFun (Prod.ext (Subtype.ext hq) rfl))
    · rw [← h0] at h1
      exact h1.comp_isOrientationPreservingAt hG
  refine ⟨fun h => by_contra fun h' => ?_, key o⟩
  exact (isPositive_neg_iff o _).1 (key (-o) ((isPositive_neg_iff o V).2 h')) h

open Classical in
/-- A self-homeomorphism of the 3-manifold that permutes the fibres carries the one tube to the
other, so that no topological property of the fibration tells them apart. -/
theorem exists_homeomorph_pinched [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (V : S.FibredTube) :
    ∃ h : M ≃ₜ M, (∀ x y, S.fibres (h x) (h y) ↔ S.fibres x y) ∧
      ∀ a, h (V.toFun a) = (pinched V).toFun a := by
  have hinj := V.isClosedEmbedding.injective
  let P : D2 ≃ₜ D2 := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective pinch ⟨pinch_injective, pinch_surjective⟩) continuous_pinch
  let F : (D2 ≃ₜ D2) → M → M := fun g x =>
    if h : ∃ a, V.toFun a = x then V.toFun (g h.choose.1, h.choose.2) else x
  have hF : ∀ g a, F g (V.toFun a) = V.toFun (g a.1, a.2) := fun g a => by
    have h : ∃ b, V.toFun b = V.toFun a := ⟨a, rfl⟩
    simp only [F, dif_pos h, hinj h.choose_spec]
  have hF' : ∀ g, ∀ x ∉ range V.toFun, F g x = x := fun g x hx => dif_neg hx
  have hFi : ∀ g x, F g.symm (F g x) = x := fun g x => by
    by_cases hx : x ∈ range V.toFun
    · obtain ⟨a, rfl⟩ := hx
      simp [hF]
    · rw [hF' g x hx, hF' _ x hx]
  have hFc : ∀ g : D2 ≃ₜ D2, (∀ z : D2, ‖(z : ℂ)‖ = 1 → g z = z) → Continuous (F g) := by
    intro g hg
    have hr : ContinuousOn (F g) (range V.toFun) := by
      rw [continuousOn_iff_continuous_domRestrict,
        ← V.isClosedEmbedding.isEmbedding.toHomeomorph.comp_continuous_iff']
      exact (V.isClosedEmbedding.continuous.comp (by fun_prop :
        Continuous fun a : D2 × Circle => (g a.1, a.2))).congr fun a => (hF g a).symm
    have ho : ContinuousOn (F g) V.openPartᶜ := continuousOn_id.congr fun x hx => by
      by_cases h : x ∈ range V.toFun
      · obtain ⟨a, rfl⟩ := h
        have ha : ‖(a.1 : ℂ)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 a.1.2)
          (not_lt.1 fun h => hx ⟨a, h, rfl⟩)
        rw [hF, hg _ ha]
        rfl
      · exact hF' g x h
    rw [← continuousOn_univ]
    refine (hr.union_of_isClosed ho V.isClosedEmbedding.isClosed_range
      V.isOpen_openPart.isClosed_compl).mono fun x _ => ?_
    by_cases h : x ∈ V.openPart
    · exact Or.inl (image_subset_range _ _ h)
    · exact Or.inr h
  have hP : ∀ z : D2, ‖(z : ℂ)‖ = 1 → P z = z := fun z hz => Subtype.ext (by
    show (‖(z : ℂ)‖ : ℂ) * z = z
    rw [hz, Complex.ofReal_one, one_mul])
  refine ⟨⟨⟨F P, F P.symm, hFi P, fun x => hFi P.symm x⟩, hFc P hP, hFc P.symm fun z hz => ?_⟩,
    fun x y => ?_, fun a => hF P a⟩
  · rw [P.symm_apply_eq, hP z hz]
  · show S.fibres (F P x) (F P y) ↔ S.fibres x y
    by_cases hx : x ∈ range V.toFun <;> by_cases hy : y ∈ range V.toFun
    · obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      rw [hF, hF]
      exact iff_of_eq (congrArg (fun s : Setoid (D2 × Circle) => s a b)
        ((pinched V).comap_fibres.trans V.comap_fibres.symm))
    · obtain ⟨a, rfl⟩ := hx
      rw [hF, hF' P y hy]
      exact iff_of_false (fun h => hy (V.mem_range_of_rel _ _ h ⟨_, rfl⟩))
        fun h => hy (V.mem_range_of_rel _ _ h ⟨_, rfl⟩)
    · obtain ⟨b, rfl⟩ := hy
      rw [hF, hF' P x hx]
      exact iff_of_false (fun h => hx (V.mem_range_of_rel _ _ (S.fibres.symm' h) ⟨_, rfl⟩))
        fun h => hx (V.mem_range_of_rel _ _ (S.fibres.symm' h) ⟨_, rfl⟩)
    · rw [hF' P x hx, hF' P y hy]

/-- The fibred solid tori of the source, for a smooth 3-manifold without boundary: the
parametrisation is a diffeomorphism onto its image.  In the coordinates `(z, t)`, `w = exp (i t)`,
it extends to a map that near each point of the solid cylinder is smooth with injective
derivative. -/
def IsSmooth [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (V : S.FibredTube) : Prop :=
  ∃ f : ℂ × ℝ → M, (∀ (z : D2) (t : ℝ), f (z, t) = V.toFun (z, Circle.exp t)) ∧
    ∀ x : ℂ × ℝ, ‖x.1‖ ≤ 1 → ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ f x ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f x)

theorem isSmooth_singularTube : IsSmooth singularTube := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  let f : ℂ × ℝ → S3 := fun x => SphereOneTwo.point (conj x.1 / 2) (Circle.exp x.2) (by
    rw [Circle.normSq_coe]; positivity [Complex.normSq_nonneg (conj x.1 / 2)])
  let c : ℂ × ℝ → ℝ := fun x => (√(‖x.1‖ ^ 2 / 4 + 1))⁻¹
  have hc : ∀ x, 0 < c x := fun x => inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  have hcf : ContDiff ℝ ∞ c := by
    refine ContDiff.inv (ContDiff.sqrt ?_ fun x => by positivity) fun x =>
      (Real.sqrt_pos.2 (by positivity)).ne'
    exact ((contDiff_fst.norm_sq ℝ).div_const 4).add contDiff_const
  have hfc : ∀ x, (f x : E4) = c x • !₂[x.1.re / 2, -x.1.im / 2, Real.cos x.2, -Real.sin x.2] := by
    intro x
    have h : Complex.normSq (conj x.1 / 2) + Complex.normSq (Circle.exp x.2) =
        ‖x.1‖ ^ 2 / 4 + 1 := by
      rw [Circle.normSq_coe, map_div₀, Complex.normSq_conj, Complex.normSq_eq_norm_sq x.1]
      norm_num
    show (√(Complex.normSq (conj x.1 / 2) + Complex.normSq (Circle.exp x.2)))⁻¹ • _ = _
    rw [h]
    congr 1
    ext i
    fin_cases i <;> simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hf : ContDiff ℝ ∞ fun x => (f x : E4) := by
    simp only [hfc]
    refine hcf.smul ?_
    rw [contDiff_euclidean]
    intro i
    fin_cases i <;> simp
    · exact (Complex.reCLM.contDiff.comp contDiff_fst).div_const 2
    · exact (Complex.imCLM.contDiff.comp contDiff_fst).neg.div_const 2
    · exact Real.contDiff_cos.comp contDiff_snd
    · exact (Real.contDiff_sin.comp contDiff_snd).neg
  have hf' : ContMDiff 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ f := hf.contMDiff.codRestrict_sphere _
  refine ⟨f, fun z t => rfl, fun x _ => ⟨hf' x, ?_⟩⟩
  have hcomp := mfderiv_comp x ((contMDiff_coe_sphere (n := 3) (m := ∞)
    (E := EuclideanSpace ℝ (Fin 4))).mdifferentiable (by simp) (f x))
    (hf'.mdifferentiable (by simp) x)
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨a, τ⟩ : ℂ × ℝ := v
  have hk : HasFDerivAt (fun x => (f x : E4)) (fderiv ℝ (fun x => (f x : E4)) x) x :=
    (hf.differentiable (by simp) x).hasFDerivAt
  have h0 : fderiv ℝ (fun x => (f x : E4)) x (a, τ) = 0 := by
    rw [← mfderiv_eq_fderiv]
    exact (DFunLike.congr_fun hcomp (a, τ)).trans ((congrArg _ hv).trans
      (ContinuousLinearMap.map_zero _))
  have hl : HasDerivAt (fun s : ℝ => x + s • ((a, τ) : ℂ × ℝ)) (a, τ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((a, τ) : ℂ × ℝ)).const_add x
  have hk' : HasDerivAt (fun s : ℝ => (f (x + s • ((a, τ) : ℂ × ℝ)) : E4)) 0 0 := by
    have := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hk) hl
    rwa [h0] at this
  obtain ⟨c', hc'⟩ : ∃ c', HasDerivAt (fun s : ℝ => c (x + s • ((a, τ) : ℂ × ℝ))) c' 0 :=
    ⟨_, HasFDerivAt.comp_hasDerivAt (l := c) (0 : ℝ)
      (by rw [zero_smul, add_zero]; exact (hcf.differentiable (by simp) x).hasFDerivAt) hl⟩
  have hi : ∀ i, HasDerivAt (fun s : ℝ => (f (x + s • ((a, τ) : ℂ × ℝ)) : E4) i) 0 0 := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hk'
  have ht : HasDerivAt (fun s : ℝ => x.2 + s * τ) τ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const τ).const_add x.2
  have hr : HasDerivAt (fun s : ℝ => x.1.re + s * a.re) a.re 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a.re).const_add x.1.re
  have hm : HasDerivAt (fun s : ℝ => x.1.im + s * a.im) a.im 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a.im).const_add x.1.im
  have e0 := (hi 0).unique (by simpa [hfc] using hc'.fun_mul (hr.div_const 2))
  have e1 := (hi 1).unique (by simpa [hfc] using hc'.fun_mul (hm.fun_neg.div_const 2))
  have e2 := (hi 2).unique (by simpa [hfc] using hc'.fun_mul ht.cos)
  have e3 := (hi 3).unique (by simpa [hfc] using (hc'.fun_mul ht.sin).fun_neg)
  have hs := Real.sin_sq_add_cos_sq x.2
  have h1 : c' = 0 := by
    linear_combination -Real.cos x.2 * e2 + Real.sin x.2 * e3 - c' * hs
  have h2 : c x * τ = 0 := by
    linear_combination Real.sin x.2 * e2 + Real.cos x.2 * e3 - c x * τ * hs
  have h3 : c x * a.re = 0 := by linear_combination -2 * e0 - x.1.re * h1
  have h4 : c x * a.im = 0 := by linear_combination 2 * e1 - x.1.im * h1
  have hne := (hc x).ne'
  exact Prod.ext (Complex.ext ((mul_eq_zero.1 h3).resolve_left hne)
    ((mul_eq_zero.1 h4).resolve_left hne)) ((mul_eq_zero.1 h2).resolve_left hne)

/-- The composite of a smooth tube with `(z, w) ↦ (‖z‖ z, w)` is not smooth. -/
theorem not_isSmooth_pinched [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {V W : S.FibredTube}
    (hW : ∀ x, W.toFun x = V.toFun (pinch x.1, x.2)) (hV : IsSmooth V) : ¬IsSmooth W := by
  rintro ⟨g, hg, hg'⟩
  obtain ⟨f, hf, hf'⟩ := hV
  have hγ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ × ℝ) (fun s : ℝ => ((s : ℂ), (0 : ℝ))) 0
      (Complex.ofRealCLM.prod 0) :=
    (Complex.ofRealCLM.hasFDerivAt.prodMk (hasFDerivAt_const 0 0)).hasMFDerivAt
  have hδ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ × ℝ) (fun s : ℝ => (((|s| * s : ℝ) : ℂ), (0 : ℝ))) 0
      0 := by
    have h : HasDerivAt (fun s : ℝ => |s| * s) 0 0 := by
      rw [hasDerivAt_iff_isLittleO_nhds_zero]
      have := (Asymptotics.isLittleO_one_iff ℝ).2 (tendsto_norm_zero (E := ℝ))
      simpa using this.mul_isBigO (Asymptotics.isBigO_refl (fun s : ℝ => s) (𝓝 0))
    refine ((Complex.ofRealCLM.hasFDerivAt.comp (0 : ℝ) h.hasFDerivAt).prodMk
      (hasFDerivAt_const 0 0)).congr_fderiv ?_ |>.hasMFDerivAt
    ext <;> simp <;> rfl
  have hfg : (fun s : ℝ => g ((s : ℂ), 0)) =ᶠ[𝓝 0] fun s => f (((|s| * s : ℝ) : ℂ), 0) := by
    filter_upwards [closedBall_mem_nhds (0 : ℝ) one_pos] with s hs
    have h : (s : ℂ) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, Complex.norm_real]
      exact mem_closedBall_zero_iff.1 hs
    refine (hg ⟨s, h⟩ 0).trans ((hW _).trans ((hf (pinch ⟨s, h⟩) 0).symm.trans ?_))
    simp [pinch]
  have h1 := HasMFDerivAt.comp (g := g) (f := fun s : ℝ => ((s : ℂ), (0 : ℝ))) (0 : ℝ)
    ((hg' (((0 : ℝ) : ℂ), 0) (by simp)).1.mdifferentiableAt (by simp)).hasMFDerivAt hγ
  have h2 := HasMFDerivAt.comp (g := f) (f := fun s : ℝ => (((|s| * s : ℝ) : ℂ), (0 : ℝ))) (0 : ℝ)
    ((hf' (((|0| * 0 : ℝ) : ℂ), 0) (by simp)).1.mdifferentiableAt (by simp)).hasMFDerivAt hδ
  have h3 := hasMFDerivAt_unique h1 (h2.congr_of_eventuallyEq hfg)
  have h4 : mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) g (((0 : ℝ) : ℂ), 0) (((1 : ℝ) : ℂ), (0 : ℝ)) = 0 :=
    (DFunLike.congr_fun h3 (1 : ℝ)).trans
      (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f (((|0| * 0 : ℝ) : ℂ), 0)).map_zero
  have h5 : ((1 : ℝ) : ℂ) = 0 := congrArg Prod.fst
    ((injective_iff_map_eq_zero _).1 (hg' (((0 : ℝ) : ℂ), 0) (by simp)).2 _ h4)
  norm_num at h5

end

end Manifold3.FibredTubeTests
