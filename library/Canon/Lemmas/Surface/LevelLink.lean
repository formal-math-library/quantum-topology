/-
Smooth links on surfaces as families of curves; level circles of a product `Circle × N` as
smooth links, primitive diagrams and isotopies.
-/
import Canon.Knot.Basic
import Canon.Knot.Ambient
import Canon.Lemmas.Surface.Primitive
import Canon.Lemmas.Surface.CurveSystem
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Skein.TwicePuncturedDisc
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Level circles of a product with the circle

For a space `N`, the level circles `Circle × {a}` of the product `Circle × N` are simple closed
curves that bound no disc.  With `N` the real line, the unit interval or the circle, the product
is the open annulus, the compact annulus or the torus, and the level circles are the cores of
the annulus, or the meridians of the torus.  This file collects what is needed to use them as
examples of curves, links, primitive diagrams and isotopies on surfaces.

A smooth link `L : Knot.Link I M n` in a Hausdorff manifold is a family of pairwise disjoint
simple closed curves, the images `Set.range (L i)` of its components; when the image of the link
is a multicurve or a primitive diagram, no component bounds a disc and no two components cobound
an annulus.

## Main definitions and results

* `Knot.Link.isSimpleClosedCurve_range`, `Knot.Link.disjoint_range`,
  `Knot.Link.not_boundsDisk_range`, `Knot.Link.not_coboundAnnulus_range`: the components of a
  smooth link as curves.
* `Surface.LevelLink.isPrimitiveDiagram_level`: a level circle is a primitive diagram.
* `Surface.LevelLink.coboundAnnulus_levels`: two level circles whose heights are joined by an
  embedded arc of `N` cobound an annulus.
* `Surface.LevelLink.levelLink J a ha`: the smooth link in `Circle × N` made of the level
  circles at the heights `a i`.
* `Surface.LevelLink.prodFamily g`: the family of diffeomorphisms of `Circle × N` induced by a
  family of diffeomorphisms of `N`; `Surface.LevelLink.rotation` is such a family on the circle.
* `Surface.LevelLink.image_torus_meridian_ne_longitude`: no smooth ambient isotopy of the torus
  carries a meridian onto a longitude.
* `Surface.LevelLink.circleLink U c r hr hS hd`: pairwise disjoint round circles in an open
  subset `U` of the plane, as a smooth link in `U`;
  `Surface.LevelLink.isPrimitiveDiagram_carrier_circleLink`: when it is a primitive diagram.
-/

open scoped Manifold ContDiff
open Set Topology

namespace Surface.LevelLink

/-! ### Level circles as curves -/

section Topological

variable {N : Type*} [TopologicalSpace N]

/-- The level circle `Circle × {a}` of a product `Circle × N` is a simple closed curve. -/
theorem isSimpleClosedCurve_level (a : N) : IsSimpleClosedCurve {p : Circle × N | p.2 = a} := by
  refine ⟨fun z => (z, a), isEmbedding_prodMkLeft a, ?_⟩
  ext ⟨z, x⟩
  simp [eq_comm]

/-- The level circle `Circle × {a}` of a product `Circle × N` is not contractible: the first
projection maps it homeomorphically onto the circle. -/
theorem not_isContractibleCurve_level (a : N) :
    ¬ IsContractibleCurve {p : Circle × N | p.2 = a} := by
  rintro ⟨γ', hγ', hr, hn⟩
  let γ : C(Circle, Circle × N) := ⟨fun z => (z, a), by fun_prop⟩
  have hγ : IsEmbedding γ := isEmbedding_prodMkLeft a
  have hrange : Set.range γ = {p : Circle × N | p.2 = a} := by
    ext ⟨z, w⟩
    simp [γ, eq_comm]
  have h := Circle.nullhomotopic_of_range_eq hγ' hγ (hr.trans hrange.symm) hn
  exact Circle.not_nullhomotopic_of_comp_eq_id γ ⟨Prod.fst, continuous_fst⟩ (fun _ => rfl) h

/-- The level circle `Circle × {a}` of a product `Circle × N` bounds no disc. -/
theorem not_boundsDisk_level (a : N) : ¬ BoundsDisk {p : Circle × N | p.2 = a} := fun h =>
  not_isContractibleCurve_level a h.isContractibleCurve

/-- The level circle `Circle × {a}` of a product `Circle × N` is a primitive diagram. -/
theorem isPrimitiveDiagram_level (a : N) : IsPrimitiveDiagram {p : Circle × N | p.2 = a} :=
  (isSimpleClosedCurve_level a).isPrimitiveDiagram (not_boundsDisk_level a)

/-- Two level circles of `Circle × N` whose heights are the ends of an embedded arc of `N`
cobound an annulus, the product of the circle with the arc. -/
theorem coboundAnnulus_levels {γ : unitInterval → N} (hγ : IsEmbedding γ) :
    CoboundAnnulus {p : Circle × N | p.2 = γ 0} {p : Circle × N | p.2 = γ 1} := by
  refine ⟨Prod.map id γ, IsEmbedding.id.prodMap hγ, ?_, ?_⟩
  · ext ⟨z, x⟩
    simp only [mem_image, mem_ofPred_eq, Prod.exists, Prod.map_apply, id_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨w, t, rfl, rfl, rfl⟩
      rfl
    · intro h
      exact ⟨z, 0, rfl, rfl, h.symm⟩
  · ext ⟨z, x⟩
    simp only [mem_image, mem_ofPred_eq, Prod.exists, Prod.map_apply, id_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨w, t, rfl, rfl, rfl⟩
      rfl
    · intro h
      exact ⟨z, 1, rfl, rfl, h.symm⟩

end Topological

/-! ### Level circles as smooth links -/

section Smooth

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  (J : ModelWithCorners ℝ E' H') {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {n : ℕ}
  [IsManifold J ∞ N] [T2Space N]

/-- The link in `Circle × N` whose components are the level circles `Circle × {a i}`, each run
once by `t ↦ (exp (i t), a i)`. -/
noncomputable def levelLink (a : Fin n → N) (ha : Function.Injective a) :
    Knot.Link ((𝓡 1).prod J) (Circle × N) n where
  toFun i t := (Circle.exp t, a i)
  contMDiff' i := contMDiff_circleExp.prodMk contMDiff_const
  periodic' i t := by
    show (Circle.exp (t + 2 * Real.pi), a i) = (Circle.exp t, a i)
    rw [Circle.periodic_exp t]
  mfderiv_ne_zero' i t := by
    intro h0
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t :=
      (contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero
    have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) J (fun _ : ℝ => a i) t := mdifferentiableAt_const
    rw [mfderiv_prodMk h1 h2] at h0
    apply Manifold.mfderiv_circleExp_ne_zero t
    refine ContinuousLinearMap.ext fun v => ?_
    exact congrArg (fun L : ℝ →L[ℝ] (EuclideanSpace ℝ (Fin 1) × E') => (L v).1) h0
  injective' i j s t h := by
    have h1 : Circle.exp s = Circle.exp t := congrArg Prod.fst h
    have h2 : a i = a j := congrArg Prod.snd h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h1
    exact ⟨ha h2, m, by linarith⟩

/-- The `i`-th component of the link of level circles is the level circle at height `a i`. -/
theorem range_levelLink (a : Fin n → N) (ha : Function.Injective a) (i : Fin n) :
    Set.range (levelLink J a ha i) = {p : Circle × N | p.2 = a i} := by
  ext ⟨z, x⟩
  constructor
  · rintro ⟨t, ht⟩
    exact (congrArg Prod.snd ht).symm
  · intro h
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    exact ⟨t, Prod.ext rfl h.symm⟩

/-- The image of the link of level circles is the union of the level circles. -/
theorem carrier_levelLink (a : Fin n → N) (ha : Function.Injective a) :
    (levelLink J a ha).carrier = ⋃ i, {p : Circle × N | p.2 = a i} := by
  simp only [Knot.Link.carrier, range_levelLink]

/-- The image of the link with the single level circle at height `a`. -/
theorem carrier_levelLink_one (a : N) :
    (levelLink J (fun _ : Fin 1 => a) (Function.injective_of_subsingleton _)).carrier =
      {p : Circle × N | p.2 = a} := by
  rw [carrier_levelLink]
  ext p
  simp

omit [TopologicalSpace N] [ChartedSpace H' N] in
/-- A pair of distinct heights is an injective family of heights. -/
theorem injective_pair {a b : N} (hab : a ≠ b) : Function.Injective ![a, b] := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

/-- The image of the link with the two level circles at the heights `a ≠ b`. -/
theorem carrier_levelLink_two {a b : N} (hab : a ≠ b) :
    (levelLink J ![a, b] (injective_pair hab)).carrier =
      {p : Circle × N | p.2 = a} ∪ {p : Circle × N | p.2 = b} := by
  rw [carrier_levelLink]
  ext p
  simp [Fin.exists_fin_two]

omit [IsManifold J ∞ N] [T2Space N] in
/-- A point of `Circle × N` is an interior point exactly when its second coordinate is an
interior point of `N`: the circle has no boundary. -/
theorem isInteriorPoint_iff (p : Circle × N) :
    ((𝓡 1).prod J).IsInteriorPoint p ↔ J.IsInteriorPoint p.2 := by
  have h := ModelWithCorners.interior_prod (I := 𝓡 1) (J := J) (M := Circle) (N := N)
  have h1 : p ∈ ((𝓡 1).prod J).interior (Circle × N) ↔ ((𝓡 1).prod J).IsInteriorPoint p :=
    Iff.rfl
  rw [← h1, h]
  simp [ModelWithCorners.interior, BoundarylessManifold.isInteriorPoint]

end Smooth

/-! ### Ambient isotopies -/

section Isotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A smooth family of diffeomorphisms starting at the identity is an ambient isotopy in the
topological sense: it moves every subset `A` to a subset ambient isotopic to `A`. -/
theorem ambientIsotopic_of_family (ψ : ℝ → M ≃ₘ⟮I, I⟯ M)
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => ψ p.1 p.2))
    (h0 : ψ 0 = Diffeomorph.refl I M ∞) (A : Set M) : Knot.AmbientIsotopic A (ψ 1 '' A) := by
  refine ⟨fun t => (ψ t).toHomeomorph, ?_, ?_, ?_⟩
  · exact hψ.continuous.comp (by fun_prop : Continuous fun p : unitInterval × M => ((p.1 : ℝ), p.2))
  · ext x
    simp [h0]
  · simp

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The family of diffeomorphisms `(z, x) ↦ (z, g t x)` of `Circle × N` induced by a family `g t`
of diffeomorphisms of `N`. -/
noncomputable def prodFamily (g : ℝ → N ≃ₘ⟮J, J⟯ N) (t : ℝ) :
    (Circle × N) ≃ₘ⟮(𝓡 1).prod J, (𝓡 1).prod J⟯ (Circle × N) :=
  (Diffeomorph.refl (𝓡 1) Circle ∞).prodCongr (g t)

@[simp]
theorem prodFamily_apply (g : ℝ → N ≃ₘ⟮J, J⟯ N) (t : ℝ) (p : Circle × N) :
    prodFamily g t p = (p.1, g t p.2) :=
  rfl

/-- The product family is jointly smooth if the family on `N` is. -/
theorem contMDiff_prodFamily {g : ℝ → N ≃ₘ⟮J, J⟯ N}
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ (fun p : ℝ × N => g p.1 p.2)) :
    ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod J)) ((𝓡 1).prod J) ∞
      (fun p : ℝ × (Circle × N) => prodFamily g p.1 p.2) := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod J)) (𝓡 1) ∞
      (fun p : ℝ × (Circle × N) => p.2.1) := contMDiff_fst.comp contMDiff_snd
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod J)) (𝓘(ℝ, ℝ).prod J) ∞
      (fun p : ℝ × (Circle × N) => (p.1, p.2.2)) :=
    contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd)
  exact h1.prodMk (hg.comp h2)

/-- The product family starts at the identity if the family on `N` does. -/
theorem prodFamily_zero {g : ℝ → N ≃ₘ⟮J, J⟯ N} (h0 : g 0 = Diffeomorph.refl J N ∞) :
    prodFamily g 0 = Diffeomorph.refl ((𝓡 1).prod J) (Circle × N) ∞ := by
  ext p
  · rfl
  · show g 0 p.2 = p.2
    rw [h0]
    rfl

/-- The product family moves the level circle at height `a` to the one at height `g t a`. -/
theorem prodFamily_image_level (g : ℝ → N ≃ₘ⟮J, J⟯ N) (t : ℝ) (a : N) :
    prodFamily g t '' {p : Circle × N | p.2 = a} = {p : Circle × N | p.2 = g t a} := by
  ext ⟨z, x⟩
  simp only [mem_image, mem_ofPred_eq, prodFamily_apply, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨w, y, rfl, rfl, rfl⟩
    rfl
  · intro h
    exact ⟨z, a, rfl, rfl, h.symm⟩

end Isotopy

section Families

/-- The rotations of the circle by the angles `t * θ`, a family of diffeomorphisms indexed by
the real numbers `t`. -/
noncomputable def rotation (θ t : ℝ) : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle where
  toEquiv := Equiv.mulLeft (Circle.exp (t * θ))
  contMDiff_toFun := contMDiff_mul_left
  contMDiff_invFun := contMDiff_mul_left

@[simp]
theorem rotation_apply (θ t : ℝ) (z : Circle) : rotation θ t z = Circle.exp (t * θ) * z :=
  rfl

/-- The rotations depend smoothly on the time. -/
theorem contMDiff_rotation (θ : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞ (fun p : ℝ × Circle => rotation θ p.1 p.2) := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Circle => p.1 * θ) :=
    (contDiff_id.mul contDiff_const).contMDiff.comp contMDiff_fst
  exact (contMDiff_circleExp.comp h1).mul contMDiff_snd

/-- The rotation at time `0` is the identity. -/
theorem rotation_zero (θ : ℝ) : rotation θ 0 = Diffeomorph.refl (𝓡 1) Circle ∞ := by
  ext z
  simp

end Families

/-! ### The torus and the compact annulus -/

section Torus

/-- The half circle from `1` to `-1`, as an embedded arc of the circle. -/
theorem isEmbedding_halfCircle :
    IsEmbedding (fun t : unitInterval => Circle.exp (Real.pi * t)) := by
  have hc : Continuous fun t : unitInterval => Circle.exp (Real.pi * t) := by fun_prop
  refine (hc.isClosedEmbedding ?_).isEmbedding
  intro s t h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h
  have hs := s.2
  have ht := t.2
  have hpi := Real.pi_pos
  have h1 : (s : ℝ) - t = 2 * m := by
    have : Real.pi * ((s : ℝ) - t) = Real.pi * (2 * m) := by linarith
    exact mul_left_cancel₀ hpi.ne' this
  have h2 : |(2 : ℝ) * m| ≤ 1 := by
    rw [← h1, abs_le]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have h3 : m = 0 := by
    by_contra hne
    have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    rw [abs_mul, abs_two] at h2
    linarith
  rw [h3] at h1
  exact Subtype.ext (by simpa [sub_eq_zero] using h1)

/-- The two meridians `Circle × {1}` and `Circle × {-1}` of the torus cobound an annulus. -/
theorem coboundAnnulus_torus_meridians :
    CoboundAnnulus {p : Circle × Circle | p.2 = 1} {p : Circle × Circle | p.2 = -1} := by
  have h := coboundAnnulus_levels (N := Circle) isEmbedding_halfCircle
  have e0 : Circle.exp (Real.pi * ((0 : unitInterval) : ℝ)) = 1 := by simp
  have e1 : Circle.exp (Real.pi * ((1 : unitInterval) : ℝ)) = -1 := by
    ext
    simp [Circle.coe_exp]
  simpa only [e0, e1] using h

/-- The longitude `{s} × Circle` of the torus, run once by `t ↦ (s, exp (i t))`, as a link with
one component. -/
noncomputable def longitudeLink (s : Circle) :
    Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1 where
  toFun _ t := (s, Circle.exp t)
  contMDiff' _ := contMDiff_const.prodMk contMDiff_circleExp
  periodic' _ t := by
    show (s, Circle.exp (t + 2 * Real.pi)) = (s, Circle.exp t)
    rw [Circle.periodic_exp t]
  mfderiv_ne_zero' _ t := by
    intro h0
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t :=
      (contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero
    have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (fun _ : ℝ => s) t := mdifferentiableAt_const
    rw [mfderiv_prodMk h2 h1] at h0
    apply Manifold.mfderiv_circleExp_ne_zero t
    refine ContinuousLinearMap.ext fun v => ?_
    exact congrArg
      (fun L : ℝ →L[ℝ] (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) => (L v).2) h0
  injective' i j u t h := by
    have h1 : Circle.exp u = Circle.exp t := congrArg Prod.snd h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h1
    exact ⟨Subsingleton.elim i j, m, by linarith⟩

/-- The component of the longitude link is the longitude `{s} × Circle`. -/
theorem range_longitudeLink (s : Circle) (i : Fin 1) :
    Set.range (longitudeLink s i) = {p : Circle × Circle | p.1 = s} := by
  ext ⟨z, x⟩
  constructor
  · rintro ⟨t, ht⟩
    exact (congrArg Prod.fst ht).symm
  · intro h
    obtain ⟨t, rfl⟩ := Circle.exp_surjective x
    exact ⟨t, Prod.ext h.symm rfl⟩

/-- The image of the longitude link is the longitude `{s} × Circle`. -/
theorem carrier_longitudeLink (s : Circle) :
    (longitudeLink s).carrier = {p : Circle × Circle | p.1 = s} := by
  simp only [Knot.Link.carrier, range_longitudeLink]
  ext p
  simp

/-- The longitude `{s} × Circle` of the torus is a primitive diagram. -/
theorem isPrimitiveDiagram_torus_longitude (s : Circle) :
    IsPrimitiveDiagram {p : Circle × Circle | p.1 = s} :=
  (CurveSystem.isSimpleClosedCurve_torus_fst_eq s).isPrimitiveDiagram fun h =>
    CurveSystem.not_isContractibleCurve_torus_fst_eq s h.isContractibleCurve

/-- The exchange of the two factors of the torus maps the meridian `Circle × {s}` onto the
longitude `{s} × Circle`. -/
theorem image_prodComm_torus_meridian (s : Circle) :
    Diffeomorph.prodComm (𝓡 1) (𝓡 1) Circle Circle ∞ '' {p : Circle × Circle | p.2 = s} =
      {p : Circle × Circle | p.1 = s} := by
  ext ⟨z, x⟩
  simp only [Diffeomorph.coe_prodComm, mem_image, mem_ofPred_eq, Prod.exists, Prod.swap_prod_mk,
    Prod.mk.injEq]
  constructor
  · rintro ⟨a, b, rfl, rfl, rfl⟩
    rfl
  · intro h
    exact ⟨x, z, h, rfl, rfl⟩

/-- No smooth ambient isotopy of the torus carries a meridian `Circle × {s}` onto a longitude
`{s'} × Circle`. -/
theorem image_torus_meridian_ne_longitude
    (ψ : ℝ → (Circle × Circle) ≃ₘ⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle))
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) ((𝓡 1).prod (𝓡 1)) ∞
      (fun p : ℝ × (Circle × Circle) => ψ p.1 p.2))
    (h0 : ψ 0 = Diffeomorph.refl ((𝓡 1).prod (𝓡 1)) (Circle × Circle) ∞) (s s' : Circle) :
    ψ 1 '' {p : Circle × Circle | p.2 = s} ≠ {p : Circle × Circle | p.1 = s'} := fun h =>
  CurveSystem.not_ambientIsotopic_torus_snd_eq_fst_eq s s' (h ▸ ambientIsotopic_of_family ψ hψ h0 _)

end Torus

section CompactAnnulus

/-- In the compact annulus `Circle × [0, 1]` the points of the circle at height `0` are not
interior points. -/
theorem not_isInteriorPoint_bot (z : Circle) :
    ¬ ((𝓡 1).prod (𝓡∂ 1)).IsInteriorPoint ((z, ⊥) : Circle × Icc (0 : ℝ) 1) := by
  rw [isInteriorPoint_iff, ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  exact not_not.mpr Icc_isBoundaryPoint_bot

end CompactAnnulus

/-! ### Round circles in an open subset of the plane -/

section Circles

variable {n : ℕ} (U : TopologicalSpace.Opens ℂ) (c : Fin n → ℂ) (r : Fin n → ℝ)
  (hr : ∀ i, 0 < r i) (hS : ∀ i, Metric.sphere (c i) (r i) ⊆ U)
  (hd : ∀ i j, i ≠ j → Disjoint (Metric.sphere (c i) (r i)) (Metric.sphere (c j) (r j)))

/-- Round circles in an open subset `U` of the plane, as a smooth link in `U`: the `i`-th
component runs once around the circle of centre `c i` and radius `r i > 0`.  The circles lie in
`U` and are pairwise disjoint. -/
noncomputable def circleLink : Knot.Link 𝓘(ℝ, ℂ) U n where
  toFun i t := ⟨c i + r i * Complex.exp (t * Complex.I), hS i (by
    simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos (hr i)])⟩
  contMDiff' i := by
    refine Skein.contMDiff_of_contDiff_coe ?_
    exact contDiff_const.add (contDiff_const.mul
      (Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)))
  periodic' i t := by
    refine Subtype.ext ?_
    change c i + r i * Complex.exp (((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I) = _
    rw [Complex.ofReal_add, add_mul]
    push_cast
    rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  mfderiv_ne_zero' i t := by
    have hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun t : ℝ =>
        (⟨c i + r i * Complex.exp (t * Complex.I), hS i (by
          simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos (hr i)])⟩ : U)) := by
      refine Skein.contMDiff_of_contDiff_coe ?_
      exact contDiff_const.add (contDiff_const.mul
        (Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)))
    refine Skein.mfderiv_ne_zero_of_hasDerivAt_coe (hc.mdifferentiableAt (by simp))
      (v := r i * (Complex.exp (t * Complex.I) * Complex.I)) ?_ ?_
    · have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
        simpa using ((hasDerivAt_id t).ofReal_comp).mul_const Complex.I
      exact ((h1.cexp).const_mul (r i : ℂ)).const_add (c i)
    · exact mul_ne_zero (Complex.ofReal_ne_zero.2 (hr i).ne')
        (mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero)
  injective' i j s t h := by
    have h' : c i + r i * Complex.exp (s * Complex.I) =
        c j + r j * Complex.exp (t * Complex.I) := congrArg Subtype.val h
    have hi : c i + r i * Complex.exp (s * Complex.I) ∈ Metric.sphere (c i) (r i) := by
      simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos (hr i)]
    have hj : c j + r j * Complex.exp (t * Complex.I) ∈ Metric.sphere (c j) (r j) := by
      simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos (hr j)]
    have hij : i = j := by
      by_contra hne
      exact Set.disjoint_left.1 (hd i j hne) hi (h' ▸ hj)
    subst hij
    refine ⟨rfl, ?_⟩
    have h2 : Complex.exp (s * Complex.I) = Complex.exp (t * Complex.I) :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hr i).ne') (add_left_cancel h')
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
    refine ⟨k, ?_⟩
    have h3 : ((s : ℂ) - t) * Complex.I = (k * (2 * Real.pi) : ℝ) * Complex.I := by
      push_cast
      rw [sub_mul, hk]
      ring
    have h4 := mul_right_cancel₀ Complex.I_ne_zero h3
    exact_mod_cast h4

/-- The image of the `i`-th component of the link of round circles is the `i`-th circle. -/
theorem range_circleLink (i : Fin n) :
    range (circleLink U c r hr hS hd i) = {x : U | (x : ℂ) ∈ Metric.sphere (c i) (r i)} := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    change c i + r i * Complex.exp (t * Complex.I) ∈ Metric.sphere (c i) (r i)
    simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos (hr i)]
  · intro hx
    have h1 : ‖(x : ℂ) - c i‖ = r i := mem_sphere_iff_norm.1 hx
    refine ⟨Complex.arg ((x : ℂ) - c i), Subtype.ext ?_⟩
    change c i + r i * Complex.exp (Complex.arg ((x : ℂ) - c i) * Complex.I) = x
    have h2 := Complex.norm_mul_exp_arg_mul_I ((x : ℂ) - c i)
    rw [h1] at h2
    rw [h2]
    ring

/-- The image of the link of round circles is the union of the circles. -/
theorem carrier_circleLink :
    (circleLink U c r hr hS hd).carrier =
      ⋃ i, {x : U | (x : ℂ) ∈ Metric.sphere (c i) (r i)} := by
  simp only [Knot.Link.carrier, range_circleLink]

/-- The link of round circles in `U` is a primitive diagram as soon as every one of the round
discs, and every closed region between two nested circles, contains a point outside `U`. -/
theorem isPrimitiveDiagram_carrier_circleLink
    (hdisc : ∀ i, ¬ Metric.closedBall (c i) (r i) ⊆ U)
    (hann : ∀ i j, i ≠ j → Metric.closedBall (c i) (r i) ⊆ Metric.ball (c j) (r j) →
      ¬ Metric.closedBall (c j) (r j) \ Metric.ball (c i) (r i) ⊆ U) :
    IsPrimitiveDiagram (circleLink U c r hr hS hd).carrier := by
  rw [carrier_circleLink]
  exact isPrimitiveDiagram_iUnion_sphere (U := (U : Set ℂ)) c r hr hS hd hdisc hann

end Circles

end Surface.LevelLink

/-! ### The components of a smooth link as curves -/

namespace Knot.Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- The image of a component of a link lies in the image of the link. -/
theorem range_subset_carrier (L : Knot.Link I M n) (i : Fin n) : range (L i) ⊆ L.carrier :=
  subset_iUnion (fun i => range (L i)) i

/-- Distinct components of a link have disjoint images. -/
theorem disjoint_range (L : Knot.Link I M n) {i j : Fin n} (hij : i ≠ j) :
    Disjoint (range (L i)) (range (L j)) := by
  rw [Set.disjoint_left]
  rintro x ⟨s, rfl⟩ ⟨t, ht⟩
  exact hij (L.injective ht.symm).1

/-- The image of a component of a link in a Hausdorff manifold is a simple closed curve. -/
theorem isSimpleClosedCurve_range [T2Space M] (L : Knot.Link I M n) (i : Fin n) :
    Surface.IsSimpleClosedCurve (range (L i)) := by
  have hc : Continuous (Manifold.circleDescent (L i)) :=
    (Manifold.contMDiff_circleDescent (L.contMDiff i) (L.periodic i)).continuous
  have hinj : Function.Injective (Manifold.circleDescent (L i)) :=
    Manifold.injective_circleDescent fun _ _ h => (L.injective h).2
  exact ⟨Manifold.circleDescent (L i), (hc.isClosedEmbedding hinj).isEmbedding,
    Manifold.range_circleDescent (L.periodic i)⟩

/-- If the image of a link is a multicurve, then no component bounds a disc. -/
theorem not_boundsDisk_range [T2Space M] (L : Knot.Link I M n)
    (h : Surface.IsMulticurve L.carrier) (i : Fin n) : ¬ Surface.BoundsDisk (range (L i)) := by
  obtain ⟨m, c, hc, hd, hC⟩ := h
  have hclosed : ∀ j, IsClosed (c j) := by
    intro j
    obtain ⟨γ, hγ, hr⟩ := (hc j).1
    rw [← hr]
    exact (isCompact_range hγ.continuous).isClosed
  have hS := L.isSimpleClosedCurve_range i
  obtain ⟨j, hj⟩ := Surface.Annulus.subset_of_subset_iUnion hclosed hd hS
    (hC ▸ L.range_subset_carrier i)
  rw [Surface.Annulus.eq_of_subset (hc j).1 hS hj]
  exact (hc j).2

/-- If the image of a link is a primitive diagram, then no two components cobound an annulus. -/
theorem not_coboundAnnulus_range [T2Space M] (L : Knot.Link I M n)
    (h : Surface.IsPrimitiveDiagram L.carrier) (i j : Fin n) :
    ¬ Surface.CoboundAnnulus (range (L i)) (range (L j)) :=
  h.2 _ _ (L.range_subset_carrier i) (L.range_subset_carrier j) (L.isSimpleClosedCurve_range i)
    (L.isSimpleClosedCurve_range j)

end Knot.Link
