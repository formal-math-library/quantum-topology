/-
A fibration of the product of the 2-sphere and the circle with two exceptional fibres.
-/
import Canon.Lemmas.FurtherTheory.SeifertInvariants.Sections
import Canon.Lemmas.Links3.Seifert.ProductWinding
import Canon.Lemmas.Manifold3.SeifertFibred.Projection
import Canon.Lemmas.Manifold3.SeifertIsotopy.ExceptionalTube
import Canon.Lemmas.RiemannSurface.SphereCharts
import Canon.Lemmas.Surface.PuncturedPlaneSphere
import Canon.Lemmas.Topology.PlanarLocalDegree
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# A fibration of `S² × S¹` with two exceptional fibres

The circle turns the 2-sphere about an axis and at the same time the circle with double speed.  The
orbits in `S² × S¹` are the fibres of a Seifert fibration with the invariants
`(0; o, 0; (2, 1), (2, -1))`, whose exceptional fibres lie over the ends of the axis.

## Main definitions and results

* `Published3.SphereTwist.fibration`: the fibration.
* `Published3.SphereTwist.tube`: a fibred solid torus round one of the exceptional fibres.
* `Published3.SphereTwist.hasInvariants`: the invariants.
-/

open Manifold3 Metric Set Topology
open Canon.Models.RiemannSphereOnePoint (sphereInv sphereInvHomeomorph sphereInv_coe_of_ne
  sphereInv_zero sphereInv_sphereInv)
open scoped Manifold

noncomputable section

namespace Manifold3.IsTubeOver

variable {M B : Type*} [TopologicalSpace M] {Ψ : M → B} {k : ℤ} {n : ℕ} {φ : ℂ × Circle → M}
  {j : ℂ → B}

/-- The local model of the partition by point inverses around any point of a tube. -/
theorem exists_nhds_apply (h : IsTubeOver Ψ k n φ j) (a : ℂ × Circle) :
    ∃ (N : Set M) (p q : ℤ) (e : N ≃ₜ closedBall (0 : ℂ) 1 × Circle),
      N ∈ 𝓝ˢ {y | (Setoid.ker Ψ).r y (φ a)} ∧ (∀ a ∈ N, ∀ b, (Setoid.ker Ψ).r a b → b ∈ N) ∧
        IsCoprime p q ∧ q ≠ 0 ∧
        ∀ a b : N, (Setoid.ker Ψ).r a b ↔ (fibredSolidTorus p q).r (e a) (e b) := by
  have hR : 0 < ‖a.1‖ + 1 := by positivity
  set R := ‖a.1‖ + 1
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  let f : closedBall (0 : ℂ) 1 × Circle → M := fun u => φ ((R : ℂ) * u.1, u.2)
  have hf : IsEmbedding f := h.isOpenEmbedding.isEmbedding.comp
    (((Homeomorph.mulLeft₀ (R : ℂ) hR0).isEmbedding.comp IsEmbedding.subtypeVal).prodMap .id)
  refine ⟨range f, k, n, hf.toHomeomorph.symm, ?_, ?_, h.isCoprime,
    Int.natCast_ne_zero.2 h.ne_zero, ?_⟩
  · refine mem_nhdsSet_iff_exists.2 ⟨φ '' {b | ‖b.1‖ < R},
      h.isOpenEmbedding.isOpenMap _ (isOpen_lt continuous_fst.norm continuous_const), ?_, ?_⟩
    · intro y hy
      obtain ⟨θ, rfl⟩ := (h.eq_iff a y).1 (show Ψ y = Ψ (φ a) from hy).symm
      exact mem_image_of_mem φ (by simp [tubeAct, R, Circle.norm_coe])
    · rintro _ ⟨b, hb, rfl⟩
      have hn : ‖(R : ℂ)⁻¹ * b.1‖ ≤ 1 := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR.le, inv_mul_le_iff₀ hR,
          mul_one]
        exact le_of_lt hb
      exact ⟨(⟨_, mem_closedBall_zero_iff.2 hn⟩, b.2),
        congrArg φ (Prod.ext (mul_inv_cancel_left₀ hR0 b.1) rfl)⟩
  · rintro _ ⟨u, rfl⟩ b hb
    obtain ⟨θ, rfl⟩ := (h.eq_iff _ _).1 hb
    exact ⟨solidTorusAct k n θ u, congrArg φ (Prod.ext
      (by simp [tubeAct, solidTorusAct_fst, mul_left_comm]) (by simp [tubeAct, solidTorusAct_snd]))⟩
  · rintro ⟨_, ⟨u, rfl⟩⟩ ⟨_, ⟨v, rfl⟩⟩
    have hs' : ∀ u, hf.toHomeomorph.symm ⟨f u, mem_range_self u⟩ = u := fun u =>
      hf.toHomeomorph.symm_apply_apply u
    rw [hs', hs', fibredSolidTorus_rel_iff]
    refine (h.eq_iff _ _).trans (exists_congr fun θ => ?_)
    rw [h.isOpenEmbedding.injective.eq_iff, Prod.ext_iff, Prod.ext_iff]
    simp only [tubeAct, solidTorusAct_fst, solidTorusAct_snd, Subtype.ext_iff, zpow_natCast]
    rw [mul_left_comm, mul_right_inj' hR0]

end Manifold3.IsTubeOver

namespace Published3.SphereTwist

open SphereProduct FurtherNotions.SphereCircle

attribute [local instance] HeegaardFloer.SphereCircleModel.chartedSpace
  HeegaardFloer.SphereCircleModel.isManifold

/-- The 2-sphere as the Riemann sphere. -/
def toSphere : OnePoint ℂ ≃ₜ S2 := onePointEquivSphereOfFinrankEq (by simp)

/-- The value that the points of one orbit have in common: `z² / w` at `(z, w)`. -/
def value (y : S2 × Circle) : OnePoint ℂ :=
  (toSphere.symm y.1).map fun z => z ^ 2 * ((y.2⁻¹ : Circle) : ℂ)

/-- The open solid torus over the sphere without its point at infinity. -/
def innerMap (a : ℂ × Circle) : S2 × Circle := (toSphere a.1, a.2)

/-- The open solid torus over the sphere without its origin. -/
def outerMap (a : ℂ × Circle) : S2 × Circle := (toSphere (sphereInv a.1), a.2)

/-- The value on the inner solid torus. -/
theorem value_innerMap (a : ℂ × Circle) : value (innerMap a) = tubeProj 1 2 a := by
  simp [value, innerMap, tubeProj]

/-- The two solid tori overlap off their cores. -/
theorem outerMap_eq {a : ℂ × Circle} (ha : a.1 ≠ 0) : outerMap a = innerMap (a.1⁻¹, a.2) := by
  simp [outerMap, innerMap, sphereInv_coe_of_ne ha]

/-- The value on the outer solid torus. -/
theorem value_outerMap (a : ℂ × Circle) : value (outerMap a) = sphereInv (tubeProj (-1) 2 a) := by
  by_cases ha : a.1 = 0
  · simp [value, outerMap, tubeProj, ha]
  · rw [outerMap_eq ha, value_innerMap, sphereInv_coe_of_ne (by simp [tubeProj, ha])]
    simp [tubeProj, mul_comm]

/-- The inner solid torus is an open tube. -/
theorem isTubeOver_innerMap : IsTubeOver value 1 2 innerMap (↑) where
  isOpenEmbedding := (toSphere.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe).prodMap .id
  isCoprime := isCoprime_one_left
  ne_zero := two_ne_zero
  injective := OnePoint.coe_injective
  apply_eq := value_innerMap
  mem_range y ζ hy := by
    obtain ⟨x, w⟩ := y
    obtain ⟨x, rfl⟩ := toSphere.surjective x
    induction x using OnePoint.rec with
    | infty => simp [value] at hy
    | coe z => exact ⟨(z, w), rfl⟩

/-- The outer solid torus is an open tube. -/
theorem isTubeOver_outerMap : IsTubeOver value (-1) 2 outerMap (sphereInv ∘ (↑)) where
  isOpenEmbedding := ((toSphere.isOpenEmbedding.comp sphereInvHomeomorph.isOpenEmbedding).comp
    OnePoint.isOpenEmbedding_coe).prodMap .id
  isCoprime := isCoprime_one_left.neg_left
  ne_zero := two_ne_zero
  injective := sphereInvHomeomorph.injective.comp OnePoint.coe_injective
  apply_eq := value_outerMap
  mem_range y ζ hy := by
    obtain ⟨x, w⟩ := y
    obtain ⟨x, rfl⟩ := (sphereInvHomeomorph.trans toSphere).surjective x
    induction x using OnePoint.rec with
    | infty =>
      have h0 : sphereInv (sphereInv ζ) = sphereInv ((0 : ℂ) : OnePoint ℂ) :=
        congrArg sphereInv (hy.symm.trans (by simp [value, sphereInvHomeomorph]))
      rw [sphereInv_sphereInv, sphereInv_zero] at h0
      exact (OnePoint.coe_ne_infty ζ h0).elim
    | coe z => exact ⟨(z, w), rfl⟩

/-- Every point lies in one of the two solid tori. -/
theorem exists_innerMap_or (y : S2 × Circle) :
    (∃ a, y = innerMap a) ∨ ∃ w, y = outerMap (0, w) := by
  obtain ⟨x, w⟩ := y
  obtain ⟨x, rfl⟩ := toSphere.surjective x
  induction x using OnePoint.rec with
  | infty => exact Or.inr ⟨w, by simp [outerMap]⟩
  | coe z => exact Or.inl ⟨(z, w), rfl⟩

/-- The **fibration** of the product of the 2-sphere and the circle by the orbits. -/
def fibration : SeifertFibration (S2 × Circle) :=
  .ofLocalModels FurtherNotions.SphereCircle.fibration.isOrientableManifold (Setoid.ker value)
    fun y => by
      rcases exists_innerMap_or y with ⟨a, rfl⟩ | ⟨w, rfl⟩
      · exact isTubeOver_innerMap.exists_nhds_apply a
      · exact isTubeOver_outerMap.exists_nhds_apply (0, w)

/-- The inner solid torus as a tube of the fibration. -/
theorem isTube_innerMap : fibration.IsTube 1 2 innerMap := isTubeOver_innerMap.isTube rfl

/-- The outer solid torus as a tube of the fibration. -/
theorem isTube_outerMap : fibration.IsTube (-1) 2 outerMap := isTubeOver_outerMap.isTube rfl

/-- The value is continuous. -/
theorem continuous_value : Continuous value := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  rcases exists_innerMap_or y with ⟨a, rfl⟩ | ⟨w, rfl⟩
  · refine isTube_innerMap.isOpenEmbedding.continuousAt_iff.1 ?_
    rw [show value ∘ innerMap = (↑) ∘ tubeProj 1 2 from funext value_innerMap]
    exact (OnePoint.continuous_coe.comp continuous_tubeProj).continuousAt
  · refine isTube_outerMap.isOpenEmbedding.continuousAt_iff.1 ?_
    rw [show value ∘ outerMap = sphereInv ∘ (↑) ∘ tubeProj (-1) 2 from funext value_outerMap]
    exact (sphereInvHomeomorph.continuous.comp
      (OnePoint.continuous_coe.comp continuous_tubeProj)).continuousAt

/-- Every value is taken. -/
theorem value_surjective : Function.Surjective value := fun ζ => by
  induction ζ using OnePoint.rec with
  | infty => exact ⟨outerMap (0, 1), by simp [value_outerMap, tubeProj]⟩
  | coe ζ =>
    obtain ⟨a, rfl⟩ := tubeProj_surjective (p := 1) two_ne_zero ζ
    exact ⟨innerMap a, value_innerMap a⟩

/-- The space of fibres is the Riemann sphere. -/
def baseHomeomorph : Quotient fibration.fibres ≃ₜ OnePoint ℂ :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (Quotient.lift value fun _ _ h => h)
      ⟨fun a b => Quotient.inductionOn₂ a b fun _ _ h => Quotient.sound h,
        fun ζ => let ⟨y, hy⟩ := value_surjective ζ; ⟨Quotient.mk _ y, hy⟩⟩)
    (continuous_value.quotient_lift _)

/-- The point of the Riemann sphere under a fibre. -/
theorem baseHomeomorph_symm_value (y : S2 × Circle) :
    baseHomeomorph.symm (value y) = fibration.fibreMk y :=
  baseHomeomorph.symm_apply_apply (fibration.fibreMk y)

/-- The chart of the space of fibres under the inner solid torus. -/
def innerChart (v : ℂ) : Quotient fibration.fibres := baseHomeomorph.symm v

/-- The chart of the space of fibres under the outer solid torus. -/
def outerChart (v : ℂ) : Quotient fibration.fibres := baseHomeomorph.symm (sphereInv v)

/-- The inner solid torus lies over its chart. -/
theorem isTubeChart_inner : fibration.IsTubeChart 1 2 innerMap innerChart :=
  ⟨isTube_innerMap, baseHomeomorph.symm.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe,
    fun a => by rw [← baseHomeomorph_symm_value, value_innerMap]; rfl⟩

/-- The outer solid torus lies over its chart. -/
theorem isTubeChart_outer : fibration.IsTubeChart (-1) 2 outerMap outerChart :=
  ⟨isTube_outerMap, (baseHomeomorph.symm.isOpenEmbedding.comp
    sphereInvHomeomorph.isOpenEmbedding).comp OnePoint.isOpenEmbedding_coe,
    fun a => by rw [← baseHomeomorph_symm_value, value_outerMap]; rfl⟩

/-- The two charts overlap off their origins. -/
theorem outerChart_eq {v : ℂ} (hv : v ≠ 0) : outerChart v = innerChart v⁻¹ := by
  rw [outerChart, sphereInv_coe_of_ne hv, innerChart]

/-- A section over the sphere without the two ends of the axis. -/
def twistSection : Quotient fibration.fibres → S2 × Circle :=
  innerMap ∘ tubeSectionPoint 2 0 (-1) ∘
    (isTubeChart_inner.isOpenEmbedding.toOpenPartialHomeomorph innerChart).symm

/-- The section in the inner chart. -/
theorem twistSection_innerChart (v : ℂ) :
    twistSection (innerChart v) = innerMap (tubeSectionPoint 2 0 (-1) v) :=
  congrArg (fun v => innerMap (tubeSectionPoint 2 0 (-1) v))
    (isTubeChart_inner.isOpenEmbedding.toOpenPartialHomeomorph_left_inv (f := innerChart))

/-- The section in the outer chart. -/
theorem twistSection_outerChart {v : ℂ} (hv : v ≠ 0) :
    twistSection (outerChart v) = outerMap (tubeSectionPoint 2 0 1 v) := by
  have hn : ‖v‖ ^ ((2 : ℕ) : ℝ)⁻¹ ≠ 0 := (Real.rpow_pos_of_pos (norm_pos_iff.2 hv) _).ne'
  rw [outerChart_eq hv, twistSection_innerChart, outerMap_eq (by simpa [tubeSectionPoint] using hn)]
  refine congrArg innerMap (Prod.ext ?_ ?_)
  · simp [tubeSectionPoint, Real.inv_rpow]
  · have hd : Jordan.dir v⁻¹ = (Jordan.dir v)⁻¹ := by
      rw [← Jordan.dir_ofReal_mul (inv_pos.2 (norm_pos_iff.2 hv)) (Jordan.dir v)⁻¹]
      refine congrArg Jordan.dir ?_
      rw [Complex.ofReal_inv, Circle.coe_inv, ← mul_inv, Jordan.norm_mul_dir hv]
    simp [tubeSectionPoint, hd]

open scoped Classical in
/-- The fibres over the ends of the axis. -/
def poles : Finset (Quotient fibration.fibres) := {innerChart 0, outerChart 0}

/-- The ends of the axis are different. -/
theorem innerChart_ne_outerChart : innerChart 0 ≠ outerChart 0 := fun h => by
  have := baseHomeomorph.symm.injective h
  simp at this

/-- A point off the ends of the axis lies in the inner chart. -/
theorem exists_innerChart {b : Quotient fibration.fibres} (hb : b ∉ poles) :
    ∃ v, v ≠ 0 ∧ innerChart v = b := by
  obtain ⟨ζ, rfl⟩ := baseHomeomorph.symm.surjective b
  induction ζ using OnePoint.rec with
  | infty => exact (hb (by simp [poles, outerChart])).elim
  | coe v => exact ⟨v, by rintro rfl; exact hb (by simp [poles, innerChart]), rfl⟩

/-- The section is a section off the ends of the axis. -/
theorem isSectionOn_twistSection : fibration.IsSectionOn univ poles twistSection := by
  have h := isTube_innerMap.isSectionOn_model isTubeChart_inner.isOpenEmbedding
    isTubeChart_inner.fibreMk_eq (a := 0) (c := -1) (by norm_num)
  have hsub : univ \ (poles : Set _) ⊆ range innerChart \ {innerChart 0} := fun b hb => by
    obtain ⟨v, hv, rfl⟩ := exists_innerChart hb.2
    exact ⟨mem_range_self v, fun h => hv (isTubeChart_inner.isOpenEmbedding.injective h)⟩
  exact ⟨poles.finite_toSet, h.continuousOn.mono hsub, fun b hb => h.fibreMk_eq b (hsub hb)⟩

/-- The fibres over the ends of the axis are the exceptional ones. -/
theorem mem_regularPart_iff (b : Quotient fibration.fibres) :
    b ∈ fibration.regularPart ↔ b ∉ poles := by
  constructor
  · intro hb h
    have hc : b = innerChart 0 ∨ b = outerChart 0 := by simpa [poles] using h
    have hi : fibration.fibreMk (innerMap ((1 : ℝ) * 0, 1)) = innerChart 0 := by
      rw [← isTubeChart_inner.fibreMk_eq]
      simp [tubeProj]
    have ho : fibration.fibreMk (outerMap ((1 : ℝ) * 0, 1)) = outerChart 0 := by
      rw [← isTubeChart_outer.fibreMk_eq]
      simp [tubeProj]
    rcases hc with rfl | rfl
    · exact (isTube_innerMap.toFibredTube one_pos).not_mem_regularPart le_rfl (hi ▸ hb)
    · exact (isTube_outerMap.toFibredTube one_pos).not_mem_regularPart le_rfl (ho ▸ hb)
  · intro hb
    obtain ⟨v, hv, rfl⟩ := exists_innerChart hb
    obtain ⟨a, rfl⟩ := tubeProj_surjective (p := 1) two_ne_zero v
    rw [isTubeChart_inner.fibreMk_eq]
    exact isTube_innerMap.mem_regularPart_of_ne_zero fun h =>
      hv ((tubeProj_eq_zero_iff two_ne_zero).2 h)

variable {o : Manifold.Orientation (𝓡 3) (S2 × Circle)}

/-- If the inner solid torus is positive, so is the outer one. -/
theorem isPositiveAt_outerMap (h : IsPositiveAt o innerMap (0, 1)) :
    IsPositiveAt o outerMap (0, 1) := by
  let Z : ℂ × Circle → ℂ × Circle := fun a => (a.1⁻¹, a.2)
  have hd : IsOrientationPreservingAt (fun v : ℂ => (1 + v)⁻¹ - 1) 0 := by
    have h0 : (1 + (0 : ℂ)) ≠ 0 := by simp
    refine Complex.isOrientationPreservingAt_of_hasDerivAt
      ((((hasDerivAt_id (0 : ℂ)).const_add 1).inv h0).sub_const 1) (by simp) ?_
    filter_upwards [(by fun_prop : ContinuousAt (fun v : ℂ => 1 + v) 0).eventually_ne h0] with v hv
    fun_prop (disch := exact hv)
  have h1 : IsPositiveAt o (innerMap ∘ Z) (1, 1) :=
    IsPositiveAt.comp_cover (f := Prod.map (fun v : ℂ => (1 + v)⁻¹ - 1) id)
      (isTube_innerMap.isPositiveAt_of_isPositiveAt h _) (Prod.ext (by simp) rfl)
      (Filter.Eventually.of_forall fun v => by simp [Z, coverMap]) (hd.prodMap_id 0)
  refine isTube_outerMap.isPositiveAt_of_isPositiveAt (h1.congr ?_) _
  filter_upwards [continuousAt_fst.eventually_ne (one_ne_zero (α := ℂ))] with a ha
  exact (outerMap_eq ha).symm

/-- The invariants, for an orientation for which the inner solid torus is positive. -/
theorem hasInvariants_of_isPositiveAt (h : IsPositiveAt o innerMap (0, 1)) :
    fibration.HasInvariants o ⟨0, true, 0, {(2, 1), (2, -1)}⟩ := by
  have h0 : fibration.sectionIndex o twistSection (innerChart 0) = -1 :=
    (isTubeChart_inner.hasIndex_of_model h (a := 0) (by norm_num)
      (Filter.Eventually.of_forall fun v => twistSection_innerChart v)).sectionIndex_eq
  have h1 : fibration.sectionIndex o twistSection (outerChart 0) = 1 :=
    (isTubeChart_outer.hasIndex_of_model (isPositiveAt_outerMap h) (a := 0) (by norm_num)
      (eventually_mem_nhdsWithin.mono fun v hv => twistSection_outerChart hv)).sectionIndex_eq
  have h2 : ∑ᶠ b ∈ fibration.regularPart, fibration.sectionIndex o twistSection b = 0 :=
    finsum_mem_eq_zero_of_forall_eq_zero fun b hb => SeifertFibration.sectionIndex_eq_zero
      isSectionOn_twistSection ((mem_regularPart_iff b).1 hb)
  have hB : Surface.IsOfType (Quotient fibration.fibres) 0 0 0 :=
    Surface.isOfType_onePoint_complex.of_homeomorph baseHomeomorph.symm
  have : SimplyConnectedSpace S2 := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have h3 := SeifertFibration.hasInvariants_of_isSectionOn (o := o) (E := poles)
    mem_regularPart_iff (m := fun _ => 2) (fun b hb => ?_) isSectionOn_twistSection (ε := true) hB
  · rw [h2, neg_zero] at h3
    convert h3
    classical
    rw [poles, Finset.insert_val_of_notMem (by simpa using innerChart_ne_outerChart),
      Multiset.map_cons, h0, Finset.singleton_val, Multiset.map_singleton, h1, neg_neg]
    rfl
  · have hc : b = innerChart 0 ∨ b = outerChart 0 := by simpa [poles] using hb
    rcases hc with rfl | rfl
    · exact ⟨_, _, _, isTubeChart_inner, rfl⟩
    · exact ⟨_, _, _, isTubeChart_outer, rfl⟩

/-- **The invariants of the fibration**, the same for both orientations. -/
theorem hasInvariants (o : Manifold.Orientation (𝓡 3) (S2 × Circle)) :
    fibration.HasInvariants o ⟨0, true, 0, {(2, 1), (2, -1)}⟩ := by
  by_cases h : IsPositiveAt o innerMap (0, 1)
  · exact hasInvariants_of_isPositiveAt h
  · have h1 := (hasInvariants_of_isPositiveAt ((isPositiveAt_neg_iff_not isOpen_univ
      isTube_innerMap.isOpenEmbedding.continuous.continuousOn
      isTube_innerMap.isOpenEmbedding.injective.injOn (mem_univ _)).2 h)).neg
    rw [Manifold.Orientation.neg_neg] at h1
    exact Multiset.pair_comm ((2, 1) : ℕ × ℤ) (2, -1) ▸ h1

/-! ### An exceptional fibre -/

/-- A fibred solid torus round one of the exceptional fibres. -/
def tube : fibration.FibredTube := isTube_innerMap.toFibredTube one_pos

/-- Its core lies over one end of the axis. -/
theorem core_tube : tube.core = {y | y.1 = toSphere ((0 : ℂ) : OnePoint ℂ)} := by
  ext y
  constructor
  · rintro ⟨a, ha : (a.1 : ℂ) = 0, rfl⟩
    exact congrArg (fun z : ℂ => toSphere (z : OnePoint ℂ)) (by rw [ha, mul_zero])
  · rintro (hy : y.1 = _)
    exact ⟨(⟨0, by simp⟩, y.2), rfl, Prod.ext
      ((congrArg (fun z : ℂ => toSphere (z : OnePoint ℂ)) (mul_zero _)).trans hy.symm) rfl⟩

open Seifert

/-- The winding numbers of the standard generators. -/
def generatorValue : Option (Generator 0 2 true) → Multiplicative ℤ
  | none => Multiplicative.ofAdd 2
  | some (.a i) => Multiplicative.ofAdd (![-1, 1] i)
  | some _ => 1

/-- The relators of the invariants are trivial in the integers. -/
theorem lift_relator {w : FreeGroup (Option (Generator 0 2 true))}
    (hw : w ∈ seifertRelators true 0 0 ![(2, 1), (2, -1)]) :
    FreeGroup.lift generatorValue w = 1 := by
  rcases hw with rfl | ⟨i | i | i, rfl⟩ | ⟨i, rfl⟩
  · simp [orbifoldWord, generatorValue]
  · simp [Generator.sign]
  · exact i.elim0
  · exact i.elim0
  · fin_cases i <;> simp [generatorValue] <;> rfl

/-- The relations of the presentation. -/
theorem relations : (PresentedGroup.of (some (.a 0)) *
      PresentedGroup.of (some (.a 1)) : SeifertGroup true 0 0 ![(2, 1), (2, -1)]) = 1 ∧
    (PresentedGroup.of (some (.a 1)) : SeifertGroup true 0 0 ![(2, 1), (2, -1)]) ^ 2 =
      PresentedGroup.of none := by
  have hl := PresentedGroup.one_of_mem (rels := seifertRelators true 0 0 ![(2, 1), (2, -1)])
    (Set.mem_insert _ _)
  have hc := PresentedGroup.one_of_mem (rels := seifertRelators true 0 0 ![(2, 1), (2, -1)])
    (Set.mem_insert_of_mem _ (Or.inr ⟨1, rfl⟩))
  constructor
  · simpa [orbifoldWord, PresentedGroup.of] using hl
  · exact mul_inv_eq_one.1 (by simpa [PresentedGroup.of] using hc)

/-- The invariants present the group of the integers. -/
def groupEquiv : SeifertGroup true 0 0 ![(2, 1), (2, -1)] ≃* Multiplicative ℤ :=
  MonoidHom.toMulEquiv (PresentedGroup.toGroup fun _ hw => lift_relator hw)
    (zpowersHom _ (PresentedGroup.of (some (.a 1))))
    (PresentedGroup.ext fun x => by
      rcases x with _ | i | i | i
      · simp only [MonoidHom.comp_apply, PresentedGroup.toGroup.of, generatorValue]
        exact relations.2
      · simp only [MonoidHom.comp_apply, PresentedGroup.toGroup.of, generatorValue]
        fin_cases i
        · exact (zpow_neg_one (PresentedGroup.of (some (.a 1)) :
            SeifertGroup true 0 0 ![(2, 1), (2, -1)])).trans
              (eq_inv_of_mul_eq_one_left relations.1).symm
        · exact zpow_one (PresentedGroup.of (some (.a 1)) :
            SeifertGroup true 0 0 ![(2, 1), (2, -1)])
      all_goals exact i.elim0)
    (MonoidHom.ext_mint (by simp [generatorValue]))

/-- The standard generators have these winding numbers. -/
theorem groupEquiv_of (x : Option (Generator 0 2 true)) :
    groupEquiv (PresentedGroup.of x) = generatorValue x :=
  PresentedGroup.toGroup.of fun _ hw => lift_relator hw

end Published3.SphereTwist
