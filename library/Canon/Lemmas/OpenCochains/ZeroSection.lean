/-
The zero section of a complex line bundle atlas, and the Gysin sequence of its bundle.
-/
import Canon.Lemmas.OpenCochains.Gysin
import Canon.Lemmas.OpenCochains.ThomClass
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.UnitInterval

/-!
# The zero section of a line bundle atlas

The charts of a line bundle atlas `A` of `q : W → B` agree on their zero points and commute with
multiplication by scalars, so they define the zero section and a deformation of `W` onto it along
the fibres.  With the Thom isomorphism this gives the Gysin sequence of the bundle.

## Main definitions

* `OpenCochains.LineAtlas.zeroSection`: the zero section.
* `OpenCochains.LineAtlas.euler`: the pull-back of the Thom class along it.

## Main results

* `OpenCochains.LineAtlas.zeroSection_comp_homotopic`: `W` deforms onto the zero section.
* `OpenCochains.LineAtlas.exists_gysinData`: a representative of the Thom class satisfying the
  hypotheses of the Gysin sequence, with Euler class `euler`.
-/

open Set AlgebraicTopology

namespace OpenCochains

variable {R : Type} [CommRing R] {B W : Type} [TopologicalSpace B] [TopologicalSpace W]
  {q : C(W, B)} {D : Set W} (A : LineAtlas q D)

namespace LineAtlas

/-- Scaling in one chart and in another agree. -/
theorem chart_smul_eq {i j : ℕ} {x : ↥(A.U i)} {y : ↥(A.U j)} {u v : ℂ}
    (h : (A.chart i (x, u)).1 = (A.chart j (y, v)).1) (t : ℂ) :
    (A.chart i (x, t * u)).1 = (A.chart j (y, t * v)).1 := by
  have hxy : x.1 = y.1 := by rw [← A.proj_chart i (x, u), h, A.proj_chart j (y, v)]
  obtain ⟨g, -, hg⟩ := A.change i j x.1 x.2 (hxy ▸ y.2)
  have hy : y = ⟨x.1, hxy ▸ y.2⟩ := Subtype.ext hxy.symm
  have hu : u = g * v := by
    have h' := h
    rw [hy, hg v] at h'
    exact congrArg Prod.snd ((A.chart i).injective (Subtype.ext h'))
  rw [hy, hg (t * v), hu, mul_left_comm]

/-- The zero section over a domain. -/
noncomputable def zeroOn (i : ℕ) : C(↥(A.U i), W) :=
  ⟨fun x => (A.chart i (x, 0)).1, by fun_prop⟩

/-- The zero sections over the domains agree. -/
theorem zeroOn_eq (i j : ℕ) (b : B) (hi : b ∈ A.U i) (hj : b ∈ A.U j) :
    A.zeroOn i ⟨b, hi⟩ = A.zeroOn j ⟨b, hj⟩ := by
  obtain ⟨g, -, hg⟩ := A.change i j b hi hj
  refine (Eq.trans (hg 0) ?_).symm
  rw [mul_zero]
  rfl

/-- Every point of the base has a neighbourhood among the domains. -/
theorem exists_mem_nhds (b : B) : ∃ i, A.U i ∈ nhds b :=
  let ⟨i, hi⟩ := mem_iUnion.1 (A.cover.symm ▸ mem_univ b : b ∈ ⋃ i, A.U i)
  ⟨i, (A.isOpen i).mem_nhds hi⟩

/-- The zero section. -/
noncomputable def zeroSection : C(B, W) :=
  ContinuousMap.liftCover A.U A.zeroOn A.zeroOn_eq A.exists_mem_nhds

/-- The zero section in a chart. -/
theorem zeroSection_apply (i : ℕ) (x : ↥(A.U i)) : A.zeroSection x.1 = A.zeroOn i x :=
  ContinuousMap.liftCover_coe (hφ := A.zeroOn_eq) (hS := A.exists_mem_nhds) x

/-- The zero section is a section. -/
theorem comp_zeroSection : q.comp A.zeroSection = ContinuousMap.id B := by
  ext b
  obtain ⟨i, hi⟩ := mem_iUnion.1 (A.cover.symm ▸ mem_univ b : b ∈ ⋃ i, A.U i)
  change q (A.zeroSection (⟨b, hi⟩ : ↥(A.U i)).1) = b
  rw [A.zeroSection_apply]
  exact A.proj_chart i _

/-- The parts of `[0, 1] × W` over the domains. -/
def cylinderCover (i : ℕ) : Set (unitInterval × W) :=
  Prod.snd ⁻¹' (q ⁻¹' A.U i)

/-- The scaling over a domain. -/
noncomputable def scaleOn (i : ℕ) : C(↥(A.cylinderCover i), W) :=
  ⟨fun p => (A.chart i (((A.chart i).symm ⟨p.1.2, p.2⟩).1,
    ((p.1.1 : ℝ) : ℂ) * ((A.chart i).symm ⟨p.1.2, p.2⟩).2)).1, by fun_prop⟩

/-- The scalings over the domains agree. -/
theorem scaleOn_eq (i j : ℕ) (p : unitInterval × W) (hi : p ∈ A.cylinderCover i)
    (hj : p ∈ A.cylinderCover j) : A.scaleOn i ⟨p, hi⟩ = A.scaleOn j ⟨p, hj⟩ :=
  A.chart_smul_eq (u := ((A.chart i).symm ⟨p.2, hi⟩).2) (v := ((A.chart j).symm ⟨p.2, hj⟩).2)
    (by simp only [Prod.mk.eta, Homeomorph.apply_symm_apply]) _

/-- Every point of the cylinder has a neighbourhood among the parts. -/
theorem exists_cylinder_mem_nhds (p : unitInterval × W) :
    ∃ i, A.cylinderCover i ∈ nhds p :=
  let ⟨i, hi⟩ := mem_iUnion.1 (A.cover.symm ▸ mem_univ (q p.2) : q p.2 ∈ ⋃ i, A.U i)
  ⟨i, (((A.isOpen i).preimage q.continuous).preimage continuous_snd).mem_nhds hi⟩

/-- Scaling along the fibres. -/
noncomputable def scale : C(unitInterval × W, W) :=
  ContinuousMap.liftCover A.cylinderCover A.scaleOn A.scaleOn_eq A.exists_cylinder_mem_nhds

/-- `W` deforms onto the zero section along the fibres. -/
theorem zeroSection_comp_homotopic :
    (A.zeroSection.comp q).Homotopic (ContinuousMap.id W) := by
  have key : ∀ (t : unitInterval) (w : W) (i : ℕ) (hi : w ∈ q ⁻¹' A.U i),
      A.scale (t, w) = A.scaleOn i ⟨(t, w), hi⟩ := fun t w i hi =>
    ContinuousMap.liftCover_coe (hφ := A.scaleOn_eq) (hS := A.exists_cylinder_mem_nhds)
      (⟨(t, w), hi⟩ : ↥(A.cylinderCover i))
  refine ⟨⟨A.scale, fun w => ?_, fun w => ?_⟩⟩ <;>
    obtain ⟨i, hi⟩ := mem_iUnion.1 (A.cover.symm ▸ mem_univ (q w) : q w ∈ ⋃ i, A.U i) <;>
    refine (key _ w i hi).trans ?_
  · have hb : ((A.chart i).symm ⟨w, hi⟩).1 = ⟨q w, hi⟩ := Subtype.ext (by
      rw [← A.proj_chart i, Homeomorph.apply_symm_apply])
    change (A.chart i (_, _)).1 = A.zeroSection (⟨q w, hi⟩ : ↥(A.U i)).1
    rw [A.zeroSection_apply, hb]
    simp [zeroOn]
  · simp [scaleOn]

variable (R) in
/-- The Euler class of the bundle: the pull-back of the Thom class along the zero section. -/
noncomputable def euler : singularCohomologyB R B R 2 :=
  eulerClass A.zeroSection (A.thomClass R).out

/-- Every representative of the Thom class has Euler class `euler`. -/
theorem eulerClass_zeroSection (η : relativeCocycles R W R D 2)
    (hη : (Submodule.Quotient.mk η : relativeCohomology R W R D 2) = A.thomClass R) :
    eulerClass A.zeroSection η = A.euler R := by
  rw [euler, eulerClass, eulerClass]
  refine congrArg _ (singularCohomologyB.mk_eq_mk_iff.2 ?_)
  obtain ⟨y, -, hy⟩ := mem_relativeCoboundaries_succ_iff.1
    ((relativeCohomology.mk_eq_mk_iff η (A.thomClass R).out).1
      (hη.trans (Quotient.out_eq _).symm))
  exact mem_singularCoboundaries_succ_iff.2 ⟨y, hy⟩

variable (R) in
/-- The Thom class has a representative for the Gysin sequence, with Euler class `euler`. -/
theorem exists_gysinData : ∃ η : relativeCocycles R W R D 2,
    (∀ n, (CochainSystem.cone (thomHom q η)).IsExactAt univ n) ∧
      eulerClass A.zeroSection η = A.euler R :=
  ⟨(A.thomClass R).out, fun n => A.isExactAt_cone_thomHom _ (Quotient.out_eq _) n, rfl⟩

end LineAtlas

end OpenCochains
