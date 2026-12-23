/-
The level torus of the three-torus, and surfaces in one summand of a disjoint union.
-/
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.Manifold3.ClopenPiece
import Canon.Lemmas.Manifold3.IncompressibleExclusions
import Canon.Lemmas.Manifold3.WeakReducibilityModels
import Canon.Lemmas.Surface.TorusType
import Canon.Surface.Basic
import Canon.TopManifold.Submanifold
import Mathlib.Analysis.Complex.Circle

/-!
# The level torus of the three-torus

The torus on which the last coordinate of the flat three-torus vanishes is a smooth slice and
satisfies the loop condition of incompressibility.  Both properties survive when the three-torus
becomes a summand of a disjoint union.
-/

namespace Manifold3.WeakReducibilityTest

open Set Metric Topology Filter
open scoped Manifold ContDiff

open Manifold (FlatTorus)

/-- The torus `q 2 = 0` in the three-torus. -/
def levelSlice : Set (FlatTorus 3) := {q | q 2 = 0}

/-- The circle of length one as the unit circle. -/
noncomputable def toCircle : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero

/-- The three-torus as a product of circles. -/
noncomputable def coords : FlatTorus 3 ≃ₜ (Circle × Circle) × Circle where
  toFun q := ((toCircle (q 0), toCircle (q 1)), toCircle (q 2))
  invFun x := (![toCircle.symm x.1.1, toCircle.symm x.1.2, toCircle.symm x.2] :
    Fin 3 → AddCircle (1 : ℝ))
  left_inv q := by
    funext i
    fin_cases i <;> exact toCircle.symm_apply_apply _
  right_inv x := by simp
  continuous_toFun := by
    have h : ∀ i : Fin 3, Continuous fun q : FlatTorus 3 => toCircle (q i) := fun i =>
      toCircle.continuous.comp (continuous_apply (A := fun _ : Fin 3 => AddCircle (1 : ℝ)) i)
    exact ((h 0).prodMk (h 1)).prodMk (h 2)
  continuous_invFun := by
    refine continuous_pi (A := fun _ : Fin 3 => AddCircle (1 : ℝ)) fun i => ?_
    fin_cases i
    · exact toCircle.symm.continuous.comp (continuous_fst.comp continuous_fst)
    · exact toCircle.symm.continuous.comp (continuous_snd.comp continuous_fst)
    · exact toCircle.symm.continuous.comp continuous_snd

/-- The last coordinate. -/
theorem coords_snd (q : FlatTorus 3) : (coords q).2 = toCircle (q 2) := by
  show (coords.toEquiv q).2 = _
  with_unfolding_all rfl

/-- The points of the slice in coordinates. -/
theorem mem_levelSlice_coords (x : Circle × Circle) : coords.symm (x, toCircle 0) ∈ levelSlice := by
  refine toCircle.injective ?_
  rw [← coords_snd, coords.apply_symm_apply]

/-- The slice is a torus. -/
noncomputable def sliceCoords : ↥levelSlice ≃ₜ Circle × Circle where
  toFun q := (coords q.1).1
  invFun x := ⟨coords.symm (x, toCircle 0), mem_levelSlice_coords x⟩
  left_inv q := Subtype.ext (by
    have h : coords q.1 = ((coords q.1).1, toCircle 0) :=
      Prod.ext rfl ((coords_snd q.1).trans (congrArg toCircle q.2))
    exact (congrArg coords.symm h.symm).trans (coords.symm_apply_apply _))
  right_inv x := by simp
  continuous_toFun := continuous_fst.comp (coords.continuous.comp continuous_subtype_val)
  continuous_invFun :=
    (coords.symm.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk
      mem_levelSlice_coords

/-- Near each of its points the level torus is a coordinate plane. -/
theorem exists_chart_levelSlice {q : FlatTorus 3} (hq : q ∈ levelSlice) :
    ∃ Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) (FlatTorus 3) (EuclideanSpace ℝ (Fin 3)) ∞,
      q ∈ Φ.source ∧ Φ '' (Φ.source ∩ levelSlice) = Φ.target ∩ TopManifold.coordPlane 3 2 := by
  set x : E3 := !₂[Manifold.FlatTorus.lift q 0, Manifold.FlatTorus.lift q 1, 0]
  have hxq : Manifold.FlatTorus.proj x = q := by
    funext i
    fin_cases i
    · exact congrFun (Manifold.FlatTorus.proj_lift q) 0
    · exact congrFun (Manifold.FlatTorus.proj_lift q) 1
    · simpa [Manifold.FlatTorus.proj, x] using hq.symm
  obtain ⟨Φ, hxΦ, heq⟩ := Manifold.FlatTorus.isLocalDiffeomorph_proj (d := 3) ∞ x
  have hopen : IsOpen {y : E3 | |y 2| < 1 / 2} := isOpen_lt (by fun_prop) continuous_const
  refine ⟨⟨(Φ.toOpenPartialHomeomorph.restrOpen _ hopen).symm.toPartialEquiv,
    (Φ.toOpenPartialHomeomorph.restrOpen _ hopen).open_target,
    (Φ.toOpenPartialHomeomorph.restrOpen _ hopen).open_source,
    Φ.contMDiffOn_invFun.mono inter_subset_left, Φ.contMDiffOn_toFun.mono inter_subset_left⟩,
    ?_, ?_⟩
  · have h := (Φ.toOpenPartialHomeomorph.restrOpen _ hopen).map_source (x := x)
      ⟨hxΦ, show |x 2| < 1 / 2 by simp [x]⟩
    have hx : Φ x = q := (heq hxΦ).symm.trans hxq
    show q ∈ (Φ.toOpenPartialHomeomorph.restrOpen _ hopen).target
    rw [← hx]
    exact h
  · ext y
    have hplane : ∀ z : E3, |z 2| < 1 / 2 → z ∈ Φ.source →
        (Φ z ∈ levelSlice ↔ z ∈ TopManifold.coordPlane 3 2) := by
      intro z hz hzs
      rw [← heq hzs]
      show ((z 2 : ℝ) : AddCircle (1 : ℝ)) = 0 ↔ _
      rw [AddCircle.coe_eq_zero_iff]
      constructor
      · rintro ⟨n, hn⟩ j hj
        have : j = 2 := Fin.ext (by have := j.2; simp only [Fin.val_two]; omega)
        subst this
        simp only [zsmul_eq_mul, mul_one] at hn
        rw [← hn] at hz ⊢
        have h1 : |(n : ℝ)| < 1 := hz.trans_le (by norm_num)
        have : |n| < 1 := by exact_mod_cast h1
        simp [Int.abs_lt_one_iff.1 this]
      · intro h
        exact ⟨0, by simpa using (h 2 le_rfl).symm⟩
    constructor
    · rintro ⟨p, ⟨hp, hpS⟩, rfl⟩
      have hz := (Φ.toOpenPartialHomeomorph.restrOpen _ hopen).map_target hp
      refine ⟨hz, (hplane _ hz.2 hz.1).1 ?_⟩
      show Φ (Φ.toPartialEquiv.symm p) ∈ levelSlice
      rw [show Φ (Φ.toPartialEquiv.symm p) = p from Φ.toPartialEquiv.right_inv hp.1]
      exact hpS
    · rintro ⟨hy, hyp⟩
      exact ⟨Φ y, ⟨(Φ.toOpenPartialHomeomorph.restrOpen _ hopen).map_source hy,
        (hplane _ hy.2 hy.1).2 hyp⟩, Φ.toPartialEquiv.left_inv hy.1⟩

/-- The level torus satisfies the loop condition of incompressibility. -/
theorem isLoopIncompressible_levelSlice : IsLoopIncompressible levelSlice := by
  refine IsLoopContractible.isLoopIncompressible_of_torus ?_ ⟨sliceCoords⟩
  intro d hd hpre
  let r : FlatTorus 3 → FlatTorus 3 := fun q => (sliceCoords.symm (coords q).1 : FlatTorus 3)
  refine ⟨r ∘ d, ?_, ?_, fun z hz => ?_⟩
  · exact (continuous_subtype_val.comp (sliceCoords.symm.continuous.comp
      (continuous_fst.comp coords.continuous))).comp hd.continuous
  · rintro _ ⟨z, rfl⟩
    exact (sliceCoords.symm (coords (d z)).1).2
  · have hzS : d z ∈ levelSlice := by
      have : z ∈ d ⁻¹' levelSlice := hpre ▸ hz
      exact this
    have h2 : (coords (d z)).1 = sliceCoords ⟨d z, hzS⟩ := by simp [sliceCoords]
    simp only [r, Function.comp_apply, h2, Homeomorph.symm_apply_apply]

/-- The level torus has genus one and neither holes nor punctures. -/
theorem isOfType_levelSlice : Surface.IsOfType ↥levelSlice 1 0 0 := by
  obtain ⟨D, P, h1, h2, h3, h4, ⟨e⟩⟩ := Surface.isOfType_torus
  exact ⟨D, P, h1, h2, h3, h4, ⟨sliceCoords.trans e⟩⟩

/-- A subset with a flat chart at `x` has one at the same point of a disjoint union. -/
theorem exists_chart_image_inl {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    {S : Set M} {x : M}
    (h : ∃ Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) M (EuclideanSpace ℝ (Fin 3)) ∞,
      x ∈ Φ.source ∧ Φ '' (Φ.source ∩ S) = Φ.target ∩ TopManifold.coordPlane 3 2) :
    ∃ Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) (M ⊕ N) (EuclideanSpace ℝ (Fin 3)) ∞,
      Sum.inl x ∈ Φ.source ∧
        Φ '' (Φ.source ∩ Sum.inl '' S) = Φ.target ∩ TopManifold.coordPlane 3 2 := by
  obtain ⟨Φ, hx, hS⟩ := h
  have hsum : ContMDiff (𝓡 3) (𝓡 3) ∞ (Sum.elim id fun _ : N => x : M ⊕ N → M) :=
    ContMDiff.sumElim contMDiff_id contMDiff_const
  let e : PartialEquiv (M ⊕ N) (EuclideanSpace ℝ (Fin 3)) :=
    { toFun := Φ ∘ Sum.elim id (fun _ => x)
      invFun := Sum.inl ∘ Φ.invFun
      source := Sum.inl '' Φ.source
      target := Φ.target
      map_source' := by
        rintro _ ⟨y, hy, rfl⟩
        exact Φ.map_source' hy
      map_target' := fun y hy => mem_image_of_mem _ (Φ.map_target' hy)
      left_inv' := by
        rintro _ ⟨y, hy, rfl⟩
        exact congrArg Sum.inl (Φ.left_inv' hy)
      right_inv' := fun y hy => Φ.right_inv' hy }
  refine ⟨⟨e, IsOpenEmbedding.inl.isOpenMap _ Φ.open_source, Φ.open_target, ?_, ?_⟩,
    mem_image_of_mem _ hx, ?_⟩
  · refine Φ.contMDiffOn_toFun.comp hsum.contMDiffOn ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hy
  · exact ContMDiff.inl.comp_contMDiffOn Φ.contMDiffOn_invFun
  · rw [← hS]
    show (Φ ∘ Sum.elim id fun _ => x) '' (Sum.inl '' Φ.source ∩ Sum.inl '' S) = _
    rw [← image_inter Sum.inl_injective, ← image_comp]
    rfl

/-- The disc condition of a loop-incompressible subset, for discs given by injective continuous
maps of the closed disc. -/
theorem boundsDisk_of_isLoopIncompressible {M : Type*} [TopologicalSpace M] [T2Space M]
    {S D : Set M} (hS : IsLoopIncompressible S) {f : ℂ → M}
    (hf : ContinuousOn f (closedBall 0 1)) (hinj : InjOn f (closedBall 0 1))
    (hD : f '' closedBall 0 1 = D) (hC : f '' sphere 0 1 = D ∩ S) :
    Surface.BoundsDisk (X := ↥S) (Subtype.val ⁻¹' D) := by
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hc : Continuous fun z : closedBall (0 : ℂ) 1 => f z := hf.domRestrict
  have himage : (fun z : closedBall (0 : ℂ) 1 => f z) '' {z | ‖(z : ℂ)‖ = 1} = D ∩ S := by
    rw [← hC]
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, by simpa using hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, sphere_subset_closedBall hz⟩, by simpa using hz, rfl⟩
  have hb := hS (fun z => f z)
    (hc.isClosedEmbedding fun a b hab => Subtype.ext (hinj a.2 b.2 hab)).isEmbedding (by
      ext z
      constructor
      · intro hz
        have : f z ∈ f '' sphere 0 1 := hC ▸ ⟨hD ▸ mem_image_of_mem f z.2, hz⟩
        obtain ⟨w, hw, hwz⟩ := this
        rw [mem_ofPred_eq, ← hinj (sphere_subset_closedBall hw) z.2 hwz]
        simpa using hw
      · intro hz
        exact (hC ▸ mem_image_of_mem f (by simpa using hz) : f z ∈ D ∩ S).2)
  rw [himage] at hb
  simpa using hb

end Manifold3.WeakReducibilityTest
