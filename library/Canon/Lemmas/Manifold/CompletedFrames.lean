/-
Frames of a hypersurface immersed in the product with the line.
-/
import Canon.Lemmas.Matrix.DetPosComplete
import Canon.Lemmas.SpinTQFT.Rigid.Coordinates
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Frames of an immersed hypersurface

Let `p : Z → M` and `s : Z → ℝ` be maps of manifolds of the same dimension such that `(p, s)` is an
immersion in the product with the line.  An oriented frame of `Z`, read in an oriented frame of `M`
at the image, consists of independent columns with one more entry than their number, which a normal
vector completes to a matrix of positive determinant.

## Main results

* `Manifold.OrientedFrameBundle.continuous_of_eq_sum_vec`: continuity of coordinates in frames.
* `Manifold.OrientedFrameBundle.exists_completedFrames`: the matrices of the completed frames.
-/

open Set Function Module Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.OrientedFrameBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {o : Orientation I M}

/-- The coordinates of a vector in a frame depend continuously on both. -/
theorem continuous_of_eq_sum_vec {Y : Type*} [TopologicalSpace Y] {l : Y → OrientedFrameBundle o}
    (hl : Continuous l) {v : Y → TangentBundle I M} (hv : Continuous v)
    {c : Y → Fin (finrank ℝ E) → ℝ} (h : ∀ y, v y = ⟨(l y).1.1, ∑ i, c y i • vec (l y) i⟩) :
    Continuous c := by
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  let x₀ := proj (l y₀)
  let e := trivializationAt E (TangentSpace I) x₀
  let S : Set Y := {y | proj (l y) ∈ e.baseSet}
  have hS : S ∈ 𝓝 y₀ := (e.open_baseSet.preimage (proj.continuous.comp hl)).mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x₀)
  have hL : ContinuousAt (fun y => chartMatrix x₀ (l y)) y₀ :=
    ((continuousOn_chartMatrix x₀).comp hl.continuousOn fun _ hy => hy).continuousAt hS
  have hw : ContinuousAt (fun y => (Module.finBasis ℝ E).equivFun (e (v y)).2) y₀ := by
    have hon : ContinuousOn (fun y => e (v y)) S :=
      e.continuousOn.comp hv.continuousOn fun y hy => by
        rw [Bundle.Trivialization.mem_source, h y]
        exact hy
    exact ((LinearMap.continuous_of_finiteDimensional
      (Module.finBasis ℝ E).equivFun.toLinearMap).comp_continuousOn
        (continuous_snd.comp_continuousOn hon)).continuousAt hS
  have hu := (isUnit_det_chartMatrix (x₀ := x₀) (l y₀)
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x₀)).ne_zero
  have hi : ContinuousAt Ring.inverse (chartMatrix x₀ (l y₀)).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hu
  have h1 : ContinuousAt (fun y => (chartMatrix x₀ (l y))⁻¹) y₀ :=
    (continuousAt_matrix_inv (chartMatrix x₀ (l y₀)) hi).tendsto.comp hL
  refine ContinuousAt.congr (f := fun y => (chartMatrix x₀ (l y))⁻¹.mulVec
    ((Module.finBasis ℝ E).equivFun (e (v y)).2)) ?_ ?_
  · exact (continuous_fst.matrix_mulVec continuous_snd).continuousAt.comp (h1.prodMk hw)
  · filter_upwards [hS] with y hy
    have hlin : ∀ w : TangentSpace I (l y).1.1, (e ⟨(l y).1.1, w⟩).2 =
        e.linearMapAt ℝ (l y).1.1 w := fun w => by
      rw [Bundle.Trivialization.linearMapAt_apply, if_pos (show (l y).1.1 ∈ e.baseSet from hy)]
    have hm : (Module.finBasis ℝ E).equivFun (e (v y)).2 = (chartMatrix x₀ (l y)).mulVec (c y) := by
      ext i
      rw [h y, hlin, map_sum, map_sum, Matrix.mulVec, dotProduct, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, map_smul, ← hlin, Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [show (⟨(l y).1.1, vec (l y) k⟩ : TangentBundle I M) = (l y).1.2 k from
        totalSpaceMk_vec _ k]
      rfl
    rw [hm, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_det_chartMatrix (x₀ := x₀) (l y) hy), Matrix.one_mulVec]

omit [FiniteDimensional ℝ E] in
/-- The vectors of a frame are independent. -/
theorem eq_zero_of_sum_vec_eq_zero (l : OrientedFrameBundle o) {c : Fin (finrank ℝ E) → ℝ}
    (h : (∑ i, c i • vec l i : E) = 0) : c = 0 := by
  obtain ⟨b, -, hb⟩ := l.2
  have hv : ∀ i, vec l i = b i := fun i => by
    change (l.1.2 i).2 = b i
    rw [hb i]
  simp only [hv] at h
  exact funext fun i => Fintype.linearIndependent_iff.1 b.linearIndependent c h i

omit [FiniteDimensional ℝ E] in
/-- Every tangent vector is a combination of the vectors of a frame. -/
theorem exists_sum_vec_eq (l : OrientedFrameBundle o) (v : E) :
    ∃ c : Fin (finrank ℝ E) → ℝ, (∑ i, c i • vec l i : E) = v := by
  obtain ⟨b, -, hb⟩ := l.2
  have hv : ∀ i, vec l i = b i := fun i => by
    change (l.1.2 i).2 = b i
    rw [hb i]
  simp only [hv]
  exact ⟨b.equivFun v, b.sum_equivFun _⟩

variable {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E H'}
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace H' Z] [IsManifold J 1 Z] {q : Orientation J Z}
  {p : Z → M} {s : Z → ℝ}

/-- **Frames of an immersed hypersurface** of the product with the line, read in the frames of the
manifold and completed by a normal vector. -/
theorem exists_completedFrames (hp : ContMDiff J I 1 p) (hs : ContMDiff J 𝓘(ℝ, ℝ) 1 s)
    (hi : ∀ z (v : TangentSpace J z), mfderiv J I p z v = 0 → mfderiv J 𝓘(ℝ, ℝ) s z v = 0 → v = 0) :
    ∃ Φ : C({x : OrientedFrameBundle o × OrientedFrameBundle q // proj x.1 = p (proj x.2)},
        ↥(Matrix.DetPos (Fin (finrank ℝ E + 1)))),
      ∀ l k (h : proj l = p (proj k)) (A : ↥(Matrix.DetPos (Fin (finrank ℝ E)))), A.1.det = 1 →
        Φ ⟨(l, frameOfMatrix k A), h⟩ = Φ ⟨(l, k), h⟩ * Matrix.DetPos.succBlock A := by
  let n := finrank ℝ E
  let Y := {x : OrientedFrameBundle o × OrientedFrameBundle q // proj x.1 = p (proj x.2)}
  let w : OrientedFrameBundle o → Fin n → E := fun l i => vec l i
  let u : OrientedFrameBundle q → Fin n → E := fun k i => vec k i
  let P : Z → E →L[ℝ] E := fun z => mfderiv J I p z
  let S : Z → E →L[ℝ] ℝ := fun z => mfderiv J 𝓘(ℝ, ℝ) s z
  have hw : ∀ l (g : Fin n → ℝ), ∑ i, g i • w l i = 0 → g = 0 := fun l g h =>
    eq_zero_of_sum_vec_eq_zero l h
  have hex : ∀ (y : Y) j, ∃ c : Fin n → ℝ, ∑ i, c i • w y.1.1 i = P y.1.2.1.1 (u y.1.2 j) :=
    fun y j => exists_sum_vec_eq y.1.1 _
  choose c hc using hex
  have hvc : ∀ j, Continuous fun k : OrientedFrameBundle q => k.1.2 j := fun j =>
    (continuous_apply j).comp (continuous_snd.comp continuous_subtype_val)
  have hbc : ∀ j, Continuous fun k : OrientedFrameBundle q => S k.1.1 (u k j) := fun j => by
    refine (continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous.comp
      ((hs.continuous_tangentMap le_rfl).comp (hvc j)))).congr fun k => ?_
    show (tangentMap J 𝓘(ℝ, ℝ) s (k.1.2 j)).2 = _
    rw [← totalSpaceMk_vec k j]
    rfl
  have hcc : ∀ j, Continuous fun y => c y j := fun j =>
    continuous_of_eq_sum_vec (l := fun y : Y => y.1.1) (continuous_fst.comp continuous_subtype_val)
      (v := fun y => tangentMap J I p (y.1.2.1.2 j)) ((hp.continuous_tangentMap le_rfl).comp
        ((hvc j).comp (continuous_snd.comp continuous_subtype_val))) fun y => by
      rw [← totalSpaceMk_vec y.1.2 j]
      have hx : ∀ (x x' : M) (_ : x = x') (v v' : E) (_ : v = v'),
          (⟨x, v⟩ : TangentBundle I M) = ⟨x', v'⟩ := by
        rintro x _ rfl v _ rfl
        rfl
      exact hx _ _ y.2.symm _ _ (hc y j).symm
  let B : Y → Matrix (Fin (n + 1)) (Fin n) ℝ := fun y =>
    Matrix.of fun i j => (Fin.cons (S y.1.2.1.1 (u y.1.2 j)) (c y j) : Fin (n + 1) → ℝ) i
  have hB : ∀ y, LinearIndependent ℝ (B y).col := fun y => by
    refine Fintype.linearIndependent_iff.2 fun g hg => congrFun
      (eq_zero_of_sum_vec_eq_zero y.1.2 (hi y.1.2.1.1 _ ?_ ?_))
    · show P y.1.2.1.1 (∑ j, g j • u y.1.2 j) = 0
      have h2 : ∀ i, ∑ j, g j * c y j i = 0 := fun i => by
        simpa [B, Matrix.col] using congrFun hg i.succ
      simp only [map_sum, map_smul, ← hc y, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun i _ => by rw [← Finset.sum_smul, h2, zero_smul]
    · show S y.1.2.1.1 (∑ j, g j • u y.1.2 j) = 0
      rw [map_sum]
      simpa [B, Matrix.col] using congrFun hg 0
  have hBc : Continuous B := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · exact (hbc j).comp (continuous_snd.comp continuous_subtype_val)
    · exact (continuous_apply i).comp (hcc j)
  refine ⟨⟨fun y => ⟨Matrix.complete (B y), Matrix.complete_mem_detPos (hB y)⟩,
    (Matrix.continuous_complete.comp hBc).subtype_mk _⟩, fun l k h A hA => Subtype.ext ?_⟩
  refine Eq.trans ?_ (Matrix.complete_mul hA)
  refine congrArg Matrix.complete (Matrix.ext fun i j => ?_)
  rw [Matrix.mul_apply]
  refine Fin.cases ?_ (fun i => ?_) i
  · show S k.1.1 (∑ m, A.1 m j • u k m) = ∑ m, S k.1.1 (u k m) * A.1 m j
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [map_smul, smul_eq_mul, mul_comm]
  · let y : Y := ⟨(l, k), h⟩
    let y' : Y := ⟨(l, frameOfMatrix k A), h⟩
    show c y' j i = ∑ m, c y m i * A.1 m j
    have h1 : ∑ i, c y' j i • w l i = P k.1.1 (∑ m, A.1 m j • u k m) := hc y' j
    have h0 := hw l (fun i => c y' j i - ∑ m, c y m i * A.1 m j) (by
      have h2 : ∀ m, ∑ i, c y m i • w l i = P k.1.1 (u k m) := hc y
      simp only [sub_smul, Finset.sum_sub_distrib, Finset.sum_smul]
      rw [Finset.sum_comm, h1, map_sum, sub_eq_zero]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_smul, ← h2, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, mul_comm])
    exact sub_eq_zero.1 (congrFun h0 i)

end Manifold.OrientedFrameBundle
