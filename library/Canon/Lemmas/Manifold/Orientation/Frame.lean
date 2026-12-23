/-
Orientations of manifolds from continuous frames.
-/
import Canon.Manifold.Orientation
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix

/-!
# Orientations and continuous frames

A frame of a manifold `M` is a basis of every tangent space.  When its vector fields are
continuous sections of the tangent bundle, the orientations of the tangent spaces for which the
frame is positive satisfy the continuity condition of an orientation of `M`.  This is how
parallelisable manifolds, such as Lie groups with their left-invariant frames, get their
orientations.

## Main results

* `Manifold.Orientation.eventually_map_frame_orientation`: the orientations of the bases of a
  continuous frame are locally constant in charts.
* `Manifold.Orientation.preservesAt_of_basis_det_pos`,
  `Manifold.Orientation.preservesAt_neg_of_basis_det_neg`: a map preserves or reverses
  orientation at a point according to the sign of the determinant of its differential in
  positive bases.
-/

open scoped Manifold Topology
open Module Bundle

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The determinant with respect to a basis of a finite-dimensional real normed space is a
continuous function of the family of vectors. -/
theorem continuous_basis_det {n : ℕ} (e : Basis (Fin n) ℝ E) :
    Continuous fun v : Fin n → E => e.det v := by
  have : FiniteDimensional ℝ E := Module.Finite.of_basis e
  have h : ∀ v : Fin n → E, e.det v = Matrix.det (e.toMatrix v) := fun v => Basis.det_apply e v
  simp_rw [h]
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  have : (fun v : Fin n → E => e.toMatrix v i j) = fun v => e.coord i (v j) := by
    funext v
    simp [Basis.toMatrix_apply]
  rw [this]
  exact (e.coord i).continuous_of_finiteDimensional.comp (continuous_apply j)

/-- For `x` in the domain of the preferred chart at `x₀`, the derivative at `x` of the change of
coordinates from the preferred chart at `x` to the preferred chart at `x₀`, as a linear
equivalence of tangent spaces. -/
def tangentCoordChangeEquiv {x x₀ : M} (hx : x ∈ (chartAt H x₀).source) :
    TangentSpace I x ≃ₗ[ℝ] TangentSpace I x₀ where
  toFun v := tangentCoordChange I x x₀ x v
  map_add' v w := map_add (tangentCoordChange I x x₀ x) v w
  map_smul' c v := map_smul (tangentCoordChange I x x₀ x) c v
  invFun v := tangentCoordChange I x₀ x x v
  left_inv v := by
    have h : x ∈ (extChartAt I x).source ∩ (extChartAt I x₀).source ∩ (extChartAt I x).source := by
      simp only [extChartAt_source]
      exact ⟨⟨mem_chart_source H x, hx⟩, mem_chart_source H x⟩
    exact (tangentCoordChange_comp (I := I) (v := v) h).trans
      (tangentCoordChange_self (mem_extChartAt_source x))
  right_inv v := by
    have h : x ∈ (extChartAt I x₀).source ∩ (extChartAt I x).source ∩ (extChartAt I x₀).source := by
      simp only [extChartAt_source]
      exact ⟨⟨hx, mem_chart_source H x⟩, hx⟩
    exact (tangentCoordChange_comp (I := I) (v := v) h).trans
      (tangentCoordChange_self (by rwa [extChartAt_source]))

/-- A continuous vector field, read in the preferred chart at `x₀`, is continuous at `x₀`. -/
theorem continuousAt_tangentCoordChange_of_continuous {V : ∀ x : M, TangentSpace I x}
    (hV : Continuous fun x : M => (⟨x, V x⟩ : TangentBundle I M)) (x₀ : M) :
    ContinuousAt (fun x : M => (tangentCoordChange I x x₀ x (V x) : E)) x₀ := by
  have h := (FiberBundle.continuousAt_totalSpace (F := E)
    (fun x : M => (⟨x, V x⟩ : TangentBundle I M)) (x₀ := x₀)).1 hV.continuousAt
  exact h.2

/-- Near `x₀`, a continuous frame read in the preferred chart at `x₀` has positive determinant
with respect to its value at `x₀`. -/
theorem eventually_det_tangentCoordChange_pos {n : ℕ}
    (b : ∀ x : M, Basis (Fin n) ℝ (TangentSpace I x))
    (hb : ∀ i, Continuous fun x : M => (⟨x, b x i⟩ : TangentBundle I M)) (x₀ : M) :
    ∀ᶠ x in 𝓝 x₀, 0 < (b x₀).det fun i => (tangentCoordChange I x x₀ x (b x i) : E) := by
  let e₀ : Basis (Fin n) ℝ E := b x₀
  let f : M → Fin n → E := fun x i => tangentCoordChange I x x₀ x (b x i)
  have hf : ContinuousAt f x₀ :=
    continuousAt_pi.2 fun i => continuousAt_tangentCoordChange_of_continuous (hb i) x₀
  have hcont : ContinuousAt (fun x : M => e₀.det (f x)) x₀ :=
    (continuous_basis_det e₀).continuousAt.comp hf
  have hfx₀ : f x₀ = fun i => e₀ i := by
    funext i
    exact tangentCoordChange_self (mem_extChartAt_source x₀)
  have hone : e₀.det (f x₀) = 1 := by
    rw [hfx₀]
    exact e₀.det_self
  have hpos : (0 : ℝ) < (fun x : M => e₀.det (f x)) x₀ := by
    change 0 < e₀.det (f x₀)
    rw [hone]
    exact zero_lt_one
  exact hcont.eventually (lt_mem_nhds hpos)

/-- The orientations defined by a continuous frame are locally constant in charts: for `x` near
`x₀` the change of coordinates of the tangent bundle carries the orientation of the basis `b x`
to the orientation of the basis `b x₀`.  This is the continuity condition in the definition of
an orientation of a manifold, for the orientation in which the frame `b` is positive. -/
theorem Orientation.eventually_map_frame_orientation {n : ℕ} (hn : finrank ℝ E = n)
    (b : ∀ x : M, Basis (Fin n) ℝ (TangentSpace I x))
    (hb : ∀ i, Continuous fun x : M => (⟨x, b x i⟩ : TangentBundle I M)) (x₀ : M) :
    ∀ᶠ x in 𝓝 x₀, ∃ A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I x₀,
      (∀ v, A v = tangentCoordChange I x x₀ x v) ∧
        _root_.Orientation.map (Fin (finrank ℝ E)) A
          ((b x).reindex (finCongr hn.symm)).orientation =
          ((b x₀).reindex (finCongr hn.symm)).orientation := by
  have hsrc : ∀ᶠ x in 𝓝 x₀, x ∈ (chartAt H x₀).source :=
    (chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀)
  filter_upwards [hsrc, eventually_det_tangentCoordChange_pos b hb x₀] with x hx hdet
  refine ⟨tangentCoordChangeEquiv hx, fun v => rfl, ?_⟩
  rw [← Basis.orientation_map, eq_comm, Basis.orientation_eq_iff_det_pos]
  have : ((b x₀).reindex (finCongr hn.symm)).det
      (((b x).reindex (finCongr hn.symm)).map (tangentCoordChangeEquiv hx)) =
      (b x₀).det fun i => (tangentCoordChange I x x₀ x (b x i) : E) := by
    rw [Basis.det_reindex]
    congr 1
    funext i
    simp only [Function.comp_apply, Basis.map_apply, Basis.reindex_apply, finCongr_symm,
      finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
    rfl
  rw [this]
  exact hdet

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- A linear map which sends a basis to a family of non-zero determinant is a linear
equivalence. -/
def linearEquivOfDetNeZero {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] {n : ℕ} (b : Basis (Fin n) ℝ V) (b' : Basis (Fin n) ℝ W) (L : V →ₗ[ℝ] W)
    (h : b'.det (fun i => L (b i)) ≠ 0) : V ≃ₗ[ℝ] W :=
  b.equiv (Basis.mk (v := fun i => L (b i))
    (b'.is_basis_iff_det.2 (isUnit_iff_ne_zero.2 h)).1
    (b'.is_basis_iff_det.2 (isUnit_iff_ne_zero.2 h)).2.ge) (Equiv.refl _)

theorem linearEquivOfDetNeZero_apply {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {n : ℕ} (b : Basis (Fin n) ℝ V) (b' : Basis (Fin n) ℝ W)
    (L : V →ₗ[ℝ] W) (h : b'.det (fun i => L (b i)) ≠ 0) (v : V) :
    linearEquivOfDetNeZero b b' L h v = L v := by
  have : (linearEquivOfDetNeZero b b' L h : V →ₗ[ℝ] W) = L := by
    refine b.ext fun i => ?_
    simp [linearEquivOfDetNeZero, Basis.equiv_apply]
  exact congrArg (fun T : V →ₗ[ℝ] W => T v) this

/-- Comparison of the orientation transported along a linear equivalence with the orientation
of a second basis, in terms of a determinant: all index types are `Fin n`, up to the equalities
`hn` and `hn'`. -/
theorem reindex_map_orientation_eq_iff {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {n m m' : ℕ} (hn : m = n) (hn' : m' = n) (hmm : m = m')
    (b : Basis (Fin n) ℝ V) (b' : Basis (Fin n) ℝ W) (A : V ≃ₗ[ℝ] W) :
    _root_.Orientation.reindex ℝ W (finCongr hmm)
        (_root_.Orientation.map (Fin m) A (b.reindex (finCongr hn.symm)).orientation) =
      (b'.reindex (finCongr hn'.symm)).orientation ↔ 0 < b'.det fun i => A (b i) := by
  subst hn
  subst hn'
  simp only [finCongr_refl, _root_.Orientation.reindex_refl, Equiv.refl_apply,
    Basis.reindex_refl]
  rw [← Basis.orientation_map, eq_comm, Basis.orientation_eq_iff_det_pos]
  rfl

/-- Pointwise criterion for preserving orientation, in terms of bases: if the orientations at
`x` and at `f x` are those of the bases `b` and `b'`, and the images of the vectors of `b` under
the differential of `f` have positive determinant with respect to `b'`, then `f` preserves
orientation at `x`. -/
theorem Orientation.preservesAt_of_basis_det_pos {o : Orientation I M} {o' : Orientation I' M'}
    {f : M → M'} {x : M} {n : ℕ} (hn : finrank ℝ E = n) (hn' : finrank ℝ E' = n)
    (b : Basis (Fin n) ℝ (TangentSpace I x)) (b' : Basis (Fin n) ℝ (TangentSpace I' (f x)))
    (hb : o.toFun x = (b.reindex (finCongr hn.symm)).orientation)
    (hb' : o'.toFun (f x) = (b'.reindex (finCongr hn'.symm)).orientation)
    (hdet : 0 < b'.det fun i => mfderiv I I' f x (b i)) :
    o.PreservesAt o' f x := by
  let L : TangentSpace I x →ₗ[ℝ] TangentSpace I' (f x) := (mfderiv I I' f x : _ →L[ℝ] _)
  have hL : b'.det (fun i => L (b i)) ≠ 0 := hdet.ne'
  refine ⟨linearEquivOfDetNeZero b b' L hL, fun v => linearEquivOfDetNeZero_apply b b' L hL v, ?_⟩
  rw [hb, hb']
  refine (reindex_map_orientation_eq_iff hn hn' _ b b' _).2 ?_
  have : (fun i => linearEquivOfDetNeZero b b' L hL (b i)) = fun i => L (b i) :=
    funext fun i => linearEquivOfDetNeZero_apply b b' L hL (b i)
  rw [this]
  exact hdet

/-- Pointwise criterion for reversing orientation, in terms of bases: as
`Manifold.Orientation.preservesAt_of_basis_det_pos`, with a negative determinant. -/
theorem Orientation.preservesAt_neg_of_basis_det_neg {o : Orientation I M} {o' : Orientation I' M'}
    {f : M → M'} {x : M} {n : ℕ} (hn : finrank ℝ E = n) (hn' : finrank ℝ E' = n)
    (b : Basis (Fin n) ℝ (TangentSpace I x)) (b' : Basis (Fin n) ℝ (TangentSpace I' (f x)))
    (hb : o.toFun x = (b.reindex (finCongr hn.symm)).orientation)
    (hb' : o'.toFun (f x) = (b'.reindex (finCongr hn'.symm)).orientation)
    (hdet : (b'.det fun i => mfderiv I I' f x (b i)) < 0) :
    o.PreservesAt (-o') f x := by
  let L : TangentSpace I x →ₗ[ℝ] TangentSpace I' (f x) := (mfderiv I I' f x : _ →L[ℝ] _)
  have hL : b'.det (fun i => L (b i)) ≠ 0 := hdet.ne
  refine ⟨linearEquivOfDetNeZero b b' L hL, fun v => linearEquivOfDetNeZero_apply b b' L hL v, ?_⟩
  have hneg : (-o').toFun (f x) = -(b'.reindex (finCongr hn'.symm)).orientation := by
    rw [← hb']
    rfl
  rw [hb, hneg]
  refine (Basis.orientation_ne_iff_eq_neg _ _).1 fun h => ?_
  have h' := (reindex_map_orientation_eq_iff hn hn' _ b b' _).1 h
  have : (fun i => linearEquivOfDetNeZero b b' L hL (b i)) = fun i => L (b i) :=
    funext fun i => linearEquivOfDetNeZero_apply b b' L hL (b i)
  rw [this] at h'
  exact lt_asymm hdet h'

end Manifold
