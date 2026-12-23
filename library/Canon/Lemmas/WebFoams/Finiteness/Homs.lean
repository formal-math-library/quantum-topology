/-
The bundle of the linear maps between the fibres of two bundles over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BySections
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Deriv
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Extend
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Tensor

/-!
# Linear maps between the fibres of two bundles

The linear maps between the fibres of two metric bundles over a manifold or an orbifold are the
sections of a metric bundle.  A map is given by its values at an orthonormal basis.

## Main definitions

* `FurtherProofs.homMap`: the linear map with given values at the basis.
* `FurtherProofs.InstantonKnot.MetricBundle.homs`,
  `FurtherProofs.Orbifold.MetricBundle.homs`: the bundle of the linear maps.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.isParallelPairing_homs`,
  `FurtherProofs.Orbifold.MetricBundle.isParallelPairing_homs`: the Leibniz rule.
* `FurtherProofs.InstantonKnot.MetricBundle.isCovered_ofSet_iff`,
  `FurtherProofs.Orbifold.MetricBundle.isCovered_ofSet`: smooth sections whose values are
  isometries are isomorphisms of bundles.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold Module

noncomputable section

namespace FurtherProofs

section Matrices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : InstantonKnot.MetricFrame I M n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The matrix of a linear map in an orthonormal basis. -/
private def entries (φ : V → V) : Matrix (Fin (finrank ℝ V)) (Fin (finrank ℝ V)) ℝ :=
  .of fun a b => ⟪stdOrthonormalBasis ℝ V a, φ (stdOrthonormalBasis ℝ V b)⟫

omit [FiniteDimensional ℝ V] in
private theorem inner_apply_eq (φ : V ≃ₗᵢ[ℝ] V) (u v : V) : ⟪u, φ v⟫ = ⟪φ.symm u, v⟫ := by
  rw [← φ.inner_map_map (φ.symm u), φ.apply_symm_apply]

private theorem entries_mul_transpose (φ ψ : V ≃ₗᵢ[ℝ] V) :
    entries φ * (entries ψ).transpose = entries fun v => φ (ψ.symm v) := by
  ext a b
  set e := stdOrthonormalBasis ℝ V
  have h (c) : ⟪e a, φ (e c)⟫ * ⟪e b, ψ (e c)⟫ = ⟪φ.symm (e a), e c⟫ * ⟪e c, ψ.symm (e b)⟫ := by
    rw [inner_apply_eq, inner_apply_eq ψ, real_inner_comm (e c) (ψ.symm (e b))]
  exact (Finset.sum_congr rfl fun c _ => h c).trans
    ((e.sum_inner_mul_inner _ _).trans (inner_apply_eq φ _ _).symm)

/-- A metric bundle in an orthonormal basis of its fibre. -/
def InstantonKnot.MetricBundle.matrices (F : InstantonKnot.MetricBundle T V) :
    InstantonKnot.MatrixBundle T (finrank ℝ V) where
  turn k x := entries (F.turn k x)
  turn_mul_transpose k x := by
    rw [entries_mul_transpose]
    ext a b
    simp [entries, Matrix.one_apply, orthonormal_iff_ite.1 (stdOrthonormalBasis ℝ V).orthonormal]
  measurable_turn k a b := by
    borelize M V
    exact ((innerSL ℝ (stdOrthonormalBasis ℝ V a)).continuous.measurable).comp
      (F.measurable_turn k (stdOrthonormalBasis ℝ V b))
  contMDiffOn_turn k l a b := by
    simp only [entries_mul_transpose]
    exact (innerSL ℝ (stdOrthonormalBasis ℝ V a)).contMDiff.comp_contMDiffOn
      (F.contMDiffOn_turn k l (stdOrthonormalBasis ℝ V b))
  form k i x := .of fun a b => ⟪F.form k i x (stdOrthonormalBasis ℝ V a), stdOrthonormalBasis ℝ V b⟫
  form_swap k i x a b := by
    have h := F.inner_form k i x (stdOrthonormalBasis ℝ V a) (stdOrthonormalBasis ℝ V b)
    rw [real_inner_comm (F.form k i x (stdOrthonormalBasis ℝ V b))] at h
    exact eq_neg_of_add_eq_zero_left h
  contMDiffOn_form k i a b := by
    refine ((innerSL ℝ (stdOrthonormalBasis ℝ V b)).contMDiff.comp_contMDiffOn
      (F.contMDiffOn_form k i (stdOrthonormalBasis ℝ V a))).congr fun x _ => ?_
    simp [inner_sum, real_inner_smul_right, real_inner_comm]
  form_mul k l i x a b hk hl := by
    set e := stdOrthonormalBasis ℝ V
    set G : V ≃ₗᵢ[ℝ] V := (F.turn l x).symm.trans (F.turn k x)
    have h1 (m : T.Index) (u v : V) : ⟪F.form m i x u, v⟫ = -⟪u, F.form m i x v⟫ :=
      eq_neg_of_add_eq_zero_left (F.inner_form m i x u v)
    have hU := ((T.isOpen_source k).inter (T.isOpen_source l)).mem_nhds ⟨hk, hl⟩
    have h2 : ∑ c, ⟪F.form k i x (e a), e c⟫ * ⟪e c, G (e b)⟫ = ⟪F.form k i x (e a), G (e b)⟫ :=
      e.sum_inner_mul_inner _ _
    have h3 : ∑ c, ⟪e a, G (e c)⟫ * ⟪F.form l i x (e c), e b⟫ = -⟪e a, G (F.form l i x (e b))⟫ := by
      simp only [inner_apply_eq, h1 l, mul_neg, Finset.sum_neg_distrib]
      exact congrArg _ (e.sum_inner_mul_inner _ _)
    have h4 : frameDeriv T.frame i
          (fun y => ⟪e a, F.turn k y ((F.turn l y).symm (e b))⟫) x =
        ⟪e a, frameDeriv T.frame i (fun y => F.turn k y ((F.turn l y).symm (e b))) x⟫ :=
      frameDeriv_clm_apply T.frame i (innerSL ℝ (e a))
        (((F.contMDiffOn_turn k l (e b)).contMDiffAt hU).mdifferentiableAt (by simp))
    simp only [entries_mul_transpose]
    refine h2.trans (Eq.trans ?_ (congrArg₂ (· + ·) h3 h4).symm)
    have h5 : G (F.form l i x (e b)) = frameDeriv T.frame i (fun y => F.turn k y
        ((F.turn l y).symm (e b))) x + F.form k i x (G (e b)) := F.turn_form k l i x (e b) hk hl
    rw [h1, h5, inner_add_right]
    ring

variable {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']

/-- The linear map with the given values at an orthonormal basis. -/
def homMap : (PiLp 2 fun _ : Fin (finrank ℝ V) => V') ≃L[ℝ] V →L[ℝ] V' :=
  (((WithLp.linearEquiv 2 ℝ (Fin (finrank ℝ V) → V')).trans
    ((stdOrthonormalBasis ℝ V).toBasis.constr ℝ)).trans
      LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

theorem homMap_apply (a : PiLp 2 fun _ : Fin (finrank ℝ V) => V') (v : V) :
    homMap a v = ∑ j, ⟪stdOrthonormalBasis ℝ V j, v⟫ • a j := by
  simp [homMap, Module.Basis.constr_apply_fintype, OrthonormalBasis.repr_apply_apply]

/-- The value of a linear map at a vector. -/
def homValue : (PiLp 2 fun _ : Fin (finrank ℝ V) => V') →ₗ[ℝ] V →ₗ[ℝ] V' :=
  (ContinuousLinearMap.coeLM ℝ).comp (homMap (V := V) (V' := V')).toLinearEquiv.toLinearMap

theorem homValue_apply (a : PiLp 2 fun _ : Fin (finrank ℝ V) => V') (v : V) :
    homValue a v = homMap a v := rfl

namespace InstantonKnot.MetricBundle

variable (F : InstantonKnot.MetricBundle T V) (F' : InstantonKnot.MetricBundle T V')

/-- **The bundle of the linear maps** from the fibres of `F` to those of `F'`. -/
def homs : InstantonKnot.MetricBundle T (PiLp 2 fun _ : Fin (finrank ℝ V) => V') :=
  F'.tensor F.matrices

theorem homMap_turn (k : T.Index) (x : M) (a : PiLp 2 fun _ : Fin (finrank ℝ V) => V') (v : V) :
    homMap ((F.homs F').turn k x a) v = F'.turn k x (homMap a ((F.turn k x).symm v)) := by
  set e := stdOrthonormalBasis ℝ V
  have h (b) : ∑ j, ⟪e j, v⟫ * ⟪e j, F.turn k x (e b)⟫ = ⟪e b, (F.turn k x).symm v⟫ := by
    rw [inner_apply_eq, LinearIsometryEquiv.symm_symm, real_inner_comm,
      ← e.sum_inner_mul_inner]
    simp only [real_inner_comm v]
  have h1 (j) : (F.homs F').turn k x a j =
    ∑ b, ⟪e j, F.turn k x (e b)⟫ • F'.turn k x (a b) := rfl
  simp only [homMap_apply, h1, Finset.smul_sum, smul_smul, map_sum, map_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => by rw [← Finset.sum_smul, h]

theorem homMap_form (k : T.Index) (i : Fin n) (x : M)
    (a : PiLp 2 fun _ : Fin (finrank ℝ V) => V') (v : V) :
    homMap ((F.homs F').form k i x a) v =
      F'.form k i x (homMap a v) - homMap a (F.form k i x v) := by
  set e := stdOrthonormalBasis ℝ V
  have h (b) : ∑ j, ⟪e j, v⟫ * ⟪F.form k i x (e j), e b⟫ = ⟪e b, F.form k i x v⟫ := by
    conv_rhs => rw [← e.sum_repr' v, map_sum, inner_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_smul, real_inner_smul_right, real_inner_comm (e b)]
  have h1 (j) : (F.homs F').form k i x a j =
    F'.form k i x (a j) - ∑ b, ⟪F.form k i x (e j), e b⟫ • a b := rfl
  simp only [homMap_apply, h1, smul_sub, Finset.smul_sum, smul_smul, map_sum, map_smul,
    Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  exact congrArg _ (Finset.sum_congr rfl fun b _ => by rw [← Finset.sum_smul, h])

/-- **The Leibniz rule** for the value of a linear map at a vector. -/
theorem isParallelPairing_homs :
    InstantonKnot.IsParallelPairing (F.homs F') F F' (homValue (V := V) (V' := V')) where
  turn {k x} _ a v := by
    rw [homValue_apply, homValue_apply, F.homMap_turn, LinearIsometryEquiv.symm_apply_apply]
  form _ _ a v := by
    rw [homValue_apply, homValue_apply, homValue_apply, F.homMap_form, sub_add_cancel]

variable {F} {F' : InstantonKnot.MetricBundle T V} {O : Set M} {U : M → V ≃ₗᵢ[ℝ] V}

private theorem readMap_eq (hO : IsOpen O) (k : T.Index) (y : M) :
    F.readMap F' (.ofSet O hO) U k k y =
      homMap ((F.homs F').read k (fun y => homMap.symm (U y : V →L[ℝ] V)) y) := by
  ext v
  rw [read, homMap_turn, ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- **Isomorphisms of bundles** are smooth sections. -/
theorem isCovered_ofSet_iff (hO : IsOpen O) : F.IsCovered F' (.ofSet O hO) U ↔
    ∀ x ∈ O, (F.homs F').IsSmoothAt (fun y => homMap.symm (U y : V →L[ℝ] V)) x := by
  refine ⟨fun h x hx => ?_, fun h => isCovered_of_forall fun φ x hx hφ => ?_⟩
  · have h1 := h _ _ x hx (T.mem_source_index x) (T.mem_source_index x)
    rw [funext (readMap_eq hO _)] at h1
    exact ((homMap (V := V) (V' := V)).symm.contDiff.contMDiff.contMDiffAt.comp x
      h1).congr_of_eventuallyEq (.of_forall fun y => (homMap.symm_apply_apply _).symm)
  · have hk := T.mem_source_index x
    set L := F.readMap F' (.ofSet O hO) U (T.index x) (T.index x) with hL
    have h1 : ContMDiffAt I 𝓘(ℝ, V →L[ℝ] V) ∞ L x := by
      rw [hL, funext (readMap_eq hO _)]
      exact (homMap (V := V) (V' := V)).contDiff.contMDiff.contMDiffAt.comp x (h x hx)
    have h2 : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (V →L[ℝ] V) → V →L[ℝ] V) (L x) :=
      contDiffAt_map_inverse _
    refine ((h2.comp_contMDiffAt h1).clm_apply ((isSmoothAt_iff hk).1 hφ)).congr_of_eventuallyEq
      (.of_forall fun y => ?_)
    show _ = (L y).inverse (F'.read (T.index x) φ y)
    rw [hL, readMap, ContinuousLinearMap.inverse_equiv]
    simp [read]

end InstantonKnot.MetricBundle

end Matrices

namespace Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']

namespace MetricBundle

/-- A metric bundle over an orbifold in an orthonormal basis of its fibre. -/
def matrices (F : MetricBundle T V) : MatrixBundle T (finrank ℝ V) where
  cover := F.cover.matrices
  turn_carry {_ k y} h hk :=
    congrArg (fun φ : V ≃ₗᵢ[ℝ] V => entries φ) (F.turn_carry h hk)
  form_carry i h hk := by
    ext a b
    exact congrArg (fun φ : V →ₗ[ℝ] V => ⟪φ (stdOrthonormalBasis ℝ V a),
      stdOrthonormalBasis ℝ V b⟫) (F.form_carry i h hk)

/-- **The bundle of the linear maps** from the fibres of `F` to those of `F'`. -/
def homs (F : MetricBundle T V) (F' : MetricBundle T V') :
    MetricBundle T (PiLp 2 fun _ : Fin (finrank ℝ V) => V') :=
  F'.tensor F.matrices

/-- **The Leibniz rule** for the value of a linear map at a vector. -/
theorem isParallelPairing_homs (F : MetricBundle T V) (F' : MetricBundle T V') :
    IsParallelPairing (F.homs F') F F' (homValue (V := V) (V' := V')) :=
  F.cover.isParallelPairing_homs F'.cover

variable [I.Boundaryless] {F F' : MetricBundle T V} {O : Set X} {U : X → V ≃ₗᵢ[ℝ] V}

/-- Smooth sections whose values are isometries are **isomorphisms of bundles**. -/
theorem isCovered_ofSet (hO : IsOpen O)
    (h : ∀ x ∈ O, (F.homs F').IsSmoothAt (fun y => homMap.symm (U y : V →L[ℝ] V)) x) :
    F.IsCovered F' (.ofSet O hO) U := fun _ hx =>
  ⟨_, U ∘ proj, isLift_ofSet hO hx, (InstantonKnot.MetricBundle.isCovered_ofSet_iff _).2
    fun _ hy => isSmoothAt_proj.1 (h _ hy), fun _ _ => rfl⟩

end MetricBundle

end Orbifold

end FurtherProofs
