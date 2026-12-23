/-
A smooth positive frame from a continuous coframe.
-/
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Smoothing a coframe

A connected oriented three-manifold with three continuous linear forms that form a basis at every
point has a smooth positive frame: by a partition of unity there are three smooth vector fields
on which the forms take values near the identity matrix.

## Main result

* `Manifold.exists_smooth_positive_frame`.
-/

open Set Function Module Bundle Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X]

/-- An orientation carried along two isomorphisms in turn. -/
private theorem orientation_map_trans {ι V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [AddCommGroup V₂]
    [AddCommGroup V₃] [Module ℝ V₁] [Module ℝ V₂] [Module ℝ V₃] (e : V₁ ≃ₗ[ℝ] V₂)
    (f : V₂ ≃ₗ[ℝ] V₃) (x : _root_.Orientation ℝ V₁ ι) :
    _root_.Orientation.map ι (e.trans f) x =
      _root_.Orientation.map ι f (_root_.Orientation.map ι e x) := by
  induction x using Module.Ray.ind with
  | h v hv => rfl

/-- Three vectors sent by a linear map near the standard basis of three-space are independent. -/
private theorem linearIndependent_of_near {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : V →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) {u : Fin 3 → V}
    (h : ∀ i, ‖A (u i) - EuclideanSpace.single i 1‖ < 1 / 4) : LinearIndependent ℝ u := by
  refine Fintype.linearIndependent_iff.2 fun c hc => ?_
  let z : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 c
  have hz : ∀ i, |c i| ≤ ‖z‖ := fun i => by
    simpa [z, Real.norm_eq_abs] using PiLp.norm_apply_le z i
  have hsum : ∑ i, c i • (A (u i) - EuclideanSpace.single i 1) = -z := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← map_smul, ← map_sum, hc, map_zero, zero_sub]
    ext i
    fin_cases i <;> simp [z, Fin.sum_univ_three]
  have hle : ‖z‖ ≤ 3 / 4 * ‖z‖ := by
    calc ‖z‖ = ‖∑ i, c i • (A (u i) - EuclideanSpace.single i 1)‖ := by rw [hsum, norm_neg]
      _ ≤ ∑ i, ‖c i • (A (u i) - EuclideanSpace.single i 1)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin 3, ‖z‖ * (1 / 4) := Finset.sum_le_sum fun i _ => by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (hz i) (h i).le (norm_nonneg _) (norm_nonneg _)
      _ = 3 / 4 * ‖z‖ := by simp; ring
  intro i
  exact abs_eq_zero.1 (le_antisymm ((hz i).trans (by linarith [norm_nonneg z])) (abs_nonneg _))

variable [T2Space X] [CompactSpace X]

/-- A continuous family of linear isomorphisms with three-space gives three smooth vector fields
which are a basis at every point. -/
private theorem exists_smooth_fields
    (A : (x : X) → TangentSpace (𝓡 3) x →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hA : ∀ x, Bijective (A x))
    (hc : Continuous fun v : TangentBundle (𝓡 3) X => A v.proj v.2) :
    ∃ u : Fin 3 → (x : X) → TangentSpace (𝓡 3) x,
      (∀ i, ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        fun x => (⟨x, u i x⟩ : TangentBundle (𝓡 3) X)) ∧
        ∀ x, LinearIndependent ℝ fun i => u i x := by
  have hone : ∀ i : Fin 3, ∃ s : (x : X) → TangentSpace (𝓡 3) x,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, s x⟩ : TangentBundle (𝓡 3) X)) ∧
        ∀ x, ‖A x (s x) - EuclideanSpace.single i 1‖ < 1 / 4 := fun i => by
    suffices hloc : ∀ x₀ : X, ∃ U ∈ 𝓝 x₀, ∃ s : (x : X) → TangentSpace (𝓡 3) x,
        ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, s x⟩ : TangentBundle (𝓡 3) X)) U ∧
          ∀ y ∈ U, A y (s y) ∈ Metric.ball (EuclideanSpace.single i 1) (1 / 4) by
      obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (I := 𝓡 3) (n := ⊤)
        (F_fiber := EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3) (M := X))
        (fun x => A x ⁻¹' Metric.ball (EuclideanSpace.single i 1) (1 / 4))
        (fun x => (convex_ball _ _).linear_preimage (A x)) hloc
      exact ⟨s, s.contMDiff, fun x => mem_ball_iff_norm.1 (hs x)⟩
    intro x₀
    let e := trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3) (M := X)) x₀
    have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
    obtain ⟨w, hw⟩ := (hA x₀).2 (EuclideanSpace.single i 1)
    let c := (e ⟨x₀, w⟩).2
    have hsec : ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞
        (fun x => (⟨x, e.symm x c⟩ : TangentBundle (𝓡 3) X)) e.baseSet := by
      refine ((e.contMDiffOn_symm (IB := 𝓡 3) (n := ∞)).comp
        (contMDiffOn_id.prodMk (contMDiffOn_const (c := c))) fun x hx => ?_).congr fun x hx => ?_
      · rw [e.target_eq]
        exact ⟨hx, mem_univ _⟩
      · exact e.mk_symm hx c
    have hev : ∀ᶠ x in 𝓝 x₀, A x (e.symm x c) ∈ Metric.ball (EuclideanSpace.single i 1) (1 / 4) := by
      refine ((hc.comp_continuousOn hsec.continuousOn).continuousAt
        (e.open_baseSet.mem_nhds hx₀)).eventually (Metric.isOpen_ball.mem_nhds ?_)
      show A x₀ (e.symm x₀ c) ∈ _
      rw [show e.symm x₀ c = w from e.symm_apply_apply_mk hx₀ w, hw]
      exact Metric.mem_ball_self (by norm_num)
    exact ⟨_, inter_mem (e.open_baseSet.mem_nhds hx₀) hev, fun x => e.symm x c,
      hsec.mono inter_subset_left, fun x hx => hx.2⟩
  choose u hu hnear using hone
  exact ⟨u, hu, fun x => linearIndependent_of_near (A x) fun i => hnear i x⟩

/-- A connected oriented three-manifold with a continuous coframe has a smooth positive frame. -/
theorem exists_smooth_positive_frame [PreconnectedSpace X] (o : Orientation (𝓡 3) X)
    (A : (x : X) → TangentSpace (𝓡 3) x →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hA : ∀ x, Bijective (A x))
    (hc : Continuous fun v : TangentBundle (𝓡 3) X => A v.proj v.2) :
    ∃ σ : (p : X) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p,
      (∀ v, ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        fun p => (⟨p, σ p v⟩ : TangentBundle (𝓡 3) X)) ∧
      ∀ p, _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) (σ p)
        ((Orientation.euclidean 3).toFun 0) = o.toFun p := by
  obtain ⟨u, hu, hind⟩ := exists_smooth_fields A hA hc
  have hfin : ∀ x : X, finrank ℝ (TangentSpace (𝓡 3) x) = 3 := fun x =>
    finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)
  let b (x : X) : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x) :=
    basisOfLinearIndependentOfCardEqFinrank (hind x) (by simp [hfin x])
  have hbu : ∀ x i, b x i = u i x := fun x i => by simp [b]
  let T (x : X) : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.equiv (b x) (Equiv.refl _)
  have hTv : ∀ x v, T x v = v 0 • u 0 x + v 1 • u 1 x + v 2 • u 2 x := fun x v => by
    simp [T, Basis.equiv, hbu, Fin.sum_univ_three, Finsupp.linearCombination_apply,
      Finsupp.sum_fintype]
  have hT : ∀ v, ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun p => (⟨p, T p v⟩ : TangentBundle (𝓡 3) X) := fun v => by
    simp only [hTv]
    exact (((hu 0).const_smul_section (a := v 0)).add_section
      ((hu 1).const_smul_section (a := v 1))).add_section ((hu 2).const_smul_section (a := v 2))
  let o₁ : Orientation (𝓡 3) X :=
    { toFun := fun x => ((b x).reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation
      locally_const := Orientation.eventually_map_frame_orientation finrank_euclideanSpace_fin b
        fun i => (hu i).continuous.congr fun x => by rw [hbu] }
  have hmap : ∀ p, _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) (T p)
      ((Orientation.euclidean 3).toFun 0) = o₁.toFun p := fun p => by
    show _root_.Orientation.map _ (T p) (_root_.Orientation.reindex ℝ _ _ _) = _
    rw [← Basis.orientation_reindex, ← Basis.orientation_map]
    refine congrArg Basis.orientation ?_
    ext i
    simp only [T, Basis.map_apply, Basis.reindex_apply, Basis.equiv_apply, Equiv.refl_apply]
  rcases Orientation.eq_or_eq_neg o o₁ with rfl | rfl
  · exact ⟨T, hT, hmap⟩
  refine ⟨fun p => (LinearEquiv.neg ℝ).trans (T p), fun v => hT (-v), fun p => ?_⟩
  have hneg : _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))))
      (LinearEquiv.neg ℝ : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] _)
      ((Orientation.euclidean 3).toFun 0) = -(Orientation.euclidean 3).toFun 0 := by
    refine (_root_.Orientation.map_eq_neg_iff_det_neg _ _ (by simp)).2 ?_
    rw [show (LinearEquiv.neg ℝ : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ]
        EuclideanSpace ℝ (Fin 3)).toLinearMap = (-1 : ℝ) • LinearMap.id from
      LinearMap.ext fun v => by simp, LinearMap.det_smul]
    norm_num
  show _root_.Orientation.map _ ((LinearEquiv.neg ℝ).trans (T p)) _ = -o₁.toFun p
  refine Eq.trans ?_ (congrArg Neg.neg (hmap p))
  refine Eq.trans ?_ (_root_.Orientation.map_neg (T p) _)
  refine Eq.trans ?_ (congrArg (_root_.Orientation.map _ (T p)) hneg)
  exact orientation_map_trans _ (T p) _

end Manifold
