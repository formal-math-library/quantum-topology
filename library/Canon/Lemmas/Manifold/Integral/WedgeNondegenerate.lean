/-
The pairing of forms by integration of the wedge product is nondegenerate.
-/
import Canon.Lemmas.Analysis.AlternatingExterior
import Canon.Lemmas.Manifold.BoundaryKernel.Basic
import Canon.Lemmas.Manifold.LocalCohomology.BumpForm
import Canon.Lemmas.Manifold.WedgeAlgebra.Leibniz

/-!
# Nondegeneracy of `∫ κ ∧ θ`

On a closed oriented manifold a smooth form `θ` of degree `q` with `∫ κ ∧ θ = 0` for all smooth
forms `κ` of complementary degree is zero.

## Main results

* `Manifold.WedgeAlgebra.exists_wedgeAt_ne_zero`: the pointwise statement.
* `Manifold.exists_isSmoothForm_apply_eq`: a smooth form with a given value at a point.
* `Manifold.eq_zero_of_forall_integral_wedge_eq_zero`: the statement on the manifold.
-/

open Module Set Function Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

/-- A non-zero alternating map has a non-zero product with one of complementary degree. -/
theorem WedgeAlgebra.exists_wedgeAt_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {p q : ℕ} (hpq : p + q = finrank ℝ E) {b : E [⋀^Fin q]→L[ℝ] ℝ}
    (hb : b ≠ 0) : ∃ a : E [⋀^Fin p]→L[ℝ] ℝ, wedgeAt a b ≠ 0 := by
  obtain ⟨w, hw⟩ : ∃ w, b w ≠ 0 := by
    by_contra h
    push Not at h
    exact hb (ContinuousAlternatingMap.ext h)
  have hli : LinearIndependent ℝ w := by
    by_contra h
    exact hw (b.toAlternatingMap.map_linearDependent w h)
  set S : Submodule ℝ E := Submodule.span ℝ (range w)
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl S
  have hS : finrank ℝ S = q := by rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hdim : finrank ℝ C = p := by
    have := Submodule.finrank_add_eq_of_isCompl hC
    omega
  let Φ : (C × S) ≃L[ℝ] E :=
    (Submodule.prodEquivOfIsCompl C S hC.symm).toContinuousLinearEquiv
  let e : Basis (Fin p) ℝ C := (finBasis ℝ C).reindex (finCongr hdim)
  let det : C [⋀^Fin p]→L[ℝ] ℝ :=
    { toMultilinearMap := e.det.toMultilinearMap
      cont := MultilinearMap.continuous_of_finiteDimensional_real e.det.toMultilinearMap
      map_eq_zero_of_eq' := e.det.map_eq_zero_of_eq }
  let a : E [⋀^Fin p]→L[ℝ] ℝ :=
    (det.compContinuousLinearMap (ContinuousLinearMap.fst ℝ C S)).compContinuousLinearMap
      (Φ.symm : E →L[ℝ] C × S)
  let w' : Fin q → S := fun i => ⟨w i, Submodule.subset_span ⟨i, rfl⟩⟩
  refine ⟨a, fun h => hw ?_⟩
  have hnat := wedgeAt_compContinuousLinearMap a b (Φ : C × S →L[ℝ] E)
  rw [h] at hnat
  have ha : a.compContinuousLinearMap (Φ : C × S →L[ℝ] E) =
      det.compContinuousLinearMap (ContinuousLinearMap.fst ℝ C S) := by
    ext u
    simp [a, Function.comp_def]
  rw [ha] at hnat
  have hval := wedgeAt_fst det (b.compContinuousLinearMap (Φ : C × S →L[ℝ] E)) (⇑e) w'
  rw [hnat] at hval
  have hone : det (⇑e) = 1 := e.det_self
  rw [hone, one_mul] at hval
  refine Eq.trans (congrArg b (funext fun i => ?_)) hval.symm
  simp [Φ, w']

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

/-- There is a smooth form with a given value at a given point. -/
theorem exists_isSmoothForm_apply_eq {k : ℕ} (x : M)
    (a : EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) :
    ∃ κ : (y : M) → TangentSpace (𝓡 n) y [⋀^Fin k]→L[ℝ] ℝ, IsSmoothForm (𝓡 n) κ ∧ κ x = a := by
  have hsrc : IsOpen (extChartAt (𝓡 n) x).source := isOpen_extChartAt_source x
  obtain ⟨W, hWc, hWsub, hxW⟩ : ∃ W, IsClosed W ∧ W ⊆ (extChartAt (𝓡 n) x).source ∧ x ∈ W :=
    ⟨{x}, isClosed_singleton, singleton_subset_iff.2 (mem_extChartAt_source x), rfl⟩
  obtain ⟨κ, hκ, heq, -⟩ := BoundaryKernel.exists_isSmoothForm_eq_outside
    (η := LocalCohomology.chartForm (I := 𝓡 n) x fun _ => a) hsrc.isClosed_compl hWc.isOpen_compl
    (compl_subset_compl.2 hWsub) fun y hy =>
      LocalCohomology.contDiffWithinAt_chartForm (notMem_compl_iff.1 hy) contDiffWithinAt_const
  refine ⟨κ, hκ, (heq x fun h => h hxW).1.trans ?_⟩
  refine ContinuousAlternatingMap.ext fun u => congrArg a (funext fun i => ?_)
  exact tangentCoordChange_self (I := 𝓡 n) (v := u i) (mem_extChartAt_source x)

/-- **Nondegeneracy**: a smooth form whose wedge products with all smooth forms of complementary
degree have integral zero is zero. -/
theorem eq_zero_of_forall_integral_wedge_eq_zero (o : Orientation (𝓡 n) M) {p q : ℕ}
    (hpq : p + q = n) {θ : (y : M) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ}
    (hθ : IsSmoothForm (𝓡 n) θ)
    (h : ∀ κ : (y : M) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ, IsSmoothForm (𝓡 n) κ →
      integral (𝓡 n) o (wedgeForms κ θ) = 0) : θ = 0 := by
  classical
  funext x
  by_contra hne
  have hk : p + q = finrank ℝ (EuclideanSpace ℝ (Fin n)) := by rwa [finrank_euclideanSpace_fin]
  obtain ⟨a, ha⟩ := WedgeAlgebra.exists_wedgeAt_ne_zero hk
    (b := show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from θ x) hne
  obtain ⟨κ, hκ, hκx⟩ := exists_isSmoothForm_apply_eq x a
  have hT := WedgeAlgebra.isSmoothForm_wedgeForms hκ hθ
  set T := wedgeForms κ θ
  set b : Basis (Fin (p + q)) ℝ (EuclideanSpace ℝ (Fin n)) :=
    (finBasis ℝ _).reindex (finCongr hk.symm)
  set e := extChartAt (𝓡 n) x
  set coef : ((y : M) → TangentSpace (𝓡 n) y [⋀^Fin (p + q)]→L[ℝ] ℝ) → M → ℝ :=
    fun η y => formInChartB (𝓡 n) x η (e y) b with hcoef
  have hsrc : IsOpen e.source := isOpen_extChartAt_source x
  have hcoefs : ∀ η, IsSmoothForm (𝓡 n) η → ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ (coef η) e.source :=
    fun η hη => ((ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin n)) ℝ ⇑b).contDiff
      |>.comp_contDiffOn (hη x)).contMDiffOn.comp
        (by simpa [e, extChartAt_source] using contMDiffOn_extChartAt (I := 𝓡 n) (x := x))
        fun y hy => e.map_source hy
  have hTx : coef T x ≠ 0 := by
    intro h0
    refine ha ?_
    have hself : formInChartB (𝓡 n) x T (e x) =
        wedgeAt a (show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from θ x) :=
      (formInChart_extChartAt_self T x).trans (by rw [← hκx]; rfl)
    ext u
    refine (alternatingMap_eq_det_smul b (wedgeAt a (show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ
      from θ x)).toAlternatingMap u).trans ?_
    show b.det u • wedgeAt a _ b = 0
    rw [← hself]
    exact smul_eq_zero_of_right _ h0
  set V : Set M := {y | y ∈ e.source ∧ coef T y ≠ 0}
  have hV : IsOpen V :=
    ((hcoefs T hT).continuousOn.isOpen_inter_preimage hsrc isOpen_ne : _)
  obtain ⟨θ₀, K, hθ₀, hK, hKV, -, h0, hint⟩ := LocalCohomology.exists_integral_ne_zero o hk hV
    (show x ∈ V from ⟨mem_extChartAt_source x, hTx⟩) (by
      rw [(isOpen_extChartAt_target x).interior_eq]
      exact mem_extChartAt_target x)
  set g : M → ℝ := fun y => if y ∈ V then coef θ₀ y / coef T y else 0
  have hg : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g := by
    intro y
    by_cases hy : y ∈ V
    · refine ContMDiffAt.congr_of_eventuallyEq ?_
        (eventually_of_mem (hV.mem_nhds hy) fun z hz => if_pos hz)
      exact ((hcoefs θ₀ hθ₀).contMDiffAt (hsrc.mem_nhds hy.1)).div₀
        ((hcoefs T hT).contMDiffAt (hsrc.mem_nhds hy.1)) hy.2
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun hyK => hy (hKV hyK)] with z hz
      show (if z ∈ V then coef θ₀ z / coef T z else 0) = 0
      split_ifs
      · rw [show coef θ₀ z = 0 from ?_, zero_div]
        by_cases hzs : z ∈ e.source
        · show formInChartB (𝓡 n) x θ₀ (e z) b = 0
          rw [formInChart_apply, e.left_inv hzs, h0 z hz]
          rfl
        · exact absurd (by assumption : z ∈ V).1 hzs
      · rfl
  have hgκ : IsSmoothForm (𝓡 n) fun y => g y • κ y := by
    intro c
    have hgc : ContDiffOn ℝ ∞ (fun z => g ((extChartAt (𝓡 n) c).symm z))
        (extChartAt (𝓡 n) c).target :=
      contMDiffOn_iff_contDiffOn.1 (hg.comp_contMDiffOn (contMDiffOn_extChartAt_symm c))
    refine (hgc.smul (hκ c)).congr fun z _ => ?_
    ext u
    rfl
  refine hint ((congrArg _ (funext fun y => ?_)).trans (h _ hgκ))
  have hwedge : wedgeForms (fun y => g y • κ y) θ y = g y • T y :=
    WedgeAlgebra.wedgeAt_smul_left (g y)
      (show EuclideanSpace ℝ (Fin n) [⋀^Fin p]→L[ℝ] ℝ from κ y) _
  rw [hwedge]
  by_cases hy : y ∈ V
  · have hl : ∀ η : (z : M) → TangentSpace (𝓡 n) z [⋀^Fin (p + q)]→L[ℝ] ℝ, coef η y =
        η y fun i => tangentCoordChange (𝓡 n) x y y (b i) := fun η => by
      simp only [hcoef]
      rw [formInChart_apply, e.left_inv hy.1]
    set L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      tangentCoordChange (𝓡 n) x y y
    set L' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      tangentCoordChange (𝓡 n) y x y
    have hinv : ∀ u, L (L' u) = u := fun u =>
      (tangentCoordChange_comp (I := 𝓡 n)
        ⟨⟨mem_extChartAt_source y, hy.1⟩, mem_extChartAt_source y⟩).trans
          (tangentCoordChange_self (I := 𝓡 n) (mem_extChartAt_source y))
    have htop : ∀ (η : EuclideanSpace ℝ (Fin n) [⋀^Fin (p + q)]→L[ℝ] ℝ)
        (u : Fin (p + q) → EuclideanSpace ℝ (Fin n)),
        η u = b.det (L' ∘ u) • η (L ∘ b) := fun η u => by
      refine Eq.trans ?_ (alternatingMap_eq_det_smul b
        (η.compContinuousLinearMap L).toAlternatingMap (L' ∘ u))
      exact congrArg η (funext fun i => (hinv (u i)).symm)
    refine ContinuousAlternatingMap.ext fun u => ?_
    refine (htop (θ₀ y) u).trans (Eq.trans ?_ (congrArg (g y * ·) (htop (T y) u)).symm)
    show b.det (L' ∘ u) * _ = g y * (b.det (L' ∘ u) * _)
    rw [show g y = coef θ₀ y / coef T y from if_pos hy, hl θ₀, hl T]
    have hne' := hy.2
    rw [hl T] at hne'
    field_simp
    rfl
  · rw [show g y = 0 from if_neg hy, zero_smul, h0 y fun hyK => hy (hKV hyK)]

end Manifold
