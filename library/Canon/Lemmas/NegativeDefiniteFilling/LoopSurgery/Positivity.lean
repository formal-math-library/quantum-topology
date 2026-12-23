/-
The orientation induced by an almost complex structure is locally constant.
-/
import Canon.FloerAnalysis.SpinCFour
import Canon.Lemmas.Manifold.Orientation.Frame

/-!
# Orientations of continuous families of complex structures

A complex structure of a four-dimensional space gives one orientation to all bases
`(v, J v, w, J w)`.  For a continuous family of complex structures of tangent spaces, whether it is
the orientation of the manifold is locally constant.

## Main definitions

* `FloerAnalysis.InducesOrientationAt oX x J`: the clause on orientations of
  `IsAlmostComplexFamilyOn` at one point.

## Main results

* `FloerAnalysis.eventually_inducesOrientationAt_iff`: it is locally constant.
* `FloerAnalysis.inducesOrientationAt_of_preconnected`: it propagates along connected families.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

/-- The bases `(a, J a, b, J b)` are positive at `x`. -/
def InducesOrientationAt {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold (𝓡∂ 4) ∞ X] (oX : Manifold.Orientation (𝓡∂ 4) X) (x : X)
    (J : TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x) : Prop :=
  ∀ b : Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) x), b 1 = J (b 0) → b 3 = J (b 2) →
    (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = oX.toFun x

section Linear

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {J : V →ₗ[ℝ] V}

/-- The determinant in one quadruple basis of another quadruple is not negative. -/
theorem det_quadruple_nonneg (hJ : ∀ v, J (J v) = -v) (b : Basis (Fin 4) ℝ V)
    (h₁ : b 1 = J (b 0)) (h₃ : b 3 = J (b 2)) (v w : V) :
    0 ≤ b.det ![v, J v, w, J w] := by
  have hJ1 : J (b 1) = -b 0 := by rw [h₁, hJ]
  have hJ3 : J (b 3) = -b 2 := by rw [h₃, hJ]
  have hv : ∀ v, b.repr (J v) 0 = -b.repr v 1 ∧ b.repr (J v) 1 = b.repr v 0 ∧
      b.repr (J v) 2 = -b.repr v 3 ∧ b.repr (J v) 3 = b.repr v 2 := fun v => by
    have e : J v = b.repr v 0 • b 1 + b.repr v 1 • -b 0 + b.repr v 2 • b 3 +
        b.repr v 3 • -b 2 := by
      have h := congrArg J (b.sum_repr v)
      simp only [Fin.sum_univ_four, map_add, map_smul, hJ1, hJ3, ← h₁, ← h₃] at h
      exact h.symm
    rw [e]
    simp
  have key : b.det ![v, J v, w, J w] =
      (b.repr v 0 * b.repr w 2 - b.repr v 1 * b.repr w 3 - b.repr v 2 * b.repr w 0 +
          b.repr v 3 * b.repr w 1) ^ 2 +
        (b.repr v 0 * b.repr w 3 + b.repr v 1 * b.repr w 2 - b.repr v 2 * b.repr w 1 -
          b.repr v 3 * b.repr w 0) ^ 2 := by
    obtain ⟨v0, v1, v2, v3⟩ := hv v
    obtain ⟨w0, w1, w2, w3⟩ := hv w
    rw [Basis.det_apply, Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ, Matrix.det_fin_three, Basis.toMatrix_apply, Fin.succAbove, v0, v1,
      v2, v3, w0, w1, w2, w3]
    ring
  rw [key]
  positivity

/-- Every vector other than zero begins a quadruple basis of a complex structure. -/
theorem exists_quadruple_basis_of_ne_zero (hV : finrank ℝ V = 4)
    (hJ : ∀ v, J (J v) = -v) {v : V} (hv : v ≠ 0) :
    ∃ b : Basis (Fin 4) ℝ V, b 0 = v ∧ b 1 = J (b 0) ∧ b 3 = J (b 2) := by
  obtain ⟨w, hw⟩ : ∃ w, w ∉ Submodule.span ℝ (Set.range ![v, J v]) := by
    by_contra! h
    have h2 : finrank ℝ (⊤ : Submodule ℝ V) ≤ 2 := by
      rw [← Submodule.eq_top_iff'.2 h]
      exact (finrank_range_le_card _).trans_eq (Fintype.card_fin 2)
    rw [finrank_top, hV] at h2
    omega
  have hli : LinearIndependent ℝ ![v, J v, w, J w] := by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    simp only [Fin.sum_univ_four, Matrix.cons_val] at hg
    have hg' := congrArg J hg
    simp only [map_add, map_smul, hJ, map_zero] at hg'
    have hcd : g 2 * g 2 + g 3 * g 3 = 0 := by
      by_contra hne
      refine hw ?_
      have e : (g 2 * g 2 + g 3 * g 3) • w =
          (-(g 2 * g 0 + g 3 * g 1)) • v + (-(g 2 * g 1 - g 3 * g 0)) • J v := by
        linear_combination (norm := module) g 2 • hg - g 3 • hg'
      rw [← inv_smul_smul₀ hne w, e]
      refine Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.smul_mem _ _ ?_)
        (Submodule.smul_mem _ _ ?_))
      exacts [Submodule.subset_span ⟨0, rfl⟩, Submodule.subset_span ⟨1, rfl⟩]
    obtain ⟨h2, h3⟩ : g 2 = 0 ∧ g 3 = 0 := mul_self_add_mul_self_eq_zero.1 hcd
    have hab : (g 0 * g 0 + g 1 * g 1) • v = 0 := by
      rw [h2, h3] at hg hg'
      linear_combination (norm := module) g 0 • hg - g 1 • hg'
    obtain ⟨h0, h1⟩ := mul_self_add_mul_self_eq_zero.1 ((smul_eq_zero.1 hab).resolve_right hv)
    intro i
    fin_cases i <;> assumption
  exact ⟨basisOfLinearIndependentOfCardEqFinrank hli (by rw [hV, Fintype.card_fin]),
    by simp, by simp, by simp⟩

/-- A complex structure has a quadruple basis. -/
theorem exists_quadruple_basis (hV : finrank ℝ V = 4)
    (hJ : ∀ v, J (J v) = -v) : ∃ b : Basis (Fin 4) ℝ V, b 1 = J (b 0) ∧ b 3 = J (b 2) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨b, -, hb⟩ := exists_quadruple_basis_of_ne_zero hV hJ hv
  exact ⟨b, hb⟩

end Linear

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X}

/-- One quadruple basis decides the orientation. -/
theorem inducesOrientationAt_iff {x : X} {J : TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}
    (hJ : ∀ v, J (J v) = -v) (b : Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) x)) (h₁ : b 1 = J (b 0))
    (h₃ : b 3 = J (b 2)) :
    InducesOrientationAt oX x J ↔
      (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = oX.toFun x := by
  refine ⟨fun h => h b h₁ h₃, fun h b' h₁' h₃' => Eq.trans ?_ h⟩
  rw [eq_comm, Basis.orientation_eq_iff_det_pos]
  refine lt_of_le_of_ne ?_ (Ne.symm ((Basis.isUnit_det _ _).ne_zero))
  have hd := det_quadruple_nonneg (J := (J : TangentSpace (𝓡∂ 4) x →ₗ[ℝ] _)) hJ b h₁ h₃ (b' 0) (b' 2)
  refine hd.trans_eq ?_
  rw [Basis.det_reindex]
  congr 1
  funext i
  simp only [Function.comp_apply, Basis.reindex_apply, finCongr_symm, finCongr_apply,
    Fin.cast_cast, Fin.cast_eq_self]
  fin_cases i <;> simp [h₁', h₃']

/-- A vector extends to a field continuous at its point. -/
theorem exists_continuousAt_section {Z : Type*} [TopologicalSpace Z] {b : Z → X} {z₀ : Z}
    (hb : ContinuousAt b z₀) (v : TangentSpace (𝓡∂ 4) (b z₀)) :
    ∃ s : ∀ z, TangentSpace (𝓡∂ 4) (b z),
      ContinuousAt (fun z => (⟨b z, s z⟩ : TangentBundle (𝓡∂ 4) X)) z₀ ∧ s z₀ = v := by
  set e := trivializationAt (EuclideanSpace ℝ (Fin 4)) (TangentSpace (𝓡∂ 4)) (b z₀)
  have hxe : b z₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  refine ⟨fun z => e.symm (b z) (e ⟨b z₀, v⟩).2, ?_, e.symm_apply_apply_mk hxe v⟩
  have h1 : ContinuousAt
      (fun z => e.toOpenPartialHomeomorph.symm (b z, (e ⟨b z₀, v⟩).2)) z₀ :=
    (e.toOpenPartialHomeomorph.continuousAt_symm
      (by rw [e.target_eq]; exact ⟨hxe, trivial⟩)).comp
      (f := fun z => (b z, (e ⟨b z₀, v⟩).2)) (hb.prodMk continuousAt_const)
  refine h1.congr ?_
  filter_upwards [hb.preimage_mem_nhds (e.open_baseSet.mem_nhds hxe)] with z hz
  exact (e.mk_symm hz _).symm

/-- Comparison of two points by a map which matches the orientations. -/
theorem inducesOrientationAt_iff_of_det_pos {x x₀ : X}
    {J : TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}
    {J₀ : TangentSpace (𝓡∂ 4) x₀ →L[ℝ] TangentSpace (𝓡∂ 4) x₀}
    (hJ : ∀ v, J (J v) = -v) (hJ₀ : ∀ v, J₀ (J₀ v) = -v)
    (A : TangentSpace (𝓡∂ 4) x ≃ₗ[ℝ] TangentSpace (𝓡∂ 4) x₀)
    (hA : _root_.Orientation.map _ A (oX.toFun x) = oX.toFun x₀)
    (q : Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) x₀)) (hq1 : q 1 = J₀ (q 0)) (hq3 : q 3 = J₀ (q 2))
    (v w : TangentSpace (𝓡∂ 4) x) (hd : 0 < q.det fun i => A (![v, J v, w, J w] i)) :
    InducesOrientationAt oX x J ↔ InducesOrientationAt oX x₀ J₀ := by
  obtain ⟨hli, hsp⟩ := (Basis.is_basis_iff_det q).2 (isUnit_iff_ne_zero.2 hd.ne')
  let C : Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) x₀) := Basis.mk hli hsp.ge
  let B : Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) x) := C.map A.symm
  have hBi : ∀ i, B i = ![v, J v, w, J w] i := fun i => by simp [B, C]
  rw [inducesOrientationAt_iff hJ B ((hBi 1).trans (congrArg J (hBi 0)).symm)
      ((hBi 3).trans (congrArg J (hBi 2)).symm),
    inducesOrientationAt_iff hJ₀ q hq1 hq3, ← hA,
    ← (_root_.Orientation.map _ A).injective.eq_iff, ← Basis.orientation_map]
  suffices h : ((B.reindex (finCongr finrank_euclideanSpace_fin.symm)).map A).orientation =
      (q.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation by rw [h]
  rw [eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_reindex]
  refine hd.trans_eq ?_
  congr 1
  funext i
  simp [hBi]

/-- **Inducing the orientation is locally constant in a continuous family.** -/
theorem eventually_inducesOrientationAt_iff {Z : Type*} [TopologicalSpace Z] {b : Z → X}
    {J : ∀ z, TangentSpace (𝓡∂ 4) (b z) →L[ℝ] TangentSpace (𝓡∂ 4) (b z)} {z₀ : Z}
    (hb : ContinuousAt b z₀) (hsq : ∀ᶠ z in 𝓝 z₀, ∀ v, J z (J z v) = -v)
    (hc : ∀ f : ∀ z, TangentSpace (𝓡∂ 4) (b z),
      ContinuousAt (fun z => (⟨b z, f z⟩ : TangentBundle (𝓡∂ 4) X)) z₀ →
      ContinuousAt (fun z => (⟨b z, J z (f z)⟩ : TangentBundle (𝓡∂ 4) X)) z₀) :
    ∀ᶠ z in 𝓝 z₀,
      InducesOrientationAt oX (b z) (J z) ↔ InducesOrientationAt oX (b z₀) (J z₀) := by
  have : FiniteDimensional ℝ (TangentSpace (𝓡∂ 4) (b z₀)) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 4)))
  obtain ⟨q, hq1, hq3⟩ := exists_quadruple_basis
    (J := (J z₀ : TangentSpace (𝓡∂ 4) (b z₀) →ₗ[ℝ] _)) finrank_euclideanSpace_fin hsq.self_of_nhds
  obtain ⟨s, hs, hs0⟩ := exists_continuousAt_section hb (q 0)
  obtain ⟨s', hs', hs0'⟩ := exists_continuousAt_section hb (q 2)
  let read : ∀ z, TangentSpace (𝓡∂ 4) (b z) → EuclideanSpace ℝ (Fin 4) := fun z u =>
    tangentCoordChange (𝓡∂ 4) (b z) (b z₀) (b z) u
  have hread : ∀ f : ∀ z, TangentSpace (𝓡∂ 4) (b z),
      ContinuousAt (fun z => (⟨b z, f z⟩ : TangentBundle (𝓡∂ 4) X)) z₀ →
      ContinuousAt (fun z => read z (f z)) z₀ :=
    fun f hf => ((FiberBundle.continuousAt_totalSpace _ _).1 hf).2
  let qE : Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) := q
  let d : Z → ℝ := fun z =>
    qE.det ![read z (s z), read z (J z (s z)), read z (s' z), read z (J z (s' z))]
  have hd : ContinuousAt d z₀ := by
    refine (Manifold.continuous_basis_det qE).continuousAt.comp (continuousAt_pi.2 fun i => ?_)
    fin_cases i
    exacts [hread _ hs, hread _ (hc _ hs), hread _ hs', hread _ (hc _ hs')]
  have hd0 : d z₀ = 1 := by
    refine Eq.trans (congrArg qE.det (funext fun i => ?_)) qE.det_self
    have hself : ∀ v, read z₀ v = v := fun v => tangentCoordChange_self (mem_extChartAt_source _)
    fin_cases i
    exacts [(hself _).trans hs0, (hself _).trans ((congrArg (J z₀) hs0).trans hq1.symm),
      (hself _).trans hs0', (hself _).trans ((congrArg (J z₀) hs0').trans hq3.symm)]
  filter_upwards [hsq, hb.eventually (oX.locally_const (b z₀)),
    hd.eventually (lt_mem_nhds (a := (0 : ℝ)) (by rw [hd0]; exact one_pos))] with z hz hA hdz
  obtain ⟨A, hA, hAo⟩ := hA
  refine inducesOrientationAt_iff_of_det_pos hz hsq.self_of_nhds A hAo q hq1 hq3 (s z) (s' z)
    (hdz.trans_eq (congrArg qE.det (funext fun i => ?_)))
  fin_cases i
  exacts [(hA _).symm, (hA _).symm, (hA _).symm, (hA _).symm]

/-- The inducing of the orientation propagates along a connected family. -/
theorem inducesOrientationAt_of_preconnected {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z]
    {b : Z → X} {J : ∀ z, TangentSpace (𝓡∂ 4) (b z) →L[ℝ] TangentSpace (𝓡∂ 4) (b z)}
    (hb : Continuous b) (hsq : ∀ z v, J z (J z v) = -v)
    (hc : ∀ (f : ∀ z, TangentSpace (𝓡∂ 4) (b z)) (z₀ : Z),
      ContinuousAt (fun z => (⟨b z, f z⟩ : TangentBundle (𝓡∂ 4) X)) z₀ →
      ContinuousAt (fun z => (⟨b z, J z (f z)⟩ : TangentBundle (𝓡∂ 4) X)) z₀)
    {z₀ : Z} (h₀ : InducesOrientationAt oX (b z₀) (J z₀)) (z : Z) :
    InducesOrientationAt oX (b z) (J z) := by
  let S := {z | InducesOrientationAt oX (b z) (J z)}
  have hev : ∀ w : Z, ∀ᶠ z in 𝓝 w, z ∈ S ↔ w ∈ S := fun w =>
    eventually_inducesOrientationAt_iff hb.continuousAt (Eventually.of_forall hsq) fun f => hc f w
  have hS : IsClopen S := ⟨⟨isOpen_iff_eventually.2 fun w hw =>
      (hev w).mono fun _ hz h => hw (hz.1 h)⟩,
    isOpen_iff_eventually.2 fun w hw => (hev w).mono fun _ hz => hz.2 hw⟩
  exact (hS.eq_univ ⟨z₀, h₀⟩).symm.subset (mem_univ z)

end FloerAnalysis
