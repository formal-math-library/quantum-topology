/-
Auxiliary facts for integrals of kernels against closed forms.
-/
import Canon.Lemmas.Manifold.DeRhamHomotopy
import Canon.Lemmas.Manifold.LocalCohomology.Duality
import Canon.Lemmas.Manifold.LocalCohomology.MayerVietoris

/-!
# Kernels regularised near a closed set

* `Manifold.BoundaryKernel.exists_isSmoothForm_eq_outside`: a form smooth off a closed set `K`
  agrees outside a given neighbourhood of `K` with a globally smooth form whose values are
  multiples of its values.
* `Manifold.BoundaryKernel.integral_extDeriv_wedge_wedge`: `∫ d((a ∧ b) ∧ c) = ∫ (da ∧ b) ∧ c` for
  closed `b` and `c`.
* `Manifold.BoundaryKernel.exists_exact_eq_near`: an exact form on an open set agrees near a
  closed subset with an exact form of the manifold.
* `Manifold.BoundaryKernel.pullback_comp_apply`: functoriality of pull-backs at one point.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.BoundaryKernel

open LocalCohomology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {k p q : ℕ}

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] in
/-- A smooth form read in the chart at each point. -/
theorem mem_smoothFormsOn_top {U : Set M} {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}
    (h : ∀ x ∈ U, ContDiffWithinAt ℝ ∞ (formInChartB I x η) (range I) (extChartAt I x x)) :
    η ∈ smoothFormsOn (I := I) (fun _ _ => ⊤) U k := fun x hx => ⟨h x hx, trivial⟩

open Classical in
/-- A form with values of degree `k` smooth off a closed set `K` agrees, with its derivative,
outside a given neighbourhood of `K` with a globally smooth form each of whose values is zero or
a multiple of its value off `K`. -/
theorem exists_isSmoothForm_eq_outside {K O : Set M} (hK : IsClosed K) (hO : IsOpen O)
    (hKO : K ⊆ O) {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}
    (hη : ∀ x ∉ K, ContDiffWithinAt ℝ ∞ (formInChartB I x η) (range I) (extChartAt I x x)) :
    ∃ η' : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ, IsSmoothForm I η' ∧
      (∀ x ∉ O, η' x = η x ∧ extDeriv I η' x = extDeriv I η x) ∧
      ∀ x, η' x = 0 ∨ x ∉ K ∧ ∃ r : ℝ, η' x = r • η x := by
  obtain ⟨f, hfK, hfO, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) I
    hK hO.isClosed_compl (disjoint_left.2 fun x hx hx' => hx' (hKO hx))
  set η' : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ := fun x => if x ∈ Kᶜ then f x • η x else 0
  have hs : η' ∈ smoothFormsOn (I := I) (fun _ _ => ⊤) univ k := by
    convert indicator_fun_smul_mem (V := univ) (P := fun _ _ => ⊤) hK.isOpen_compl f.contMDiff
      (mem_smoothFormsOn_top hη) (fun x _ => ?_) using 4
    by_cases hx : x ∈ K
    · exact Or.inl (mem_interior_iff_mem_nhds.2 ((eventually_nhdsSet_iff_forall.1 hfK) x hx))
    · exact Or.inr hx
  refine ⟨η', isSmoothForm_of_forall_contDiffWithinAt fun x => (hs x trivial).1, fun x hx => ?_,
    fun x => ?_⟩
  · have hev : ∀ᶠ y in 𝓝 x, η' y = η y := by
      filter_upwards [(eventually_nhdsSet_iff_forall.1 hfO) x hx,
        hK.isOpen_compl.mem_nhds (fun h => hx (hKO h))] with y hy hyK
      show (if y ∈ Kᶜ then f y • η y else 0) = η y
      rw [if_pos hyK, hy, one_smul]
    exact ⟨hev.self_of_nhds, extDeriv_congr_of_eventuallyEq hev⟩
  · by_cases hx : x ∈ K
    · exact Or.inl (if_neg (not_not.2 hx))
    · exact Or.inr ⟨hx, f x, if_pos hx⟩

open Classical in
/-- An exact form on an open set agrees near a closed subset with an exact form. -/
theorem exists_exact_eq_near {U K : Set M} (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    {ζ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}
    (hζ : ∀ x ∈ U, ContDiffWithinAt ℝ ∞ (formInChartB I x ζ) (range I) (extChartAt I x x)) :
    ∃ (V : Set M) (D : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ), IsOpen V ∧ K ⊆ V ∧
      D ∈ exactForms I M (k + 1) ∧ ∀ x ∈ V, extDeriv I ζ x = D x := by
  obtain ⟨f, hfU, hfK, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) I
    hU.isClosed_compl hK (disjoint_left.2 fun x hx hx' => hx (hKU hx'))
  set ζ' : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ := fun x => if x ∈ U then f x • ζ x else 0
  have hs : ζ' ∈ smoothFormsOn (I := I) (fun _ _ => ⊤) univ k :=
    indicator_fun_smul_mem hU f.contMDiff (mem_smoothFormsOn_top hζ) fun x _ => by
      by_cases hx : x ∈ U
      · exact Or.inr hx
      · exact Or.inl (mem_interior_iff_mem_nhds.2 ((eventually_nhdsSet_iff_forall.1 hfU) x hx))
  refine ⟨interior {x | f x = 1} ∩ U, extDeriv I ζ', isOpen_interior.inter hU,
    subset_inter (fun x hx => mem_interior_iff_mem_nhds.2
      ((eventually_nhdsSet_iff_forall.1 hfK) x hx)) hKU,
    ⟨⟨ζ', isSmoothForm_of_forall_contDiffWithinAt fun x => (hs x trivial).1⟩, rfl⟩,
    fun x hx => extDeriv_congr_of_eventuallyEq ?_⟩
  filter_upwards [(isOpen_interior.inter hU).mem_nhds hx] with y hy
  have h1 : f y = 1 := interior_subset (s := {z | f z = 1}) hy.1
  show ζ y = if y ∈ U then f y • ζ y else 0
  rw [if_pos hy.2, h1, one_smul]

variable [MeasurableSpace E] [BorelSpace E]

omit [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [IsManifold I ∞ M] in
/-- Wedging with the same form commutes with renaming the arguments. -/
theorem wedgeForms_finCongr {k' : ℕ} (e : k' = k)
    {a : (x : M) → TangentSpace I x [⋀^Fin k']→L[ℝ] ℝ}
    {b : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}
    (h : ∀ x v, a x v = b x (v ∘ ⇑(finCongr e.symm)))
    (c : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) (x : M)
    (v : Fin (k' + q) → TangentSpace I x) :
    wedgeForms a c x v = wedgeForms b c x (v ∘ ⇑(finCongr (congrArg (· + q) e.symm))) := by
  subst e
  rw [show a = b from funext fun x => ContinuousAlternatingMap.ext fun v => by simpa using h x v]
  simp

/-- **Integration of a triple product.**  If `b` and `c` are closed, `∫ d((a ∧ b) ∧ c)` is
`∫ (da ∧ b) ∧ c`. -/
theorem integral_extDeriv_wedge_wedge (o : Orientation I M)
    {a : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}
    {b : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ}
    {c : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} (ha : IsSmoothForm I a)
    (hb : IsSmoothForm I b) (hc : IsSmoothForm I c) (hbd : extDeriv I b = 0)
    (hcd : extDeriv I c = 0) :
    integral I o (extDeriv I (wedgeForms (wedgeForms a b) c)) =
      integral I o (wedgeForms (wedgeForms (extDeriv I a) b) c) := by
  have h0 : ∀ {i l : ℕ} (α : (x : M) → TangentSpace I x [⋀^Fin i]→L[ℝ] ℝ) (x : M)
      (v : Fin (i + l) → TangentSpace I x),
      wedgeForms α (0 : (x : M) → TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ) x v = 0 := by
    intro i l α x v
    have h := congrArg (fun T : E [⋀^Fin (i + l)]→L[ℝ] ℝ => T v)
      (WedgeAlgebra.wedgeAt_smul_right (0 : ℝ) (show E [⋀^Fin i]→L[ℝ] ℝ from α x)
        (0 : E [⋀^Fin l]→L[ℝ] ℝ))
    simp only [zero_smul] at h
    exact h
  refine integral_congr_finCongr o (by omega) fun x v => ?_
  rw [WedgeAlgebra.extDeriv_wedgeForms_apply (WedgeAlgebra.isSmoothForm_wedgeForms ha hb) hc x v,
    hcd, h0, smul_zero, add_zero]
  exact wedgeForms_finCongr (Nat.add_right_comm k p 1) (fun y w => by
    rw [WedgeAlgebra.extDeriv_wedgeForms_apply ha hb y w, hbd, h0, smul_zero, add_zero]) c x _

omit [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [IsManifold I ∞ M] in
/-- The pull-back along a composite at a point. -/
theorem pullback_comp_apply {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
    {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P] {f : M → N} {g : N → P} {x : M}
    (hg : MDifferentiableAt I' I'' g (f x)) (hf : MDifferentiableAt I I' f x)
    (η : (z : P) → TangentSpace I'' z [⋀^Fin k]→L[ℝ] ℝ) :
    pullback I I'' (g ∘ f) η x = pullback I I' f (pullback I' I'' g η) x := by
  ext v
  rw [pullback_apply, mfderiv_comp x hg hf]
  rfl

end Manifold.BoundaryKernel
