/-
The correction of a regularised kernel.
-/
import Canon.Lemmas.Manifold.BoundaryKernel.Graph
import Canon.Lemmas.Manifold.Integral.BoundaryStokes
import Canon.Lemmas.Manifold.Integral.InteriorStokes
import Canon.Lemmas.Manifold.Integral.ParametricContinuity
import Canon.Lemmas.Manifold.Integral.ProductStokes
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Manifold.OrientedBoundary

/-!
# The correction of a regularised kernel

Let `M` be compact oriented with boundary `j : N → M` and `η` a kernel on `M × M` which is replaced
near the diagonal by a smooth `η'`.  The facts used for the period formula:

* `Manifold.BoundaryKernel.integral_wedge_eq_of_exact`: a closed form on `N × M` vanishing on
  `N × N` does not see exact forms.
* `Manifold.BoundaryKernel.integral_wedge_pullback_fst`: integration along `M` first.
* `Manifold.BoundaryKernel.exists_neighbourhood_diagonal`: where to regularise.
* `Manifold.BoundaryKernel.pullback_correction_eq_zero`,
  `Manifold.BoundaryKernel.integral_pullback_correction`: the correction `dη' - χ` vanishes on
  `M × ∂₂M`, and its integral over `{x} × M` is the constant of the normalisation for `x` in `∂₂M`.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.BoundaryKernel

open LocalCohomology WedgeAlgebra

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [T2Space M] [CompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  {j : N → M} {oM : Orientation (𝓡∂ (n + 1)) M} {oN : Orientation (𝓡 n) N} {q m k : ℕ}

/-- The integral of the zero form. -/
theorem integral_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold I ∞ X] [T2Space X] [SigmaCompactSpace X] (o : Orientation I X) {i : ℕ}
    {α : (x : X) → TangentSpace I x [⋀^Fin i]→L[ℝ] ℝ} (h : ∀ x, α x = 0) :
    integral I o α = 0 := by
  by_cases hi : i = finrank ℝ E
  · rw [show α = (0 : ℝ) • α from funext fun x => by rw [Pi.smul_apply, h x, smul_zero],
      integral_smul_top o hi, zero_smul]
  · rw [integral, dif_neg hi]

/-- A product with a zero first factor vanishes. -/
theorem wedgeForms_eq_zero_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] {i l : ℕ} {α : (x : X) → TangentSpace I x [⋀^Fin i]→L[ℝ] ℝ}
    {β : (x : X) → TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ} {x : X} (h : α x = 0) :
    wedgeForms α β x = 0 := by
  show wedgeAt (E := E) (α x) (β x) = 0
  rw [h]
  have h' := WedgeAlgebra.wedgeAt_smul_left (E := E) (0 : ℝ) (0 : E [⋀^Fin i]→L[ℝ] ℝ) (β x)
  simp only [zero_smul] at h'
  exact h'

/-- A product with a zero second factor vanishes. -/
theorem wedgeForms_eq_zero_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] {i l : ℕ} {α : (x : X) → TangentSpace I x [⋀^Fin i]→L[ℝ] ℝ}
    {β : (x : X) → TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ} {x : X} (h : β x = 0) :
    wedgeForms α β x = 0 := by
  show wedgeAt (E := E) (α x) (β x) = 0
  rw [h]
  have h' := WedgeAlgebra.wedgeAt_smul_right (E := E) (0 : ℝ) (α x) (0 : E [⋀^Fin l]→L[ℝ] ℝ)
  simp only [zero_smul] at h'
  exact h'

/-- A closed form on `N × M` whose pull-back to `N × N` vanishes pairs equally with forms that
differ by an exact form where it is not zero. -/
theorem integral_wedge_eq_of_exact (hb : oN.IsBoundary j oM) (hj : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ j)
    (hmq : m + q = n + (n + 1))
    {Z : (z : N × M) → TangentSpace ((𝓡 n).prod (𝓡∂ (n + 1))) z [⋀^Fin m]→L[ℝ] ℝ}
    (hZ : IsSmoothForm ((𝓡 n).prod (𝓡∂ (n + 1))) Z) (hZd : extDeriv ((𝓡 n).prod (𝓡∂ (n + 1))) Z = 0)
    (hZ0 : ∀ z, pullback ((𝓡 n).prod (𝓡 n)) ((𝓡 n).prod (𝓡∂ (n + 1))) (Prod.map id j) Z z = 0)
    {Ξ Ξ' D : (z : N × M) → TangentSpace ((𝓡 n).prod (𝓡∂ (n + 1))) z [⋀^Fin q]→L[ℝ] ℝ}
    (hΞ' : IsSmoothForm ((𝓡 n).prod (𝓡∂ (n + 1))) Ξ')
    (hD : D ∈ exactForms ((𝓡 n).prod (𝓡∂ (n + 1))) (N × M) q)
    (h : ∀ z, Z z = 0 ∨ Ξ z = Ξ' z + D z) :
    integral ((𝓡 n).prod (𝓡∂ (n + 1))) (oN.prod oM) (wedgeForms Z Ξ) =
      integral ((𝓡 n).prod (𝓡∂ (n + 1))) (oN.prod oM) (wedgeForms Z Ξ') := by
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n + 1))) =
      n + (n + 1) := by simp
  have hDs : IsSmoothForm ((𝓡 n).prod (𝓡∂ (n + 1))) D := by
    cases q with
    | zero => rw [show D = 0 from hD]; exact isSmoothForm_zero
    | succ q => obtain ⟨⟨ν, hν⟩, rfl⟩ := hD; exact hν.extDeriv
  have heq : wedgeForms Z Ξ = fun z => wedgeForms Z Ξ' z + wedgeForms Z D z := funext fun z => by
    rcases h z with h0 | h1
    · rw [wedgeForms_eq_zero_left h0, wedgeForms_eq_zero_left h0, wedgeForms_eq_zero_left h0,
        add_zero]
    · show wedgeAt (E := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n + 1))) (Z z) (Ξ z) = _
      rw [h1]
      exact WedgeAlgebra.wedgeAt_add_right _ _ _
  rw [heq, integral_add_of_continuousInCharts ((𝓡 n).prod (𝓡∂ (n + 1))) _
    ((isSmoothForm_wedgeForms hZ hΞ').continuousInCharts ((𝓡 n).prod (𝓡∂ (n + 1))))
    ((isSmoothForm_wedgeForms hZ hDs).continuousInCharts ((𝓡 n).prod (𝓡∂ (n + 1))))
    (hmq.trans hdim.symm),
    add_eq_left]
  cases q with
  | zero =>
    exact integral_eq_zero _ fun z => wedgeForms_eq_zero_right (by rw [show D = 0 from hD]; rfl)
  | succ q =>
    obtain ⟨⟨ν, hν⟩, rfl⟩ := hD
    have hs : IsSmoothForm ((𝓡 n).prod (𝓡∂ (n + 1))) (wedgeForms Z ν) :=
      isSmoothForm_wedgeForms hZ hν
    have hsmul : extDeriv ((𝓡 n).prod (𝓡∂ (n + 1))) (wedgeForms Z ν) =
        (-1 : ℝ) ^ m • wedgeForms Z (extDeriv ((𝓡 n).prod (𝓡∂ (n + 1))) ν) := by
      funext z
      ext v
      rw [extDeriv_wedgeForms_apply hZ hν z v, wedgeForms_eq_zero_left (congrFun hZd z)]
      exact zero_add _
    have hst := integral_extDeriv_prod_eq_right (oM := oN) (oN := oM) (oQ := oN) (J' := (𝓡 n)) hj
      (a := n) (l := n) (fun k hk η hη => integral_extDeriv_eq_zero oN (by simpa using hk) hη)
      (fun η hη => hb.integral_extDeriv_eq hj hη) finrank_euclideanSpace_fin.symm
      finrank_euclideanSpace_fin.symm finrank_euclideanSpace_fin.symm
      (by rw [hdim]; omega) hs
    rw [integral_eq_zero (α := pullback ((𝓡 n).prod (𝓡 n)) ((𝓡 n).prod (𝓡∂ (n + 1)))
        (Prod.map id j) (wedgeForms Z ν)) _
      (fun z => by rw [pullback_wedgeForms]; exact wedgeForms_eq_zero_left (hZ0 z)), smul_zero,
      hsmul, integral_smul_top _ (by rw [hdim]; omega)] at hst
    exact (smul_eq_zero.1 hst).resolve_left (pow_ne_zero _ (by norm_num))

/-- The integral over `N × M` of a form of degree `dim M` times a form pulled back from `N`, of
top degree there, is a multiple of the integral of the latter when the integrals of the former
over the copies of `M` are constant where it does not vanish. -/
theorem integral_wedge_pullback_fst (hk : k = n)
    {r : (z : N × M) → TangentSpace ((𝓡 n).prod (𝓡∂ (n + 1))) z [⋀^Fin (n + 1)]→L[ℝ] ℝ}
    (hr : IsSmoothForm ((𝓡 n).prod (𝓡∂ (n + 1))) r)
    {β : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin k]→L[ℝ] ℝ} (hβ : IsSmoothForm (𝓡 n) β) {c : ℝ}
    (hg : ∀ y, β y = 0 ∨ integral (𝓡∂ (n + 1)) oM
      (pullback (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ (n + 1))) (fun x => (y, x)) r) = c) :
    integral ((𝓡 n).prod (𝓡∂ (n + 1))) (oN.prod oM)
        (wedgeForms r (pullback ((𝓡 n).prod (𝓡∂ (n + 1))) (𝓡 n) Prod.fst β)) =
      c * integral (𝓡 n) oN β := by
  have hk' : k = finrank ℝ (EuclideanSpace ℝ (Fin n)) := hk.trans finrank_euclideanSpace_fin.symm
  have hl : n + 1 = finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := finrank_euclideanSpace_fin.symm
  have hm : n + 1 + k = finrank ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [finrank_prod, ← hk', ← hl, Nat.add_comm]
  have hsgn : (-1 : ℝ) ^ ((n + 1) * k) = 1 := by
    subst hk
    rw [Nat.mul_comm]
    exact Even.neg_one_pow (Nat.even_mul_succ_self k)
  rw [← smul_eq_mul, ← integral_smul_top oN hk']
  refine integral_prod_eq_integral_integral oN oM hk' hl hm
    ((isSmoothForm_wedgeForms hr (hβ.pullback contMDiff_fst)).continuousInCharts
      ((𝓡 n).prod (𝓡∂ (n + 1))))
    (β := fun y v => β y (fun b => v (Fin.cast hk' b)) •
      pullback (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ (n + 1))) (fun x => (y, x)) r)
    (fun y x v w => ?_) fun y v => ?_
  · rw [concatFrame_eq_elimVectors v w
      (show k + (n + 1) = n + 1 + k from Nat.add_comm _ _) hk' hl hm]
    refine (WedgeAlgebra.wedgeAt_comm
      (E := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n + 1))) _ _ _).trans ?_
    rw [hsgn, one_smul]
    set v' : Fin k → EuclideanSpace ℝ (Fin n) := fun b => v (Fin.cast hk' b)
    set w' : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) := fun b => w (Fin.cast hl b)
    have hfst : (show (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin k]→L[ℝ] ℝ
        from pullback ((𝓡 n).prod (𝓡∂ (n + 1))) (𝓡 n) Prod.fst β (y, x)) =
        (show EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ from β y).compContinuousLinearMap
          (ContinuousLinearMap.fst ℝ _ _) := by
      ext u
      refine (pullback_apply (I := (𝓡 n).prod (𝓡∂ (n + 1))) (I' := (𝓡 n)) Prod.fst β (y, x)
        u).trans ?_
      rw [mfderiv_fst]
      rfl
    have e := WedgeAlgebra.wedgeAt_fst (show EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ from β y)
      (show (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin (n + 1)]→L[ℝ] ℝ
        from r (y, x)) v' w'
    rw [← hfst] at e
    refine Eq.trans ?_ (e.trans ?_)
    · congr 1
      funext i
      induction i using Fin.addCases with
      | left a =>
        show Sum.elim _ _ ((ContinuousAlternatingMap.appendSlots
          (show k + (n + 1) = n + 1 + k from Nat.add_comm _ _)).symm
            (Fin.cast (Nat.add_comm _ _) (Fin.castAdd (n + 1) a))) = _
        rw [show (ContinuousAlternatingMap.appendSlots
          (show k + (n + 1) = n + 1 + k from Nat.add_comm _ _)).symm
            (Fin.cast (Nat.add_comm _ _) (Fin.castAdd (n + 1) a)) = Sum.inl a from by
              rw [Equiv.symm_apply_eq]; rfl, Fin.append_left]
        rfl
      | right a =>
        show Sum.elim _ _ ((ContinuousAlternatingMap.appendSlots
          (show k + (n + 1) = n + 1 + k from Nat.add_comm _ _)).symm
            (Fin.cast (Nat.add_comm _ _) (Fin.natAdd k a))) = _
        rw [show (ContinuousAlternatingMap.appendSlots
          (show k + (n + 1) = n + 1 + k from Nat.add_comm _ _)).symm
            (Fin.cast (Nat.add_comm _ _) (Fin.natAdd k a)) = Sum.inr a from by
              rw [Equiv.symm_apply_eq]; rfl, Fin.append_right]
        rfl
    · show _ = β y _ * pullback (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ (n + 1))) (fun x => (y, x)) r x _
      rw [pullback_apply]
      congr 2
      funext i
      rw [mfderiv_prod_right]
      rfl
  · rw [integral_smul_top oM hl]
    rcases hg y with h0 | h1
    · show c * β y _ = β y _ * _
      simp [h0]
    · show c * β y _ = β y _ * _
      rw [h1, mul_comm]

variable {A : Set N}

omit [T2Space N] in
/-- A set of pairs of points which contains the diagonal and avoids what must be avoided. -/
theorem exists_neighbourhood_diagonal (hb : oN.IsBoundary j oM) (hj : Continuous j)
    (hA : IsClopen A) {W : Set (N × M)} (hW : IsOpen W) (hGW : ∀ y, (y, j y) ∈ W) :
    ∃ (O : Set (M × M)) (B : Set M), IsOpen O ∧ diagonal M ⊆ O ∧ IsOpen B ∧
      (∀ y ∉ A, j y ∈ B) ∧ (∀ x ∈ B, ∀ y ∈ A, (x, j y) ∉ O) ∧
      ∀ y x, (y, x) ∉ W → (j y, x) ∉ O := by
  have hinj : Function.Injective j := hb.2.1.injective
  obtain ⟨B, B', hB, hB', hjB, hjB', hdisj⟩ := SeparatedNhds.of_isCompact_isCompact
    ((hA.compl.1.isCompact).image hj) (hA.1.isCompact.image hj)
    (disjoint_image_of_injective hinj disjoint_compl_left)
  set C : Set (M × M) := closure B ×ˢ (j '' A) ∪ Prod.map j id '' Wᶜ
  have hC : IsClosed C := (isClosed_closure.prod (hA.1.isCompact.image hj).isClosed).union
    ((hW.isClosed_compl.isCompact.image (hj.prodMap continuous_id)).isClosed)
  refine ⟨Cᶜ, B, hC.isOpen_compl, ?_, hB, fun y hy => hjB (mem_image_of_mem j hy),
    fun x hx y hy h => h (Or.inl ⟨subset_closure hx, mem_image_of_mem j hy⟩),
    fun y x h h' => h' (Or.inr ⟨(y, x), h, rfl⟩)⟩
  rintro ⟨x, x'⟩ (rfl : x = x') (⟨hx, hx'⟩ | ⟨⟨y, z⟩, hz, he⟩)
  · exact (disjoint_left.1 (hdisj.closure_left hB') hx) (hjB' hx')
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact hz (hGW y)


variable {η η' : (z : M × M) →
    TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z [⋀^Fin n]→L[ℝ] ℝ}
  {χ : (z : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z [⋀^Fin (n + 1)]→L[ℝ] ℝ}
  {c : ℝ}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] [IsManifold (𝓡 n) ∞ N]
  [T2Space N] [CompactSpace N] in
/-- A form whose values are zero or multiples of those of `η` off the diagonal vanishes on the part
of the boundary in the second place where `η` does. -/
theorem pullback_eq_zero_of_multiple
    (h0 : ∀ z, η' z = 0 ∨ z ∉ diagonal M ∧ ∃ r : ℝ, η' z = r • η z) {x : M} {y : N}
    (hη : x ≠ j y → pullback ((𝓡∂ (n + 1)).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map id j) η (x, y) = 0) :
    pullback ((𝓡∂ (n + 1)).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map id j) η' (x, y) = 0 := by
  ext u
  rcases h0 (x, j y) with h | ⟨hne, r, hr⟩
  · rw [pullback_apply, show η' (Prod.map id j (x, y)) = 0 from h]
    rfl
  · rw [pullback_apply, show η' (Prod.map id j (x, y)) = r • η (Prod.map id j (x, y)) from hr]
    have h' : pullback ((𝓡∂ (n + 1)).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (Prod.map id j) η (x, y) u = 0 := by
      rw [hη hne]
      rfl
    show r * pullback ((𝓡∂ (n + 1)).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map id j) η (x, y) u = 0
    rw [h', mul_zero]

variable (hη' : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η')
  (hj : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ j)

include hη' hj in
omit [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] in
/-- The correction `dη' - χ` vanishes where `η'` and `χ` do. -/
theorem pullback_correction_eq_zero (hA : IsClosed A)
    (hη'A : ∀ x, ∀ y ∉ A, pullback ((𝓡∂ (n + 1)).prod (𝓡 n))
      ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map id j) η' (x, y) = 0)
    (x : M) {y : N} (hy : y ∉ A)
    (hχ : pullback ((𝓡∂ (n + 1)).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map id j) χ (x, y) = 0) :
    pullback ((𝓡∂ (n + 1)).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map id j)
      (extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η' - χ) (x, y) = 0 := by
  have h1 : pullback ((𝓡∂ (n + 1)).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map id j)
      (extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η') (x, y) = 0 := by
    rw [← extDeriv_pullback hη' (contMDiff_id.prodMap hj),
      extDeriv_congr_of_eventuallyEq (η' := 0), LocalCohomology.extDeriv_zero_apply]
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (hA.isOpen_compl.mem_nhds (show (x, y).2 ∉ A from hy))] with z hz
    exact hη'A z.1 z.2 hz
  ext u
  rw [pullback_apply]
  show pullback _ _ (Prod.map id j) (extDeriv _ η') (x, y) u -
    pullback _ _ (Prod.map id j) χ (x, y) u = 0
  rw [h1, hχ]
  exact sub_zero _

include hη' hj in
/-- **The fibre integral of the correction.**  At the part of the boundary where `η'` vanishes in
the second place, the integral of `dη' - χ` over the second factor is the constant `c` of the
normalisation of `η` at the interior points near it. -/
theorem integral_pullback_correction (hb : oN.IsBoundary j oM)
    (hχs : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) χ) {B : Set M} (hB : IsOpen B)
    (hη'B : ∀ x ∈ B, ∀ y ∈ A, η' (x, j y) = η (x, j y))
    (hη'A : ∀ x, ∀ y ∉ A, pullback ((𝓡∂ (n + 1)).prod (𝓡 n))
      ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map id j) η' (x, y) = 0)
    (hηA : ∀ x, ∀ y ∉ A, x ≠ j y → pullback ((𝓡∂ (n + 1)).prod (𝓡 n))
      ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map id j) η (x, y) = 0)
    (hnorm : ∀ x ∈ (𝓡∂ (n + 1)).interior M,
      integral (𝓡 n) oN
          (pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (fun y => (x, j y)) η) =
        c + integral (𝓡∂ (n + 1)) oM
          (pullback (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (fun y => (x, y)) χ))
    {x₀ : M} (hx₀ : x₀ ∈ B) :
    integral (𝓡∂ (n + 1)) oM (pullback (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (fun y => (x₀, y)) (extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η' - χ)) = c := by
  set G : M → ℝ := fun x => integral (𝓡 n) oN
      (pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (fun y => (x, j y)) η') -
    integral (𝓡∂ (n + 1)) oM
      (pullback (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (fun y => (x, y)) χ)
  have hmk : ∀ x : M, ContMDiff (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ∞
      (fun y : M => (x, y)) := fun x => contMDiff_const.prodMk contMDiff_id
  have hidj : ContMDiff ((𝓡∂ (n + 1)).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ∞
      (Prod.map id j : M × N → M × M) := contMDiff_id.prodMap hj
  have hmkN : ∀ x : M, ContMDiff (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡 n)) ∞ (fun y : N => (x, y)) :=
    fun x => contMDiff_const.prodMk contMDiff_id
  have hcomp : ∀ (x : M) (θ : (z : M × M) →
      TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z [⋀^Fin n]→L[ℝ] ℝ),
      pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (fun y => (x, j y)) θ =
        pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡 n)) (fun y => (x, y))
          (pullback ((𝓡∂ (n + 1)).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
            (Prod.map id j) θ) := fun x θ =>
    pullback_comp (hidj.mdifferentiable (by simp)) ((hmkN x).mdifferentiable (by simp)) θ
  have hG : Continuous G := by
    simp only [G, hcomp]
    exact (continuous_integral_pullback_slice finrank_euclideanSpace_fin.symm oN
      (hη'.pullback hidj)).sub
        (continuous_integral_pullback_slice finrank_euclideanSpace_fin.symm oM hχs)
  have hGc : G x₀ = c := by
    have hcl : x₀ ∈ closure (B ∩ (𝓡∂ (n + 1)).interior M) :=
      ((𝓡∂ (n + 1)).dense_interior.open_subset_closure_inter hB) hx₀
    refine closure_minimal (fun x hx => ?_) (isClosed_eq hG continuous_const) hcl
    have he : pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (fun y => (x, j y)) η' =
        pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (fun y => (x, j y)) η := by
      funext z
      ext u
      have hxz : x ≠ j z := fun h => by
        have hz : j z ∈ (𝓡∂ (n + 1)).boundary M := hb.2.2.1 ▸ mem_range_self z
        exact Set.disjoint_left.1 ((𝓡∂ (n + 1)).disjoint_interior_boundary (M := M)) hx.2 (h ▸ hz)
      by_cases hz : z ∈ A
      · exact congrArg (fun T : (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
          [⋀^Fin n]→L[ℝ] ℝ => T fun i =>
            (show EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) from
              mfderiv (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (fun y => (x, j y)) z (u i)))
          (hη'B x hx.1 z hz)
      · rw [hcomp x η', hcomp x η, pullback_apply]
        refine Eq.trans ?_ (pullback_apply _ _ _ _).symm
        rw [hη'A x z hz, hηA x z hz hxz]
    show _ - _ = c
    rw [he, hnorm x hx.2, add_sub_cancel_right]
  have hl : n + 1 = finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := finrank_euclideanSpace_fin.symm
  set R := extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η' - χ
  have hR : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) R :=
    (smoothForms ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (M × M) (n + 1)).sub_mem hη'.extDeriv hχs
  have hsum : pullback (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (fun y => (x₀, y))
      (extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η') =
      fun y => pullback (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (fun y => (x₀, y)) R y +
        pullback (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (fun y => (x₀, y)) χ y := by
    conv_lhs => rw [show extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η' = R + χ from
      (sub_add_cancel _ _).symm, pullback_add]
    rfl
  have h := congrArg (integral (𝓡∂ (n + 1)) oM) hsum
  rw [integral_add_of_continuousInCharts (𝓡∂ (n + 1)) oM
      ((hR.pullback (hmk _)).continuousInCharts (𝓡∂ (n + 1)))
      ((hχs.pullback (hmk _)).continuousInCharts (𝓡∂ (n + 1))) hl,
    ← extDeriv_pullback hη' (hmk _), hb.integral_extDeriv_eq hj (hη'.pullback (hmk _)),
    ← pullback_comp ((hmk _).mdifferentiable (by simp)) (hj.mdifferentiable (by simp))] at h
  exact (eq_sub_of_add_eq h.symm).trans hGc

end Manifold.BoundaryKernel
