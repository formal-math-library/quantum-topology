/-
The slice of the gauge action at a regular triple.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The slice of the adjoint action at a regular triple

For a triple `t` in a Lie algebra `L` of matrices whose Casimir `X ↦ ∑ [tₐ, [X, tₐ]]` is injective,
every triple `t + ψ` close to `t` is carried by exactly one small rotation `exp ξ` to the slice
`∑ [tₐ, qₐ] = 0`, with `ξ` smooth in `ψ` and at most a multiple of `ψ`, and the operators
`X ↦ ∑ [tₐ, [X, qₐ]]` at triples `q` close to `t` have left inverses on `L` that depend smoothly
on `q`.

## Main definitions

* `KapustinWitten.StatementNotions.sliceOperator`: the operator `X ↦ ∑ [tₐ, [X, qₐ]]`.

## Main results

* `KapustinWitten.StatementNotions.exists_sliceRotation`: the rotation to the slice.
* `KapustinWitten.StatementNotions.exists_sliceInverse`: the inverse.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KapustinWitten.StatementNotions

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The commutator as a bounded bilinear map. -/
def bracketCLM : 𝔸 →L[ℝ] 𝔸 →L[ℝ] 𝔸 :=
  ContinuousLinearMap.mul ℝ 𝔸 - (ContinuousLinearMap.mul ℝ 𝔸).flip

@[simp] theorem bracketCLM_apply (X Y : 𝔸) : bracketCLM X Y = X * Y - Y * X := rfl

/-- The operator `X ↦ ∑ [tₐ, [X, qₐ]]`, linear in `q`. -/
def sliceOperator (t : Fin 3 → 𝔸) : (Fin 3 → 𝔸) →L[ℝ] 𝔸 →L[ℝ] 𝔸 :=
  ∑ a, ((ContinuousLinearMap.compL ℝ 𝔸 𝔸 𝔸 (bracketCLM (t a))).comp bracketCLM.flip).comp
    (ContinuousLinearMap.proj a)

theorem sliceOperator_apply (t q : Fin 3 → 𝔸) (X : 𝔸) :
    sliceOperator t q X = ∑ a, (t a * (X * q a - q a * X) - (X * q a - q a * X) * t a) := by
  simp [sliceOperator]

/-- Triples with values in a Lie algebra give operators preserving it. -/
theorem sliceOperator_mem {L : Submodule ℝ 𝔸} (hL : ∀ X ∈ L, ∀ Y ∈ L, X * Y - Y * X ∈ L)
    {t q : Fin 3 → 𝔸} (ht : ∀ a, t a ∈ L) (hq : ∀ a, q a ∈ L) {X : 𝔸} (hX : X ∈ L) :
    sliceOperator t q X ∈ L := by
  rw [sliceOperator_apply]
  exact L.sum_mem fun a _ => hL _ (ht a) _ (hL _ hX _ (hq a))

variable [FiniteDimensional ℝ 𝔸] {L : Submodule ℝ 𝔸} {t : Fin 3 → 𝔸}

omit L in
/-- A bounded projection onto a subspace. -/
theorem exists_projection (L : Submodule ℝ 𝔸) :
    ∃ π : 𝔸 →L[ℝ] 𝔸, (∀ X, π X ∈ L) ∧ ∀ X ∈ L, π X = X := by
  obtain ⟨p, hp⟩ := L.subtype.exists_leftInverse_of_injective L.ker_subtype
  exact ⟨(L.subtype.comp p).toContinuousLinearMap, fun X => (p X).2,
    fun X hX => congrArg Subtype.val (LinearMap.congr_fun hp ⟨X, hX⟩)⟩

/-- The operator completed by the identity on a complement is invertible at the triple. -/
theorem isInvertible_completedOperator (hL : ∀ X ∈ L, ∀ Y ∈ L, X * Y - Y * X ∈ L)
    (ht : ∀ a, t a ∈ L) (hinj : ∀ X ∈ L, sliceOperator t t X = 0 → X = 0)
    {π : 𝔸 →L[ℝ] 𝔸} (hπ : ∀ X, π X ∈ L) (hπL : ∀ X ∈ L, π X = X) :
    ((sliceOperator t t).comp π + (ContinuousLinearMap.id ℝ 𝔸 - π)).IsInvertible := by
  set T := (sliceOperator t t).comp π + (ContinuousLinearMap.id ℝ 𝔸 - π) with hT
  have hker : Function.Injective T.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro X hX
    have hX' : sliceOperator t t (π X) + (X - π X) = 0 := hX
    have h1 : π (X - π X) = 0 := by rw [map_sub, hπL _ (hπ X), sub_self]
    have h2 := congrArg π hX'
    rw [map_add, map_zero, h1, add_zero, hπL _ (sliceOperator_mem hL ht ht (hπ X))] at h2
    rw [h2, zero_add, sub_eq_zero] at hX'
    rw [hX']
    exact hinj _ (hπ X) h2
  exact ⟨(LinearEquiv.ofInjectiveEndo T.toLinearMap hker).toContinuousLinearEquiv, by ext X; rfl⟩

/-- **Smooth left inverses near the triple.** -/
theorem exists_sliceInverse (hL : ∀ X ∈ L, ∀ Y ∈ L, X * Y - Y * X ∈ L) (ht : ∀ a, t a ∈ L)
    (hinj : ∀ X ∈ L, sliceOperator t t X = 0 → X = 0) :
    ∃ (δ : ℝ) (R : (Fin 3 → 𝔸) → 𝔸 →L[ℝ] 𝔸), 0 < δ ∧
      ContDiffOn ℝ ∞ R (Metric.ball t δ) ∧
      ∀ q ∈ Metric.ball t δ, ∀ X ∈ L, R q (sliceOperator t q X) = X := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  obtain ⟨π, hπ, hπL⟩ := exists_projection L
  set T : (Fin 3 → 𝔸) → 𝔸 →L[ℝ] 𝔸 := fun q =>
    (sliceOperator t q).comp π + (ContinuousLinearMap.id ℝ 𝔸 - π)
  have hT : ContDiff ℝ ω T :=
    ((sliceOperator t).contDiff.clm_comp contDiff_const).add contDiff_const
  have hinv := isInvertible_completedOperator hL ht hinj hπ hπL
  have hR : ContDiffAt ℝ ω (fun q => ContinuousLinearMap.inverse (T q)) t :=
    (ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse (n := ω) (e := T t) hinv).comp t
      hT.contDiffAt
  obtain ⟨E₀, hE₀⟩ := hinv
  have hnear : ∀ᶠ q in 𝓝 t, (T q).IsInvertible := hT.continuous.continuousAt.eventually
    (show ∀ᶠ f in 𝓝 (T t), f.IsInvertible from by
      have h := E₀.nhds
      rw [hE₀] at h
      exact h)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hR.eventually (by simp)).and hnear)
  refine ⟨δ, fun q => ContinuousLinearMap.inverse (T q), hδ,
    fun q hq => ((hball q hq).1.of_le le_top).contDiffWithinAt, fun q hq X hX => ?_⟩
  have hTX : T q X = sliceOperator t q X := by simp [T, hπL X hX]
  rw [← hTX, (hball q hq).2.inverse_apply_eq]

/-- **The rotation to the slice.** -/
theorem exists_sliceRotation (hL : ∀ X ∈ L, ∀ Y ∈ L, X * Y - Y * X ∈ L) (ht : ∀ a, t a ∈ L)
    (hinj : ∀ X ∈ L, sliceOperator t t X = 0 → X = 0)
    (hAd : ∀ ξ ∈ L, ∀ X ∈ L, NormedSpace.exp ξ * X * NormedSpace.exp (-ξ) ∈ L) :
    ∃ (δ C : ℝ) (ξ : (Fin 3 → 𝔸) → 𝔸), 0 < δ ∧ ContDiffOn ℝ ∞ ξ (Metric.ball 0 δ) ∧
      ∀ ψ ∈ Metric.ball (0 : Fin 3 → 𝔸) δ, (∀ a, ψ a ∈ L) → ξ ψ ∈ L ∧ ‖ξ ψ‖ ≤ C * ‖ψ‖ ∧
        ∑ a, (t a * (NormedSpace.exp (ξ ψ) * (t a + ψ a) * NormedSpace.exp (-ξ ψ)) -
          NormedSpace.exp (ξ ψ) * (t a + ψ a) * NormedSpace.exp (-ξ ψ) * t a) = 0 := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  have : CompleteSpace (𝔸 × (Fin 3 → 𝔸)) := FiniteDimensional.complete ℝ _
  obtain ⟨π, hπ, hπL⟩ := exists_projection L
  set S : 𝔸 × (Fin 3 → 𝔸) → 𝔸 := fun x => ∑ a, bracketCLM (t a)
    (NormedSpace.exp (π x.1) * (t a + x.2 a) * NormedSpace.exp (-π x.1)) with hS
  set f : 𝔸 × (Fin 3 → 𝔸) → 𝔸 × (Fin 3 → 𝔸) := fun x =>
    (π (S x) + (x.1 - π x.1), x.2) with hf
  have hexp : ContDiff ℝ ω (NormedSpace.exp : 𝔸 → 𝔸) :=
    contDiff_iff_contDiffAt.2 fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt
  have hfsmooth : ContDiff ℝ ω f := by
    refine (((π.contDiff.comp (ContDiff.sum fun a _ => (bracketCLM (t a)).contDiff.comp ?_))).add
      (contDiff_fst.sub (π.contDiff.comp contDiff_fst))).prodMk contDiff_snd
    exact ((hexp.comp (π.contDiff.comp contDiff_fst)).mul (contDiff_const.add
      ((contDiff_apply ℝ 𝔸 a).comp contDiff_snd))).mul
        (hexp.comp (π.contDiff.comp contDiff_fst).neg)
  have hf0 : f 0 = 0 := by simp [hf, hS]
  -- the derivative at the origin
  set T := (sliceOperator t t).comp π + (ContinuousLinearMap.id ℝ 𝔸 - π)
  obtain ⟨E₀, hE₀⟩ := isInvertible_completedOperator hL ht hinj hπ hπL
  set B : (Fin 3 → 𝔸) →L[ℝ] 𝔸 :=
    π.comp (∑ a, (bracketCLM (t a)).comp (ContinuousLinearMap.proj a)) with hB
  set f' : 𝔸 × (Fin 3 → 𝔸) →L[ℝ] 𝔸 × (Fin 3 → 𝔸) :=
    (T.comp (ContinuousLinearMap.fst ℝ _ _) + B.comp (ContinuousLinearMap.snd ℝ _ _)).prod
      (ContinuousLinearMap.snd ℝ _ _) with hf'
  have hd : HasFDerivAt f f' 0 := by
    have he : HasFDerivAt (fun x : 𝔸 × (Fin 3 → 𝔸) => NormedSpace.exp (π x.1))
        (π.comp (ContinuousLinearMap.fst ℝ _ _)) 0 := by
      simpa [Function.comp_def, ContinuousLinearMap.one_def] using
        (show HasFDerivAt (NormedSpace.exp : 𝔸 → 𝔸) (1 : 𝔸 →L[ℝ] 𝔸)
        (π.comp (ContinuousLinearMap.fst ℝ 𝔸 (Fin 3 → 𝔸)) 0) by
          simpa using hasFDerivAt_exp_zero).comp (0 : 𝔸 × (Fin 3 → 𝔸))
        (π.comp (ContinuousLinearMap.fst ℝ 𝔸 (Fin 3 → 𝔸))).hasFDerivAt
    have hn : HasFDerivAt (fun x : 𝔸 × (Fin 3 → 𝔸) => NormedSpace.exp (-π x.1))
        (-(π.comp (ContinuousLinearMap.fst ℝ 𝔸 (Fin 3 → 𝔸)))) 0 := by
      simpa [Function.comp_def, ContinuousLinearMap.one_def] using
        (show HasFDerivAt (NormedSpace.exp : 𝔸 → 𝔸) (1 : 𝔸 →L[ℝ] 𝔸)
        ((-(π.comp (ContinuousLinearMap.fst ℝ 𝔸 (Fin 3 → 𝔸)))) 0) by
          simpa using hasFDerivAt_exp_zero).comp (0 : 𝔸 × (Fin 3 → 𝔸))
        (-(π.comp (ContinuousLinearMap.fst ℝ 𝔸 (Fin 3 → 𝔸)))).hasFDerivAt
    have hsum : HasFDerivAt (fun x : 𝔸 × (Fin 3 → 𝔸) => π (S x))
        (π.comp (∑ a, (bracketCLM (t a)).comp ((bracketCLM.flip (t a)).comp
          (π.comp (ContinuousLinearMap.fst ℝ _ _)) +
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => 𝔸) a).comp
              (ContinuousLinearMap.snd ℝ 𝔸 (Fin 3 → 𝔸))))) 0 := by
      refine π.hasFDerivAt.comp 0 (HasFDerivAt.fun_sum fun a _ =>
        (bracketCLM (t a)).hasFDerivAt.comp (0 : 𝔸 × (Fin 3 → 𝔸)) ?_)
      have hm : HasFDerivAt (fun x : 𝔸 × (Fin 3 → 𝔸) => t a + x.2 a)
          ((ContinuousLinearMap.proj a).comp (ContinuousLinearMap.snd ℝ _ _)) 0 :=
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => 𝔸) a).comp
          (ContinuousLinearMap.snd ℝ 𝔸 (Fin 3 → 𝔸))).hasFDerivAt).const_add (t a)
      refine ((he.mul' hm).mul' hn).congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
      simp
      abel
    refine ((hsum.add ((ContinuousLinearMap.fst ℝ 𝔸 (Fin 3 → 𝔸)).hasFDerivAt.sub
      (π.hasFDerivAt.comp 0 (ContinuousLinearMap.fst ℝ 𝔸 (Fin 3 → 𝔸)).hasFDerivAt))).prodMk
        (ContinuousLinearMap.snd ℝ 𝔸 (Fin 3 → 𝔸)).hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun x => ?_)
    have hpi := hπL _ (sliceOperator_mem hL ht ht (hπ x.1))
    have hsl : ∀ X, sliceOperator t t X = ∑ a, bracketCLM (t a) (bracketCLM X (t a)) := fun X => by
      simp [sliceOperator_apply]
    refine Prod.ext ?_ rfl
    simp only [hf', T, hB, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', FunLike.coe_sum,
      Finset.sum_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.id_apply, sub_apply, map_add, Finset.sum_add_distrib, ← hsl, hpi]
    abel
  let e : (𝔸 × (Fin 3 → 𝔸)) ≃L[ℝ] 𝔸 × (Fin 3 → 𝔸) := (LinearEquiv.ofInjectiveEndo
    f'.toLinearMap (by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨X, ψ⟩ h
      obtain ⟨h1, rfl⟩ : T X + B ψ = 0 ∧ ψ = 0 := by simpa [hf', Prod.ext_iff] using h
      have h1 : T X = 0 := by simpa using h1
      have hX : E₀ X = 0 := by rw [← ContinuousLinearEquiv.coe_coe, hE₀]; exact h1
      simp [(map_eq_zero_iff _ E₀.injective).1 hX])).toContinuousLinearEquiv
  have hd' : HasFDerivAt f (e : 𝔸 × (Fin 3 → 𝔸) →L[ℝ] 𝔸 × (Fin 3 → 𝔸)) 0 :=
    hd.congr_fderiv (by ext x <;> rfl)
  have hω : (ω : WithTop ℕ∞) ≠ 0 := by simp
  set H := (hfsmooth.contDiffAt (x := 0)).toOpenPartialHomeomorph f hd' hω with hH
  have h0 : (0 : 𝔸 × (Fin 3 → 𝔸)) ∈ H.target :=
    hf0 ▸ ContDiffAt.image_mem_toOpenPartialHomeomorph_target _ hd' hω
  have hsymm0 : H.symm 0 = 0 := by
    have h := H.left_inv (ContDiffAt.mem_toOpenPartialHomeomorph_source
      (hfsmooth.contDiffAt (x := 0)) hd' hω)
    rwa [show H 0 = 0 from hf0] at h
  have hHs : ContDiffAt ℝ ω H.symm 0 :=
    H.contDiffAt_symm h0 (by rw [hsymm0]; exact hd') hfsmooth.contDiffAt
  set j : (Fin 3 → 𝔸) → 𝔸 × (Fin 3 → 𝔸) := fun ψ => (0, ψ)
  have hj : ContDiff ℝ ω j := contDiff_const.prodMk contDiff_id
  set ξ : (Fin 3 → 𝔸) → 𝔸 := fun ψ => (H.symm (j ψ)).1 with hξ
  have hξ0 : ξ 0 = 0 := by
    simp only [hξ, j]
    rw [Prod.mk_zero_zero, hsymm0]
    rfl
  have hξω : ContDiffAt ℝ ω ξ 0 :=
    (contDiffAt_fst.comp _ ((show ContDiffAt ℝ ω H.symm (j 0) from hHs).comp 0 hj.contDiffAt) :)
  obtain ⟨K, U, hU, hlip⟩ := (hξω.of_le (le_top (a := (1 : WithTop ℕ∞)))).exists_lipschitzOnWith
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (((hξω.eventually (by simp)).and (hj.continuous.continuousAt.eventually
      (show ∀ᶠ x in 𝓝 (j 0), x ∈ H.target from H.open_target.mem_nhds h0))).and hU)
  refine ⟨δ, K, ξ, hδ, fun ψ hψ => ((hball ψ hψ).1.1.of_le le_top).contDiffWithinAt,
    fun ψ hψ hψL => ?_⟩
  obtain ⟨⟨-, hmem⟩, hψU⟩ := hball ψ hψ
  have hinvf : f (H.symm (j ψ)) = j ψ := H.right_inv hmem
  set x := H.symm (j ψ) with hx
  obtain ⟨h1, h2⟩ : π (S x) + (x.1 - π x.1) = 0 ∧ x.2 = ψ := by
    simpa [hf, j, Prod.ext_iff] using hinvf
  have h3 : π (x.1 - π x.1) = 0 := by rw [map_sub, hπL _ (hπ _), sub_self]
  have h4 := congrArg π h1
  rw [map_add, map_zero, h3, add_zero, hπL _ (hπ _)] at h4
  rw [h4, zero_add, sub_eq_zero] at h1
  have hxL : x.1 ∈ L := h1 ▸ hπ _
  have hSL : S x ∈ L := by
    refine L.sum_mem fun a _ => hL _ (ht a) _ (hAd _ (hπ _) _ (add_mem (ht a) ?_))
    rw [h2]
    exact hψL a
  refine ⟨hxL, ?_, ?_⟩
  · simpa [hξ0] using hlip.norm_sub_le hψU (mem_of_mem_nhds hU)
  · have hS0 : S x = 0 := by rw [← hπL _ hSL, h4]
    simpa [hS, ← h1, h2, hξ, ← hx] using hS0

end KapustinWitten.StatementNotions

end
