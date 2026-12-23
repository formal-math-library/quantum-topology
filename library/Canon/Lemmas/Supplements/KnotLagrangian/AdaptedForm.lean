/-
Kähler forms for which the shifted conormal of a knot is Lagrangian in the resolved conifold.
-/
import Canon.Lemmas.Supplements.KnotLagrangian.ConifoldFamily
import Canon.Lemmas.Supplements.KnotLagrangian.KnotPotential
import Canon.Lemmas.Supplements.KnotLagrangian.TransferredConormal

/-!
# Kähler forms adapted to a knot

For every knot of the three-sphere the resolved conifold has Kähler forms for which the conifold
transition takes the shifted conormal itself to a Lagrangian.  The area of the zero section is any
small positive number.

## Main result

* `Supplements.exists_isConormalDeformation_const`
-/

open ConifoldTransition ConifoldTransition.ResolvedConifoldTest Matrix Real Set SkeinCount
open FurtherProofs.OoguriVafa
open scoped ContDiff

noncomputable section

namespace Supplements

variable {γ T N N' : ℝ → EuclideanSpace ℝ (Fin 4)}

/-- The torus with `ν = 1` of a smooth family. -/
theorem contDiff_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (ℝ × ℂ) × ℝ → E} (hf : ContDiffOn ℝ ∞ f familyDomain) :
    ContDiff ℝ ∞ (fun y => f (y, 1)) ∧
      ∀ y a, fderiv ℝ (fun y => f (y, 1)) y a = fderiv ℝ f (y, 1) (a, 0) := by
  have h : ∀ y : ℝ × ℂ, ContDiffAt ℝ ∞ f (y, 1) := fun y =>
    hf.contDiffAt (isOpen_familyDomain.mem_nhds (.inr one_ne_zero))
  refine ⟨contDiff_iff_contDiffAt.2 fun y => ContDiffAt.comp (g := f) (f := fun y => (y, (1 : ℝ)))
    y (h y) (contDiff_id.prodMk contDiff_const).contDiffAt, fun y a => ?_⟩
  have h1 : HasFDerivAt (fun y => f (y, 1)) _ y :=
    HasFDerivAt.comp (g := f) (f := fun y => (y, (1 : ℝ))) y
      ((h y).differentiableAt (by simp)).hasFDerivAt (hasFDerivAt_prodMk_left y 1)
  exact DFunLike.congr_fun h1.fderiv a

/-- The derivative of a family of unit vectors is orthogonal to them. -/
theorem dotProduct_fderiv_eq_zero {f : ℝ × ℂ → Fin 3 → ℝ} {y : ℝ × ℂ} {D : ℝ × ℂ →L[ℝ] Fin 3 → ℝ}
    (hf : HasFDerivAt f D y) (h : ∀ y, f y ⬝ᵥ f y = 1) (a : ℝ × ℂ) : f y ⬝ᵥ D a = 0 := by
  have h1 := hasFDerivAt_pi'.1 hf
  have h2 := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (h1 i).mul (h1 i)
  have h3 := DFunLike.congr_fun (h2.unique ((hasFDerivAt_const (1 : ℝ) y).congr_of_eventuallyEq
    (.of_forall h))) a
  simp only [dotProduct, Fin.sum_univ_three] at h3 ⊢
  simp at h3
  linarith

/-- The area form of the line, corrected by the potential of the knot, vanishes on the shifted
conormal. -/
theorem exists_areaForm_add_potentialForm (hF : IsKnotFrame γ T N N') {s : ℝ} (hs : 0 < s) :
    ∃ (g : (Fin 2 → Fin 2 → ℂ) → ℝ) (Γ : ℝ × (Fin 2 → Fin 2 → ℂ) → ℝ), ContDiff ℝ ∞ g ∧
      ContDiffOn ℝ ∞ Γ {p | p.2 ≠ 0} ∧ (∀ ν ∈ Ioc (0 : ℝ) 1, ∀ W, g (ν⁻¹ • W) = Γ (ν, W)) ∧
        ∀ y a b : ℝ × ℂ, (areaForm + potentialForm g) (conifoldMap (displacedTorus γ T N N' s y))
          ![fderiv ℝ (fun y => conifoldMap (displacedTorus γ T N N' s y)) y a,
            fderiv ℝ (fun y => conifoldMap (displacedTorus γ T N N' s y)) y b] = 0 := by
  obtain ⟨g, Γ, hg, hΓ, hgΓ, h⟩ := exists_knotPotential hF hs
  refine ⟨g, Γ, hg, hΓ, hgΓ, fun y a b => ?_⟩
  let i : ℝ × ℂ → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) := fun y =>
    conormalFamily γ T N N' s (y, 1)
  let m : ℝ × ℂ → (Fin 3 → ℝ) × (Fin 3 → ℝ) := fun y => familyPair γ T N N' s (y, 1)
  have hi : (fun y => conifoldMap (displacedTorus γ T N N' s y)) = i := by
    simp [i, conormalFamily]
  obtain ⟨hic, hid⟩ : ContDiff ℝ ∞ i ∧ ∀ y a, fderiv ℝ i y a = _ :=
    contDiff_slice (contDiffOn_conormalFamily hF hs)
  obtain ⟨hmc, hmd⟩ : ContDiff ℝ ∞ m ∧ ∀ y a, fderiv ℝ m y a = _ :=
    contDiff_slice (contDiffOn_familyPair hF hs)
  -- the pullbacks of the one-forms are opposite
  have h3 : (fun y => (potentialOneForm g (i y)).compContinuousLinearMap (fderiv ℝ i y)) =
      (-1 : ℝ) • fun y => (pairForm (m y)).compContinuousLinearMap (fderiv ℝ m y) := by
    funext y
    ext v
    have h4 : (fderiv ℝ i y ∘ v) = ![fderiv ℝ i y (v 0)] := funext fun k => by
      fin_cases k
      rfl
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, h4, potentialOneForm_apply, hid]
    simp [pairForm, hmd, ← h y (v 0), i, m]
  have h4 := DFunLike.congr_fun (congrFun (congrArg extDeriv h3) y) ![a, b]
  have hf : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ × ℂ → E),
      (fderiv ℝ f y ∘ ![a, b]) = ![fderiv ℝ f y a, fderiv ℝ f y b] := fun f => funext fun k => by
    fin_cases k <;> rfl
  have h5 : ∀ y, (m y).1 ⬝ᵥ (m y).1 = 1 ∧ (m y).2 ⬝ᵥ (m y).2 = 1 ∧ 0 ≤ (m y).1 ⬝ᵥ (m y).2 :=
    fun y => familyPair_facts hF hs (.inr one_ne_zero)
  have h6 : 1 + (m y).1 ⬝ᵥ (m y).2 ≠ 0 := by linarith [(h5 y).2.2]
  have h7 := (hmc.differentiable (by simp) y).hasFDerivAt
  -- the first vector depends on the parameter of the knot alone
  have h8 : (fderiv ℝ m y a).1 ⨯₃ (fderiv ℝ m y b).1 = 0 := by
    have h9 : DifferentiableAt ℝ (fun t : ℝ => (m (t, 0)).1) y.1 :=
      (hmc.fst.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) _
    have h10 : HasFDerivAt (fun y => (m y).1) _ y := h9.hasFDerivAt.comp y hasFDerivAt_fst
    have h11 (c : ℝ × ℂ) :
        (fderiv ℝ m y c).1 = c.1 • fderiv ℝ (fun t : ℝ => (m (t, 0)).1) y.1 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
      exact DFunLike.congr_fun (h7.fst.unique h10) c
    rw [h11, h11]
    simp
  have h9 (c : ℝ × ℂ) : (m y).1 ⬝ᵥ (fderiv ℝ m y c).1 = 0 :=
    dotProduct_fderiv_eq_zero h7.fst (fun y => (h5 y).1) c
  have h10 (c : ℝ × ℂ) : (m y).2 ⬝ᵥ (fderiv ℝ m y c).2 = 0 :=
    dotProduct_fderiv_eq_zero h7.snd (fun y => (h5 y).2.1) c
  have h11 (c : ℝ × ℂ) : (fderiv ℝ i y c).1 = (fderiv ℝ m y c).2 :=
    DFunLike.congr_fun ((hic.differentiable (by simp) y).hasFDerivAt.fst.unique h7.snd) c
  rw [extDeriv_smul, extDeriv_pullback ((contDiff_potentialOneForm hg).differentiable (by simp) _)
    hic.contDiffAt minSmoothness_two_le, ContinuousAlternatingMap.smul_apply,
    extDeriv_pullback ((contDiffAt_pairForm h6).differentiableAt (by simp)) hmc.contDiffAt
      minSmoothness_two_le, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, hf, hf,
    extDeriv_pairForm h6 (h5 y).1 (h5 y).2.1 (h9 a) (h10 a) (h9 b) (h10 b), h8] at h4
  rw [hi, show conifoldMap (displacedTorus γ T N N' s y) = i y from congrFun hi y]
  refine (congrArg₂ (· + ·) (areaForm_apply _ _ _) h4).trans ?_
  rw [h11, h11, show (i y).1 = (m y).2 from rfl]
  simp [dotProduct, Fin.sum_univ_three, cross_apply]
  ring

/-- **Kähler forms adapted to a knot**: for small `c` there is a Kähler form of the resolved
conifold, with the same area of the zero section as the standard form, for which the conifold
transition takes the shifted conormal itself to a Lagrangian, so that no deformation is needed. -/
theorem exists_isConormalDeformation_const
    {j : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} (hj : IsShiftedConormal γ j) :
    ∃ ε > 0, ∀ c ∈ Ioo 0 ε, ∃ η, IsKahlerForm η ∧ IsAsymptoticToConeForm η ∧
      zeroSectionArea η = zeroSectionArea (standardForm c) ∧
        IsConormalDeformation η γ 1 (fun _ => 0) fun _ => j := by
  obtain ⟨T, N, N', s, hs, hF, -, rfl⟩ := hj.exists_isKnotFrame
  obtain ⟨g, Γ, hg, hΓ, hgΓ, h⟩ := exists_areaForm_add_potentialForm hF hs
  obtain ⟨ε, hε, hK⟩ := exists_isKahlerForm_add hg hΓ hgΓ
  refine ⟨ε, hε, fun c hc => ⟨fun x => standardForm c x + c • potentialForm g x, hK c hc,
    isAsymptoticToConeForm_add hg hΓ hgΓ c c, zeroSectionArea_congr fun n u v => by simp [potentialForm_apply hg], ?_⟩⟩
  have h1 : (fun x => standardForm c x + c • potentialForm g x) =
      fun x => coneForm + c • (areaForm + potentialForm g) x := funext fun x => by
    rw [standardForm, Pi.add_apply, smul_add, add_assoc]
  have h2 := hK c hc
  rw [h1] at h2 ⊢
  exact isConormalDeformation_const h2 hj h

end Supplements
