/-
The flows across and along a regular level of a function on an oriented surface.
-/
import Canon.Lemmas.Manifold.LevelBicollar.Fields
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.LinearAlgebra.Orientation.Prod

/-!
# Flows across and along a regular level

Let `c` be a regular value of a smooth real function `f` on an oriented surface `F` without
boundary, with compact levels near `c`.  The fields `Y` and `T` of
`Canon.Lemmas.Manifold.LevelBicollar.Fields`, cut off away from the level, have flows `ΘY` and
`ΘT` defined for all times:

* `ΘY` raises the level at unit speed near the level `c`;
* `ΘT` preserves every level;
* at each point `x` of the level `c` the flow box `(s, t) ↦ ΘY s (ΘT t x)` is a local
  diffeomorphism at the origin of the plane and preserves orientation there.

## Main results

* `Manifold.mfderiv_flowBox_apply`: the differential of a flow box at the origin.
* `Manifold.isLocalDiffeomorphAt_flowBox`, `Manifold.preservesAt_flowBox`: the flow box of two
  fields forming a positive frame at `x`.
* `Manifold.exists_level_flows`: the two flows at a regular level.
-/

open scoped Manifold ContDiff Topology Bundle
open Set Function Module Bundle

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

section FlowBox

variable {Y T : (x : F) → TangentSpace I x} {ΘY ΘT : ℝ → F → F}

/-- The flow box `(s, t) ↦ ΘY s (ΘT t x)` of two smooth flows is smooth. -/
theorem contMDiff_flowBox
    (hY : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × F => ΘY p.1 p.2))
    (hT : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × F => ΘT p.1 p.2)) (x : F) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ (fun q : ℝ × ℝ => ΘY q.1 (ΘT q.2 x)) :=
  hY.comp (contMDiff_fst.prodMk (hT.comp (contMDiff_snd.prodMk contMDiff_const)))

/-- **The differential of a flow box at the origin.**  If `ΘY` and `ΘT` are the flows of the
fields `Y` and `T`, the differential of `(s, t) ↦ ΘY s (ΘT t x)` at the origin is
`(a, b) ↦ a • Y x + b • T x`. -/
theorem mfderiv_flowBox_apply
    (hY : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × F => ΘY p.1 p.2))
    (hT : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × F => ΘT p.1 p.2))
    (hY0 : ∀ x, ΘY 0 x = x) (hT0 : ∀ x, ΘT 0 x = x)
    (hYc : ∀ x, IsMIntegralCurve (fun t => ΘY t x) Y)
    (hTc : ∀ x, IsMIntegralCurve (fun t => ΘT t x) T) (x : F) (a b : ℝ) :
    mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I (fun q : ℝ × ℝ => ΘY q.1 (ΘT q.2 x)) (0, 0) (a, b) =
      (a • Y x + b • T x : E) := by
  set Ψ : ℝ × ℝ → F := fun q => ΘY q.1 (ΘT q.2 x) with hΨ
  have hΨd : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I Ψ (0, 0) :=
    (contMDiff_flowBox hY hT x (0, 0)).mdifferentiableAt (by simp)
  -- the derivative along the first axis
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (fun s : ℝ => ((s, (0 : ℝ)) : ℝ × ℝ)) 0
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) :=
    (hasMFDerivAt_id (0 : ℝ)).prodMk (hasMFDerivAt_const (0 : ℝ) (0 : ℝ))
  have h2 := HasMFDerivAt.comp (f := fun s : ℝ => ((s, (0 : ℝ)) : ℝ × ℝ)) (0 : ℝ)
    hΨd.hasMFDerivAt h1
  have e1 : (Ψ ∘ fun s : ℝ => ((s, (0 : ℝ)) : ℝ × ℝ)) = fun s => ΘY s x := by
    funext s
    show ΘY s (ΘT 0 x) = ΘY s x
    rw [hT0]
  rw [e1] at h2
  have h3 := hasMFDerivAt_unique h2 (hYc x 0)
  have hA : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I Ψ (0, 0) ((1 : ℝ), (0 : ℝ)) = (Y x : E) := by
    have h4 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I Ψ (0, 0) ((1 : ℝ), (0 : ℝ)) =
        (1 : ℝ) • (Y (ΘY 0 x) : E) := congrArg (fun L : ℝ →L[ℝ] E => L 1) h3
    have h5 : (Y (ΘY 0 x) : E) = Y x := by rw [hY0]
    exact h4.trans ((one_smul ℝ _).trans h5)
  -- the derivative along the second axis
  have k1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (fun t : ℝ => (((0 : ℝ), t) : ℝ × ℝ)) 0
      ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) :=
    (hasMFDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasMFDerivAt_id (0 : ℝ))
  have k2 := HasMFDerivAt.comp (f := fun t : ℝ => (((0 : ℝ), t) : ℝ × ℝ)) (0 : ℝ)
    hΨd.hasMFDerivAt k1
  have e2 : (Ψ ∘ fun t : ℝ => (((0 : ℝ), t) : ℝ × ℝ)) = fun t => ΘT t x := by
    funext t
    show ΘY 0 (ΘT t x) = ΘT t x
    rw [hY0]
  rw [e2] at k2
  have k3 := hasMFDerivAt_unique k2 (hTc x 0)
  have hB : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I Ψ (0, 0) ((0 : ℝ), (1 : ℝ)) = (T x : E) := by
    have k4 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I Ψ (0, 0) ((0 : ℝ), (1 : ℝ)) =
        (1 : ℝ) • (T (ΘT 0 x) : E) := congrArg (fun L : ℝ →L[ℝ] E => L 1) k3
    have k5 : (T (ΘT 0 x) : E) = T x := by rw [hT0]
    exact k4.trans ((one_smul ℝ _).trans k5)
  have hab : ((a, b) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hlin : ∀ (L : ℝ × ℝ →L[ℝ] E), L (a, b) = a • L (1, 0) + b • L (0, 1) := fun L => by
    conv_lhs => rw [hab]
    rw [map_add, map_smul, map_smul]
  exact (hlin _).trans (congrArg₂ (fun u v : E => a • u + b • v) hA hB)

/-- The differential of a flow box at the origin sends the standard basis of the plane to the
pair `(Y x, T x)`. -/
theorem mfderiv_flowBox_finTwoProd
    (hY : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × F => ΘY p.1 p.2))
    (hT : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × F => ΘT p.1 p.2))
    (hY0 : ∀ x, ΘY 0 x = x) (hT0 : ∀ x, ΘT 0 x = x)
    (hYc : ∀ x, IsMIntegralCurve (fun t => ΘY t x) Y)
    (hTc : ∀ x, IsMIntegralCurve (fun t => ΘT t x) T) (x : F) :
    (fun i => (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I (fun q : ℝ × ℝ => ΘY q.1 (ΘT q.2 x)) (0, 0)
      (Basis.finTwoProd ℝ i) : E)) = ![(Y x : E), T x] := by
  funext i
  fin_cases i
  · show (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I (fun q : ℝ × ℝ => ΘY q.1 (ΘT q.2 x)) (0, 0)
      (Basis.finTwoProd ℝ 0) : E) = Y x
    rw [Basis.finTwoProd_zero]
    refine (mfderiv_flowBox_apply hY hT hY0 hT0 hYc hTc x 1 0).trans ?_
    rw [one_smul, zero_smul, add_zero]
  · show (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I (fun q : ℝ × ℝ => ΘY q.1 (ΘT q.2 x)) (0, 0)
      (Basis.finTwoProd ℝ 1) : E) = T x
    rw [Basis.finTwoProd_one]
    refine (mfderiv_flowBox_apply hY hT hY0 hT0 hYc hTc x 0 1).trans ?_
    rw [one_smul, zero_smul, zero_add]

/-- The plane `ℝ × ℝ` has dimension two. -/
theorem finrank_real_prod_real : finrank ℝ (ℝ × ℝ) = 2 := by
  rw [Module.finrank_prod, finrank_self]

variable [FiniteDimensional ℝ E] [IsManifold I ∞ F] (b : Basis (Fin 2) ℝ E)

/-- **The flow box is a local diffeomorphism.**  If the fields `Y` and `T` are linearly
independent at `x`, the flow box `(s, t) ↦ ΘY s (ΘT t x)` of their flows is a local
diffeomorphism at the origin. -/
theorem isLocalDiffeomorphAt_flowBox
    (hY : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × F => ΘY p.1 p.2))
    (hT : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × F => ΘT p.1 p.2))
    (hY0 : ∀ x, ΘY 0 x = x) (hT0 : ∀ x, ΘT 0 x = x)
    (hYc : ∀ x, IsMIntegralCurve (fun t => ΘY t x) Y)
    (hTc : ∀ x, IsMIntegralCurve (fun t => ΘT t x) T) {x : F}
    (hdet : b.det ![(Y x : E), T x] ≠ 0) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ (fun q : ℝ × ℝ => ΘY q.1 (ΘT q.2 x))
      (0, 0) := by
  set Ψ : ℝ × ℝ → F := fun q => ΘY q.1 (ΘT q.2 x) with hΨ
  have hΨs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ Ψ := contMDiff_flowBox hY hT x
  let L : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((0 : ℝ), (0 : ℝ)) →ₗ[ℝ]
      TangentSpace I (Ψ (0, 0)) :=
    (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I Ψ (0, 0) : _ →L[ℝ] _)
  let b₁ : Basis (Fin 2) ℝ (TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((0 : ℝ), (0 : ℝ))) :=
    Basis.finTwoProd ℝ
  let b₂ : Basis (Fin 2) ℝ (TangentSpace I (Ψ (0, 0))) := b
  have hL : b₂.det (fun i => L (b₁ i)) ≠ 0 := by
    have h1 : (fun i => L (b₁ i)) = ![(Y x : E), T x] :=
      mfderiv_flowBox_finTwoProd hY hT hY0 hT0 hYc hTc x
    rw [h1]
    exact hdet
  have hLv : ∀ v, linearEquivOfDetNeZero b₁ b₂ L hL v =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I Ψ (0, 0) v := fun v =>
    linearEquivOfDetNeZero_apply b₁ b₂ L hL v
  have hbij : Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I Ψ (0, 0)) := by
    refine ⟨fun v w hvw => (linearEquivOfDetNeZero b₁ b₂ L hL).injective ?_, fun w => ?_⟩
    · rw [hLv, hLv]
      exact hvw
    · obtain ⟨v, hv⟩ := (linearEquivOfDetNeZero b₁ b₂ L hL).surjective w
      exact ⟨v, (hLv v).symm.trans hv⟩
  exact isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)))
    (Filter.Eventually.of_forall fun y => hΨs y) hbij

variable (hE : finrank ℝ E = 2) {o : Orientation I F}

/-- **The flow box preserves orientation.**  If the fields `Y` and `T` form a positive frame at
the point `x` of the oriented surface `F`, the flow box `(s, t) ↦ ΘY s (ΘT t x)` of their flows
preserves orientation at the origin of the plane. -/
theorem preservesAt_flowBox
    (hY : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × F => ΘY p.1 p.2))
    (hT : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × F => ΘT p.1 p.2))
    (hY0 : ∀ x, ΘY 0 x = x) (hT0 : ∀ x, ΘT 0 x = x)
    (hYc : ∀ x, IsMIntegralCurve (fun t => ΘY t x) Y)
    (hTc : ∀ x, IsMIntegralCurve (fun t => ΘT t x) T) {x : F}
    (hpos : IsPositiveFrame b hE o x (Y x) (T x)) :
    (lineOrientation.prod lineOrientation).PreservesAt o
      (fun q : ℝ × ℝ => ΘY q.1 (ΘT q.2 x)) (0, 0) := by
  set Ψ : ℝ × ℝ → F := fun q => ΘY q.1 (ΘT q.2 x) with hΨ
  set ω₀ := (b.reindex (finCongr hE.symm)).orientation with hω₀
  have hx0 : Ψ (0, 0) = x := by
    show ΘY 0 (ΘT 0 x) = x
    rw [hT0, hY0]
  have hcard : Fintype.card (Fin (finrank ℝ E)) = finrank ℝ E := by simp
  have hb : (lineOrientation.prod lineOrientation).toFun ((0 : ℝ), (0 : ℝ)) =
      ((Basis.finTwoProd ℝ).reindex (finCongr finrank_real_prod_real.symm)).orientation :=
    _root_.Orientation.prod_singleton_orientation (R := ℝ)
  have hdetfun : (fun i => (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I Ψ (0, 0)
      (Basis.finTwoProd ℝ i) : E)) = ![(Y x : E), T x] :=
    mfderiv_flowBox_finTwoProd hY hT hY0 hT0 hYc hTc x
  have hpos' : 0 < o.sign ω₀ x * b.det ![(Y x : E), T x] := hpos
  have haux : ∀ z : F, z = x →
      @Eq (_root_.Orientation ℝ E (Fin (finrank ℝ E))) (o.toFun z) (o.toFun x) := fun z hz => by
    subst hz
    rfl
  have htoFun : @Eq (_root_.Orientation ℝ E (Fin (finrank ℝ E))) (o.toFun (Ψ (0, 0)))
      (o.toFun x) := haux _ hx0
  by_cases h : @Eq (_root_.Orientation ℝ E (Fin (finrank ℝ E))) (o.toFun x) ω₀
  · rw [Orientation.sign_of_eq h, one_mul] at hpos'
    refine Orientation.preservesAt_of_basis_det_pos (o := lineOrientation.prod lineOrientation)
      (o' := o) (f := Ψ) finrank_real_prod_real hE (Basis.finTwoProd ℝ) b hb
      (htoFun.trans h) ?_
    exact lt_of_lt_of_eq hpos' (congrArg (fun v : Fin 2 → E => b.det v) hdetfun).symm
  · rw [Orientation.sign_of_ne h] at hpos'
    have hneg : @Eq (_root_.Orientation ℝ E (Fin (finrank ℝ E))) (o.toFun x) (-ω₀) :=
      (_root_.Orientation.eq_or_eq_neg _ ω₀ hcard).resolve_left h
    have hb' : @Eq (_root_.Orientation ℝ E (Fin (finrank ℝ E))) ((-o).toFun (Ψ (0, 0))) ω₀ := by
      rw [Orientation.neg_toFun]
      show -(o.toFun (Ψ (0, 0)) : _root_.Orientation ℝ E (Fin (finrank ℝ E))) = ω₀
      rw [htoFun, hneg]
      exact _root_.Orientation.neg_neg_eq _
    have hlt : b.det ![(Y x : E), T x] < 0 := by
      rw [neg_one_mul] at hpos'
      exact neg_pos.1 hpos'
    have key := Orientation.preservesAt_neg_of_basis_det_neg
      (o := lineOrientation.prod lineOrientation) (o' := -o) (f := Ψ) finrank_real_prod_real hE
      (Basis.finTwoProd ℝ) b hb hb'
      (lt_of_eq_of_lt (congrArg (fun v : Fin 2 → E => b.det v) hdetfun) hlt)
    rwa [Orientation.neg_neg] at key

end FlowBox

section Level

variable [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [SigmaCompactSpace F]

/-- **The flows at a regular level.**  Let `c` be a regular value of the smooth real function
`f` on the oriented surface `F` without boundary, the set `|f - c| ≤ δ₀` being compact.  Then
there are `δ > 0` and two smooth flows `ΘY`, `ΘT` on `F`, defined for all times, such that `ΘY`
raises the level at unit speed where `|f - c| < δ`, `ΘT` preserves the levels, and at every point
`x` of the level `c` the flow box `(s, t) ↦ ΘY s (ΘT t x)` is a local diffeomorphism at the
origin of the plane which preserves orientation there. -/
theorem exists_level_flows (hE : finrank ℝ E = 2) (hF : ∀ x : F, I.IsInteriorPoint x)
    (o : Orientation I F) {f : F → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {c δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hK : IsCompact (f ⁻¹' Icc (c - δ₀) (c + δ₀)))
    (hc : ∀ x, f x = c → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    ∃ (δ : ℝ) (ΘY ΘT : ℝ → F → F), 0 < δ ∧ δ < δ₀ ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × F => ΘY p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × F => ΘT p.1 p.2) ∧
      (∀ x, ΘY 0 x = x) ∧ (∀ x, ΘT 0 x = x) ∧
      (∀ s t x, ΘY (s + t) x = ΘY s (ΘY t x)) ∧ (∀ s t x, ΘT (s + t) x = ΘT s (ΘT t x)) ∧
      (∀ s x, |f x - c| < δ → |f x + s - c| < δ → f (ΘY s x) = f x + s) ∧
      (∀ t x, f (ΘT t x) = f x) ∧
      ∀ x, f x = c →
        IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞
          (fun q : ℝ × ℝ => ΘY q.1 (ΘT q.2 x)) (0, 0) ∧
        (lineOrientation.prod lineOrientation).PreservesAt o
          (fun q : ℝ × ℝ => ΘY q.1 (ΘT q.2 x)) (0, 0) := by
  obtain ⟨δ₁, hδ₁, hδ₁₀, hreg⟩ := exists_pos_forall_abs_sub_le_mfderiv_ne_zero hf hδ₀ hK hc
  set K : Set F := f ⁻¹' Icc (c - δ₁) (c + δ₁) with hKdef
  have hKcl : IsClosed K := isClosed_Icc.preimage hf.continuous
  have hKc : IsCompact K :=
    hK.of_isClosed_subset hKcl (preimage_mono (Icc_subset_Icc (by linarith) (by linarith)))
  have hKreg : ∀ x ∈ K, mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0 := fun x hx =>
    hreg x (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hKint : ∀ x ∈ K, I.IsInteriorPoint x := fun x _ => hF x
  -- the fields
  obtain ⟨Y₁, hY₁, hY₁1⟩ := exists_field_mfderiv_eq_one hf hKcl hKreg
  let b : Basis (Fin 2) ℝ E := Module.finBasisOfFinrankEq ℝ E hE
  obtain ⟨T₁, hT₁, hT₁0⟩ :=
    exists_field_mfderiv_eq_zero (b := b) (hE := hE) (o := o) hf hKcl hY₁ hY₁1
  -- the cut-off function
  set δ := δ₁ / 2 with hδ
  have hδpos : 0 < δ := by positivity
  have hδ₁' : δ₁ = 2 * δ := by
    rw [hδ]
    ring
  set χ : ℝ → ℝ := fun t =>
    Real.smoothTransition ((t - (c - δ₁)) / δ) * Real.smoothTransition ((c + δ₁ - t) / δ)
    with hχ
  have hχs : ContDiff ℝ ∞ χ :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const δ))
  have hχ0 : ∀ t, 0 ≤ χ t := fun t =>
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hχ1 : ∀ t, χ t ≤ 1 := fun t =>
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
  have hχin : ∀ t ∈ Icc (c - δ) (c + δ), χ t = 1 := by
    intro t ht
    have e1 : Real.smoothTransition ((t - (c - δ₁)) / δ) = 1 :=
      Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hδpos]; linarith [ht.1])
    have e2 : Real.smoothTransition ((c + δ₁ - t) / δ) = 1 :=
      Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hδpos]; linarith [ht.2])
    simp only [hχ, e1, e2, mul_one]
  have hχout : ∀ t, t ∉ Icc (c - δ₁) (c + δ₁) → χ t = 0 := by
    intro t ht
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with ht | ht
    · have e1 : Real.smoothTransition ((t - (c - δ₁)) / δ) = 0 :=
        Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hδpos.le)
      simp only [hχ, e1, zero_mul]
    · have e2 : Real.smoothTransition ((c + δ₁ - t) / δ) = 0 :=
        Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hδpos.le)
      simp only [hχ, e2, mul_zero]
  -- the cut-off fields and their flows
  set Y : (x : F) → TangentSpace I x := fun x => χ (f x) • Y₁ x with hYdef
  set T : (x : F) → TangentSpace I x := fun x => χ (f x) • T₁ x with hTdef
  have hYs : ContMDiff I I.tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle I F)) :=
    ContMDiff.smul_section (hχs.contMDiff.comp hf) hY₁
  have hTs : ContMDiff I I.tangent ∞ (fun x => (⟨x, T x⟩ : TangentBundle I F)) :=
    ContMDiff.smul_section (hχs.contMDiff.comp hf) hT₁
  have hsuppY : ∀ x, x ∉ K → Y x = 0 := fun x hx => by
    simp only [hYdef]
    rw [hχout _ hx, zero_smul]
  have hsuppT : ∀ x, x ∉ K → T x = 0 := fun x hx => by
    simp only [hTdef]
    rw [hχout _ hx, zero_smul]
  obtain ⟨ΘY, hΘYs, hΘY0, hΘYc, hΘYadd, -, -, -⟩ :=
    exists_contMDiff_flow hYs hKc hKint hsuppY
  obtain ⟨ΘT, hΘTs, hΘT0, hΘTc, hΘTadd, -, -, -⟩ :=
    exists_contMDiff_flow hTs hKc hKint hsuppT
  have hdfY : ∀ z, mfderiv I 𝓘(ℝ, ℝ) f z (Y z) = χ (f z) := by
    intro z
    by_cases hz : z ∈ K
    · simp only [hYdef]
      rw [map_smul, hY₁1 z hz]
      show χ (f z) * (1 : ℝ) = χ (f z)
      exact mul_one _
    · rw [hsuppY z hz, map_zero, hχout _ hz]
      rfl
  have hdfT : ∀ z, mfderiv I 𝓘(ℝ, ℝ) f z (T z) = (0 : ℝ) := by
    intro z
    by_cases hz : z ∈ K
    · simp only [hTdef]
      rw [map_smul, (hT₁0 z hz).1]
      show χ (f z) * (0 : ℝ) = 0
      exact mul_zero _
    · rw [hsuppT z hz, map_zero]
      rfl
  refine ⟨δ, ΘY, ΘT, hδpos, by linarith, hΘYs, hΘTs, hΘY0, hΘT0, hΘYadd, hΘTadd, ?_, ?_, ?_⟩
  · -- the level rises at unit speed along `ΘY`
    intro s x hx hxs
    have hu : ∀ t, HasDerivAt (fun t => f (ΘY t x)) (χ (f (ΘY t x))) t := by
      intro t
      have h1 := hasDerivAt_comp_of_hasMFDerivAt (f := f)
        ((hf _).mdifferentiableAt (by simp)) (hΘYc x t)
      rw [hdfY] at h1
      exact h1
    have h2 := eq_add_of_hasDerivAt_comp hu hχ0 hχ1 hχin (r := s)
      (by rw [hΘY0]; exact ⟨by linarith [(abs_lt.1 hx).1], by linarith [(abs_lt.1 hx).2]⟩)
      (by rw [hΘY0]; exact ⟨by linarith [(abs_lt.1 hxs).1], by linarith [(abs_lt.1 hxs).2]⟩)
    rw [hΘY0] at h2
    exact h2
  · -- the level is constant along `ΘT`
    intro t x
    have hu : ∀ t, HasDerivAt (fun t => f (ΘT t x)) 0 t := by
      intro t
      have h1 := hasDerivAt_comp_of_hasMFDerivAt (f := f)
        ((hf _).mdifferentiableAt (by simp)) (hΘTc x t)
      rw [hdfT] at h1
      exact h1
    have h2 := is_const_of_deriv_eq_zero (f := fun t => f (ΘT t x))
      (fun t => (hu t).differentiableAt) (fun t => (hu t).deriv) t 0
    have h3 : f (ΘT t x) = f (ΘT 0 x) := h2
    rw [h3, hΘT0]
  · -- the flow box at a point of the level
    intro x hx
    have hxK : x ∈ K := by
      show f x ∈ Icc (c - δ₁) (c + δ₁)
      rw [hx]
      exact ⟨by linarith, by linarith⟩
    have hχx : χ (f x) = 1 := hχin _ (by rw [hx]; exact ⟨by linarith, by linarith⟩)
    have hYx : Y x = Y₁ x := by
      simp only [hYdef]
      rw [hχx, one_smul]
    have hTx : T x = T₁ x := by
      simp only [hTdef]
      rw [hχx, one_smul]
    have hposx : IsPositiveFrame b hE o x (Y x) (T x) := by
      rw [hYx, hTx]
      exact (hT₁0 x hxK).2
    exact ⟨isLocalDiffeomorphAt_flowBox b hΘYs hΘTs hΘY0 hΘT0 hΘYc hΘTc hposx.det_ne_zero,
      preservesAt_flowBox b hE hΘYs hΘTs hΘY0 hΘT0 hΘYc hΘTc hposx⟩

end Level

end Manifold
