import Canon.Other.Proofs.Lemmas.Manifold.GradientLikeExistence
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.ProperHeight
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Interior
import Canon.Other.Proofs.Lemmas.TQFT.Surface.MorseExistence

/-!
# Adapted Morse functions and gradient-like fields on fillings

Every filling has an adapted Morse function, and it can be changed near its critical points, with
the same values and indices there, so as to have Morse charts at all of them. On the interior such
a function has a gradient-like field with a flow for all times: near the boundary the field is
slowed down so much that no orbit reaches it in finite time.

## Main results

* `Canon.Bordism.exists_isAdaptedMorseFunction_filling`;
* `Canon.Bordism.exists_morseChart_modification`, `Canon.Bordism.IsOrderedMorse.of_eq`;
* `Canon.IsGradientLike.exists_slowed`, `Canon.exists_isGradientLike_isFlowOf`: gradient-like
  flows below a proper height;
* `Canon.Bordism.exists_isGradientLike_interior`: the same on the interior of a filling.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

section ProperHeight

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M] {f : M → ℝ}

omit [T2Space M] [SigmaCompactSpace M] in
/-- The derivative of a smooth function along a smooth field is smooth. -/
theorem contMDiff_differential_apply {V : M → EuclideanSpace ℝ (Fin n)}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hV : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, V x⟩ : TangentBundle (𝓡 n) M)) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => differential (𝓡 n) 𝓘(ℝ, ℝ) f x (V x) :=
  (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ)).comp
    ((hf.contMDiff_tangentMap le_rfl).comp hV)

omit [SigmaCompactSpace M] in
/-- Below a proper height a gradient-like field is slowed down above a level, itself above the
critical values, so that it has a flow. -/
theorem IsGradientLike.exists_slowed {top a : ℝ} {V₀ : M → EuclideanSpace ℝ (Fin n)}
    (hV₀ : IsGradientLike (n := n) f V₀) (hf : IsMorseFunction (𝓡 n) f)
    (hlt : ∀ x, f x < top) (hsub : ∀ b < top, IsCompact {x | f x ≤ b})
    (hacrit : ∀ x, IsCriticalPoint (𝓡 n) f x → f x < a) (ha : a < top) :
    ∃ V φ, IsGradientLike (n := n) f V ∧ IsFlowOf φ V ∧ ∀ x, f x ≤ a → V x = V₀ x := by
  obtain ⟨b, hab, hb⟩ := exists_between ha
  set g := fun x => differential (𝓡 n) 𝓘(ℝ, ℝ) f x (V₀ x)
  have hg : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g := contMDiff_differential_apply hf.1 hV₀.1
  have hg0 : ∀ x, 0 ≤ g x := fun x => by
    by_cases hx : IsCriticalPoint (𝓡 n) f x
    · refine le_of_eq ?_
      show (0 : ℝ) = differential (𝓡 n) 𝓘(ℝ, ℝ) f x (V₀ x)
      rw [show differential (𝓡 n) 𝓘(ℝ, ℝ) f x = 0 from hx.2]
      rfl
    · exact (hV₀.2.1 x hx).le
  set s := fun x => Real.smoothTransition ((b - f x) / (b - a))
  set ρ := fun x => s x + (1 - s x) * ((top - f x) / (top - f x + g x))
  have hden : ∀ x, 0 < top - f x + g x := fun x => by linarith [hg0 x, hlt x]
  have hs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ s := (Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub contDiff_id).div_const (b - a))).contMDiff.comp hf.1
  have hρ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ρ :=
    hs.add ((contMDiff_const.sub hs).mul
      ((contMDiff_const.sub hf.1).div₀ ((contMDiff_const.sub hf.1).add hg) fun x => (hden x).ne'))
  have hs01 : ∀ x, 0 ≤ s x ∧ s x ≤ 1 := fun x =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hρpos : ∀ x, 0 < ρ x := fun x => by
    have hq : 0 < (top - f x) / (top - f x + g x) := div_pos (sub_pos.2 (hlt x)) (hden x)
    obtain ⟨h0, h1⟩ := hs01 x
    rcases h1.lt_or_eq with h | h
    · exact add_pos_of_nonneg_of_pos h0 (mul_pos (sub_pos.2 h) hq)
    · simp [ρ, h]
  have hρ1 : ∀ x, f x ≤ a → ρ x = 1 := fun x hx => by
    have h1 : s x = 1 := Real.smoothTransition.one_of_one_le (by
      rw [le_div_iff₀ (sub_pos.2 hab)]; linarith)
    simp [ρ, h1]
  set V := fun x => ρ x • V₀ x
  have hdV : ∀ x, differential (𝓡 n) 𝓘(ℝ, ℝ) f x (V x) = ρ x * g x := fun x =>
    (map_smul (differential (𝓡 n) 𝓘(ℝ, ℝ) f x) _ _).trans rfl
  have hV : IsGradientLike (n := n) f V := by
    refine ⟨hρ.smul_section hV₀.1, fun x hx => ?_, fun p hp => ?_⟩
    · rw [hdV]
      exact mul_pos (hρpos x) (hV₀.2.1 x hx)
    · obtain ⟨i, φ, hφ, hlin⟩ := hV₀.2.2 p hp
      have ho : IsOpen {x | f x < a} := isOpen_lt hf.1.continuous continuous_const
      refine ⟨i, _, hφ.restr ho (hacrit p hp) (fun _ _ => rfl), fun x hx l => ?_⟩
      rw [φ.restr_source' _ ho] at hx
      show differential (𝓡 n) (𝓡 n) (φ.restr {x | f x < a}) x (V x) l = _
      simp only [V, hρ1 x hx.2.le, one_smul]
      exact hlin x hx.1 l
  obtain ⟨B, hB⟩ := (hsub b hb).bddAbove_image hg.continuous.continuousOn
  have hle : ∀ x, differential (𝓡 n) 𝓘(ℝ, ℝ) f x (V x) ≤
      (max B 0 / (top - b) + 1) * (top - f x) := fun x => by
    obtain ⟨h0, h1⟩ := hs01 x
    have hd : 0 < top - f x := sub_pos.2 (hlt x)
    have hq : g x * ((top - f x) / (top - f x + g x)) ≤ top - f x := by
      rw [← mul_div_assoc, div_le_iff₀ (hden x)]
      nlinarith [hg0 x]
    have hsg : s x * g x ≤ max B 0 / (top - b) * (top - f x) := by
      rcases le_or_gt (f x) b with hxb | hxb
      · have hgB : g x ≤ max B 0 := (hB (mem_image_of_mem g hxb)).trans (le_max_left _ _)
        calc s x * g x ≤ max B 0 := by nlinarith [hg0 x, le_max_right B (0 : ℝ)]
          _ = max B 0 / (top - b) * (top - b) := (div_mul_cancel₀ _ (sub_pos.2 hb).ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith)
            (div_nonneg (le_max_right _ _) (sub_pos.2 hb).le)
      · have h : s x = 0 := Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
        rw [h, zero_mul]
        exact mul_nonneg (div_nonneg (le_max_right _ _) (sub_pos.2 hb).le) hd.le
    rw [hdV, show ρ x * g x = s x * g x + (1 - s x) * (g x * ((top - f x) / (top - f x + g x)))
      by simp only [ρ]; ring]
    nlinarith [mul_le_mul_of_nonneg_left hq (sub_nonneg.2 h1), mul_nonneg h0 hd.le]
  have hK : 0 ≤ max B 0 / (top - b) + 1 := by
    linarith [div_nonneg (le_max_right B (0 : ℝ)) (sub_pos.2 hb).le]
  obtain ⟨φ, hφ⟩ := exists_isFlowOf_of_le hf.1 hlt hsub hK hV.1
    (fun x => by rw [hdV]; exact mul_nonneg (hρpos x).le (hg0 x)) hle
  exact ⟨V, φ, hV, hφ, fun x hx => by simp [V, hρ1 x hx]⟩

/-- A Morse function below a proper height, with finitely many critical points and a Morse chart
at each, has a gradient-like field with a flow. -/
theorem exists_isGradientLike_isFlowOf {top : ℝ} (hf : IsMorseFunction (𝓡 n) f)
    (hlt : ∀ x, f x < top) (hsub : ∀ b < top, IsCompact {x | f x ≤ b})
    (hfin : {x | IsCriticalPoint (𝓡 n) f x}.Finite)
    (hc : ∀ p, IsCriticalPoint (𝓡 n) f p → ∃ i φ, IsMorseChart (n := n) f p i φ) :
    ∃ V φ, IsGradientLike (n := n) f V ∧ IsFlowOf φ V := by
  obtain ⟨V₀, hV₀, -⟩ := exists_isGradientLike_mem_of_finite hf hfin (fun _ => univ)
    (fun _ => convex_univ)
    (fun p hp => let ⟨i, φ, h⟩ := hc p hp; ⟨i, φ, h, fun _ _ _ _ => trivial⟩)
    fun x hx => let ⟨W, hW, V, hV, hpos⟩ := exists_local_field_pos hf.1 hx
      ⟨W, hW, V, hV, fun y hy => ⟨hpos y hy, trivial⟩⟩
  obtain ⟨a, hacrit, ha⟩ : ∃ a, (∀ x, IsCriticalPoint (𝓡 n) f x → f x < a) ∧ a < top :=
    ((((hfin.eventually_all (l := 𝓝[<] top)).2 fun x _ =>
      eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds (hlt x))).and
        self_mem_nhdsWithin).exists :
      ∃ a, (∀ x ∈ {x | IsCriticalPoint (𝓡 n) f x}, f x < a) ∧ a ∈ Iio top)
  obtain ⟨V, φ, hV, hφ, -⟩ := hV₀.exists_slowed hf hlt hsub hacrit ha
  exact ⟨V, φ, hV, hφ⟩

end ProperHeight

namespace Bordism

variable {d : ℕ} {X : ClosedOrientedManifold d}
  {W : Bordism X (ClosedOrientedManifold.empty d)} {f f' : W.carrier → ℝ}

variable (W) in
/-- Every filling has an adapted Morse function which near the boundary is one minus the collar
coordinate. -/
theorem exists_isAdaptedMorseFunction_filling :
    ∃ f : W.carrier → ℝ, IsAdaptedMorseFunction (collarModel d) f ∅ W.inBoundary ∧
      ∀ x, (fun p ↦ f (W.inCollar p)) =ᶠ[𝓝 (x, 0)] fun p ↦ 1 - Manifold.halfLineCoord p.2 := by
  obtain ⟨g, hg, hgin, -⟩ := W.exists_isAdaptedMorseFunction_eq_collar
  have hout : W.outBoundary = ∅ :=
    eq_empty_of_forall_notMem fun _ ⟨y, _⟩ => isEmptyElim y
  have hcrit : ∀ x, IsCriticalPoint (collarModel d) (fun z => 1 - g z) x ↔
      IsCriticalPoint (collarModel d) g x := fun x => by
    have hd := hg.isMorse.1.mdifferentiableAt (x := x) (by simp)
    have h1 : HasMFDerivAt (collarModel d) 𝓘(ℝ, ℝ) (fun z => 1 - g z) x
        (-mfderiv (collarModel d) 𝓘(ℝ, ℝ) g x) := by
      have := (hasMFDerivAt_const (I := collarModel d) (I' := 𝓘(ℝ, ℝ))
        (1 : ℝ) x).sub hd.hasMFDerivAt
      exact this.congr_mfderiv (zero_sub _)
    exact ⟨fun h => ⟨hd, neg_eq_zero.1 (h1.mfderiv.symm.trans h.2)⟩,
      fun h => ⟨h1.mdifferentiableAt, by rw [h1.mfderiv, h.2]; exact neg_zero⟩⟩
  refine ⟨fun z => 1 - g z, ⟨⟨contMDiff_const.sub hg.isMorse.1, fun x hx => ?_⟩,
    fun x => ?_, ?_, ?_, ?_, ?_, fun x hx y hy h => ?_, fun {x} hx => ?_⟩, fun x => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hg.isMorse.2 x ((hcrit x).1 hx)
    refine ⟨h1, contMDiffAt_const.sub h2, hx, fun u hu => h4 u fun v => ?_⟩
    have e : chartHessian (collarModel d) (fun z => 1 - g z) x =
        -chartHessian (collarModel d) g x := by
      have e1 : fderiv ℝ ((fun z => 1 - g z) ∘ (extChartAt (collarModel d) x).symm) =
          -fderiv ℝ (g ∘ (extChartAt (collarModel d) x).symm) :=
        funext fun z => fderiv_const_sub (1 : ℝ)
      rw [chartHessian, chartHessian, e1, fderiv_neg]
    simpa [e] using hu v
  · have := hg.mem_Icc x
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  · rw [← hout, ← hg.preimage_one]
    ext x
    simp only [mem_preimage, mem_singleton_iff]
    constructor <;> intro h <;> linarith
  · rw [← hg.preimage_zero]
    ext x
    simp only [mem_preimage, mem_singleton_iff]
    constructor <;> intro h <;> linarith
  · rw [hg.boundary_eq, hout, union_empty, empty_union]
  · exact hg.finite_criticalPoints.subset fun x hx => (hcrit x).1 hx
  · exact hg.injOn_criticalPoints ((hcrit x).1 hx) ((hcrit y).1 hy) (by linarith)
  · have := hg.criticalValue_mem_Ioo ((hcrit x).1 hx)
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  · filter_upwards [hgin x] with p hp
    rw [hp]

/-- The critical points of an adapted function form a finite set in the interior. -/
theorem finite_criticalPoints_interior
    (hf : IsAdaptedMorseFunction (collarModel d) f ∅ W.inBoundary) :
    {x | IsCriticalPoint (𝓡 (d + 1)) (f ∘ W.interiorIncl) x}.Finite :=
  (hf.finite_criticalPoints.preimage W.isOpenEmbedding_interiorIncl.injective.injOn).subset
    fun x hx => (W.isCriticalPoint_interiorIncl_iff hf.isMorse.1 x).1 hx

/-- An adapted function of a filling can be changed off a closed set free of critical points, with
the same critical points, values and indices there, so that it has Morse charts at all of them in
the interior. -/
theorem exists_morseChart_modification
    (hf : IsAdaptedMorseFunction (collarModel d) f ∅ W.inBoundary) {C : Set W.carrier}
    (hC : IsClosed C) (hCf : ∀ x, IsCriticalPoint (collarModel d) f x → x ∉ C) :
    ∃ f', IsAdaptedMorseFunction (collarModel d) f' ∅ W.inBoundary ∧ EqOn f' f C ∧
      (∀ x, IsCriticalPoint (collarModel d) f' x ↔ IsCriticalPoint (collarModel d) f x) ∧
      (∀ x, IsCriticalPoint (collarModel d) f x →
        f' x = f x ∧ hessianIndex (collarModel d) f' x = hessianIndex (collarModel d) f x) ∧
      ∀ p, IsCriticalPoint (𝓡 (d + 1)) (f' ∘ W.interiorIncl) p →
        ∃ i χ, IsMorseChart (n := d + 1) (f' ∘ W.interiorIncl) p i χ := by
  classical
  have hι : Injective W.interiorIncl := W.isOpenEmbedding_interiorIncl.injective
  have hfs := hf.isMorse.1
  -- the function may only change inside a compact set of the interior
  obtain ⟨a, hacrit, ha⟩ : ∃ a, (∀ x, IsCriticalPoint (collarModel d) f x → f x < a) ∧ a < 1 :=
    ((((hf.finite_criticalPoints.eventually_all (l := 𝓝[<] (1 : ℝ))).2 fun x hx =>
      eventually_nhdsWithin_of_eventually_nhds
        (eventually_gt_nhds (hf.criticalValue_mem_Ioo hx).2)).and self_mem_nhdsWithin).exists :
      ∃ a, (∀ x ∈ {x | IsCriticalPoint (collarModel d) f x}, f x < a) ∧ a ∈ Iio (1 : ℝ))
  set C₀ := W.interiorIncl ⁻¹' (C ∪ {x | a ≤ f x})
  have hC₀ : IsClosed C₀ := (hC.union (isClosed_le continuous_const hfs.continuous)).preimage
    W.contMDiff_interiorIncl.continuous
  obtain ⟨F', hF', hFC, hFH, hFiff, hFval, hFchart⟩ :=
    exists_isMorseFunction_forall_isMorseChart_of_finite
      (W.isMorseFunction_comp_interiorIncl hf.isMorse) (finite_criticalPoints_interior hf) hC₀
  set f' := Function.extend W.interiorIncl F' f
  have hcomp : f' ∘ W.interiorIncl = F' := funext fun x => hι.extend_apply _ _ x
  have heq : ∀ x, x ∈ C ∨ a ≤ f x → f' x = f x := fun x hx => by
    by_cases hr : x ∈ range W.interiorIncl
    · obtain ⟨y, rfl⟩ := hr
      exact (hι.extend_apply _ _ y).trans (hFC hx)
    · exact Function.extend_apply' _ _ _ hr
  have hint : ∀ x, ¬ (collarModel d).IsInteriorPoint x → a < f x := fun x hx => by
    by_contra h
    exact hx (isInteriorPoint_of_lt_one hf (lt_of_le_of_lt (not_lt.1 h) ha))
  have hev : ∀ x, ¬ (collarModel d).IsInteriorPoint x → f' =ᶠ[𝓝 x] f := fun x hx =>
    eventually_of_mem ((isOpen_lt continuous_const hfs.continuous).mem_nhds (hint x hx))
      fun y hy => heq y (.inr (le_of_lt hy))
  have hinc : ∀ x, (collarModel d).IsInteriorPoint x → ∃ y, W.interiorIncl y = x := fun x hx =>
    W.range_interiorIncl.ge hx
  have hs' : ContMDiff (collarModel d) 𝓘(ℝ, ℝ) ∞ f' := fun x => by
    by_cases hx : (collarModel d).IsInteriorPoint x
    · obtain ⟨y, rfl⟩ := hinc x hx
      exact (W.isLocalDiffeomorph_interiorIncl y).contMDiffAt_comp_iff_o.1 (hcomp ▸ hF'.1 y)
    · exact hfs.contMDiffAt.congr_of_eventuallyEq (hev x hx)
  have hiff : ∀ x, IsCriticalPoint (collarModel d) f' x ↔
      IsCriticalPoint (collarModel d) f x := fun x => by
    by_cases hx : (collarModel d).IsInteriorPoint x
    · obtain ⟨y, rfl⟩ := hinc x hx
      rw [← W.isCriticalPoint_interiorIncl_iff hs' y, hcomp, hFiff,
        W.isCriticalPoint_interiorIncl_iff hfs y]
    · rw [IsCriticalPoint, IsCriticalPoint, (hev x hx).mdifferentiableAt_iff]
      constructor <;> rintro ⟨hd, hz⟩ <;> refine ⟨hd, ?_⟩
      exacts [(hev x hx).mfderiv_eq.symm.trans hz, (hev x hx).mfderiv_eq.trans hz]
  have hhess : ∀ x, IsCriticalPoint (collarModel d) f x →
      chartHessian (collarModel d) f' x = chartHessian (collarModel d) f x := fun x hx => by
    obtain ⟨y, rfl⟩ := hinc x (hf.isMorse.2 x hx).1
    have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
    let e := (W.isLocalDiffeomorph_interiorIncl y).mfderivToContinuousLinearEquiv (by simp)
    have he : ∀ v, e v = differential (𝓡 (d + 1)) (collarModel d) W.interiorIncl y v := fun v =>
      DFunLike.congr_fun (IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe
        (W.isLocalDiffeomorph_interiorIncl y) (by simp)) v
    refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
    obtain ⟨u', rfl⟩ := e.surjective u
    obtain ⟨v', rfl⟩ := e.surjective v
    have k₁ := chartHessian_comp_isLocalDiffeomorphAt (W.isLocalDiffeomorph_interiorIncl y)
      (W.isInteriorPoint_interiorIncl y) (hs'.contMDiffAt.of_le h2) ((hiff _).2 hx) u' v'
    have k₂ := chartHessian_comp_isLocalDiffeomorphAt (W.isLocalDiffeomorph_interiorIncl y)
      (W.isInteriorPoint_interiorIncl y) (hfs.contMDiffAt.of_le h2) hx u' v'
    rw [hcomp, hFH y ((W.isCriticalPoint_interiorIncl_iff hfs y).2 hx)] at k₁
    rw [he, he]
    exact k₁.symm.trans k₂
  have hat : ∀ x, IsCriticalPoint (collarModel d) f x →
      f' x = f x ∧ hessianIndex (collarModel d) f' x = hessianIndex (collarModel d) f x :=
    fun x hx => by
      refine ⟨?_, by rw [hessianIndex, hessianIndex, hhess x hx]⟩
      obtain ⟨y, rfl⟩ := hinc x (hf.isMorse.2 x hx).1
      exact (congrFun hcomp y).trans (hFval y ((W.isCriticalPoint_interiorIncl_iff hfs y).2 hx))
  -- the values stay in the interval
  obtain ⟨hlow, hhigh⟩ : (∀ x, 0 < f' x) ∧ ∀ x, (collarModel d).IsInteriorPoint x → f' x < 1 := by
    have hne : ∀ x, IsCriticalPoint (collarModel d) f' x → f' x ∈ Ioo (0 : ℝ) 1 := fun x hx => by
      rw [(hat x ((hiff x).1 hx)).1]
      exact hf.criticalValue_mem_Ioo ((hiff x).1 hx)
    have hext : ∀ z, (collarModel d).IsInteriorPoint z → (∀ y, f' z ≤ f' y) ∨ (∀ y, f' y ≤ f' z) →
        IsCriticalPoint (collarModel d) f' z := fun z hz hext => by
      obtain ⟨y, rfl⟩ := hinc z hz
      refine (W.isCriticalPoint_interiorIncl_iff hs' y).1
        ((isCriticalPoint_iff_fderiv_eq_zero BoundarylessManifold.isInteriorPoint
          (hcomp ▸ hF'.1.mdifferentiableAt (by simp))).2 ?_)
      have hy : W.interiorIncl ((extChartAt (𝓡 (d + 1)) y).symm (extChartAt (𝓡 (d + 1)) y y)) = W.interiorIncl y := by
        rw [extChartAt_to_inv]
      rcases hext with h | h
      · exact IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun z => by
          simpa only [comp_apply, hy] using h _)
      · exact IsLocalMax.fderiv_eq_zero (Eventually.of_forall fun z => by
          simpa only [comp_apply, hy] using h _)
    have hbd : ∀ z, ¬ (collarModel d).IsInteriorPoint z → f' z = 1 := fun z hz => by
      have hzb : z ∈ (∅ : Set W.carrier) ∪ W.inBoundary := hf.boundary_eq ▸
        ((collarModel d).isBoundaryPoint_iff_not_isInteriorPoint z).2 hz
      rw [empty_union, ← hf.preimage_one] at hzb
      rw [(hev z hz).eq_of_nhds]
      exact hzb
    refine ⟨fun x => ?_, fun x hx => ?_⟩
    · obtain ⟨z, -, hz⟩ := isCompact_univ.exists_isMinOn ⟨x, mem_univ x⟩
        hs'.continuous.continuousOn
      refine lt_of_lt_of_le ?_ (hz (mem_univ x))
      by_cases hzi : (collarModel d).IsInteriorPoint z
      · exact (hne z (hext z hzi (.inl fun y => hz (mem_univ y)))).1
      · rw [hbd z hzi]; exact one_pos
    · obtain ⟨z, -, hz⟩ := isCompact_univ.exists_isMaxOn ⟨x, mem_univ x⟩
        hs'.continuous.continuousOn
      by_cases hzi : (collarModel d).IsInteriorPoint z
      · exact lt_of_le_of_lt (hz (mem_univ x)) (hne z
          (hext z hzi (.inr fun y => hz (mem_univ y)))).2
      · have hx1 : f' x ≤ 1 := hbd z hzi ▸ hz (mem_univ x)
        refine hx1.lt_of_ne fun h1 => ?_
        exact absurd (hne x (hext x hx (.inr fun y => h1 ▸ hbd z hzi ▸ hz (mem_univ y)))).2
          h1.not_lt
  have hone : ∀ x, f' x = 1 ↔ x ∈ W.inBoundary := fun x => by
    rw [← hf.preimage_one]
    by_cases hx : (collarModel d).IsInteriorPoint x
    · refine iff_of_false (hhigh x hx).ne fun h => ?_
      have : x ∈ (collarModel d).boundary W.carrier := by
        rw [hf.boundary_eq, empty_union, ← hf.preimage_one]; exact h
      exact ((collarModel d).disjoint_interior_boundary).le_bot ⟨hx, this⟩
    · rw [(hev x hx).eq_of_nhds]; rfl
  refine ⟨f', ⟨⟨hs', fun x hx => ?_⟩, fun x => ⟨(hlow x).le, ?_⟩, ?_, Set.ext hone,
    hf.boundary_eq, hf.finite_criticalPoints.subset fun x hx => (hiff x).1 hx,
    fun x hx y hy h => ?_, fun {x} hx => ?_⟩, fun x hx => heq x (.inl hx), hiff, hat,
    fun p hp => ?_⟩
  · obtain ⟨h1, -, -, h4⟩ := hf.isMorse.2 x ((hiff x).1 hx)
    exact ⟨h1, hs'.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top), hx,
      hhess x ((hiff x).1 hx) ▸ h4⟩
  · by_cases hx : (collarModel d).IsInteriorPoint x
    · exact (hhigh x hx).le
    · rw [(hev x hx).eq_of_nhds]; exact (hf.mem_Icc x).2
  · exact eq_empty_of_forall_notMem fun x hx => (hlow x).ne' hx
  · rw [(hat x ((hiff x).1 hx)).1, (hat y ((hiff y).1 hy)).1] at h
    exact hf.injOn_criticalPoints ((hiff x).1 hx) ((hiff y).1 hy) h
  · rw [(hat x ((hiff x).1 hx)).1]
    exact hf.criticalValue_mem_Ioo ((hiff x).1 hx)
  · rw [hcomp] at hp ⊢
    have hp' := (hFiff p).1 hp
    have hpf := (W.isCriticalPoint_interiorIncl_iff hfs p).1 hp'
    refine hFchart p hp' fun h => ?_
    rcases h with h | h
    · exact hCf _ hpf h
    · exact (hacrit _ hpf).not_ge h

/-- On the interior of a filling an adapted function with Morse charts has a gradient-like field
with a flow. -/
theorem exists_isGradientLike_interior
    (hf : IsAdaptedMorseFunction (collarModel d) f ∅ W.inBoundary)
    (hc : ∀ p, IsCriticalPoint (𝓡 (d + 1)) (f ∘ W.interiorIncl) p →
      ∃ i χ, IsMorseChart (n := d + 1) (f ∘ W.interiorIncl) p i χ) :
    ∃ V φ, IsGradientLike (n := d + 1) (f ∘ W.interiorIncl) V ∧ IsFlowOf φ V := by
  have : LocallyCompactSpace W.Interior :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin (d + 1))) W.Interior
  refine exists_isGradientLike_isFlowOf (top := 1) (W.isMorseFunction_comp_interiorIncl hf.isMorse)
    (fun x => ?_) (fun b hb => isCompact_interior_sublevel hf hb)
    (finite_criticalPoints_interior hf) hc
  refine (hf.mem_Icc _).2.lt_of_ne fun h => ?_
  have hb : W.interiorIncl x ∈ (collarModel d).boundary W.carrier := by
    rw [hf.boundary_eq, empty_union, ← hf.preimage_one]; exact h
  exact ((collarModel d).disjoint_interior_boundary).le_bot
    ⟨W.isInteriorPoint_interiorIncl x, hb⟩

/-- Being ordered only depends on the critical points, their values and their indices. -/
theorem IsOrderedMorse.of_eq {M : ClosedOrientedManifold 3}
    {W : Bordism M (ClosedOrientedManifold.empty 3)} {f f' : W.carrier → ℝ} {a b : ℝ}
    (h : W.IsOrderedMorse f a b)
    (hf' : IsAdaptedMorseFunction (collarModel 3) f' ∅ W.inBoundary)
    (hiff : ∀ x, IsCriticalPoint (collarModel 3) f' x ↔ IsCriticalPoint (collarModel 3) f x)
    (heq : ∀ x, IsCriticalPoint (collarModel 3) f x →
      f' x = f x ∧ hessianIndex (collarModel 3) f' x = hessianIndex (collarModel 3) f x) :
    W.IsOrderedMorse f' a b where
  isAdapted := hf'
  zero_lt := h.zero_lt
  lt := h.lt
  lt_one := h.lt_one
  ne_value x hx := (heq x ((hiff x).1 hx)).1.symm ▸ h.ne_value x ((hiff x).1 hx)
  index_low x hx hlt := by
    obtain ⟨e1, e2⟩ := heq x ((hiff x).1 hx)
    exact e2 ▸ h.index_low x ((hiff x).1 hx) (e1 ▸ hlt)
  index_middle x hx hlt := by
    obtain ⟨e1, e2⟩ := heq x ((hiff x).1 hx)
    exact e2 ▸ h.index_middle x ((hiff x).1 hx) (e1 ▸ hlt)
  index_high x hx hlt := by
    obtain ⟨e1, e2⟩ := heq x ((hiff x).1 hx)
    exact e2 ▸ h.index_high x ((hiff x).1 hx) (e1 ▸ hlt)

end Bordism

end Canon

end
