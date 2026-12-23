import Canon.Models.TangleStacking.VerticalMove
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- Along a level, a differentiable `K` has derivative its horizontal slope `∂K/∂x`. -/
theorem hasDerivAt_level {K : ℝ × ℝ → ℝ} (hK : Differentiable ℝ K) (x h : ℝ) :
    HasDerivAt (fun x => K (x, h)) (fderiv ℝ K (x, h) (1, 0)) x := by
  have h1 : HasDerivAt (fun x : ℝ => (x, h)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id' x).prodMk (hasDerivAt_const x h)
  exact (hK (x, h)).hasFDerivAt.comp_hasDerivAt x h1

/-- A differentiable map of `ℝ` whose derivative is bounded below by `m > 0` is onto. -/
theorem surjective_of_le_deriv {f : ℝ → ℝ} (hf : Differentiable ℝ f) {m : ℝ} (hm : 0 < m)
    (hd : ∀ x, m ≤ deriv f x) : Function.Surjective f := by
  intro u
  set A := |u - f 0| / m with hAdef
  have hA : 0 ≤ A := div_nonneg (abs_nonneg _) hm.le
  have hmA : m * A = |u - f 0| := by rw [hAdef]; field_simp
  have h1 := mul_sub_le_image_sub_of_le_deriv hf hd (show (0 : ℝ) ≤ A from hA)
  have h2 := mul_sub_le_image_sub_of_le_deriv hf hd (show -A ≤ 0 by linarith)
  have hle := le_abs_self (u - f 0)
  have hge := neg_abs_le (u - f 0)
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (show -A ≤ A by linarith) hf.continuous.continuousOn
    (show u ∈ Icc (f (-A)) (f A) by
      constructor <;> nlinarith)
  exact ⟨x, hx⟩

/-- The plane map `(x, h) ↦ (K (x, h), h)`. -/
def planeMap (K : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (K p, p.2)

/-- The derivative of the plane map: `(a, b) ↦ (DK (a, b), b)`. -/
def planeDeriv (K : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  (fderiv ℝ K p).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The derivative of the plane map is injective when the horizontal slope is not zero. -/
theorem planeDeriv_injective {K : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : fderiv ℝ K p (1, 0) ≠ 0) :
    Function.Injective (planeDeriv K p) := by
  refine (injective_iff_map_eq_zero (planeDeriv K p)).2 ?_
  rintro ⟨a, b⟩ hv
  have hv' : (fderiv ℝ K p (a, b), b) = (0, 0) := hv
  simp only [Prod.mk.injEq] at hv'
  obtain ⟨ha, rfl⟩ := hv'
  have : (a, (0 : ℝ)) = a • ((1 : ℝ), (0 : ℝ)) := by simp
  rw [this, map_smul, smul_eq_mul] at ha
  rcases mul_eq_zero.1 ha with h | h
  · rw [h]; rfl
  · exact absurd h hp

/-- The derivative of the plane map as a linear equivalence. -/
def planeDerivEquiv {K : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : fderiv ℝ K p (1, 0) ≠ 0) :
    (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
  (LinearEquiv.ofInjectiveEndo (planeDeriv K p : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ)
    (planeDeriv_injective hp)).toContinuousLinearEquiv

/-- The linear equivalence is the derivative of the plane map. -/
theorem coe_planeDerivEquiv {K : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : fderiv ℝ K p (1, 0) ≠ 0) :
    (planeDerivEquiv hp : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) = planeDeriv K p :=
  ContinuousLinearMap.ext fun _ => rfl

/-- A smooth `K` with horizontal slope at least `m > 0` has a smooth inverse along the levels:
`L (K (x, h), h) = x` and `K (L (u, h), h) = u`. -/
theorem exists_smooth_levelInverse {K : ℝ × ℝ → ℝ} (hK : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) K)
    {m : ℝ} (hm : 0 < m) (hpos : ∀ p, m ≤ fderiv ℝ K p (1, 0)) :
    ∃ L : ℝ × ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) L ∧ (∀ x h, L (K (x, h), h) = x) ∧
      ∀ u h, K (L (u, h), h) = u := by
  have hdiff : Differentiable ℝ K := differentiable_of_top hK
  have hne : ∀ p, fderiv ℝ K p (1, 0) ≠ 0 := fun p => (lt_of_lt_of_le hm (hpos p)).ne'
  have hmono : ∀ h, StrictMono fun x => K (x, h) := fun h =>
    strictMono_of_deriv_pos fun x => by
      rw [(hasDerivAt_level hdiff x h).deriv]
      exact lt_of_lt_of_le hm (hpos (x, h))
  have hsurj : ∀ h, Function.Surjective fun x => K (x, h) := fun h =>
    surjective_of_le_deriv (fun x => (hasDerivAt_level hdiff x h).differentiableAt) hm
      (fun x => by rw [(hasDerivAt_level hdiff x h).deriv]; exact hpos (x, h))
  have hinj : Function.Injective (planeMap K) := by
    rintro ⟨x, h⟩ ⟨x', h'⟩ hxx
    simp only [planeMap, Prod.mk.injEq] at hxx
    obtain ⟨h1, rfl⟩ := hxx
    exact Prod.ext ((hmono h).injective h1) rfl
  have hsur : Function.Surjective (planeMap K) := by
    rintro ⟨u, h⟩
    obtain ⟨x, hx⟩ := hsurj h u
    exact ⟨(x, h), Prod.ext hx rfl⟩
  have hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (planeMap K) := hK.prodMk contDiff_snd
  have hstrict : ∀ p, HasStrictFDerivAt (planeMap K)
      ((planeDerivEquiv (hne p) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ)) p := fun p => by
    rw [coe_planeDerivEquiv]
    exact (hK.contDiffAt.hasStrictFDerivAt (WithTop.coe_ne_zero.2 ENat.top_ne_zero)).prodMk
      hasStrictFDerivAt_snd
  have hopen : IsOpenMap (planeMap K) := isOpenMap_of_hasStrictFDerivAt_equiv hstrict
  let e : (ℝ × ℝ) ≃ (ℝ × ℝ) := Equiv.ofBijective (planeMap K) ⟨hinj, hsur⟩
  let eh : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := e.toHomeomorphOfContinuousOpen hc.continuous hopen
  have hsymm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) eh.symm :=
    eh.contDiff_symm (f₀' := fun p => planeDerivEquiv (hne p))
      (fun p => (hstrict p).hasFDerivAt) hc
  have happ : ∀ p, eh p = planeMap K p := fun p => rfl
  refine ⟨fun q => (eh.symm q).1, contDiff_fst.comp hsymm, fun x h => ?_, fun u h => ?_⟩
  · have h1 : eh.symm (eh (x, h)) = (x, h) := eh.symm_apply_apply (x, h)
    rw [happ] at h1
    exact congrArg Prod.fst h1
  · have h1 : eh (eh.symm (u, h)) = (u, h) := eh.apply_symm_apply (u, h)
    rw [happ] at h1
    have h2 : (eh.symm (u, h)).2 = h := congrArg Prod.snd h1
    have h3 : K (eh.symm (u, h)) = u := congrArg Prod.fst h1
    have h4 : ((eh.symm (u, h)).1, h) = eh.symm (u, h) := Prod.ext rfl h2.symm
    show K ((eh.symm (u, h)).1, h) = u
    rw [h4, h3]

/-- The level map `(x, y, h) ↦ (K (x, h), y, h)`. -/
def levelMap (K : ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (K (p.1, p.2.2), p.2.1, p.2.2)

/-- The level map of a smooth `K` is smooth. -/
theorem contDiff_levelMap {K : ℝ × ℝ → ℝ} (hK : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) K) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (levelMap K) :=
  (hK.comp (contDiff_fst.prodMk contDiff_snd.snd)).prodMk
    (contDiff_snd.fst.prodMk contDiff_snd.snd)

/-- An inverse along the levels gives an inverse of the level map. -/
theorem levelMap_leftInverse {K L : ℝ × ℝ → ℝ} (h1 : ∀ x h, L (K (x, h), h) = x)
    (p : ℝ × ℝ × ℝ) : levelMap L (levelMap K p) = p := by
  obtain ⟨x, y, h⟩ := p
  simp only [levelMap, h1]

/-- The level map is the identity on the levels where `K` is the identity. -/
theorem levelMap_fix {K : ℝ × ℝ → ℝ} {ε : ℝ} (hid : ∀ x h, h < ε ∨ 1 - ε < h → K (x, h) = x)
    (p : ℝ × ℝ × ℝ) (hp : p.2.2 < ε ∨ 1 - ε < p.2.2) : levelMap K p = p := by
  obtain ⟨x, y, h⟩ := p
  simp only [levelMap, hid x h hp]

/-- The blend `(1 - s) x + s K (x, h)` of the identity and `K`. -/
def blendK (K : ℝ × ℝ → ℝ) (s : ℝ) (p : ℝ × ℝ) : ℝ := (1 - s) * p.1 + s * K p

/-- The blend of a smooth `K` is smooth. -/
theorem contDiff_blendK {K : ℝ × ℝ → ℝ} (hK : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) K) (s : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (blendK K s) :=
  (contDiff_const.mul contDiff_fst).add (contDiff_const.mul hK)

/-- The horizontal slope of the blend is the blend of the slopes. -/
theorem fderiv_blendK_apply {K : ℝ × ℝ → ℝ} (hK : Differentiable ℝ K) (s : ℝ) (p : ℝ × ℝ) :
    fderiv ℝ (blendK K s) p (1, 0) = (1 - s) + s * fderiv ℝ K p (1, 0) := by
  have hd : HasFDerivAt (blendK K s)
      ((1 - s) • ContinuousLinearMap.fst ℝ ℝ ℝ + s • fderiv ℝ K p) p :=
    (hasFDerivAt_fst.const_mul (1 - s)).add ((hK p).hasFDerivAt.const_mul s)
  rw [hd.fderiv]
  simp

/-- For `s ∈ [0, 1]` the slope of the blend is at least `min 1 m`. -/
theorem le_fderiv_blendK {K : ℝ × ℝ → ℝ} (hK : Differentiable ℝ K) {m : ℝ}
    (hpos : ∀ p, m ≤ fderiv ℝ K p (1, 0)) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (p : ℝ × ℝ) :
    min 1 m ≤ fderiv ℝ (blendK K s) p (1, 0) := by
  rw [fderiv_blendK_apply hK]
  have h1 := min_le_left 1 m
  have h2 : min 1 m ≤ fderiv ℝ K p (1, 0) := (min_le_right 1 m).trans (hpos p)
  have h3 : (1 - s) * min 1 m ≤ (1 - s) * 1 := mul_le_mul_of_nonneg_left h1 (by linarith)
  have h4 : s * min 1 m ≤ s * fderiv ℝ K p (1, 0) := mul_le_mul_of_nonneg_left h2 hs0
  nlinarith

variable (T : RibbonTangle Lab) {K : ℝ × ℝ → ℝ} (hK : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) K)
  {m : ℝ} (hm : 0 < m) (hpos : ∀ p, m ≤ fderiv ℝ K p (1, 0)) {ε : ℝ} (hε : 0 < ε)
  (hid : ∀ x h, h < ε ∨ 1 - ε < h → K (x, h) = x)

/-- `T` moved by the level map of `K`: each point `(x, y, h)` goes to `(K (x, h), y, h)`. -/
def levelMove : RibbonTangle Lab :=
  moveBy T (levelMap K) (levelMap (exists_smooth_levelInverse hK hm hpos).choose)
    (contDiff_levelMap hK) (contDiff_levelMap (exists_smooth_levelInverse hK hm hpos).choose_spec.1)
    (levelMap_leftInverse (exists_smooth_levelInverse hK hm hpos).choose_spec.2.1) ε hε
    (levelMap_fix hid)

/-- The moved tangle is the level map applied to `T`. -/
theorem levelMove_toFun (x) :
    (levelMove T hK hm hpos hε hid).toFun x = levelMap K (T.toFun x) := rfl

/-- `T` moved by a level map that is the identity near the two planes is isotopic to `T`, along
the blend of the identity and `K`. -/
theorem isotopic_levelMove : T.Isotopic (levelMove T hK hm hpos hε hid) := by
  have hσ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun q : ℝ × (ℝ × ℝ × ℝ) =>
      Real.smoothTransition q.1 := Real.smoothTransition.contDiff.comp contDiff_fst
  have hx : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun q : ℝ × (ℝ × ℝ × ℝ) => q.2.1 :=
    contDiff_snd.fst
  have hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun q : ℝ × (ℝ × ℝ × ℝ) => q.2.2.2 :=
    contDiff_snd.snd.snd
  have hKq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun q : ℝ × (ℝ × ℝ × ℝ) =>
      K (q.2.1, q.2.2.2) := hK.comp (hx.prodMk hh)
  refine isotopic_moveBy T _ _ _ _ _ _ _ _
    (fun q => levelMap (blendK K (Real.smoothTransition q.1)) q.2) ?_ (fun t => ?_)
    (fun p => ?_) (fun t p hp => ?_) (fun p => ?_)
  · exact (((contDiff_const.sub hσ).mul hx).add (hσ.mul hKq)).prodMk
      (contDiff_snd.snd.fst.prodMk hh)
  · obtain ⟨L, hL, hL1, hL2⟩ := exists_smooth_levelInverse
      (contDiff_blendK hK (Real.smoothTransition t)) (lt_min one_pos hm)
      (le_fderiv_blendK (differentiable_of_top hK) hpos (Real.smoothTransition.nonneg t)
        (Real.smoothTransition.le_one t))
    refine ⟨levelMap L, contDiff_levelMap hL, levelMap_leftInverse hL1, fun p => ?_⟩
    obtain ⟨x, y, h⟩ := p
    simp only [levelMap, hL2]
  · obtain ⟨x, y, h⟩ := p
    simp [levelMap, blendK, Real.smoothTransition.zero]
  · obtain ⟨x, y, h⟩ := p
    have hK' := hid x h hp
    simp only [levelMap, blendK, hK']
    exact Prod.ext (by simp only; ring) rfl
  · obtain ⟨x, y, h⟩ := p
    simp [levelMap, blendK, Real.smoothTransition.one]

end TangleStacking
