import Canon.Other.Proofs.Knot.Diagram.Projection
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Topology.Plane.JordanSchoenflies
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Level functions of smooth Jordan curves

A smoothly embedded closed curve in the plane is the regular zero set of a smooth function that is
positive exactly on the domain inside the curve. Two disjoint such curves either lie one inside
the other, with their closed domains nested, or bound disjoint closed domains.
-/

noncomputable section

open scoped ContDiff Topology
open Set Function Filter Metric Bornology

namespace Canon

/-- A smoothly embedded closed curve in the plane, as a map of period one. -/
structure IsSmoothJordanCurve (γ : ℝ → ℝ × ℝ) : Prop where
  smooth : ContDiff ℝ ∞ γ
  periodic : Periodic γ 1
  deriv_ne_zero : ∀ t, deriv γ t ≠ 0
  eq_imp : ∀ s t, γ s = γ t → ∃ k : ℤ, t = s + k

/-- The direction to the right of a plane vector. -/
def rightOf (v : ℝ × ℝ) : ℝ × ℝ := (v.2, -v.1)

/-- A nonzero vector followed by the one to its right is a clockwise pair. -/
lemma planeCross_rightOf_neg {v : ℝ × ℝ} (hv : v ≠ 0) : Link.planeCross v (rightOf v) < 0 := by
  have h₁ := mul_self_nonneg v.1
  have h₂ := mul_self_nonneg v.2
  have h : v.1 * v.1 + v.2 * v.2 ≠ 0 := fun h =>
    hv (Prod.ext (mul_self_add_mul_self_eq_zero.1 h).1 (mul_self_add_mul_self_eq_zero.1 h).2)
  simp only [rightOf, Link.planeCross]
  rcases h.lt_or_gt with h | h <;> linarith

/-- A smooth function positive exactly on the open domain inside a closed curve, vanishing exactly
on the curve and regular there, its derivative to the right of the curve having the sign `σ`. -/
structure IsJordanLevel (γ : ℝ → ℝ × ℝ) (g : ℝ × ℝ → ℝ) (σ : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g
  sign_eq : σ = 1 ∨ σ = -1
  eq_zero_iff : ∀ x, g x = 0 ↔ x ∈ range γ
  nonempty_pos : {x | 0 < g x}.Nonempty
  isBounded_pos : IsBounded {x | 0 < g x}
  isPreconnected_pos : IsPreconnected {x | 0 < g x}
  isPreconnected_nonpos : IsPreconnected {x | g x ≤ 0}
  frontier_pos : frontier {x | 0 < g x} = range γ
  closure_pos : closure {x | 0 < g x} = {x | 0 ≤ g x}
  contractible : ContractibleSpace {x | 0 ≤ g x}
  fderiv_right : ∀ t, 0 < σ * fderiv ℝ g (γ t) (rightOf (deriv γ t))

namespace IsSmoothJordanCurve

variable {γ : ℝ → ℝ × ℝ} (hγ : IsSmoothJordanCurve γ)

/-- A function that is smooth on an open set around the closed support of a smooth weight gives,
times the weight, a smooth function on everything. -/
lemma contDiff_weighted {U : Set (ℝ × ℝ)} [DecidablePred (· ∈ U)] {η β : ℝ × ℝ → ℝ}
    (hU : IsOpen U) (hη : ContDiff ℝ ∞ η) (hβ : ContDiffOn ℝ ∞ β U) (hsupp : tsupport η ⊆ U) :
    ContDiff ℝ ∞ fun x => if x ∈ U then η x * β x else 0 := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ U
  · refine ((hη.contDiffAt).mul (hβ.contDiffAt (hU.mem_nhds hx))).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hx] with y hy using if_pos hy
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds fun h => hx (hsupp h)] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]

include hγ in
/-- Points of the curve near `γ t₀` have parameters near `t₀` modulo one. -/
lemma eventually_param_near (t₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in 𝓝 (γ t₀), ∀ s, γ s = x → ∃ k : ℤ, |s - t₀ - k| < δ := by
  set K := γ '' (Icc (t₀ - 1 / 2) (t₀ + 1 / 2) \ Ioo (t₀ - δ) (t₀ + δ))
  have hK : IsClosed K :=
    (((isCompact_Icc).diff isOpen_Ioo).image hγ.smooth.continuous).isClosed
  have hnot : γ t₀ ∉ K := by
    rintro ⟨s, ⟨hs, hs'⟩, he⟩
    obtain ⟨k, hk⟩ := hγ.eq_imp s t₀ he
    have h₁ : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [hs.2]
    have h₂ : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hs.1]
    obtain rfl : k = 0 := by
      have := Int.cast_lt.1 h₁
      have := Int.cast_lt.1 h₂
      omega
    exact hs' ⟨by simp at hk; linarith, by simp at hk; linarith⟩
  filter_upwards [hK.isOpen_compl.mem_nhds hnot] with x hx s hs
  set k := ⌊s - t₀ + 1 / 2⌋ with hk
  have h₁ := Int.floor_le (s - t₀ + 1 / 2)
  have h₂ := Int.lt_floor_add_one (s - t₀ + 1 / 2)
  rw [← hk] at h₁ h₂
  refine ⟨k, ?_⟩
  by_contra hlt
  refine hx ⟨s - k, ⟨⟨by linarith, by linarith⟩, fun h => hlt ?_⟩, ?_⟩
  · rw [abs_lt]; constructor <;> linarith [h.1, h.2]
  · rw [← hs]; simpa using (hγ.periodic.sub_int_mul_eq (x := s) k)

include hγ in
/-- The curve as a Jordan curve in the complex plane. -/
lemma exists_circle :
    ∃ c : Circle → ℂ, Continuous c ∧ Injective c ∧
      range c = Complex.equivRealProdCLM.symm '' range γ := by
  let l : AddCircle (1 : ℝ) → ℝ × ℝ := hγ.periodic.lift
  have hl : Continuous l := continuous_coinduced_dom.2 hγ.smooth.continuous
  have hi : Injective l := by
    intro a b
    induction a using QuotientAddGroup.induction_on with
    | _ s => induction b using QuotientAddGroup.induction_on with
      | _ t =>
        intro h
        obtain ⟨k, hk⟩ := hγ.eq_imp s t h
        rw [hk, QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff (k : ℝ)).2
          (AddSubgroup.mem_zmultiples_iff.2 ⟨k, by simp⟩), add_zero]
  let e := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm
  refine ⟨fun u => Complex.equivRealProdCLM.symm (l (e u)), by fun_prop,
    fun u v h => e.injective (hi (Complex.equivRealProdCLM.symm.injective h)), ?_⟩
  rw [range_comp' Complex.equivRealProdCLM.symm, show (range fun u => l (e u)) = range l from
    e.surjective.range_comp l]
  congr 1
  exact Quotient.mk_surjective.range_comp l |>.symm

include hγ in
/-- The domain inside the curve, with the closed disc over it. -/
lemma exists_domain :
    ∃ (Ω : Set (ℝ × ℝ)) (F : ℂ → ℝ × ℝ), IsOpen Ω ∧ Ω.Nonempty ∧ IsBounded Ω ∧
      IsPreconnected Ω ∧ IsPreconnected Ωᶜ ∧ frontier Ω = range γ ∧
      ContinuousOn F (closedBall 0 1) ∧ InjOn F (closedBall 0 1) ∧
      F '' sphere 0 1 = range γ ∧ F '' ball 0 1 = Ω ∧ F '' closedBall 0 1 = closure Ω := by
  obtain ⟨c, hc, hci, hcr⟩ := hγ.exists_circle
  obtain ⟨F, hF, hFi, hS, ho, hb, hcc, hfr⟩ := exists_jordan_disc hc hci
  let φ := Complex.equivRealProdCLM.toHomeomorph
  have hφr : φ '' range c = range γ := by
    rw [hcr, image_image]; simp [φ]
  have himg : ∀ s, (φ ∘ F) '' s = φ '' (F '' s) := fun s => image_comp ..
  refine ⟨φ '' (F '' ball 0 1), φ ∘ F, φ.isOpenMap _ ho,
    ((nonempty_ball.2 one_pos).image _).image _,
    Complex.equivRealProdCLM.lipschitz.isBounded_image hb,
    ((convex_ball 0 1).isPreconnected.image F (hF.mono ball_subset_closedBall)).image _
      φ.continuous.continuousOn, ?_, ?_, φ.continuous.comp_continuousOn hF,
    fun a ha b hb h => hFi ha hb (φ.injective h), by rw [himg, hS, hφr], himg _, ?_⟩
  · rw [← φ.image_compl]; exact hcc.image _ φ.continuous.continuousOn
  · rw [← φ.image_frontier, hfr, hφr]
  · rw [himg, ← φ.image_closure]
    congr 1
    refine subset_antisymm ?_ (closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall _ _).image_of_continuousOn hF).isClosed)
    have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
    have := ContinuousOn.image_closure (s := ball (0 : ℂ) 1) (f := F) (hcl ▸ hF)
    rwa [hcl] at this

/-- The derivative of the map `(a, b) ↦ γ (t + a) + b R`. -/
lemma injective_normalDeriv {v R : ℝ × ℝ} (h : Link.planeCross v R ≠ 0) :
    Injective ((ContinuousLinearMap.toSpanSingleton ℝ v).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
      (ContinuousLinearMap.toSpanSingleton ℝ R).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  simp at hw
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 hw
  simp at e₁ e₂
  have k₁ : w.1 * Link.planeCross v R = 0 := by
    simp only [Link.planeCross]; linear_combination R.2 * e₁ - R.1 * e₂
  have k₂ : w.2 * Link.planeCross v R = 0 := by
    simp only [Link.planeCross]; linear_combination v.1 * e₂ - v.2 * e₁
  simp [h] at k₁ k₂
  exact Prod.ext k₁ k₂

include hγ in
/-- Near a point of the curve a smooth function vanishes on the curve, is positive exactly inside
and negative exactly outside, and is regular along the curve. -/
lemma exists_localSide {Ω : Set (ℝ × ℝ)} {F : ℂ → ℝ × ℝ} (hΩo : IsOpen Ω)
    (hfr : frontier Ω = range γ) (hF : ContinuousOn F (closedBall 0 1))
    (hFi : InjOn F (closedBall 0 1)) (hS : F '' sphere 0 1 = range γ)
    (hcl : F '' closedBall 0 1 = closure Ω) (t₀ : ℝ) :
    ∃ (U : Set (ℝ × ℝ)) (β : ℝ × ℝ → ℝ), IsOpen U ∧ γ t₀ ∈ U ∧ ContDiffOn ℝ ∞ β U ∧
      (∀ x ∈ U, (0 < β x ↔ x ∈ Ω) ∧ (β x < 0 ↔ x ∉ closure Ω) ∧ (β x = 0 ↔ x ∈ range γ)) ∧
      ∀ t, γ t ∈ U → fderiv ℝ β (γ t) (rightOf (deriv γ t)) ≠ 0 := by
  set R := rightOf (deriv γ t₀) with hR
  let Φ : ℝ × ℝ → ℝ × ℝ := fun w => γ (t₀ + w.1) + w.2 • R
  let A : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ := fun w =>
    (ContinuousLinearMap.toSpanSingleton ℝ (deriv γ (t₀ + w.1))).comp
      (ContinuousLinearMap.fst ℝ ℝ ℝ) +
      (ContinuousLinearMap.toSpanSingleton ℝ R).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hΦ : ContDiff ℝ ∞ Φ :=
    (hγ.smooth.comp (contDiff_const.add contDiff_fst)).add (contDiff_snd.smul contDiff_const)
  have hd : ∀ w, HasFDerivAt Φ (A w) w := fun w => by
    have h1 : HasDerivAt (fun a => γ (t₀ + a)) (deriv γ (t₀ + w.1)) w.1 :=
      ((hγ.smooth.differentiable (by simp) (t₀ + w.1)).hasDerivAt).comp_const_add t₀ w.1
    exact (h1.hasFDerivAt.comp w hasFDerivAt_fst).add
      (hasFDerivAt_snd.smul_const R |>.congr_fderiv (by ext <;> simp))
  have hcross : Link.planeCross (deriv γ t₀) R ≠ 0 :=
    (planeCross_rightOf_neg (hγ.deriv_ne_zero t₀)).ne
  have hne : ∀ᶠ w : ℝ × ℝ in 𝓝 0, Link.planeCross (deriv γ (t₀ + w.1)) R ≠ 0 := by
    have hc := hγ.smooth.continuous_deriv (by simp)
    exact ContinuousAt.eventually_ne (by unfold Link.planeCross; fun_prop) (by simpa using hcross)
  let equiv : ∀ w : ℝ × ℝ, Link.planeCross (deriv γ (t₀ + w.1)) R ≠ 0 → (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    fun w hw => (LinearEquiv.ofInjectiveEndo (A w).toLinearMap
      (injective_normalDeriv hw)).toContinuousLinearEquiv
  have h0ne : Link.planeCross (deriv γ (t₀ + (0 : ℝ × ℝ).1)) R ≠ 0 := by simpa using hcross
  let e := hΦ.contDiffAt.toOpenPartialHomeomorph Φ (f' := equiv 0 h0ne) (hd 0) (by simp)
  have he : ∀ w, e w = Φ w := fun w => rfl
  have hsrc : (0 : ℝ × ℝ) ∈ e.source := hΦ.contDiffAt.mem_toOpenPartialHomeomorph_source _ _
  have hΦ0 : Φ 0 = γ t₀ := by simp [Φ]
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem (e.open_source.mem_nhds hsrc) hne)
  -- inside a small box the curve is the middle segment
  set T := e.target ∩ e.symm ⁻¹' ball 0 r with hT
  have hTo : IsOpen T := e.isOpen_inter_preimage_symm isOpen_ball
  have hmemT : ∀ w ∈ ball (0 : ℝ × ℝ) r, Φ w ∈ T := fun w hw => by
    have hw' := (hball hw).1
    refine ⟨he w ▸ e.map_source hw', ?_⟩
    rw [mem_preimage, ← he w, e.left_inv hw']
    exact hw
  obtain ⟨V, hV, hVo, ht₀V⟩ := _root_.eventually_nhds_iff.1
    (hγ.eventually_param_near t₀ (half_pos hr))
  set U₀ := T ∩ V with hU₀
  have hU₀o : IsOpen U₀ := hTo.inter hVo
  have hmid : ∀ x ∈ U₀, (e.symm x).2 = 0 ↔ x ∈ range γ := fun x hx => by
    have hxe : Φ (e.symm x) = x := (he _).symm.trans (e.right_inv hx.1.1)
    constructor
    · exact fun h => ⟨t₀ + (e.symm x).1, Eq.trans (by simp [Φ, h]) hxe⟩
    · rintro ⟨s, rfl⟩
      obtain ⟨k, hk⟩ := hV _ hx.2 s rfl
      have hin : (s - t₀ - k, (0 : ℝ)) ∈ ball (0 : ℝ × ℝ) r := by
        rw [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, norm_zero]
        exact max_lt (hk.trans (half_lt_self hr)) hr
      have hΦs : Φ (s - t₀ - k, 0) = γ s := by
        have := hγ.periodic.sub_int_mul_eq (x := s) k
        simp only [mul_one] at this
        simp only [Φ, zero_smul, add_zero, ← this]
        ring_nf
      rw [← hΦs, ← he, e.left_inv (hball hin).1]
  -- a smaller box, whose two halves are connected
  obtain ⟨ρ, hρ, hρU⟩ : ∃ ρ > 0, ball (0 : ℝ × ℝ) ρ ⊆ ball 0 r ∩ Φ ⁻¹' U₀ := by
    refine Metric.mem_nhds_iff.1 (inter_mem (ball_mem_nhds _ hr)
      (hΦ.continuous.continuousAt.preimage_mem_nhds (hU₀o.mem_nhds ?_)))
    exact ⟨hmemT 0 (mem_ball_self hr), hΦ0 ▸ ht₀V⟩
  set B := ball (0 : ℝ × ℝ) ρ with hB
  set U := e.target ∩ e.symm ⁻¹' B with hU
  have hBsrc : B ⊆ e.source := fun w hw => (hball (hρU hw).1).1
  have hUimg : U = Φ '' B := by
    ext x
    constructor
    · exact fun hx => ⟨e.symm x, hx.2, (he _).symm.trans (e.right_inv hx.1)⟩
    · rintro ⟨w, hw, rfl⟩
      rw [← he]
      refine ⟨e.map_source (hBsrc hw), ?_⟩
      show e.symm (e w) ∈ B
      rwa [e.left_inv (hBsrc hw)]
  have hsymm : ∀ w ∈ B, e.symm (Φ w) = w := fun w hw => by rw [← he, e.left_inv (hBsrc hw)]
  have hUo : IsOpen U := e.isOpen_inter_preimage_symm isOpen_ball
  have hzero : ∀ x ∈ U, (e.symm x).2 = 0 ↔ x ∈ range γ := fun x hx => by
    refine hmid x ?_
    rw [← e.right_inv hx.1, he]
    exact (hρU hx.2).2
  have hsmooth : ContDiffOn ℝ ∞ (fun x => (e.symm x).2) U := fun x hx => by
    refine (ContDiffAt.snd ?_).contDiffWithinAt
    have hw := (hball (hρU hx.2).1).2
    exact e.contDiffAt_symm (f₀' := equiv (e.symm x) hw) hx.1 (hd _)
      hΦ.contDiffAt
  have hhalf : ∀ C : Set (ℝ × ℝ), Convex ℝ C → C ⊆ {w | w.2 ≠ 0} →
      Φ '' (B ∩ C) ⊆ Ω ∨ Φ '' (B ∩ C) ⊆ (closure Ω)ᶜ := fun C hC hne' => by
    refine (((convex_ball 0 ρ).inter hC).isPreconnected.image _
      hΦ.continuous.continuousOn).subset_or_subset hΩo isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) ?_
    rintro _ ⟨w, hw, rfl⟩
    have hΦU : Φ w ∈ U := hUimg ▸ ⟨w, hw.1, rfl⟩
    have : Φ w ∉ frontier Ω := by
      rw [hfr, ← hzero _ hΦU, hsymm w hw.1]; exact hne' hw.2
    rw [hΩo.frontier_eq] at this
    by_cases h : Φ w ∈ closure Ω
    · exact Or.inl (not_not.1 fun h' => this ⟨h, h'⟩)
    · exact Or.inr h
  have ht₀U : γ t₀ ∈ U := hUimg ▸ ⟨0, mem_ball_self hρ, hΦ0⟩
  have hnotsub : ¬ U ⊆ closure Ω := fun hsub => by
    obtain ⟨z, hz, hzγ⟩ : γ t₀ ∈ F '' sphere 0 1 := hS ▸ mem_range_self t₀
    have : CompactSpace (closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
    have hemb := hF.domRestrict.isClosedEmbedding
      fun a b h => Subtype.ext (hFi a.2 b.2 h)
    let ψ := hemb.isEmbedding.toHomeomorph
    let π := Complex.equivRealProdCLM
    classical
    let inv : ℝ × ℝ → ℝ × ℝ := fun x =>
      if h : x ∈ range ((closedBall (0 : ℂ) 1).domRestrict F) then π (ψ.symm ⟨x, h⟩) else 0
    have hmemr : ∀ x ∈ U, x ∈ range ((closedBall (0 : ℂ) 1).domRestrict F) := fun x hx => by
      obtain ⟨a, ha, rfl⟩ : x ∈ F '' closedBall 0 1 := hcl ▸ hsub hx
      exact ⟨⟨a, ha⟩, rfl⟩
    have hinvc : ContinuousOn inv U := by
      refine continuousOn_iff_continuous_domRestrict.2 ?_
      have : U.domRestrict inv = fun x : U => π (ψ.symm ⟨x.1, hmemr _ x.2⟩) :=
        funext fun x => dif_pos (hmemr _ x.2)
      rw [this]
      fun_prop
    have hinvi : InjOn inv U := fun a ha b hb h => by
      simp only [inv, dif_pos (hmemr _ ha), dif_pos (hmemr _ hb)] at h
      exact congrArg Subtype.val (ψ.symm.injective (Subtype.ext (π.injective h)))
    have hopen := isOpen_image_of_continuousOn_injOn hUo hinvc hinvi
    have hz' : inv (γ t₀) = π z := by
      rw [show inv (γ t₀) = π (ψ.symm ⟨γ t₀, hmemr _ ht₀U⟩) from dif_pos _]
      congr 1
      have : ψ.symm ⟨γ t₀, hmemr _ ht₀U⟩ = ⟨z, sphere_subset_closedBall hz⟩ :=
        ψ.symm_apply_eq.2 (Subtype.ext hzγ.symm)
      rw [this]
    have hsub' : inv '' U ⊆ π '' closedBall 0 1 := by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨_, (ψ.symm ⟨x, hmemr _ hx⟩).2, ?_⟩
      simp only [inv, dif_pos (hmemr _ hx)]
    have hmem : π z ∈ interior (π '' closedBall 0 1) :=
      mem_interior.2 ⟨_, hsub', hopen, ⟨γ t₀, ht₀U, hz'⟩⟩
    rw [show (π '' closedBall 0 1 : Set (ℝ × ℝ)) = π.toHomeomorph '' closedBall 0 1 from rfl,
      ← π.toHomeomorph.image_interior, interior_closedBall _ one_ne_zero] at hmem
    obtain ⟨w, hw, hwz⟩ := hmem
    rw [π.toHomeomorph.injective hwz] at hw
    simp [mem_sphere_zero_iff_norm.1 hz] at hw
  have hmeets : (U ∩ Ω).Nonempty :=
    mem_closure_iff.1 (frontier_subset_closure (hfr ▸ mem_range_self t₀)) U hUo ht₀U
  -- the side of the chart that lies inside
  have hsplit : ∀ x ∈ U, ∀ c : ℝ, c < 0 ∨ 0 < c → 0 < c * (e.symm x).2 →
      x ∈ Φ '' (B ∩ {w | 0 < c * w.2}) := fun x hx c _ hc =>
    ⟨e.symm x, ⟨hx.2, hc⟩, (he _).symm.trans (e.right_inv hx.1)⟩
  have hconv : ∀ c : ℝ, Convex ℝ {w : ℝ × ℝ | 0 < c * w.2} := fun c =>
    convex_halfSpace_gt (f := fun w : ℝ × ℝ => c * w.2)
      ⟨fun a b => by simp [mul_add], fun a b => by simp; ring⟩ 0
  have hdich := fun c : ℝ => hhalf _ (hconv c) fun w hw h0 => by
    simp [h0] at hw
  obtain ⟨c, hc, hin, hout⟩ : ∃ c : ℝ, (c = 1 ∨ c = -1) ∧
      Φ '' (B ∩ {w | 0 < c * w.2}) ⊆ Ω ∧ Φ '' (B ∩ {w | 0 < -c * w.2}) ⊆ (closure Ω)ᶜ := by
    rcases hdich 1 with h₁ | h₁ <;> rcases hdich (-1) with h₂ | h₂
    · refine absurd (fun x hx => ?_) hnotsub
      rcases lt_trichotomy (e.symm x).2 0 with h | h | h
      · exact subset_closure (h₂ (hsplit x hx _ (Or.inl neg_one_lt_zero) (by linarith)))
      · exact frontier_subset_closure (hfr ▸ (hzero x hx).1 h)
      · exact subset_closure (h₁ (hsplit x hx _ (Or.inr one_pos) (by linarith)))
    · exact ⟨1, Or.inl rfl, h₁, h₂⟩
    · exact ⟨-1, Or.inr rfl, h₂, by simpa using h₁⟩
    · obtain ⟨x, hx, hxΩ⟩ := hmeets
      rcases lt_trichotomy (e.symm x).2 0 with h | h | h
      · exact absurd (subset_closure hxΩ)
          (h₂ (hsplit x hx _ (Or.inl neg_one_lt_zero) (by linarith)))
      · have h' : x ∈ frontier Ω := hfr ▸ (hzero x hx).1 h
        rw [hΩo.frontier_eq] at h'
        exact absurd hxΩ h'.2
      · exact absurd (subset_closure hxΩ) (h₁ (hsplit x hx _ (Or.inr one_pos) (by linarith)))
  refine ⟨U, fun x => c * (e.symm x).2, hUo, ht₀U, contDiffOn_const.mul hsmooth, ?_, ?_⟩
  · intro x hx
    rcases lt_trichotomy (c * (e.symm x).2) 0 with h | h | h
    · have hout' := hout (hsplit x hx (-c) (by rcases hc with rfl | rfl <;> norm_num) (by linarith))
      exact ⟨⟨fun h' => absurd h' h.not_gt, fun h' => absurd (subset_closure h') hout'⟩,
        ⟨fun _ => hout', fun _ => h⟩, ⟨fun h' => absurd h' h.ne,
          fun h' => absurd (frontier_subset_closure (hfr ▸ h')) hout'⟩⟩
    · have hz : (e.symm x).2 = 0 := by rcases hc with rfl | rfl <;> simpa using h
      have hx' : x ∈ frontier Ω := hfr ▸ (hzero x hx).1 hz
      have hx'' := hx'
      rw [hΩo.frontier_eq] at hx''
      exact ⟨⟨fun h' => absurd h h'.ne', fun h' => absurd h' hx''.2⟩,
        ⟨fun h' => absurd h h'.ne, fun h' => absurd (frontier_subset_closure hx') h'⟩,
        ⟨fun _ => (hzero x hx).1 hz, fun _ => h⟩⟩
    · have hin' := hin (hsplit x hx c (by rcases hc with rfl | rfl <;> norm_num) h)
      exact ⟨⟨fun _ => hin', fun _ => h⟩,
        ⟨fun h' => absurd h' h.not_gt, fun h' => absurd (subset_closure hin') h'⟩,
        ⟨fun h' => absurd h' h.ne', fun h' => by
          have h'' : x ∈ frontier Ω := hfr ▸ h'
          rw [hΩo.frontier_eq] at h''
          exact absurd hin' h''.2⟩⟩
  · intro t ht h0
    have hsd : DifferentiableAt ℝ (fun x => (e.symm x).2) (γ t) :=
      (hsmooth.contDiffAt (hUo.mem_nhds ht)).differentiableAt (by simp)
    set f' := fderiv ℝ (fun x => (e.symm x).2) (γ t) with hf'
    have h0' : f' (rightOf (deriv γ t)) = 0 := by
      rw [fderiv_const_mul hsd] at h0
      simpa [show c ≠ 0 by rcases hc with rfl | rfl <;> norm_num] using h0
    -- the derivative kills the velocity as well, but not `R`
    have hv : f' (deriv γ t) = 0 := by
      have hcomp := hsd.hasFDerivAt.comp_hasDerivAt t
        (hγ.smooth.differentiable (by simp) t).hasDerivAt
      have hev : ((fun x => (e.symm x).2) ∘ γ) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [hγ.smooth.continuous.continuousAt.preimage_mem_nhds (hUo.mem_nhds ht)]
          with s hs using (hzero _ hs).2 (mem_range_self s)
      exact hcomp.unique (hev.hasDerivAt_iff.2 (hasDerivAt_const t 0))
    have hR0 : f' R = 1 := by
      obtain ⟨w, hw, hwt⟩ : γ t ∈ Φ '' B := hUimg ▸ ht
      have hcomp : HasFDerivAt ((fun x => (e.symm x).2) ∘ Φ) (f'.comp (A w)) w :=
        HasFDerivAt.comp (g := fun x => (e.symm x).2) (g' := f') w
          (hwt.symm ▸ hsd.hasFDerivAt) (hd w)
      have hev : ((fun x => (e.symm x).2) ∘ Φ) =ᶠ[𝓝 w] Prod.snd := by
        filter_upwards [isOpen_ball.mem_nhds hw] with u hu
        simp only [comp_apply, hsymm u hu]
      have h1 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1))
        (hcomp.unique (hasFDerivAt_snd.congr_of_eventuallyEq hev))
      simpa [A] using h1
    have hdet : Link.planeCross (deriv γ t) (rightOf (deriv γ t)) ≠ 0 :=
      (planeCross_rightOf_neg (hγ.deriv_ne_zero t)).ne
    obtain ⟨w, hw⟩ :=
      (LinearEquiv.ofInjectiveEndo
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv γ t)).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
          (ContinuousLinearMap.toSpanSingleton ℝ (rightOf (deriv γ t))).comp
            (ContinuousLinearMap.snd ℝ ℝ ℝ)).toLinearMap
        (injective_normalDeriv hdet)).surjective R
    rw [← hw] at hR0
    simp [hv, h0'] at hR0

include hγ in
/-- Every simple loop has a level function. -/
theorem exists_isJordanLevel : ∃ g σ, IsJordanLevel γ g σ := by
  classical
  obtain ⟨Ω, F, hΩo, hne, hb, hpc, hcc, hfr, hF, hFi, hS, -, hcl⟩ := hγ.exists_domain
  choose U β hUo hmem hβ hside hreg using hγ.exists_localSide hΩo hfr hF hFi hS hcl
  have hC : IsCompact (range γ) := by
    rw [← hγ.periodic.image_Icc one_pos 0]
    exact isCompact_Icc.image hγ.smooth.continuous
  obtain ⟨ι, hι⟩ := hC.elim_finite_subcover (fun t => U t) hUo
    (by rintro _ ⟨t, rfl⟩; exact mem_iUnion.2 ⟨t, hmem t⟩)
  -- shrink each member to a weight with closed support inside it
  obtain ⟨v, hvc, hvo, hvsub⟩ := exists_subset_iUnion_closure_subset hC.isClosed
    (fun t : ι => hUo t.1) (fun x _ => Set.toFinite _)
    (fun x hx => by
      obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 (hι hx)
      exact mem_iUnion.2 ⟨⟨t, ht⟩, hxt⟩)
  choose η hηs hηd hηr using fun t : ι => (hvo t).exists_contDiff_support_eq (n := ⊤)
  have hη0 : ∀ t x, 0 ≤ η t x := fun t x => (hηr t (mem_range_self x)).1
  have hηU : ∀ t, tsupport (η t) ⊆ U t.1 := fun t => by
    rw [tsupport, hηs]; exact hvsub t
  obtain ⟨ψ, hψs, hψd, hψr⟩ := hΩo.exists_contDiff_support_eq (n := ⊤)
  obtain ⟨χ, hχs, hχd, hχr⟩ :=
    (isClosed_closure (s := Ω)).isOpen_compl.exists_contDiff_support_eq (n := ⊤)
  have hψ0 : ∀ x, 0 ≤ ψ x := fun x => (hψr (mem_range_self x)).1
  have hχ0 : ∀ x, 0 ≤ χ x := fun x => (hχr (mem_range_self x)).1
  have hψz : ∀ x, x ∉ Ω → ψ x = 0 := fun x hx => notMem_support.1 (hψs ▸ hx)
  have hχz : ∀ x, x ∈ closure Ω → χ x = 0 := fun x hx =>
    notMem_support.1 (hχs ▸ not_not.2 hx)
  let term : ι → ℝ × ℝ → ℝ := fun t x => if x ∈ U t.1 then η t x * β t.1 x else 0
  have hterm : ∀ t, ContDiff ℝ ∞ (term t) := fun t =>
    contDiff_weighted (hUo t.1) (hηd t) (hβ t.1) (hηU t)
  set g : ℝ × ℝ → ℝ := fun x => (∑ t, term t x) + (ψ x - χ x) with hg
  have hgd : ContDiff ℝ ∞ g :=
    (ContDiff.sum fun t _ => hterm t).add ((hψd : ContDiff ℝ ∞ ψ).sub hχd)
  have hpos : ∀ x ∈ Ω, 0 < g x := fun x hx => by
    have h1 : 0 < ψ x := (hψ0 x).lt_of_ne' (mem_support.1 (hψs ▸ hx))
    have h2 : 0 ≤ ∑ t, term t x := Finset.sum_nonneg fun t _ => by
      simp only [term]; split_ifs with h
      exacts [mul_nonneg (hη0 t x) ((hside t.1 x h).1.2 hx).le, le_rfl]
    simp only [hg, hχz x (subset_closure hx)]; linarith
  have hneg : ∀ x ∉ closure Ω, g x < 0 := fun x hx => by
    have h1 : 0 < χ x := (hχ0 x).lt_of_ne' (mem_support.1 (hχs ▸ hx))
    have h2 : ∑ t, term t x ≤ 0 := Finset.sum_nonpos fun t _ => by
      simp only [term]; split_ifs with h
      exacts [mul_nonpos_of_nonneg_of_nonpos (hη0 t x) ((hside t.1 x h).2.1.2 hx).le, le_rfl]
    simp only [hg, hψz x fun h => hx (subset_closure h)]; linarith
  have honC : ∀ x ∈ range γ, g x = 0 := fun x hx => by
    have hx' : x ∈ frontier Ω := hfr ▸ hx
    rw [hΩo.frontier_eq] at hx'
    simp only [hg, hψz x hx'.2, hχz x hx'.1, sub_self, add_zero]
    refine Finset.sum_eq_zero fun t _ => ?_
    simp only [term]; split_ifs with h
    exacts [by rw [(hside t.1 x h).2.2.2 hx, mul_zero], rfl]
  have htri : ∀ x, x ∈ Ω ∨ x ∉ closure Ω ∨ x ∈ range γ := fun x => by
    rw [← hfr, hΩo.frontier_eq, Set.mem_sdiff]; tauto
  have hsetpos : {x | 0 < g x} = Ω := by
    ext x
    refine ⟨fun h => ?_, hpos x⟩
    rcases htri x with h' | h' | h'
    exacts [h', absurd (hneg x h') h.le.not_gt, absurd (honC x h') h.ne']
  have hsetnn : {x | 0 ≤ g x} = closure Ω := by
    ext x
    refine ⟨fun h => not_not.1 fun h' => (hneg x h').not_ge h, fun h => ?_⟩
    rcases htri x with h' | h' | h'
    exacts [(hpos x h').le, absurd h h', (honC x h').ge]
  -- the derivative to the right at a point of the curve
  have hderiv : ∀ t, fderiv ℝ g (γ t) (rightOf (deriv γ t)) =
      ∑ i : ι, η i (γ t) * fderiv ℝ (β i.1) (γ t) (rightOf (deriv γ t)) := by
    intro t
    have hx' : γ t ∈ frontier Ω := hfr ▸ mem_range_self t
    rw [hΩo.frontier_eq] at hx'
    have hdψ : HasFDerivAt ψ (0 : ℝ × ℝ →L[ℝ] ℝ) (γ t) := by
      have := IsLocalMin.fderiv_eq_zero (f := ψ) (a := γ t)
        (Eventually.of_forall fun y => (hψz _ hx'.2).symm ▸ hψ0 y)
      exact this ▸ ((hψd : ContDiff ℝ ∞ ψ).differentiable (by simp) _).hasFDerivAt
    have hdχ : HasFDerivAt χ (0 : ℝ × ℝ →L[ℝ] ℝ) (γ t) := by
      have := IsLocalMin.fderiv_eq_zero (f := χ) (a := γ t)
        (Eventually.of_forall fun y => (hχz _ hx'.1).symm ▸ hχ0 y)
      exact this ▸ ((hχd : ContDiff ℝ ∞ χ).differentiable (by simp) _).hasFDerivAt
    have hdt : ∀ i : ι, HasFDerivAt (term i) (η i (γ t) • fderiv ℝ (β i.1) (γ t)) (γ t) := by
      intro i
      by_cases hi : γ t ∈ U i.1
      · have h1 := ((hηd i).differentiable (by simp) (γ t)).hasFDerivAt.mul
          (((hβ i.1).contDiffAt ((hUo i.1).mem_nhds hi)).differentiableAt (by simp)).hasFDerivAt
        rw [(hside i.1 _ hi).2.2.2 (mem_range_self t), zero_smul, add_zero] at h1
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [(hUo i.1).mem_nhds hi] with y hy using if_pos hy
      · rw [image_eq_zero_of_notMem_tsupport fun h => hi (hηU i h), zero_smul]
        refine (hasFDerivAt_const (0 : ℝ) (γ t)).congr_of_eventuallyEq ?_
        filter_upwards [(isClosed_tsupport (η i)).isOpen_compl.mem_nhds fun h => hi (hηU i h)]
          with y hy
        simp [term, image_eq_zero_of_notMem_tsupport hy]
    have := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => hdt i).add (hdψ.sub hdχ)
    rw [show g = _ from hg, HasFDerivAt.fderiv (f := fun x => (∑ i, term i x) + (ψ x - χ x)) this]
    simp
  -- all summands at one point have the same sign
  have hray : ∀ (i : ι) t, γ t ∈ U i.1 → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (γ t + ε • rightOf (deriv γ t) ∈ Ω ↔
        0 < fderiv ℝ (β i.1) (γ t) (rightOf (deriv γ t))) := by
    intro i t hi
    set w := rightOf (deriv γ t)
    have hd := ((((hβ i.1).contDiffAt ((hUo i.1).mem_nhds hi)).differentiableAt
      (by simp)).hasFDerivAt.hasLineDerivAt w).tendsto_slope_zero_right
    simp only [(hside i.1 _ hi).2.2.2 (mem_range_self t), sub_zero] at hd
    have hU' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), γ t + ε • w ∈ U i.1 := by
      refine nhdsWithin_le_nhds ?_
      exact ContinuousAt.preimage_mem_nhds (by fun_prop)
        ((hUo i.1).mem_nhds (by simpa using hi))
    rcases lt_trichotomy (fderiv ℝ (β i.1) (γ t) w) 0 with h | h | h
    · filter_upwards [hU', hd.eventually (eventually_lt_nhds h), self_mem_nhdsWithin]
        with ε hεU hε (hε0 : 0 < ε)
      rw [smul_eq_mul] at hε
      refine iff_of_false (fun hΩ => ?_) h.not_gt
      have := (hside i.1 _ hεU).1.2 hΩ
      exact hε.not_gt (mul_pos (inv_pos.2 hε0) this)
    · exact absurd h (hreg i.1 t hi)
    · filter_upwards [hU', hd.eventually (eventually_gt_nhds h), self_mem_nhdsWithin]
        with ε hεU hε (hε0 : 0 < ε)
      rw [smul_eq_mul] at hε
      exact iff_of_true ((hside i.1 _ hεU).1.1 (pos_of_mul_pos_right hε (inv_pos.2 hε0).le)) h
  have hnz : ∀ t, fderiv ℝ g (γ t) (rightOf (deriv γ t)) ≠ 0 := by
    intro t
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hvc (mem_range_self t))
    have hiU : γ t ∈ U i.1 := hvsub i (subset_closure hi)
    have hη : 0 < η i (γ t) := (hη0 i _).lt_of_ne' (mem_support.1 (hηs i ▸ hi))
    rw [hderiv]
    set d := fun j : ι => fderiv ℝ (β j.1) (γ t) (rightOf (deriv γ t))
    have hsame : ∀ j : ι, η j (γ t) ≠ 0 → (0 < d j ↔ 0 < d i) := fun j hj => by
      have hjU : γ t ∈ U j.1 := hηU j (subset_tsupport _ hj)
      obtain ⟨ε, h1, h2⟩ := ((hray j t hjU).and (hray i t hiU)).exists
      exact h1.symm.trans h2
    rcases (hreg i.1 t hiU).lt_or_gt with h | h
    · refine (Finset.sum_neg' (fun j _ => ?_) ⟨i, Finset.mem_univ _,
        mul_neg_of_pos_of_neg hη h⟩).ne
      by_cases hj : η j (γ t) = 0
      · simp [hj]
      · exact mul_nonpos_of_nonneg_of_nonpos (hη0 j _)
          (not_lt.1 fun hd => h.not_gt ((hsame j hj).1 hd))
    · refine (Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ _, mul_pos hη h⟩).ne'
      by_cases hj : η j (γ t) = 0
      · simp [hj]
      · exact mul_nonneg (hη0 j _) ((hsame j hj).2 h).le
  have hcont : Continuous fun t => fderiv ℝ g (γ t) (rightOf (deriv γ t)) := by
    have h1 := (hgd.continuous_fderiv (by simp)).comp hγ.smooth.continuous
    have h2 := hγ.smooth.continuous_deriv (by simp)
    exact h1.clm_apply (by unfold rightOf; fun_prop)
  obtain ⟨σ, hσ, hσd⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ t, 0 < σ * fderiv ℝ g (γ t) (rightOf (deriv γ t)) := by
    rcases (hnz 0).lt_or_gt with h | h
    · refine ⟨-1, Or.inr rfl, fun t => ?_⟩
      rw [neg_one_mul, Left.neg_pos_iff]
      by_contra! h'
      obtain ⟨s, hs⟩ := intermediate_value_univ 0 t hcont ⟨h.le, h'⟩
      exact hnz s hs
    · refine ⟨1, Or.inl rfl, fun t => ?_⟩
      rw [one_mul]
      by_contra! h'
      obtain ⟨s, hs⟩ := intermediate_value_univ t 0 hcont ⟨h', h.le⟩
      exact hnz s hs
  refine ⟨g, σ, hgd, hσ, fun x => ⟨fun h => ?_, honC x⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hσd⟩
  · rcases htri x with h' | h' | h'
    exacts [absurd h (hpos x h').ne', absurd h (hneg x h').ne, h']
  · rwa [hsetpos]
  · rwa [hsetpos]
  · rwa [hsetpos]
  · convert hcc using 1
    ext x
    simp [← hsetpos]
  · rw [hsetpos, hfr]
  · rw [hsetpos, hsetnn]
  · rw [hsetnn, ← hcl]
    have : CompactSpace (closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall 0 1).contractibleSpace (nonempty_closedBall.2 zero_le_one)
    let ψ := (hF.domRestrict.isClosedEmbedding
      fun a b h => Subtype.ext (hFi a.2 b.2 h)).isEmbedding.toHomeomorph
    rw [show F '' closedBall 0 1 = range ((closedBall (0 : ℂ) 1).domRestrict F) from
      (range_domRestrict F _).symm]
    exact ψ.symm.contractibleSpace

end IsSmoothJordanCurve

namespace IsJordanLevel

variable {γ γ' : ℝ → ℝ × ℝ} {g g' : ℝ × ℝ → ℝ} {σ σ' : ℝ}

/-- A curve that misses a Jordan curve lies inside it or outside. -/
lemma pos_or_neg_on (h : IsJordanLevel γ g σ) (hγ' : IsSmoothJordanCurve γ')
    (hdisj : Disjoint (range γ) (range γ')) :
    (∀ t, 0 < g (γ' t)) ∨ ∀ t, g (γ' t) < 0 := by
  have hne : ∀ t, g (γ' t) ≠ 0 := fun t h0 =>
    disjoint_left.1 hdisj ((h.eq_zero_iff _).1 h0) (mem_range_self t)
  have hc : Continuous fun t => g (γ' t) := h.smooth.continuous.comp hγ'.smooth.continuous
  rcases (hne 0).lt_or_gt with h0 | h0
  · refine Or.inr fun t => not_le.1 fun ht => ?_
    obtain ⟨s, hs⟩ := intermediate_value_univ 0 t hc ⟨h0.le, ht⟩
    exact hne s hs
  · refine Or.inl fun t => not_le.1 fun ht => ?_
    obtain ⟨s, hs⟩ := intermediate_value_univ t 0 hc ⟨ht, h0.le⟩
    exact hne s hs

/-- If one curve lies inside another, so does its closed domain. -/
lemma pos_of_nonneg (h : IsJordanLevel γ g σ) (h' : IsJordanLevel γ' g' σ')
    (hin : ∀ t, 0 < g (γ' t)) {x : ℝ × ℝ} (hx : 0 ≤ g' x) : 0 < g x := by
  by_contra! hle
  have hb' : IsBounded {y | 0 ≤ g' y} := h'.closure_pos ▸ h'.isBounded_pos.closure
  obtain ⟨y, hy⟩ : ({y | g y ≤ 0} \ {y | 0 ≤ g' y}).Nonempty := by
    rw [sdiff_nonempty]
    intro hsub
    refine NormedSpace.unbounded_univ ℝ (ℝ × ℝ) ((h.isBounded_pos.union hb').subset ?_)
    intro y _
    by_cases hy : 0 < g y
    exacts [Or.inl hy, Or.inr (hsub (show g y ≤ 0 from not_lt.1 hy))]
  have hsub := h.isPreconnected_nonpos.subset_right_of_subset_union
    (u := {y | 0 < g' y}) (v := {y | g' y < 0})
    (isOpen_lt continuous_const h'.smooth.continuous)
    (isOpen_lt h'.smooth.continuous continuous_const)
    (disjoint_left.2 fun y hy hy' => lt_asymm (show 0 < g' y from hy) hy') (fun y hy => ?_)
    ⟨y, hy.1, show g' y < 0 from not_le.1 hy.2⟩
  · exact (show g' x < 0 from hsub hle).not_ge hx
  · rcases lt_trichotomy (g' y) 0 with h₁ | h₁ | h₁
    · exact Or.inr h₁
    · obtain ⟨t, rfl⟩ := (h'.eq_zero_iff y).1 h₁
      exact absurd (show g (γ' t) ≤ 0 from hy) (hin t).not_ge
    · exact Or.inl h₁

/-- Curves of which neither lies inside the other bound disjoint closed domains. -/
lemma neg_of_nonneg (h : IsJordanLevel γ g σ) (h' : IsJordanLevel γ' g' σ')
    (hout : ∀ t, g (γ' t) < 0) (hout' : ∀ t, g' (γ t) < 0) {x : ℝ × ℝ} (hx : 0 ≤ g' x) :
    g x < 0 := by
  obtain ⟨t₀, -⟩ : ∃ t : ℝ, True := ⟨0, trivial⟩
  have hcl' : x ∈ closure {y | 0 < g' y} := by rw [h'.closure_pos]; exact hx
  have hpos' : ∀ y, 0 < g' y → g y < 0 := by
    refine h'.isPreconnected_pos.subset_right_of_subset_union
      (u := {y | 0 < g y}) (v := {y | g y < 0})
      (isOpen_lt continuous_const h.smooth.continuous)
      (isOpen_lt h.smooth.continuous continuous_const)
      (disjoint_left.2 fun y hy hy' => lt_asymm (show 0 < g y from hy) hy') (fun y hy => ?_) ?_
    · rcases lt_trichotomy (g y) 0 with h₁ | h₁ | h₁
      · exact Or.inr h₁
      · obtain ⟨t, rfl⟩ := (h.eq_zero_iff y).1 h₁
        exact absurd (show 0 < g' (γ t) from hy) (hout' t).not_gt
      · exact Or.inl h₁
    · have hmem : γ' t₀ ∈ closure {y | 0 < g' y} := by
        rw [h'.closure_pos]; exact ((h'.eq_zero_iff _).2 (mem_range_self t₀)).ge
      obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 hmem {y | g y < 0}
        (isOpen_lt h.smooth.continuous continuous_const) (hout t₀)
      exact ⟨z, hz', hz⟩
  have hle : g x ≤ 0 := closure_minimal (fun y hy => (hpos' y hy).le)
    (isClosed_le h.smooth.continuous continuous_const) hcl'
  refine hle.lt_of_ne fun h0 => ?_
  obtain ⟨t, rfl⟩ := (h.eq_zero_iff x).1 h0
  exact (hout' t).not_ge hx

end IsJordanLevel

end Canon
