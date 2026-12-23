/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerPosition.CurledGerm
import Canon.Lemmas.Skein.Wall.CurlShadow

/-!
# Curls keep the shadows generic

A germ which has the shadows of a generic one off finitely many windows, and the shadow of a
curl alone over the rectangle in each of them, has generic shadows: the new double points are
those of the curls.  Its ends are those of the old germ.

## Main results

* `Skein.KRel.IsTangleGerm.shadowDeriv_eq_of_sameParam`: velocities repeat along closed cores.
* `Skein.KRel.IsTurnWindows.isGenericShadows_curled`: genericity.
* `Skein.KRel.IsTransverseEnds.of_core_eq`: ends which are not moved stay transverse.
-/

open scoped Manifold ContDiff Topology
open Set Function Real Manifold

noncomputable section

namespace Skein.KRel

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {n m : ℕ} {X : Set S} {c c' : Fin n → ℝ × ℝ → S × ℝ} {a a' : Fin m → ℝ × ℝ → S × ℝ}

/-- The velocity of a shadow at two names of one point of the tangle. -/
theorem IsTangleGerm.shadowDeriv_eq_of_sameParam (hg : IsTangleGerm (𝓡∂ 2) X c a)
    {k k' : Fin n ⊕ Fin m} {s s' : ℝ} (h : SameParam k k' s s') :
    shadowDeriv c a k s = shadowDeriv c a k' s' := by
  obtain ⟨rfl, rfl | ⟨hk, z, rfl⟩⟩ := h
  · rfl
  · obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 hk
    rw [shadowDeriv_eq_mfderiv (mem_univ s), shadowDeriv_eq_mfderiv (mem_univ (s + (z : ℝ)))]
    have hd : HasFDerivAt (fun r : ℝ => r + z) (ContinuousLinearMap.id ℝ ℝ) s :=
      (hasFDerivAt_id s).add_const (z : ℝ)
    have h1 := ((hg.contMDiffAt_coreShadow (k := Sum.inl i) (s := s + z) (mem_univ _)
      ).mdifferentiableAt (by simp)).hasMFDerivAt.comp s hd.hasMFDerivAt
    have e : coreShadow c a (Sum.inl i) ∘ (fun r : ℝ => r + z) = coreShadow c a (Sum.inl i) :=
      funext fun r => hg.coreShadow_add_int rfl z r
    rw [e] at h1
    rw [h1.mfderiv]
    rfl

/-- Germs with one shadow near a parameter have one velocity there. -/
theorem shadowDeriv_congr {k : Fin n ⊕ Fin m} {s : ℝ} (hs : s ∈ coreDom (n := n) (m := m) k)
    (h : ∀ᶠ r in 𝓝[coreDom (n := n) (m := m) k] s, coreShadow c' a' k r = coreShadow c a k r) :
    shadowDeriv c' a' k s = shadowDeriv c a k s := by
  rw [shadowDeriv, shadowDeriv,
    Filter.EventuallyEq.mfderivWithin_eq h (h.self_of_nhdsWithin hs)]
  rfl

/-- Ends which are not moved stay transverse. -/
theorem IsTransverseEnds.of_core_eq (ht : IsTransverseEnds a) {w : ℝ} (hw : 0 < w)
    (h : ∀ j b, ∀ τ ∈ Icc (0 : ℝ) w, (a' j (fromEnd b τ, 0)).1 = (a j (fromEnd b τ, 0)).1) :
    IsTransverseEnds a' := by
  have h0 : ∀ j b, endShadow a' j b 0 = endShadow a j b 0 := fun j b =>
    h j b 0 ⟨le_rfl, hw.le⟩
  have hev : ∀ j b, endVelocity a' j b = endVelocity a j b := fun j b => by
    have he : endShadow a' j b =ᶠ[𝓝[Icc (0 : ℝ) 1] 0] endShadow a j b := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hw)] with τ hτ hτw
      exact h j b τ ⟨hτ.1, le_of_lt hτw⟩
    rw [endVelocity, endVelocity, he.mfderivWithin_eq (h0 j b)]
    rfl
  refine ⟨fun j b => ?_, fun j j' b b' hp hne r hr => ?_⟩
  · rw [hev]
    exact ht.transverse j b
  · rw [hev, hev]
    rw [h0, h0] at hp
    exact ht.rays j j' b b' hp hne r hr

variable [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}

/-- Planar point of the curl of the sense `ν`. -/
def curledPoint (ν x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[curlFst x, ν * curlSnd x]

/-- The curl stays in the rectangle. -/
theorem curledPoint_mem_rect {ν x : ℝ} (hν : |ν| = 1) (hx : x ∈ Icc (-3 : ℝ) 3) :
    |curledPoint ν x 0| ≤ 3 ∧ |curledPoint ν x 1| ≤ 2 := by
  have h3 : |x| ≤ 3 := abs_le.2 hx
  constructor
  · show |curlFst x| ≤ 3
    by_cases h : |x| ≤ 2
    · linarith [abs_curlFst_le h]
    · rw [curlFst_of_le_abs (by linarith)]
      exact h3
  · show |ν * curlSnd x| ≤ 2
    rw [abs_mul, hν, one_mul]
    linarith [abs_curlSnd_le x]

/-- The velocity of the planar curl. -/
theorem hasDerivAt_curledPoint (ν x : ℝ) :
    HasDerivAt (curledPoint ν) (!₂[deriv curlFst x, ν * deriv curlSnd x]) x := by
  have h0 := (contDiff_curlFst.differentiable (by simp) x).hasDerivAt
  have h1 := (contDiff_curlSnd.differentiable (by simp) x).hasDerivAt
  have h : HasFDerivAt (fun r => planePoint (curlFst r, ν * curlSnd r)) _ x :=
    planePoint.hasFDerivAt.comp x (h0.hasFDerivAt.prodMk (h1.const_mul ν).hasFDerivAt)
  have h' := h.hasDerivAt
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul, planePoint_apply] at h'
  exact h'

variable {N : Fin n ⊕ Fin m → ℤ} {σ ℓ : TurnIndex N → ℝ}
  {e : TurnIndex N → OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : TurnIndex N → EuclideanSpace ℝ (Fin 3) → S × ℝ} {ν : TurnIndex N → ℝ}
  {h : TurnIndex N → ℝ → ℝ}

/-- **Curls keep the shadows generic.** -/
theorem IsTurnWindows.isGenericShadows_curled
    (hW : IsTurnWindows o c a (fun i : TurnIndex N => i.1) σ ℓ e ψ)
    (hgen : IsGenericShadows c a) (hν : ∀ i, |ν i| = 1) (hg' : IsTangleGerm (𝓡∂ 2) X c' a')
    (hform : ∀ i : TurnIndex N,
      IsWindowForm c' a' i.1 (σ i) (ℓ i) (ψ i) (curlForm (ν i) (h i)))
    (hal : ∀ i : TurnIndex N, IsAloneOver c' a' (e i) i.1 (σ i) (ℓ i))
    (hcore : ∀ k, ∀ t ∈ coreDom (n := n) (m := m) k,
      (∀ i : TurnIndex N, ¬∃ s' ∈ Icc (σ i - 2 * ℓ i) (σ i + 2 * ℓ i), SameParam k i.1 t s') →
      core c' a' k t = core c a k t) :
    IsGenericShadows c' a' := by
  have hℓ : ∀ i, 0 < ℓ i := fun i => (hW.window i).len_pos
  have hshad : ∀ (i : TurnIndex N), ∀ x ∈ Icc (-3 : ℝ) 3,
      coreShadow c' a' i.1 (σ i + ℓ i * x) = (e i).symm (curledPoint (ν i) x) := fun i x hx => by
    obtain ⟨τ, hτ, hf⟩ := hform i
    rw [coreShadow, core_eq_sumElim, hf x hx 0 (by simpa using hτ.le),
      (hW.window i).wallChart.apply_eq]
    simp [curlForm, curledPoint]
  set D : TurnIndex N → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun i q =>
    mfderiv (𝓡 2) (𝓡∂ 2) (e i).symm q with hD
  have hDinj : ∀ i q, Injective (D i q) := fun i q =>
    injective_mfderiv_of_preservesAt ((hW.window i).wallChart.preserves_symm q)
  have hderiv : ∀ (i : TurnIndex N), ∀ x ∈ Ioo (-3 : ℝ) 3,
      shadowDeriv c' a' i.1 (σ i + ℓ i * x) =
        (ℓ i)⁻¹ • D i (curledPoint (ν i) x) !₂[deriv curlFst x, ν i * deriv curlSnd x] :=
      fun i x hx => by
    have hin : σ i + ℓ i * x ∈ innerDom (n := n) (m := m) i.1 :=
      ((hW.window i).mem_interior ⟨by linarith [hx.1], by linarith [hx.2]⟩).1
    have hev : coreShadow c' a' i.1 =ᶠ[𝓝 (σ i + ℓ i * x)]
        (e i).symm ∘ fun r => curledPoint (ν i) ((r - σ i) / ℓ i) := by
      have hc : Continuous fun r : ℝ => (r - σ i) / ℓ i := by fun_prop
      filter_upwards [hc.continuousAt.preimage_mem_nhds (Icc_mem_nhds
        (show (-3 : ℝ) < (σ i + ℓ i * x - σ i) / ℓ i by simpa [(hℓ i).ne'] using hx.1)
        (show (σ i + ℓ i * x - σ i) / ℓ i < 3 by simpa [(hℓ i).ne'] using hx.2))] with r hr
      have e1 := hshad i _ hr
      rwa [mul_div_cancel₀ _ (hℓ i).ne', add_sub_cancel] at e1
    have hd : HasDerivAt (fun r => curledPoint (ν i) ((r - σ i) / ℓ i))
        ((ℓ i)⁻¹ • (!₂[deriv curlFst x, ν i * deriv curlSnd x] : EuclideanSpace ℝ (Fin 2)))
        (σ i + ℓ i * x) := by
      have h1 : HasDerivAt (fun r : ℝ => (r - σ i) / ℓ i) (ℓ i)⁻¹ (σ i + ℓ i * x) := by
        simpa using ((hasDerivAt_id' (σ i + ℓ i * x)).sub_const (σ i)).div_const (ℓ i)
      have h2 := hasDerivAt_curledPoint (ν i) x
      exact HasDerivAt.scomp_of_eq (σ i + ℓ i * x) h2 h1 (by simp [(hℓ i).ne'])
    rw [shadowDeriv_eq_mfderiv hin, hev.mfderiv_eq, mfderiv_comp (σ i + ℓ i * x)
      ((hW.window i).wallChart.contMDiff_symm.mdifferentiable (by simp) _)
      hd.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv]
    have key : ∀ q, q = curledPoint (ν i) x → ∀ v : EuclideanSpace ℝ (Fin 2),
        D i q ((ℓ i)⁻¹ • v) = (ℓ i)⁻¹ • D i (curledPoint (ν i) x) v := by
      rintro _ rfl v
      exact map_smul _ _ _
    refine Eq.trans ?_ (key (curledPoint (ν i) ((σ i + ℓ i * x - σ i) / ℓ i))
      (by simp [(hℓ i).ne']) _)
    exact congrArg (D i _) (one_smul ℝ _)
  -- the classification of the parameters
  have hclass : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      (∃ i : TurnIndex N, ∃ x ∈ Ioo (-3 : ℝ) 3, SameParam k i.1 s (σ i + ℓ i * x)) ∨
      (coreShadow c' a' k s = coreShadow c a k s ∧
        shadowDeriv c' a' k s = shadowDeriv c a k s) := by
    intro k s hs
    refine (exists_mem_window_or_eventually_off (k := fun i : TurnIndex N => i.1) (s := σ) hℓ k
      s).imp_right fun hev => ⟨congrArg Prod.fst (hcore k s hs hev.self_of_nhds),
        shadowDeriv_congr hs ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev] with r hr hn
    exact congrArg Prod.fst (hcore k r hr hn)
  -- a point over a curl is a point of it
  have hover : ∀ (i : TurnIndex N), ∀ x ∈ Icc (-3 : ℝ) 3, ∀ k',
      ∀ t ∈ coreDom (n := n) (m := m) k',
      coreShadow c' a' k' t = coreShadow c' a' i.1 (σ i + ℓ i * x) →
        ∃ y ∈ Icc (-3 : ℝ) 3, SameParam k' i.1 t (σ i + ℓ i * y) ∧
          (x = y ∨ (x ^ 2 = 3 / 16 ∧ y = -x)) := by
    intro i x hx k' t ht he
    obtain ⟨y, hy, hsame⟩ := hal i k' t ht (by
      rw [he, hshad i x hx]
      exact ⟨_, curledPoint_mem_rect (hν i) hx, rfl⟩)
    refine ⟨y, hy, hsame, ?_⟩
    rw [coreShadow, hsame.core_eq hg', ← coreShadow, hshad i y hy, hshad i x hx] at he
    have h2 := (hW.window i).wallChart.injective_symm he
    refine eq_or_of_curlFst_eq_of_curlSnd_eq ?_ ?_
    · simpa [curledPoint] using (congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 0) h2).symm
    · have h3 : ν i ≠ 0 := fun h0 => by simpa [h0] using hν i
      simpa [curledPoint, h3] using (congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 1) h2).symm
  -- two parameters over a point of a curl
  have hcross : ∀ k k', ∀ s s', (∃ i : TurnIndex N, ∃ x ∈ Ioo (-3 : ℝ) 3,
      SameParam k i.1 s (σ i + ℓ i * x)) → s' ∈ coreDom (n := n) (m := m) k' →
      coreShadow c' a' k s = coreShadow c' a' k' s' → ¬SameParam k k' s s' →
      ∃ i : TurnIndex N, ∃ x : ℝ, x ^ 2 = 3 / 16 ∧
        SameParam k i.1 s (σ i + ℓ i * x) ∧ SameParam k' i.1 s' (σ i + ℓ i * -x) := by
    rintro k k' s s' ⟨i, x, hx, hsx⟩ hs' he hne
    obtain ⟨y, hy, hsy, rfl | ⟨hsq, rfl⟩⟩ := hover i x (Ioo_subset_Icc_self hx) k' s' hs' (by
      rw [← he, coreShadow, hsx.core_eq hg', ← coreShadow])
    · exact absurd (hsx.trans hsy.symm) hne
    · exact ⟨i, x, hsq, hsx, hsy⟩
  have htrans : ∀ k k', ∀ s s', (∃ i : TurnIndex N, ∃ x ∈ Ioo (-3 : ℝ) 3,
      SameParam k i.1 s (σ i + ℓ i * x)) → s' ∈ coreDom (n := n) (m := m) k' →
      coreShadow c' a' k s = coreShadow c' a' k' s' → ¬SameParam k k' s s' →
      LinearIndependent ℝ ![shadowDeriv c' a' k s, shadowDeriv c' a' k' s'] := by
    intro k k' s s' hA hs' he hne
    obtain ⟨i, x, hsq, hsx, hsy⟩ := hcross k k' s s' hA hs' he hne
    have hx1 : |x| < 3 := by nlinarith [sq_abs x, abs_nonneg x]
    have hxI : x ∈ Ioo (-3 : ℝ) 3 := abs_lt.1 hx1
    have hxI' : -x ∈ Ioo (-3 : ℝ) 3 := abs_lt.1 (by rwa [abs_neg])
    have hsq' : (-x) ^ 2 = 3 / 16 := by rw [neg_sq, hsq]
    have hp : curledPoint (ν i) (-x) = curledPoint (ν i) x := by
      refine (hW.window i).wallChart.injective_symm ?_
      rw [← hshad i x (Ioo_subset_Icc_self hxI), ← hshad i (-x) (Ioo_subset_Icc_self hxI'),
        coreShadow, coreShadow, ← hsx.core_eq hg', ← hsy.core_eq hg']
      exact he.symm
    rw [hg'.shadowDeriv_eq_of_sameParam hsx, hg'.shadowDeriv_eq_of_sameParam hsy,
      hderiv i x hxI, hderiv i (-x) hxI']
    rw [hp]
    refine LinearIndependent.pair_iff.2 fun p q hpq => ?_
    rw [← map_smul, ← map_smul, ← map_smul, ← map_smul, ← map_add] at hpq
    have h2 := (injective_iff_map_eq_zero _).1 (hDinj i _) _ hpq
    have h3 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) h2
    have h4 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 1) h2
    simp [deriv_curlFst_of_sq_eq hsq, deriv_curlFst_of_sq_eq hsq'] at h3 h4
    have hν0 : ν i ≠ 0 := fun h0 => by simpa [h0] using hν i
    have h5 : (p + q) * ((ℓ i)⁻¹ * (1 / 2)) = 0 := by linear_combination h3
    have h5' : p + q = 0 := (mul_eq_zero.1 h5).resolve_right (by
      have := hℓ i
      positivity)
    have h6 : (p - q) * ((ℓ i)⁻¹ * ν i) = 0 := by
      rcases lt_or_gt_of_ne (show x ≠ 0 from fun h0 => by norm_num [h0] at hsq) with hneg | hpos
      · rw [deriv_curlSnd_of_sq_eq_of_neg hsq hneg,
          deriv_curlSnd_of_sq_eq_of_pos hsq' (by linarith)] at h4
        linear_combination -h4
      · rw [deriv_curlSnd_of_sq_eq_of_pos hsq hpos,
          deriv_curlSnd_of_sq_eq_of_neg hsq' (by linarith)] at h4
        linear_combination h4
    have h6' : p - q = 0 := (mul_eq_zero.1 h6).resolve_right
      (mul_ne_zero (inv_ne_zero (hℓ i).ne') hν0)
    constructor <;> linarith
  refine ⟨fun k s hs => ?_, fun k k' s hs s' hs' he hne => ?_,
    fun k k' k'' s hs s' hs' s'' hs'' he he' => ?_⟩
  · rcases hclass k s hs with ⟨i, x, hx, hsx⟩ | ⟨-, hd⟩
    · rw [hg'.shadowDeriv_eq_of_sameParam hsx, hderiv i x hx]
      intro h0
      rw [smul_eq_zero, inv_eq_zero, or_iff_right (hℓ i).ne'] at h0
      have h2 := (injective_iff_map_eq_zero _).1 (hDinj i _) _ h0
      have h3 : deriv curlFst x = 0 := by
        simpa using congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) h2
      have hν0 : ν i ≠ 0 := fun h0 => by simpa [h0] using hν i
      have h4 : deriv curlSnd x = 0 := by
        simpa [hν0] using congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 1) h2
      rcases deriv_curlFst_ne_zero_or_deriv_curlSnd_ne_zero x with h | h
      · exact h h3
      · exact h h4
    · rw [hd]
      exact hgen.immersed k s hs
  · rcases hclass k s (innerDom_subset k hs) with hA | ⟨e1, d1⟩
    · exact htrans k k' s s' hA (innerDom_subset k' hs') he hne
    · rcases hclass k' s' (innerDom_subset k' hs') with hA | ⟨e2, d2⟩
      · exact LinearIndependent.pair_symm_iff.1
          (htrans k' k s' s hA (innerDom_subset k hs) he.symm fun h => hne h.symm)
      · rw [d1, d2]
        exact hgen.transverse k k' s hs s' hs' (e1.symm.trans (he.trans e2)) hne
  · -- no triple point
    have three : ∀ k k' k'' s s' s'', (∃ i : TurnIndex N, ∃ x ∈ Ioo (-3 : ℝ) 3,
        SameParam k i.1 s (σ i + ℓ i * x)) → s' ∈ coreDom (n := n) (m := m) k' →
        s'' ∈ coreDom (n := n) (m := m) k'' → coreShadow c' a' k s = coreShadow c' a' k' s' →
        coreShadow c' a' k s = coreShadow c' a' k'' s'' →
        SameParam k k' s s' ∨ SameParam k' k'' s' s'' ∨ SameParam k k'' s s'' := by
      rintro k k' k'' s s' s'' ⟨i, x, hx, hsx⟩ hs' hs'' e1 e2
      have hb : coreShadow c' a' k s = coreShadow c' a' i.1 (σ i + ℓ i * x) :=
        congrArg Prod.fst (hsx.core_eq hg')
      obtain ⟨y, -, hy, rfl | ⟨-, rfl⟩⟩ :=
        hover i x (Ioo_subset_Icc_self hx) k' s' hs' (e1.symm.trans hb)
      · exact Or.inl (hsx.trans hy.symm)
      · obtain ⟨z, -, hz, rfl | ⟨-, rfl⟩⟩ :=
          hover i x (Ioo_subset_Icc_self hx) k'' s'' hs'' (e2.symm.trans hb)
        · exact Or.inr (Or.inr (hsx.trans hz.symm))
        · exact Or.inr (Or.inl (hy.trans hz.symm))
    rcases hclass k s (innerDom_subset k hs) with hA | ⟨e1, -⟩
    · exact three k k' k'' s s' s'' hA (innerDom_subset k' hs') (innerDom_subset k'' hs'') he
        (he.trans he')
    · rcases hclass k' s' (innerDom_subset k' hs') with hA | ⟨e2, -⟩
      · rcases three k' k k'' s' s s'' hA (innerDom_subset k hs) (innerDom_subset k'' hs'')
          he.symm he' with h | h | h
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
      · rcases hclass k'' s'' (innerDom_subset k'' hs'') with hA | ⟨e3, -⟩
        · rcases three k'' k k' s'' s s' hA (innerDom_subset k hs) (innerDom_subset k' hs')
            (he.trans he').symm he'.symm with h | h | h
          · exact Or.inr (Or.inr h.symm)
          · exact Or.inl h
          · exact Or.inr (Or.inl h.symm)
        · exact hgen.noTriple k k' k'' s hs s' hs' s'' hs'' (e1.symm.trans (he.trans e2))
            (e2.symm.trans (he'.trans e3))

end Skein.KRel
