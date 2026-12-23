/-
Morse functions in normal form at the linear zeros of a pseudo-gradient.
-/
import Canon.Bridge.Proofs.Export.Manifold.MorseSplitting
import Canon.Export.Manifold.PseudoGradient
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Steps
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Endpoint

/-!
# Functions in normal form at linear zeros

The proof uses pseudo-gradients which are linear in a chart at each critical point, but the function
need not be in normal form there.  Another Morse function with the same critical points is: the sum
of the normal forms near the zeros and of a large multiple of steps across levels of the first
function.

## Main results

* `Links5.Cerf.exists_isGradientLike`: the other Morse function.
* `Links5.Cerf.isPseudoGradient_of_isGradientLike`: twice the field is a pseudo-gradient in normal
  form of it.
-/

open Set Filter Function Canon HandleCalculus
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5.Cerf

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] {f : M → ℝ}
  {X : M → EuclideanSpace ℝ (Fin n)} {φ : ℝ → M → M}

omit [T2Space M] [CompactSpace M] in
/-- The rate of a sum along a field. -/
theorem differential_add_mul_sum (hφ : IsFlowOf φ X) {ι : Type*} {f₀ : M → ℝ} {s : ι → M → ℝ}
    (hf₀ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f₀) (hs : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (s i)) (T : Finset ι)
    (A : ℝ) (x : M) :
    differential (𝓡 n) 𝓘(ℝ, ℝ) (fun y => f₀ y + A * ∑ i ∈ T, s i y) x (X x) =
      differential (𝓡 n) 𝓘(ℝ, ℝ) f₀ x (X x) +
        A * ∑ i ∈ T, differential (𝓡 n) 𝓘(ℝ, ℝ) (s i) x (X x) := by
  refine hφ.differential_eq_of_hasDerivAt
    (hf₀.add (contMDiff_const.mul (contMDiff_finsetSum fun i _ => hs i))) ?_
  have h1 := hφ.hasDerivAt_comp (hf₀.mdifferentiable (by simp)) x 0
  have h2 := HasDerivAt.fun_sum (u := T) fun i _ =>
    hφ.hasDerivAt_comp ((hs i).mdifferentiable (by simp)) x 0
  simpa [hφ.map_zero] using h1.fun_add (h2.const_mul A)

/-- Steps across the levels of the function: they never fall along the field, are constant near its
zeros and rise on a given compact set without zeros. -/
theorem exists_steps (hf : IsMorseFunction (𝓡 n) f) (hX : IsPseudoGradient f X) (hφ : IsFlowOf φ X)
    {K : Set M} (hK : IsCompact K) (hK0 : ∀ x ∈ K, X x ≠ 0) :
    ∃ (T : Finset K) (s : K → M → ℝ),
      (∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (s i)) ∧
      (∀ i x, 0 ≤ differential (𝓡 n) 𝓘(ℝ, ℝ) (s i) x (X x)) ∧
      (∀ i p, X p = 0 → s i =ᶠ[𝓝 p] fun _ => s i p) ∧
      ∀ x ∈ K, 0 < ∑ i ∈ T, differential (𝓡 n) 𝓘(ℝ, ℝ) (s i) x (X x) := by
  have hfin := hf.finite_setOf_isCriticalPoint.image f
  have hstep : ∀ x : K, ∃ s : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ s ∧
      (∀ y, 0 ≤ differential (𝓡 n) 𝓘(ℝ, ℝ) s y (X y)) ∧
      (∀ p, X p = 0 → s =ᶠ[𝓝 p] fun _ => s p) ∧
      0 < differential (𝓡 n) 𝓘(ℝ, ℝ) s x (X x) := fun x => by
    have hlt : f x < f (φ 1 x) := by
      have := (hX.isLyapunovFlow hf hφ).strictMono x (hK0 x x.2) one_pos
      simpa [hφ.map_zero] using this
    obtain ⟨c, hc, hcr⟩ := (Ioo_infinite hlt).exists_notMem_finite hfin
    have hcont : Continuous fun t => f (φ t x) :=
      hf.1.continuous.comp (hφ.continuous.comp (continuous_id.prodMk continuous_const))
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn
      (show c ∈ Icc (f (φ 0 x)) (f (φ 1 x)) by rw [hφ.map_zero]; exact ⟨hc.1.le, hc.2.le⟩)
    have hcut : IsFlowCut X fun y => f y - c := by
      refine ⟨hf.1.sub contMDiff_const, fun y hy => ?_⟩
      rw [hφ.differential_eq_of_hasDerivAt (hf.1.sub contMDiff_const)
        ((hφ.hasDerivAt_comp (hf.1.mdifferentiable (by simp)) y 0).sub_const c), hφ.map_zero]
      exact hX.pos y fun hy' => hcr ⟨y, hy', sub_eq_zero.1 hy⟩
    obtain ⟨s, hs, hs0, hsz, hsp⟩ := exists_cutStep hX.contMDiff_field hφ hcut t
    exact ⟨s, hs, hs0, hsz, hsp x (sub_eq_zero.2 ht)⟩
  choose s hs hs0 hsz hsp using hstep
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover
    (fun x : K => {y | 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) (s x) y (X y)})
    (fun x => isOpen_lt continuous_const (continuous_differential_apply hX.contMDiff_field (hs x)))
    fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hsp ⟨y, hy⟩⟩
  refine ⟨T, s, hs, hs0, hsz, fun y hy => ?_⟩
  obtain ⟨x, hx⟩ := mem_iUnion.1 (hT hy)
  obtain ⟨hxT, hxy⟩ := mem_iUnion.1 hx
  exact Finset.sum_pos' (fun z _ => hs0 z y) ⟨x, hxT, hxy⟩

/-- A pseudo-gradient whose zeros are linear is gradient-like for some Morse function with the same
critical points. -/
theorem exists_isGradientLike (hf : IsMorseFunction (𝓡 n) f) (hX : IsPseudoGradient f X)
    (hlin : ∀ p, X p = 0 → ∃ i, IsLinearZero X p i) :
    ∃ g : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g ∧ IsGradientLike g X ∧
      ∀ p, IsCriticalPoint (𝓡 n) g p ↔ X p = 0 := by
  classical
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hX.contMDiff_field
  have hcrit : ∀ p, X p = 0 → IsCriticalPoint (𝓡 n) f p := fun p hp => by
    by_contra h
    have := hX.pos p h
    rw [hp, map_zero] at this
    exact lt_irrefl _ this
  have hfin : {p | X p = 0}.Finite := hf.finite_setOf_isCriticalPoint.subset hcrit
  -- the sum of the normal forms
  have hbump : ∀ p : {p | X p = 0}, ∃ (i : ℕ)
      (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (w : M → ℝ) (U : Set M),
        IsLinearChart X p.1 i e ∧ ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w ∧ IsOpen U ∧
          p.1 ∈ U ∧ U ⊆ e.source ∧ (∀ x ∈ U, w x = morseForm i (e x)) ∧
          ∀ q : {p | X p = 0}, q ≠ p → w =ᶠ[𝓝 q.1] 0 := fun p => by
    obtain ⟨i, hi⟩ := hlin p.1 p.2
    obtain ⟨e, he⟩ := hi.exists_chart
    obtain ⟨w, U, h1, h2, h3, h4, h5, h6⟩ := he.exists_formBump
      (hfin.sdiff (t := {p.1})).isClosed (fun h => h.2 rfl)
    exact ⟨i, e, w, U, he, h1, h2, h3, h4, h5,
      fun q hq => h6 q.1 ⟨q.2, fun h => hq (Subtype.ext h)⟩⟩
  choose i e w U he hw hU hpU hUs hwU hw0 using hbump
  have := hfin.fintype
  set f₀ : M → ℝ := fun x => ∑ p, w p x
  have hnear : ∀ p : {p | X p = 0}, f₀ =ᶠ[𝓝 p.1] fun x => morseForm (i p) (e p x) := fun p => by
    filter_upwards [(hU p).mem_nhds (hpU p),
      eventually_all.2 fun q : {p | X p = 0} => show ∀ᶠ x in 𝓝 p.1, q ≠ p → w q x = 0 from by
        by_cases hq : q = p
        · exact Eventually.of_forall fun _ h => absurd hq h
        · exact (hw0 q p (Ne.symm hq)).mono fun x hx _ => hx] with x hx hx0
    simp only [f₀]
    rw [Finset.sum_eq_single p (fun q _ hq => hx0 q hq) (by simp), hwU p x hx]
  have hf₀ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f₀ := contMDiff_finsetSum fun p _ => hw p
  set D : M → ℝ := fun x => differential (𝓡 n) 𝓘(ℝ, ℝ) f₀ x (X x) with hD
  have hDc : Continuous D := continuous_differential_apply hX.contMDiff_field hf₀
  have hD0 : ∀ p, X p = 0 → ∀ᶠ x in 𝓝[≠] p, 0 < D x := fun p hp => by
    set q : {p | X p = 0} := ⟨p, hp⟩
    refine eventually_nhdsWithin_iff.2 ?_
    filter_upwards [(hnear q).eventuallyEq_nhds, (e q).open_source.mem_nhds (he q).mem_source]
      with x hx hxs hne
    show 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) f₀ x (X x)
    rw [differential, hx.mfderiv_eq, ← differential, (he q).differential_morseForm hxs]
    have h0 : e q x ≠ 0 := fun h0 => hne
      ((e q).injOn hxs (he q).mem_source (h0.trans (he q).map_center.symm))
    obtain ⟨m, hm⟩ : ∃ m, e q x m ≠ 0 := by
      by_contra! hall
      exact h0 (PiLp.ext hall)
    have := Finset.single_le_sum (f := fun m => e q x m ^ 2) (fun m _ => sq_nonneg _)
      (Finset.mem_univ m)
    have := pow_two_pos_of_ne_zero hm
    linarith
  -- the points at which the sum must be raised form a compact set
  set K : Set M := {x | X x ≠ 0 ∧ D x ≤ 0} with hKdef
  have hK : IsCompact K := by
    refine IsClosed.isCompact (isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_))
    rcases eq_or_ne (X x) 0 with h0 | h0
    · filter_upwards [eventually_nhdsWithin_iff.1 (hD0 x h0)] with y hy
      rintro ⟨hy0, hy1⟩
      exact (hy fun hyx => hy0 (hyx ▸ h0)).not_ge hy1
    · have hpos : 0 < D x := not_le.1 fun hle => hx ⟨h0, hle⟩
      filter_upwards [continuousAt_const.eventually_lt hDc.continuousAt hpos] with y hy
      exact fun hyK => hy.not_ge hyK.2
  obtain ⟨T, s, hs, hs0, hsz, hsp⟩ := exists_steps hf hX hφ hK fun x hx => hx.1
  set R : M → ℝ := fun x => ∑ i ∈ T, differential (𝓡 n) 𝓘(ℝ, ℝ) (s i) x (X x)
  have hR : Continuous R := continuous_finsetSum _ fun i _ =>
    continuous_differential_apply hX.contMDiff_field (hs i)
  -- a multiple of the steps outweighs the fall of the sum
  obtain ⟨A, hA, hAK⟩ : ∃ A : ℝ, 0 ≤ A ∧ ∀ y ∈ K, 0 < D y + A * R y := by
    rcases eq_empty_or_nonempty K with hK0 | hne
    · exact ⟨0, le_rfl, fun y hy => by simp [hK0] at hy⟩
    obtain ⟨y₀, hy₀, hmin⟩ := hK.exists_isMinOn hne hDc.continuousOn
    obtain ⟨y₁, hy₁, hmin'⟩ := hK.exists_isMinOn hne hR.continuousOn
    have hm : 0 < R y₁ := hsp y₁ hy₁
    have hd : 0 ≤ (1 - D y₀) / R y₁ := div_nonneg (sub_nonneg.2 (hy₀.2.trans zero_le_one)) hm.le
    refine ⟨(1 - D y₀) / R y₁, hd, fun y hy => ?_⟩
    have h0 : D y₀ ≤ D y := isMinOn_iff.1 hmin y hy
    have h2 := mul_le_mul_of_nonneg_left (isMinOn_iff.1 hmin' y hy) hd
    rw [div_mul_cancel₀ _ hm.ne'] at h2
    linarith
  set g : M → ℝ := fun y => f₀ y + A * ∑ i ∈ T, s i y with hg
  have hgs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g :=
    hf₀.add (contMDiff_const.mul (contMDiff_finsetSum fun i _ => hs i))
  have hpos : ∀ y, X y ≠ 0 → 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) g y (X y) := fun y hy => by
    rw [differential_add_mul_sum hφ hf₀ hs]
    by_cases hyK : D y ≤ 0
    · exact hAK y ⟨hy, hyK⟩
    · exact add_pos_of_pos_of_nonneg (not_le.1 hyK)
        (mul_nonneg hA (Finset.sum_nonneg fun i _ => hs0 i y))
  have hchart : ∀ p : {p | X p = 0}, ∃ O : Set M, IsOpen O ∧ p.1 ∈ O ∧
      ∀ x ∈ O, g x = morseForm (i p) (e p x) + A * ∑ i ∈ T, s i p := fun p => by
    obtain ⟨O, hO, hOo, hpO⟩ := eventually_nhds_iff.1 ((hnear p).and
      ((T.eventually_all).2 fun x _ => hsz x p.1 p.2))
    refine ⟨O, hOo, hpO, fun x hx => ?_⟩
    simp only [hg]
    rw [(hO x hx).1, Finset.sum_congr rfl (hO x hx).2]
  have hform0 : ∀ p : {p | X p = 0}, morseForm (i p) (e p p.1) = 0 := fun p => by
    rw [(he p).map_center]
    simp [morseForm]
  have hmorse : ∀ p : {p | X p = 0}, ∃ χ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)),
      IsMorseChart g p.1 (i p) χ ∧ ∀ x ∈ χ.source, ∀ l,
        differential (𝓡 n) (𝓡 n) χ x (X x) l = morseSign (i p) l * χ x l := fun p => by
    obtain ⟨O, hOo, hpO, hO⟩ := hchart p
    refine ⟨(e p).restr O, ⟨restr_mem_maximalAtlas _ (he p).mem_atlas hOo, ?_,
      (he p).map_center, fun x hx => ?_⟩, fun x hx l => ?_⟩
    · rw [OpenPartialHomeomorph.restr_source, hOo.interior_eq]
      exact ⟨(he p).mem_source, hpO⟩
    · rw [OpenPartialHomeomorph.restr_source, hOo.interior_eq] at hx
      rw [hO x hx.2, hO p hpO, hform0, zero_add, add_comm]
      rfl
    · rw [OpenPartialHomeomorph.restr_source, hOo.interior_eq] at hx
      exact (he p).differential_apply x hx.1 l
  have hcz : ∀ p, IsCriticalPoint (𝓡 n) g p ↔ X p = 0 := fun p => by
    refine ⟨fun hy => ?_, fun hp => ?_⟩
    · by_contra h0
      refine (hpos p h0).ne' ?_
      show mfderiv (𝓡 n) 𝓘(ℝ, ℝ) g p (X p) = 0
      rw [hy.2]
      rfl
    · obtain ⟨χ, hχ, -⟩ := hmorse ⟨p, hp⟩
      exact (hχ.isNondegenerateCriticalPoint
        (hgs.of_le (WithTop.coe_le_coe.2 le_top)).contMDiffAt).2.2.1
  exact ⟨g, hgs, ⟨hX.contMDiff_field, fun x hx => hpos x fun h => hx ((hcz x).2 h),
    fun p hp => ⟨i ⟨p, (hcz p).1 hp⟩, hmorse ⟨p, (hcz p).1 hp⟩⟩⟩, hcz⟩

omit [T2Space M] [CompactSpace M] in
/-- Twice a gradient-like field is a pseudo-gradient in normal form. -/
theorem isPseudoGradient_of_isGradientLike {g : M → ℝ} (hg : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g)
    (h : IsGradientLike g X) :
    Export.Manifold.IsPseudoGradient n g fun x => (2 : ℝ) • (X x : TangentSpace (𝓡 n) x) := by
  obtain ⟨hX, hpos, hform⟩ := h
  refine ⟨⟨hg, fun p hp => ?_⟩, hX.const_smul_section, fun x hx => ?_, fun p hp => ?_⟩
  · obtain ⟨i, χ, hχ, -⟩ := hform p hp
    obtain ⟨hi, -, hc, hd⟩ :=
      hχ.isNondegenerateCriticalPoint (hg.of_le (WithTop.coe_le_coe.2 le_top)).contMDiffAt
    refine ⟨hi, hc, fun u hu => ?_⟩
    by_contra! H
    exact hu (hd u fun v => by rw [← Export.Manifold3.chartHessianB_eq_chartHessian, H])
  · show 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) g x ((2 : ℝ) • X x)
    rw [map_smul]
    exact mul_pos two_pos (hpos x hx)
  · obtain ⟨i, χ, ⟨hχ, hpχ, h0, hf⟩, hl⟩ := hform p hp
    refine ⟨χ, hχ, fun l => morseSign i l, hpχ, h0, fun l => (morseSign_eq_or i l).symm,
      fun x hx => ⟨hf x hx, ?_⟩⟩
    show differential (𝓡 n) (𝓡 n) χ x ((2 : ℝ) • X x) = _
    ext l
    rw [map_smul, PiLp.smul_apply, hl x hx l, smul_eq_mul, ← mul_assoc]

end Links5.Cerf
