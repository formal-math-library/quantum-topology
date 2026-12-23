/-
One band over a curve, with any increasing height across it.
-/
import Canon.Lemmas.Skein.VerticalArcParam
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Bands over a curve with increasing height

A band with two ends all of whose cross sections are vertical is given by a curve `γ` and a
height `ζ` with positive derivative across the band. It parametrises a tangle when the curve is
immersed and simple and the two end segments are disjoint.

## Main results

* `Skein.isTangleParam_curve_height`: such a band parametrises a boundary tangle;
* `Skein.IsTangleParam.curve_height`: the curve and the height of such a band of a tangle.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {X : Set S}
  {γ : ℝ → S} {ζ : ℝ × ℝ → ℝ}

/-- The height increases across a band when its derivative there is positive. -/
theorem strictMonoOn_height (hζ : ContDiffOn ℝ ∞ ζ bandRect)
    (hpos : ∀ p ∈ bandRect, 0 < fderivWithin ℝ ζ bandRect p (0, 1)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : StrictMonoOn (fun s => ζ (t, s)) (Icc (-1) 1) := by
  have hd : ∀ s ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt (fun s => ζ (t, s))
      (fderivWithin ℝ ζ bandRect (t, s) (0, 1)) (Icc (-1) 1) s := fun s hs =>
    (hζ.differentiableOn (by simp) (t, s) ⟨ht, hs⟩).hasFDerivWithinAt.comp_hasDerivWithinAt s
      ((hasDerivWithinAt_const s _ t).prodMk (hasDerivWithinAt_id s _)) fun y hy => ⟨ht, hy⟩
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun s hs => (hd s hs).continuousWithinAt) fun s hs => ?_
  rw [interior_Icc] at hs
  rw [((hd s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).deriv]
  exact hpos _ ⟨ht, Ioo_subset_Icc_self hs⟩

/-- The two conditions of `Skein.injective_prod_comp_fst` are necessary. -/
theorem ne_zero_of_injective_prod_comp_fst {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] (L : ℝ →L[ℝ] V) (D : ℝ × ℝ →L[ℝ] ℝ)
    (hi : Function.Injective ((L.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod D)) :
    L ≠ 0 ∧ D (0, 1) ≠ 0 := by
  have hD : D (0, 1) ≠ 0 := fun h => one_ne_zero (α := ℝ) (congrArg Prod.snd
    (hi (a₁ := (0, 1)) (a₂ := 0) (by simp [h])))
  refine ⟨?_, hD⟩
  rintro rfl
  have h0 : D ((1, 0) + (-D (1, 0) / D (0, 1)) • (0, 1)) = 0 := by
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hD, add_neg_cancel]
  have := congrArg Prod.fst
    (hi (a₁ := (1, 0) + (-D (1, 0) / D (0, 1)) • ((0 : ℝ), (1 : ℝ))) (a₂ := 0) (by simpa using h0))
  simp at this

/-- A band over an immersed simple curve whose height increases across it, with disjoint end
segments, parametrises a boundary tangle. -/
theorem isTangleParam_curve_height (c : Fin 0 → ℝ × ℝ → S × ℝ)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc 0 1))
    (hγ' : ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 1) t ≠ 0)
    (hζ : ContDiffOn ℝ ∞ ζ bandRect)
    (hpos : ∀ p ∈ bandRect, 0 < fderivWithin ℝ ζ bandRect p (0, 1))
    (hinj : InjOn γ (Ioo 0 1))
    (hbd : ∀ t ∈ Icc (0 : ℝ) 1, (γ t ∈ I.boundary S ↔ t = 0 ∨ t = 1))
    (hX : γ 0 ∈ X ∧ γ 1 ∈ X)
    (hend : connectedComponentIn X (γ 0) = connectedComponentIn X (γ 1) →
      ∀ s ∈ Icc (-1 : ℝ) 1, ∀ s' ∈ Icc (-1 : ℝ) 1, ζ (0, s) ≠ ζ (1, s')) :
    IsTangleParam I X c (fun _ : Fin 1 => fun p => (γ p.1, ζ p)) := by
  have hbd' : ∀ p ∈ bandRect,
      ((γ p.1, ζ p) ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔ p.1 = 0 ∨ p.1 = 1) := fun p hp => by
    rw [ModelWithCorners.boundary_of_boundaryless_right]
    exact ⟨fun h => (hbd p.1 hp.1).1 h.1, fun h => ⟨(hbd p.1 hp.1).2 h, mem_univ _⟩⟩
  have hfib : ∀ p ∈ bandRect, ∀ q ∈ bandRect, p.1 = q.1 → ζ p = ζ q → p = q :=
    fun p hp q hq h e => Prod.ext h
      ((strictMonoOn_height hζ hpos hp.1).injOn hp.2 hq.2
        (show ζ (p.1, p.2) = ζ (p.1, q.2) by rw [Prod.mk.eta, e, h]))
  have hends : ∀ p ∈ bandRect, ∀ q ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → q.1 = 0 ∨ q.1 = 1 →
      connectedComponentIn X (γ p.1) = connectedComponentIn X (γ q.1) → ζ p = ζ q → p = q := by
    intro p hp q hq hp' hq' hc e
    refine hfib p hp q hq ?_ e
    rcases hp' with a | a <;> rcases hq' with b | b <;> rw [a, b] at hc ⊢
    · refine absurd e ?_
      rw [← Prod.mk.eta (p := p), ← Prod.mk.eta (p := q), a, b]
      exact hend hc _ hp.2 _ hq.2
    · refine absurd e.symm ?_
      rw [← Prod.mk.eta (p := p), ← Prod.mk.eta (p := q), a, b]
      exact hend hc.symm _ hq.2 _ hp.2
  refine ⟨⟨isBandFamily_fin_zero _ c, fun _ => contMDiffOn_curve_height bandRect_subset_fst hγ hζ,
    fun _ p hp => ?_, fun j j' p hp q hq h => ⟨Subsingleton.elim _ _, ?_⟩, fun _ => hbd', ?_⟩,
    fun _ t ht s _ => ⟨?_, rfl⟩, fun _ t ht => ?_, ?_⟩
  · have h : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun q : ℝ × ℝ => (γ q.1, ζ q))
        bandRect p _ := hasMFDerivWithinAt_curve_height (I := I) bandRect_subset_fst
      ((hγ.mdifferentiableOn (by simp) p.1 hp.1).hasMFDerivWithinAt)
      ((hζ.differentiableOn (by simp) p hp).hasFDerivWithinAt)
    rw [h.mfderivWithin (uniqueMDiffOn_bandRect p hp)]
    exact injective_prod_comp_fst _ _ (hγ' p.1 hp.1) (hpos p hp).ne'
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    by_cases hp' : p.1 = 0 ∨ p.1 = 1
    · exact hends p hp q hq hp' ((hbd q.1 hq.1).1 (h1 ▸ (hbd p.1 hp.1).2 hp'))
        (by rw [h1]) h2
    · have hq' : ¬(q.1 = 0 ∨ q.1 = 1) := fun hq' =>
        hp' ((hbd p.1 hp.1).1 (h1.symm ▸ (hbd q.1 hq.1).2 hq'))
      push Not at hp' hq'
      exact hfib p hp q hq (hinj ⟨hp.1.1.lt_of_ne hp'.1.symm, hp.1.2.lt_of_ne hp'.2⟩
        ⟨hq.1.1.lt_of_ne hq'.1.symm, hq.1.2.lt_of_ne hq'.2⟩ h1) h2
  · simp [bandSet_fin_zero]
  · rcases ht with rfl | rfl
    exacts [hX.1, hX.2]
  · exact strictMonoOn_height hζ hpos (by rcases ht with rfl | rfl <;> simp)
  · intro x hx y hy hxb hyb hc e
    rw [bandSystemSet_fin_zero_one] at hx hy
    obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨q, hq, rfl⟩ := hy
    rw [hends p hp q hq ((hbd' p hp).1 hxb) ((hbd' q hq).1 hyb) hc e]

/-- A band of a tangle with vertical cross sections stands over an immersed curve, with a height
that increases across it and two disjoint end segments. -/
theorem IsTangleParam.curve_height {a : ℝ × ℝ → S × ℝ} {c : Fin 0 → ℝ × ℝ → S × ℝ}
    (h : IsTangleParam I X c fun _ : Fin 1 => a)
    (hv : ∀ p ∈ bandRect, (a p).1 = (a (p.1, 0)).1) :
    ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (fun t => (a (t, 0)).1) (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) I (fun t => (a (t, 0)).1) (Icc 0 1) t ≠ 0) ∧
      ContDiffOn ℝ ∞ (fun p => (a p).2) bandRect ∧
      (∀ p ∈ bandRect, 0 < fderivWithin ℝ (fun p => (a p).2) bandRect p (0, 1)) ∧
      (connectedComponentIn X (a (0, 0)).1 = connectedComponentIn X (a (1, 0)).1 →
        ∀ s ∈ Icc (-1 : ℝ) 1, ∀ s' ∈ Icc (-1 : ℝ) 1, (a (0, s)).2 ≠ (a (1, s')).2) := by
  obtain ⟨⟨-, hsm, himm, hinj, hbd, -⟩, hends, hup, hsep⟩ := h
  set γ : ℝ → S := fun t => (a (t, 0)).1
  set ζ : ℝ × ℝ → ℝ := fun p => (a p).2
  have hι : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun s : ℝ => (s, (0 : ℝ)) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc 0 1) :=
    contMDiff_fst.comp_contMDiffOn ((hsm 0).comp hι.contMDiffOn fun t ht => ⟨ht, by simp⟩)
  have hζ : ContDiffOn ℝ ∞ ζ bandRect :=
    contMDiffOn_iff_contDiffOn.1 (contMDiff_snd.comp_contMDiffOn (hsm 0))
  have hkey : ∀ p ∈ bandRect, mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 1) p.1 ≠ 0 ∧
      fderivWithin ℝ ζ bandRect p (0, 1) ≠ 0 := by
    intro p hp
    have hd : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun q : ℝ × ℝ => (γ q.1, ζ q))
        bandRect p _ := hasMFDerivWithinAt_curve_height (I := I) bandRect_subset_fst
      ((hγ.mdifferentiableOn (by simp) p.1 hp.1).hasMFDerivWithinAt)
      ((hζ.differentiableOn (by simp) p hp).hasFDerivWithinAt)
    have hi := himm 0 p hp
    rw [mfderivWithin_congr_of_mem (f := fun q : ℝ × ℝ => (γ q.1, ζ q))
      (fun q hq => Prod.ext (hv q hq) rfl) hp, hd.mfderivWithin (uniqueMDiffOn_bandRect p hp)] at hi
    exact ne_zero_of_injective_prod_comp_fst _ _ hi
  refine ⟨hγ, fun t ht => (hkey (t, 0) ⟨ht, by simp⟩).1, hζ, fun p hp => ?_,
    fun hc s hs s' hs' e => ?_⟩
  · -- the derivative has one sign, and is not negative at an end
    have hD : ContinuousOn (fun q => fderivWithin ℝ ζ bandRect q (0, 1)) bandRect :=
      (hζ.continuousOn_fderivWithin
        ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num)))
        (by simp)).clm_apply continuousOn_const
    have h00 : ((0 : ℝ), (0 : ℝ)) ∈ bandRect := by simp [bandRect]
    have hnn : 0 ≤ fderivWithin ℝ ζ bandRect (0, 0) (0, 1) := by
      have hd : HasDerivWithinAt (fun s => ζ (0, s))
          (fderivWithin ℝ ζ bandRect (0, 0) (0, 1)) (Icc (-1) 1) 0 :=
        (hζ.differentiableOn (by simp) _ h00).hasFDerivWithinAt.comp_hasDerivWithinAt 0
          ((hasDerivWithinAt_const (0 : ℝ) _ (0 : ℝ)).prodMk (hasDerivWithinAt_id 0 _))
          fun y hy => ⟨by simp, hy⟩
      rw [← hd.derivWithin (uniqueDiffOn_Icc (by norm_num) 0 (by simp))]
      exact ((hup 0 0 (by simp)).monotoneOn).derivWithin_nonneg
    by_contra hle
    obtain ⟨q, hq, hq0⟩ := ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)).isPreconnected
      |>.intermediate_value (show p ∈ bandRect from hp) h00 hD ⟨le_of_not_gt hle, hnn⟩
    exact (hkey q hq).2 hq0
  · have hb : ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → a p ∈ bandSystemSet c (fun _ : Fin 1 => a) ∧
        a p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := fun p hp h =>
      ⟨by rw [bandSystemSet_fin_zero_one]; exact mem_image_of_mem a hp, (hbd 0 p hp).2 h⟩
    have hp : ((0 : ℝ), s) ∈ bandRect := ⟨by simp, hs⟩
    have hq : ((1 : ℝ), s') ∈ bandRect := ⟨by simp, hs'⟩
    have heq := hsep _ (hb _ hp (.inl rfl)).1 _ (hb _ hq (.inr rfl)).1 (hb _ hp (.inl rfl)).2
      (hb _ hq (.inr rfl)).2
      (by rw [hv _ hp, hv _ hq]; exact hc) e
    exact zero_ne_one (congrArg Prod.fst (hinj 0 0 _ hp _ hq heq).2)

end Skein
