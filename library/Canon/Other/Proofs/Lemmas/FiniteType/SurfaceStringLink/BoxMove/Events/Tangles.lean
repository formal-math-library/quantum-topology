import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.BarPosition
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Tangles from families of curves

Curves that are vertical near their ends, immersed, inside the slab and without coincidences
among themselves and the fixed lines make a tangle, and a smooth family of such curves joins its
ends. Near a single transverse coincidence the nearby times have none.

## Main definitions

* `Canon.SlabTangle.IsVertical`, `Canon.SlabTangle.withLines`, `Canon.SlabTangle.IsTangleCurves`

## Main results

* `Canon.SlabTangle.joined_of_curves`, `Canon.SlabTangle.eventually_isTangleCurves`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace Canon.SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {n h : ℕ}

/-- Curves vertical over their points up to `δ` from both ends. -/
def IsVertical (δ : ℝ) (f : Fin n → ℝ → V) : Prop :=
  ∀ i t, t < δ ∨ 1 - δ < t → f i t = !₂[(i : ℝ) + 1, 0, t]

variable (h) in
/-- The curves together with the fixed lines. -/
def withLines (f : Fin n → ℝ → V) : Fin n ⊕ Fin h → ℝ → V :=
  Sum.elim f fun j z => !₂[((n + j : ℕ) : ℝ) + 1, 0, z]

theorem component_eq_withLines (γ : SlabTangle n h) : γ.component = withLines h γ.toFun := rfl

variable (h) in
/-- Curves, vertical near their ends, that make a tangle. -/
structure IsTangleCurves (f : Fin n → ℝ → V) : Prop where
  contDiff : ∀ i, ContDiff ℝ ∞ (f i)
  deriv_ne_zero : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (f i) t ≠ 0
  mem_slab : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, f i t 2 ∈ Ioo (0 : ℝ) 1
  injective : ∀ k l, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    withLines h f k s = withLines h f l t → k = l ∧ s = t

/-- The curves of a tangle make one. -/
theorem isTangleCurves (γ : SlabTangle n h) : IsTangleCurves h γ.toFun :=
  ⟨γ.smooth, γ.deriv_ne_zero, γ.mem_slab, fun _ _ _ hs _ ht e =>
    γ.component_injective hs ht (component_eq_withLines γ ▸ e)⟩

/-- Vertical curves meet the faces of the slab at their ends alone. -/
theorem IsVertical.mem_Icc {δ : ℝ} {f : Fin n → ℝ → V} (hv : IsVertical δ f) (hδ : 0 < δ)
    (hs : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, f i t 2 ∈ Ioo (0 : ℝ) 1) (i : Fin n) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : f i t 2 ∈ Icc (0 : ℝ) 1 := by
  rcases eq_or_lt_of_le ht.1 with rfl | h0
  · simp [hv i 0 (.inl hδ)]
  rcases eq_or_lt_of_le ht.2 with rfl | h1
  · simp [hv i 1 (.inr (by linarith))]
  exact Ioo_subset_Icc_self (hs i t ⟨h0, h1⟩)

/-- The tangle made by curves. -/
def ofCurves {f : Fin n → ℝ → V} {δ : ℝ} (hδ : 0 < δ) (hv : IsVertical δ f)
    (hf : IsTangleCurves h f) : SlabTangle n h where
  toFun := f
  smooth := hf.contDiff
  deriv_ne_zero := hf.deriv_ne_zero
  vertical := ⟨δ, hδ, hv⟩
  mem_slab := hf.mem_slab
  injective i j s hs t ht e :=
    let ⟨hk, hst⟩ := hf.injective (.inl i) (.inl j) s hs t ht e
    ⟨Sum.inl_injective hk, hst⟩
  avoids i t ht := by
    rintro ⟨j, hj0, hj1⟩
    have e : f i t = !₂[((n + j : ℕ) : ℝ) + 1, 0, f i t 2] := by
      ext l
      fin_cases l <;> simp [hj0, hj1]
    exact absurd (hf.injective (.inl i) (.inr j) t ht _ (hv.mem_Icc hδ hf.mem_slab i ht) e).1
      Sum.inl_ne_inr

@[simp] theorem ofCurves_toFun {f : Fin n → ℝ → V} {δ : ℝ} (hδ : 0 < δ) (hv : IsVertical δ f)
    (hf : IsTangleCurves h f) : (ofCurves hδ hv hf).toFun = f := rfl

/-- A smooth family of curves that make tangles joins its ends. -/
theorem joined_of_curves {Φ : ℝ → Fin n → ℝ → V} {δ : ℝ} (hδ : 0 < δ)
    (hΦ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Φ q.1 i q.2)
    (hv : ∀ u ∈ Icc (0 : ℝ) 1, IsVertical δ (Φ u))
    (hf : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleCurves h (Φ u)) {γ γ' : SlabTangle n h}
    (h0 : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, γ.toFun i t = Φ 0 i t)
    (h1 : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, γ'.toFun i t = Φ 1 i t) : Joined γ γ' := by
  have hm : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  refine ⟨fun u => ofCurves hδ (hv _ (hm u)) (hf _ (hm u)), fun i =>
    (hΦ i).comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd),
    ⟨δ, hδ, fun u i t ht => hv _ (hm u) i t ht⟩, fun i t ht => ⟨?_, ?_⟩⟩
  · simp [h0 i t ht]
  · simp [h1 i t ht]

/-- Curves in two parameters that at `η = 0` have one transverse coincidence and no other fault
make tangles for all small `η ≠ 0`. -/
theorem eventually_isTangleCurves {F : ℝ → ℝ → Fin n → ℝ → V}
    (hF : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => F q.1 q.2.1 i q.2.2) {δ : ℝ} (hδ : 0 < δ)
    (hv : ∀ θ η, IsVertical δ (F θ η)) {k l : Fin n ⊕ Fin h} {t₀ t₁ : ℝ}
    (himm : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (F θ 0 i) t ≠ 0)
    (hslab : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, F θ 0 i t 2 ∈ Ioo (0 : ℝ) 1)
    (honly : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ a b, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      withLines h (F θ 0) a s = withLines h (F θ 0) b t → (a = b ∧ s = t) ∨
        (a = k ∧ s = t₀ ∧ b = l ∧ t = t₁) ∨ (a = l ∧ s = t₁ ∧ b = k ∧ t = t₀))
    (hmeet : ∀ θ, withLines h (F θ 0) k t₀ = withLines h (F θ 0) l t₁)
    (htrans : ∀ θ ∈ Icc (0 : ℝ) 1, Injective (fderiv ℝ (fun q : ℝ × ℝ × ℝ =>
      withLines h (F θ q.1) k q.2.1 - withLines h (F θ q.1) l q.2.2) (0, t₀, t₁))) :
    ∀ᶠ η in 𝓝[≠] (0 : ℝ), ∀ θ ∈ Icc (0 : ℝ) 1, IsTangleCurves h (F θ η) := by
  set f : Fin n ⊕ Fin h → ℝ × ℝ × ℝ → V := fun a q => withLines h (F q.1 q.2.1) a q.2.2
  have hf : ∀ a, ContDiff ℝ ∞ (f a) := by
    rintro (i | j)
    · exact hF i
    · refine contDiff_euclidean.2 fun m => ?_
      fin_cases m <;> simp [f, withLines] <;> fun_prop
  have hd : ∀ a (q : ℝ × ℝ × ℝ),
      HasDerivAt (withLines h (F q.1 q.2.1) a) (fderiv ℝ (f a) q (0, 0, 1)) q.2.2 := fun a q => by
    refine (((hf a).differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.2.2
      (f := fun t : ℝ => ((q.1, q.2.1, t) : ℝ × ℝ × ℝ)) ?_)
    exact (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
  -- still immersed
  have h1 : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ i,
      deriv (F p.1 η i) p.2 ≠ 0 :=
    (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      (P := fun η p => ∀ i, deriv (F p.1 η i) p.2 ≠ 0) fun p hp => eventually_all.2 fun i => by
      have hc : Continuous fun z : ℝ × ℝ × ℝ => deriv (F z.2.1 z.1 i) z.2.2 := by
        have e : (fun z : ℝ × ℝ × ℝ => deriv (F z.2.1 z.1 i) z.2.2) =
            fun z => fderiv ℝ (f (.inl i)) (z.2.1, z.1, z.2.2) (0, 0, 1) :=
          funext fun z => (hd (.inl i) (z.2.1, z.1, z.2.2)).deriv
        rw [e]
        exact (((hf (.inl i)).continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply
          continuous_const
      exact hc.continuousAt.eventually_ne (himm p.1 hp.1 i p.2 hp.2)
  -- still inside the slab
  have h2 : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (δ / 2) (1 - δ / 2), ∀ i,
      F p.1 η i p.2 2 ∈ Ioo (0 : ℝ) 1 :=
    (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      (P := fun η p => ∀ i, F p.1 η i p.2 2 ∈ Ioo (0 : ℝ) 1) fun p hp => eventually_all.2
        fun i => by
      have hc : Continuous fun z : ℝ × ℝ × ℝ => F z.2.1 z.1 i z.2.2 2 :=
        (EuclideanSpace.proj (2 : Fin 3) (𝕜 := ℝ)).continuous.comp
          ((hF i).continuous.comp (continuous_snd.fst.prodMk
            (continuous_fst.prodMk continuous_snd.snd)))
      exact hc.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds
        (hslab p.1 hp.1 i p.2 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩))
  -- no coincidences
  have h3 : ∀ a b, ∀ᶠ η in 𝓝 (0 : ℝ), ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      η ≠ 0 → f a (p.1, η, p.2.1) = f b (p.1, η, p.2.2) → a = b ∧ p.2.1 = p.2.2 := fun a b =>
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).eventually_forall_of_forall_eventually
      (P := fun η (p : ℝ × ℝ × ℝ) => η ≠ 0 → f a (p.1, η, p.2.1) = f b (p.1, η, p.2.2) →
        a = b ∧ p.2.1 = p.2.2) fun ⟨θ, s, t⟩ ⟨hθ, hs, ht⟩ => by
      have hga : ∀ a, ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => f a (z.2.1, z.1, z.2.2.1) := fun a =>
        (hf a).comp (contDiff_snd.fst.prodMk (contDiff_fst.prodMk contDiff_snd.snd.fst))
      have hgb : ∀ a, ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => f a (z.2.1, z.1, z.2.2.2) := fun a =>
        (hf a).comp (contDiff_snd.fst.prodMk (contDiff_fst.prodMk contDiff_snd.snd.snd))
      by_cases he : f a (θ, 0, s) = f b (θ, 0, t)
      swap
      · filter_upwards [((hga a).continuous.sub (hgb b).continuous).continuousAt.eventually_ne
          (x := (0, θ, s, t)) (sub_ne_zero.2 he)] with z hz _ e
        exact absurd (sub_eq_zero.2 e) hz
      rcases honly θ hθ a b s hs t ht he with ⟨rfl, rfl⟩ | hd' | hd'
      · -- one point
        set H : ℝ × ℝ × ℝ → ℝ × ℝ × V := fun q => (q.1, q.2.1, f a q)
        have hH : ContDiff ℝ ∞ H := contDiff_fst.prodMk (contDiff_snd.fst.prodMk (hf a))
        have hinj : Injective (fderiv ℝ H (θ, 0, s)) := by
          have hH' : HasFDerivAt H _ (θ, 0, s) := hasFDerivAt_fst.prodMk
            (hasFDerivAt_snd.fst.prodMk ((hf a).differentiable (by simp) (θ, 0, s)).hasFDerivAt)
          refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
          rw [hH'.fderiv] at hv
          obtain ⟨e1, hv⟩ := Prod.mk_eq_zero.1 hv
          obtain ⟨e2, e3⟩ := Prod.mk_eq_zero.1 hv
          obtain ⟨v1, v2, v3⟩ := v
          replace e1 : v1 = 0 := e1
          replace e2 : v2 = 0 := e2
          subst e1 e2
          have e4 : v3 • fderiv ℝ (f a) (θ, 0, s) (0, 0, 1) = 0 := by
            rw [← map_smul]; simpa using e3
          have hne : fderiv ℝ (f a) (θ, 0, s) (0, 0, 1) ≠ 0 := by
            rw [← (hd a (θ, 0, s)).deriv]
            cases a with
            | inl i => exact himm θ hθ i s hs
            | inr j =>
              intro e'
              have h' := ((EuclideanSpace.proj 2 : V →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
                (hd (.inr j) (θ, 0, s)).differentiableAt.hasDerivAt).deriv
              rw [e'] at h'
              simp [withLines, Function.comp_def] at h'
          simpa using (smul_eq_zero.1 e4).resolve_right hne
        obtain ⟨U, hU, hUi⟩ := exists_nhds_injOn_of_fderiv_injective hH hinj
        have c1 : Continuous fun z : ℝ × ℝ × ℝ × ℝ => ((z.2.1, z.1, z.2.2.1) : ℝ × ℝ × ℝ) := by
          fun_prop
        have c2 : Continuous fun z : ℝ × ℝ × ℝ × ℝ => ((z.2.1, z.1, z.2.2.2) : ℝ × ℝ × ℝ) := by
          fun_prop
        filter_upwards [(c1.tendsto (0, θ, s, s)).eventually
            (show ∀ᶠ x in 𝓝 (θ, 0, s), x ∈ U from hU),
          (c2.tendsto (0, θ, s, s)).eventually (show ∀ᶠ x in 𝓝 (θ, 0, s), x ∈ U from hU)]
          with z hz hz' _ e
        exact ⟨rfl, congrArg (fun q : ℝ × ℝ × ℝ => q.2.2)
          (hUi hz hz' (show H _ = H _ by simp only [H]; rw [e]))⟩
      all_goals
        obtain ⟨ea, es, eb, et⟩ := hd'
        subst a b s t
        set G : ℝ × ℝ × ℝ × ℝ → ℝ × V := fun z =>
          (z.2.1, f k (z.2.1, z.1, z.2.2.1) - f l (z.2.1, z.1, z.2.2.2))
        have hG : ContDiff ℝ ∞ G := contDiff_snd.fst.prodMk ((hga k).sub (hgb l))
        have hinj : Injective (fderiv ℝ G (0, θ, t₀, t₁)) := by
          have hg := ((hga k).sub (hgb l)).differentiable (by simp) (0, θ, t₀, t₁)
          have hG' : HasFDerivAt G _ (0, θ, t₀, t₁) :=
            hasFDerivAt_snd.fst.prodMk hg.hasFDerivAt
          refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
          rw [hG'.fderiv] at hv
          obtain ⟨e1, e2⟩ := Prod.mk_eq_zero.1 hv
          obtain ⟨v1, v2, v3, v4⟩ := v
          replace e1 : v2 = 0 := e1
          subst e1
          set ι : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ × ℝ :=
            (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
              ((0 : ℝ × ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
          have hd0 := (hasFDerivAt_const (𝕜 := ℝ) θ ((0 : ℝ), t₀, t₁)).prodMk
            (hasFDerivAt_snd (𝕜 := ℝ) (p := ((0 : ℝ), t₀, t₁)))
          have hcomp := HasFDerivAt.comp (f := fun q : ℝ × ℝ × ℝ => (q.1, θ, q.2))
            ((0 : ℝ), t₀, t₁) hg.hasFDerivAt
            ((hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), t₀, t₁))).prodMk hd0)
          have h0 := htrans θ hθ (a₁ := (v1, v3, v4)) (a₂ := 0) (by
            rw [show fderiv ℝ (fun q : ℝ × ℝ × ℝ => withLines h (F θ q.1) k q.2.1 -
              withLines h (F θ q.1) l q.2.2) (0, t₀, t₁) = _ from hcomp.fderiv, map_zero]
            exact e2)
          simp only [Prod.mk_eq_zero] at h0
          simp [h0]
        obtain ⟨U, hU, hUi⟩ := exists_nhds_injOn_of_fderiv_injective hG hinj
      · have c : Continuous fun z : ℝ × ℝ × ℝ × ℝ => ((0, z.2.1, t₀, t₁) : ℝ × ℝ × ℝ × ℝ) := by
          fun_prop
        filter_upwards [hU, (c.tendsto (0, θ, t₀, t₁)).eventually
          (show ∀ᶠ x in 𝓝 (0, θ, t₀, t₁), x ∈ U from hU)] with z hz hz' hne e
        exact absurd (congrArg Prod.fst (hUi hz hz' (Prod.ext rfl (by
          simp only [G, f] at e ⊢
          rw [e, sub_self, hmeet, sub_self])))) hne
      · have c : Continuous fun z : ℝ × ℝ × ℝ × ℝ => ((0, z.2.1, t₀, t₁) : ℝ × ℝ × ℝ × ℝ) := by
          fun_prop
        have c' : Continuous fun z : ℝ × ℝ × ℝ × ℝ =>
            ((z.1, z.2.1, z.2.2.2, z.2.2.1) : ℝ × ℝ × ℝ × ℝ) := by fun_prop
        filter_upwards [(c'.tendsto (0, θ, t₁, t₀)).eventually
            (show ∀ᶠ x in 𝓝 (0, θ, t₀, t₁), x ∈ U from hU),
          (c.tendsto (0, θ, t₁, t₀)).eventually
            (show ∀ᶠ x in 𝓝 (0, θ, t₀, t₁), x ∈ U from hU)] with z hz hz' hne e
        exact absurd (congrArg Prod.fst (hUi hz hz' (Prod.ext rfl (by
          simp only [G, f] at e ⊢
          rw [e, sub_self, hmeet, sub_self])))) hne
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds, h2.filter_mono nhdsWithin_le_nhds,
    (eventually_all.2 fun a => eventually_all.2 (h3 a)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with η e1 e2 e3 hne θ hθ
  refine ⟨fun i => (hF i).comp (f := fun t : ℝ => (θ, η, t)) (by fun_prop),
    fun i t ht => e1 (θ, t) ⟨hθ, ht⟩ i, fun i t ht => ?_,
    fun a b s hs t ht e => e3 a b (θ, s, t) ⟨hθ, hs, ht⟩ hne e⟩
  by_cases hend : t < δ ∨ 1 - δ < t
  · simpa [hv θ η i t hend] using ht
  · push Not at hend
    exact e2 (θ, t) ⟨hθ, by linarith [hend.1], by linarith [hend.2]⟩ i

end Canon.SlabTangle
