import Canon.Other.Proofs.Knot.Framed.Basic
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Parallels of a framed link

Replacing each component of a framed link by copies pushed off to multiples of a small distance
along the framing gives a link, and for small distances isotopic framed links give isotopic
parallel links.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A smooth map of finite-dimensional spaces is injective near a point where its strict
derivative is injective. -/
theorem exists_injOn_of_hasStrictFDerivAt {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {f : V → W} {Λ : V →L[ℝ] W} {x : V} (h : HasStrictFDerivAt f Λ x)
    (hΛ : ∀ v, Λ v = 0 → v = 0) : ∃ U ∈ 𝓝 x, InjOn f U := by
  obtain ⟨g, hg⟩ := Λ.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 hΛ)
  let g' : W →L[ℝ] V := g.toContinuousLinearMap
  have hcomp : g'.comp Λ = ((ContinuousLinearEquiv.refl ℝ V) : V →L[ℝ] V) :=
    ContinuousLinearMap.ext fun v => DFunLike.congr_fun hg v
  have h' : HasStrictFDerivAt (g' ∘ f) ((ContinuousLinearEquiv.refl ℝ V) : V →L[ℝ] V) x :=
    hcomp ▸ g'.hasStrictFDerivAt.comp x h
  refine ⟨_, (h'.toOpenPartialHomeomorph (g' ∘ f)).open_source.mem_nhds
    h'.mem_toOpenPartialHomeomorph_source, fun a ha b hb hab => ?_⟩
  exact (h'.toOpenPartialHomeomorph (g' ∘ f)).injOn ha hb (by simp [hab])

/-- Along a family of curves with fields nowhere tangent to them, the points pushed off by small
amounts determine the parameter and the amount. -/
theorem exists_injOn_family {H W : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hH : ContDiff ℝ ∞ (uncurry H)) (hW : ContDiff ℝ ∞ (uncurry W)) {u₀ s₀ : ℝ}
    (hd : deriv (H u₀) s₀ ≠ 0) (hfr : ∀ c : ℝ, W u₀ s₀ ≠ c • deriv (H u₀) s₀) :
    ∃ U ∈ 𝓝 (u₀, s₀, (0 : ℝ)),
      InjOn (fun y : ℝ × ℝ × ℝ => (y.1, H y.1 y.2.1 + y.2.2 • W y.1 y.2.1)) U := by
  have hsl : ContDiff ℝ ∞ (H u₀) := hH.comp (contDiff_const.prodMk contDiff_id)
  let Ψ : ℝ × ℝ × ℝ → ℝ × E := fun y => (y.1, H y.1 y.2.1 + y.2.2 • W y.1 y.2.1)
  have hΨ : ContDiff ℝ ∞ Ψ := contDiff_fst.prodMk
    ((hH.comp (contDiff_fst.prodMk contDiff_snd.fst)).add
      (contDiff_snd.snd.smul (hW.comp (contDiff_fst.prodMk contDiff_snd.fst))))
  have hst := (hΨ.contDiffAt (x := (u₀, s₀, (0 : ℝ)))).hasStrictFDerivAt (by simp)
  have hline : ∀ v w : ℝ × ℝ × ℝ, ∀ d, HasDerivAt (fun r : ℝ => Ψ (v + r • w)) d 0 →
      v = (u₀, s₀, 0) → fderiv ℝ Ψ (u₀, s₀, (0 : ℝ)) w = d := by
    rintro v w d hr rfl
    have hl : HasDerivAt (fun r : ℝ => (u₀, s₀, (0 : ℝ)) + r • w) w 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add (u₀, s₀, (0 : ℝ))
    exact (hst.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).unique hr
  have e1 := hline _ (0, 1, 0) (0, deriv (H u₀) s₀) (by
    have h := (hsl.differentiable (by simp) s₀).hasDerivAt
    have h' : HasDerivAt (fun r => H u₀ (s₀ + r)) (deriv (H u₀) s₀) 0 :=
      HasDerivAt.comp_const_add s₀ 0 (by simpa using h)
    have h'' : HasDerivAt (fun r => (u₀, H u₀ (s₀ + r))) ((0 : ℝ), deriv (H u₀) s₀) 0 :=
      HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) u₀) h'
    convert h'' using 2 with r
    simp [Ψ]) rfl
  have e2 := hline _ (0, 0, 1) (0, W u₀ s₀) (by
    have h' : HasDerivAt (fun r : ℝ => H u₀ s₀ + r • W u₀ s₀) (W u₀ s₀) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (W u₀ s₀)).const_add (H u₀ s₀)
    have h'' : HasDerivAt (fun r : ℝ => (u₀, H u₀ s₀ + r • W u₀ s₀)) ((0 : ℝ), W u₀ s₀) 0 :=
      HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) u₀) h'
    convert h'' using 2 with r
    simp [Ψ]) rfl
  refine exists_injOn_of_hasStrictFDerivAt hst ?_
  rintro ⟨a, b, c⟩ hv
  have e3 : (fderiv ℝ Ψ (u₀, s₀, (0 : ℝ)) (a, b, c)).1 = a := by
    have hf := (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp (u₀, s₀, (0 : ℝ)) hst.hasFDerivAt
    exact DFunLike.congr_fun
      (hf.unique (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt) (a, b, c)
  have ha : a = 0 := by rw [← e3, hv]; rfl
  subst ha
  have h : fderiv ℝ Ψ (u₀, s₀, (0 : ℝ)) (0, b, c) =
      b • fderiv ℝ Ψ (u₀, s₀, (0 : ℝ)) (0, 1, 0) + c • fderiv ℝ Ψ (u₀, s₀, (0 : ℝ)) (0, 0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp
  rw [hv, e1, e2] at h
  have h2 : (0 : E) = b • deriv (H u₀) s₀ + c • W u₀ s₀ := congrArg Prod.snd h
  have hcz : c = 0 := by
    by_contra hc0
    refine hfr (-(b / c)) ?_
    have : W u₀ s₀ = c⁻¹ • (c • W u₀ s₀) := by simp [hc0]
    rw [this, eq_neg_of_add_eq_zero_right h2.symm, smul_neg, smul_smul, neg_smul, div_eq_inv_mul]
  subst hcz
  simp only [zero_smul, add_zero] at h2
  simp [(smul_eq_zero.1 h2.symm).resolve_right hd]

/-- The velocity of a smooth family of curves is continuous. -/
theorem continuous_deriv_family {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {H : P → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hH : ContDiff ℝ ∞ (uncurry H)) : Continuous fun q : P × ℝ => deriv (H q.1) q.2 := by
  have he : (fun q : P × ℝ => deriv (H q.1) q.2) = fun q => fderiv ℝ (uncurry H) q (0, 1) := by
    funext q
    have hl : HasDerivAt (fun s : ℝ => (q.1, s)) ((0 : P), (1 : ℝ)) q.2 :=
      (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
    exact ((hH.differentiable (by simp) (q.1, q.2)).hasFDerivAt.comp_hasDerivAt q.2 hl).deriv
  rw [he]
  exact ((hH.fderiv_right (m := 0) (by simp)).continuous).clm_apply continuous_const

/-- The parallel number `p.2` of component `p.1` at distance `ε`, pushed off against the given
field, so that larger numbers lie further from it. -/
def parallelCurve {n : ℕ} (γ v : Fin n → ℝ → E) {j : Fin n → ℕ} (ε : ℝ) (p : Σ i, Fin (j i))
    (t : ℝ) : E :=
  γ p.1 t + (-((p.2 : ℕ) : ℝ) * ε) • v p.1 t

/-- The velocity of a parallel. -/
theorem deriv_parallelCurve {n : ℕ} {γ v : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ i, ContDiff ℝ ∞ (γ i)) (hv : ∀ i, ContDiff ℝ ∞ (v i)) {j : Fin n → ℕ} (ε : ℝ)
    (p : Σ i, Fin (j i)) (t : ℝ) :
    deriv (parallelCurve γ v ε p) t =
      deriv (γ p.1) t + (-((p.2 : ℕ) : ℝ) * ε) • deriv (v p.1) t := by
  unfold parallelCurve
  exact HasDerivAt.deriv (((hγ p.1).differentiable (by simp) t).hasDerivAt.add
    (((hv p.1).differentiable (by simp) t).hasDerivAt.const_smul (-((p.2 : ℕ) : ℝ) * ε)))

namespace SpatialFramedLink

/-- The link `M` consists of `j i` parallels of each component `i` of the framed link at
distance `ε`. -/
def IsParallelLink (F : SpatialFramedLink) (j : Fin F.numComponents → ℕ) (ε : ℝ) (M : Link) :
    Prop :=
  ∃ e : (Σ i, Fin (j i)) ≃ Fin M.numComponents,
    ∀ p, M.curve (e p) = parallelCurve F.curve F.framing ε p

end SpatialFramedLink

/-- For small distances, all parallels of all members of a family of framed links over the unit
interval make links. -/
theorem eventually_parallels_areLinks {n : ℕ} {H W : Fin n → ℝ → ℝ → E}
    (hH : ∀ i, ContDiff ℝ ∞ (uncurry (H i))) (hW : ∀ i, ContDiff ℝ ∞ (uncurry (W i)))
    (hp : ∀ i u, Periodic (H i u) 1) (hWp : ∀ i u, Periodic (W i u) 1)
    (hd : ∀ i u t, deriv (H i u) t ≠ 0)
    (heq : ∀ u i l s t, H i u s = H l u t → i = l ∧ ∃ k : ℤ, t = s + k)
    (hfr : ∀ i u t (c : ℝ), W i u t ≠ c • deriv (H i u) t) (j : Fin n → ℕ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1,
      (∀ (p : Σ i, Fin (j i)) t,
        deriv (parallelCurve (fun i => H i u) (fun i => W i u) ε p) t ≠ 0) ∧
      ∀ (p q : Σ i, Fin (j i)) s t,
        parallelCurve (fun i => H i u) (fun i => W i u) ε p s =
          parallelCurve (fun i => H i u) (fun i => W i u) ε q t → p = q ∧ ∃ k : ℤ, t = s + k := by
  have hcH : ∀ i, Continuous fun q : ℝ × ℝ => H i q.1 q.2 := fun i => (hH i).continuous
  have hcW : ∀ i, Continuous fun q : ℝ × ℝ => W i q.1 q.2 := fun i => (hW i).continuous
  have hsl : ∀ {f : ℝ → ℝ → E}, ContDiff ℝ ∞ (uncurry f) → ∀ u, ContDiff ℝ ∞ (f u) :=
    fun hf u => hf.comp (contDiff_const.prodMk contDiff_id)
  let K : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  have h₁ : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ z ∈ K, ∀ p : Σ i, Fin (j i),
      deriv (H p.1 z.1) z.2 + (-((p.2 : ℕ) : ℝ) * ε) • deriv (W p.1 z.1) z.2 ≠ 0 := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      fun z _ => eventually_all.2 fun p => ?_
    have hc : Continuous fun w : ℝ × ℝ × ℝ => deriv (H p.1 w.2.1) w.2.2 +
        (-((p.2 : ℕ) : ℝ) * w.1) • deriv (W p.1 w.2.1) w.2.2 :=
      ((continuous_deriv_family (hH p.1)).comp continuous_snd).add
        ((continuous_const.mul continuous_fst).smul
          ((continuous_deriv_family (hW p.1)).comp continuous_snd))
    exact hc.continuousAt.eventually_ne (by simpa using hd p.1 z.1 z.2)
  let K' : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc 0 1
  have h₂ : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ z ∈ K', ∀ p q : Σ i, Fin (j i), 0 < ε →
      parallelCurve (fun i => H i z.1) (fun i => W i z.1) ε p z.2.1 =
        parallelCurve (fun i => H i z.1) (fun i => W i z.1) ε q z.2.2 →
      p = q ∧ ∃ k : ℤ, z.2.2 = z.2.1 + k := by
    refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
      |>.eventually_forall_of_forall_eventually fun z _ =>
        eventually_all.2 fun p => eventually_all.2 fun q => ?_
    obtain ⟨u₀, s₀, t₀⟩ := z
    obtain ⟨i, k⟩ := p
    obtain ⟨l, k'⟩ := q
    have hc : Continuous fun w : ℝ × ℝ × ℝ × ℝ =>
        (H i w.2.1 w.2.2.1 + (-((k : ℕ) : ℝ) * w.1) • W i w.2.1 w.2.2.1) -
          (H l w.2.1 w.2.2.2 + (-((k' : ℕ) : ℝ) * w.1) • W l w.2.1 w.2.2.2) := by
      have := hcH i; have := hcH l; have := hcW i; have := hcW l
      fun_prop
    by_cases h0 : H i u₀ s₀ = H l u₀ t₀
    · obtain ⟨rfl, m, rfl⟩ := heq u₀ i l s₀ t₀ h0
      obtain ⟨U, hU, hinj⟩ := exists_injOn_family (hH i) (hW i) (hd i u₀ s₀) (hfr i u₀ s₀)
      have t1 : Tendsto (fun w : ℝ × ℝ × ℝ × ℝ => (w.2.1, w.2.2.1, -((k : ℕ) : ℝ) * w.1))
          (𝓝 (0, u₀, s₀, s₀ + (m : ℝ))) (𝓝 (u₀, s₀, (0 : ℝ))) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      have t2 : Tendsto (fun w : ℝ × ℝ × ℝ × ℝ =>
          (w.2.1, w.2.2.2 - (m : ℝ), -((k' : ℕ) : ℝ) * w.1))
          (𝓝 (0, u₀, s₀, s₀ + (m : ℝ))) (𝓝 (u₀, s₀, (0 : ℝ))) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      filter_upwards [t1.eventually_mem hU, t2.eventually_mem hU] with w hw₁ hw₂ hε h
      have hper : ∀ {f : ℝ → E}, Periodic f 1 → f (w.2.2.2 - (m : ℝ)) = f w.2.2.2 := fun hf => by
        simpa using hf.sub_int_mul_eq (x := w.2.2.2) m
      simp only [parallelCurve] at h
      have := hinj hw₁ hw₂ (Prod.ext rfl (by simp only [hper (hp i _), hper (hWp i _)]; exact h))
      simp only [Prod.mk.injEq, true_and] at this
      obtain ⟨e1, e2⟩ := this
      have hk : (k : ℕ) = k' := by
        exact_mod_cast neg_injective (mul_right_cancel₀ hε.ne' e2)
      exact ⟨by rw [Fin.ext hk], m, by linarith⟩
    · filter_upwards [hc.continuousAt.eventually_ne
        (show _ ≠ (0 : E) by simpa [sub_eq_zero] using h0)] with w hw _ h
      exact absurd (sub_eq_zero.2 h) hw
  filter_upwards [self_mem_nhdsWithin,
    (h₁.and h₂).filter_mono nhdsWithin_le_nhds] with ε (hε : 0 < ε) ⟨h₁, h₂⟩ u hu
  have hfr' : ∀ {f : ℝ → E}, Periodic f 1 → ∀ t, f (Int.fract t) = f t := fun hf t => by
    simpa [Int.self_sub_floor] using hf.sub_int_mul_eq (x := t) ⌊t⌋
  have hder : ∀ {f : ℝ → E}, Periodic f 1 → Periodic (deriv f) 1 := fun hf t => by
    rw [← deriv_comp_add_const]
    exact congrArg (fun g => deriv g t) (funext hf)
  refine ⟨fun p t => ?_, fun p q s t h => ?_⟩
  · rw [deriv_parallelCurve (fun i => hsl (hH i) u) (fun i => hsl (hW i) u),
      ← hfr' (hder (hp p.1 u)) t, ← hfr' (hder (hWp p.1 u)) t]
    exact h₁ (u, Int.fract t) ⟨hu, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ p
  · have hz : parallelCurve (fun i => H i u) (fun i => W i u) ε p (Int.fract s) =
        parallelCurve (fun i => H i u) (fun i => W i u) ε q (Int.fract t) := by
      simp only [parallelCurve] at h ⊢
      rw [hfr' (hp p.1 u), hfr' (hWp p.1 u), hfr' (hp q.1 u), hfr' (hWp q.1 u)]
      exact h
    obtain ⟨hpq, k, hk⟩ := h₂ (u, Int.fract s, Int.fract t)
      ⟨hu, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩,
        Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ p q hε hz
    exact ⟨hpq, k + ⌊t⌋ - ⌊s⌋, by
      push_cast; linarith [Int.fract_add_floor s, Int.fract_add_floor t]⟩

/-- For small distances an ambient isotopy carries the parallels of one end of a family of framed
links onto those of the other end, parameter by parameter. -/
theorem eventually_exists_ambientIsotopy_parallels {n : ℕ} {H W : Fin n → ℝ → ℝ → E}
    (hH : ∀ i, ContDiff ℝ ∞ (uncurry (H i))) (hW : ∀ i, ContDiff ℝ ∞ (uncurry (W i)))
    (hp : ∀ i u, Periodic (H i u) 1) (hd : ∀ i u t, deriv (H i u) t ≠ 0)
    (heq : ∀ u i l s t, H i u s = H l u t → i = l ∧ ∃ k : ℤ, t = s + k)
    (hfr : ∀ i u, IsFraming (H i u) (W i u)) (j : Fin n → ℕ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ ψ : AmbientIsotopy, ∀ (p : Σ i, Fin (j i)) t,
      ψ.toFun 1 (parallelCurve (fun i => H i 0) (fun i => W i 0) ε p t) =
        parallelCurve (fun i => H i 1) (fun i => W i 1) ε p t := by
  filter_upwards [eventually_parallels_areLinks hH hW hp (fun i u => (hfr i u).periodic) hd heq
    (fun i u => (hfr i u).ne_smul_deriv) j] with ε hε
  let σ := (Fintype.equivFin (Σ i, Fin (j i))).symm
  let P : Fin (Fintype.card (Σ i, Fin (j i))) → ℝ → ℝ → E := fun a u =>
    parallelCurve (fun i => H i u) (fun i => W i u) ε (σ a)
  have hP : ∀ a, ContDiff ℝ ∞ (uncurry (P a)) := fun a => (hH _).add ((hW _).const_smul _)
  obtain ⟨ψ, hψ⟩ := Link.exists_ambientIsotopy_of_family hP (a := 0) (b := 1) fun u hu => by
    rw [uIcc_of_le zero_le_one] at hu
    refine ⟨⟨_, fun a => P a u, fun a => (hP a).comp (contDiff_const.prodMk contDiff_id),
      fun a t => ?_, fun a => (hε u hu).1 (σ a), fun a b s t h => ?_⟩, Equiv.refl _, fun _ => rfl⟩
    · simp only [P, parallelCurve, hp _ u t, (hfr _ u).periodic t]
    · obtain ⟨h1, h2⟩ := (hε u hu).2 (σ a) (σ b) s t h
      exact ⟨σ.injective h1, h2⟩
  exact ⟨ψ, fun p t => by simpa [P, σ] using hψ (Fintype.equivFin _ p) t⟩

namespace SpatialFramedLink

/-- For small distances the parallels of a framed link form a link. -/
theorem eventually_exists_isParallelLink (F : SpatialFramedLink) (j : Fin F.numComponents → ℕ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ M, F.IsParallelLink j ε M := by
  filter_upwards [eventually_parallels_areLinks (H := fun i _ => F.curve i)
    (W := fun i _ => F.framing i) (fun i => (F.smooth i).comp contDiff_snd)
    (fun i => (F.isFraming i).smooth.comp contDiff_snd) (fun i _ => F.periodic i)
    (fun i _ => (F.isFraming i).periodic) (fun i _ => F.deriv_ne_zero i)
    (fun _ => F.eq_imp) (fun i _ => (F.isFraming i).ne_smul_deriv) j] with ε hε
  obtain ⟨hd, heq⟩ := hε 0 ⟨le_rfl, zero_le_one⟩
  let σ := (Fintype.equivFin (Σ i, Fin (j i))).symm
  refine ⟨⟨_, fun a => parallelCurve F.curve F.framing ε (σ a),
    fun a => (F.smooth _).add ((F.isFraming _).smooth.const_smul _),
    fun a t => by simp only [parallelCurve, F.periodic _ t, (F.isFraming _).periodic t],
    fun a => hd (σ a), fun a b s t h => ⟨σ.injective (heq _ _ s t h).1, (heq _ _ s t h).2⟩⟩,
    σ.symm, fun p => ?_⟩
  show parallelCurve _ _ ε (σ (σ.symm p)) = _
  rw [Equiv.apply_symm_apply]

/-- For small distances an ambient isotopy carries the parallels of a framed link onto those of an
isotopic one, each parallel onto the one with its number on the image of its component. -/
theorem IsIsotopicVia.eventually_parallel_via {F G : SpatialFramedLink}
    {e : Fin F.numComponents ≃ Fin G.numComponents} (h : F.IsIsotopicVia G e)
    (j : Fin G.numComponents → ℕ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (M N : Link)
      (eM : (Σ i, Fin ((j ∘ e) i)) ≃ Fin M.numComponents)
      (eN : (Σ i, Fin (j i)) ≃ Fin N.numComponents),
      (∀ p, M.curve (eM p) = parallelCurve F.curve F.framing ε p) →
      (∀ p, N.curve (eN p) = parallelCurve G.curve G.framing ε p) →
      ∃ (ψ : AmbientIsotopy) (g : Fin M.numComponents → CircleReparam), ∀ a t,
        ψ.toFun 1 (M.curve a t) =
          N.curve (eM.symm.trans ((e.sigmaCongrLeft (β := fun l => Fin (j l))).trans eN) a)
            ((g a).toFun t) := by
  obtain ⟨ψ, g, hg, hhom⟩ := h
  choose K hK hKf hK0 hK1 using hhom
  have hs : ∀ u, ContDiff ℝ ∞ (ψ.toFun u) ∧ ContDiff ℝ ∞ (ψ.invFun u) := fun u =>
    ⟨ψ.smooth.comp (contDiff_const.prodMk contDiff_id),
      ψ.smooth_inv.comp (contDiff_const.prodMk contDiff_id)⟩
  have hfd : ContDiff ℝ ∞ fun q : ℝ × E => fderiv ℝ (ψ.toFun q.1) q.2 :=
    (ψ.smooth.comp (contDiff_fst.fst.prodMk contDiff_snd)).fderiv contDiff_snd (by norm_num)
  have hinj : ∀ u i l s t, ψ.toFun u (F.curve i s) = ψ.toFun u (F.curve l t) →
      i = l ∧ ∃ k : ℤ, t = s + k := fun u i l s t h => by
    refine F.eq_imp i l s t ?_
    rw [← ψ.left_inv u (F.curve i s), h, ψ.left_inv]
  have hdne : ∀ u i t, deriv (fun t => ψ.toFun u (F.curve i t)) t ≠ 0 := fun u i t h => by
    have hd : deriv (fun t => ψ.toFun u (F.curve i t)) t =
        fderiv ℝ (ψ.toFun u) (F.curve i t) (deriv (F.curve i) t) :=
      (((hs u).1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        ((F.smooth i).differentiable (by simp) t).hasDerivAt).deriv
    have h1 := ((hs u).2.differentiable (by simp) (ψ.toFun u (F.curve i t))).hasFDerivAt.comp
      (F.curve i t) ((hs u).1.differentiable (by simp) (F.curve i t)).hasFDerivAt
    rw [show ψ.invFun u ∘ ψ.toFun u = id from funext (ψ.left_inv u)] at h1
    have h2 := DFunLike.congr_fun (h1.unique (hasFDerivAt_id _)) (deriv (F.curve i) t)
    simp only [ContinuousLinearMap.comp_apply, ← hd, h, map_zero] at h2
    exact absurd h2.symm (F.deriv_ne_zero i t)
  have hA := eventually_exists_ambientIsotopy_parallels
    (H := fun i u t => ψ.toFun u (F.curve i t))
    (W := fun i u t => fderiv ℝ (ψ.toFun u) (F.curve i t) (F.framing i t))
    (fun i => ψ.smooth.comp (contDiff_fst.prodMk ((F.smooth i).comp contDiff_snd)))
    (fun i => (hfd.comp (contDiff_fst.prodMk ((F.smooth i).comp contDiff_snd))).clm_apply
      ((F.isFraming i).smooth.comp contDiff_snd))
    (fun i u t => by simp only [F.periodic i t]) (fun i u => hdne u i) hinj
    (fun i u => (F.isFraming i).map (hs u).1 (hs u).2 (ψ.left_inv u) (F.smooth i) (F.periodic i))
    (j ∘ e)
  have hgi : ∀ i, (fun t => ψ.toFun 1 (F.curve i t)) = fun t => G.curve (e i) ((g i).toFun t) :=
    fun i => funext (hg i)
  have hB := eventually_exists_ambientIsotopy_parallels
    (H := fun i (_ : ℝ) t => ψ.toFun 1 (F.curve i t)) (W := K)
    (fun i => ((hs 1).1.comp (F.smooth i)).comp contDiff_snd) hK
    (fun i u t => by simp only [F.periodic i t]) (fun i _ => hdne 1 i)
    (fun _ => hinj 1) (fun i u => by simpa only [hgi i] using hKf i u) (j ∘ e)
  filter_upwards [hA, hB] with ε hA hB
  intro M N eM eN hM hN
  obtain ⟨α, hα⟩ := hA
  obtain ⟨β, hβ⟩ := hB
  refine ⟨α.trans β, fun a => g (eM.symm a).1, fun a t => ?_⟩
  obtain ⟨p, rfl⟩ := eM.surjective a
  simp only [Equiv.trans_apply, eM.symm_apply_apply, AmbientIsotopy.trans, hM, hN]
  have h0 : parallelCurve F.curve F.framing ε p t =
      parallelCurve (fun i t => ψ.toFun 0 (F.curve i t))
        (fun i t => fderiv ℝ (ψ.toFun 0) (F.curve i t) (F.framing i t)) ε p t := by
    simp [parallelCurve, show ψ.toFun 0 = id from funext ψ.map_zero]
  have h1 : parallelCurve (fun i t => ψ.toFun 1 (F.curve i t))
      (fun i t => fderiv ℝ (ψ.toFun 1) (F.curve i t) (F.framing i t)) ε p t =
      parallelCurve (fun i t => ψ.toFun 1 (F.curve i t)) (fun i => K i 0) ε p t := by
    simp [parallelCurve, hK0]
  rw [h0, hα, h1, hβ]
  simp [parallelCurve, hK1, hg, Equiv.sigmaCongrLeft]

/-- For small distances isotopic framed links have isotopic parallels, the numbers of parallels
being carried along by the isotopy. -/
theorem IsIsotopicVia.eventually_parallel {F G : SpatialFramedLink}
    {e : Fin F.numComponents ≃ Fin G.numComponents} (h : F.IsIsotopicVia G e)
    (j : Fin G.numComponents → ℕ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ M N, F.IsParallelLink (j ∘ e) ε M → G.IsParallelLink j ε N →
      M.IsIsotopic N :=
  (h.eventually_parallel_via j).mono fun _ hε M N ⟨eM, hM⟩ ⟨eN, hN⟩ =>
    let ⟨ψ, g, hψ⟩ := hε M N eM eN hM hN
    ⟨_, ψ, g, hψ⟩

end SpatialFramedLink

end Canon
