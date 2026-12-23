import Canon.Other.Proofs.Lemmas.Knot.Cobordism.CollarIsotopy
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Orientation
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Product
import Canon.Other.Proofs.Lemmas.Knot.LinkFamily.Motion

/-!
# Cobordisms traced by moving curves

A cobordism is traced by moving closed curves when at every time its slice is covered by them,
with their directions. The moving curves determine it; moving curves that start at a link and end
at another trace one; and a family of moving curves moves it by an isotopy.

## Main definitions

* `LinkCobordism.IsTracedBy`.

## Main results

* `LinkCobordism.IsTracedBy.ext`, `LinkCobordism.exists_isTracedBy`;
* `LinkCobordism.IsTracedBy.isIsotopicRelBoundary`, `LinkCobordism.IsTracedBy.isIsotopicRelCollars`.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff
open Real (smoothTransition)

namespace Canon

/-- The closed curves `c` cover the part of `S` at the time `τ`, and at each of their points a
tangent vector rising in time makes a positive frame with their velocity. -/
def IsTracedSlice {n : ℕ} (S : Set SpaceTime) (pos : SpaceTime → SpaceTime → SpaceTime → Prop)
    (τ : ℝ) (c : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  {x | (x, τ) ∈ S} = ⋃ i, range (c i) ∧
    ∀ i s, ∃ w : SpaceTime, 0 < w.2 ∧ pos (c i s, τ) w (deriv (c i) s, 0)

/-- The slice of a link is traced by its components. -/
theorem IsOrientedSlice.isTracedSlice {S : Set SpaceTime}
    {pos : SpaceTime → SpaceTime → SpaceTime → Prop} {τ : ℝ} {L : Link}
    (h : IsOrientedSlice S pos τ L) : IsTracedSlice S pos τ L.curve := h

namespace LinkCobordism

variable {L₀ L₁ M₀ M₁ : Link} {n m : ℕ}

/-- The cobordism is traced by the moving curves `c`. -/
def IsTracedBy (T : LinkCobordism L₀ L₁) (c : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ τ ∈ Icc (0 : ℝ) 1, IsTracedSlice T.carrier T.IsPositiveFrame τ fun i => c i τ

/-- Curves through the same points in the same directions trace the same slice. -/
theorem isTracedSlice_reparam {T : LinkCobordism L₀ L₁} {τ : ℝ}
    {c : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} {c' : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsTracedSlice T.carrier T.IsPositiveFrame τ c) (σ : Fin m ≃ Fin n)
    (k : Fin m → CircleReparam) (hc : ∀ i, Differentiable ℝ (c i))
    (he : ∀ i s, c' i s = c (σ i) ((k i).toFun s)) :
    IsTracedSlice T.carrier T.IsPositiveFrame τ c' := by
  refine ⟨?_, fun i s => ?_⟩
  · rw [h.1, show (⋃ i, range (c i)) = ⋃ i, range (c (σ i)) from
      (σ.surjective.iUnion_comp fun j => range (c j)).symm]
    refine iUnion_congr fun i => ?_
    rw [show c' i = c (σ i) ∘ (k i).toFun from funext (he i), (k i).surjective.range_comp]
  · obtain ⟨w, hw, hpos⟩ := h.2 (σ i) ((k i).toFun s)
    refine ⟨w, hw, ?_⟩
    obtain ⟨hwS, hvS⟩ := mem_tangentSpan_of_isPositiveFrame T hpos
    rw [he i s, show c' i = c (σ i) ∘ (k i).toFun from funext (he i),
      deriv.scomp s (hc _ _) ((k i).differentiable s),
      show ((deriv (k i).toFun s • deriv (c (σ i)) ((k i).toFun s), 0) : SpaceTime) =
        deriv (k i).toFun s • (deriv (c (σ i)) ((k i).toFun s), 0) by simp]
    obtain ⟨form, -, -, -, hiff⟩ := T.exists_form
    obtain ⟨hp, -, -, hpos'⟩ := (hiff _ _ _).1 hpos
    refine (hiff _ _ _).2 ⟨hp, hwS, Submodule.smul_mem _ _ hvS, ?_⟩
    rw [map_smul, smul_eq_mul]
    exact mul_pos ((k i).deriv_pos s) hpos'

/-- Two cobordisms traced by the same moving curves have the same points. -/
theorem IsTracedBy.carrier_eq {T : LinkCobordism L₀ L₁} {T' : LinkCobordism M₀ M₁}
    {c : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} (h : T.IsTracedBy c) (h' : T'.IsTracedBy c) :
    T.carrier = T'.carrier := by
  ext ⟨x, τ⟩
  constructor <;> intro hx
  · have hτ := T.mem_slab _ hx
    exact (Set.ext_iff.1 ((h τ hτ).1.trans (h' τ hτ).1.symm) x).1 hx
  · have hτ := T'.mem_slab _ hx
    exact (Set.ext_iff.1 ((h' τ hτ).1.trans (h τ hτ).1.symm) x).1 hx

/-- Two cobordisms between the same links that are traced by the same moving curves are equal. -/
theorem IsTracedBy.ext {T T' : LinkCobordism L₀ L₁}
    {c : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} (h : T.IsTracedBy c) (h' : T'.IsTracedBy c) :
    T = T' := by
  have hC := h.carrier_eq h'
  have key : ∀ {S S' : LinkCobordism L₀ L₁}, S.IsTracedBy c → S'.IsTracedBy c →
      S.carrier = S'.carrier →
        ∀ p u v, S.IsPositiveFrame p u v → S'.IsPositiveFrame p u v := by
    intro S S' hS hS' hC p u v huv
    obtain ⟨x, τ⟩ := p
    have hp := mem_carrier_of_isPositiveFrame S huv
    have hτ := S.mem_slab _ hp
    obtain ⟨i, s, rfl⟩ : ∃ i s, c i τ s = x := by simpa using (Set.ext_iff.1 (hS τ hτ).1 x).1 hp
    obtain ⟨w, hw, hpos⟩ := (hS τ hτ).2 i s
    obtain ⟨w', hw', hpos'⟩ := (hS' τ hτ).2 i s
    obtain ⟨hw'S, -⟩ := mem_tangentSpan_of_isPositiveFrame S' hpos'
    obtain ⟨huS, hvS⟩ := mem_tangentSpan_of_isPositiveFrame S huv
    rw [← hC, ← S.span_pair_eq_tangentSpan hpos, Submodule.mem_span_pair] at hw'S
    rw [← S.span_pair_eq_tangentSpan hpos, Submodule.mem_span_pair] at huS hvS
    obtain ⟨a, b, hab⟩ := hw'S
    obtain ⟨a₁, b₁, h₁⟩ := huS
    obtain ⟨a₂, b₂, h₂⟩ := hvS
    have ha : 0 < a := by
      have : a * w.2 = w'.2 := by simpa using congrArg Prod.snd hab
      nlinarith
    obtain ⟨fS, -, haltS, -, hfS⟩ := S.exists_form
    obtain ⟨fT, -, haltT, -, hfT⟩ := S'.exists_form
    obtain ⟨-, -, -, h3⟩ := (hfS _ _ _).1 huv
    obtain ⟨-, hwm, hvm, h4⟩ := (hfS _ _ _).1 hpos
    obtain ⟨hp', -, -, h5⟩ := (hfT _ _ _).1 hpos'
    have expand : ∀ (f : SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ), (∀ z, f z z = 0) →
        ∀ (y z : SpaceTime) (a b a' b' : ℝ),
        f (a • y + b • z) (a' • y + b' • z) = (a * b' - b * a') * f y z :=
      fun f hf y z a b a' b' => by
      have hzy : f z y = -f y z := by
        have := hf (y + z)
        simp [hf y, hf z] at this
        linarith
      simp [hf y, hf z, hzy]
      ring
    refine (hfT _ _ _).2 ⟨hp', ?_, ?_, ?_⟩
    · rw [← hC]; exact h₁ ▸ Submodule.add_mem _ (Submodule.smul_mem _ _ hwm)
        (Submodule.smul_mem _ _ hvm)
    · rw [← hC]; exact h₂ ▸ Submodule.add_mem _ (Submodule.smul_mem _ _ hwm)
        (Submodule.smul_mem _ _ hvm)
    rw [← h₁, ← h₂, expand _ (haltS _ hp)] at h3
    have e := expand _ (haltT _ hp') w (deriv (c i τ) s, 0) a b 0 1
    rw [hab, zero_smul, zero_add, one_smul] at e
    rw [← h₁, ← h₂, expand _ (haltT _ hp')]
    have hdet : 0 < a₁ * b₂ - b₁ * a₂ := (pos_iff_pos_of_mul_pos h3).2 h4
    refine mul_pos hdet ?_
    have : (a * 1 - b * 0) * fT (c i τ s, τ) w (deriv (c i τ) s, 0) > 0 := e ▸ h5
    nlinarith
  refine LinkCobordism.ext hC ?_
  funext p u v
  exact propext ⟨key h h' hC p u v, key h' h hC.symm p u v⟩

/-- A diffeomorphism that keeps the times carries traced slices to traced slices. -/
theorem isTracedSlice_image (T : LinkCobordism L₀ L₁) {e : SpaceTime ≃ SpaceTime}
    (he : Differentiable ℝ e) (he' : Differentiable ℝ e.symm) (hsnd : ∀ p, (e p).2 = p.2)
    {τ : ℝ} {c : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ∀ i, Differentiable ℝ (c i))
    (h : IsTracedSlice T.carrier T.IsPositiveFrame τ c) :
    IsTracedSlice (e '' T.carrier)
      (fun q u v => T.IsPositiveFrame (e.symm q) (fderiv ℝ e.symm q u) (fderiv ℝ e.symm q v)) τ
      fun i s => (e (c i s, τ)).1 := by
  refine ⟨?_, fun i s => ?_⟩
  · ext x
    simp only [mem_ofPred_eq, mem_iUnion, Set.mem_range]
    constructor
    · rintro ⟨⟨y, σ⟩, hy, hx⟩
      have : σ = τ := by simpa [hx] using (hsnd (y, σ)).symm
      subst this
      obtain ⟨i, s, rfl⟩ : ∃ i s, c i s = y := by simpa using (Set.ext_iff.1 h.1 y).1 hy
      exact ⟨i, s, by rw [hx]⟩
    · rintro ⟨i, s, rfl⟩
      exact ⟨(c i s, τ), (Set.ext_iff.1 h.1 _).2 (mem_iUnion.2 ⟨i, mem_range_self s⟩),
        Prod.ext rfl (hsnd _)⟩
  · obtain ⟨w, hw, hpos⟩ := h.2 i s
    refine ⟨fderiv ℝ e (c i s, τ) w, ?_, ?_⟩
    · have h1 := (hasFDerivAt_snd (𝕜 := ℝ) (p := e (c i s, τ))).comp (c i s, τ)
        (he (c i s, τ)).hasFDerivAt
      rw [show Prod.snd ∘ (e : SpaceTime → SpaceTime) = Prod.snd from funext hsnd] at h1
      have := congrArg (fun f : SpaceTime →L[ℝ] ℝ => f w) (h1.unique hasFDerivAt_snd)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd'] at this
      rwa [this]
    have hd := (he (c i s, τ)).hasFDerivAt.comp_hasDerivAt s
      ((hc i s).hasDerivAt.prodMk (hasDerivAt_const s τ))
    have heq : ((fun r => (e (c i r, τ)).1) : ℝ → _) = Prod.fst ∘ e ∘ fun r => (c i r, τ) := rfl
    have hd₁ := (hasFDerivAt_fst (𝕜 := ℝ) (p := e (c i s, τ))).comp_hasDerivAt s hd
    have hd₂ := (hasFDerivAt_snd (𝕜 := ℝ) (p := e (c i s, τ))).comp_hasDerivAt s hd
    rw [show (Prod.snd ∘ e ∘ fun r => (c i r, τ)) = fun _ => τ from
      funext fun r => hsnd _] at hd₂
    have hval : ((deriv (fun r => (e (c i r, τ)).1) s, 0) : SpaceTime) =
        fderiv ℝ e (c i s, τ) (deriv (c i) s, 0) :=
      Prod.ext (by rw [heq]; exact hd₁.deriv) (hd₂.unique (hasDerivAt_const s τ)).symm
    rw [hval, show ((e (c i s, τ)).1, τ) = e (c i s, τ) from Prod.ext rfl (hsnd (c i s, τ)).symm]
    simpa [EndFixed.fderiv_symm_fderiv he he'] using hpos

variable {H : Fin n → (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)} (hH : ∀ i, ContDiff ℝ ∞ (H i))
  (hper : ∀ i p, Periodic (fun t => H i (p, t)) 1)
  (hd : ∀ i p t, deriv (fun t => H i (p, t)) t ≠ 0)
  (hinj : ∀ i j p t t', H i (p, t) = H j (p, t') → i = j ∧ ∃ k : ℤ, t' = t + k)

include hH hper hd hinj

omit hper hd hinj in
theorem differentiable_member (i : Fin n) (p : ℝ × ℝ) : Differentiable ℝ fun t => H i (p, t) :=
  ((hH i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)

/-- The isotopy of space-time that follows a family of moving curves as far as `lam` says at
each time. -/
theorem exists_levelMotion {lam : ℝ → ℝ} (hlam : ContDiff ℝ ∞ lam)
    (hlam' : ∀ τ, lam τ ∈ Icc (0 : ℝ) 1) :
    ∃ F : ℝ → SpaceTime ≃ SpaceTime,
      ContDiff ℝ ∞ (fun q : ℝ × SpaceTime => F q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × SpaceTime => (F q.1).symm q.2) ∧
      F 0 = Equiv.refl _ ∧ (∀ s p, (F s p).2 = p.2) ∧
      (∀ s x τ, lam τ = 0 ∨ (∀ i t u, H i ((u, τ), t) = H i ((0, τ), t)) →
        F s (x, τ) = (x, τ)) ∧
      ∀ i, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t,
        F 1 (H i ((0, τ), t), τ) = (H i ((lam τ, τ), t), τ) := by
  obtain ⟨Φ, Ψ, hΦ, hΨ, h0, hl, hr, hfix, hcar⟩ := Link.exists_motion_of_family hH hper hd hinj
  have hs : ContDiff ℝ ∞ fun q : ℝ × SpaceTime => (q.1 * lam q.2.2, q.2.2, q.2.1) :=
    (contDiff_fst.mul (hlam.comp (contDiff_snd.comp contDiff_snd))).prodMk
      ((contDiff_snd.comp contDiff_snd).prodMk (contDiff_fst.comp contDiff_snd))
  refine ⟨fun s =>
    { toFun := fun p => (Φ (s * lam p.2) p.2 p.1, p.2)
      invFun := fun p => (Ψ (s * lam p.2) p.2 p.1, p.2)
      left_inv := fun p => Prod.ext (hl _ _ _) rfl
      right_inv := fun p => Prod.ext (hr _ _ _) rfl },
    (hΦ.comp hs).prodMk (contDiff_snd.comp contDiff_snd),
    (hΨ.comp hs).prodMk (contDiff_snd.comp contDiff_snd),
    Equiv.ext fun p => Prod.ext (by simp [h0]) rfl, fun _ _ => rfl, fun s x τ h => ?_,
    fun i τ hτ t => ?_⟩
  · refine Prod.ext ?_ rfl
    show Φ (s * lam τ) τ x = x
    rcases h with h | h
    · rw [h, mul_zero, h0]
    · exact hfix _ _ _ fun i t u => h i t u
  · exact Prod.ext (by simpa using hcar i _ (hlam' τ) τ hτ t) rfl

/-- A family of moving curves that rests at both ends moves the traced cobordism. -/
theorem IsTracedBy.isIsotopicRelBoundary {T T' : LinkCobordism L₀ L₁}
    (h : T.IsTracedBy fun i τ t => H i ((0, τ), t))
    (h' : T'.IsTracedBy fun i τ t => H i ((1, τ), t))
    (hends : ∀ i t u, H i ((u, 0), t) = H i ((0, 0), t) ∧ H i ((u, 1), t) = H i ((0, 1), t)) :
    T.IsIsotopicRelBoundary T' := by
  obtain ⟨F, hF, hG, h0, hsnd, hfix, hcar⟩ := exists_levelMotion hH hper hd hinj
    (lam := fun _ => 1) contDiff_const fun _ => ⟨zero_le_one, le_rfl⟩
  have he : ∀ s x, F s (x, 0) = (x, 0) ∧ F s (x, 1) = (x, 1) := fun s x =>
    ⟨hfix s x 0 (.inr fun i t u => (hends i t u).1), hfix s x 1 (.inr fun i t u => (hends i t u).2)⟩
  have hsl : ∀ s p, (F s p).2 ∈ Icc (0 : ℝ) 1 ↔ p.2 ∈ Icc (0 : ℝ) 1 := fun s p => by rw [hsnd]
  have key := T.isIsotopicRelBoundary_map F hF hG h0 he hsl
  suffices hT : T.map (F 1) (contDiff_apply_one hF) (contDiff_symm_apply_one hG) (he 1) (hsl 1) = T'
    by rwa [hT] at key
  refine IsTracedBy.ext (fun τ hτ => ?_) h'
  have := isTracedSlice_image T ((contDiff_apply_one hF).differentiable (by simp))
    ((contDiff_symm_apply_one hG).differentiable (by simp)) (hsnd 1)
    (fun i => differentiable_member hH i (0, τ)) (h τ hτ)
  simp only [hcar _ τ hτ] at this
  exact this

/-- A family of moving curves whose members trace the same links near both ends moves the traced
cobordism by an isotopy fixed near the ends. -/
theorem IsTracedBy.isIsotopicRelCollars {T T' : LinkCobordism L₀ L₁}
    (h : T.IsTracedBy fun i τ t => H i ((0, τ), t))
    (h' : T'.IsTracedBy fun i τ t => H i ((1, τ), t)) {ε : ℝ} (hε : 0 < ε)
    (hcol : ∀ τ ∈ Icc (0 : ℝ) 1, τ ∉ Icc ε (1 - ε) → ∀ u ∈ Icc (0 : ℝ) 1,
      ∃ (σ : Fin n ≃ Fin n) (k : Fin n → CircleReparam),
        ∀ i t, H i ((1, τ), t) = H (σ i) ((u, τ), (k i).toFun t)) :
    T.IsIsotopicRelCollars T' := by
  let lam : ℝ → ℝ := fun τ =>
    smoothTransition (2 / ε * τ - 1) * smoothTransition (2 / ε * (1 - τ) - 1)
  have hlam : ContDiff ℝ ∞ lam :=
    (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      (smoothTransition.contDiff.comp
        ((contDiff_const.mul (contDiff_const.sub contDiff_id)).sub contDiff_const))
  have hlam' : ∀ τ, lam τ ∈ Icc (0 : ℝ) 1 := fun τ =>
    ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
      mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
        (smoothTransition.le_one _)⟩
  have hone : ∀ τ ∈ Icc ε (1 - ε), lam τ = 1 := fun τ hτ => by
    have : ∀ a, ε ≤ a → smoothTransition (2 / ε * a - 1) = 1 := fun a ha =>
      smoothTransition.one_of_one_le (by
        rw [le_sub_iff_add_le, div_mul_eq_mul_div, le_div_iff₀ hε]; linarith)
    simp [lam, this _ hτ.1, this (1 - τ) (by linarith [hτ.2])]
  have hzero : ∀ τ, τ ∉ Icc (ε / 2) (1 - ε / 2) → lam τ = 0 := fun τ hτ => by
    have : ∀ a, a < ε / 2 → smoothTransition (2 / ε * a - 1) = 0 := fun a ha =>
      smoothTransition.zero_of_nonpos (by
        rw [sub_nonpos, div_mul_eq_mul_div, div_le_iff₀ hε]; linarith)
    simp only [mem_Icc, not_and_or, not_le] at hτ
    rcases hτ with hτ | hτ
    · simp [lam, this _ hτ]
    · simp [lam, this (1 - τ) (by linarith)]
  obtain ⟨F, hF, hG, h0, hsnd, hfix, hcar⟩ := exists_levelMotion hH hper hd hinj hlam hlam'
  have hout : ∀ s p, p.2 ∉ Icc (ε / 2) (1 - ε / 2) → F s p = p := fun s p hp =>
    hfix s p.1 p.2 (.inl (hzero _ hp))
  have hends : ∀ s x, F s (x, 0) = (x, 0) ∧ F s (x, 1) = (x, 1) := fun s x =>
    ⟨hout s _ fun hm => by linarith [hm.1], hout s _ fun hm => by linarith [hm.2]⟩
  have hsl : ∀ s p, (F s p).2 ∈ Icc (0 : ℝ) 1 ↔ p.2 ∈ Icc (0 : ℝ) 1 := fun s p => by rw [hsnd]
  have hd₁ := (contDiff_apply_one hF).differentiable (by simp)
  have hd₂ := (contDiff_symm_apply_one hG).differentiable (by simp)
  suffices hT : T.map (F 1) (contDiff_apply_one hF) (contDiff_symm_apply_one hG) (hends 1) (hsl 1) =
      T' by
    refine ⟨F, hF, hG, h0, ⟨ε / 2, by linarith, fun s p => hout s p⟩, ?_, fun p u v hp => ?_⟩
    · rw [← hT]; rfl
    · rw [← hT]
      simpa [map, pushforward, EndFixed.fderiv_symm_fderiv hd₁ hd₂] using hp
  refine IsTracedBy.ext (fun τ hτ => ?_) h'
  have := isTracedSlice_image T hd₁ hd₂ (hsnd 1) (fun i => differentiable_member hH i (0, τ))
    (h τ hτ)
  simp only [hcar _ τ hτ] at this
  by_cases hm : τ ∈ Icc ε (1 - ε)
  · simp only [hone τ hm] at this
    exact this
  · obtain ⟨σ, k, hk⟩ := hcol τ hτ hm (lam τ) (hlam' τ)
    exact isTracedSlice_reparam this σ k (fun i => differentiable_member hH i (lam τ, τ)) hk

omit hH hper hd hinj in
/-- Moving curves that start at a link and end at another, renumbered, trace a cobordism between
them. -/
theorem exists_isTracedBy {A B : Link} {c : Fin A.numComponents → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc : ∀ i, ContDiff ℝ ∞ (uncurry (c i))) (hper : ∀ i τ, Periodic (c i τ) 1)
    (hd : ∀ i τ t, deriv (c i τ) t ≠ 0)
    (hinj : ∀ i j τ t t', c i τ t = c j τ t' → i = j ∧ ∃ k : ℤ, t' = t + k)
    (h0 : ∀ i, c i 0 = A.curve i) (σ : Fin A.numComponents ≃ Fin B.numComponents)
    (k : Fin A.numComponents → CircleReparam)
    (h1 : ∀ i t, c i 1 t = B.curve (σ i) ((k i).toFun t)) :
    ∃ S : LinkCobordism A B, S.IsTracedBy c := by
  let H : Fin A.numComponents → (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun i z => c i (z.1.1 * z.1.2) z.2
  have hH : ∀ i, ContDiff ℝ ∞ (H i) := fun i => (hc i).comp
    (((contDiff_fst.comp contDiff_fst).mul (contDiff_snd.comp contDiff_fst)).prodMk contDiff_snd)
  obtain ⟨F, hF, hG, -, hsnd, -, hcar⟩ := exists_levelMotion hH (fun i p => hper i (p.1 * p.2))
    (fun i p t => hd i (p.1 * p.2) t) (fun i j p t t' => hinj i j (p.1 * p.2) t t')
    (lam := fun _ => 1) contDiff_const
    fun _ => ⟨zero_le_one, le_rfl⟩
  have he := (contDiff_apply_one hF).differentiable (by simp)
  have he' := (contDiff_symm_apply_one hG).differentiable (by simp)
  let pos : SpaceTime → SpaceTime → SpaceTime → Prop := fun q u v =>
    (product A).IsPositiveFrame ((F 1).symm q) (fderiv ℝ (F 1).symm q u) (fderiv ℝ (F 1).symm q v)
  have hsl : ∀ τ ∈ Icc (0 : ℝ) 1,
      IsTracedSlice (F 1 '' (product A).carrier) pos τ fun i => c i τ := fun τ hτ => by
    have := isTracedSlice_image (product A) he he' (hsnd 1) (τ := τ) (c := A.curve)
      (fun i => (A.smooth i).differentiable (by simp))
      (isSliceAt_product A hτ).isTracedSlice
    have key : ∀ i t, F 1 (A.curve i t, τ) = (c i τ t, τ) := fun i t => by
      have := hcar i τ hτ t
      simpa [H, h0] using this
    simpa only [key] using this
  have hslab : ∀ p, (F 1 p).2 ∈ Icc (0 : ℝ) 1 ↔ p.2 ∈ Icc (0 : ℝ) 1 := fun p => by rw [hsnd]
  have hA : IsTracedSlice (F 1 '' (product A).carrier) pos 0 A.curve := by
    have := hsl 0 ⟨le_rfl, zero_le_one⟩
    simp only [h0] at this
    exact this
  have hB : IsTracedSlice (F 1 '' (product A).carrier) pos 1 B.curve := by
    let S := (product A).pushforward (F 1) (contDiff_apply_one hF) (contDiff_symm_apply_one hG)
      hslab (K₀ := A) (K₁ := {
        numComponents := A.numComponents
        curve := fun i => c i 1
        smooth := fun i => (hc i).comp (contDiff_const.prodMk contDiff_id)
        periodic := fun i => hper i 1
        deriv_ne_zero := fun i => hd i 1
        eq_imp := fun i j s t h => hinj i j 1 s t h }) hA (hsl 1 ⟨zero_le_one, le_rfl⟩)
    refine isTracedSlice_reparam (T := S) (hsl 1 ⟨zero_le_one, le_rfl⟩) σ.symm
      (fun j => (k (σ.symm j)).symm)
      (fun i => ((hc i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
      fun j t => ?_
    simp [h1, CircleReparam.symm, CircleReparam.toFun_symm]
  exact ⟨(product A).pushforward (F 1) (contDiff_apply_one hF) (contDiff_symm_apply_one hG) hslab
    hA hB, hsl⟩

end LinkCobordism

end Canon

end
