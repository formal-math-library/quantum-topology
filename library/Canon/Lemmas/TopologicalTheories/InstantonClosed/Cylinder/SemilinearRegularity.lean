/-
Bounded solutions of semilinear equations on the cylinder lie in every order.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.Regularity
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.SmoothComposition

/-!
# Semilinear regularity on the cylinder

The orders of a scale are the images of the powers of an injective operator `R`, and `As k t` is
the moving operator `A t` from the order `k + 1` to the order `k`.  A solution of
`v' + A v + G(t, v) + E v = g` in the order `k + 1` has a velocity which solves the linearised
equation in the order `k`.  There the derivative of `A` applied to `v` is a term of order zero in
the velocity and a term from the order above, since `v` is found from `A v` and `v` by operators
`T` and `U` which gain an order.  So linear regularity puts the velocity one order up, and then
`A v` and with it `v`.  No estimate of `G` is used beyond bounds of its derivatives in each order.

## Main results

* `FarTopology.InstantonClosed.Cylinder.IsBddSmooth.comp_time`: composition with a map that
  depends on the time.
* `FarTopology.InstantonClosed.Cylinder.exists_semilinear_succ`: the gain of one order.
* `FarTopology.InstantonClosed.Cylinder.exists_semilinear_smooth_lift`: smoothness in every order.
-/

open Set Filter Topology
open scoped RealInnerProductSpace BoundedContinuousFunction ContDiff

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

universe u

/-- **Composition in time**: a smooth map of the time and the position with derivatives bounded
while the position is bounded takes bounded smooth paths to bounded smooth paths. -/
theorem IsBddSmooth.comp_time {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {j : ℕ} {p : ℝ → X} (hp : IsBddSmooth j p)
    {Φ : ℝ × X → Y} (hΦ : ContDiff ℝ ∞ Φ)
    (hb : ∀ (l : ℕ) (r : ℝ), ∃ C, ∀ z : ℝ × X, ‖z.2‖ ≤ r → ‖iteratedFDeriv ℝ l Φ z‖ ≤ C) :
    IsBddSmooth j fun t => Φ (t, p t) := by
  obtain ⟨r, hr⟩ := hp.exists_bound
  obtain ⟨C, hC⟩ := hb 0 r
  have hbd : ∀ t, ‖Φ (t, p t)‖ ≤ C :=
    fun t => norm_iteratedFDeriv_zero.symm.trans_le (hC (t, p t) (hr t))
  induction j generalizing Y C with
  | zero => exact ⟨hΦ.continuous.comp (continuous_id.prodMk hp.continuous), C, hbd⟩
  | succ j ih =>
    obtain ⟨-, p', hd, hp'⟩ := id hp
    have hb' : ∀ (l : ℕ) (r : ℝ), ∃ C, ∀ z : ℝ × X, ‖z.2‖ ≤ r →
        ‖iteratedFDeriv ℝ l (fderiv ℝ Φ) z‖ ≤ C := fun l r =>
      (hb (l + 1) r).imp fun _ h z hz => norm_iteratedFDeriv_fderiv.trans_le (h z hz)
    obtain ⟨D, hD⟩ := hb' 0 r
    have h := ih hp.of_succ (hΦ.fderiv_right (by simp)) hb' D hD
      fun t => norm_iteratedFDeriv_zero.symm.trans_le (hD (t, p t) (hr t))
    refine ⟨⟨C, hbd⟩, _, fun t => ((hΦ.differentiable (by simp)) (t, p t)).hasFDerivAt
      |>.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hd t)), ?_⟩
    have e : (fun t => fderiv ℝ Φ (t, p t) ((1 : ℝ), p' t)) = fun t =>
        fderiv ℝ Φ (t, p t) (ContinuousLinearMap.inr ℝ ℝ X (p' t)) +
          ContinuousLinearMap.apply ℝ Y ((1 : ℝ), (0 : X)) (fderiv ℝ Φ (t, p t)) :=
      funext fun t => by
        rw [ContinuousLinearMap.apply_apply, ← map_add]
        simp
    rw [e]
    exact (h.clmApply (hp'.map _)).add (h.map _)

variable {S : Type*} {H : Type u} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {i : S →ₗ[ℝ] H} {A : ℝ → S →ₗ[ℝ] H} {R : H →L[ℝ] H}
  {k₀ : ℕ} {As T U E : ℕ → ℝ → H →L[ℝ] H} {g : ℕ → ℝ → H} {G : ℕ → ℝ × H → H}
  (hdense : DenseRange i) (hR : Function.Injective R) (hk₀ : 1 ≤ k₀)
  (hA : ∀ k, k = 0 ∨ k₀ ≤ k → ∀ t x φ, ⟪(R ^ k) (As k t x), i φ⟫ = ⟪(R ^ (k + 1)) x, A t φ⟫)
  (hAs : ∀ k, k = 0 ∨ k₀ ≤ k → ∀ j, IsBddSmooth j (As k))
  (hT : ∀ k, k₀ ≤ k → IsBddSmooth 0 (T k) ∧ IsBddSmooth 0 (U k))
  (hTR : ∀ k, k₀ ≤ k → ∀ t x, R (T (k + 1) t x) = T k t (R x) ∧ R (U (k + 1) t x) = U k t (R x))
  (hTU : ∀ k, k₀ ≤ k → ∀ t x, T k t (As k t x) + U k t (R x) = x)
  (hlift : ∀ k, k₀ ≤ k → ∀ B B' : ℝ →ᵇ (H →L[ℝ] H), (∀ t x, R (B' t x) = B t (R x)) →
    ∀ y f : ℝ →ᵇ H, IsWeakPath i A 0 (fun t => (R ^ k) (R (f t) - B t (y t)))
      (fun t => (R ^ k) (y t)) → ∃ y' : ℝ →ᵇ H, ∀ t, R (y' t) = y t)
  (hg : ∀ k, k₀ ≤ k → ∀ j, IsBddSmooth j (g k))
  (hgR : ∀ k, k₀ ≤ k → ∀ t, R (g (k + 1) t) = g k t)
  (hG : ∀ k, k₀ ≤ k → ContDiff ℝ ∞ (G k))
  (hGb : ∀ k, k₀ ≤ k → ∀ (l : ℕ) (r : ℝ), ∃ C, ∀ z : ℝ × H, ‖z.2‖ ≤ r →
    ‖iteratedFDeriv ℝ l (G k) z‖ ≤ C)
  (hGR : ∀ k, k₀ ≤ k → ∀ t x, R (G (k + 1) (t, x)) = G k (t, R x))
  (hE : ∀ k, k₀ ≤ k → ∀ j, IsBddSmooth j (E k))
  (hER : ∀ k, k₀ ≤ k → ∀ t x, R (E (k + 1) t x) = E k t (R x))

include hdense hR hk₀ hA hAs hT hTR hTU hlift hg hgR hG hGb hGR hE hER in
/-- **The gain of one order.**  A bounded solution in the order `k + 1` lies in the order
`k + 2`. -/
theorem exists_semilinear_succ {k : ℕ} (hk : k₀ ≤ k) {u : ℝ →ᵇ H}
    (hu : IsWeakPath i A 0 (fun t => (R ^ k) (g k t - G k (t, R (u t)) - E k t (R (u t))))
      fun t => (R ^ (k + 1)) (u t)) : ∃ x : ℝ →ᵇ H, ∀ t, R (x t) = u t := by
  have hk1 : k₀ ≤ k + 1 := hk.trans k.le_succ
  have hinj : ∀ m, Function.Injective (R ^ m : H →L[ℝ] H) := fun m => by
    induction m with
    | zero => exact fun a b h => h
    | succ m ih =>
      intro x y h
      rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp] at h
      exact ih (hR h)
  have hsucc : ∀ m x, (R ^ m) (R x) = (R ^ (m + 1)) x := fun m x => by
    rw [pow_succ, mul_apply_eq_comp]
  -- the operator in the orders
  have hAk : ∀ m, k₀ ≤ m → ∀ t x, As 0 t ((R ^ m) x) = (R ^ m) (As m t x) := fun m hm t x => by
    refine sub_eq_zero.1 (hdense.eq_zero_of_inner_left ℝ fun φ => ?_)
    have h := hA 0 (.inl rfl) t ((R ^ m) x) φ
    rw [pow_zero, one_apply_eq_self, zero_add, pow_one, ← mul_apply_eq_comp R, ← pow_succ'] at h
    rw [inner_sub_left, h, hA m (.inr hm), sub_self]
  obtain ⟨-, As0', hAs0', hAs0'c⟩ := hAs 0 (.inl rfl) 1
  choose As' hAs' hAs'c using fun m (hm : k₀ ≤ m) => (hAs m (.inr hm) 1).2
  have hAk' : ∀ m (hm : k₀ ≤ m) t x, As0' t ((R ^ m) x) = (R ^ m) (As' m hm t x) :=
    fun m hm t x => by
      have h1 := (ContinuousLinearMap.apply ℝ H ((R ^ m) x)).hasFDerivAt.comp_hasDerivAt t
        (hAs0' t)
      have h2 := (R ^ m).hasFDerivAt.comp_hasDerivAt t
        ((ContinuousLinearMap.apply ℝ H x).hasFDerivAt.comp_hasDerivAt t (hAs' m hm t))
      exact h1.unique (h2.congr_of_eventuallyEq (.of_eq (funext fun s => hAk m hm s x)))
  -- the path in the order below and its velocity
  set z := fun t => R (u t) with hz
  set F := fun t => g k t - G k (t, z t) - E k t (z t) with hF
  set F₁ := fun t => g (k + 1) t - G (k + 1) (t, u t) - E (k + 1) t (u t) with hF₁
  have hu0 : IsBddSmooth 0 (⇑u) := ⟨u.continuous, ‖u‖, u.norm_coe_le_norm⟩
  have hz0 : IsBddSmooth 0 z := hu0.map R
  have hFF : ∀ t, R (F₁ t) = F t := fun t => by
    simp only [hF, hF₁, hz, map_sub, hgR k hk, hGR k hk, hER k hk]
  set p := fun t => F t - As k t (u t) with hp
  have hF0 : IsBddSmooth 0 F :=
    ((hg k hk 0).sub (hz0.comp_time (hG k hk) (hGb k hk))).sub ((hE k hk 0).clmApply hz0)
  have hp0 : IsBddSmooth 0 p := hF0.sub ((hAs k (.inr hk) 0).clmApply hu0)
  have hzd : ∀ t, HasDerivAt z (p t) t :=
    hasDerivAt_of_weak hdense (hinj k) hp0.continuous fun φ t => by
      simp only [hz, hsucc]
      refine (hu φ t).congr_deriv ?_
      simp only [hp, hF, map_sub, inner_sub_left, hA k (.inr hk), Pi.zero_apply, zero_apply,
        inner_zero_left, sub_zero]
      rfl
  -- the equation of the velocity
  choose g' hg' hg'c using fun m (hm : k₀ ≤ m) => (hg m hm 1).2
  choose E' hE' hE'c using fun m (hm : k₀ ≤ m) => (hE m hm 1).2
  set D := fun m (x : ℝ → H) t => fderiv ℝ (G m) (t, x t) with hD
  have hD0 : ∀ m, k₀ ≤ m → ∀ {x : ℝ → H}, IsBddSmooth 0 x → IsBddSmooth 0 (D m x) :=
    fun m hm x hx => hx.comp_time ((hG m hm).fderiv_right (by simp)) fun l r =>
      (hGb m hm (l + 1) r).imp fun _ h w hw => norm_iteratedFDeriv_fderiv.trans_le (h w hw)
  have hDR : ∀ t a b, R (D (k + 1) u t (a, b)) = D k z t (a, R b) := fun t a b => by
    set P := (ContinuousLinearMap.fst ℝ ℝ H).prod (R ∘L ContinuousLinearMap.snd ℝ ℝ H)
    have h1 := R.hasFDerivAt.comp (t, u t)
      ((hG (k + 1) hk1).differentiable (by simp) (t, u t)).hasFDerivAt
    have h2 := ((hG k hk).differentiable (by simp) (P (t, u t))).hasFDerivAt.comp (t, u t)
      P.hasFDerivAt
    exact congrArg (fun L => L (a, b))
      (h1.unique (h2.congr_of_eventuallyEq (.of_eq (funext fun w => hGR k hk w.1 w.2))))
  set K := fun m (hm : k₀ ≤ m) t => As' m hm t ∘L T m t with hK
  set L := fun m (hm : k₀ ≤ m) t => As' m hm t ∘L U m t with hL
  have hAs'R : ∀ t x, R (As' (k + 1) hk1 t x) = As' k hk t (R x) := fun t x => hinj k (by
    rw [hsucc, ← hAk' (k + 1) hk1, ← hAk' k hk, hsucc])
  set B := fun t => D k z t ∘L ContinuousLinearMap.inr ℝ ℝ H + E k t - K k hk t with hB
  set B' := fun t => D (k + 1) u t ∘L ContinuousLinearMap.inr ℝ ℝ H + E (k + 1) t - K (k + 1) hk1 t
    with hB'
  set f := fun t => g' (k + 1) hk1 t - D (k + 1) u t (1, 0) - E' (k + 1) hk1 t (u t) -
    K (k + 1) hk1 t (F₁ t) - L (k + 1) hk1 t (u t) with hf
  have hcomp : ∀ {C C' : ℝ → H →L[ℝ] H}, IsBddSmooth 0 C → IsBddSmooth 0 C' →
      IsBddSmooth 0 fun t => C t ∘L C' t := fun hC hC' =>
    hC.bilinear hC' (ContinuousLinearMap.compL ℝ H H H)
  have hterm : ∀ m (hm : k₀ ≤ m) {x : ℝ → H}, IsBddSmooth 0 x →
      IsBddSmooth 0 fun t => D m x t ∘L ContinuousLinearMap.inr ℝ ℝ H + E m t - K m hm t :=
    fun m hm x hx => (((hD0 m hm hx).map
      ((ContinuousLinearMap.compL ℝ H (ℝ × H) H).flip (ContinuousLinearMap.inr ℝ ℝ H))).add
        (hE m hm 0)).sub (hcomp (hAs'c m hm) (hT m hm).1)
  have hu₁ : IsBddSmooth 0 F₁ :=
    ((hg (k + 1) hk1 0).sub (hu0.comp_time (hG _ hk1) (hGb _ hk1))).sub
      ((hE _ hk1 0).clmApply hu0)
  have hf0 : IsBddSmooth 0 f :=
    ((((hg'c _ hk1).sub ((hD0 _ hk1 hu0).map
      (ContinuousLinearMap.apply ℝ H ((1 : ℝ), (0 : H))))).sub
        ((hE'c _ hk1).clmApply hu0)).sub ((hcomp (hAs'c _ hk1) (hT _ hk1).1).clmApply hu₁)).sub
      ((hcomp (hAs'c _ hk1) (hT _ hk1).2).clmApply hu0)
  have hFd : ∀ t, HasDerivAt F
      (g' k hk t - D k z t (1, p t) - (E' k hk t (z t) + E k t (p t))) t := fun t =>
    ((hg' k hk t).sub ((((hG k hk).differentiable (by simp)) (t, z t)).hasFDerivAt.comp_hasDerivAt
      t ((hasDerivAt_id t).prodMk (hzd t)))).sub ((hE' k hk t).clm_apply (hzd t))
  have hAu : ∀ t, As k t (u t) = F t - p t := fun t => by simp [hp]
  have hweak : IsWeakPath i A 0 (fun t => (R ^ k) (R (f t) - B t (p t)))
      fun t => (R ^ k) (p t) := fun φ t => by
    have hpp : ∀ s, ⟪(R ^ k) (p s), i φ⟫ =
        ⟪(R ^ k) (F s), i φ⟫ - ⟪As 0 s ((R ^ (k - 1)) (z s)), i φ⟫ := fun s => by
      rw [hsucc, Nat.sub_add_cancel (hk₀.trans hk), hAk k hk, ← inner_sub_left, ← map_sub]
    simp only [hpp]
    have hg'R : g' k hk t = R (g' (k + 1) hk1 t) :=
      (hg' k hk t).unique
        ((R.hasFDerivAt.comp_hasDerivAt t (hg' (k + 1) hk1 t)).congr_of_eventuallyEq
        (.of_eq (funext fun s => (hgR k hk s).symm)))
    have hE'R : E' k hk t (z t) = R (E' (k + 1) hk1 t (u t)) :=
      ((ContinuousLinearMap.apply ℝ H (R (u t))).hasFDerivAt.comp_hasDerivAt t (hE' k hk t)).unique
        ((R.hasFDerivAt.comp_hasDerivAt t ((ContinuousLinearMap.apply ℝ H (u t)).hasFDerivAt
          |>.comp_hasDerivAt t (hE' (k + 1) hk1 t))).congr_of_eventuallyEq
            (.of_eq (funext fun s => (hER k hk s (u t)).symm)))
    have hLR : R (L (k + 1) hk1 t (u t)) = L k hk t (z t) := by
      simp only [hL, ContinuousLinearMap.comp_apply, hAs'R, (hTR k hk t _).2, hz]
    have hKR : R (K (k + 1) hk1 t (F₁ t)) = K k hk t (F t) := by
      simp only [hK, ContinuousLinearMap.comp_apply, hAs'R, (hTR k hk t _).1, hFF]
    have hu' : As' k hk t (u t) = K k hk t (F t - p t) + L k hk t (z t) := by
      simp only [hK, hL, ContinuousLinearMap.comp_apply, ← map_add, ← hAu, hz, hTU k hk]
    have h0 := ((R ^ k).hasFDerivAt.comp_hasDerivAt t (hFd t)).inner ℝ
      (hasDerivAt_const t (i φ))
    have h1 := ((hAs0' t).clm_apply ((R ^ (k - 1)).hasFDerivAt.comp_hasDerivAt t (hzd t))).inner ℝ
      (hasDerivAt_const t (i φ))
    refine (h0.sub h1).congr_deriv ?_
    simp only [inner_zero_right, zero_add, Function.comp_apply, inner_add_left,
      Pi.zero_apply, zero_apply, inner_zero_left, sub_zero]
    have h2 : As0' t ((R ^ (k - 1)) (z t)) = (R ^ k) (As' k hk t (u t)) := by
      rw [hsucc, Nat.sub_add_cancel (hk₀.trans hk), hAk' k hk]
    have h3 : ⟪As 0 t ((R ^ (k - 1)) (p t)), i φ⟫ = ⟪(R ^ k) (p t), A t φ⟫ := by
      have h := hA 0 (.inl rfl) t ((R ^ (k - 1)) (p t)) φ
      rwa [pow_zero, one_apply_eq_self, zero_add, pow_one, ← mul_apply_eq_comp R, ← pow_succ',
        Nat.sub_add_cancel (hk₀.trans hk)] at h
    rw [h2, h3, hu', show ((1 : ℝ), p t) = ((1 : ℝ), (0 : H)) +
      ContinuousLinearMap.inr ℝ ℝ H (p t) by simp]
    simp only [hB, hf, map_add, map_sub, inner_sub_left, inner_add_left, hg'R, hE'R, hLR, hKR,
      hDR, map_zero, sub_apply, add_apply, ContinuousLinearMap.comp_apply]
    ring
  obtain ⟨Cb, hCb⟩ := (hterm k hk hz0).exists_bound
  obtain ⟨Cb', hCb'⟩ := (hterm (k + 1) hk1 hu0).exists_bound
  obtain ⟨Cp, hCp⟩ := hp0.exists_bound
  obtain ⟨Cf, hCf⟩ := hf0.exists_bound
  obtain ⟨q, hq⟩ := hlift k hk
    (.ofNormedAddCommGroup B (hterm k hk hz0).continuous Cb hCb)
    (.ofNormedAddCommGroup B' (hterm (k + 1) hk1 hu0).continuous Cb' hCb')
    (fun t x => by
      show R (B' t x) = B t (R x)
      simp only [hB, hB', hK, map_add, map_sub, sub_apply, add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hDR, hER k hk, hAs'R,
        (hTR k hk t _).1])
    (.ofNormedAddCommGroup p hp0.continuous Cp hCp) (.ofNormedAddCommGroup f hf0.continuous Cf hCf)
    hweak
  -- the path one order up
  have hx : IsBddSmooth 0 fun t => T (k + 1) t (F₁ t - q t) + U (k + 1) t (u t) :=
    ((hT _ hk1).1.clmApply (hu₁.sub ⟨q.continuous, ‖q‖, q.norm_coe_le_norm⟩)).add
      ((hT _ hk1).2.clmApply hu0)
  obtain ⟨Cx, hCx⟩ := hx.exists_bound
  refine ⟨.ofNormedAddCommGroup _ hx.continuous Cx hCx, fun t => ?_⟩
  show R (T (k + 1) t (F₁ t - q t) + U (k + 1) t (u t)) = u t
  rw [map_add, (hTR k hk t _).1, (hTR k hk t _).2, map_sub, hFF, hq]
  show T k t (F t - p t) + _ = _
  rw [← hAu, hTU k hk]

include hdense hR hk₀ hA hAs hT hTR hTU hlift hg hgR hG hGb hGR hE hER in
/-- **Semilinear regularity**: a bounded solution of `v' + A v + G(t, v) + E v = g` in the order
`k₀ + 1`, with data in every order, is bounded smooth in every order. -/
theorem exists_semilinear_smooth_lift {u₀ : ℝ →ᵇ H}
    (hv : IsWeakPath i A 0
      (fun t => (R ^ k₀) (g k₀ t - G k₀ (t, R (u₀ t)) - E k₀ t (R (u₀ t))))
      fun t => (R ^ (k₀ + 1)) (u₀ t)) (n : ℕ) :
    ∃ u : ℝ → H, (∀ t, (R ^ n) (u t) = (R ^ (k₀ + 1)) (u₀ t)) ∧ ∀ j, IsBddSmooth j u := by
  have hinj : ∀ m, Function.Injective (R ^ m : H →L[ℝ] H) := fun m => by
    induction m with
    | zero => exact fun a b h => h
    | succ m ih =>
      intro x y h
      rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp] at h
      exact ih (hR h)
  have hsucc : ∀ m x, (R ^ m) (R x) = (R ^ (m + 1)) x := fun m x => by
    rw [pow_succ, mul_apply_eq_comp]
  -- every order
  have horder : ∀ k, k₀ ≤ k → ∃ u : ℝ →ᵇ H,
      (∀ t, (R ^ (k + 1)) (u t) = (R ^ (k₀ + 1)) (u₀ t)) ∧
      IsWeakPath i A 0 (fun t => (R ^ k) (g k t - G k (t, R (u t)) - E k t (R (u t))))
        fun t => (R ^ (k + 1)) (u t) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact ⟨u₀, fun t => rfl, hv⟩
    | succ k hk ih =>
      obtain ⟨u, hu, hue⟩ := ih
      obtain ⟨x, hx⟩ := exists_semilinear_succ hdense hR hk₀ hA hAs hT hTR hTU hlift hg hgR hG
        hGb hGR hE hER hk hue
      refine ⟨x, fun t => by rw [← hsucc, hx, hu], fun φ t => ?_⟩
      simp only [← hsucc _ (x _), hx]
      refine (hue φ t).congr_deriv ?_
      simp only [← hsucc, map_sub, hgR k hk, hGR k hk, hER k hk]
  -- derivatives in time
  have main : ∀ j k, k₀ ≤ k → ∃ u : ℝ → H,
      (∀ t, (R ^ (k + 1)) (u t) = (R ^ (k₀ + 1)) (u₀ t)) ∧ IsBddSmooth j u := by
    intro j
    induction j with
    | zero =>
      intro k hk
      obtain ⟨u, hu, -⟩ := horder k hk
      exact ⟨u, hu, u.continuous, ‖u‖, u.norm_coe_le_norm⟩
    | succ j ih =>
      intro k hk
      have hk1 : k₀ ≤ k + 1 := hk.trans k.le_succ
      obtain ⟨u, hu, hj⟩ := ih (k + 1) hk1
      obtain ⟨u', hu', hue⟩ := horder (k + 1) hk1
      obtain rfl : u = u' := funext fun t => hinj _ ((hu t).trans (hu' t).symm)
      have hz := hj.map R
      have hd := ((((hg _ hk1 j).sub (hz.comp_time (hG _ hk1) (hGb _ hk1))).sub
        ((hE _ hk1 j).clmApply hz)).sub ((hAs _ (.inr hk1) j).clmApply hj))
      exact ⟨fun t => R (u' t), fun t => by rw [hsucc, hu'], hz.exists_bound, _,
        hasDerivAt_of_weak hdense (hinj (k + 1)) hd.continuous fun φ t => by
          simp only [hsucc]
          refine (hue φ t).congr_deriv ?_
          simp only [map_sub, inner_sub_left, hA (k + 1) (.inr hk1), Pi.zero_apply, zero_apply,
            inner_zero_left, sub_zero], hd⟩
  obtain ⟨u, hu, -⟩ := main 0 (n + k₀) (Nat.le_add_left _ _)
  refine ⟨fun t => (R ^ (k₀ + 1)) (u t), fun t => ?_, fun j => ?_⟩
  · rw [← mul_apply_eq_comp, ← pow_add, ← hu t, add_assoc]
  · obtain ⟨u', hu', hj⟩ := main j (n + k₀) (Nat.le_add_left _ _)
    rw [show u = u' from funext fun t => hinj _ ((hu t).trans (hu' t).symm)]
    exact hj.map _

end FarTopology.InstantonClosed.Cylinder

end
