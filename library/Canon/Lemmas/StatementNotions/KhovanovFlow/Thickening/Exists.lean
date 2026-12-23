/-
Tubular families of framings of a flow category have thickenings of one size.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.Thickening.Surjective

/-!
# Thickenings of a tubular family

Let a tubular family of framings of the flow category of a diagram on the cube be given.  If all
immersions of the family are injective between any two levels, then there are numbers `ε` and `R`
that are a thickening of all members of the family: every small `ε` will do, with every large `R`.

## Main results

* `StatementNotions.KhovanovFlow.IsTubular.eventually_exists_thickening`: the existence.
* `StatementNotions.KhovanovFlow.exists_thickening_of_le`: a thickening remains one when `ε` becomes
  smaller and `R` larger.
-/

universe u

open CategoryTheory Filter Topology

namespace StatementNotions.KhovanovFlow

variable {n N : ℕ} {d : Fin N → ℕ}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{u}}
  {g : FlowCategory F → ℕ}

/-- A neighbourhood of zero contains all vectors with small coordinates. -/
theorem eventually_box_subset {κ : Type*} [Fintype κ] {U : Set (κ → ℝ)} (hU : U ∈ 𝓝 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ b : κ → ℝ, (∀ k, |b k| ≤ ε) → b ∈ U := by
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  filter_upwards [Ioc_mem_nhdsGT hr] with ε hε b hb
  refine hrU (mem_closedBall_zero_iff.2 ?_)
  exact (pi_norm_le_iff_of_nonneg hr.le).2 fun k => (hb k).trans hε.2

/-- Numbers `ε` and `R` are a thickening of a framing if the tubes of the size `ε` lie in the box of
the size `R`, are embedded, and have nonnegative coordinates `rᵢ` that are zero only where those of
the immersion are zero. -/
theorem exists_thickening (I : FlowFraming (FlowCategory F) g d)
    (hg : ∀ x y : FlowCategory F, (x ⟶ y) → g x = g y + (dropped x.vertex y.vertex).card) {ε R : ℝ}
    (hε : 0 < ε) (hR : 0 < R)
    (hlt : ∀ ⦃x y : FlowCategory F⦄ (f : x ⟶ y) (b : (Σ i : Fin N, Fin (d i)) → ℝ), g y < g x →
      (∀ k, |b k| ≤ ε) → ∀ κ, |I.tube f b κ| < R)
    (hnonneg : ∀ ⦃x y : FlowCategory F⦄ (f : x ⟶ y) (b : (Σ i : Fin N, Fin (d i)) → ℝ), g y < g x →
      (∀ k, |b k| ≤ ε) → ∀ i : Fin N, 0 ≤ I.tube f b (.inl i) ∧
        (I.tube f b (.inl i) = 0 → I.immersion f (.inl i) = 0))
    (hinj : ∀ ⦃x y x' y' : FlowCategory F⦄ (f : x ⟶ y) (f' : x' ⟶ y')
      (b b' : (Σ i : Fin N, Fin (d i)) → ℝ), g x = g x' → g y = g y' → g y < g x →
        (∀ k, |b k| ≤ ε) → (∀ k, |b' k| ≤ ε) → I.tube f b = I.tube f' b' →
          (⟨x, y, f⟩ : Σ x y : FlowCategory F, x ⟶ y) = ⟨x', y', f'⟩ ∧
            ∀ k : Σ i : Fin N, Fin (d i), g y ≤ k.1 → k.1 < g x → b k = b' k) :
    ∃ T : I.Thickening, T.radius = ε ∧ T.bound = R := by
  refine ⟨⟨ε, R, hε, hR, hlt, hnonneg, hinj, fun x y f b hxy hb => ?_⟩, rfl, rfl⟩
  refine eventually_exists_tube_eq I hg hxy hε (fun f b hb => hnonneg f b hxy hb)
    (fun f f' b b' hb hb' h => ?_) f hb
  obtain ⟨h1, h2⟩ := hinj f f' _ _ rfl rfl hxy (abs_extendFrame_le hε.le hb)
    (abs_extendFrame_le hε.le hb') h
  refine ⟨eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h1).2)).2, funext fun k => ?_⟩
  have h3 := h2 k k.2.1 k.2.2
  rwa [extendFrame, extendFrame, dif_pos k.2, dif_pos k.2] at h3

/-- A thickening remains one when `ε` becomes smaller and `R` larger. -/
theorem exists_thickening_of_le {I : FlowFraming (FlowCategory F) g d}
    (hg : ∀ x y : FlowCategory F, (x ⟶ y) → g x = g y + (dropped x.vertex y.vertex).card)
    (T : I.Thickening) {ε R : ℝ} (hε : 0 < ε) (hεT : ε ≤ T.radius) (hR : T.bound ≤ R) :
    ∃ T' : I.Thickening, T'.radius = ε ∧ T'.bound = R :=
  exists_thickening I hg hε (T.bound_pos.trans_le hR)
    (fun _ _ f b hxy hb κ => (T.tube_lt f b hxy (fun k => (hb k).trans hεT) κ).trans_le hR)
    (fun _ _ f b hxy hb => T.tube_nonneg f b hxy fun k => (hb k).trans hεT)
    fun _ _ _ _ f f' b b' hx hy hxy hb hb' => T.tube_injective f f' b b' hx hy hxy
      (fun k => (hb k).trans hεT) fun k => (hb' k).trans hεT

/-- **Thickenings of a tubular family.**  If all members of a tubular family of framings are
injective between any two levels, then every small number `ε` with every large number `R` is a
thickening of all members of the family. -/
theorem IsTubular.eventually_exists_thickening {I : unitInterval → FlowFraming (FlowCategory F) g d}
    (hI : IsTubular I) (hg : ∀ x y : FlowCategory F, (x ⟶ y) →
      g x = g y + (dropped x.vertex y.vertex).card)
    (hemb : ∀ (t : unitInterval) (x y x' y' : FlowCategory F) (f : x ⟶ y) (f' : x' ⟶ y'),
      g x = g x' → g y = g y' → g y < g x → (I t).immersion f = (I t).immersion f' →
        (⟨x, y, f⟩ : Σ x y : FlowCategory F, x ⟶ y) = ⟨x', y', f'⟩) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ R in atTop, ∀ t, ∃ T : (I t).Thickening,
      T.radius = ε ∧ T.bound = R := by
  have hinj : ∀ x y : FlowCategory F, ∀ᶠ ε in 𝓝[>] (0 : ℝ), g y < g x →
      ∀ (t : unitInterval) (f : x ⟶ y) (x' y' : FlowCategory F) (f' : x' ⟶ y'), g x = g x' →
        g y = g y' → ∀ b b' : FrameIndex d (g y) (g x) → ℝ, (∀ k, |b k| ≤ ε) → (∀ k, |b' k| ≤ ε) →
          (I t).tube f (extendFrame b) = (I t).tube f' (extendFrame b') →
            (⟨x, y, f⟩ : Σ x y : FlowCategory F, x ⟶ y) = ⟨x', y', f'⟩ ∧ b = b' := by
    intro x y
    by_cases hxy : g y < g x
    · obtain ⟨U, hU, hU'⟩ := hI.exists_nhds_injective (l := g y) (m := g x)
        fun t x₁ y₁ x₂ y₂ f f' h₁ h₂ h₃ h₄ h => hemb t x₁ y₁ x₂ y₂ f f' (h₁.trans h₂.symm)
          (h₃.trans h₄.symm) (by rwa [h₁, h₃]) h
      filter_upwards [eventually_box_subset hU] with ε hε _ t f x' y' f' hx hy b b' hb hb' h
      exact hU' t x y x' y' f f' rfl hx.symm rfl hy.symm b (hε b hb) b' (hε b' hb') h
    · exact Eventually.of_forall fun ε h => absurd h hxy
  filter_upwards [self_mem_nhdsWithin, eventually_box_subset hI.eventually_nonneg,
    eventually_all.2 fun x => eventually_all.2 fun y => hinj x y] with ε hε hnonneg hinj
  filter_upwards [eventually_gt_atTop 0, hI.eventually_lt ε] with R hR hbound t
  refine exists_thickening (I t) hg hε hR (fun x y f b _ hb => hbound t x y f b hb)
    (fun x y f b _ hb => hnonneg b hb t x y f) fun x y x' y' f f' b b' hx hy hxy hb hb' h => ?_
  have h1 : ∀ b : (Σ i : Fin N, Fin (d i)) → ℝ, ∀ (z w : FlowCategory F) (e : z ⟶ w), g x = g z →
      g y = g w → (I t).tube e (extendFrame fun k : FrameIndex d (g y) (g x) => b k) =
        (I t).tube e b := by
    intro b z w e hz hw
    refine (I t).tube_congr e fun k hk hk' => ?_
    rw [extendFrame, dif_pos ⟨hw ▸ hk, hz ▸ hk'⟩]
  obtain ⟨h2, h3⟩ := hinj x y hxy t f x' y' f' hx hy (fun k => b k) (fun k => b' k)
    (fun k => hb k) (fun k => hb' k) (by rw [h1 b x y f rfl rfl, h1 b' x' y' f' hx hy, h])
  exact ⟨h2, fun k hk hk' => congrFun h3 ⟨k, hk, hk'⟩⟩

end StatementNotions.KhovanovFlow
