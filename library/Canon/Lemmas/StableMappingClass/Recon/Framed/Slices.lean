/-
Rigid slices over smaller balls, through every framed curve.
-/
import Canon.Lemmas.StableMappingClass.Recon.Framed.Fields
import Canon.Lemmas.StableMappingClass.Recon.Framed.Slice
import Canon.Lemmas.StableMappingClass.Recon.Gysin.Framed

/-!
# Framed rigid slices

A rigid slice stays one over a smaller ball round its centre.  So a framed curve is the centre of
a rigid slice with a holomorphic framing.

## Main results

* `StableMappingClass.Recon.IsRigidSlice.restrict`.
* `StableMappingClass.Recon.exists_framedSlice`.
-/

open Set Metric Filter Topology Function StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

variable {g n d : ℕ} {B : BallFamilyData g n d} {r : ℝ}

/-- The centre of a smaller ball round the centre. -/
theorem ballShift_centre (hr : 0 < r) (hsub : ball (0 : Fin d → ℂ) r ⊆ ball 0 1) :
    ballShift hr hsub (ballCentre d) = ballCentre d :=
  Subtype.ext (by simp [ballShift])

/-- The affine map of the ball onto a smaller one is open at every point. -/
theorem image_ballShift_mem_nhds {c : Fin d → ℂ} (hr : 0 < r) (hsub : ball c r ⊆ ball 0 1)
    {b : BallBase d} {V : Set (BallBase d)} (hV : V ∈ 𝓝 b) :
    ballShift hr hsub '' V ∈ 𝓝 (ballShift hr hsub b) := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  let A : (Fin d → ℂ) ≃ₜ (Fin d → ℂ) := (Homeomorph.smulOfNeZero (r : ℂ) hr0).trans
    (Homeomorph.addLeft c)
  have h : IsOpenEmbedding (fun b : BallBase d => A b) :=
    A.isOpenEmbedding.comp isOpen_ball.isOpenEmbedding_subtypeVal
  rw [nhds_subtype, mem_comap]
  refine ⟨_, h.isOpenMap.image_mem_nhds hV, ?_⟩
  rintro x ⟨y, hy, hyx⟩
  exact ⟨y, hy, Subtype.ext hyx⟩

/-- Over a smaller ball convergence of maps is that over the whole. -/
theorem tendsToMap_restrict_iff {c : Fin d → ℂ} (hr : 0 < r) (hsub : ball c r ⊆ ball 0 1)
    {α : Type*} {l : Filter α} {b b' : α → BallBase d} {b₀ b₀' : BallBase d}
    (e : ∀ k, (B.curve (ballShift hr hsub (b k))).carrier →
      (B.curve (ballShift hr hsub (b' k))).carrier)
    (f : (B.curve (ballShift hr hsub b₀)).carrier → (B.curve (ballShift hr hsub b₀')).carrier) :
    TendsToMap (B.restrict hr hsub) (B.restrict hr hsub) l (b := b) (b' := b') (b₀ := b₀)
        (b₀' := b₀') e f ↔
      TendsToMap B B l (b := fun k => ballShift hr hsub (b k))
        (b' := fun k => ballShift hr hsub (b' k)) (b₀ := ballShift hr hsub b₀)
        (b₀' := ballShift hr hsub b₀') e f := by
  have hemb : IsOpenEmbedding (Subtype.val : B.overBall c r → B.total) :=
    (B.overBall c r).2.isOpenEmbedding_subtypeVal
  refine ⟨fun h x V hV => ?_, fun h x V hV => ?_⟩
  · obtain ⟨N, hN, hev⟩ :=
      h x (Subtype.val ⁻¹' V) (hemb.continuous.continuousAt.preimage_mem_nhds hV)
    refine ⟨_, hemb.isOpenMap.image_mem_nhds hN, hev.mono fun k hk y hy => ?_⟩
    obtain ⟨z, hz, hzy⟩ := hy
    refine hk y ?_
    rwa [← show z = (B.restrict hr hsub).incl (b k) y from Subtype.ext hzy]
  · obtain ⟨N, hN, hev⟩ := h x (Subtype.val '' V) (hemb.isOpenMap.image_mem_nhds hV)
    refine ⟨Subtype.val ⁻¹' N, hemb.continuous.continuousAt.preimage_mem_nhds hN,
      hev.mono fun k hk y hy => ?_⟩
    obtain ⟨z, hz, hzy⟩ := hk y hy
    rwa [← show z = (B.restrict hr hsub).incl (b' k) (e k y) from Subtype.ext hzy]

/-- **A rigid slice stays rigid** over a smaller ball round its centre. -/
theorem IsRigidSlice.restrict {C : StableNodalCurve g n} (hB : IsRigidSlice B C) (hr : 0 < r)
    (hsub : ball (0 : Fin d → ℂ) r ⊆ ball 0 1) : IsRigidSlice (B.restrict hr hsub) C := by
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, ballShift hr hsub (ballCentre d) = c₀ := ⟨_, rfl⟩
  have hc : c₀ = ballCentre d := hc₀.symm.trans (ballShift_centre hr hsub)
  have hcont := continuous_ballShift hr hsub
  constructor
  · change Isomorphic (B.curve (ballShift hr hsub (ballCentre d))) C
    rw [ballShift_centre]
    exact hB.centre
  · intro V hV
    refine mem_of_superset (hB.nhds _ (ballShift_centre hr hsub ▸
      image_ballShift_mem_nhds hr hsub hV)) ?_
    rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨b, hb, rfl⟩
  · intro b b' e hb hb' he hid
    have key : ∀ c₀ : BallBase d, c₀ = ballCentre d → ∀ (p p' : ℕ → BallBase d)
        (e : ∀ k, RiemannSurface.Biholomorph (B.curve (p k)).carrier (B.curve (p' k)).carrier),
        Tendsto p atTop (𝓝 c₀) → Tendsto p' atTop (𝓝 c₀) →
        (∀ k, IsNodalIso (B.curve (p k)) (B.curve (p' k)) (e k)) →
        TendsToMap B B atTop (b₀ := c₀) (b₀' := c₀) (fun k => ⇑(e k).toEquiv) id →
        ∀ᶠ k in atTop, p k = p' k ∧ ∀ x, HEq ((e k).toEquiv x) x := by
      rintro _ rfl
      exact hB.rigid
    exact (key _ (ballShift_centre hr hsub) _ _ e ((hcont.tendsto _).comp hb)
      ((hcont.tendsto _).comp hb') he ((tendsToMap_restrict_iff hr hsub _ _).1 hid)).mono
        fun k hk => ⟨ballShift_injective hr hsub hk.1, hk.2⟩
  · intro γ hγ b hb
    have key : ∀ c₀ : BallBase d, c₀ = ballCentre d →
        ∀ γ : RiemannSurface.Biholomorph (B.curve c₀).carrier (B.curve c₀).carrier,
        IsNodalIso (B.curve c₀) (B.curve c₀) γ →
        ∀ p : ℕ → BallBase d, Tendsto p atTop (𝓝 c₀) →
          ∃ (φ : ℕ → ℕ) (p' : ℕ → BallBase d) (e : ∀ k, RiemannSurface.Biholomorph
              (B.curve (p (φ k))).carrier (B.curve (p' k)).carrier),
            StrictMono φ ∧ Tendsto p' atTop (𝓝 c₀) ∧
            (∀ k, IsNodalIso (B.curve (p (φ k))) (B.curve (p' k)) (e k)) ∧
            TendsToMap B B atTop (b₀ := c₀) (b₀' := c₀) (fun k => ⇑(e k).toEquiv) ⇑γ.toEquiv := by
      rintro _ rfl
      exact hB.extend
    obtain ⟨φ, p, e, hφ, hp, he, hl⟩ :=
      key _ (ballShift_centre hr hsub) γ hγ _ ((hcont.tendsto _).comp hb)
    obtain ⟨K, hK⟩ := eventually_atTop.1
      (hp.eventually (image_ballShift_mem_nhds hr hsub univ_mem))
    choose q _ hqp using fun k => hK (k + K) (Nat.le_add_left K k)
    have hs : StrictMono fun k => k + K := fun _ _ h => Nat.add_lt_add_right h K
    obtain ⟨p₁, hp₁, e₁, he₁, hl₁⟩ : ∃ p₁ : ℕ → BallBase d,
        p₁ = (fun k => ballShift hr hsub (q k)) ∧ ∃ e₁ : ∀ k, RiemannSurface.Biholomorph
          (B.curve (ballShift hr hsub (b (φ (k + K))))).carrier (B.curve (p₁ k)).carrier,
        (∀ k, IsNodalIso (B.curve (ballShift hr hsub (b (φ (k + K))))) (B.curve (p₁ k)) (e₁ k)) ∧
          TendsToMap B B atTop (b₀ := ballShift hr hsub (ballCentre d))
            (b₀' := ballShift hr hsub (ballCentre d)) (fun k => ⇑(e₁ k).toEquiv) ⇑γ.toEquiv := by
      refine ⟨fun k => p (k + K), funext fun k => (hqp k).symm, fun k => e (k + K),
        fun k => he _, fun x V hV => ?_⟩
      obtain ⟨N, hN, hev⟩ := hl x V hV
      exact ⟨N, hN, hs.tendsto_atTop.eventually hev⟩
    subst hp₁
    refine ⟨fun k => φ (k + K), q, e₁, hφ.comp hs, ?_, he₁, ?_⟩
    · refine tendsto_def.2 fun V hV => mem_of_superset ((hp.comp hs.tendsto_atTop)
        (image_ballShift_mem_nhds hr hsub hV)) fun k hk => ?_
      obtain ⟨y, hy, hyk⟩ := hk
      change q k ∈ V
      rwa [← ballShift_injective hr hsub (hyk.trans (hqp k).symm)]
    · exact (tendsToMap_restrict_iff (b := fun k => b (φ (k + K))) hr hsub _ _).2 hl₁
  · intro d' B' hB'
    obtain ⟨ρ, hρ, ψ, hψ, hψ0, hψm⟩ := hB.lift d' B' hB'
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    refine ⟨ρ, hρ, fun b => (r : ℂ)⁻¹ • ψ b, hψ.fun_const_smul _, by simp [hψ0], fun b hb hbρ => ?_⟩
    have hv : (ballShift hr hsub ⟨_, hb⟩ : Fin d → ℂ) = ψ b := by
      simp only [ballShift, zero_add, smul_inv_smul₀ hr0]
    have hb' : ψ b ∈ ball (0 : Fin d → ℂ) 1 := hv ▸ (ballShift hr hsub ⟨_, hb⟩).2
    refine Eq.trans ?_ (hψm b hb' hbρ)
    exact congrArg (fun c => StableNodalCurve.Moduli.mk (B.curve c)) (Subtype.ext hv)

/-- **A framed curve is the centre of a rigid slice** with a holomorphic framing. -/
theorem exists_framedSlice (hS : HasRigidSlices g n d) (x : FramedModuli g n) :
    ∃ (B : BallFamilyData g n d) (v : Framing B) (C : StableNodalCurve g n),
      v.IsHolomorphic ∧ IsRigidSlice B C ∧ v.classMap (ballCentre d) = x := by
  induction x using Quotient.inductionOn with | h X => ?_
  obtain ⟨B, hB⟩ := hS X.curve X.nodes_eq
  obtain ⟨r, hr, hsub, v, hv, -, -⟩ :=
    exists_isHolomorphic_framing B (ballCentre d) 1 fun _ => one_ne_zero
  obtain ⟨t, ht⟩ := FramedModuli.exists_smul_eq_of_forget_eq
    (x := v.classMap (ballCentre d)) (y := FramedModuli.mk X)
    (Moduli.mk_eq_mk_iff.2 (hB.restrict hr hsub).centre)
  exact ⟨_, v.scale t, _, hv.scale t, hB.restrict hr hsub, ht⟩

end StableMappingClass.Recon
