/-
Systems of curves with the same germs over a part of the surface: regular shadows, shadow
diagrams and half-twist numbers.
-/
import Canon.Lemmas.Skein.Fibred.ShadowUnique
import Canon.Lemmas.Skein.Fibred.TwistInvariance
import Canon.Lemmas.Skein.RelFibred.Collared
import Canon.Lemmas.Skein.RelFibred.Curves

/-!
# Systems of curves with the same germs over a part of the surface

Let `p : M → F` be a fibred map from an oriented three-manifold to a surface.  A relative framed
link is read on the surface through systems of germs of bands along closed curves and arcs, and
one link has many such systems: other parametrisations of its bands, closed band germs which
over an open set `Ω` of the surface are the link and close its strands up elsewhere, thin loops
inside its rectangles.  This file shows that what is read over `Ω` is the same for two systems
`g` and `g'` which over `Ω` have the same germs (`Skein.RelFibred.SameGermsOver`): the one is
regular over `Ω` if the other is, a shadow diagram of the one over `Ω` is a shadow diagram of
the other, they have the same half-twist numbers over the subsets of `Ω` and, if `Ω` is the
whole surface, the same values.

The germs of `g` are the germs of `g'` run through lengthwise and transversally by changes of
the parameters.  No smoothness of the systems is used: the velocity of a curve run through by a
change of the parameter with nonzero derivative is the velocity of the curve times this
derivative, whether the curve is differentiable or not
(`Skein.RelFibred.deriv_comp_of_deriv_ne_zero`).  At the end of an arc a germ of `g` is a germ
of `g'` on one side only.  The statements ask that no fibre chart sees an end of an arc of the
system to which a property is carried, as for closed band germs and for relative band germs,
whose ends lie over the boundary of the surface; elsewhere only the points of the centre lines
and their embeddedness are used.

## Main results

* `Skein.RelFibred.twistDet_eq_of_eventually_eq_comp`,
  `Skein.RelFibred.twistLift_eq_of_eventually_eq_comp`,
  `Skein.RelFibred.twistSign_eq_of_eventually_eq_comp`,
  `Skein.RelFibred.isVerticalAt_iff_of_eventually_eq_comp`: the twist function, the vertical
  points and their signs of a germ which is another germ run through with other parameters.
* `Skein.RelFibred.exists_forall_germ_cornerSet_of_eventually_eq_comp`: the marked corners at a
  crossing do not depend on the parameters of the two branches.
* `Skein.RelFibred.isRegularGermOnOver_true`, `Skein.RelFibred.isShadowDiagramOnOver_true`,
  `Skein.RelFibred.isHalfTwistNumberOnOver_true`, `Skein.IsBandGerm.isGermSystem`: for systems
  all of whose curves are closed the notions are those of `Skein.Fibred`.
* `Skein.RelFibred.GermsOver.isRegularGermOnOver`: regularity over `Ω` passes to a system whose
  germs over `Ω` are germs of the given system.
* `Skein.RelFibred.SameGermsOver.isShadowDiagramOnOver`: a shadow diagram over `Ω` of a system
  is a shadow diagram over `Ω` of every system with the same germs over `Ω`.
* `Skein.RelFibred.SameGermsOver.isHalfTwistNumberOnOver_iff`: two systems with the same germs
  over `Ω` have the same half-twist numbers over the subsets of `Ω`.
* `Skein.RelFibred.SameGermsOver.isValueOn_iff`: two systems with the same germs have the same
  values.
* `Skein.RelFibred.SameGermsOver.isRegularGermOver`,
  `Skein.RelFibred.SameGermsOver.isShadowDiagramOver`,
  `Skein.RelFibred.SameGermsOver.isHalfTwistNumberOver_iff`: the case of a closed band germ with
  the germs over `Ω` of a system of closed curves and arcs.
* `Skein.RelFibred.IsHalfTwistNumberOnOver.unique`,
  `Skein.RelFibred.IsHalfTwistNumberOn.exists_add_compl`: the half-twist number over a set is
  unique, and the half-twist number of a system is the sum of its half-twist numbers over a
  set and over the complement of the set.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred SurfaceDiagram Diagram Reidemeister

/-! ### A finite sum carried along a correspondence -/

/-- **Transport of a finite sum along a correspondence.**  Let a relation pair the points of a
finite set `V` with the points of a set `S`: every point of either has a partner in the other,
and no two points have a common partner.  Then `S` is finite, and a function on `V` is carried to
a function on `S` which takes equal values at partners and has the same sum. -/
theorem exists_finset_sum_eq_of_rel {α β A : Type*} [AddCommMonoid A] (V : Finset α) (σ : α → A)
    (S : Set β) (R : α → β → Prop) (hl : ∀ b ∈ S, ∃ a ∈ V, R a b) (hr : ∀ a ∈ V, ∃ b ∈ S, R a b)
    (hL : ∀ a₁ ∈ V, ∀ a₂ ∈ V, ∀ b, R a₁ b → R a₂ b → a₁ = a₂)
    (hR : ∀ a, ∀ b₁ ∈ S, ∀ b₂ ∈ S, R a b₁ → R a b₂ → b₁ = b₂) :
    ∃ (V' : Finset β) (σ' : β → A), (∀ b, b ∈ V' ↔ b ∈ S) ∧
      (∀ b ∈ V', ∀ a ∈ V, R a b → σ' b = σ a) ∧ ∑ a ∈ V, σ a = ∑ b ∈ V', σ' b := by
  classical
  choose f hfV hfR using hl
  have hinj : ∀ b₁ (h₁ : b₁ ∈ S) b₂ (h₂ : b₂ ∈ S), f b₁ h₁ = f b₂ h₂ → b₁ = b₂ :=
    fun b₁ h₁ b₂ h₂ h12 => hR (f b₁ h₁) b₁ h₁ b₂ h₂ (hfR b₁ h₁) (h12 ▸ hfR b₂ h₂)
  have hfin : S.Finite := by
    have : Finite S := Finite.of_injective (fun b : S => (⟨f b.1 b.2, hfV b.1 b.2⟩ : V))
      fun b₁ b₂ h12 => Subtype.ext (hinj _ b₁.2 _ b₂.2 (congrArg Subtype.val h12))
    exact Set.toFinite S
  refine ⟨hfin.toFinset, fun b => if hb : b ∈ S then σ (f b hb) else 0,
    fun b => hfin.mem_toFinset, fun b hb a ha hab => ?_, ?_⟩
  · have hb' := hfin.mem_toFinset.1 hb
    dsimp only
    rw [dif_pos hb']
    exact congrArg σ (hL _ (hfV b hb') a ha b (hfR b hb') hab)
  · symm
    refine Finset.sum_bij (fun b hb => f b (hfin.mem_toFinset.1 hb)) (fun b hb => hfV _ _)
      (fun b₁ h₁ b₂ h₂ h12 => hinj _ _ _ _ h12) (fun a ha => ?_)
      (fun b hb => dif_pos (hfin.mem_toFinset.1 hb))
    obtain ⟨b, hb, hab⟩ := hr a ha
    exact ⟨b, hfin.mem_toFinset.2 hb, hL _ (hfV b hb) a ha b (hfR b hb) hab⟩

/-! ### Derivatives under a change of the parameter -/

/-- **The velocity of a curve run through by a change of the parameter.**  If the change of the
parameter has a nonzero strict derivative, the velocity of the new curve is the velocity of the
old one times this derivative, whether the curve is differentiable or not. -/
theorem deriv_comp_of_deriv_ne_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℝ → V) {θ : ℝ → ℝ} {σ : ℝ} (hθ : HasStrictDerivAt θ (deriv θ σ) σ)
    (hne : deriv θ σ ≠ 0) : deriv (fun s => f (θ s)) σ = deriv θ σ • deriv f (θ σ) := by
  by_cases hf : DifferentiableAt ℝ f (θ σ)
  · exact (hf.hasDerivAt.scomp σ hθ.hasDerivAt).deriv
  · have h2 : ¬ DifferentiableAt ℝ (fun s => f (θ s)) σ := by
      intro hd
      refine hf ?_
      have hleft : hθ.localInverse θ (deriv θ σ) σ hne (θ σ) = σ :=
        (hθ.eventually_left_inverse hne).self_of_nhds
      have hcomp : DifferentiableAt ℝ
          ((fun s => f (θ s)) ∘ hθ.localInverse θ (deriv θ σ) σ hne) (θ σ) :=
        DifferentiableAt.comp (θ σ) (by rwa [hleft])
          (hθ.to_localInverse hne).hasDerivAt.differentiableAt
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [hθ.eventually_right_inverse hne] with y hy
      simp only [Function.comp_apply, hy]
    rw [deriv_zero_of_not_differentiableAt h2, deriv_zero_of_not_differentiableAt hf, smul_zero]

/-- The derivative of a product at a zero of the second factor, where the first factor is
differentiable and does not vanish: the second factor need not be differentiable. -/
theorem deriv_mul_of_eq_zero {c G : ℝ → ℝ} {σ : ℝ} (hc : DifferentiableAt ℝ c σ) (hc0 : c σ ≠ 0)
    (hG : G σ = 0) : deriv (fun s => c s * G s) σ = c σ * deriv G σ := by
  by_cases hd : DifferentiableAt ℝ G σ
  · have hmul : HasDerivAt (fun s => c s * G s) (deriv c σ * G σ + c σ * deriv G σ) σ :=
      hc.hasDerivAt.mul hd.hasDerivAt
    rw [hmul.deriv, hG, mul_zero, zero_add]
  · have h2 : ¬ DifferentiableAt ℝ (fun s => c s * G s) σ := by
      intro h
      refine hd ((h.div hc hc0).congr_of_eventuallyEq ?_)
      filter_upwards [hc.continuousAt.eventually_ne hc0] with s hs
      simp only [Pi.div_apply]
      field_simp
    rw [deriv_zero_of_not_differentiableAt h2, deriv_zero_of_not_differentiableAt hd, mul_zero]

/-! ### Corners under a change of the parameters of the branches -/

section Corners

variable {F : Type*} [TopologicalSpace F]

/-- There are no corners where the velocities of the two branches are linearly dependent. -/
theorem cornerSet_eq_empty {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₁ s₂ : ℝ}
    (h : planeDet (deriv γ₁ s₁) (deriv γ₂ s₂) = 0) (η : ℝ) : cornerSet e γ₁ γ₂ s₁ s₂ η = ∅ := by
  ext q
  simp [cornerSet, h]

/-- **The marked corners do not depend on the parameters of the branches.**  If a germ of a set
is the germ of all small corners at a crossing of two plane curves, it is also the germ of all
small corners of two curves which near the parameters of the crossing are the given curves run
through by changes of the parameter with nonzero strict derivatives.  The curves need not be
differentiable. -/
theorem exists_forall_germ_cornerSet_of_eventually_eq_comp
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {γ₁ γ₂ γ₁' γ₂' : ℝ → EuclideanSpace ℝ (Fin 2)} {θ₁ θ₂ : ℝ → ℝ} {s₁ s₂ : ℝ}
    (hθ₁ : HasStrictDerivAt θ₁ (deriv θ₁ s₁) s₁) (hθ₂ : HasStrictDerivAt θ₂ (deriv θ₂ s₂) s₂)
    (hd₁ : deriv θ₁ s₁ ≠ 0) (hd₂ : deriv θ₂ s₂ ≠ 0)
    (h₁ : ∀ᶠ u in 𝓝 s₁, γ₁' u = γ₁ (θ₁ u)) (h₂ : ∀ᶠ u in 𝓝 s₂, γ₂' u = γ₂ (θ₂ u)) {y : F}
    {m : Filter.Germ (𝓝 y) Prop} {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hm : ∀ η ∈ Ioo 0 η₀, m = ((fun q => q ∈ cornerSet e γ₁ γ₂ (θ₁ s₁) (θ₂ s₂) η : F → Prop) :
      Filter.Germ (𝓝 y) Prop)) :
    ∃ η₀' : ℝ, 0 < η₀' ∧ ∀ η ∈ Ioo 0 η₀',
      m = ((fun q => q ∈ cornerSet e γ₁' γ₂' s₁ s₂ η : F → Prop) : Filter.Germ (𝓝 y) Prop) := by
  obtain ⟨η₁, hη₁, hloc⟩ := exists_forall_cornerSet_eq_of_eventuallyEq e
    (γ₁ := γ₁') (γ₂ := γ₂') (γ₁' := fun u => γ₁ (θ₁ u)) (γ₂' := fun u => γ₂ (θ₂ u)) h₁ h₂
  have hhalf : η₀ / 2 ∈ Ioo 0 η₀ := ⟨half_pos hη₀, half_lt_self hη₀⟩
  by_cases hdiff : DifferentiableAt ℝ γ₁ (θ₁ s₁) ∧ DifferentiableAt ℝ γ₂ (θ₂ s₂)
  · obtain ⟨hfor, hrev⟩ := exists_cornerSet_subset_comp (e := e)
      (γ₁ := fun u => γ₁ (θ₁ u)) (γ₂ := fun u => γ₂ (θ₂ u)) (γ₁' := γ₁) (γ₂' := γ₂)
      (fun _ => rfl) (fun _ => rfl) hθ₁ hθ₂ hd₁ hd₂ hdiff.1 hdiff.2
    obtain ⟨η₂, hη₂, hsub₂⟩ := hfor (η₀ / 2) hhalf.1
    refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun η hη => ?_⟩
    obtain ⟨η₃, hη₃, hsub₃⟩ := hrev η hη.1
    rw [hloc η (hη.2.le.trans (min_le_left _ _))]
    exact germ_eq_of_subset_of_subset
      (hm (min η₃ (η₀ / 2)) ⟨lt_min hη₃ hhalf.1, (min_le_right _ _).trans_lt hhalf.2⟩)
      (hm (η₀ / 2) hhalf) ((cornerSet_mono e γ₁ γ₂ _ _ (min_le_left _ _)).trans hsub₃)
      ((cornerSet_mono e _ _ s₁ s₂ (hη.2.le.trans (min_le_right _ _))).trans hsub₂)
  · have hdet : planeDet (deriv γ₁ (θ₁ s₁)) (deriv γ₂ (θ₂ s₂)) = 0 := by
      rcases not_and_or.1 hdiff with h | h
      · rw [deriv_zero_of_not_differentiableAt h]
        simp [planeDet]
      · rw [deriv_zero_of_not_differentiableAt h]
        simp [planeDet]
    have hdet' : planeDet (deriv (fun u => γ₁ (θ₁ u)) s₁) (deriv (fun u => γ₂ (θ₂ u)) s₂) = 0 := by
      rw [deriv_comp_of_deriv_ne_zero γ₁ hθ₁ hd₁, deriv_comp_of_deriv_ne_zero γ₂ hθ₂ hd₂,
        planeDet_smul_left, planeDet_smul_right, hdet, mul_zero, mul_zero]
    refine ⟨η₁, hη₁, fun η hη => ?_⟩
    rw [hloc η hη.2.le, cornerSet_eq_empty hdet', hm (η₀ / 2) hhalf, cornerSet_eq_empty hdet]

end Corners

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-! ### Germs run through with other parameters -/

section Reparam

variable {p : M → F} {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → M} {N N' : ℕ} {g : Fin N → ℝ × ℝ → M}
  {g' : Fin N' → ℝ × ℝ → M} {x : Fin N} {x' : Fin N'} {θ φ : ℝ → ℝ} {σ : ℝ}

omit [TopologicalSpace M] in
/-- The twist function of a germ run through lengthwise and transversally by changes of the
parameters. -/
theorem twistDet_comp (g' : Fin N' → ℝ × ℝ → M) (x' : Fin N')
    (hθ : HasStrictDerivAt θ (deriv θ σ) σ) (hne : deriv θ σ ≠ 0)
    (hφ : HasStrictDerivAt φ (deriv φ 0) 0) (hφ' : deriv φ 0 ≠ 0) (hφ0 : φ 0 = 0) :
    twistDet p e (fun (_ : Fin 1) (q : ℝ × ℝ) => g' x' (θ q.1, φ q.2)) 0 σ =
      deriv θ σ * deriv φ 0 * twistDet p e g' x' (θ σ) := by
  unfold twistDet
  dsimp only
  rw [hφ0, deriv_comp_of_deriv_ne_zero (fun u => e (p (g' x' (u, 0)))) hθ hne,
    deriv_comp_of_deriv_ne_zero (fun t => e (p (g' x' (θ σ, t)))) hφ hφ', hφ0,
    planeDet_smul_left, planeDet_smul_right, mul_assoc]

omit [TopologicalSpace M] in
/-- The vertical component of the transverse derivative of a germ run through lengthwise and
transversally by changes of the parameters. -/
theorem twistLift_comp (g' : Fin N' → ℝ × ℝ → M) (x' : Fin N')
    (hθ : HasStrictDerivAt θ (deriv θ σ) σ) (hne : deriv θ σ ≠ 0)
    (hφ : HasStrictDerivAt φ (deriv φ 0) 0) (hφ' : deriv φ 0 ≠ 0) (hφ0 : φ 0 = 0) :
    twistLift p e ψ (fun (_ : Fin 1) (q : ℝ × ℝ) => g' x' (θ q.1, φ q.2)) 0 σ =
      deriv φ 0 * twistLift p e ψ g' x' (θ σ) := by
  unfold twistLift
  dsimp only
  rw [hφ0, deriv_comp_of_deriv_ne_zero (fun u => e (p (g' x' (u, 0)))) hθ hne,
    deriv_comp_of_deriv_ne_zero (fun u => chartHeight ψ (g' x' (u, 0))) hθ hne,
    deriv_comp_of_deriv_ne_zero (fun t => e (p (g' x' (θ σ, t)))) hφ hφ',
    deriv_comp_of_deriv_ne_zero (fun t => chartHeight ψ (g' x' (θ σ, t))) hφ hφ', hφ0]
  simp only [real_inner_smul_left, real_inner_smul_right, smul_eq_mul]
  rcases eq_or_ne (deriv (fun u => e (p (g' x' (u, 0)))) (θ σ)) 0 with h0 | h0
  · simp [h0]
  · have h1 := inner_self_ne_zero (𝕜 := ℝ).2 h0
    field_simp

omit [TopologicalSpace M] in
/-- The velocity of the shadow of the centre line of a germ which near a parameter is another
germ run through with other parameters. -/
theorem deriv_core_eq_of_eventually_eq_comp (hθ : HasStrictDerivAt θ (deriv θ σ) σ)
    (hne : deriv θ σ ≠ 0) (hφ0 : φ 0 = 0)
    (hev : ∀ᶠ s in 𝓝 σ, ∀ᶠ t in 𝓝 (0 : ℝ), g x (s, t) = g' x' (θ s, φ t)) :
    deriv (fun s => e (p (g x (s, 0)))) σ =
      deriv θ σ • deriv (fun s => e (p (g' x' (s, 0)))) (θ σ) := by
  rw [← deriv_comp_of_deriv_ne_zero _ hθ hne]
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [hev] with s hs
  rw [hs.self_of_nhds, hφ0]

omit [TopologicalSpace M] in
/-- The twist function of a germ which near a parameter is another germ run through with other
parameters. -/
theorem twistDet_eq_of_eventually_eq_comp (hθ : HasStrictDerivAt θ (deriv θ σ) σ)
    (hne : deriv θ σ ≠ 0) (hφ : HasStrictDerivAt φ (deriv φ 0) 0) (hφ' : deriv φ 0 ≠ 0)
    (hφ0 : φ 0 = 0)
    (hev : ∀ᶠ s in 𝓝 σ, ∀ᶠ t in 𝓝 (0 : ℝ), g x (s, t) = g' x' (θ s, φ t)) :
    twistDet p e g x σ = deriv θ σ * deriv φ 0 * twistDet p e g' x' (θ σ) := by
  rw [← twistDet_comp g' x' hθ hne hφ hφ' hφ0]
  exact twistDet_eq_of_eventually_eventually_eq hev

omit [TopologicalSpace M] in
/-- The twist function, at the parameters near a given one, of a germ which near this parameter
is another germ run through with other parameters. -/
theorem eventually_twistDet_eq_of_eventually_eq_comp (hθ : ContDiffAt ℝ ∞ θ σ)
    (hne : deriv θ σ ≠ 0) (hφ : HasStrictDerivAt φ (deriv φ 0) 0) (hφ' : deriv φ 0 ≠ 0)
    (hφ0 : φ 0 = 0)
    (hev : ∀ᶠ s in 𝓝 σ, ∀ᶠ t in 𝓝 (0 : ℝ), g x (s, t) = g' x' (θ s, φ t)) :
    ∀ᶠ s in 𝓝 σ, twistDet p e g x s = deriv θ s * deriv φ 0 * twistDet p e g' x' (θ s) := by
  have h2 : ContDiffAt ℝ 2 θ σ := hθ.of_le (by norm_cast)
  have hd : ContinuousAt (deriv θ) σ :=
    (h2.derivWithin (m := 1) (by norm_num)).continuousAt
  filter_upwards [h2.eventually (by simp), hd.eventually_ne hne, hev.eventually_nhds]
    with s hs hs' hs''
  exact twistDet_eq_of_eventually_eq_comp (hs.hasStrictDerivAt (by simp)) hs' hφ hφ' hφ0 hs''

omit [TopologicalSpace M] in
/-- The derivative of the twist function at a vertical point of a germ which near the parameter
is another germ run through with other parameters. -/
theorem deriv_twistDet_eq_of_eventually_eq_comp (hθ : ContDiffAt ℝ ∞ θ σ) (hne : deriv θ σ ≠ 0)
    (hφ : HasStrictDerivAt φ (deriv φ 0) 0) (hφ' : deriv φ 0 ≠ 0) (hφ0 : φ 0 = 0)
    (hev : ∀ᶠ s in 𝓝 σ, ∀ᶠ t in 𝓝 (0 : ℝ), g x (s, t) = g' x' (θ s, φ t))
    (h0 : twistDet p e g' x' (θ σ) = 0) :
    deriv (twistDet p e g x) σ =
      deriv θ σ * deriv φ 0 * (deriv θ σ * deriv (twistDet p e g' x') (θ σ)) := by
  have h2 : ContDiffAt ℝ 2 θ σ := hθ.of_le (by norm_cast)
  have hc : DifferentiableAt ℝ (fun s => deriv θ s * deriv φ 0) σ :=
    ((h2.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).mul_const _
  have h1 : twistDet p e g x =ᶠ[𝓝 σ]
      fun s => deriv θ s * deriv φ 0 * twistDet p e g' x' (θ s) :=
    eventually_twistDet_eq_of_eventually_eq_comp hθ hne hφ hφ' hφ0 hev
  rw [h1.deriv_eq, deriv_mul_of_eq_zero hc (mul_ne_zero hne hφ') h0,
    deriv_comp_of_deriv_ne_zero _ (h2.hasStrictDerivAt (by simp)) hne, smul_eq_mul]

omit [TopologicalSpace M] in
/-- The vertical component of the transverse derivative of a germ which near a parameter is
another germ run through with other parameters. -/
theorem twistLift_eq_of_eventually_eq_comp (hθ : HasStrictDerivAt θ (deriv θ σ) σ)
    (hne : deriv θ σ ≠ 0) (hφ : HasStrictDerivAt φ (deriv φ 0) 0) (hφ' : deriv φ 0 ≠ 0)
    (hφ0 : φ 0 = 0)
    (hev : ∀ᶠ s in 𝓝 σ, ∀ᶠ t in 𝓝 (0 : ℝ), g x (s, t) = g' x' (θ s, φ t)) :
    twistLift p e ψ g x σ = deriv φ 0 * twistLift p e ψ g' x' (θ σ) := by
  rw [← twistLift_comp g' x' hθ hne hφ hφ' hφ0]
  exact twistLift_eq_of_eventually_eventually_eq hev

omit [TopologicalSpace M] in
/-- **The sign of a vertical point does not depend on the parameters**: a germ which near a
parameter is another germ run through with other parameters has the sign of the other germ
there, if the other germ is vertical there. -/
theorem twistSign_eq_of_eventually_eq_comp (hθ : ContDiffAt ℝ ∞ θ σ) (hne : deriv θ σ ≠ 0)
    (hφ : HasStrictDerivAt φ (deriv φ 0) 0) (hφ' : deriv φ 0 ≠ 0) (hφ0 : φ 0 = 0)
    (hev : ∀ᶠ s in 𝓝 σ, ∀ᶠ t in 𝓝 (0 : ℝ), g x (s, t) = g' x' (θ s, φ t))
    (h0 : twistDet p e g' x' (θ σ) = 0) :
    twistSign p e ψ g x σ = twistSign p e ψ g' x' (θ σ) := by
  have hε1 : ((SignType.sign (deriv φ 0) : SignType) : ℤ) *
      ((SignType.sign (deriv φ 0) : SignType) : ℤ) = 1 := by
    rcases lt_or_gt_of_ne hφ' with hlt | hgt
    · rw [sign_neg hlt]
      rfl
    · rw [sign_pos hgt]
      rfl
  have h1 : deriv θ σ * deriv φ 0 * (deriv θ σ * deriv (twistDet p e g' x') (θ σ)) =
      deriv φ 0 * (deriv θ σ * deriv θ σ * deriv (twistDet p e g' x') (θ σ)) := by ring
  rw [twistSign, twistSign, twistLift_eq_of_eventually_eq_comp (hθ.hasStrictDerivAt (by simp))
    hne hφ hφ' hφ0 hev, deriv_twistDet_eq_of_eventually_eq_comp hθ hne hφ hφ' hφ0 hev h0, h1,
    sign_mul, sign_mul (deriv φ 0), sign_mul (deriv θ σ * deriv θ σ),
    sign_pos (mul_self_pos.2 hne), one_mul, SignType.coe_mul, SignType.coe_mul]
  linear_combination (-((SignType.sign (twistLift p e ψ g' x' (θ σ)) : SignType) : ℤ) *
    ((SignType.sign (deriv (twistDet p e g' x') (θ σ)) : SignType) : ℤ)) * hε1

/-- Being vertical at a parameter, for a germ which near the parameter is another germ run
through with other parameters. -/
theorem isVerticalAt_iff_of_eventually_eq_comp {o : Manifold.Orientation I M}
    (hθ : HasStrictDerivAt θ (deriv θ σ) σ) (hne : deriv θ σ ≠ 0)
    (hφ : HasStrictDerivAt φ (deriv φ 0) 0) (hφ' : deriv φ 0 ≠ 0) (hφ0 : φ 0 = 0)
    (hev : ∀ᶠ s in 𝓝 σ, ∀ᶠ t in 𝓝 (0 : ℝ), g x (s, t) = g' x' (θ s, φ t)) :
    IsVerticalAt o p g x σ ↔ IsVerticalAt o p g' x' (θ σ) := by
  have hpt : g x (σ, 0) = g' x' (θ σ, 0) := by
    rw [hev.self_of_nhds.self_of_nhds, hφ0]
  simp only [IsVerticalAt, hpt, twistDet_eq_of_eventually_eq_comp hθ hne hφ hφ' hφ0 hev,
    mul_eq_zero, hne, hφ', false_or]

end Reparam

/-! ### Parameters of a system of closed curves and arcs -/

section Param

variable {N : ℕ} {per : Fin N → Bool} {x y : Fin N} {s s' : ℝ}

/-- The parameters counted once are parameters. -/
theorem countWindow_subset_window (per : Fin N → Bool) (x : Fin N) :
    countWindow per x ⊆ window per x :=
  (countWindow_subset_Icc per x).trans (Icc_subset_window per x)

/-- Every parameter names the same point as a parameter counted once. -/
theorem exists_sameParam_mem_countWindow (hs : s ∈ window per x) :
    ∃ τ ∈ countWindow per x, SameParam per x x τ s := by
  by_cases hp : per x = true
  · refine ⟨Int.fract s, ?_, rfl, Or.inr ⟨hp, ⌊s⌋, (Int.fract_add_floor s).symm⟩⟩
    rw [countWindow, if_pos hp]
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  · refine ⟨s, ?_, sameParam_self per x s⟩
    rw [window, if_neg hp] at hs
    rwa [countWindow, if_neg hp]

/-- Two parameters counted once which name the same point are equal. -/
theorem SameParam.eq_of_mem_countWindow (h : SameParam per x y s s') (hs : s ∈ countWindow per x)
    (hs' : s' ∈ countWindow per y) : x = y ∧ s = s' := by
  obtain ⟨rfl, h | ⟨hp, k, rfl⟩⟩ := h
  · exact ⟨rfl, h.symm⟩
  · rw [countWindow, if_pos hp] at hs hs'
    have h1 : k < 1 := by exact_mod_cast (by linarith [hs.1, hs'.2] : (k : ℝ) < 1)
    have h2 : -1 < k := by exact_mod_cast (by linarith [hs.2, hs'.1] : (-1 : ℝ) < k)
    obtain rfl : k = 0 := by omega
    exact ⟨rfl, by simp⟩

variable {o : Manifold.Orientation I M} {p : M → F} {g : Fin N → ℝ × ℝ → M}

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- Two parameters which name the same point have the same point of the centre line, when the
closed curves of the system have period `1`. -/
theorem SameParam.core_eq (hper : ∀ x, per x = true → ∀ s t, g x (s + 1, t) = g x (s, t))
    (h : SameParam per x y s s') : g x (s, 0) = g y (s', 0) := by
  obtain ⟨rfl, rfl | ⟨hp, k, rfl⟩⟩ := h
  · rfl
  · exact (apply_add_int_of_periodic (hper x hp) k s 0).symm

/-- Two parameters which name the same point are vertical together, when the closed curves of
the system have period `1`. -/
theorem SameParam.isVerticalAt_iff (hper : ∀ x, per x = true → ∀ s t, g x (s + 1, t) = g x (s, t))
    (h : SameParam per x y s s') : IsVerticalAt o p g x s ↔ IsVerticalAt o p g y s' := by
  obtain ⟨rfl, rfl | ⟨hp, k, rfl⟩⟩ := h
  · rfl
  · exact (isVerticalAt_add_intCast x (hper x hp) k s).symm

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- Two parameters which name the same point have the same sign, when the closed curves of the
system have period `1`. -/
theorem SameParam.twistSign_eq (hper : ∀ x, per x = true → ∀ s t, g x (s + 1, t) = g x (s, t))
    (h : SameParam per x y s s') (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (ψ : EuclideanSpace ℝ (Fin 3) → M) : twistSign p e ψ g x s = twistSign p e ψ g y s' := by
  obtain ⟨rfl, rfl | ⟨hp, k, rfl⟩⟩ := h
  · rfl
  · exact (twistSign_add_intCast x (hper x hp) k s).symm

end Param

/-! ### Systems all of whose curves are closed -/

section AllClosed

variable {o : Manifold.Orientation I M} {p : M → F} {Q : Set F} {n : ℕ}

/-- Two parameters of a system of closed curves name the same point if they are parameters of
the same curve which differ by an integer. -/
theorem sameParam_true {i j : Fin n} {s s' : ℝ} :
    SameParam (fun _ : Fin n => true) i j s s' ↔ i = j ∧ ∃ k : ℤ, s' = s + k := by
  constructor
  · rintro ⟨rfl, rfl | ⟨-, k, rfl⟩⟩
    · exact ⟨rfl, 0, by simp⟩
    · exact ⟨rfl, k, rfl⟩
  · rintro ⟨rfl, k, rfl⟩
    exact ⟨rfl, Or.inr ⟨rfl, k, rfl⟩⟩

omit [IsManifold I ∞ M] in
/-- A closed band germ is a system of germs all of whose curves are closed. -/
theorem _root_.Skein.IsBandGerm.isGermSystem {g : Fin n → ℝ × ℝ → M} (hg : IsBandGerm I g) :
    IsGermSystem I g fun _ => true where
  periodic x _ := hg.2.1 x
  contMDiffAt x _ _ _ := (hg.1 x).contMDiffAt
  sameParam x y σ _ σ' _ h := sameParam_true.2 (hg.2.2.2.1 x y σ σ' h)
  isInteriorPoint x σ _ _ := hg.2.2.2.2 x σ

/-- For a system of closed curves, regularity over a set is the one of `Skein.Fibred`. -/
theorem isRegularGermOnOver_true {g : Fin n → ℝ × ℝ → M} :
    IsRegularGermOnOver o p g (fun _ => true) Q ↔ IsRegularGermOver o p g Q := by
  simp only [IsRegularGermOnOver, IsRegularOverOn, IsRegularGermOver, IsRegularOver,
    window_eq_univ, sameParam_true, mem_univ, forall_true_left]

/-- For a system of closed curves, the shadow diagrams over a set are the ones of
`Skein.Fibred`. -/
theorem isShadowDiagramOnOver_true [ChartedSpace (EuclideanHalfSpace 2) F]
    [IsManifold (𝓡∂ 2) ∞ F] {c : Fin n → ℝ → M} {B : Set F} {D : SurfaceDiagram B} :
    IsShadowDiagramOnOver o p c (fun _ => true) Q D ↔ IsShadowDiagramOver o p c Q D := by
  simp only [IsShadowDiagramOnOver, IsShadowDiagramOver, window_eq_univ, sameParam_true, mem_univ,
    forall_true_left, true_and]

/-- For a system of closed curves, the half-twist number over a set is the one of
`Skein.Fibred`. -/
theorem isHalfTwistNumberOnOver_true {g : Fin n → ℝ × ℝ → M} {h : ℤ} :
    IsHalfTwistNumberOnOver o p g (fun _ => true) Q h ↔ IsHalfTwistNumberOver o p g Q h := by
  simp [IsHalfTwistNumberOnOver, IsHalfTwistNumberOver, countWindow]

end AllClosed

/-! ### Systems of closed curves and arcs with the same germs -/

section General

variable {o : Manifold.Orientation I M} {p : M → F} {Ω K : Set F} {N N' : ℕ}
  {g : Fin N → ℝ × ℝ → M} {per : Fin N → Bool} {g' : Fin N' → ℝ × ℝ → M} {per' : Fin N' → Bool}

omit [TopologicalSpace M] [TopologicalSpace F] in
/-- A point over `Ω` of a centre line of a system whose germs over `Ω` are germs of the system
`g'` is a point of a centre line of `g'`. -/
theorem GermsOver.exists_core_eq (h : GermsOver p Ω g per g' per') {x : Fin N} {σ : ℝ}
    (hσ : σ ∈ window per x) (hΩ : p (g x (σ, 0)) ∈ Ω) :
    ∃ x', ∃ σ' ∈ window per' x', g x (σ, 0) = g' x' (σ', 0) := by
  obtain ⟨x', σ', hσ', θ, φ, -, -, rfl, -, -, hφ0, hev⟩ := h x σ hσ hΩ
  exact ⟨x', _, hσ', by rw [(hev.self_of_nhdsWithin hσ).self_of_nhds, hφ0]⟩

omit [TopologicalSpace M] [TopologicalSpace F] in
/-- A parameter over `Ω`, not an end of an arc, of a system whose germs over `Ω` are germs of
the system `g'`: near it the system is `g'` run through with other parameters, on both sides of
the parameter. -/
theorem GermsOver.exists_of_mem_nhds (h : GermsOver p Ω g per g' per') {x : Fin N} {σ : ℝ}
    (hσ : window per x ∈ 𝓝 σ) (hΩ : p (g x (σ, 0)) ∈ Ω) :
    ∃ (x' : Fin N') (θ φ : ℝ → ℝ), ContDiffAt ℝ ∞ θ σ ∧ deriv θ σ ≠ 0 ∧
      HasStrictDerivAt φ (deriv φ 0) 0 ∧ deriv φ 0 ≠ 0 ∧ φ 0 = 0 ∧ θ σ ∈ window per' x' ∧
      g x (σ, 0) = g' x' (θ σ, 0) ∧
      ∀ᶠ s in 𝓝 σ, ∀ᶠ t in 𝓝 (0 : ℝ), g x (s, t) = g' x' (θ s, φ t) := by
  obtain ⟨x', σ', hσ', θ, φ, hθ, hne, rfl, hφ, hφ', hφ0, hev⟩ :=
    h x σ (mem_of_mem_nhds hσ) hΩ
  rw [nhdsWithin_eq_nhds.2 hσ] at hev
  exact ⟨x', θ, φ, hθ, hne, hφ.hasStrictDerivAt (by simp), hφ', hφ0, hσ',
    by rw [hev.self_of_nhds.self_of_nhds, hφ0], hev⟩

/-- **Regularity passes to a system with the same germs.**  Let the germs over `Ω` of a system
`g` of germs of closed curves and arcs be germs of a system `g'` which is regular over `Ω`, and
let no fibre chart see an end of an arc of `g`.  Then `g` is regular over `Ω`. -/
theorem GermsOver.isRegularGermOnOver (h : GermsOver p Ω g per g' per')
    (hg : IsGermSystem I g per) (hg' : IsGermSystem I g' per')
    (hend : ∀ e ψ, IsFibreChart o p e ψ → ∀ x, ∀ σ ∈ window per x, p (g x (σ, 0)) ∈ e.source →
      window per x ∈ 𝓝 σ)
    (hreg : IsRegularGermOnOver o p g' per' Ω) : IsRegularGermOnOver o p g per Ω := by
  -- parameters of `g'` which name the same point come from parameters of `g` which do
  have key : ∀ {x y : Fin N} {s s' : ℝ} {x' y' : Fin N'} {σ σ' : ℝ}, s ∈ window per x →
      s' ∈ window per y → g x (s, 0) = g' x' (σ, 0) → g y (s', 0) = g' y' (σ', 0) →
      SameParam per' x' y' σ σ' → SameParam per x y s s' :=
    fun hs hs' h1 h2 hsp => hg.sameParam _ _ _ hs _ hs'
      (h1.trans ((hsp.core_eq hg'.periodic).trans h2.symm))
  refine ⟨⟨fun e ψ hψ x s hs hΩ hsrc => ?_, fun e ψ hψ x y s hs s' hs' hΩ hsrc heq hne => ?_,
    fun x y z s hs s' hs' s'' hs'' hΩ h12 h23 => ?_⟩, fun e ψ hψ x s hs hΩ hsrc h0 => ?_⟩
  · obtain ⟨x', θ, φ, hθ, hd, hφ, hφ', hφ0, hwin, hpt, hev⟩ :=
      h.exists_of_mem_nhds (hend e ψ hψ x s hs hsrc) hΩ
    simp only [hpt] at hsrc hΩ
    have h1 := hreg.1.1 e ψ hψ x' _ hwin hΩ hsrc
    simp only [deriv_core_eq_of_eventually_eq_comp (hθ.hasStrictDerivAt (by simp)) hd hφ0 hev]
    exact smul_ne_zero hd h1
  · have hΩ' : p (g y (s', 0)) ∈ Ω := heq ▸ hΩ
    have hsrc' : p (g y (s', 0)) ∈ e.source := heq ▸ hsrc
    obtain ⟨x', θ, φ, hθ, hd, hφ, hφ', hφ0, hwin, hpt, hev⟩ :=
      h.exists_of_mem_nhds (hend e ψ hψ x s hs hsrc) hΩ
    obtain ⟨y', θ₂, φ₂, hθ₂, hd₂, hφ₂, hφ₂', hφ₂0, hwin₂, hpt₂, hev₂⟩ :=
      h.exists_of_mem_nhds (hend e ψ hψ y s' hs' hsrc') hΩ'
    simp only [hpt, hpt₂] at hsrc heq hΩ
    have h1 := hreg.1.2.1 e ψ hψ x' y' _ hwin _ hwin₂ hΩ hsrc heq
      fun hsp => hne (key hs hs' hpt hpt₂ hsp)
    simp only [deriv_core_eq_of_eventually_eq_comp (hθ.hasStrictDerivAt (by simp)) hd hφ0 hev,
      deriv_core_eq_of_eventually_eq_comp (hθ₂.hasStrictDerivAt (by simp)) hd₂ hφ₂0 hev₂]
    rw [LinearIndependent.pair_iff] at h1 ⊢
    intro c d hcd
    rw [smul_smul, smul_smul] at hcd
    obtain ⟨hc, hd0⟩ := h1 _ _ hcd
    exact ⟨(mul_eq_zero.1 hc).resolve_right hd, (mul_eq_zero.1 hd0).resolve_right hd₂⟩
  · have hΩ' : p (g y (s', 0)) ∈ Ω := h12 ▸ hΩ
    have hΩ'' : p (g z (s'', 0)) ∈ Ω := h23 ▸ hΩ'
    obtain ⟨x', σ, hwin, hpt⟩ := h.exists_core_eq hs hΩ
    obtain ⟨y', σ₂, hwin₂, hpt₂⟩ := h.exists_core_eq hs' hΩ'
    obtain ⟨z', σ₃, hwin₃, hpt₃⟩ := h.exists_core_eq hs'' hΩ''
    simp only [hpt, hpt₂, hpt₃] at h12 h23 hΩ
    rcases hreg.1.2.2 x' y' z' _ hwin _ hwin₂ _ hwin₃ hΩ h12 h23 with hsp | hsp | hsp
    · exact Or.inl (key hs hs' hpt hpt₂ hsp)
    · exact Or.inr (Or.inl (key hs' hs'' hpt₂ hpt₃ hsp))
    · exact Or.inr (Or.inr (key hs hs'' hpt hpt₃ hsp))
  · obtain ⟨x', θ, φ, hθ, hd, hφ, hφ', hφ0, hwin, hpt, hev⟩ :=
      h.exists_of_mem_nhds (hend e ψ hψ x s hs hsrc) hΩ
    rw [hpt] at hsrc hΩ
    rw [twistDet_eq_of_eventually_eq_comp (hθ.hasStrictDerivAt (by simp)) hd hφ hφ' hφ0 hev]
      at h0
    have h0' : twistDet p e g' x' (θ s) = 0 :=
      (mul_eq_zero.1 h0).resolve_left (mul_ne_zero hd hφ')
    have h1 := hreg.2 e ψ hψ x' _ hwin hΩ hsrc h0'
    rw [deriv_twistDet_eq_of_eventually_eq_comp hθ hd hφ hφ' hφ0 hev h0']
    exact mul_ne_zero (mul_ne_zero hd hφ') (mul_ne_zero hd h1)

/-- A regular system of germs is regular over every subset of the surface. -/
theorem IsRegularGermOn.isRegularGermOnOver (h : IsRegularGermOn o p g per) (Q : Set F) :
    IsRegularGermOnOver o p g per Q :=
  ⟨⟨fun e ψ hψ x s hs _ hsrc => h.1.1 e ψ hψ x s hs (mem_univ _) hsrc,
    fun e ψ hψ x y s hs s' hs' _ hsrc heq hne =>
      h.1.2.1 e ψ hψ x y s hs s' hs' (mem_univ _) hsrc heq hne,
    fun x y z s hs s' hs' s'' hs'' _ h12 h23 =>
      h.1.2.2 x y z s hs s' hs' s'' hs'' (mem_univ _) h12 h23⟩,
    fun e ψ hψ x s hs _ hsrc h0 => h.2 e ψ hψ x s hs hsrc h0⟩

/-- **A shadow diagram over a part of the surface is a shadow diagram of every system with the
same germs there.**  Let the systems `g` and `g'` of germs of closed curves and arcs have the
same germs over `Ω`, and let no fibre chart see an end of an arc of `g`.  Then a shadow diagram
of `g'` over `Ω` is a shadow diagram of `g` over `Ω`. -/
theorem SameGermsOver.isShadowDiagramOnOver [ChartedSpace (EuclideanHalfSpace 2) F]
    [IsManifold (𝓡∂ 2) ∞ F] (h : SameGermsOver p Ω g per g' per') (hg : IsGermSystem I g per)
    (hg' : IsGermSystem I g' per')
    (hend : ∀ e ψ, IsFibreChart o p e ψ → ∀ x, ∀ σ ∈ window per x, p (g x (σ, 0)) ∈ e.source →
      window per x ∈ 𝓝 σ) {B : Set F} {D : SurfaceDiagram B}
    (hD : IsShadowDiagramOnOver o p (fun x s => g' x (s, 0)) per' Ω D) :
    IsShadowDiagramOnOver o p (fun x s => g x (s, 0)) per Ω D := by
  refine ⟨?_, fun e ψ hψ x y s hs s' hs' heq hsrc hΩ hne hlt => ?_⟩
  · rw [hD.1]
    ext z
    constructor
    · rintro ⟨⟨x', σ', hσ', rfl⟩, hz⟩
      obtain ⟨x, σ, hσ, hpt⟩ := h.2.exists_core_eq hσ' hz
      exact ⟨⟨x, σ, hσ, congrArg p hpt.symm⟩, hz⟩
    · rintro ⟨⟨x, σ, hσ, rfl⟩, hz⟩
      obtain ⟨x', σ', hσ', hpt⟩ := h.1.exists_core_eq hσ hz
      exact ⟨⟨x', σ', hσ', congrArg p hpt.symm⟩, hz⟩
  · dsimp only at heq hsrc hlt hΩ ⊢
    have hΩ' : p (g y (s', 0)) ∈ Ω := heq ▸ hΩ
    have hsrc' : p (g y (s', 0)) ∈ e.source := heq ▸ hsrc
    obtain ⟨x', θ, φ, hθ, hd, hφ, hφ', hφ0, hwin, hpt, hev⟩ :=
      h.1.exists_of_mem_nhds (hend e ψ hψ x s hs hsrc) hΩ
    obtain ⟨y', θ₂, φ₂, hθ₂, hd₂, hφ₂, hφ₂', hφ₂0, hwin₂, hpt₂, hev₂⟩ :=
      h.1.exists_of_mem_nhds (hend e ψ hψ y s' hs' hsrc') hΩ'
    rw [hpt₂] at heq hlt
    rw [hpt] at heq hsrc hlt hΩ ⊢
    obtain ⟨η₀, hη₀, hm⟩ := hD.2 e ψ hψ x' y' _ hwin _ hwin₂ heq hsrc hΩ
      (fun hsp => hne (hg.sameParam _ _ _ hs _ hs'
        (hpt.trans ((hsp.core_eq hg'.periodic).trans hpt₂.symm)))) hlt
    exact exists_forall_germ_cornerSet_of_eventually_eq_comp (hθ.hasStrictDerivAt (by simp))
      (hθ₂.hasStrictDerivAt (by simp)) hd hd₂
      (hev.mono fun u hu => by rw [hu.self_of_nhds, hφ0])
      (hev₂.mono fun u hu => by rw [hu.self_of_nhds, hφ₂0]) hη₀ hm

/-- A parameter over `Ω`, not an end of an arc, of a system whose germs over `Ω` are germs of
the system `g'` names a point of `g'` at a parameter counted once: the point is the same, the
one is vertical if and only if the other is, and the signs are the same in every chart in which
the twist function vanishes there. -/
theorem GermsOver.exists_mem_countWindow (h : GermsOver p Ω g per g' per')
    (hper' : ∀ x, per' x = true → ∀ s t, g' x (s + 1, t) = g' x (s, t)) {x : Fin N} {s : ℝ}
    (hs : window per x ∈ 𝓝 s) (hΩ : p (g x (s, 0)) ∈ Ω) :
    ∃ (x' : Fin N') (τ : ℝ), τ ∈ countWindow per' x' ∧ g x (s, 0) = g' x' (τ, 0) ∧
      (IsVerticalAt o p g x s ↔ IsVerticalAt o p g' x' τ) ∧
      ∀ (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
        (ψ : EuclideanSpace ℝ (Fin 3) → M), twistDet p e g x s = 0 →
        twistSign p e ψ g x s = twistSign p e ψ g' x' τ := by
  obtain ⟨x', θ, φ, hθ, hd, hφ, hφ', hφ0, hwin, hpt, hev⟩ := h.exists_of_mem_nhds hs hΩ
  obtain ⟨τ, hτ, hsp⟩ := exists_sameParam_mem_countWindow hwin
  have hθ' := hθ.hasStrictDerivAt (by simp)
  refine ⟨x', τ, hτ, hpt.trans (hsp.core_eq hper').symm,
    (isVerticalAt_iff_of_eventually_eq_comp hθ' hd hφ hφ' hφ0 hev).trans
      (hsp.isVerticalAt_iff hper').symm, fun e ψ h0 => ?_⟩
  rw [twistDet_eq_of_eventually_eq_comp hθ' hd hφ hφ' hφ0 hev] at h0
  rw [twistSign_eq_of_eventually_eq_comp hθ hd hφ hφ' hφ0 hev
    ((mul_eq_zero.1 h0).resolve_left (mul_ne_zero hd hφ')), hsp.twistSign_eq hper']

/-- **Two systems with the same germs over a part of the surface have the same half-twist
numbers over every subset of this part.**  Let the systems `g` and `g'` of germs of closed
curves and arcs have the same germs over `Ω`, let no fibre chart see an end of an arc of `g'`,
and let the twist function of `g'` vanish at its vertical points in every fibre chart.  Then
`g` and `g'` have the same half-twist numbers over the subsets of `Ω`. -/
theorem SameGermsOver.isHalfTwistNumberOnOver_iff (hS : SameGermsOver p Ω g per g' per')
    (hg : IsGermSystem I g per) (hg' : IsGermSystem I g' per')
    (hend' : ∀ e ψ, IsFibreChart o p e ψ → ∀ x, ∀ σ ∈ window per' x,
      p (g' x (σ, 0)) ∈ e.source → window per' x ∈ 𝓝 σ)
    (hvert' : ∀ e ψ, IsFibreChart o p e ψ → ∀ x, ∀ σ ∈ window per' x,
      p (g' x (σ, 0)) ∈ e.source → IsVerticalAt o p g' x σ → twistDet p e g' x σ = 0)
    (hK : K ⊆ Ω) {h : ℤ} :
    IsHalfTwistNumberOnOver o p g per K h ↔ IsHalfTwistNumberOnOver o p g' per' K h := by
  have hper := hg.periodic
  have hper' := hg'.periodic
  have hinj := hg.sameParam
  have hinj' := hg'.sameParam
  -- the points of the two systems which are counted
  set S : Set (Fin N × ℝ) := {x | x.2 ∈ countWindow per x.1 ∧ IsVerticalAt o p g x.1 x.2 ∧
    p (g x.1 (x.2, 0)) ∈ K} with hSdef
  set S' : Set (Fin N' × ℝ) := {y | y.2 ∈ countWindow per' y.1 ∧ IsVerticalAt o p g' y.1 y.2 ∧
    p (g' y.1 (y.2, 0)) ∈ K} with hS'def
  -- partners: the same point of `M`, with the same sign in every fibre chart at the point
  set R : Fin N × ℝ → Fin N' × ℝ → Prop := fun x y => g x.1 (x.2, 0) = g' y.1 (y.2, 0) ∧
    ∀ e ψ, IsFibreChart o p e ψ → p (g' y.1 (y.2, 0)) ∈ e.source →
      twistSign p e ψ g x.1 x.2 = twistSign p e ψ g' y.1 y.2 with hRdef
  -- a parameter of `g'` over `K`, in the domain of a fibre chart, and its partner
  have key : ∀ (y : Fin N') (s : ℝ), s ∈ window per' y → p (g' y (s, 0)) ∈ K →
      (∃ e ψ, IsFibreChart o p e ψ ∧ p (g' y (s, 0)) ∈ e.source) → ∃ (x : Fin N) (τ : ℝ),
      τ ∈ countWindow per x ∧ g' y (s, 0) = g x (τ, 0) ∧
      (IsVerticalAt o p g' y s ↔ IsVerticalAt o p g x τ) ∧
      (IsVerticalAt o p g' y s → ∀ e ψ, IsFibreChart o p e ψ → p (g' y (s, 0)) ∈ e.source →
        twistSign p e ψ g x τ = twistSign p e ψ g' y s) := by
    rintro y s hs hsK ⟨e₀, ψ₀, hψ₀, hsrc₀⟩
    obtain ⟨x, τ, hτ, hpt, hvert, hsign⟩ := hS.2.exists_mem_countWindow (o := o) hper
      (hend' e₀ ψ₀ hψ₀ y s hs hsrc₀) (hK hsK)
    exact ⟨x, τ, hτ, hpt, hvert, fun hv e ψ hψ hsrc =>
      (hsign e ψ (hvert' e ψ hψ y s hs hsrc hv)).symm⟩
  have hl : ∀ y ∈ S', ∃ x ∈ S, R x y := by
    rintro y ⟨hc, hv, hyK⟩
    obtain ⟨e₀, ψ₀, hψ₀, hsrc₀, -⟩ := id hv
    obtain ⟨x, τ, hτ, hpt, hvert, hsign⟩ := key y.1 y.2 (countWindow_subset_window per' y.1 hc)
      hyK ⟨e₀, ψ₀, hψ₀, hsrc₀⟩
    exact ⟨(x, τ), ⟨hτ, hvert.1 hv, hpt ▸ hyK⟩, hpt.symm, hsign hv⟩
  have hr : ∀ x ∈ S, ∃ y ∈ S', R x y := by
    rintro x ⟨hc, hv, hxK⟩
    have hwin := countWindow_subset_window per x.1 hc
    obtain ⟨y, σ', hσ', hpt₀⟩ := hS.1.exists_core_eq hwin (hK hxK)
    obtain ⟨τ', hτ', hsp⟩ := exists_sameParam_mem_countWindow hσ'
    have hpt : g x.1 (x.2, 0) = g' y (τ', 0) := hpt₀.trans (hsp.core_eq hper').symm
    have hyK : p (g' y (τ', 0)) ∈ K := hpt ▸ hxK
    obtain ⟨e₀, ψ₀, hψ₀, hsrc₀, -⟩ := id hv
    obtain ⟨x₂, τ, hτ, hpt₂, hvert, hsign⟩ := key y τ' (countWindow_subset_window per' y hτ') hyK
      ⟨e₀, ψ₀, hψ₀, hpt ▸ hsrc₀⟩
    obtain ⟨h1, h2⟩ := (hinj x₂ x.1 τ (countWindow_subset_window per x₂ hτ) x.2 hwin
      (hpt₂.symm.trans hpt.symm)).eq_of_mem_countWindow hτ hc
    subst h1 h2
    exact ⟨(y, τ'), ⟨hτ', hvert.2 hv, hyK⟩, hpt, hsign (hvert.2 hv)⟩
  have hL : ∀ x₁ ∈ S, ∀ x₂ ∈ S, ∀ y, R x₁ y → R x₂ y → x₁ = x₂ := by
    intro x₁ hx₁ x₂ hx₂ y h₁ h₂
    obtain ⟨h3, h4⟩ := (hinj _ _ _ (countWindow_subset_window per _ hx₁.1) _
      (countWindow_subset_window per _ hx₂.1) (h₁.1.trans h₂.1.symm)).eq_of_mem_countWindow
        hx₁.1 hx₂.1
    exact Prod.ext h3 h4
  have hR : ∀ x, ∀ y₁ ∈ S', ∀ y₂ ∈ S', R x y₁ → R x y₂ → y₁ = y₂ := by
    intro x y₁ hy₁ y₂ hy₂ h₁ h₂
    obtain ⟨h3, h4⟩ := (hinj' _ _ _ (countWindow_subset_window per' _ hy₁.1) _
      (countWindow_subset_window per' _ hy₂.1) (h₁.1.symm.trans h₂.1)).eq_of_mem_countWindow
        hy₁.1 hy₂.1
    exact Prod.ext h3 h4
  constructor
  · rintro ⟨V, σ, hV, hσ, rfl⟩
    have hVS : ∀ x, x ∈ V ↔ x ∈ S := hV
    obtain ⟨V', σ', hV', hσ', hsum⟩ := exists_finset_sum_eq_of_rel V σ S' R
      (fun y hy => by simpa only [hVS] using hl y hy) (fun x hx => hr x ((hVS x).1 hx))
      (fun x₁ hx₁ x₂ hx₂ => hL x₁ ((hVS x₁).1 hx₁) x₂ ((hVS x₂).1 hx₂)) hR
    refine ⟨V', σ', hV', fun y hy e ψ hψ hsrc => ?_, hsum⟩
    obtain ⟨x, hx, hxy⟩ := hl y ((hV' y).1 hy)
    rw [hσ' y hy x ((hVS x).2 hx) hxy, hσ x ((hVS x).2 hx) e ψ hψ (hxy.1 ▸ hsrc),
      hxy.2 e ψ hψ hsrc]
  · rintro ⟨V', σ', hV', hσ', rfl⟩
    have hVS : ∀ y, y ∈ V' ↔ y ∈ S' := hV'
    obtain ⟨V, σ, hV, hσ, hsum⟩ := exists_finset_sum_eq_of_rel V' σ' S (fun y x => R x y)
      (fun x hx => by simpa only [hVS] using hr x hx) (fun y hy => hl y ((hVS y).1 hy))
      (fun y₁ hy₁ y₂ hy₂ x => hR x y₁ ((hVS y₁).1 hy₁) y₂ ((hVS y₂).1 hy₂))
      (fun y x₁ hx₁ x₂ hx₂ => hL x₁ hx₁ x₂ hx₂ y)
    refine ⟨V, σ, hV, fun x hx e ψ hψ hsrc => ?_, hsum⟩
    obtain ⟨y, hy, hxy⟩ := hr x ((hV x).1 hx)
    have hsrc' : p (g' y.1 (y.2, 0)) ∈ e.source := hxy.1 ▸ hsrc
    rw [hσ x hx y ((hVS y).2 hy) hxy, hσ' y ((hVS y).2 hy) e ψ hψ hsrc', hxy.2 e ψ hψ hsrc']

/-- **Two systems with the same germs have the same values.**  Let the systems `g` and `g'` of
germs of closed curves and arcs have the same germs, let no fibre chart see an end of an arc of
either, and let the twist function of `g'` vanish at its vertical points in every fibre chart.
Then the values of `g` are the values of `g'`. -/
theorem SameGermsOver.isValueOn_iff [ChartedSpace (EuclideanHalfSpace 2) F]
    [IsManifold (𝓡∂ 2) ∞ F] {R : Type*} [CommRing R] {A : Rˣ} {T : Set F → Prop}
    (h : SameGermsOver p univ g per g' per') (hg : IsGermSystem I g per)
    (hg' : IsGermSystem I g' per')
    (hend : ∀ e ψ, IsFibreChart o p e ψ → ∀ x, ∀ σ ∈ window per x, p (g x (σ, 0)) ∈ e.source →
      window per x ∈ 𝓝 σ)
    (hend' : ∀ e ψ, IsFibreChart o p e ψ → ∀ x, ∀ σ ∈ window per' x,
      p (g' x (σ, 0)) ∈ e.source → window per' x ∈ 𝓝 σ)
    (hvert' : ∀ e ψ, IsFibreChart o p e ψ → ∀ x, ∀ σ ∈ window per' x,
      p (g' x (σ, 0)) ∈ e.source → IsVerticalAt o p g' x σ → twistDet p e g' x σ = 0)
    {B : Set F} {x : LoopSkein T R A B} :
    IsValueOn R A T o p g per x ↔ IsValueOn R A T o p g' per' x := by
  have hk : ∀ k : ℤ, IsHalfTwistNumberOn o p g per k ↔ IsHalfTwistNumberOn o p g' per' k :=
    fun k => by
      rw [← isHalfTwistNumberOnOver_univ, ← isHalfTwistNumberOnOver_univ]
      exact h.isHalfTwistNumberOnOver_iff hg hg' hend' hvert' subset_rfl
  constructor
  · rintro ⟨D, k, hD, hk', rfl⟩
    exact ⟨D, k, isShadowDiagramOnOver_univ.1 (h.symm.isShadowDiagramOnOver hg' hg hend'
      (isShadowDiagramOnOver_univ.2 hD)), (hk k).1 hk', rfl⟩
  · rintro ⟨D, k, hD, hk', rfl⟩
    exact ⟨D, k, isShadowDiagramOnOver_univ.1 (h.isShadowDiagramOnOver hg hg' hend
      (isShadowDiagramOnOver_univ.2 hD)), (hk k).2 hk', rfl⟩

end General

/-! ### Closed systems with the germs of a system of closed curves and arcs -/

section Closed

variable {o : Manifold.Orientation I M} {p : M → F} {Ω K : Set F} {N n : ℕ}
  {g : Fin N → ℝ × ℝ → M} {per : Fin N → Bool} {g' : Fin n → ℝ × ℝ → M}

/-- **Regularity passes to a closed system with the same germs.**  If the germs over `Ω` of a
closed band germ are germs of a system of closed curves and arcs which is regular over `Ω`,
then the closed band germ is regular over `Ω`. -/
theorem GermsOver.isRegularGermOver (h : GermsOver p Ω g' (fun _ => true) g per)
    (hg : IsGermSystem I g per) (hg' : IsBandGerm I g')
    (hreg : IsRegularGermOnOver o p g per Ω) : IsRegularGermOver o p g' Ω :=
  isRegularGermOnOver_true.1 (h.isRegularGermOnOver hg'.isGermSystem hg
    (fun _ _ _ _ _ _ _ => window_mem_nhds_iff.2 (Or.inl rfl)) hreg)

/-- A closed band germ which over `Ω` has the germs of a regular system of closed curves and
arcs is regular over `Ω`. -/
theorem SameGermsOver.isRegularGermOver (h : SameGermsOver p Ω g per g' fun _ => true)
    (hg : IsGermSystem I g per) (hg' : IsBandGerm I g') (hreg : IsRegularGermOn o p g per) :
    IsRegularGermOver o p g' Ω :=
  h.2.isRegularGermOver hg hg' (hreg.isRegularGermOnOver Ω)

/-- **A shadow diagram of a system of closed curves and arcs is, over a part of the surface, a
shadow diagram of a closed band germ with the same germs there.** -/
theorem SameGermsOver.isShadowDiagramOver_of_isShadowDiagramOnOver
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
    (h : SameGermsOver p Ω g per g' fun _ => true) (hg : IsGermSystem I g per)
    (hg' : IsBandGerm I g') {B : Set F} {D : SurfaceDiagram B}
    (hD : IsShadowDiagramOnOver o p (fun x s => g x (s, 0)) per Ω D) :
    IsShadowDiagramOver o p (fun i s => g' i (s, 0)) Ω D :=
  isShadowDiagramOnOver_true.1 (h.symm.isShadowDiagramOnOver hg'.isGermSystem hg
    (fun _ _ _ _ _ _ _ => window_mem_nhds_iff.2 (Or.inl rfl)) hD)

/-- A shadow diagram of a system of closed curves and arcs is, over a part of the surface, a
shadow diagram of a closed band germ with the same germs there. -/
theorem SameGermsOver.isShadowDiagramOver [ChartedSpace (EuclideanHalfSpace 2) F]
    [IsManifold (𝓡∂ 2) ∞ F] (h : SameGermsOver p Ω g per g' fun _ => true)
    (hg : IsGermSystem I g per) (hg' : IsBandGerm I g') {B : Set F} {D : SurfaceDiagram B}
    (hD : IsShadowDiagramOn o p (fun x s => g x (s, 0)) per D) :
    IsShadowDiagramOver o p (fun i s => g' i (s, 0)) Ω D :=
  h.isShadowDiagramOver_of_isShadowDiagramOnOver hg hg'
    ((isShadowDiagramOnOver_univ.2 hD).mono (subset_univ Ω))

/-- **Two systems with the same germs over a part of the surface have the same half-twist
numbers over every subset of this part**: a system of germs of closed curves and arcs and a
closed band germ. -/
theorem SameGermsOver.isHalfTwistNumberOver_iff (hS : SameGermsOver p Ω g per g' fun _ => true)
    (hg : IsGermSystem I g per) (hg' : IsBandGerm I g') (hK : K ⊆ Ω) {h : ℤ} :
    IsHalfTwistNumberOnOver o p g per K h ↔ IsHalfTwistNumberOver o p g' K h :=
  (hS.isHalfTwistNumberOnOver_iff hg hg'.isGermSystem
    (fun _ _ _ _ _ _ _ => window_mem_nhds_iff.2 (Or.inl rfl))
    (fun _ _ hψ i s _ hsrc hv => (hψ.isVerticalAt_iff hg'.1 i (hg'.2.2.2.2 i s) hsrc).1 hv)
    hK).trans isHalfTwistNumberOnOver_true

/-- The half-twist number over a subset of `Ω` of a system of germs of closed curves and arcs
is the half-twist number over this subset of a closed band germ with the same germs over
`Ω`. -/
theorem SameGermsOver.isHalfTwistNumberOver (hS : SameGermsOver p Ω g per g' fun _ => true)
    (hg : IsGermSystem I g per) (hg' : IsBandGerm I g') (hK : K ⊆ Ω) {h : ℤ}
    (hh : IsHalfTwistNumberOnOver o p g per K h) : IsHalfTwistNumberOver o p g' K h :=
  (hS.isHalfTwistNumberOver_iff hg hg' hK).1 hh

end Closed

/-! ### Half-twist numbers over a part of the surface -/

section HalfTwist

variable {o : Manifold.Orientation I M} {p : M → F} {K : Set F} {N : ℕ}
  {g : Fin N → ℝ × ℝ → M} {per : Fin N → Bool}

/-- A system of germs has at most one half-twist number over a given set. -/
theorem IsHalfTwistNumberOnOver.unique {h h' : ℤ} (hh : IsHalfTwistNumberOnOver o p g per K h)
    (hh' : IsHalfTwistNumberOnOver o p g per K h') : h = h' := by
  obtain ⟨V, σ, hV, hσ, rfl⟩ := hh
  obtain ⟨V', σ', hV', hσ', rfl⟩ := hh'
  have hVV : V = V' := Finset.ext fun x => (hV x).trans (hV' x).symm
  subst hVV
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨e, ψ, hψ, hsrc, -⟩ := ((hV x).1 hx).2.1
  rw [hσ x hx e ψ hψ hsrc, hσ' x hx e ψ hψ hsrc]

/-- The half-twist number of a system of germs is the sum of its half-twist numbers over a set
and over the complement of the set. -/
theorem IsHalfTwistNumberOn.exists_add_compl {h : ℤ} (hh : IsHalfTwistNumberOn o p g per h)
    (K : Set F) :
    ∃ a b : ℤ, IsHalfTwistNumberOnOver o p g per K a ∧ IsHalfTwistNumberOnOver o p g per Kᶜ b ∧
      h = a + b := by
  classical
  obtain ⟨V, σ, hV, hσ, rfl⟩ := hh
  refine ⟨∑ x ∈ V with p (g x.1 (x.2, 0)) ∈ K, σ x, ∑ x ∈ V with ¬ p (g x.1 (x.2, 0)) ∈ K, σ x,
    ⟨_, σ, fun x => ?_, fun x hx => hσ x (Finset.mem_filter.1 hx).1, rfl⟩,
    ⟨_, σ, fun x => ?_, fun x hx => hσ x (Finset.mem_filter.1 hx).1, rfl⟩,
    (Finset.sum_filter_add_sum_filter_not V _ σ).symm⟩
  · rw [Finset.mem_filter, hV x, and_assoc]
  · rw [Finset.mem_filter, hV x, and_assoc]
    rfl

end HalfTwist

end Skein.RelFibred
