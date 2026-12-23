/-
Currents near a generator whose lines move.
-/
import Canon.Lemmas.Manifold.DifferentialForm.PullbackComp
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GeneratorZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandlePlanes
import Canon.Lemmas.SeibergWitten.MovingPath.MovedLine

/-!
# Currents near the moving lines of a generator

In the necks of the handles an isotopy moves the lines of a static field. If a moving field is near
enough to the moved field, and the lines move slowly, then the positive currents near the generator
live on the moving lines.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.exists_livesOn`
-/

open Complex Filter HeegaardFloer Manifold Metric Set SymmetricProductSpace Topology
open FurtherProofs.MonopoleKnot SeibergWitten.MovingPath SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)} {w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M}
  {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {K κ ℓ η : ℝ} {q : ℂ → SymmetricProductSpace S g}
  {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} {E : ExactField o}

/-- The derivatives of one-forms with the same derivative, after a change of coordinates. -/
private theorem curlField_pullback_congr [T2Space M] [CompactSpace M]
    {e e₀ : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he₀ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e₀ univ) {W : Set M} (hW : IsOpen W)
    {α β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : ContMDiffOn (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (formField e₀ α) W) (hβ : IsSmoothForm (𝓡 3) β)
    (h : ∀ x ∈ W, extDeriv (𝓡 3) α x = extDeriv (𝓡 3) β x) {φ : M → M}
    (hφ : ContMDiff (𝓡 3) (𝓡 3) ∞ φ) {y : M} (hy : φ y ∈ W) :
    VortexSurface.curlField e (pullback (𝓡 3) (𝓡 3) φ α) y =
      VortexSurface.curlField e (pullback (𝓡 3) (𝓡 3) φ β) y := by
  rw [curlField_pullback he₀ hW hα hφ hy,
    curlField_pullback he₀ isOpen_univ (contMDiff_formField he₀ hβ).contMDiffOn hφ trivial, h _ hy]

/-- The field of a one-form that is carried by a diffeomorphism, up to a closed one-form. -/
theorem ExactField.field_eq_of_extDeriv_pullback [T2Space M] [CompactSpace M] {G E : ExactField o}
    {φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (h : ∀ y, extDeriv (𝓡 3) (pullback (𝓡 3) (𝓡 3) φ G.form) y =
      extDeriv (𝓡 3) E.form y) :
    G.field = VortexSurface.curlField G.frame (pullback (𝓡 3) (𝓡 3) φ.symm E.form) := by
  have h1 := contMDiff_formField E.isFrame (G.isSmoothForm.pullback φ.contMDiff)
  funext y
  rw [← curlField_pullback_congr E.isFrame isOpen_univ h1.contMDiffOn E.isSmoothForm
    (fun x _ => h x) φ.symm.contMDiff trivial, pullback_symm_pullback]
  funext k
  rw [G.field_apply]
  rfl

/-- **Nothing on the planes of the handles**, for static fields that are changed off these planes
only. -/
private theorem AlignedField.IsGuided.vanishesOn_of_slide [T2Space M] [CompactSpace M]
    (h : N.IsGuided K κ ℓ η q (fun _ => E) ξ V) (hμ : 0 < μ) (hℓ : 0 < ℓ) (hd : 0 ≤ d)
    (hB : H.radius 1 < B) (hε : 0 < ε)
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A) {R : ℝ}
    (hR : R ∈ Ioc 0 (H.radius 1)) {Z : Set M} (hZ : IsClosed Z)
    (hZN : ∀ j, ∀ p ∈ closedBall 0 R, p 2 = 0 → N.handle j p ∉ Z)
    {G : ExactField o} {v : ℝ → M → Fin 3 → ℝ} (hv : IsSmoothFunctionFamily v)
    (hG : ∀ y ∉ Z, (∀ t, v t y = E.field y) ∧ G.field y = E.field y ∧
      ∀ k, G.frame k y = N.frame k y) {Θ : ℝ → M → M} (hΘ : ∀ t, ∀ y ∉ Z, Θ t y = y)
    (hΘ' : ∀ t, Function.Injective (Θ t))
    {Λ : PathForm M →ₗ[ℝ] ℝ} (hΛ : IsPositiveCurrent G.frame v Λ)
    (hT : VanishesOn v Λ {p | Θ p.1 p.2 ∈ {y | (0, y) ∈ N.surface q ξ ∪ N.planes R}}ᶜ) :
    VanishesOn v Λ {p | (0, Θ p.1 p.2) ∈ N.surface q ξ}ᶜ := by
  have hR1 (p) (hp : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) : ‖p‖ ≤ H.radius 1 :=
    (mem_closedBall_zero_iff.1 hp).trans hR.2
  have hE (j) (p) (hp : p ∈ closedBall 0 R) (hp2 : p 2 = 0) :
      E.field (N.handle j p) = N.field (N.handle j p) :=
    h.field_eq_of_plane hμ hd hB j hp2 (hR1 p hp) 0
  have hnorm {r : ℝ} (hr : 0 ≤ r) : ‖spacePoint ((r : ℂ), 0)‖ = r :=
    (sq_eq_sq₀ (norm_nonneg _) hr).1 (by simp [norm_spacePoint_sq])
  refine (N.vanishesOn_of_planes hΛ hv hμ hR.1 (hR.2.trans_lt hB) (fun j p hp hp2 => ?_) isOpen_univ
    (fun _ _ _ _ => trivial) (X := {p | (0, Θ p.1 p.2) ∈ N.surface q ξ})
    (fun j p hp hp2 hp1 => ?_) (fun j s r hr => ?_) (hT.mono fun p hp h1 => hp.2 ?_)).mono
      fun p hp => ⟨⟨trivial, trivial⟩, hp⟩
  · obtain ⟨h1, h2, h3⟩ := hG _ (hZN j p hp hp2)
    refine ⟨fun s => (h1 s).trans (hE j p hp hp2), h2.trans (hE j p hp hp2), h3, ?_⟩
    filter_upwards [hZ.isOpen_compl.mem_nhds (hZN j p hp hp2)] with x hx s
    rw [(hG x hx).1 s]
    exact h.dotProduct_self_le 0 x
  · have hs {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ ≤ H.radius 1) : p ∈ (N.handle j).source :=
      (N.isScaled j).source_eq ▸ mem_ball_zero_iff.2 (hp.trans_lt hB)
    -- near this point there are no points of the axis beyond the radius
    have h1 : IsCompact ((fun r : ℝ => spacePoint ((r : ℂ), 0)) '' Icc R (H.radius 1)) :=
      isCompact_Icc.image (by unfold spacePoint; fun_prop)
    have h2 : p ∉ (fun r : ℝ => spacePoint ((r : ℂ), 0)) '' Icc R (H.radius 1) := by
      rintro ⟨r, hr, rfl⟩
      have h2 : r ≤ R := (hnorm (hR.1.le.trans hr.1)).symm.trans_le (mem_closedBall_zero_iff.1 hp)
      exact hp1 (by rw [h2.antisymm hr.1])
    have h3 : p ≠ spacePoint (H.radius 1, 0) := fun h3 => h2 ⟨_, ⟨hR.2, le_rfl⟩, h3.symm⟩
    filter_upwards [hZ.isOpen_compl.mem_nhds (hZN j p hp hp2), h.eventually_exists_eq_axis hμ hℓ hd
      hB hε hF j hp2 (hR1 p hp) h3, ((N.handle j).continuousAt_symm ((N.handle j).map_source
        (hs (hR1 p hp)))).preimage_mem_nhds (h1.isClosed.isOpen_compl.mem_nhds (by
          rwa [(N.handle j).left_inv (hs (hR1 p hp))]))] with x hx h4 h5 s hs'
    obtain ⟨r, hr, hrx⟩ := h4 0 (hΘ s x hx ▸ hs')
    refine ⟨r, ⟨hr.1, ?_⟩, hrx⟩
    by_contra! h6
    refine h5 ⟨r, ⟨h6.le, hr.2⟩, ?_⟩
    rw [← hrx, (N.handle j).left_inv (hs ((hnorm hr.1).trans_le hr.2))]
  · have h1 := hZN j (spacePoint (r, 0)) (mem_closedBall_zero_iff.2 ((hnorm hr.1).trans_le hr.2))
      (by simp [spacePoint])
    have h2 := h.axis_mem_surface hμ hd hB j 0 ⟨hr.1, hr.2.trans hR.2⟩
    rwa [← hΘ s _ h1] at h2
  · obtain h1 | ⟨j, p', hp', hp1, h2⟩ := h1
    · exact .inl h1
    · have h2 : N.handle j p' = Θ p.1 p.2 := h2
      have h3 : Θ p.1 p.2 ∉ Z := h2 ▸ hZN j p' (mem_closedBall_zero_iff.2 hp1) hp'
      exact .inr ⟨j, p', hp', hp1, h2.trans (hΘ' p.1 (hΘ p.1 _ h3))⟩

/-- **Currents near a generator live on its moving lines.** The static field `E` has the function
`f` and the one-form `α` near the generator, and the isotopy `Φ` with the velocity `U` moves its
lines in the set `Z`. The moving field `G` has to be near one for which the surface of the moving
lines is holomorphic: the error is small where `f` falls slowly along `E`. -/
theorem AlignedField.IsGuided.exists_livesOn [T2Space M] [CompactSpace M]
    (h : N.IsGuided K κ ℓ η q (fun _ => E) ξ V) (hμ : 0 < μ) (hℓ : 0 < ℓ) (hd : 0 ≤ d)
    (hB : H.radius 1 < B) (hε : 0 < ε)
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A) {R : ℝ}
    (hR : R ∈ Ioc 0 (H.radius 1)) {Z : Set M} (hZ : IsClosed Z)
    (hZN : ∀ j, ∀ p ∈ closedBall 0 R, p 2 = 0 → N.handle j p ∉ Z) {W : Set M} {C : ℝ}
    {f : M → ℝ} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : IsLineForm N.frame W {y | (0, y) ∈ N.surface q ξ ∪ N.planes R} C f α)
    (hC : 0 < C) (hαE : ∀ x ∈ W, extDeriv (𝓡 3) α x = extDeriv (𝓡 3) E.form x) (hZW : Z ⊆ W)
    {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hdet : ∀ y, 0 < (frameMatrix N.isFrame e y).det) (heN : ∀ y ∉ Z, ∀ k, e k y = N.frame k y)
    {Φ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hΦ : IsCompactlySupportedIsotopy (𝓡 3) Φ) {U : ℝ → M → Fin 3 → ℝ}
    (hU : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => Φ s y) s (1 : ℝ) =
      ∑ k, U s (Φ s y) k • e k (Φ s y)) :
    ∃ δ' > 0, ∀ (G : ℝ → ExactField o) (G' : Fin 2 → ExactField o) (ρ : ℝ → ℝ) (s : Fin 2 → ℝ),
      IsMovingField G A (G' 0) (G' 1) → (G' 0).frame = e → ContDiff ℝ ∞ ρ →
      (∀ t, ρ t ∈ Icc (0 : ℝ) 1) → (∀ i, ∀ᶠ t in ![atBot, atTop] i, ρ t = s i) →
      (∀ t, ∀ y ∉ Z, (G t).field y = E.field y ∧ Φ (ρ t) y = y) →
      (∀ i, (G' i).field =
        VortexSurface.curlField e (pullback (𝓡 3) (𝓡 3) (Φ (s i)).symm E.form)) →
      (∃ D : ℝ, ∀ t, ∀ y ∈ Z, ∃ r ∈ Ioc 0 D,
        let v := VortexSurface.curlField e (pullback (𝓡 3) (𝓡 3) (Φ (ρ t)).symm E.form) (Φ (ρ t) y)
        let z := deriv ρ t • (U (ρ t) (Φ (ρ t) y) ⨯₃ v) + v - r • (G t).field (Φ (ρ t) y)
        z ⬝ᵥ z ≤ -(δ' * (N.gradient f y ⬝ᵥ E.field y))) →
      F.LivesOn G G' W {p | (0, (Φ (ρ p.1)).symm p.2) ∈ N.surface q ξ} fun i =>
        {y | (0, (Φ (s i)).symm y) ∈ N.surface q ξ} := by
  obtain ⟨δ', hδ', h1⟩ := hα.exists_forall_vanishesOn hC he N.isFrame hdet hΦ hU
  refine ⟨δ', hδ', fun G G' ρ s hG hGe hρ hρ1 hρs hGE hG' hD => ?_⟩
  obtain ⟨D, hD⟩ := hD
  have hρs' (i : Fin 2) : ∃ t, ρ t = s i := by
    fin_cases i
    exacts [(show ∀ᶠ t in atBot, ρ t = s 0 from hρs 0).exists,
      (show ∀ᶠ t in atTop, ρ t = s 1 from hρs 1).exists]
  have hΦs (s : ℝ) : ContMDiff (𝓡 3) (𝓡 3) ∞ (Φ s).symm := (Φ s).symm.contMDiff
  -- the field of the lines in both frames
  have hE : E.field = VortexSurface.curlField N.frame E.form := by
    funext y k
    rw [E.field_apply, h.frame_eq 0]
    rfl
  have hαE' (y : M) (hy : y ∈ W) : VortexSurface.curlField N.frame α y = E.field y := by
    rw [hE]
    funext k
    exact congrArg (fun τ : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ =>
      τ ![N.frame (k + 1) y, N.frame (k + 2) y]) (hαE y hy)
  have hαΦ (s : ℝ) (y : M) (hy : y ∈ W) :
      VortexSurface.curlField e (pullback (𝓡 3) (𝓡 3) (Φ s).symm α) (Φ s y) =
        VortexSurface.curlField e (pullback (𝓡 3) (𝓡 3) (Φ s).symm E.form) (Φ s y) :=
    curlField_pullback_congr N.isFrame hα.isOpen hα.smooth_form E.isSmoothForm hαE (hΦs s)
      (by rwa [(Φ s).symm_apply_apply])
  have hm (y : M) (hy : y ∈ W) : (fun k => frameDeriv N.frame k f y) ⬝ᵥ
      VortexSurface.curlField N.frame α y = N.gradient f y ⬝ᵥ E.field y := by
    rw [hαE' y hy]
    rfl
  have hm0 (y : M) (hy : y ∈ W) : 0 ≤ -(δ' * ((fun k => frameDeriv N.frame k f y) ⬝ᵥ
      VortexSurface.curlField N.frame α y)) :=
    neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hδ'.le (hα.fall_nonpos hC hy))
  -- off the slide nothing moves
  have hsymm {s : ℝ} {y : M} (h : Φ s y = y) : (Φ s).symm y = y := by
    conv_lhs => rw [← h]
    exact (Φ s).symm_apply_apply y
  have hΦE (t : ℝ) (y : M) (hy : y ∉ Z) :
      VortexSurface.curlField e (pullback (𝓡 3) (𝓡 3) (Φ (ρ t)).symm E.form) y = E.field y := by
    have h2 : ∀ᶠ x in 𝓝 y, (Φ (ρ t)).symm x = x :=
      Filter.mem_of_superset (hZ.isOpen_compl.mem_nhds hy) fun x hx => hsymm (hGE t x hx).2
    have h3 : ∀ᶠ x in 𝓝 y, pullback (𝓡 3) (𝓡 3) (Φ (ρ t)).symm E.form x = E.form x := by
      filter_upwards [h2.eventually_nhds] with x hx
      refine (pullback_congr (g := _root_.id) hx E.form).trans ?_
      ext v
      rw [pullback_apply, mfderiv_id]
      rfl
    rw [hE]
    funext k
    rw [VortexSurface.curlField, VortexSurface.curlField, extDeriv_congr_of_eventuallyEq h3,
      heN y hy, heN y hy]
  have hG0 (i : Fin 2) (y : M) (hy : y ∉ Z) : (G' i).field y = E.field y := by
    have h2 := hG.isSteady.2 y
    simp only [(hGE _ y hy).1] at h2
    fin_cases i
    exacts [tendsto_nhds_unique h2.1 tendsto_const_nhds,
      tendsto_nhds_unique h2.2 tendsto_const_nhds]
  have hUZ (t : ℝ) (y : M) (hy : y ∉ Z) : deriv ρ t • U (ρ t) (Φ (ρ t) y) = 0 := by
    have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s => Φ s y) (ρ t) :=
      ((hΦ.1.comp (contMDiff_id.prodMk contMDiff_const)).contMDiffAt (x := ρ t)).mdifferentiableAt
        (by simp)
    have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ρ t (.toSpanSingleton ℝ (deriv ρ t)) :=
      (hρ.differentiable (by simp) t).hasDerivAt.hasFDerivAt.hasMFDerivAt
    have h4 := (HasMFDerivAt.comp t h2.hasMFDerivAt h3).mfderiv
    rw [show (fun s => Φ s y) ∘ ρ = fun _ => y from funext fun t => (hGE t y hy).2,
      mfderiv_const] at h4
    let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => Φ s y) (ρ t)
    have h5 : L (deriv ρ t • (1 : ℝ)) = 0 := by
      refine Eq.trans ?_ (DFunLike.congr_fun h4 (1 : ℝ)).symm
      exact congrArg L (mul_comm _ _)
    have h6 : L 1 = ∑ k, U (ρ t) (Φ (ρ t) y) k • e k (Φ (ρ t) y) := hU _ (hρ1 t) y
    funext k
    refine Fintype.linearIndependent_iff.1 (he.linearIndependent (mem_univ (Φ (ρ t) y)))
      (deriv ρ t • U (ρ t) (Φ (ρ t) y)) ?_ k
    refine (Finset.sum_congr rfl fun k _ => (smul_smul (deriv ρ t) _ _).symm).trans
      (Finset.smul_sum.symm.trans ?_)
    exact (congrArg (deriv ρ t • ·) h6.symm).trans ((map_smul L (deriv ρ t) 1).symm.trans h5)
  have hslide {v : ℝ → M → Fin 3 → ℝ} {Λ : PathForm M →ₗ[ℝ] ℝ} {τ : ℝ → ℝ}
      (hv : IsSmoothFunctionFamily v) (hvE : ∀ t, ∀ y ∉ Z, v t y = E.field y)
      (hτ : ∀ t, ∀ y ∉ Z, Φ (τ t) y = y) (hΛ : IsPositiveCurrent e v Λ)
      (hvΛ : VanishesOn v Λ {p | (Φ (τ p.1)).symm p.2 ∉
        {y | (0, y) ∈ N.surface q ξ ∪ N.planes R}}) :
      VanishesOn v Λ {p | (0, (Φ (τ p.1)).symm p.2) ∈ N.surface q ξ}ᶜ :=
    h.vanishesOn_of_slide hμ hℓ hd hB hε hF hR hZ hZN (G := G' 0) hv (fun y hy =>
      ⟨fun t => hvE t y hy, hG0 0 y hy, fun k => by rw [hGe, heN y hy]⟩)
      (Θ := fun t => (Φ (τ t)).symm) (fun t y hy => hsymm (hτ t y hy))
      (fun t => (Φ (τ t)).symm.injective) (hGe ▸ hΛ) hvΛ
  have hbd : (∃ D, ∀ t y, (G t).field y ⬝ᵥ (G t).field y ≤ D) ∧
      ∀ i, ∃ D, ∀ (_ : ℝ) y, (G' i).field y ⬝ᵥ (G' i).field y ≤ D := by
    have h2 {v : Fin 3 → ℝ} {D : ℝ} (hv : ‖v‖ ≤ D) : v ⬝ᵥ v ≤ 3 * D ^ 2 := by
      refine (Finset.sum_le_card_nsmul Finset.univ _ (D ^ 2) fun k _ => ?_).trans_eq (by simp)
      rw [← sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm v k).trans hv) 2
    obtain ⟨D, hD⟩ := hG.isSteady.1.exists_norm_le []
    refine ⟨⟨_, fun t y => h2 (hD t y)⟩, fun i => ?_⟩
    obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn
      (G' i).contMDiff.continuous.continuousOn
    exact ⟨_, fun _ y => h2 (hD y trivial)⟩
  have hρ' : ∃ R, ∀ t, |deriv ρ t| ≤ R := by
    obtain ⟨t₀, ht₀⟩ := eventually_atBot.1 (show ∀ᶠ t in atBot, ρ t = s 0 from hρs 0)
    obtain ⟨t₁, ht₁⟩ := eventually_atTop.1 (show ∀ᶠ t in atTop, ρ t = s 1 from hρs 1)
    refine (HasCompactSupport.intro (K := Icc t₀ t₁) isCompact_Icc fun t ht => ?_)
      |>.exists_bound_of_continuous (hρ.continuous_deriv (by simp))
    obtain ht | ht : t < t₀ ∨ t₁ < t := by
      by_contra! h
      exact ht h
    · have h2 : ρ =ᶠ[𝓝 t] fun _ => s 0 := (eventually_lt_nhds ht).mono fun t ht => ht₀ t ht.le
      rw [h2.deriv_eq, deriv_const]
    · have h2 : ρ =ᶠ[𝓝 t] fun _ => s 1 := (eventually_gt_nhds ht).mono fun t ht => ht₁ t ht.le
      rw [h2.deriv_eq, deriv_const]
  refine ⟨fun Λ K hΛ hK hKW _ hΛK => ?_, fun i Λ K hΛ hK hKW _ hΛK => ?_, fun i y hy => ?_⟩
  · rw [hGe] at hΛ
    refine hslide hG.isSteady.1.contMDiff (fun t y hy => (hGE t y hy).1)
      (fun t y hy => (hGE t y hy).2) hΛ (h1 hΛ hG.isSteady.1.contMDiff hbd.1 hK.isOpen_compl hΛK hρ
        hρ1 hρ' (fun t y hy => ?_) ⟨max D 1, fun t y hy => ?_⟩)
    · rw [(hGE t y fun h => hy (hZW h)).2]
      exact fun h => hy (hKW h)
    · rw [hαΦ _ _ hy]
      by_cases hyZ : y ∈ Z
      · obtain ⟨r, hr, h2⟩ := hD t y hyZ
        refine ⟨r, ⟨hr.1, hr.2.trans (le_max_left _ _)⟩, ?_⟩
        rw [hm y hy]
        exact h2
      · refine ⟨1, ⟨one_pos, le_max_right _ _⟩, ?_⟩
        intro v z
        have h2 : z = 0 := by
          have h3 : v = E.field y := by
            simp only [v, (hGE t y hyZ).2, hΦE t y hyZ]
          have h4 : deriv ρ t • (U (ρ t) (Φ (ρ t) y) ⨯₃ v) = 0 := by
            rw [← LinearMap.smul_apply, ← map_smul, hUZ t y hyZ, map_zero, LinearMap.zero_apply]
          simp only [z]
          rw [h4, h3, (hGE t y hyZ).2, (hGE t y hyZ).1, one_smul, zero_add, sub_self]
        rw [h2, zero_dotProduct]
        exact hm0 y hy
  · rw [hGe] at hΛ
    obtain ⟨t₀, ht₀⟩ := hρs' i
    have hΦi (y : M) (hy : y ∉ Z) : Φ (s i) y = y := ht₀ ▸ (hGE t₀ y hy).2
    have hsm := isSmoothFunctionFamily_const (P := ℝ) (G' i).contMDiff
    refine (hslide (τ := fun _ => s i) hsm (fun _ => hG0 i) (fun _ => hΦi) hΛ (h1 hΛ hsm (hbd.2 i)
      hK.isOpen_compl hΛK contDiff_const (fun _ => ht₀ ▸ hρ1 t₀) ⟨0, fun t => by simp⟩
        (fun t y hy => ?_) ⟨1, fun t y hy => ⟨1, ⟨one_pos, le_rfl⟩, ?_⟩⟩)).mono
          fun p hp h => hp ⟨trivial, h⟩
    · rw [hΦi y fun h => hy (hZW h)]
      exact fun h => hy (hKW h)
    · intro v z
      have h2 : z = 0 := by
        have h3 : v = (G' i).field (Φ (s i) y) := (hαΦ _ _ hy).trans (congrFun (hG' i) _).symm
        simp only [z, h3, deriv_const, zero_smul, zero_add, one_smul, sub_self]
      rw [h2, zero_dotProduct]
      exact hm0 y hy
  · refine ⟨fun _ => y, tendsto_const_nhds, (hρs i).mono fun t ht => ?_⟩
    change (0, (Φ (ρ t)).symm y) ∈ N.surface q ξ
    rwa [ht]

end SeibergWitten.HeegaardPlug
