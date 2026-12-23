/-
Pushing the centre lines of a relative framed link into the section, along the fibres.
-/
import Canon.Lemmas.Skein.RelFibred.Span.WindowLocal
import Canon.Lemmas.Skein.RelFibred.Span.SameShadow
import Canon.Lemmas.Skein.Relative.CurveCarry

/-!
# Pushing centre lines into the section

Let `p : W → F` be a fibred map from an oriented three-manifold to a surface with boundary, with
a section `s`, and let `(b, a)` be a good parametrisation of a relative framed link whose centre
lines have shadows without crossings.  Then one diffeomorphism of `W`, which fixes the boundary
and the collars, carries every centre line into the section along the fibres: the point `x` of
a centre line goes to `s (p x)`.  The image of the link is a relative framed link with a good
parametrisation of the same kind and with the same class.

The diffeomorphism is built window by window: over a window of parameters whose shadow lies in
the domain of a fibre chart, the height of a centre line is moved to the height of the section
(`Skein.Fibred.windowMove`), and the moving curve is followed by an ambient isotopy
(`Skein.exists_diffeomorph_of_curves`).

## Main results

* `Skein.RelFibred.IsRelBandGerm.exists_diffeomorph_of_window`: the move over one window.
* `Skein.RelFibred.IsGenericParam.exists_diffeomorph_section`: the centre lines are carried into
  the section.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [T2Space W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {o : Manifold.Orientation I W} {p : W → F} {s : F → W} {k : ℕ}
  {ξ : Fin k → ℝ → W} {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
  {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} {δ : ℝ}

/-! ### The move over one window -/

/-- **The move over one window.**  Let `(b, a)` be a relative band germ with ends in standard
position whose centre lines have regular shadows without crossings, and let `Θ` be a
diffeomorphism which does not change the shadows of the centre lines.  Let `(e, ψ)` be a fibre
chart and `μ` a smooth weight, of period `1` if the curve `x₀` is closed, whose support consists
of parameters of the curve `x₀` with shadow in the domain of `e` and over no interior point of
the closed set `Z`.  Then there is a diffeomorphism `Θ₁` which fixes `Z`, again does not change
the shadows of the centre lines moved by `Θ`, keeps the points which already lie in the section,
and puts the points of the curve `x₀` at which `μ = 1` into the section.  It carries relative
framed links to isotopic relative framed links. -/
theorem IsRelBandGerm.exists_diffeomorph_of_window (hE : Module.finrank ℝ E = 3)
    (hba : IsRelBandGerm I s χ δ b a) (hp : IsFibred o p) (hps : IsSectioned I (𝓡∂ 2) p s)
    (hst : IsStandardEnds s ξ χ)
    (hreg : IsRegularOverOn o p (fun x σ => relGerm b a x (σ, 0)) (relPer n m) univ)
    (hinj : InjOn p (relCoreSet b a)) {Z : Set W} (hZ : IsClosed Z) (hbd : I.boundary W ⊆ Z)
    (Θ : W ≃ₘ⟮I, I⟯ W)
    (hΘp : ∀ x, ∀ σ ∈ window (relPer n m) x,
      p (Θ (relGerm b a x (σ, 0))) = p (relGerm b a x (σ, 0)))
    (x₀ : Fin (n + m)) {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → W} (hψ : IsFibreChart o p e ψ) {μ : ℝ → ℝ}
    (hμ : ContDiff ℝ ∞ μ) (hμper : relPer n m x₀ = true → ∀ σ, μ (σ + 1) = μ σ)
    (hμwin : tsupport μ ⊆ window (relPer n m) x₀)
    (hμsrc : ∀ σ ∈ tsupport μ, p (relGerm b a x₀ (σ, 0)) ∈ e.source)
    (hμZ : ∀ σ ∈ tsupport μ, ∀ z ∈ Z, I.IsInteriorPoint z → p z ≠ p (relGerm b a x₀ (σ, 0))) :
    ∃ Θ₁ : W ≃ₘ⟮I, I⟯ W, (∀ z ∈ Z, Θ₁ z = z) ∧
      (∀ x, ∀ σ ∈ window (relPer n m) x,
        p (Θ₁ (Θ (relGerm b a x (σ, 0)))) = p (relGerm b a x (σ, 0))) ∧
      (∀ x, ∀ σ ∈ window (relPer n m) x,
        Θ (relGerm b a x (σ, 0)) = s (p (relGerm b a x (σ, 0))) →
        Θ₁ (Θ (relGerm b a x (σ, 0))) = s (p (relGerm b a x (σ, 0)))) ∧
      (∀ σ ∈ window (relPer n m) x₀, μ σ = 1 →
        Θ₁ (Θ (relGerm b a x₀ (σ, 0))) = s (p (relGerm b a x₀ (σ, 0)))) ∧
      (∀ {n' m' : ℕ} {b' : Fin n' → ℝ × ℝ → W} {a' : Fin m' → ℝ × ℝ → W},
        IsRelLinkParam I univ ξ b' a' →
        IsRelLinkParam I univ ξ (fun i q => Θ₁ (b' i q)) fun j q => Θ₁ (a' j q)) ∧
      ∀ L, Directed.IsRelLink I univ ξ L → Directed.RelBandIsotopic I univ ξ L (Θ₁ '' L) := by
  classical
  -- the centre lines, the moved curve and its target
  obtain ⟨c, hc⟩ : ∃ c : Fin (n + m) → ℝ → W, c = fun x σ => relGerm b a x (σ, 0) := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → W, γ = fun σ => Θ (c x₀ σ) := ⟨_, rfl⟩
  obtain ⟨γ', hγ'⟩ : ∃ γ' : ℝ → W, γ' = fun σ => s (p (c x₀ σ)) := ⟨_, rfl⟩
  have hcdef : ∀ x σ, relGerm b a x (σ, 0) = c x σ := fun x σ => by rw [hc]
  simp only [hcdef] at hΘp hμsrc hμZ hreg ⊢
  have hpc : Continuous p := hps.contMDiff_proj.continuous
  have hΘint : ∀ z, I.IsInteriorPoint z → I.IsInteriorPoint (Θ z) := fun z hz =>
    ((Θ.isLocalDiffeomorph z).isInteriorPoint_iff (by simp)).1 hz
  have hcint : ∀ x σ, window (relPer n m) x ∈ 𝓝 σ → I.IsInteriorPoint (c x σ) := fun x σ hσ => by
    rw [hc]
    exact hba.isInteriorPoint_relGerm hσ
  -- parameters of the moved curve over the domain of the chart
  have hwin : ∀ σ ∈ window (relPer n m) x₀, p (γ σ) ∈ e.source →
      window (relPer n m) x₀ ∈ 𝓝 σ := by
    intro σ hσ hsrc
    rw [hγ] at hsrc
    simp only at hsrc
    rw [hΘp x₀ σ hσ, hc] at hsrc
    exact hba.window_mem_nhds_of_mem_source hps hst hψ hσ hsrc
  have hγint : ∀ σ, window (relPer n m) x₀ ∈ 𝓝 σ → I.IsInteriorPoint (γ σ) := fun σ hσ => by
    rw [hγ]
    exact hΘint _ (hcint x₀ σ hσ)
  have hsupp : ∀ σ ∈ tsupport μ, window (relPer n m) x₀ ∈ 𝓝 σ ∧ p (γ σ) ∈ e.source := by
    intro σ hσ
    have h1 : p (γ σ) ∈ e.source := by
      rw [hγ]
      simp only
      rw [hΘp x₀ σ (hμwin hσ)]
      exact hμsrc σ hσ
    exact ⟨hwin σ (hμwin hσ) h1, h1⟩
  -- the window move at the parameters of the window
  have hzero : ∀ u, ∀ σ ∈ window (relPer n m) x₀, u * μ σ = 0 →
      windowMove p e ψ μ γ γ' u σ = γ σ := by
    intro u σ hσ h0
    by_cases hsrc : p (γ σ) ∈ e.source
    · exact hψ.windowMove_of_mul_eq_zero (hγint σ (hwin σ hσ hsrc)) h0
    · unfold windowMove
      exact if_neg hsrc
  have hproj : ∀ u, ∀ σ ∈ window (relPer n m) x₀,
      p (windowMove p e ψ μ γ γ' u σ) = p (c x₀ σ) := by
    intro u σ hσ
    have h1 : p (γ σ) = p (c x₀ σ) := by
      rw [hγ]
      exact hΘp x₀ σ hσ
    by_cases hsrc : p (γ σ) ∈ e.source
    · rw [hψ.proj_windowMove (hγint σ (hwin σ hσ hsrc)), h1]
    · unfold windowMove
      rw [if_neg hsrc, h1]
  have heq : ∀ u, ∀ σ ∈ window (relPer n m) x₀, γ σ = γ' σ →
      windowMove p e ψ μ γ γ' u σ = γ σ := by
    intro u σ hσ h1
    by_cases hsrc : p (γ σ) ∈ e.source
    · exact hψ.windowMove_of_eq (hγint σ (hwin σ hσ hsrc)) h1
    · unfold windowMove
      exact if_neg hsrc
  -- smoothness of the two curves and of the move
  have hcsm : ∀ σ, window (relPer n m) x₀ ∈ 𝓝 σ → ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (c x₀) σ := by
    intro σ hσ
    rw [hc]
    exact (hba.eventually_contMDiffAt_core hσ).self_of_nhds
  have hγsm : ∀ σ, window (relPer n m) x₀ ∈ 𝓝 σ → ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ σ := by
    intro σ hσ
    rw [hγ]
    exact Θ.contMDiff.contMDiffAt.comp σ (hcsm σ hσ)
  have hγ'sm : ∀ σ, window (relPer n m) x₀ ∈ 𝓝 σ → ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ' σ := by
    intro σ hσ
    rw [hγ']
    exact hps.contMDiff_section.contMDiffAt.comp σ
      (hps.contMDiff_proj.contMDiffAt.comp σ (hcsm σ hσ))
  have hγ'int : ∀ σ, window (relPer n m) x₀ ∈ 𝓝 σ → I.IsInteriorPoint (γ' σ) := fun σ hσ => by
    rw [hγ']
    exact hps.isInteriorPoint_section (hps.isInteriorPoint_proj (hcint x₀ σ hσ))
  have hγγ' : ∀ σ ∈ window (relPer n m) x₀, p (γ' σ) = p (γ σ) := fun σ hσ => by
    rw [hγ, hγ']
    simp only
    rw [hps.proj_section, hΘp x₀ σ hσ]
  have hnear : ∀ σ, window (relPer n m) x₀ ∈ 𝓝 σ →
      ∀ᶠ t in 𝓝 σ, window (relPer n m) x₀ ∈ 𝓝 t := fun σ hσ => eventually_mem_nhds_iff.2 hσ
  have hsm : ∀ u σ, window (relPer n m) x₀ ∈ 𝓝 σ → ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞
      (fun q : ℝ × ℝ => windowMove p e ψ μ γ γ' q.1 q.2) (u, σ) := by
    intro u σ hσ
    refine hψ.contMDiffAt_windowMove hpc.continuousAt hμ.contDiffAt (hγsm σ hσ) (hγ'sm σ hσ)
      ((hnear σ hσ).mono fun t ht => hγint t ht) (hγ'int σ hσ) (hγγ' σ (mem_of_mem_nhds hσ)) ?_
    by_cases hσμ : σ ∈ tsupport μ
    · exact Or.inr (hsupp σ hσμ).2
    · exact Or.inl (notMem_tsupport_iff_eventuallyEq.1 hσμ)
  -- the family of curves
  obtain ⟨C, hC⟩ : ∃ C : ℝ → Fin (n + m) → ℝ → W, C = fun u x σ =>
      if x = x₀ then windowMove p e ψ μ γ γ' u σ else Θ (c x σ) := ⟨_, rfl⟩
  have hCx₀ : ∀ u, C u x₀ = fun σ => windowMove p e ψ μ γ γ' u σ := fun u => by
    rw [hC]
    funext σ
    exact if_pos rfl
  have hCne : ∀ u x, x ≠ x₀ → C u x = fun σ => Θ (c x σ) := fun u x hx => by
    rw [hC]
    funext σ
    exact if_neg hx
  have hpC : ∀ u x, ∀ σ ∈ window (relPer n m) x, p (C u x σ) = p (c x σ) := by
    intro u x σ hσ
    rcases eq_or_ne x x₀ with rfl | hx
    · rw [hCx₀]
      exact hproj u σ hσ
    · rw [hCne u x hx]
      exact hΘp x σ hσ
  have hC0 : ∀ x, ∀ σ ∈ window (relPer n m) x, C 0 x σ = Θ (c x σ) := by
    intro x σ hσ
    rcases eq_or_ne x x₀ with rfl | hx
    · rw [hCx₀]
      simp only
      rw [hzero 0 σ hσ (zero_mul _), hγ]
    · rw [hCne 0 x hx]
  have hcper : ∀ x, relPer n m x = true → ∀ t, c x (t + 1) = c x t := fun x hx t => by
    rw [hc]
    exact hba.relGerm_add_one hx t 0
  have hCper : ∀ u x, relPer n m x = true → ∀ t, C u x (t + 1) = C u x t := by
    intro u x hx t
    rcases eq_or_ne x x₀ with rfl | hxne
    · rw [hCx₀]
      refine windowMove_add_one (hμper hx t) ?_ ?_
      · rw [hγ]
        simp only
        rw [hcper x hx]
      · rw [hγ']
        simp only
        rw [hcper x hx]
    · rw [hCne u x hxne]
      simp only
      rw [hcper x hx]
  -- the moving parameters and the parameters of smoothness
  obtain ⟨S, hS⟩ : ∃ S : Fin (n + m) → Set ℝ, S = fun x =>
      if x = x₀ then tsupport μ ∩ Icc 0 1 else ∅ := ⟨_, rfl⟩
  obtain ⟨O, hO⟩ : ∃ O : Fin (n + m) → Set ℝ, O = fun x =>
      if x = x₀ then interior (window (relPer n m) x₀) else ∅ := ⟨_, rfl⟩
  have hSx₀ : S x₀ = tsupport μ ∩ Icc 0 1 := by
    rw [hS]
    exact if_pos rfl
  have hSne : ∀ x, x ≠ x₀ → S x = ∅ := fun x hx => by
    rw [hS]
    exact if_neg hx
  have hOx₀ : O x₀ = interior (window (relPer n m) x₀) := by
    rw [hO]
    exact if_pos rfl
  have hOne : ∀ x, x ≠ x₀ → O x = ∅ := fun x hx => by
    rw [hO]
    exact if_neg hx
  have hSeq : ∀ x, ∀ σ ∈ S x, x = x₀ ∧ σ ∈ tsupport μ := by
    intro x σ hσ
    rcases eq_or_ne x x₀ with rfl | hx
    · rw [hSx₀] at hσ
      exact ⟨rfl, hσ.1⟩
    · rw [hSne x hx] at hσ
      exact absurd hσ (notMem_empty σ)
  have hCc : ∀ x, ContinuousOn (fun q : ℝ × ℝ => C q.1 x q.2) (univ ×ˢ Icc (0 : ℝ) 1) := by
    intro x
    have hcore : ContinuousOn (fun q : ℝ × ℝ => Θ (c x q.2)) (univ ×ˢ Icc (0 : ℝ) 1) := by
      have h1 : ContinuousOn (c x) (Icc (0 : ℝ) 1) := by
        rw [hc]
        exact (hba.continuousOn_core x).mono (Icc_subset_window _ x)
      exact Θ.continuous.comp_continuousOn (h1.comp continuousOn_snd fun q hq => hq.2)
    rcases eq_or_ne x x₀ with rfl | hx
    · intro q hq
      have hfun : (fun q : ℝ × ℝ => C q.1 x q.2) =
          fun q : ℝ × ℝ => windowMove p e ψ μ γ γ' q.1 q.2 := funext fun q => by rw [hCx₀]
      rw [hfun]
      by_cases hq2 : window (relPer n m) x ∈ 𝓝 q.2
      · exact (hsm q.1 q.2 hq2).continuousAt.continuousWithinAt
      · have hnot : q.2 ∉ tsupport μ := fun hmem => hq2 (hsupp q.2 hmem).1
        have hev : ∀ᶠ r in 𝓝 q, μ r.2 = 0 :=
          continuous_snd.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.1 hnot)
        have h1 : ContinuousWithinAt (fun q : ℝ × ℝ => γ q.2) (univ ×ˢ Icc (0 : ℝ) 1) q := by
          have := hcore q hq
          rw [hγ]
          exact this
        refine h1.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with r hr hr'
          exact hzero r.1 r.2 (Icc_subset_window _ x hr'.2) (by rw [hr, mul_zero])
        · exact hzero q.1 q.2 (Icc_subset_window _ x hq.2)
            (by rw [hev.self_of_nhds, mul_zero])
    · have hfun : (fun q : ℝ × ℝ => C q.1 x q.2) = fun q : ℝ × ℝ => Θ (c x q.2) :=
        funext fun q => by rw [hCne q.1 x hx]
      rw [hfun]
      exact hcore
  have hScomp : ∀ x, IsCompact (S x) := by
    intro x
    rcases eq_or_ne x x₀ with rfl | hx
    · rw [hSx₀]
      exact isCompact_Icc.inter_left (isClosed_tsupport μ)
    · rw [hSne x hx]
      exact isCompact_empty
  have hS01 : ∀ x, S x ⊆ Icc (0 : ℝ) 1 := by
    intro x σ hσ
    obtain ⟨rfl, -⟩ := hSeq x σ hσ
    rw [hSx₀] at hσ
    exact hσ.2
  have hOopen : ∀ x, IsOpen (O x) := by
    intro x
    rcases eq_or_ne x x₀ with rfl | hx
    · rw [hOx₀]
      exact isOpen_interior
    · rw [hOne x hx]
      exact isOpen_empty
  have hSO : ∀ x, S x ⊆ O x := by
    intro x σ hσ
    obtain ⟨rfl, hσμ⟩ := hSeq x σ hσ
    rw [hOx₀, mem_interior_iff_mem_nhds]
    exact (hsupp σ hσμ).1
  have hCsm : ∀ x, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (fun q : ℝ × ℝ => C q.1 x q.2)
      (univ ×ˢ O x) := by
    intro x q hq
    rcases eq_or_ne x x₀ with rfl | hx
    · have hfun : (fun q : ℝ × ℝ => C q.1 x q.2) =
          fun q : ℝ × ℝ => windowMove p e ψ μ γ γ' q.1 q.2 := funext fun q => by rw [hCx₀]
      rw [hfun]
      have hq2 : window (relPer n m) x ∈ 𝓝 q.2 := by
        have := hq.2
        rw [hOx₀, mem_interior_iff_mem_nhds] at this
        exact this
      exact (hsm q.1 q.2 hq2).contMDiffWithinAt
    · have := hq.2
      rw [hOne x hx] at this
      exact absurd this (notMem_empty _)
  have hstat : ∀ x, ∀ σ ∈ Icc (0 : ℝ) 1, σ ∉ S x → ∀ u ∈ Icc (0 : ℝ) 1,
      C u x σ = C 0 x σ := by
    intro x σ hσ hσS u _
    rcases eq_or_ne x x₀ with rfl | hx
    · have hnot : σ ∉ tsupport μ := fun hmem => hσS (by rw [hSx₀]; exact ⟨hmem, hσ⟩)
      have h0 : μ σ = 0 := image_eq_zero_of_notMem_tsupport hnot
      have hσw := Icc_subset_window (relPer n m) x hσ
      rw [hCx₀, hCx₀]
      simp only
      rw [hzero u σ hσw (by rw [h0, mul_zero]), hzero 0 σ hσw (zero_mul _)]
    · rw [hCne u x hx, hCne 0 x hx]
  have hmove : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, ∀ σ ∈ S x, I.IsInteriorPoint (C u x σ) ∧
      C u x σ ∉ Z ∧ Function.Injective (mfderiv 𝓘(ℝ, ℝ) I (C u x) σ) := by
    intro u _ x σ hσ
    obtain ⟨rfl, hσμ⟩ := hSeq x σ hσ
    obtain ⟨hσn, hsrc⟩ := hsupp σ hσμ
    have hσw : σ ∈ window (relPer n m) x := mem_of_mem_nhds hσn
    have hint : I.IsInteriorPoint (C u x σ) := by
      rw [hCx₀]
      exact hψ.isInteriorPoint_windowMove (hγint σ hσn)
    refine ⟨hint, fun hz => hμZ σ hσμ _ hz hint (hpC u x σ hσw), ?_⟩
    rw [hCx₀]
    refine hreg.injective_mfderiv_of_proj_eq hp hσw ?_ ?_ ?_
    · have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun t : ℝ => ((u, t) : ℝ × ℝ)) σ :=
        (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt
      exact ContMDiffAt.comp σ (g := fun q : ℝ × ℝ => windowMove p e ψ μ γ γ' q.1 q.2)
        (hsm u σ hσn) h1
    · exact (hnear σ hσn).mono fun t ht => hψ.isInteriorPoint_windowMove (hγint t ht)
    · filter_upwards [hσn] with t ht
      exact hproj u t ht
  have hinjC : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i₀, ∀ σ₀ ∈ S i₀, ∀ x, ∀ σ ∈ Icc (0 : ℝ) 1,
      C u x σ = C u i₀ σ₀ → x = i₀ ∧ ∃ z : ℤ, σ₀ = σ + z ∧
        ∀ u' t, C u' i₀ (t + z) = C u' i₀ t := by
    intro u _ i₀ σ₀ hσ₀ x σ hσ hCeq
    obtain ⟨rfl, hσ₀μ⟩ := hSeq i₀ σ₀ hσ₀
    have hσw := Icc_subset_window (relPer n m) x hσ
    have hσ₀w := hμwin hσ₀μ
    have h1 : p (c x σ) = p (c i₀ σ₀) := by
      rw [← hpC u x σ hσw, ← hpC u i₀ σ₀ hσ₀w, hCeq]
    have h2 : c x σ = c i₀ σ₀ := by
      refine hinj ?_ ?_ h1
      · exact mem_relCoreSet_iff.2 ⟨x, σ, hσw, by rw [hc]⟩
      · exact mem_relCoreSet_iff.2 ⟨i₀, σ₀, hσ₀w, by rw [hc]⟩
    rw [hc] at h2
    obtain ⟨rfl, h3 | ⟨hx, z, hz⟩⟩ := hba.sameParam hσw hσ₀w h2
    · exact ⟨rfl, 0, by simp [h3], fun u' t => by simp⟩
    · refine ⟨rfl, z, hz, fun u' t => ?_⟩
      have hper : Function.Periodic (C u' x) 1 := hCper u' x hx
      have := hper.int_mul z t
      simpa using this
  obtain ⟨Θ₁, hfix, hcarry, hparam, hiso⟩ := exists_diffeomorph_of_curves (R := univ) (ξ := ξ)
    hE hCc hScomp hS01 hOopen hSO hCsm hstat hZ (by simp) hbd hmove hinjC
  -- the points of the centre lines are carried along
  have hcarry' : ∀ x, ∀ σ ∈ window (relPer n m) x, Θ₁ (Θ (c x σ)) = C 1 x σ := by
    intro x σ hσ
    cases hx : relPer n m x
    · rw [window_eq_Icc hx] at hσ
      rw [← hcarry x σ hσ, hC0 x σ (Icc_subset_window _ x hσ)]
    · have h01 : Int.fract σ ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg σ, (Int.fract_lt_one σ).le⟩
      have hp1 : Function.Periodic (c x) 1 := hcper x hx
      have hp2 : Function.Periodic (C 1 x) 1 := hCper 1 x hx
      have e1 := hp1.int_mul ⌊σ⌋ (Int.fract σ)
      have e2 := hp2.int_mul ⌊σ⌋ (Int.fract σ)
      rw [mul_one, Int.fract_add_floor] at e1 e2
      rw [e1, e2, ← hcarry x _ h01, hC0 x _ (Icc_subset_window _ x h01)]
  refine ⟨Θ₁, hfix, fun x σ hσ => ?_, fun x σ hσ hsec => ?_, fun σ hσ h1 => ?_, hparam, hiso⟩
  · rw [hcarry' x σ hσ]
    exact hpC 1 x σ hσ
  · rw [hcarry' x σ hσ]
    rcases eq_or_ne x x₀ with rfl | hx
    · rw [hCx₀]
      simp only
      have h2 : γ σ = γ' σ := by
        rw [hγ, hγ']
        exact hsec
      rw [heq 1 σ hσ h2, hγ]
      exact hsec
    · rw [hCne 1 x hx]
      exact hsec
  · have hσμ : σ ∈ tsupport μ := subset_tsupport _ (by
      rw [Function.mem_support, h1]
      exact one_ne_zero)
    obtain ⟨hσn, hsrc⟩ := hsupp σ hσμ
    rw [hcarry' x₀ σ hσ, hCx₀]
    simp only
    rw [hψ.windowMove_of_mul_eq_one (hγint σ hσn) (hγ'int σ hσn) (hγγ' σ hσ) hsrc
      (by rw [one_mul, h1]), hγ']

/-! ### Windows -/

omit [T2Space W] [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- **Windows.**  Around a parameter `σ₀` of a centre line of a relative band germ, closed or in
the part `ζ < σ < 1 - ζ` of an arc, there is a window: a fibre chart and a smooth weight, of
period `1` on a closed curve, which is `1` near `σ₀` and whose support consists of parameters
with shadow in the domain of the base chart, in the part `ζ < σ < 1 - ζ` for an arc. -/
theorem IsRelBandGerm.exists_window (hba : IsRelBandGerm I s χ δ b a) (hp : IsFibred o p)
    (hpc : Continuous p) (x : Fin (n + m)) {σ₀ ζ : ℝ} (hζ : 0 ≤ ζ)
    (hσ₀ : relPer n m x = true ∨ σ₀ ∈ Ioo ζ (1 - ζ)) :
    ∃ (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
      (ψ : EuclideanSpace ℝ (Fin 3) → W) (μ : ℝ → ℝ), IsFibreChart o p e ψ ∧ ContDiff ℝ ∞ μ ∧
      (relPer n m x = true → ∀ σ, μ (σ + 1) = μ σ) ∧ (∀ᶠ σ in 𝓝 σ₀, μ σ = 1) ∧
      (∀ σ ∈ tsupport μ, p (relGerm b a x (σ, 0)) ∈ e.source) ∧
      (relPer n m x = false → tsupport μ ⊆ Ioo ζ (1 - ζ)) := by
  have hwin : window (relPer n m) x ∈ 𝓝 σ₀ := by
    rw [window_mem_nhds_iff]
    exact hσ₀.imp id fun h => ⟨hζ.trans_lt h.1, by linarith [h.2]⟩
  obtain ⟨e, ψ, hψ, hsrc⟩ := hp _ (hba.isInteriorPoint_relGerm hwin)
  cases hx : relPer n m x
  · -- an arc
    have hσ₀' : σ₀ ∈ Ioo ζ (1 - ζ) := hσ₀.resolve_left (by simp [hx])
    have hcont : ContinuousOn (fun σ => p (relGerm b a x (σ, 0))) (Ioo ζ (1 - ζ)) :=
      hpc.comp_continuousOn ((hba.continuousOn_core x).mono fun σ hσ => by
        rw [window_eq_Icc hx]
        exact ⟨(hζ.trans_lt hσ.1).le, by linarith [hσ.2]⟩)
    have hG : IsOpen (Ioo ζ (1 - ζ) ∩ (fun σ => p (relGerm b a x (σ, 0))) ⁻¹' e.source) :=
      hcont.isOpen_inter_preimage isOpen_Ioo e.open_source
    obtain ⟨r, hr, hrG⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hG.mem_nhds ⟨hσ₀', hsrc⟩)
    let f : ContDiffBump σ₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
    refine ⟨e, ψ, f, hψ, f.contDiff, fun h => ?_, f.eventuallyEq_one, fun σ hσ => ?_,
      fun _ σ hσ => ?_⟩
    · exact absurd h (by simp)
    · rw [f.tsupport_eq] at hσ
      exact (hrG hσ).2
    · rw [f.tsupport_eq] at hσ
      exact (hrG hσ).1
  · -- a closed curve
    have hcont : Continuous fun σ => p (relGerm b a x (σ, 0)) := by
      have h1 := hba.continuousOn_core x
      rw [window_eq_univ hx] at h1
      exact hpc.comp (continuousOn_univ.1 h1)
    have hG : IsOpen {σ | p (relGerm b a x (σ, 0)) ∈ e.source} := e.open_source.preimage hcont
    have hper : ∀ σ, σ + 1 ∈ {σ | p (relGerm b a x (σ, 0)) ∈ e.source} ↔
        σ ∈ {σ | p (relGerm b a x (σ, 0)) ∈ e.source} := by
      intro σ
      change p (relGerm b a x (σ + 1, 0)) ∈ e.source ↔ _
      rw [hba.relGerm_add_one hx]
      rfl
    obtain ⟨μ, S, hμ, hμper, -, hμ1, hS, -, hSG, hμ0⟩ := exists_periodic_bump hG hsrc hper
    refine ⟨e, ψ, μ, hψ, hμ, fun _ => hμper, hμ1, fun σ hσ => ?_, fun h => absurd h (by simp)⟩
    exact hSG (closure_minimal
      (fun t ht => by_contra fun hn => (Function.mem_support.1 ht) (hμ0 t hn)) hS hσ)

/-! ### The centre lines are pushed into the section -/

/-- **The centre lines are pushed into the section.**  Let `(b, a)` be a good parametrisation of
a relative framed link, of size `δ`, whose centre lines have shadows without crossings.  Then
there is a diffeomorphism `Θ` of `W` which carries every point `x` of the centre lines to the
point `s (p x)` of the section over its shadow, such that the images of the bands are a good
parametrisation of size `δ / 2`, again without crossings, of a relative framed link joined to
the given one by a chain of isotopies of bands. -/
theorem IsGenericParam.exists_diffeomorph_section [IsManifold (𝓡∂ 2) ∞ F]
    (hE : Module.finrank ℝ E = 3) (hp : IsSmoothlyFibred o p)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ)
    (h : IsGenericParam o p s ξ χ δ b a) (hsimple : shadowCrossings p (relCoreSet b a) = ∅) :
    ∃ Θ : W ≃ₘ⟮I, I⟯ W,
      IsGenericParam o p s ξ χ (δ / 2) (fun i q => Θ (b i q)) (fun j q => Θ (a j q)) ∧
      shadowCrossings p (relCoreSet (fun i q => Θ (b i q)) fun j q => Θ (a j q)) = ∅ ∧
      (∀ x ∈ relCoreSet b a, Θ x = s (p x)) ∧
      Relation.EqvGen (Directed.RelBandIsotopic I univ ξ) (bandSet b ∪ arcSet a)
        (bandSet (fun i q => Θ (b i q)) ∪ arcSet fun j q => Θ (a j q)) := by
  classical
  have hba := h.isRelBandGerm hst
  obtain ⟨hδ, hδ', hcol⟩ := h.isCollared
  have hpc : Continuous p := hps.contMDiff_proj.continuous
  have hinj : InjOn p (relCoreSet b a) := shadowCrossings_eq_empty_iff.1 hsimple
  -- collars of half the size
  have hcolζ : IsCollared s χ (δ / 2) a :=
    ⟨half_pos hδ, by linarith, fun j => by
      obtain ⟨i, i', hii⟩ := hcol j
      exact ⟨i, i', fun σ hσ t ht => hii σ ⟨hσ.1, by linarith [hσ.2]⟩ t ht⟩⟩
  have h₂ : IsGenericParam o p s ξ χ (δ / 2) b a :=
    h.of_core_eq hps hst h.isRelLinkParam hcolζ (by linarith) fun _ _ _ => rfl
  have hba₂ := h₂.isRelBandGerm hst
  -- the closed set which stays fixed: the boundary and the collars of half the size
  obtain ⟨K, hK⟩ : ∃ K : Set W,
      K = ⋃ i, collarBand s (χ i) '' (Icc 0 (δ / 2) ×ˢ Icc (-1 : ℝ) 1) := ⟨_, rfl⟩
  have hKclosed : IsClosed K := by
    rw [hK]
    refine isClosed_iUnion_of_finite fun i => IsCompact.isClosed ?_
    refine (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn ?_
    exact (contMDiffOn_collarBand hps (hst.isSmoothChart i) fun r hr =>
      ⟨hr.1.1, hst.halfPoint_mem_target i (by linarith [hr.1.2]) (abs_le.2 hr.2)⟩).continuousOn
  have hZ : IsClosed (I.boundary W ∪ K) :=
    (ModelWithCorners.isClosed_boundary (n := ∞) (by simp)).union hKclosed
  have hKzone : ∀ z ∈ K, p z ∈ zone χ (δ / 2) := by
    intro z hz
    rw [hK] at hz
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    obtain ⟨q, hq, rfl⟩ := hi
    rw [proj_collarBand hps.proj_section]
    exact symm_halfPoint_mem_zone i hq.1.1 hq.1.2 (abs_le.2 hq.2)
  have hsec : ∀ x, ∀ σ ∈ window (relPer n m) x, p (relGerm b a x (σ, 0)) ∈ zone χ (δ / 2) →
      relGerm b a x (σ, 0) ∈ K := by
    intro x σ hσ hz
    obtain ⟨i, τ, hτ, e⟩ := h₂.isClean x σ hσ hz
    rw [e, hK]
    exact mem_iUnion.2 ⟨i, (τ, 0), ⟨hτ, by norm_num, by norm_num⟩, rfl⟩
  -- the arcs lie in the section near their ends
  have hends : ∀ x, relPer n m x = false → ∀ σ ∈ Icc (0 : ℝ) 1, σ ≤ δ ∨ 1 - δ ≤ σ →
      relGerm b a x (σ, 0) = s (p (relGerm b a x (σ, 0))) := by
    intro x hx σ hσ hσδ
    obtain ⟨i, i', hii⟩ := hba.exists_collar hx
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    rcases hσδ with h1 | h1
    · rw [(hii σ ⟨hσ.1, h1⟩ 0 h0).1, proj_collarBand hps.proj_section]
      rfl
    · have h2 := (hii (1 - σ) ⟨by linarith [hσ.2], by linarith⟩ 0 h0).2
      rw [sub_sub_cancel] at h2
      rw [h2, proj_collarBand hps.proj_section]
      rfl
  -- a window around every parameter
  have hwindow : ∀ w : Fin (n + m) × ℝ,
      ∃ (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
        (ψ : EuclideanSpace ℝ (Fin 3) → W) (μ : ℝ → ℝ), IsFibreChart o p e ψ ∧ ContDiff ℝ ∞ μ ∧
        (relPer n m w.1 = true → ∀ σ, μ (σ + 1) = μ σ) ∧
        ((relPer n m w.1 = true ∨ w.2 ∈ Ioo (δ / 2) (1 - δ / 2)) → ∀ᶠ σ in 𝓝 w.2, μ σ = 1) ∧
        (∀ σ ∈ tsupport μ, p (relGerm b a w.1 (σ, 0)) ∈ e.source) ∧
        (relPer n m w.1 = false → tsupport μ ⊆ Ioo (δ / 2) (1 - δ / 2)) := by
    intro w
    by_cases hv : relPer n m w.1 = true ∨ w.2 ∈ Ioo (δ / 2) (1 - δ / 2)
    · obtain ⟨e, ψ, μ, h1, h2, h3, h4, h5, h6⟩ :=
        hba.exists_window hp.1 hpc w.1 (half_pos hδ).le hv
      exact ⟨e, ψ, μ, h1, h2, h3, fun _ => h4, h5, h6⟩
    · obtain ⟨e, ψ, μ, h1, h2, h3, -, h5, h6⟩ :=
        hba.exists_window hp.1 hpc w.1 (σ₀ := 1 / 2) (half_pos hδ).le
          (Or.inr ⟨by linarith, by linarith⟩)
      exact ⟨e, ψ, μ, h1, h2, h3, fun hv' => absurd hv' hv, h5, h6⟩
  choose e ψ μ hψ hμ hμper hμ1 hμsrc hμarc using hwindow
  -- after finitely many windows the centre lines lie in the section where a weight is `1`
  have key : ∀ T : Finset (Fin (n + m) × ℝ), ∃ Θ : W ≃ₘ⟮I, I⟯ W,
      (∀ z ∈ I.boundary W ∪ K, Θ z = z) ∧
      (∀ x, ∀ σ ∈ window (relPer n m) x,
        p (Θ (relGerm b a x (σ, 0))) = p (relGerm b a x (σ, 0))) ∧
      IsRelLinkParam I univ ξ (fun i q => Θ (b i q)) (fun j q => Θ (a j q)) ∧
      Relation.EqvGen (Directed.RelBandIsotopic I univ ξ) (bandSet b ∪ arcSet a)
        (bandSet (fun i q => Θ (b i q)) ∪ arcSet fun j q => Θ (a j q)) ∧
      (∀ x, ∀ σ ∈ window (relPer n m) x,
        relGerm b a x (σ, 0) = s (p (relGerm b a x (σ, 0))) →
        Θ (relGerm b a x (σ, 0)) = s (p (relGerm b a x (σ, 0)))) ∧
      ∀ w ∈ T, ∀ σ ∈ window (relPer n m) w.1, μ w σ = 1 →
        Θ (relGerm b a w.1 (σ, 0)) = s (p (relGerm b a w.1 (σ, 0))) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      exact ⟨Diffeomorph.refl I W ∞, fun _ _ => rfl, fun _ _ _ => rfl, h.isRelLinkParam,
        Relation.EqvGen.refl _, fun _ _ _ hs => hs,
        fun w hw => absurd hw (Finset.notMem_empty w)⟩
    | insert w T hwT ih =>
      obtain ⟨Θ, hΘZ, hΘp, hΘparam, hΘiso, hΘsec, hΘT⟩ := ih
      have hμwin : tsupport (μ w) ⊆ window (relPer n m) w.1 := by
        cases hx : relPer n m w.1
        · rw [window_eq_Icc hx]
          exact (hμarc w hx).trans fun σ hσ =>
            ⟨(half_pos hδ).le.trans hσ.1.le, by linarith [hσ.2, half_pos hδ]⟩
        · rw [window_eq_univ hx]
          exact subset_univ _
      have hμZ : ∀ σ ∈ tsupport (μ w), ∀ z ∈ I.boundary W ∪ K, I.IsInteriorPoint z →
          p z ≠ p (relGerm b a w.1 (σ, 0)) := by
        intro σ hσ z hz hzint heq
        rcases hz with hz | hz
        · exact (I.isInteriorPoint_iff_not_isBoundaryPoint z).1 hzint hz
        · have hzone : p (relGerm b a w.1 (σ, 0)) ∈ zone χ (δ / 2) := heq ▸ hKzone z hz
          obtain ⟨hx, hσc⟩ := hba₂.mem_collar_of_mem_zone hps.proj_section hst h₂.isClean
            le_rfl (hμwin hσ) hzone
          have h1 := hμarc w hx hσ
          rcases hσc with hc | hc
          · exact absurd hc.2 (not_le.2 h1.1)
          · exact absurd hc.1 (not_le.2 h1.2)
      obtain ⟨Θ₁, h1, h2, h3, h4, h5, h6⟩ := hba.exists_diffeomorph_of_window hE hp.1 hps hst
        h.isRegularOverOn hinj hZ subset_union_left Θ hΘp w.1 (hψ w) (hμ w) (hμper w) hμwin
        (hμsrc w) hμZ
      refine ⟨Θ.trans Θ₁, fun z hz => ?_, fun x σ hσ => h2 x σ hσ, h5 hΘparam, ?_,
        fun x σ hσ hs => h3 x σ hσ (hΘsec x σ hσ hs), ?_⟩
      · change Θ₁ (Θ z) = z
        rw [hΘZ z hz, h1 z hz]
      · refine Relation.EqvGen.trans _ _ _ hΘiso (Relation.EqvGen.rel _ _ ?_)
        have h7 := h6 _ ⟨n, m, _, _, hΘparam, rfl⟩
        rwa [image_union, ← bandSet_comp, ← arcSet_map] at h7
      · intro w' hw' σ hσ hμ1'
        rcases Finset.mem_insert.1 hw' with rfl | hw'T
        · exact h4 σ hσ hμ1'
        · exact h3 w'.1 σ hσ (hΘT w' hw'T σ hσ hμ1')
  -- finitely many windows cover the centre lines
  have hcover : ∀ x : Fin (n + m), ∃ ts : Finset ℝ, ∀ σ ∈ Icc (0 : ℝ) 1,
      (relPer n m x = false → σ ∈ Icc δ (1 - δ)) → ∃ t ∈ ts, μ (x, t) σ = 1 := by
    intro x
    cases hx : relPer n m x
    · obtain ⟨ts, -, hsub⟩ := (isCompact_Icc (a := δ) (b := 1 - δ)).elim_nhds_subcover
        (fun t => {σ | μ (x, t) σ = 1})
        (fun t ht => hμ1 (x, t) (Or.inr ⟨by linarith [ht.1], by linarith [ht.2]⟩))
      refine ⟨ts, fun σ _ hσ => ?_⟩
      obtain ⟨t, ht, hσt⟩ := mem_iUnion₂.1 (hsub (hσ rfl))
      exact ⟨t, ht, hσt⟩
    · obtain ⟨ts, -, hsub⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).elim_nhds_subcover
        (fun t => {σ | μ (x, t) σ = 1}) (fun t _ => hμ1 (x, t) (Or.inl hx))
      refine ⟨ts, fun σ hσ _ => ?_⟩
      obtain ⟨t, ht, hσt⟩ := mem_iUnion₂.1 (hsub hσ)
      exact ⟨t, ht, hσt⟩
  choose ts hts using hcover
  obtain ⟨Θ, hΘZ, hΘp, hΘparam, hΘiso, hΘsec, hΘT⟩ :=
    key (Finset.univ.biUnion fun x => (ts x).image (Prod.mk x))
  have hmemT : ∀ x, ∀ t ∈ ts x,
      (x, t) ∈ Finset.univ.biUnion fun x => (ts x).image (Prod.mk x) := fun x t ht =>
    Finset.mem_biUnion.2 ⟨x, Finset.mem_univ x, Finset.mem_image_of_mem _ ht⟩
  -- every point of a centre line goes to the section
  have hall : ∀ x, ∀ σ ∈ window (relPer n m) x,
      Θ (relGerm b a x (σ, 0)) = s (p (relGerm b a x (σ, 0))) := by
    intro x σ hσ
    cases hx : relPer n m x
    · rw [window_eq_Icc hx] at hσ
      by_cases hσδ : σ ≤ δ ∨ 1 - δ ≤ σ
      · exact hΘsec x σ (Icc_subset_window _ x hσ) (hends x hx σ hσ hσδ)
      · rw [not_or, not_le, not_le] at hσδ
        obtain ⟨t, ht, hμt⟩ := hts x σ hσ fun _ => ⟨hσδ.1.le, hσδ.2.le⟩
        exact hΘT (x, t) (hmemT x t ht) σ (Icc_subset_window _ x hσ) hμt
    · have h01 : Int.fract σ ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg σ, (Int.fract_lt_one σ).le⟩
      have hper : Function.Periodic (fun t => relGerm b a x (t, 0)) 1 := fun t =>
        hba.relGerm_add_one hx t 0
      have e1 := hper.int_mul ⌊σ⌋ (Int.fract σ)
      rw [mul_one, Int.fract_add_floor] at e1
      obtain ⟨t, ht, hμt⟩ := hts x _ h01 fun hf => absurd hf (by simp [hx])
      rw [e1]
      exact hΘT (x, t) (hmemT x t ht) _ (Icc_subset_window _ x h01) hμt
  -- the new parametrisation is good
  have hcol' : IsCollared s χ (δ / 2) fun j q => Θ (a j q) := by
    refine ⟨hcolζ.1, hcolζ.2.1, fun j => ?_⟩
    obtain ⟨i, i', hii⟩ := hcolζ.2.2 j
    refine ⟨i, i', fun σ hσ t ht => ?_⟩
    have hK1 : collarBand s (χ i) (σ, -t) ∈ K := by
      rw [hK]
      exact mem_iUnion.2 ⟨i, (σ, -t), ⟨hσ, by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
    have hK2 : collarBand s (χ i') (σ, t) ∈ K := by
      rw [hK]
      exact mem_iUnion.2 ⟨i', (σ, t), ⟨hσ, ht⟩, rfl⟩
    change Θ (a j (σ, t)) = _ ∧ Θ (a j (1 - σ, t)) = _
    rw [(hii σ hσ t ht).1, (hii σ hσ t ht).2]
    exact ⟨hΘZ _ (Or.inr hK1), hΘZ _ (Or.inr hK2)⟩
  have hcomp : ∀ x q,
      relGerm (fun i q => Θ (b i q)) (fun j q => Θ (a j q)) x q = Θ (relGerm b a x q) := by
    intro x q
    induction x using Fin.addCases with
    | left i => simp
    | right j => simp
  obtain ⟨hgen, hcross⟩ := h₂.of_proj_eq hps hst hΘparam hcol' le_rfl
    (fun x σ hσ => by
      rw [hcomp x (σ, 0)]
      exact hΘp x σ hσ)
    (fun x σ hσ hz => by
      rw [hcomp x (σ, 0)]
      exact hΘZ _ (Or.inr (hsec x σ hσ hz)))
  refine ⟨Θ, hgen, subset_empty_iff.1 (hsimple ▸ hcross), fun x hx => ?_, hΘiso⟩
  obtain ⟨y, σ, hσ, rfl⟩ := mem_relCoreSet_iff.1 hx
  exact hall y σ hσ

end Skein.RelFibred
