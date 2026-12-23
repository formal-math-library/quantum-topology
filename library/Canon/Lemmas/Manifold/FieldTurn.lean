/-
Turning a field transverse to a compact piece of a codimension two zero set.
-/
import Canon.Lemmas.Manifold.GermExtension

/-!
# Turning transverse fields along a compact set

Let the functions `F₁`, `F₂` vanish on the compact set `P` and let their differentials be dual
there to two fields `ν₁`, `ν₂`.  A field `v` along `P` is transverse to the common zero set when
the pair `(dF₁ v, dF₂ v)` has no zero.  Any smooth path of transverse fields is realised by an
ambient isotopy which fixes `P` and is supported in a given neighbourhood of it.

The germs of the isotopy are explicit: in the normal plane they are the similarities which take
the pair of the field at time `0` to the pair at time `r`.

## Main results

* `Manifold.exists_supportedFamily_turning`: the isotopy.
-/

open Set Function Filter
open scoped ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A path of transverse fields along a compact set is realised by an isotopy fixing the
set.** -/
theorem exists_supportedFamily_turning {O P W : Set E} (hO : IsOpen O) (hP : IsCompact P)
    (hPO : P ⊆ O) (hW : IsOpen W) (hPW : P ⊆ W) {F₁ F₂ : E → ℝ} {ν₁ ν₂ : E → E}
    (hF₁ : ContDiffOn ℝ ∞ F₁ W) (hF₂ : ContDiffOn ℝ ∞ F₂ W)
    (hν₁ : ContDiffOn ℝ ∞ ν₁ W) (hν₂ : ContDiffOn ℝ ∞ ν₂ W)
    (hz : ∀ p ∈ P, F₁ p = 0 ∧ F₂ p = 0)
    (h₁ : ∀ p ∈ P, fderiv ℝ F₁ p (ν₁ p) = 1 ∧ fderiv ℝ F₂ p (ν₁ p) = 0)
    (h₂ : ∀ p ∈ P, fderiv ℝ F₁ p (ν₂ p) = 0 ∧ fderiv ℝ F₂ p (ν₂ p) = 1)
    {N : ℝ → E → E} (hN : ContDiffOn ℝ ∞ (uncurry N) (univ ×ˢ W))
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ P,
      fderiv ℝ F₁ p (N s p) ≠ 0 ∨ fderiv ℝ F₂ p (N s p) ≠ 0) :
    ∃ Θ : ℝ → E → E, IsSupportedFamily O Θ ∧ (∀ t, ∀ p ∈ P, Θ t p = p) ∧
      ∀ p ∈ P, fderiv ℝ (Θ 1) p (N 0 p) = N 1 p := by
  let a : ℝ → E → ℝ := fun r p => fderiv ℝ F₁ p (N r p)
  let b : ℝ → E → ℝ := fun r p => fderiv ℝ F₂ p (N r p)
  let m : ℝ → E → E := fun r p => b r p • ν₁ p - a r p • ν₂ p
  let n : E → ℝ := fun p => a 0 p * a 0 p + b 0 p * b 0 p
  have ha : ContDiffOn ℝ ∞ (uncurry a) (univ ×ˢ W) :=
    ((hF₁.fderiv_of_isOpen hW le_rfl).comp contDiff_snd.contDiffOn fun x hx => hx.2).clm_apply hN
  have hb : ContDiffOn ℝ ∞ (uncurry b) (univ ×ˢ W) :=
    ((hF₂.fderiv_of_isOpen hW le_rfl).comp contDiff_snd.contDiffOn fun x hx => hx.2).clm_apply hN
  have hm : ContDiffOn ℝ ∞ (uncurry m) (univ ×ˢ W) :=
    (hb.smul (hν₁.comp contDiff_snd.contDiffOn fun x hx => hx.2)).sub
      (ha.smul (hν₂.comp contDiff_snd.contDiffOn fun x hx => hx.2))
  have h0 : ContDiffOn ℝ ∞ (fun p : E => ((0 : ℝ), p)) W :=
    (contDiff_const.prodMk contDiff_id).contDiffOn
  have h0W : MapsTo (fun p : E => ((0 : ℝ), p)) W (univ ×ˢ W) := fun x hx => ⟨mem_univ _, hx⟩
  have hn : ContDiffOn ℝ ∞ n W := ((ha.comp h0 h0W).mul (ha.comp h0 h0W)).add ((hb.comp h0 h0W).mul (hb.comp h0 h0W))
  let W' : Set E := W ∩ n ⁻¹' Ioi 0
  have hW' : IsOpen W' := hn.continuousOn.isOpen_inter_preimage hW isOpen_Ioi
  have hsq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ P, 0 < a s p * a s p + b s p * b s p := by
    intro s hs p hp
    rcases hne s hs p hp with h | h
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.2 h) (mul_self_nonneg _)
    · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.2 h)
  have hPW' : P ⊆ W' := fun p hp => ⟨hPW hp, hsq 0 ⟨le_rfl, zero_le_one⟩ p hp⟩
  let G₁ : ℝ → E → E := fun r p =>
    (a 0 p / n p) • (N r p - N 0 p) + (b 0 p / n p) • (m r p - m 0 p)
  let G₂ : ℝ → E → E := fun r p =>
    (b 0 p / n p) • (N r p - N 0 p) - (a 0 p / n p) • (m r p - m 0 p)
  let f : ℝ → E → E := fun r p => p + (F₁ p • G₁ r p + F₂ p • G₂ r p)
  have hU : (univ ×ˢ W' : Set (ℝ × E)) ⊆ univ ×ˢ W := prod_mono_right inter_subset_left
  have hS : ContDiffOn ℝ ∞ (fun x : ℝ × E => x.2) (univ ×ˢ W') := contDiff_snd.contDiffOn
  have hSW : MapsTo (fun x : ℝ × E => x.2) (univ ×ˢ W') W := fun x hx => hx.2.1
  have hn0 : ∀ x ∈ (univ ×ˢ W' : Set (ℝ × E)), n x.2 ≠ 0 := fun x hx => (mem_Ioi.1 hx.2.2).ne'
  have hda := ((ha.comp h0 h0W).comp hS hSW).div (hn.comp hS hSW) hn0
  have hdb := ((hb.comp h0 h0W).comp hS hSW).div (hn.comp hS hSW) hn0
  have hdN := (hN.mono hU).sub ((hN.comp h0 h0W).comp hS hSW)
  have hdm := (hm.mono hU).sub ((hm.comp h0 h0W).comp hS hSW)
  have hG₁ : ContDiffOn ℝ ∞ (uncurry G₁) (univ ×ˢ W') := (hda.smul hdN).add (hdb.smul hdm)
  have hG₂ : ContDiffOn ℝ ∞ (uncurry G₂) (univ ×ˢ W') := (hdb.smul hdN).sub (hda.smul hdm)
  have hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ W') :=
    contDiff_snd.contDiffOn.add (((hF₁.comp hS hSW).smul hG₁).add ((hF₂.comp hS hSW).smul hG₂))
  have hG0 : ∀ p, G₁ 0 p = 0 ∧ G₂ 0 p = 0 := fun p => by simp [G₁, G₂]
  have hfixP : ∀ r, ∀ p ∈ P, f r p = p := fun r p hp => by simp [f, hz p hp]
  have hD : ∀ r, ∀ p ∈ P, HasFDerivAt (f r) (ContinuousLinearMap.id ℝ E +
      ((fderiv ℝ F₁ p).smulRight (G₁ r p) + (fderiv ℝ F₂ p).smulRight (G₂ r p))) p := by
    intro r p hp
    have hWn : W ∈ 𝓝 p := hW.mem_nhds (hPW hp)
    have hFd : ∀ {F : E → ℝ}, ContDiffOn ℝ ∞ F W → HasFDerivAt F (fderiv ℝ F p) p := fun hF =>
      ((hF.contDiffAt hWn).differentiableAt (by simp)).hasFDerivAt
    have hGd : ∀ {G : ℝ → E → E}, ContDiffOn ℝ ∞ (uncurry G) (univ ×ˢ W') →
        HasFDerivAt (G r) (fderiv ℝ (G r) p) p := fun {G} hG => by
      have h : ContDiffOn ℝ ∞ (G r) W' :=
        hG.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun x hx => ⟨mem_univ _, hx⟩
      exact ((h.contDiffAt (hW'.mem_nhds (hPW' hp))).differentiableAt (by simp)).hasFDerivAt
    have key := (hasFDerivAt_id p).add
      (((hFd hF₁).smul (hGd hG₁)).add ((hFd hF₂).smul (hGd hG₂)))
    simp only [hz p hp, zero_smul, zero_add] at key
    exact key
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ P, Bijective (fderiv ℝ (f s) p) := by
    intro s hs p hp
    rw [(hD s p hp).fderiv]
    set A := ContinuousLinearMap.id ℝ E +
      ((fderiv ℝ F₁ p).smulRight (G₁ s p) + (fderiv ℝ F₂ p).smulRight (G₂ s p)) with hA
    have hinj : Injective A := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hv' : v + (fderiv ℝ F₁ p v • G₁ s p + fderiv ℝ F₂ p v • G₂ s p) = 0 := by
        simpa [hA] using hv
      have hn' := (hsq 0 ⟨le_rfl, zero_le_one⟩ p hp).ne'
      have hs' := hsq s hs p hp
      have e₁ := congrArg (fderiv ℝ F₁ p) hv'
      have e₂ := congrArg (fderiv ℝ F₂ p) hv'
      simp only [G₁, G₂, m, n, map_add, map_sub, map_smul, map_zero, smul_eq_mul, h₁ p hp,
        h₂ p hp, mul_one, mul_zero, sub_zero, zero_sub] at e₁ e₂
      simp only [a, b] at e₁ e₂ hn' hs'
      set A₀ := fderiv ℝ F₁ p (N 0 p)
      set B₀ := fderiv ℝ F₂ p (N 0 p)
      set A₁ := fderiv ℝ F₁ p (N s p)
      set B₁ := fderiv ℝ F₂ p (N s p)
      set x := fderiv ℝ F₁ p v
      set y := fderiv ℝ F₂ p v
      have hd : A₀ ^ 2 + B₀ ^ 2 ≠ 0 := by rwa [sq, sq]
      have q₁ : (A₀ * x + B₀ * y) * A₁ + (B₀ * x - A₀ * y) * B₁ = 0 := by
        linear_combination (norm := (field_simp; ring)) (A₀ * A₀ + B₀ * B₀) * e₁
      have q₂ : (A₀ * x + B₀ * y) * B₁ - (B₀ * x - A₀ * y) * A₁ = 0 := by
        linear_combination (norm := (field_simp; ring)) (A₀ * A₀ + B₀ * B₀) * e₂
      have u₁ : A₀ * x + B₀ * y = 0 :=
        (mul_eq_zero.1 (show (A₀ * x + B₀ * y) * (A₁ * A₁ + B₁ * B₁) = 0 by
          linear_combination A₁ * q₁ + B₁ * q₂)).resolve_right hs'.ne'
      have u₂ : B₀ * x - A₀ * y = 0 :=
        (mul_eq_zero.1 (show (B₀ * x - A₀ * y) * (A₁ * A₁ + B₁ * B₁) = 0 by
          linear_combination B₁ * q₁ - A₁ * q₂)).resolve_right hs'.ne'
      have hA₁ : x = 0 ∧ y = 0 :=
        ⟨(mul_eq_zero.1 (show x * (A₀ * A₀ + B₀ * B₀) = 0 by
            linear_combination A₀ * u₁ + B₀ * u₂)).resolve_right hn',
          (mul_eq_zero.1 (show y * (A₀ * A₀ + B₀ * B₀) = 0 by
            linear_combination B₀ * u₁ - A₀ * u₂)).resolve_right hn'⟩
      simpa [hA₁] using hv'
    exact ⟨hinj, (LinearMap.injective_iff_surjective (f := (A : E →ₗ[ℝ] E))).1 hinj⟩
  obtain ⟨Θ, τ, hΘ, -, -, hfix, -, -, hτ1, -, hag⟩ :=
    exists_supportedFamily_extending_fixing hP hW' hPW' hf
      (fun y _ => by simp [f, hG0 y]) hO isOpen_empty (fun _ y hy => hy.1.elim)
      (fun s _ x hx y hy e => by rwa [hfixP s x hx, hfixP s y hy] at e) hder
      (fun s _ p hp => Or.inl (by rw [hfixP s p hp]; exact hPO hp))
      (A₀ := P) hP.isClosed (fun s _ y hy => hfixP s y hy.1) (fun _ _ _ hy _ => hy)
  refine ⟨Θ, hΘ, hfix, fun p hp => ?_⟩
  have he : Θ 1 =ᶠ[𝓝 p] f 1 := by
    filter_upwards [hag.filter_mono (nhds_le_nhdsSet hp)] with y hy
    rw [hy 1, hτ1]
  rw [he.fderiv_eq, (hD 1 p hp).fderiv]
  have hn' : n p ≠ 0 := (hsq 0 ⟨le_rfl, zero_le_one⟩ p hp).ne'
  simp only [add_apply, ContinuousLinearMap.coe_id', id_eq,
    ContinuousLinearMap.smulRight_apply]
  change N 0 p + (a 0 p • G₁ 1 p + b 0 p • G₂ 1 p) = N 1 p
  have key : a 0 p • G₁ 1 p + b 0 p • G₂ 1 p = N 1 p - N 0 p := by
    simp only [G₁, G₂]
    match_scalars <;> field_simp [n] <;> ring
  rw [key, add_sub_cancel]

end Manifold
