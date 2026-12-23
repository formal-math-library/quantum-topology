import Canon.Other.Proofs.Lemmas.Manifold.ConstrainedBand
import Canon.Other.Proofs.Lemmas.Manifold.LevelSurfaceEuler
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Width
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.SmallWidths
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Splitting
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Differentials

/-!
# The collar of a disc system that keeps a sheet

Let a sheet cross a disc system transversally. The levels `|ψ - 1|² · height = δ` of small `δ` are
regular and transversal to the sheet. So what of the piece lies off the discs and above a positive
level deforms onto what lies above a fixed small one, the sheet moving in itself and the rest
outside it.

## Main results

* `Canon.Sutured.Piece.IsDiscSystem.eventually_regular_level`,
  `Canon.Sutured.Piece.IsDiscSystem.eventually_regular_weight`
* `Canon.Sutured.Piece.eventually_levelPush`, `Canon.Sutured.Piece.IsDiscSystem.eventually_collar`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece.IsDiscSystem

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P : Piece N} {ψ φ : N → ℂ}

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- A function and a constant are independent where the differential of the function is not
zero. -/
private theorem surjective_prodMk_const {h : N → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {x : N}
    (hne : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × (Fin 0 → ℝ)) (fun y => (h y, (0 : Fin 0 → ℝ))) x) := by
  intro p
  obtain ⟨w, hw⟩ := exists_mfderiv_single hne p.1
  exact ⟨w, (mfderiv_pair_apply ((hh x).mdifferentiableAt (by simp)) mdifferentiableAt_const
    w).trans (Prod.ext hw (Subsingleton.elim _ _))⟩

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- The weight of the levels. -/
private theorem contMDiff_weight (hψ : P.IsDiscSystem ψ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => cutGauge ψ y * P.height y :=
  (contMDiff_cutGauge hψ.contMDiff).mul P.isCompactSide.contMDiff

omit [T2Space N] [SigmaCompactSpace N] in
/-- The levels of small weight are regular. -/
theorem eventually_regular_level (hψ : P.IsDiscSystem ψ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ P.side, cutGauge ψ x * P.height x = δ →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => cutGauge ψ y * P.height y) x ≠ 0 := by
  have hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ P.height := P.isCompactSide.contMDiff
  have hψi : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (ψ y).im :=
    Complex.imCLM.contMDiff.comp hψ.contMDiff
  have hmd : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ∀ x,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x := fun hf x => (hf x).mdifferentiableAt (by simp)
  refine (eventually_surjective_cutGauge_mul hψ.contMDiff hψ.norm_eq_one
    (F := fun _ => (0 : Fin 0 → ℝ)) contMDiff_const P.isCompactSide.isCompact subset_rfl
    (fun x _ h0 _ => surjective_prodMk_const hh (P.isCompactSide.regular x h0))
    (fun x hx _ h1 => surjective_prodMk_const hψi (hψ.regular x ⟨hx, h1⟩))
    (fun x hx h0 h1 p => ?_)).mono fun δ h x hx he h0 => ?_
  · obtain ⟨w, hw, hw'⟩ := exists_mfderiv_pair (hmd hh x) (hmd hψi x)
      (hψ.transverse_edge x ⟨hx, h1⟩ h0) (show ℝ × ℝ × (Fin 0 → ℝ) from p).1
      (show ℝ × ℝ × (Fin 0 → ℝ) from p).2.1
    exact ⟨w, (mfderiv_pair_apply (hmd hh x) ((hmd hψi x).prodMk_space mdifferentiableAt_const)
      w).trans (Prod.ext hw ((mfderiv_pair_apply (hmd hψi x) mdifferentiableAt_const w).trans
        (Prod.ext hw' (Subsingleton.elim _ _))))⟩
  · obtain ⟨w, hw⟩ := h x hx he (show ℝ × (Fin 0 → ℝ) from (1, 0))
    have hw' := congrArg Prod.fst
      ((mfderiv_pair_apply (hmd (contMDiff_weight hψ) x) mdifferentiableAt_const w).symm.trans hw)
    exact (one_ne_zero : (1 : ℝ) ≠ 0) (hw'.symm.trans (DFunLike.congr_fun h0 w))

/-- Where the small levels of `|f - 1|² · height` are regular and transversal to the ones of `g`, a
flow raises that weight at unit speed between positive levels, keeping these ones. -/
theorem _root_.Canon.Sutured.Piece.eventually_levelPush {f g : N → ℂ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g)
    (hgn : ∀ x ∈ P.side, ‖g x‖ = 1)
    (hlev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (∀ x ∈ P.side, cutGauge f x * P.height x = δ →
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => cutGauge f y * P.height y) x ≠ 0) ∧
      ∀ x ∈ P.sheet g, cutGauge f x * P.height x = δ →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
          (fun y => (cutGauge f y * P.height y, (g y).im)) x)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ a ∈ Ioc 0 δ, ∃ Φ : ℝ → N → N,
      (Continuous fun p : ℝ × N => Φ p.1 p.2) ∧ (∀ x, Φ 0 x = x) ∧
      (∀ s t x, Φ (s + t) x = Φ s (Φ t x)) ∧
      ∀ x, cutGauge f x * P.height x ∈ Icc a δ →
        ∀ t ∈ Icc (a - cutGauge f x * P.height x) (δ - cutGauge f x * P.height x),
          cutGauge f (Φ t x) * P.height (Φ t x) = cutGauge f x * P.height x + t ∧
            (g (Φ t x) = 1 ↔ g x = 1) := by
  obtain ⟨η, hη, hηs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hlev
  filter_upwards [Ioc_mem_nhdsGT hη] with δ hδ a ha
  set u : N → ℝ := fun y => cutGauge f y * P.height y
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u := (contMDiff_cutGauge hf).mul P.isCompactSide.contMDiff
  have hin : ∀ x, 0 < u x → 0 < P.height x := fun x hx =>
    pos_of_mul_pos_right hx (Complex.normSq_nonneg _)
  have hC : IsCompact (u ⁻¹' Icc a δ) := P.isCompactSide.isCompact.of_isClosed_subset
    (isClosed_Icc.preimage hu.continuous) fun x hx => (hin x (ha.1.trans_le hx.1)).le
  have hreg : ∀ x ∈ u ⁻¹' Icc a δ, x ∈ P.side ∧ u x ∈ Ioc 0 η := fun x hx =>
    ⟨(hin x (ha.1.trans_le hx.1)).le, ha.1.trans_le hx.1, hx.2.trans hδ.2⟩
  have hi : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (g y).im :=
    Complex.imCLM.contMDiff.comp hg
  obtain ⟨Φ, hΦ, h0, hadd, hmove⟩ := exists_band_push (K := (univ : Set N))
    (J := (∅ : Set Unit)) (σ := fun _ y => (g y).im) (Z := fun _ => g ⁻¹' {1}) (a := a) (b := δ)
    hu (fun _ => hi) (by rwa [univ_inter])
    (fun _ => isClosed_singleton.preimage hg.continuous)
    (fun x hx c v => by
      obtain ⟨hxs, hxu⟩ := hreg x hx.2
      by_cases h1 : g x = 1
      · obtain ⟨w, hw, hw'⟩ := exists_mfderiv_pair ((hu x).mdifferentiableAt (by simp))
          ((hi x).mdifferentiableAt (by simp)) ((hηs hxu).2 x ⟨hxs, h1⟩ rfl) c (v ())
        exact ⟨w, hw, fun i _ => hw'⟩
      · obtain ⟨w, hw⟩ := exists_mfderiv_single ((hηs hxu).1 x hxs rfl) c
        exact ⟨w, hw, fun i hi => absurd hi h1⟩)
    (fun _ x _ hx => by simp [show g x = 1 from hx]) (fun _ _ j hj => absurd hj (notMem_empty j))
    (fun x _ => Eventually.of_forall fun y _ _ _ => mem_univ y)
    (fun _ x _ h1 => by
      have hre : ∀ᶠ y in 𝓝 x, 0 < (g y).re :=
        (Complex.continuous_re.comp hg.continuous).continuousAt.eventually_const_lt
          (by simp [show g x = 1 from h1])
      filter_upwards [hre] with y hy hyC hyim
      have hn := hgn y (hin y (ha.1.trans_le hyC.2.1)).le
      have him : (g y).im = 0 := hyim () h1
      refine Complex.ext ?_ (by simpa using him)
      rw [Complex.norm_eq_sqrt_sq_add_sq, him, zero_pow two_ne_zero, add_zero,
        Real.sqrt_sq hy.le] at hn
      simpa using hn)
  refine ⟨Φ, hΦ, h0, hadd, fun x hx t ht => ?_⟩
  obtain ⟨-, heq, hZ⟩ := hmove x ⟨mem_univ x, hx⟩ t ht
  exact ⟨heq, hZ ()⟩

variable (hψ : P.IsDiscSystem ψ) (hφ : P.IsSheet φ) (hpos : IsTransversal P ψ φ)
include hψ hφ hpos

omit [T2Space N] [SigmaCompactSpace N] in
/-- The levels of small weight are regular, and transversal to the sheet. -/
theorem eventually_regular_weight :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), (∀ x ∈ P.side, cutGauge ψ x * P.height x = δ →
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => cutGauge ψ y * P.height y) x ≠ 0) ∧
      ∀ x ∈ P.sheet φ, cutGauge ψ x * P.height x = δ →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
          (fun y => (cutGauge ψ y * P.height y, (φ y).im)) x) := by
  have hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ P.height := P.isCompactSide.contMDiff
  have hψi : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (ψ y).im :=
    Complex.imCLM.contMDiff.comp hψ.contMDiff
  have hφi : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im :=
    Complex.imCLM.contMDiff.comp hφ.contMDiff
  have hmd : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ∀ x,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x := fun hf x => (hf x).mdifferentiableAt (by simp)
  have hsheet : IsCompact (P.sheet φ) :=
    P.isCompactSide.isCompact.inter_right (isClosed_singleton.preimage hφ.contMDiff.continuous)
  refine (eventually_regular_level hψ).and (eventually_surjective_cutGauge_mul hψ.contMDiff
    hψ.norm_eq_one hφi hsheet (fun _ hx => hx.1) (fun x hx h0 _ => hφ.transverse x h0 hx.2)
    (fun x hx _ h1 => surjective_mfderiv_swap_pair (hmd hψi x) (hmd hφi x)
      (hpos.transverse x ⟨hx.1, h1⟩ hx.2))
    (fun x hx h0 h1 p => ?_))
  obtain ⟨w, h1', h2', h3'⟩ := exists_mfderiv_triple (hmd hh x) (hmd hφi x) (hmd hψi x)
      (hpos.transverse_edge x ⟨hx.1, h1⟩ h0 hx.2) (show ℝ × ℝ × ℝ from p).1
      (show ℝ × ℝ × ℝ from p).2.2 (show ℝ × ℝ × ℝ from p).2.1
  exact ⟨w, (mfderiv_pair_apply (hmd hh x) ((hmd hψi x).prodMk_space (hmd hφi x)) w).trans
      (Prod.ext h1' ((mfderiv_pair_apply (hmd hψi x) (hmd hφi x) w).trans (Prod.ext h3' h2')))⟩

/-- **The collar.** For all small `δ` and positive `a ≤ δ` a flow raises the weight at unit speed
between the levels `a` and `δ`, keeping the sheet. -/
theorem eventually_collar :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ a ∈ Ioc 0 δ, ∃ Φ : ℝ → N → N,
      (Continuous fun p : ℝ × N => Φ p.1 p.2) ∧ (∀ x, Φ 0 x = x) ∧
      (∀ s t x, Φ (s + t) x = Φ s (Φ t x)) ∧
      ∀ x, cutGauge ψ x * P.height x ∈ Icc a δ →
        ∀ t ∈ Icc (a - cutGauge ψ x * P.height x) (δ - cutGauge ψ x * P.height x),
          cutGauge ψ (Φ t x) * P.height (Φ t x) = cutGauge ψ x * P.height x + t ∧
            (φ (Φ t x) = 1 ↔ φ x = 1) :=
  Piece.eventually_levelPush hψ.contMDiff hφ.contMDiff hφ.norm_eq_one
    (eventually_regular_weight hψ hφ hpos)

end Canon.Sutured.Piece.IsDiscSystem

end
