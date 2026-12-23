import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.HalfDiscChart
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.SheetDisc

/-!
# Half disc coordinates in a level

A disc in a regular level is cut out there by `0 ≤ h` and `c ≤ 0`, two functions which are
independent of the level at their zeros, and it meets the zeros of `c` in a connected set and
meets those of `h`. Then the level has coordinates near the disc in which it is the upper half
disc, `h` has the sign of the imaginary part and, above, `c` that of the distance from the origin
less one.

## Main results

* `Canon.Sutured.exists_squarePlane`
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O D : Set N} {G : N → ℝ} {σ : Bool → N → ℝ}

/-- The differential of `G` and those of the functions that vanish at the point take all values. -/
def IndependentAt (G : N → ℝ) (σ : Bool → N → ℝ) (x : N) : Prop :=
  ∀ (a : ℝ) (v : Bool → ℝ), ∃ w : TangentSpace (𝓡 3) x, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G x w = a ∧
    ∀ b, σ b x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (σ b) x w = v b

/-- Where the functions are independent of the level, the level is regular. -/
theorem IndependentAt.mfderiv_ne_zero {x : N} (h : IndependentAt G σ x) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G x ≠ 0 := fun h0 => by
  obtain ⟨w, hw, -⟩ := h 1 0
  rw [h0] at hw
  exact (zero_ne_one : (0 : ℝ) ≠ 1) hw

/-- On a plane in the level the functions that vanish are independent. -/
private theorem exists_fderiv_comp_plane_eq (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G)
    (hσ : ∀ b, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (σ b)) {k₀ : ℂ → N}
    (hk₀ : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ k₀) (hk₀G : ∀ w, G (k₀ w) = 0) {w : ℂ}
    (hind : IndependentAt G σ (k₀ w)) {L : N → ℂ} (hL : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ L (k₀ w))
    (hLk : ∀ᶠ v in 𝓝 w, L (k₀ v) = v) (v : Bool → ℝ) :
    ∃ u, ∀ b, σ b (k₀ w) = 0 → fderiv ℝ (σ b ∘ k₀) w u = v b := by
  have hkd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) k₀ w := hk₀.mdifferentiableAt (by simp)
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G (k₀ w)
  let T : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ) (𝓡 3) k₀ w
  have hT : Injective T := fun p q hpq => by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun v => v) w
        ((mfderiv (𝓡 3) 𝓘(ℝ, ℂ) L (k₀ w)).comp (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) k₀ w)) :=
      ((hL.mdifferentiableAt (by simp)).hasMFDerivAt.comp w hkd.hasMFDerivAt).congr_of_eventuallyEq
        (hLk.mono fun v hv => hv.symm)
    have h2 := h1.mfderiv.symm.trans mfderiv_id
    exact (DFunLike.congr_fun h2 p).symm.trans
      ((congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) L (k₀ w)) hpq).trans (DFunLike.congr_fun h2 q))
  have hAT : ∀ p, A (T p) = 0 := fun p => by
    have h : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun _ : ℂ => (0 : ℝ)) w (A.comp T) :=
      (((hG (k₀ w)).mdifferentiableAt (by simp)).hasMFDerivAt.comp w
        hkd.hasMFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun v => (hk₀G v).symm)
    exact DFunLike.congr_fun (h.mfderiv.symm.trans mfderiv_const) p
  have hrange : LinearMap.range T.toLinearMap = LinearMap.ker A.toLinearMap := by
    refine Submodule.eq_of_le_of_finrank_le (by rintro _ ⟨p, rfl⟩; exact hAT p) ?_
    rw [LinearMap.finrank_range_of_inj hT, Complex.finrank_real_complex]
    have h := A.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 (fun a => by
      obtain ⟨p, hp, -⟩ := hind a 0
      exact ⟨p, hp⟩), finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at h
    omega
  obtain ⟨p, hp, hpv⟩ := hind 0 v
  obtain ⟨u, rfl⟩ : p ∈ LinearMap.range T.toLinearMap := hrange ▸ hp
  refine ⟨u, fun b hb => ?_⟩
  have h : fderiv ℝ (σ b ∘ k₀) w =
      (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (σ b) (k₀ w)).comp T := by
    rw [← mfderiv_eq_fderiv]
    exact (((hσ b (k₀ w)).mdifferentiableAt (by simp)).hasMFDerivAt.comp w hkd.hasMFDerivAt).mfderiv
  exact (DFunLike.congr_fun h u).trans (hpv b hb)

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SecondCountableTopology N]

/-- **Half disc coordinates in a level.** -/
theorem exists_squarePlane (hO : IsOpen O) (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G)
    (hσ : ∀ b, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (σ b))
    (hind : ∀ x ∈ O, G x = 0 → IndependentAt G σ x)
    (hD : Nonempty (D ≃ₜ closedBall (0 : ℂ) 1)) (hDO : ∀ x ∈ D, x ∈ O ∧ G x = 0)
    (hside : ∀ x ∈ D, 0 ≤ σ false x ∧ σ true x ≤ 0)
    (hloc : ∀ x ∈ D, ∀ᶠ y in 𝓝 x, G y = 0 → 0 ≤ σ false y → σ true y ≤ 0 → y ∈ D)
    (hconn : IsPreconnected (D ∩ {y | σ true y = 0}))
    (htop : (D ∩ {y | σ true y = 0}).Nonempty) (hbot : (D ∩ {y | σ false y = 0}).Nonempty) :
    ∃ (j : ℂ → N) (V : Set ℂ), IsOpen V ∧ upperHalfBall ⊆ V ∧
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ j V ∧ InjOn j V ∧
      (∀ z ∈ V, ∃ L : N → ℂ, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ L (j z) ∧
        ∀ᶠ v in 𝓝 z, L (j v) = v) ∧
      j '' upperHalfBall = D ∧
      ∀ z ∈ V, (j z ∈ O ∧ G (j z) = 0) ∧
        ((0 < σ false (j z) ↔ 0 < z.im) ∧ (σ false (j z) = 0 ↔ z.im = 0)) ∧
        (0 ≤ z.im → (0 < σ true (j z) ↔ 1 < ‖z‖) ∧ (σ true (j z) = 0 ↔ ‖z‖ = 1)) := by
  obtain ⟨dh⟩ := hD
  obtain ⟨f, hf, hfD, -⟩ := exists_isDiscMap_of_homeomorph_closedBall dh
  obtain ⟨k₀, d, hk₀, hk₀i, hk₀O, hleft, hd, hdk⟩ := Chartwise.exists_plane_of_levelDisc hO hG
    (fun x hx h0 => (hind x hx h0).mfderiv_ne_zero) hf
    fun z hz => hDO _ (hfD ▸ mem_image_of_mem f hz)
  set C₀ : ℂ → ℝ := σ true ∘ k₀
  set H₀ : ℂ → ℝ := σ false ∘ k₀
  have hC₀ : ContDiff ℝ ∞ C₀ := contMDiff_iff_contDiff.1 ((hσ true).comp hk₀)
  have hH₀ : ContDiff ℝ ∞ H₀ := contMDiff_iff_contDiff.1 ((hσ false).comp hk₀)
  set K := d '' closedBall 0 1
  have hKD : k₀ '' K = D := by
    rw [image_image, ← hfD]
    exact image_congr fun z hz => hdk z hz
  have hmemK : ∀ {w}, k₀ w ∈ D → w ∈ K := fun {w} h => hk₀i.mem_set_image.1 (hKD.symm ▸ h)
  have hKmem : ∀ {w}, w ∈ K → k₀ w ∈ D := fun {w} h => hKD ▸ mem_image_of_mem k₀ h
  have hval : ∀ (w : ℂ) (v : Bool → ℝ), ∃ u, (C₀ w = 0 → fderiv ℝ C₀ w u = v true) ∧
      (H₀ w = 0 → fderiv ℝ H₀ w u = v false) := fun w v => by
    obtain ⟨L, hL, hLk⟩ := hleft w
    obtain ⟨u, hu⟩ := exists_fderiv_comp_plane_eq hG hσ hk₀ (fun z => (hk₀O z).2)
      (hind _ (hk₀O w).1 (hk₀O w).2) hL hLk v
    exact ⟨u, hu true, hu false⟩
  have hCreg : ∀ w, C₀ w = 0 → fderiv ℝ C₀ w ≠ 0 := fun w h0 h => by
    obtain ⟨u, hu, -⟩ := hval w 1
    simpa [h] using hu h0
  have hHreg : ∀ w, H₀ w = 0 → fderiv ℝ H₀ w ≠ 0 := fun w h0 h => by
    obtain ⟨u, -, hu⟩ := hval w 1
    simpa [h] using hu h0
  have hcross : ∀ w, C₀ w = 0 → H₀ w = 0 →
      Surjective (fderiv ℝ (fun z => (C₀ z, H₀ z)) w) := fun w h1 h2 p => by
    obtain ⟨u, hu1, hu2⟩ := hval w fun b => cond b p.1 p.2
    refine ⟨u, ?_⟩
    rw [(hC₀.differentiable (by simp) w).fderiv_prodMk (hH₀.differentiable (by simp) w)]
    exact Prod.ext (hu1 h1) (hu2 h2)
  have hpull : ∀ b, k₀ ⁻¹' {y | σ b y = 0} ∩ K = invFunOn k₀ K '' (D ∩ {y | σ b y = 0}) :=
    fun b => by
    have hinv : ∀ w ∈ K, invFunOn k₀ K (k₀ w) = w := fun w hw => hk₀i.injOn.leftInvOn_invFunOn hw
    refine Subset.antisymm (fun w ⟨h1, h2⟩ => ⟨k₀ w, ⟨hKmem h2, h1⟩, hinv w h2⟩) ?_
    rintro _ ⟨x, ⟨hx, hx0⟩, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hKD.superset hx
    rw [hinv w hw]
    exact ⟨hx0, hw⟩
  obtain ⟨e, V, he, he', hV, hHV, hVS, heH, hsigns⟩ := PlaneCurves.exists_halfDiscChart hC₀ hH₀ hd
    (fun w hw => hside _ (hKmem hw))
    (fun w hw => ((hk₀.continuous.tendsto w).eventually (hloc _ (hKmem hw))).mono
      fun v hv h1 h2 => hmemK (hv (hk₀O v).2 h1 h2))
    hCreg hHreg hcross
    (inter_comm _ K ▸ hpull true ▸ hconn.image _ ((continuousOn_invFunOn hd.isCompact_image
      hk₀.continuous.continuousOn hk₀i.injOn).mono (inter_subset_left.trans hKD.superset)))
    (inter_comm _ K ▸ hpull true ▸ htop.image _) (inter_comm _ K ▸ hpull false ▸ hbot.image _)
  refine ⟨k₀ ∘ e, V, hV, hHV,
    hk₀.comp_contMDiffOn ((contMDiffOn_iff_contDiffOn.2 he).mono hVS),
    (hk₀i.comp_injOn e.injOn).mono hVS, fun z hz => ?_, ?_,
    fun z hz => ⟨hk₀O (e z), hsigns z hz⟩⟩
  · have hzs := hVS hz
    obtain ⟨L, hL, hLk⟩ := hleft (e z)
    refine ⟨e.symm ∘ L, ?_, ?_⟩
    · have hLz : L (k₀ (e z)) = e z := hLk.self_of_nhds
      exact (contMDiffAt_iff_contDiffAt.2
        (he'.contDiffAt (e.open_target.mem_nhds (e.map_source hzs)))).comp_of_eq hL hLz
    · filter_upwards [(e.continuousAt hzs).eventually hLk, e.open_source.mem_nhds hzs] with v hv hvs
      exact (congrArg e.symm hv).trans (e.left_inv hvs)
  · rw [image_comp, heH, hKD]

end Canon.Sutured

end
