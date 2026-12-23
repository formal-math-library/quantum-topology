import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.Bent
import Canon.Other.Proofs.Lemmas.Manifold.MorseLemmaTwo

/-!
# A cobordism near a non-degenerate critical point in Morse coordinates

Near a non-degenerate critical point the surface is the graph of the critical value plus two
signed squares over an immersion of the plane in space.

## Main results

* `LinkCobordism.exists_morseParam`.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} (T : LinkCobordism L₀ L₁) {p : SpaceTime}

/-- Near a non-degenerate critical point the surface has coordinates in which the time is the
critical value plus signed squares: nearby points have small coordinates, and the tangent planes
are the images of the differential. -/
theorem exists_morseParam (hp : T.IsNondegenerateCriticalPoint p) :
    ∃ (f : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (σ ρ : ℝ), (σ = 1 ∨ σ = -1) ∧ (ρ = 1 ∨ ρ = -1) ∧
      (∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ f y) ∧ f 0 = p.1 ∧ Injective (fderiv ℝ f 0) ∧
      (∀ᶠ y in 𝓝 0, (f y, p.2 + σ * y.1 ^ 2 + ρ * y.2 ^ 2) ∈ T.carrier ∧
        ∀ v, v ∈ tangentSpan T.carrier (f y, p.2 + σ * y.1 ^ 2 + ρ * y.2 ^ 2) ↔
          ∃ u : ℝ × ℝ, (fderiv ℝ f y u, 2 * σ * y.1 * u.1 + 2 * ρ * y.2 * u.2) = v) ∧
      ∀ V ∈ 𝓝 (0 : ℝ × ℝ), ∀ᶠ q in 𝓝[T.carrier] p, ∃ y ∈ V,
        (f y, p.2 + σ * y.1 ^ 2 + ρ * y.2 ^ 2) = q := by
  obtain ⟨hpc, hpt, -⟩ := id hp
  obtain ⟨n, θ, hθ⟩ := T.exists_surfaceCharts
  obtain ⟨i, hi⟩ := hθ p hpc.1 hpt
  obtain ⟨hu, hup⟩ := (θ i).right_inv p hi hpc.1
  set u₀ := (θ i).inv p
  set h : ℝ × ℝ → ℝ := fun y => ((θ i).toFun y).2
  have hh : ContDiffOn ℝ ∞ h (θ i).dom := contDiff_snd.comp_contDiffOn (θ i).contDiffOn_toFun
  have hc : T.IsCriticalPoint ((θ i).toFun u₀) := hup.symm ▸ hpc
  obtain ⟨ψ, σ, ρ, hψp, hψO, hψ0, hσ, hρ, hψs, hψs', hψf⟩ := exists_morse_chart_two
    (θ i).isOpen_dom hh hu ((isCriticalPoint_toFun_iff (θ i) hu).1 hc)
    ((isNondegenerateCriticalPoint_iff (θ i) hu hc).1 (hup.symm ▸ hp))
  have h0t : (0 : ℝ × ℝ) ∈ ψ.target := hψ0 ▸ ψ.map_source hψp
  have hsymm0 : ψ.symm 0 = u₀ := by rw [← hψ0, ψ.left_inv hψp]
  set g : ℝ × ℝ → SpaceTime := fun y => (θ i).toFun (ψ.symm y)
  have hg : ∀ y ∈ ψ.target, ContDiffAt ℝ ∞ g y := fun y hy =>
    ((θ i).contDiffAt_toFun (hψO (ψ.map_target hy))).comp y
      (hψs'.contDiffAt (ψ.open_target.mem_nhds hy))
  have hg2 : ∀ y ∈ ψ.target, (g y).2 = p.2 + σ * y.1 ^ 2 + ρ * y.2 ^ 2 := fun y hy => by
    have h' := hψf _ (ψ.map_target hy)
    rw [ψ.right_inv hy, show h u₀ = p.2 from congrArg Prod.snd hup] at h'
    exact h'
  have hgpair : ∀ y ∈ ψ.target, ((g y).1, p.2 + σ * y.1 ^ 2 + ρ * y.2 ^ 2) = g y := fun y hy =>
    Prod.ext rfl (hg2 y hy).symm
  have hg0 : g 0 = p := by simp only [g, hsymm0, hup]
  -- the differential of the time and the bijectivity of that of the coordinates
  have hd : ∀ y ∈ ψ.target, ∀ u, fderiv ℝ g y u =
      (fderiv ℝ (fun z => (g z).1) y u, 2 * σ * y.1 * u.1 + 2 * ρ * y.2 * u.2) := by
    intro y hy u
    have h₀ := ((hg y hy).differentiableAt (by simp)).hasFDerivAt
    have h₃ : HasFDerivAt (fun z => (g z).1)
        ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).comp (fderiv ℝ g y)) y :=
      hasFDerivAt_fst.comp y h₀
    refine Prod.ext ?_ ?_
    · rw [h₃.fderiv]; rfl
    have hx : HasFDerivAt (fun z : ℝ × ℝ => z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) y :=
      hasFDerivAt_fst
    have hz : HasFDerivAt (fun z : ℝ × ℝ => z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) y :=
      hasFDerivAt_snd
    have h₁ := (hasFDerivAt_snd.comp y h₀).congr_of_eventuallyEq
      (eventually_of_mem (ψ.open_target.mem_nhds hy) fun z hz => (hg2 z hz).symm)
    have h₂ := (((hx.pow 2).const_mul σ).const_add p.2).fun_add ((hz.pow 2).const_mul ρ)
    have := DFunLike.congr_fun (h₁.unique h₂) u
    simp at this ⊢
    linear_combination this
  have hψd : ∀ y ∈ ψ.target, Bijective (fderiv ℝ ψ.symm y) := fun y hy => by
    have h1 := ((hψs.contDiffAt (ψ.open_source.mem_nhds (ψ.map_target hy))).differentiableAt
      (by simp)).hasFDerivAt
    have h2 := ((hψs'.contDiffAt (ψ.open_target.mem_nhds hy)).differentiableAt
      (by simp)).hasFDerivAt
    have hid : HasFDerivAt id ((fderiv ℝ ψ (ψ.symm y)).comp (fderiv ℝ ψ.symm y)) y :=
      (h1.comp y h2).congr_of_eventuallyEq
        (eventually_of_mem (ψ.open_target.mem_nhds hy) fun w hw => (ψ.right_inv hw).symm)
    have hinj : Injective (fderiv ℝ ψ.symm y) := LeftInverse.injective fun u =>
      DFunLike.congr_fun (hid.unique (hasFDerivAt_id y)) u
    exact ⟨hinj,
      LinearMap.injective_iff_surjective (f := (fderiv ℝ ψ.symm y).toLinearMap) |>.1 hinj⟩
  have hgd : ∀ y ∈ ψ.target, fderiv ℝ g y =
      (fderiv ℝ (θ i).toFun (ψ.symm y)).comp (fderiv ℝ ψ.symm y) := fun y hy =>
    fderiv_comp y (((θ i).contDiffAt_toFun (hψO (ψ.map_target hy))).differentiableAt (by simp))
      ((hψs'.contDiffAt (ψ.open_target.mem_nhds hy)).differentiableAt (by simp))
  refine ⟨fun y => (g y).1, σ, ρ, hσ, hρ,
    eventually_of_mem (ψ.open_target.mem_nhds h0t) fun y hy => (hg y hy).fst,
    congrArg Prod.fst hg0, fun a b hab => ?_,
    eventually_of_mem (ψ.open_target.mem_nhds h0t) fun y hy => ⟨?_, fun v => ?_⟩, fun V hV => ?_⟩
  · refine (hψd 0 h0t).1 ((θ i).injective_fderiv (hψO (ψ.map_target h0t)) ?_)
    show (fderiv ℝ (θ i).toFun (ψ.symm 0)).comp (fderiv ℝ ψ.symm 0) a =
      (fderiv ℝ (θ i).toFun (ψ.symm 0)).comp (fderiv ℝ ψ.symm 0) b
    rw [← hgd 0 h0t, hd 0 h0t, hd 0 h0t, hab]
    simp
  · rw [hgpair y hy]
    exact ((θ i).mapsTo _ (hψO (ψ.map_target hy))).2.1
  · rw [hgpair y hy, show g y = (θ i).toFun (ψ.symm y) from rfl,
      (θ i).tangentSpan_eq (hψO (ψ.map_target hy))]
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨u, rfl⟩ := (hψd y hy).2 w
      exact ⟨u, by rw [← hd y hy, hgd y hy]; rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨fderiv ℝ ψ.symm y u, by rw [← hd y hy, hgd y hy]; rfl⟩
  · have hsrc : ∀ᶠ q in 𝓝[T.carrier] p, q ∈ (θ i).source :=
      mem_nhdsWithin_of_mem_nhds ((θ i).isOpen_source.mem_nhds hi)
    have hinv : ContinuousAt (θ i).inv p := ((θ i).contDiffAt_inv hi).continuousAt
    have hψc : ∀ᶠ q in 𝓝[T.carrier] p, (θ i).inv q ∈ ψ.source ∧ ψ ((θ i).inv q) ∈ V := by
      refine mem_nhdsWithin_of_mem_nhds ((hinv.eventually (ψ.open_source.mem_nhds hψp)).and
        ((ContinuousAt.comp (g := ψ) (ψ.continuousAt hψp) hinv).eventually ?_))
      show V ∈ 𝓝 (ψ u₀)
      rw [hψ0]
      exact hV
    filter_upwards [hsrc, hψc, self_mem_nhdsWithin] with q hq hqψ hqS
    refine ⟨ψ ((θ i).inv q), hqψ.2, ?_⟩
    rw [hgpair _ (ψ.map_source hqψ.1)]
    simp only [g, ψ.left_inv hqψ.1, ((θ i).right_inv q hq hqS).2]

end Canon.LinkCobordism
