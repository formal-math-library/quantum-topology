/-
A stretch of a knot pushed along a flow which it crosses.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Move

/-!
# A stretch of a knot pushed along a flow

Where the sheet swept by a stretch of a knot under a flow is embedded and meets the rest of the
knot nowhere, an isotopy pushes each point of the stretch along the flow by any given small time,
so that its height may be chosen at will in a band on which the flow raises the height at unit
speed.

## Main results

* `Manifold3.SeifertIsotopy.Thin.injective_mfderiv_sweep`
* `Manifold3.SeifertIsotopy.Thin.exists_isotopic_shift`
-/

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The sheet swept by a curve under a flow. -/
def sweepSheet (Θ : ℝ → M → M) (γ : ℝ → M) (z : ℝ × ℝ) : M :=
  Θ z.2 (γ z.1)

variable {Θ : ℝ → M → M} {γ : ℝ → M}

/-- The sheet of a smooth curve under a smooth flow is smooth. -/
theorem contMDiff_sweepSheet
    (hΘ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Θ p.1 p.2)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (sweepSheet Θ γ) :=
  hΘ.comp (contDiff_snd.contMDiff.prodMk (hγ.comp contDiff_fst.contMDiff))

/-- **The sheet is immersed where the curve crosses the flow.** -/
theorem injective_mfderiv_sweep
    (hΘ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Θ p.1 p.2)
    (h0 : ∀ x, Θ 0 x = x) (hadd : ∀ a b x, Θ (a + b) x = Θ a (Θ b x))
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) {u : ℝ}
    (hli : LinearIndependent ℝ ![curveVelocity γ u, curveVelocity (fun s => Θ s (γ u)) 0]) (s : ℝ) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (sweepSheet Θ γ) (u, s)) := by
  set ψ := sweepSheet Θ γ
  have hψ : MDifferentiable 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ψ :=
    (contMDiff_sweepSheet hΘ hγ).mdifferentiable (by simp)
  have h1 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ψ (u, 0) ((1, 0) : ℝ × ℝ) = curveVelocity γ u := by
    rw [← curveVelocity_comp (k := fun r => ((r, 0) : ℝ × ℝ)) (hψ _)
      ((hasDerivAt_id u).prodMk (hasDerivAt_const u 0))]
    exact congrArg (fun f => curveVelocity f u) (funext fun r => h0 (γ r))
  have h2 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ψ (u, 0) ((0, 1) : ℝ × ℝ) =
      curveVelocity (fun s => Θ s (γ u)) 0 :=
    (curveVelocity_comp (k := fun r => ((u, r) : ℝ × ℝ)) (hψ _)
      ((hasDerivAt_const (0 : ℝ) u).prodMk (hasDerivAt_id 0))).symm
  have hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ψ (u, 0)) := by
    set D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ψ (u, 0)
    show Injective D
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    rw [show z = z.1 • ((1, 0) : ℝ × ℝ) + z.2 • ((0, 1) : ℝ × ℝ) by simp, map_add, map_smul,
      map_smul, show D (1, 0) = _ from h1, show D (0, 1) = _ from h2] at hz
    obtain ⟨e1, e2⟩ := LinearIndependent.pair_iff.1 hli _ _ hz
    exact Prod.ext e1 e2
  -- the flow carries the sheet to itself
  let T : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M :=
    { toFun := Θ s
      invFun := Θ (-s)
      left_inv := fun x => by rw [← hadd, neg_add_cancel, h0]
      right_inv := fun x => by rw [← hadd, add_neg_cancel, h0]
      contMDiff_toFun := hΘ.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hΘ.comp (contMDiff_const.prodMk contMDiff_id) }
  have hψs : ψ = (fun z => T (ψ z)) ∘ fun z => z - ((0 : ℝ), s) := funext fun z => by
    show Θ z.2 (γ z.1) = Θ s (Θ (z - ((0 : ℝ), s)).2 (γ (z - ((0 : ℝ), s)).1))
    simp [← hadd]
  have hT := (T.contMDiff.mdifferentiableAt (x := ψ (u, 0)) (by simp)).hasMFDerivAt.comp (u, 0)
    (hψ (u, 0)).hasMFDerivAt
  have hd : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun z => z - ((0 : ℝ), s)) (u, s)
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) :=
    ((hasFDerivAt_id _).sub_const _).hasMFDerivAt
  have hu : (u, s) - ((0 : ℝ), s) = (u, 0) := by simp
  rw [← hu] at hT
  have hc := hT.comp (u, s) hd
  erw [← hψs] at hc
  rw [hc.mfderiv]
  have key : ∀ p : ℝ × ℝ, p = (u, 0) → Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ψ p) :=
    fun p hp => hp ▸ hinj
  exact ((T.mfderivToContinuousLinearEquiv (by simp) _).injective.comp (key _ hu)).comp injective_id

variable [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) 1 M] [T2Space M] [CompactSpace M]

/-- **A stretch is pushed along a flow.** -/
theorem exists_isotopic_shift (o : Manifold.Orientation (𝓡 3) M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) (hper : Periodic γ 1)
    (hγi : ∀ s r, γ s = γ r → ∃ k : ℤ, r = s + k) (hγ' : ∀ s, curveVelocity γ s ≠ 0)
    (hΘ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Θ p.1 p.2)
    (h0 : ∀ x, Θ 0 x = x) {σ u₀ : ℝ} {O N : Set ℝ} (hO : IsOpen O) (hNc : IsCompact (closure N))
    (hNO : closure N ⊆ O) (hOw : O ⊆ Ioo u₀ (u₀ + 1)) {q : ℝ → ℝ} (hq : ContDiffOn ℝ ∞ q O)
    (hσ : 0 < σ) (hqσ : ∀ u ∈ O, |q u| < σ) (hq0 : ∀ u ∈ O, u ∉ N → q u = 0)
    (hqN : ∀ u ∈ N, q u ≠ 0) (hinj : InjOn (sweepSheet Θ γ) (O ×ˢ Ioo (-σ) σ))
    (himm : ∀ z ∈ O ×ˢ Ioo (-σ) σ, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (sweepSheet Θ γ) z))
    (hoff : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ u ∈ N, ∀ r ∈ Ico u₀ (u₀ + 1), r ∉ O →
      Θ (s * q u) (γ u) ≠ γ r) :
    ∃ f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Homeomorph.IsotopicThrough ⊤ f.toHomeomorph 1 ∧
      (∀ u ∈ O, f (γ u) = Θ (q u) (γ u)) ∧
      ∀ u ∈ Ico u₀ (u₀ + 1), u ∉ O → f (γ u) = γ u := by
  set L : ℝ → ℝ × ℝ := fun u => (u, 0)
  set c : ℝ → ℝ × ℝ := fun u => (u, q u)
  have hP : ∀ s u, movePoint L c s u = (u, s * q u) := fun s u => by
    simp [movePoint, L, c]
  have hNO' : N ⊆ O := subset_closure.trans hNO
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ O, movePoint L c s u ∈ O ×ˢ Ioo (-σ) σ := by
    intro s hs u hu
    refine hP s u ▸ ⟨hu, abs_lt.1 ?_⟩
    rw [abs_mul, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans_lt (hqσ u hu)
  refine exists_isotopic_move o hγ hper hγi hγ' (hO.prod isOpen_Ioo)
    (contMDiff_sweepSheet hΘ hγ).contMDiffOn hO hNc hNO hOw (L := L) (c := c)
    (contDiff_id.prodMk contDiff_const).contDiffOn (contDiffOn_id.prodMk hq)
    (fun u _ => h0 (γ u)) (fun u hu hN => by simp [L, c, hq0 u hu hN]) hmem ?_ ?_ ?_ ?_ ?_
  · rintro _ ⟨s, hs, u, hu, rfl⟩ _ ⟨r, hr, v, hv, rfl⟩ he
    rw [← hinj (hmem s hs u hu) (hmem r hr v hv) he]
    simp
  · rintro _ ⟨s, hs, u, hu, rfl⟩
    exact himm _ (hmem s hs u hu)
  · intro s hs u hu r hr _ he
    rw [hP] at he
    by_cases hrO : r ∈ O
    · have h := @hinj (u, s * q u) (hP s u ▸ hmem s (Ioc_subset_Icc_self hs) u (hNO' hu))
        (r, 0) ⟨hrO, neg_lt_zero.2 hσ, hσ⟩ (he.trans (h0 _).symm)
      exact hqN u hu ((mul_eq_zero.1 (Prod.ext_iff.1 h).2).resolve_left hs.1.ne')
    · exact hoff s hs u hu r hr hrO he
  · intro u hu v hv he
    exact (Prod.ext_iff.1 (hinj (show c u ∈ _ from ⟨hNO' hu, abs_lt.1 (hqσ u (hNO' hu))⟩)
      (show c v ∈ _ from ⟨hNO' hv, abs_lt.1 (hqσ v (hNO' hv))⟩) he)).1
  · intro u hu h
    have hd : HasDerivAt c ((1 : ℝ), deriv q u) u :=
      (hasDerivAt_id u).prodMk ((hq.contDiffAt (hO.mem_nhds hu)).differentiableAt (by simp)).hasDerivAt
    rw [hd.deriv] at h
    simp at h

end Manifold3.SeifertIsotopy.Thin
