/-
The isotopy of a field that depends on time, on a manifold with boundary.
-/
import Canon.Lemmas.Manifold.LevelFamily

/-!
# Fields that depend on time, supported inside a manifold with boundary

A field that depends on time and vanishes outside a compact set of interior points is the velocity
of a smooth family of diffeomorphisms, which fix all other points. The field is given on the
product of the line with the manifold, with the first component one.

## Main results

* `Manifold.exists_diffeomorph_family_of_timeField`: the family.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {W : (p : ℝ × M) → TangentSpace (𝓘(ℝ, ℝ).prod I) p} {K : Set M}

/-- **The isotopy of a field that depends on time** and vanishes outside a compact set of interior
points, for the times of the unit interval. -/
theorem exists_diffeomorph_family_of_timeField
    (hW : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent ∞
      fun p => (⟨p, W p⟩ : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M)))
    (h1 : ∀ p, (W p : ℝ × E).1 = 1) (hK : IsCompact K) (hKI : K ⊆ I.interior M)
    (h0 : ∀ p : ℝ × M, p.2 ∉ K → (W p : ℝ × E).2 = 0) :
    ∃ ψ : ℝ → M ≃ₘ^∞⟮I, I⟯ M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => ψ q.1 q.2) ∧
      (∀ x, ψ 0 x = x) ∧ (∀ t, ∀ x ∉ K, ψ t x = x) ∧
      ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, ∀ {f : ℝ × M → ℝ},
        MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) f (t, ψ t x) →
        HasDerivWithinAt (fun s => f (s, ψ s x))
          (mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) f (t, ψ t x) (W (t, ψ t x))) (Icc 0 1) t := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let J := 𝓘(ℝ, ℝ).prod I
  obtain ⟨L, hL, hKL, hLI⟩ := exists_compact_between hK (I.isOpen_interior (n := ∞) (by simp)) hKI
  obtain ⟨η, hη1, hη0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := (⊤ : ℕ∞))
    hK.isClosed hKL
  obtain ⟨χ, hχ, hχ1, hχ0, hχI⟩ := exists_contDiff_one_on_Icc (-3) 4
  let X : (p : ℝ × M) → TangentSpace J p := fun p => (χ p.1 * η p.2) • W p
  have hX : ContMDiff J J.tangent ∞ fun p => (⟨p, X p⟩ : TangentBundle J (ℝ × M)) :=
    ((hχ.contMDiff.comp contMDiff_fst).mul (η.contMDiff.comp contMDiff_snd)).smul_section hW
  have hX1 : ∀ p, (X p : ℝ × E).1 = χ p.1 * η p.2 := fun p => by
    show χ p.1 * η p.2 * (W p : ℝ × E).1 = _
    rw [h1, mul_one]
  have hX2 : ∀ p : ℝ × M, p.2 ∉ K → (X p : ℝ × E).2 = 0 := fun p hp => by
    show (χ p.1 * η p.2) • (W p : ℝ × E).2 = 0
    rw [h0 p hp, smul_zero]
  obtain ⟨Θ, hΘ, hΘ0, hΘc, hΘadd, -, -, -⟩ := exists_contMDiff_flow hX
    (K := Icc (-4 : ℝ) 5 ×ˢ L) (isCompact_Icc.prod hL) (fun p hp => by
      show p ∈ J.interior (ℝ × M)
      rw [ModelWithCorners.interior_prod]
      exact ⟨BoundarylessManifold.isInteriorPoint, hLI hp.2⟩) fun p hp => by
      rw [mem_prod, not_and_or] at hp
      have h : χ p.1 * η p.2 = 0 := mul_eq_zero.2
        (hp.imp (fun h => hχ0 _ (by norm_num; simpa [mem_Icc] using h)) (hη0 _))
      exact (congrArg (· • W p) h).trans (zero_smul ℝ _)
  -- points outside `K` stay, the others move at unit speed in time
  have hstay : ∀ p : ℝ × M, p.2 ∉ K → ∀ r, (Θ r p).2 = p.2 := fun p hp r => by
    have := snd_eq_of_isMIntegralCurve hK.isClosed hX2 (hΘc p) (t₀ := 0)
      (by simpa [hΘ0] using hp) r
    simpa [hΘ0] using this
  have hkeep : ∀ p : ℝ × M, p.2 ∈ K → ∀ r, (Θ r p).2 ∈ K := fun p hp r => by
    by_contra h
    have := snd_eq_of_isMIntegralCurve hK.isClosed hX2 (hΘc p) (t₀ := r) h 0
    simp only [hΘ0] at this
    exact h (this ▸ hp)
  have hfst : ∀ p : ℝ × M, p.2 ∈ K → ∀ r, p.1 ∈ Icc (-3 : ℝ) 4 → p.1 + r ∈ Icc (-3 : ℝ) 4 →
      Θ r p = (p.1 + r, (Θ r p).2) := by
    intro p hp r hp1 hr
    have hu : ∀ t, HasDerivAt (fun t => (Θ t p).1) (χ ((Θ t p).1)) t := fun t => by
      refine (IsotopyFlow.hasDerivAt_fst_of_isMIntegralCurve (hΘc p) t).congr_deriv ?_
      rw [hX1, show η (Θ t p).2 = 1 from hη1.self_of_nhdsSet _ (hkeep p hp t), mul_one]
    have := eq_add_of_hasDerivAt_comp hu (fun y => (hχI y).1) (fun y => (hχI y).2) hχ1 (r := r)
      (by simpa [hΘ0] using hp1) (by simpa [hΘ0] using hr)
    exact Prod.ext (by simpa [hΘ0] using this) rfl
  -- the times
  obtain ⟨κ, hκ, hκ1, hκ0, hκI⟩ := exists_contDiff_one_on_Icc 0 1
  let τ : ℝ → ℝ := fun t => κ t * t
  have hτ : ContDiff ℝ ∞ τ := hκ.mul contDiff_id
  have hτ1 : ∀ t ∈ Icc (0 : ℝ) 1, τ t = t := fun t ht => by simp [τ, hκ1 t ht]
  have hτI : ∀ t, τ t ∈ Icc (-3 : ℝ) 4 := fun t => by
    by_cases ht : t ∈ Icc (-1 : ℝ) 2
    · obtain ⟨h0, h1⟩ := hκI t
      simp only [τ]
      constructor <;> nlinarith [ht.1, ht.2]
    · simp only [τ, hκ0 t (by norm_num; simpa [mem_Icc] using ht)]
      norm_num
  have hpair : ∀ r ∈ Icc (-3 : ℝ) 4, ∀ x ∈ K, Θ r (0, x) = (r, (Θ r (0, x)).2) :=
    fun r hr x hx => by simpa using hfst (0, x) hx r (by norm_num) (by simpa using hr)
  have hinv : ∀ r ∈ Icc (-3 : ℝ) 4, ∀ x,
      (Θ (-r) (r, (Θ r (0, x)).2)).2 = x ∧ (Θ r (0, (Θ (-r) (r, x)).2)).2 = x := by
    intro r hr x
    by_cases hx : x ∈ K
    · have h2 : Θ (-r) (r, x) = (0, (Θ (-r) (r, x)).2) := by
        simpa using hfst (r, x) hx (-r) hr (by norm_num)
      constructor
      · rw [← hpair r hr x hx, ← hΘadd, neg_add_cancel, hΘ0]
      · rw [← h2, ← hΘadd, add_neg_cancel, hΘ0]
    · constructor
      · rw [hstay (0, x) hx r, hstay (r, x) hx (-r)]
      · rw [hstay (r, x) hx (-r), hstay (0, x) hx r]
  let ψ : ℝ → M ≃ₘ^∞⟮I, I⟯ M := fun t =>
    { toFun := fun x => (Θ (τ t) (0, x)).2
      invFun := fun x => (Θ (-τ t) (τ t, x)).2
      left_inv := fun x => (hinv _ (hτI t) x).1
      right_inv := fun x => (hinv _ (hτI t) x).2
      contMDiff_toFun := contMDiff_snd.comp
        (hΘ.comp (contMDiff_const.prodMk (contMDiff_const.prodMk contMDiff_id)))
      contMDiff_invFun := contMDiff_snd.comp
        (hΘ.comp (contMDiff_const.prodMk (contMDiff_const.prodMk contMDiff_id))) }
  have hψ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ψ t x = (Θ t (0, x)).2 := fun t ht x => by
    show (Θ (τ t) (0, x)).2 = _
    rw [hτ1 t ht]
  refine ⟨ψ, contMDiff_snd.comp (hΘ.comp ((hτ.contMDiff.comp contMDiff_fst).prodMk
    (contMDiff_const.prodMk contMDiff_snd))), fun x => ?_, fun t x hx => hstay (0, x) hx _,
    fun x t ht f hf => ?_⟩
  · show (Θ (τ 0) (0, x)).2 = x
    simp [τ, hΘ0]
  by_cases hx : x ∈ K
  · have ht' : ∀ s ∈ Icc (0 : ℝ) 1, Θ s (0, x) = (s, ψ s x) := fun s hs => by
      rw [hψ s hs]
      exact hpair s ⟨by linarith [hs.1], by linarith [hs.2]⟩ x hx
    have h2 : HasDerivAt (fun s => f (Θ s (0, x)))
        (mfderiv J 𝓘(ℝ, ℝ) f (Θ t (0, x)) (X (Θ t (0, x)))) t :=
      hasDerivAt_comp_of_hasMFDerivAt (by rwa [ht' t ht]) (hΘc (0, x) t)
    rw [ht' t ht] at h2
    have h3 : X (t, ψ t x) = W (t, ψ t x) := by
      have h4 : η (ψ t x) = 1 := hη1.self_of_nhdsSet _ (hkeep (0, x) hx _)
      show (χ t * η (ψ t x)) • W (t, ψ t x) = _
      rw [hχ1 t ⟨by linarith [ht.1], by linarith [ht.2]⟩, h4, one_mul, one_smul]
    rw [h3] at h2
    exact h2.hasDerivWithinAt.congr (fun s hs => by rw [ht' s hs]) (by rw [ht' t ht])
  · have hx' : ∀ s, ψ s x = x := fun s => hstay (0, x) hx _
    have h2 : ∀ y, y = x → MDifferentiableAt J 𝓘(ℝ, ℝ) f (t, y) →
        HasDerivAt (fun s => f (s, x)) (mfderiv J 𝓘(ℝ, ℝ) f (t, y) (W (t, y))) t := by
      rintro y rfl hf
      refine hasDerivAt_comp_of_hasMFDerivAt (γ := fun s => (s, y)) hf ?_
      refine ((hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) t).prodMk (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ))
        (I' := I) y t)).congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
      change ((1 : ℝ), (0 : E)) = (1 : ℝ) • (W (t, y) : ℝ × E)
      rw [one_smul]
      exact Prod.ext (h1 (t, y)).symm (h0 (t, y) hx).symm
    exact (h2 _ (hx' t) hf).hasDerivWithinAt.congr (fun s _ => by rw [hx']) (by rw [hx'])

end Manifold
