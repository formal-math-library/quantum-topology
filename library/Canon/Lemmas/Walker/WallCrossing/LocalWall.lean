/-
The irreducible meetings that leave an abelian meeting when a twist passes its bad time.
-/
import Canon.Lemmas.Walker.WallCrossing.Linearised
import Canon.Lemmas.Walker.WallCrossing.LocalCurve

/-!
# The wall at an abelian meeting

Two maps of representations meet at an abelian representation, and a twist is applied to the first.
If the meeting is clean at some time, it is clean at all times but at most one, the *bad time*.
When the twist passes the bad time, one curve of irreducible meetings leaves the abelian one; its
sign is the product of the sign of the meeting of the abelian representations and of the direction
of time.

## Main result

* `ComparisonTheorems.Walker.exists_curve_of_not_isCleanPair`: the hypothesis on the walls in
  `ComparisonTheorems.Walker.compactIntersectionNumber_eq_add_sum_of_walls`.
-/

open Matrix SU2Rep WittenVolume Casson.HeegaardSign Casson.IsCassonOrientation Filter Topology Set
open scoped ContDiff Manifold

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ} {Γ G₁ G₂ : Type*} [Group Γ] [Group G₁] [Group G₂] {a b : Fin g → Γ}

/-- A function that is strictly monotone between `1` and `2`, with a derivative of one sign, takes
every value between exactly once there. -/
theorem exists_unique_time {ζ : ℝ → ℝ} {t₀ t₁ t : ℝ} (hζ : Continuous ζ) (hζ₁ : ζ 1 = t₁)
    (hζ₂ : ζ 2 = t₀) (hζd : ∀ r ∈ Ioo (1 : ℝ) 2, ∃ d > 0, HasDerivAt ζ (d * (t₀ - t₁)) r)
    (ht : t ∈ uIcc t₀ t₁) (h₀ : t ≠ t₀) (h₁ : t ≠ t₁) :
    ∃ r₀ ∈ Ioo (1 : ℝ) 2, ζ r₀ = t ∧ ∀ r ∈ Icc (1 : ℝ) 2, ζ r = t → r = r₀ := by
  have hne : t₀ ≠ t₁ := fun h => h₀ (by simpa [h] using ht)
  have hinj : InjOn ζ (Icc 1 2) := by
    rcases hne.lt_or_gt with h | h
    · refine (strictAntiOn_of_deriv_neg (convex_Icc 1 2) hζ.continuousOn fun r hr => ?_).injOn
      rw [interior_Icc] at hr
      obtain ⟨d, hd, hd'⟩ := hζd r hr
      rw [hd'.deriv]
      exact mul_neg_of_pos_of_neg hd (sub_neg.2 h)
    · refine (strictMonoOn_of_deriv_pos (convex_Icc 1 2) hζ.continuousOn fun r hr => ?_).injOn
      rw [interior_Icc] at hr
      obtain ⟨d, hd, hd'⟩ := hζd r hr
      rw [hd'.deriv]
      exact mul_pos hd (sub_pos.2 h)
  obtain ⟨r₀, hr₀, hr⟩ : t ∈ ζ '' uIcc 2 1 := intermediate_value_uIcc hζ.continuousOn (by
    rwa [hζ₁, hζ₂])
  rw [uIcc_of_ge one_le_two] at hr₀
  refine ⟨r₀, ⟨hr₀.1.lt_of_ne fun h => h₁ ?_, hr₀.2.lt_of_ne fun h => h₀ ?_⟩, hr,
    fun r hr' h => hinj hr' hr₀ (h.trans hr.symm)⟩
  · rw [← hr, ← h, hζ₁]
  · rw [← hr, h, hζ₂]

/-- The square of a number that is not real is not `1`. -/
theorem sq_ne_one_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) : z ^ 2 ≠ 1 := fun h => by
  rcases mul_self_eq_one_iff.1 ((sq z).symm.trans h) with rfl | rfl <;> simp at hz

/-- If a twist changes whether a meeting is clean, the character is not real on both letters of the
handle. -/
theorem exists_im_ne_zero_of_not_meetCleanly (hab : IsStandardGenerators a b) (i : Fin g)
    {χ : Γ →* Circle} {Q Q' : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)} {s t : ℝ}
    (hs : MeetCleanly (handleTwist hab i s '' Q) Q' χ)
    (ht : ¬MeetCleanly (handleTwist hab i t '' Q) Q' χ) :
    ∃ q, (χ (standardTuple a b (i, q)) : ℂ).im ≠ 0 := by
  obtain ⟨e, he⟩ := exists_isHandleDirection hab i χ
  by_contra! h
  have h1 : e = 0 := IsCrossed.ext_of_surjective (surjective_lift_standardTuple hab) he.1
    (w := 0) (fun γ δ => by simp) fun p => by
      rw [he.2, Pi.zero_apply, ite_eq_right_iff]
      rintro rfl
      have h2 := Circle.normSq_coe (χ (standardTuple a b p))
      rw [Complex.normSq_apply, h p.2, mul_zero, add_zero] at h2
      rw [sub_eq_zero, sq, ← Complex.re_add_im (χ (standardTuple a b p) : ℂ), h p.2]
      simp [← Complex.ofReal_mul, h2]
  refine ht ?_
  rw [MeetCleanly, normalVectors_image_handleTwist hab i _ he] at hs ⊢
  simpa [h1] using hs

attribute [local instance] homTopology

/-- **The wall at an abelian meeting.**  If the meeting is clean at the times `t₀` and `t₁` but not
at a time `t` between, one curve of irreducible meetings of the frozen family leaves it. -/
theorem exists_curve_of_not_isCleanPair [HasTraceCharts G₁ (3 * g - 3)]
    [HasTraceCharts G₂ (3 * g - 3)] [HasTraceCharts Γ (6 * g - 6)] (hab : IsStandardGenerators a b)
    (i : Fin g) (q : Fin 2) (x₁ : FreeGroupBasis (Fin g) G₁) (x₂ : FreeGroupBasis (Fin g) G₂)
    {f₁ : (G₁ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    {f₂ : (G₂ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hf₁ : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G₁)
      (E : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ E ∧
        ∀ σ, E (fun i p q => (σ (δ i)).1 p q) = fun p q => (f₁ σ γ).1 p q)
    (hf₂ : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G₂)
      (E : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ E ∧
        ∀ τ, E (fun i p q => (τ (δ i)).1 p q) = fun p q => (f₂ τ γ).1 p q)
    (hc₁ : ∀ k σ, f₁ (conj k σ) = conj k (f₁ σ)) (hc₂ : ∀ k τ, f₂ (conj k τ) = conj k (f₂ τ))
    (hi₁ : Function.Injective f₁)
    {o₁ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₁)}
    {o₂ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₂)}
    {oS : Manifold.Orientation (𝓡 (6 * g - 6)) (irreducibleLocus Γ)}
    (ho₁ : IsPresentationOrientation x₁ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₁)
    (ho₂ : IsPresentationOrientation x₂ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₂)
    (hoS : IsSymplecticOrientation a b oS)
    {σ₀ : G₁ →* specialUnitaryGroup (Fin 2) ℂ} {τ₀ : G₂ →* specialUnitaryGroup (Fin 2) ℂ}
    (hσ₀ : ∀ γ, (σ₀ γ).1 0 1 = 0) (hτ₀ : ∀ γ, (τ₀ γ).1 0 1 = 0)
    {χ : Γ →* Circle} (h₁ : f₁ σ₀ = abelianRep χ) (h₂ : f₂ τ₀ = abelianRep χ)
    (hχ : (χ (standardTuple a b (i, q)) : ℂ).im ≠ 0)
    {D : Matrix (Fin g × Fin 2) (Fin g × Fin 2) ℝ}
    (hD₁ : HasAngleMatrix (standardTuple a b) f₁ x₁ σ₀ (of fun p j => D p (sides g (Sum.inl j))))
    (hD₂ : HasAngleMatrix (standardTuple a b) f₂ x₂ τ₀ (of fun p j => -D p (sides g (Sum.inr j))))
    (hD : D.det ≠ 0) {t₀ t₁ t : ℝ}
    (hcl₀ : IsCleanPair (fun σ => handleTwist hab i t₀ (f₁ σ)) f₂ σ₀ τ₀)
    (hcl₁ : IsCleanPair (fun σ => handleTwist hab i t₁ (f₁ σ)) f₂ σ₀ τ₀) (ht : t ∈ uIcc t₀ t₁)
    (hcl : ¬IsCleanPair (fun σ => handleTwist hab i t (f₁ σ)) f₂ σ₀ τ₀)
    {F : ℝ × irreducibleLocus G₁ → irreducibleLocus Γ}
    {H : irreducibleLocus G₂ → irreducibleLocus Γ}
    (hF : ∀ t σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G₁),
      (F (t, ⟨RepSpace.mk σ, hσ⟩)).1 = RepSpace.mk (handleTwist hab i t (f₁ σ)))
    (hH : ∀ τ (hτ : RepSpace.mk τ ∈ irreducibleLocus G₂),
      (H ⟨RepSpace.mk τ, hτ⟩).1 = RepSpace.mk (f₂ τ)) {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    (hζ₁ : ∀ r ≤ 1, ζ r = t₁) (hζ₂ : ∀ r, 2 ≤ r → ζ r = t₀) (hζI : ∀ r, ζ r ∈ uIcc t₀ t₁)
    (hζd : ∀ r ∈ Ioo (1 : ℝ) 2, ∃ d > 0, HasDerivAt ζ (d * (t₀ - t₁)) r) :
    ∃ p : ℝ → irreducibleLocus G₁ × irreducibleLocus G₂,
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ^ 2 < commutatorDefect x₁ (p ε).1.1 ∧
        commutatorDefect x₁ (p ε).1.1 < 2 * ε ^ 2 ∧ Manifold.intersectionSign o₁ o₂ oS
          (fun a => F (ζ (commutatorDefect x₁ a.1 / ε ^ 2), a)) H (p ε).1 (p ε).2 =
            (-1) ^ g * SignType.sign D.det * SignType.sign (t₀ - t₁)) ∧
      Tendsto (fun ε => ((p ε).1.1, (p ε).2.1)) (𝓝[>] 0)
        (𝓝 (RepSpace.mk σ₀, RepSpace.mk τ₀)) ∧
      ∀ (ε : ℕ → ℝ) (ρ : ℕ → G₁ →* specialUnitaryGroup (Fin 2) ℂ)
        (ψ : ℕ → G₂ →* specialUnitaryGroup (Fin 2) ℂ), Tendsto ε atTop (𝓝[>] 0) →
        Tendsto ρ atTop (𝓝 σ₀) → Tendsto ψ atTop (𝓝 τ₀) →
        (∀ n, ε n ^ 2 < commutatorDefect x₁ (RepSpace.mk (ρ n)) ∧
          commutatorDefect x₁ (RepSpace.mk (ρ n)) < 2 * ε n ^ 2 ∧
            handleTwist hab i (ζ (commutatorDefect x₁ (RepSpace.mk (ρ n)) / ε n ^ 2)) (f₁ (ρ n)) =
              f₂ (ψ n)) →
        ∃ n, RepSpace.mk (ρ n) = (p (ε n)).1.1 ∧ RepSpace.mk (ψ n) = (p (ε n)).2.1 := by
  obtain ⟨L, e, γ, l, n, hp, hn, he, hiff, hΦD⟩ := exists_isWallDerivative hab i q x₁ x₂ hf₁ hf₂ hc₁
    hc₂ hσ₀ hτ₀ h₁ h₂ rfl rfl (sq_ne_one_of_im_ne_zero hχ) hD₁ hD₂ hD ⟨t₀, hcl₀⟩
  have h3 := hcl
  rw [hiff] at h3
  push Not at h3
  obtain ⟨z, hz, hzn⟩ := h3
  obtain ⟨w, hw, hγw, hew⟩ := hp.exists_kernel hz hzn
  obtain ⟨r₀, hr₀, hζr, hζu⟩ := exists_unique_time hζ.continuous (hζ₁ 1 le_rfl) (hζ₂ 2 le_rfl) hζd
    ht (fun h => hcl (h ▸ hcl₀)) fun h => hcl (h ▸ hcl₁)
  obtain ⟨d, hd, hd'⟩ := hζd r₀ hr₀
  have hne : t₀ - t₁ ≠ 0 := sub_ne_zero.2 fun h => hcl (by
    rw [h, uIcc_self, mem_singleton_iff] at ht
    rwa [ht])
  have h4 : (SignType.sign (t₀ - t₁) : ℤ) = SignType.sign (d * (t₀ - t₁)) := by
    rw [sign_mul, sign_pos hd, one_mul]
  rw [h4]
  exact exists_wall_curve hab i q x₁ x₂ hf₁ hf₂ hc₁ hc₂ hi₁ ho₁ ho₂ hoS hσ₀ hτ₀ h₁ h₂ hχ hD hp hn he
    hΦD hw hγw hew hF hH hζ ⟨max |t₀| |t₁|, fun r => by
      rcases mem_uIcc.1 (hζI r) with h | h
      · exact abs_le_max_abs_abs h.1 h.2
      · exact (abs_le_max_abs_abs h.1 h.2).trans_eq (max_comm _ _)⟩ hr₀ hζr hζu hd'
    (mul_ne_zero hd.ne' hne)

end ComparisonTheorems.Walker

end
