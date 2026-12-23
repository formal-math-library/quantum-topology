/-
The circle around a topological disc, seen in a solid torus with a fat hole, links a closed
curve through the hole once.
-/
import Canon.Lemmas.Knot.LoopLinking
import Canon.Lemmas.QuantumRep.PuncturedDisc

/-!
# The circle around a disc links a curve through the fat hole once

Let `G : ℝ × ℂ → ℝ³` be a smooth map of period `2π` in the first variable and otherwise
injective, a solid torus around its core `s ↦ G (s, 0)`, whose meridian `θ ↦ G (0, e^{iθ})` has
Gauss linking integral `4π` or `-4π` with the core.  The punctured plane is mapped into the
tube at the height `s` by `z ↦ G (s, fatCollar z)`: onto the part `|w| > 1 / 2` of the meridian
disc, so that the tube keeps a fat hole `|w| ≤ 1 / 2` around the core.

`QuantumRep.loopLinking_fatTube_disc`: let `K` be a closed curve in the hole that runs once
along the tube, `K x = G (x + c, w₁)` with `|w₁| < 1 / 2`, and let `e` be a continuous injective
map of the closed unit disc into the plane with `e 0 = 0`.  Then the circle
`ζ ↦ G (arctan 1, fatCollar (e ζ))`, the image of the boundary circle of the disc at the height
`arctan 1`, has linking number `1` or `-1` with `K`.

The circle is moved to the height `0`; there the unit circle of the punctured plane is the
meridian of the tube, and it is homotopic in the punctured plane to the circle `e (S¹)` run
through a self-map of the circle (`QuantumRep.exists_homotopic_comp_of_disc`).  The linking
number of the meridian with `K` is that with the core, since `K` moves to the core inside the
hole.
-/

open Set Metric Function

open scoped unitInterval ContDiff

noncomputable section

namespace QuantumRep

/-- **The circle around a disc links a curve through the fat hole once.**  Let `G` be a smooth
map of `ℝ × ℂ` into Euclidean 3-space of period `2π` in the first variable and otherwise
injective, whose meridian `θ ↦ G (0, e^{iθ})` has Gauss linking integral `4π` or `-4π` with the
core `s ↦ G (s, 0)`.  Let `K` be the closed curve `x ↦ G (x + c, w₁)` with `‖w₁‖ < 1 / 2`, and
let `e` be a continuous injective map of the closed unit disc into the plane with `e 0 = 0`.
Then a loop `ℓ` in the complement of `K` that is the circle `ζ ↦ G (arctan 1, fatCollar (e ζ))`
has linking number `1` or `-1` with `K`. -/
theorem loopLinking_fatTube_disc {K : ℝ → EuclideanSpace ℝ (Fin 3)} (hK : ContDiff ℝ 1 K)
    (hp : Function.Periodic K (2 * Real.pi)) {G : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (hG : ContDiff ℝ ∞ G) (hper : ∀ (s : ℝ) (w : ℂ), G (s + 2 * Real.pi, w) = G (s, w))
    (hinj : ∀ (s t : ℝ) (w w' : ℂ), G (s, w) = G (t, w') →
      w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hlk : Knot.linkingIntegral (fun s => G (s, 0))
        (fun θ => G (0, Complex.exp (θ * Complex.I))) = 4 * Real.pi ∨
      Knot.linkingIntegral (fun s => G (s, 0))
        (fun θ => G (0, Complex.exp (θ * Complex.I))) = -(4 * Real.pi))
    {c : ℝ} {w₁ : ℂ} (hw₁ : ‖w₁‖ < 1 / 2) (hcore : ∀ x : ℝ, K x = G (x + c, w₁))
    {e : ℂ → ℂ} (he0 : e 0 = 0) (hec : ContinuousOn e (closedBall 0 1))
    (hei : InjOn e (closedBall 0 1)) (ℓ : C(Circle, ↥(range K)ᶜ))
    (hℓ : ∀ ζ : Circle, (ℓ ζ : EuclideanSpace ℝ (Fin 3)) =
      G (Real.arctan 1, fatCollar (e ζ))) :
    Knot.loopLinking hK hp ℓ = 1 ∨ Knot.loopLinking hK hp ℓ = -1 := by
  -- the part `‖w‖ > 1 / 2` of the tube misses `K`
  have hout : ∀ (s : ℝ) (w : ℂ), 1 / 2 < ‖w‖ → G (s, w) ∈ (range K)ᶜ := by
    rintro s w hw ⟨x, hx⟩
    rw [hcore] at hx
    rw [(hinj _ _ _ _ hx).1] at hw₁
    exact lt_irrefl _ (hw₁.trans hw)
  -- the punctured plane in the tube, at all heights
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : C(ℝ × ({0}ᶜ : Set ℂ), ↥(range K)ᶜ),
      ∀ p, (Γ p : EuclideanSpace ℝ (Fin 3)) = G (p.1, fatCollar (p.2 : ℂ)) :=
    ⟨⟨fun p => ⟨G (p.1, fatCollar (p.2 : ℂ)), hout _ _ (half_lt_norm_fatCollar p.2.2)⟩,
      (hG.continuous.comp (continuous_fst.prodMk (continuousOn_fatCollar.comp_continuous
        (continuous_subtype_val.comp continuous_snd) fun p => p.2.2))).subtype_mk _⟩,
      fun _ => rfl⟩
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : C(({0}ᶜ : Set ℂ), ↥(range K)ᶜ), ∀ z, g₀ z = Γ (0, z) :=
    ⟨Γ.comp (ContinuousMap.prodMk (ContinuousMap.const _ 0) (ContinuousMap.id _)), fun _ => rfl⟩
  obtain ⟨u, ℓ₀, ℓ₁, h₀, h₁, hom⟩ := exists_homotopic_comp_of_disc hec hei he0
  -- the loop is moved to the height `0`
  have hA : ℓ.Homotopic (g₀.comp ℓ₁) := by
    have hc : Continuous fun p : I × Circle => Γ ((1 - (p.1 : ℝ)) * Real.arctan 1, ℓ₁ p.2) :=
      Γ.continuous.comp
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          continuous_const).prodMk (ℓ₁.continuous.comp continuous_snd))
    refine ⟨{ toContinuousMap := ⟨_, hc⟩
              map_zero_left := fun ζ => Subtype.ext ?_
              map_one_left := fun ζ => ?_ }⟩
    · show (Γ ((1 - ((0 : I) : ℝ)) * Real.arctan 1, ℓ₁ ζ) : EuclideanSpace ℝ (Fin 3)) = ℓ ζ
      rw [hΓ, hℓ, h₁, Set.Icc.coe_zero, sub_zero, one_mul]
    · show Γ ((1 - ((1 : I) : ℝ)) * Real.arctan 1, ℓ₁ ζ) = g₀ (ℓ₁ ζ)
      rw [hg₀, Set.Icc.coe_one, sub_self, zero_mul]
  have hB : (g₀.comp ℓ₀).Homotopic ((g₀.comp ℓ₁).comp u) := by
    rw [ContinuousMap.comp_assoc]
    exact ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl g₀) hom
  have key : Knot.loopLinking hK hp (g₀.comp ℓ₀) =
      Knot.loopLinking hK hp ℓ * Circle.degree u := by
    rw [Knot.loopLinking_eq_of_homotopic hK hp hB, Knot.loopLinking_comp,
      Knot.loopLinking_eq_of_homotopic hK hp hA]
  -- the unit circle at the height `0` is the meridian
  set γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun θ => G (0, Complex.exp (θ * Complex.I)) with hγ
  have hγc : ContDiff ℝ 1 γ :=
    (hG.of_le ENat.LEInfty.out).comp (contDiff_const.prodMk
      (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp)
  have hexp : ∀ t : ℝ, ‖Complex.exp (t * Complex.I)‖ = 1 := fun t =>
    Complex.norm_exp_ofReal_mul_I t
  have hne : ∀ x t, K x ≠ γ t := by
    intro x t h
    rw [hcore] at h
    rw [(hinj _ _ _ _ h).1, hexp] at hw₁
    norm_num at hw₁
  have hmer := Knot.loopLinking_mul_eq_linkingIntegral hK hp hγc hne (g₀.comp ℓ₀) (fun s => by
    show (g₀ (ℓ₀ (Circle.exp (2 * Real.pi * s))) : EuclideanSpace ℝ (Fin 3)) =
      G (0, Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I))
    rw [hg₀, hΓ, h₀, fatCollar_of_norm_eq_one (Circle.norm_coe _), Circle.coe_exp])
  -- the curve `K` moves to the core inside the hole
  have hfam : Knot.linkingIntegral K γ = Knot.linkingIntegral (fun s => G (s, 0)) γ := by
    have hc₁ : ContDiff ℝ 2 fun p : ℝ × ℝ =>
        G (p.2 + Real.sin p.1 * c, (Real.sin p.1 : ℂ) * w₁) :=
      (hG.of_le ENat.LEInfty.out).comp
        ((contDiff_snd.add ((Real.contDiff_sin.comp contDiff_fst).mul contDiff_const)).prodMk
          ((Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp contDiff_fst)).mul
            contDiff_const))
    have hc₂ : ContDiff ℝ 2 fun p : ℝ × ℝ => γ p.2 :=
      (hG.of_le ENat.LEInfty.out).comp (contDiff_const.prodMk
        ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).cexp)
    have hp₁ : ∀ a : ℝ, Function.Periodic
        (fun s : ℝ => G (s + Real.sin a * c, (Real.sin a : ℂ) * w₁)) (2 * Real.pi) := by
      intro a s
      show G (s + 2 * Real.pi + Real.sin a * c, _) = G (s + Real.sin a * c, _)
      rw [add_right_comm, hper]
    have hp₂ : ∀ _ : ℝ, Function.Periodic γ (2 * Real.pi) := by
      intro _ t
      show G (0, Complex.exp (((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I)) =
        G (0, Complex.exp ((t : ℂ) * Complex.I))
      rw [Complex.ofReal_add, add_mul, Complex.exp_add]
      push_cast
      rw [Complex.exp_two_pi_mul_I, mul_one]
    have hne' : ∀ a s t : ℝ, G (s + Real.sin a * c, (Real.sin a : ℂ) * w₁) ≠ γ t := by
      intro a s t h
      have h' := congrArg norm (hinj _ _ _ _ h).1
      rw [hexp, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h'
      have h1 : |Real.sin a| ≤ 1 := Real.abs_sin_le_one a
      have h2 : 0 ≤ ‖w₁‖ := norm_nonneg _
      nlinarith [abs_nonneg (Real.sin a)]
    have h := Knot.linkingIntegral_eq_of_contDiff_family
      (g₁ := fun a s => G (s + Real.sin a * c, (Real.sin a : ℂ) * w₁)) (g₂ := fun _ => γ)
      hc₁ hc₂ hp₁ hp₂ hne' (Real.pi / 2) 0
    simp only [Real.sin_pi_div_two, Real.sin_zero, Complex.ofReal_one, Complex.ofReal_zero,
      one_mul, zero_mul, add_zero] at h
    rw [← h]
    congr 1
    exact funext hcore
  rw [hfam] at hmer
  have hpi : (4 * Real.pi) ≠ 0 := by positivity
  have hunit : IsUnit (Knot.loopLinking hK hp ℓ) := by
    rcases hlk with h | h
    · have h1 : (Knot.loopLinking hK hp (g₀.comp ℓ₀) : ℝ) = 1 := by
        rw [h] at hmer
        exact mul_right_cancel₀ hpi (hmer.trans (one_mul _).symm)
      have h2 : Knot.loopLinking hK hp (g₀.comp ℓ₀) = 1 := by exact_mod_cast h1
      exact IsUnit.of_mul_eq_one _ (key.symm.trans h2)
    · have h1 : (Knot.loopLinking hK hp (g₀.comp ℓ₀) : ℝ) = -1 := by
        rw [h] at hmer
        exact mul_right_cancel₀ hpi (hmer.trans (by ring))
      have h2 : Knot.loopLinking hK hp (g₀.comp ℓ₀) = -1 := by exact_mod_cast h1
      exact IsUnit.of_mul_eq_one (-Circle.degree u) (by rw [mul_neg, ← key, h2, neg_neg])
  exact Int.isUnit_iff.1 hunit

end QuantumRep
