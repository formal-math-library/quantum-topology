/-
The sums of the sewn series over a set of normalised curves, horizontal in the parameter.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.SewnDeformation
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.SliceSums
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.Iso
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.MotionDifference
import Canon.Lemmas.FurtherNotions.Ghost.Horizontal

/-!
# Sewn forms horizontal in the parameter

Over a set of normalised curves with common bounds let lifts of `t d/dt` and series of the
connections of plumbed curves be given.  Multiplied by the factor with logarithmic derivative
`d / t`, `d` the defect of the scalars along the lift, the sums of the sewn series are horizontal
in the parameter, on one interval of parameters for all the curves and labels.

## Main results

* `FarTopology.ConformalBlocks.exists_horizontalSums`: the horizontal sums.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff Topology
open BordismB CFT ModularFunctor Metric Set Filter

namespace FarTopology.ConformalBlocks

/-- The value of a multiple of a combination of forms. -/
theorem smul_sum_smul_apply {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℂ V] (a : ℂ)
    (x : ι → ℂ) (f : ι → Module.Dual ℂ V) (v : V) :
    (a • ∑ i, x i • f i) v = a * ∑ i, x i * f i v := by
  simp [LinearMap.sum_apply]

/-- The value of a combination of forms at a sum with a multiple. -/
theorem sum_mul_apply_add_smul {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℂ V]
    (x : ι → ℂ) (f : ι → Module.Dual ℂ V) (v w : V) (a : ℂ) :
    ∑ i, x i * f i (v + a • w) = (∑ i, x i * f i v) + a * ∑ i, x i * f i w := by
  simp only [map_add, map_smul, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
    mul_left_comm a]

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {S S' : MarkedSurface} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {m : ℕ}

/-- The operator of the connection is homogeneous in the series of the motion. -/
theorem apply_connectionOperator_smul {l : S.points → Weight N K}
    (Φ : Module.Dual ℂ (StateSpace hN l m)) (a : ℂ)
    (ℓ σ : PointIndex S m → LaurentSeries ℂ) (u : StateSpace hN l m) :
    Φ (connectionOperator hN l (fun i => a • ℓ i) σ u) =
      a * (Φ (motionOperator hN l ℓ u) + connectionScalar N K ℓ σ * Φ u) := by
  have h := apply_connectionOperator_smul_add Φ a 0 ℓ ℓ σ u
  rw [zero_mul, add_zero] at h
  rwa [show (fun i => a • ℓ i + (0 : ℂ) • ℓ i) = fun i => a • ℓ i from
    funext fun i => HahnSeries.ext (funext fun j => by
      rw [HahnSeries.coeff_add, HahnSeries.coeff_smul, HahnSeries.coeff_smul, zero_smul,
        add_zero])] at h

/-- **Horizontal sums.**  Over a set of normalised curves with nodal bounds, lifts of `t d/dt`,
series of the connections of the plumbed curves and their motions along the parameter give on one
interval factors near one with which the sewn forms are horizontal in the parameter; coefficients
bounded over the set grow there at most geometrically. -/
theorem exists_horizontalSums (G : S.Glueing p q g S') (γ : SewingFamily hN K)
    (hγ : ∀ a, IsSewingElements hN a.weight (LabelSet.dual a).weight (γ a))
    {X : Type} (k : X → PointedCurve S m) {ρ : ℝ} {n : ℕ} {M R : ℝ} (hM : 0 ≤ M) (hR : 1 ≤ R)
    (hρ : 0 < ρ) (hb : ∀ x, HasNodalBounds (k x) p q ρ n M R)
    {n' : ℕ} {M' R' : ℝ} (L : X → ℕ → PointIndex S m → LaurentSeries ℂ)
    (σ : X → PointIndex S m → LaurentSeries ℂ)
    (σs : X → ℕ → PointIndex S' m → LaurentSeries ℂ)
    (hL : ∀ x, IsSewingLift p q 1 (L x) n' M' R')
    (hV : ∀ x j, ∃ t V, PointedCurve.IsMotion (fun _ => k x) t V (L x j))
    (hσ : ∀ x, IsNormalisedConnectionAt (k x) (σ x))
    (hσ₀ : ∀ x i, ∀ j < (0 : ℤ), (σ x i).coeff j = 0)
    (hσb : ∀ x i (j : ℤ), ‖(σ x i).coeff j‖ ≤ M' * R' ^ j.natAbs)
    (hσs : ∀ x i, σs x 0 i = σ x (glueingPointIndex G i))
    (hσs₀ : ∀ x j i, ∀ e < (0 : ℤ), (σs x j i).coeff e = 0)
    (hσsb : ∀ x j i (e : ℤ), ‖(σs x j i).coeff e‖ ≤ M' * R' ^ (j + e.natAbs))
    (C : X → ℝ → PointedCurve S' m) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hC : ∀ x, ∀ t ∈ Ioo 0 t₀, PointedCurve.IsPlumbed G (k x) t (C x t) ∧
      IsNormalisedConnectionAt (C x t) fun i => liftSum (σs x) 0 (t : ℂ) i)
    (hmot : ∀ x, ∀ τ : ℝ → ℝ, ContDiff ℝ ∞ τ → (∀ r, τ r ∈ Ioo 0 t₀) →
      PointedCurve.IsSmoothPath (fun u => C x (τ u)) ∧
        ∀ r, ∃ V, PointedCurve.IsMotion (fun u => C x (τ u)) r V fun i =>
          ((deriv τ r / τ r : ℝ) : ℂ) • liftSum (L x) n' (τ r : ℂ) (glueingPointIndex G i)) :
    ∃ (t₁ B : ℝ), 0 < t₁ ∧ t₁ ≤ t₀ ∧
      (∀ x, ∃ h, IsSewingFactor h ∧ (∀ t ∈ Ioo 0 t₁, h (t : ℂ) ≠ 0 ∧ ‖h t - 1‖ ≤ B * t) ∧
        ∀ τ : ℝ → ℝ, ContDiff ℝ ∞ τ → (∀ r, τ r ∈ Ioo 0 t₁) → ∀ l (Ψ : NodeVacua G l (k x)),
          ∃ F, (∀ r, F r ∈ vacua hN (C x (τ r))
              (labelWeight (MarkedSurface.Labeled.mk S' l))) ∧
            IsHorizontal hN (fun r => C x (τ r)) (labelWeight (MarkedSurface.Labeled.mk S' l)) F ∧
            ∀ r, IsSewnForm G γ h (τ r) l (k x) Ψ (F r)) ∧
      ∀ (l : S'.points → LevelLabel hN K) (μ : LevelLabel hN K)
        (Ψ : X → Module.Dual ℂ
          (StateSpace hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) m)),
        (∀ x, Ψ x ∈ vacua hN (k x) (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ)))) →
        (∀ w (D : ℕ), ∃ A, ∀ x, ‖sewnCoeff G γ l μ D (Ψ x) w‖ ≤ A) →
          ∀ w, ∃ A, ∀ x (D : ℕ), ‖sewnCoeff G γ l μ D (Ψ x) w‖ ≤ A * t₁⁻¹ ^ D := by
  classical
  have : Fintype (LevelLabel hN K) := Fintype.ofFinite _
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨t₀, 0, ht₀, le_rfl, isEmptyElim, fun l μ Ψ _ _ w => ⟨0, isEmptyElim⟩⟩
  have hR' : 1 ≤ R' := (hL hX.some).one_le
  obtain ⟨r, B, hr, hB, hdef⟩ := exists_scalarDefect G N K m n' (M := M') hR'
  let d : X → ℂ → ℂ := fun x z => connectionScalar N K
    (fun i => liftSum (L x) n' z (glueingPointIndex G i)) (liftSum (σs x) 0 z) -
      ∑' j, connectionScalar N K (L x j) (σ x) * z ^ j
  have hd := fun x => hdef _ _ _ _ (hL x) (hσ₀ x) (hσb x) (hσs x) (hσs₀ x) (hσsb x) (d x)
    fun _ => rfl
  choose h hfac hh using fun x => exists_factor hr (hd x).1 (hd x).2.1 (hd x).2.2.1
  obtain ⟨tB, htB, hsums⟩ := exists_sewnSums G γ hγ k hM hR hρ hb hL hV hσ hσ₀ hσb
  set t₁ := min (min t₀ tB) (min r (r / (B + 1)))
  have ht₁ : 0 < t₁ :=
    lt_min (lt_min ht₀ htB) (lt_min hr (div_pos hr (by linarith)))
  have htmem : ∀ t ∈ Ioo 0 t₁, t ∈ Ioo 0 t₀ ∧ t ∈ Ioo 0 tB ∧
      (t : ℂ) ∈ ball (0 : ℂ) (min r (r / (B + 1))) ∧ ‖(t : ℂ)‖ = t := fun t ht => by
    obtain ⟨h₁, h₂⟩ := lt_min_iff.1 ht.2
    obtain ⟨h₁, h₁'⟩ := lt_min_iff.1 h₁
    have hn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    exact ⟨⟨ht.1, h₁⟩, ⟨ht.1, h₁'⟩, mem_ball_zero_iff.2 (hn.trans_lt h₂), hn⟩
  refine ⟨t₁, 2 * (B / r), ht₁, (min_le_left _ _).trans (min_le_left _ _),
    fun x => ⟨h x, hfac x, fun t ht => ?_, fun τ hτ hτI l Ψ => ?_⟩, fun l μ Ψ hΨ hbd w => ?_⟩
  · obtain ⟨h1, h2, -⟩ := hh x t (htmem t ht).2.2.1
    exact ⟨h1, h2.trans_eq (by rw [(htmem t ht).2.2.2])⟩
  · have hmem : ∀ μ (y : X), (if y = x then (Ψ μ).1 else 0) ∈
        vacua hN (k y) (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) := fun μ y => by
      split_ifs with e
      · rw [e]
        exact (Ψ μ).2
      · exact Submodule.zero_mem _
    choose Φ hΦs hΦv hΦd using fun μ => (hsums l μ _ (hmem μ)).2
    let F : ℝ → Module.Dual ℂ (StateSpace hN (labelWeight (MarkedSurface.Labeled.mk S' l)) m) :=
      fun u => h x (τ u) • ∑ μ, ((τ u ^ conformalWeight μ.weight : ℝ) : ℂ) • Φ μ x (τ u)
    have hF : ∀ u, F u ∈ vacua hN (C x (τ u)) (labelWeight (MarkedSurface.Labeled.mk S' l)) :=
      fun u => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _
        (hΦv μ x _ (htmem _ (hτI u)).2.1 _ (hC x _ (htmem _ (hτI u)).1).1))
    obtain ⟨hs, hmot'⟩ := hmot x τ hτ fun u => (htmem _ (hτI u)).1
    refine ⟨F, hF, (isHorizontal_iff hs S'.isIntegralLagrangian).2 fun u V ℓ σ' hV' hσ' w => ?_,
      fun u => isSewnForm_of_hasSum G γ (h x) (hτI u).1 Ψ fun μ w => ?_⟩
    · have hFw : ∀ u v, F u v = h x (τ u) *
          ∑ μ, ((τ u ^ conformalWeight μ.weight : ℝ) : ℂ) * Φ μ x (τ u) v :=
        fun u v => smul_sum_smul_apply _ _ _ _
      obtain ⟨W, hW⟩ := hmot' u
      have ht := htmem _ (hτI u)
      have hconn := (apply_connectionOperator_eq hV' hW hσ' (hF u) w).trans
        (apply_connectionOperator_smul (F u) _ _ σ' w)
      have hdH := ((hh x _ ht.2.2.1).2.2).comp_ofReal
      have hdS := HasDerivAt.fun_sum (u := Finset.univ) fun μ _ => hΦd μ x _ ht.2.1 w
      have hdF : HasDerivAt (fun u => F u w) (deriv τ u • _) u :=
        ((hdH.mul hdS).scomp u (hτ.differentiable (by simp) u).hasDerivAt).congr_of_eventuallyEq
          (Eventually.of_forall fun u => hFw u w)
      refine hdF.congr_deriv (Eq.trans ?_ hconn.symm)
      have hne : (τ u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hτI u).1.ne'
      have hsl : dslope (d x) 0 (τ u : ℂ) = d x (τ u) / τ u := by
        rw [dslope_of_ne _ hne, slope_def_field, (hd x).2.1, sub_zero, sub_zero]
      have hpow : ∀ a : ℝ, ((τ u ^ (a - 1) : ℝ) : ℂ) = ((τ u ^ a : ℝ) : ℂ) * (τ u : ℂ)⁻¹ :=
        fun a => by rw [Real.rpow_sub_one (hτI u).1.ne', Complex.ofReal_div, div_eq_mul_inv]
      rw [hσ'.unique (hC x _ ht.1).2]
      erw [hFw u, hFw u]
      rw [Complex.real_smul, hsl, Complex.ofReal_div]
      simp only [hpow, mul_comm _ (τ u : ℂ)⁻¹, mul_assoc, ← Finset.mul_sum, d]
      erw [sum_mul_apply_add_smul]
      have key : ∀ {a x H A B S₀ g : ℂ}, x ≠ 0 →
          a * ((g - S₀) / x * (H * A) + H * (x⁻¹ * (B + S₀ * A))) =
            a / x * (H * B + g * (H * A)) := fun hx => by
        field_simp
        ring
      exact key hne
    · simpa using hΦs μ x (τ u : ℂ) (mem_ball_zero_iff.2
        ((htmem _ (hτI u)).2.2.2.trans_lt (htmem _ (hτI u)).2.1.2)) w
  · obtain ⟨A, hA⟩ := (hsums l μ Ψ hΨ).1 hbd w
    refine ⟨max A 0, fun x D => (hA x D).trans (mul_le_mul (le_max_left _ _) ?_
      (pow_nonneg (inv_nonneg.2 htB.le) _) (le_max_right _ _))⟩
    exact pow_le_pow_left₀ (inv_nonneg.2 htB.le)
      (inv_anti₀ ht₁ ((min_le_left _ _).trans (min_le_right _ _))) D

end FarTopology.ConformalBlocks

end
