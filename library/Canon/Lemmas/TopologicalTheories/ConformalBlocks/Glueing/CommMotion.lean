/-
The field across a node moves the plumbed curves, with neither zero nor pole at two points.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.BandMotion
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.Speeds
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.CommField

/-!
# The field of the plumbed curves

On a curve with two branches and two further points the field across the node sums at a small
parameter to a motion of the constant path of each curve plumbed at the branches, with functions
with poles at the points as factors.  At the two further points its expansion has neither zero
nor pole, with leading coefficient bounded below independently of the parameter.

## Main results

* `FarTopology.ConformalBlocks.exists_plumbedUnitField`: the field and its motions.
-/

noncomputable section

open BordismB CFT Set Metric
open scoped Manifold Topology

namespace FarTopology.ConformalBlocks

/-- **The field of the plumbed curves**: the lift of zero across the node is a motion of every
curve plumbed with a small enough parameter, uniformly a unit at the two further points. -/
theorem exists_plumbedUnitField {S S₁ : MarkedSurface} {m : ℕ} {p q a b : S.points}
    {a₁ b₁ : S₁.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (G : S.Glueing p q c S₁) (k : PointedCurve S m) (ha : G.collapse a₁ = a)
    (hb : G.collapse b₁ = b) (hab : a₁ ≠ b₁) (hpq : p ≠ q)
    (hx : ∀ x, ∃ j, k.point (Sum.inr j) ∈ connectedComponent (α := S.surface.carrier) x) {r : ℝ}
    (hr : IsDiscRadius k.insertion r) :
    ∃ (n : ℕ) (M R s₀ a₀ : ℝ) (ℓ : ℕ → PointIndex S m → LaurentSeries ℂ),
      0 ≤ M ∧ 0 < s₀ ∧ 0 < a₀ ∧ s₀ * R ≤ 1 / 2 ∧ IsSewingLift p q 0 ℓ n M R ∧
      (∀ z : ℂ, ‖z‖ < s₀ → ∀ β,
        (∀ j < (0 : ℤ), (liftSum ℓ n z (Sum.inl (cond β b a))).coeff j = 0) ∧
          a₀ ≤ ‖(liftSum ℓ n z (Sum.inl (cond β b a))).coeff 0‖) ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ r → ∃ s₁, 0 < s₁ ∧
        ∀ (s : ℝ) (w : S₁.surface.carrier → ℂ) (k₁ : PointedCurve S₁ m),
          IsBandCurve G k s δ w k₁ → s < s₁ → ∀ e ∈ k₁.insertion.expansions, ∀ t : ℝ,
            ∃ V, PointedCurve.IsMotion (fun _ => k₁) t V
              (e * fun i => liftSum ℓ n (s : ℂ) (glueingPointIndex G i)) := by
  have hne : ∀ (x : S.points) (x₁ : S₁.points), G.collapse x₁ = x → x ≠ p ∧ x ≠ q := by
    intro x x₁ h
    have e : glueingPointIndex (m := m) G (Sum.inl x₁) = Sum.inl x :=
      congrArg Sum.inl (Subtype.ext h)
    obtain ⟨hp, hq⟩ := PointedCurve.glueingPointIndex_ne G (Sum.inl x₁ : PointIndex S₁ m)
    rw [e] at hp hq
    exact ⟨fun h => hp (congrArg Sum.inl h), fun h => hq (congrArg Sum.inl h)⟩
  obtain ⟨hap, haq⟩ := hne a a₁ ha
  obtain ⟨hbp, hbq⟩ := hne b b₁ hb
  have hab' : a ≠ b := fun h => hab (Subtype.ext
    (G.bijOn_collapse.injOn ((G.mem_points_iff _).1 a₁.2).1 ((G.mem_points_iff _).1 b₁.2).1
      (by rw [ha, hb, h])))
  obtain ⟨n, M, R, ℓ, f, v, V₀, Vv, hM, hrR, hrR', hlift, hV₀, hVv, hf, hneg, hlead, hzero⟩ :=
    exists_fieldSeries k hpq hab' hap haq hbp hbq hx hr
  have hR : 1 ≤ R := hlift.one_le
  obtain ⟨R', hRR', hspeeds⟩ := exists_speeds_of_lift n hM hR
  have hR' : 0 < R' := zero_lt_one.trans_le (hR.trans hRR')
  refine ⟨n, M, R, (2 * R)⁻¹,
    min ‖(ℓ 0 (Sum.inl a)).coeff 0‖ ‖(ℓ 0 (Sum.inl b)).coeff 0‖, ℓ, hM, by positivity,
    lt_min (norm_pos_iff.2 (hlead false)) (norm_pos_iff.2 (hlead true)),
    le_of_eq (by field_simp), hlift, fun z _ β => ⟨fun j hj => ?_, ?_⟩, fun δ hδ hδr => ?_⟩
  · rw [coeff_liftSum]
    simp [hneg _ β j hj]
  · rw [coeff_liftSum, if_neg ((neg_nonpos.2 (Int.natCast_nonneg _)).not_gt), tsum_eq_single 0 fun l
      hl => by
      rw [hzero l β (Nat.one_le_iff_ne_zero.2 hl), mul_zero], pow_zero, one_mul]
    cases β
    exacts [min_le_left _ _, min_le_right _ _]
  · refine ⟨δ ^ 2 / R', by positivity, fun s w k₁ hband hs e he t => ?_⟩
    obtain ⟨V, φ, hV, hℓ, hφ, hleft, hright⟩ := hspeeds (fun _ => k) 0 (f := f) hr hrR hrR'
      hlift hV₀ hVv hf δ s hband.parameter_pos hδ hδr ((lt_div_iff₀ hR').1 hs) fun β u hu => by
        have hi := k.insertion.coord (Sum.inl (cond β q p)) |>.map_target
          (hr.subset_target _ (closedBall_subset_closedBall (by linarith [hr.pos])
            (ball_subset_closedBall hu)))
        let := k.complexStructure.chartedSpace
        have : RiemannSurface S.surface.carrier := k.complexStructure.isRiemannSurface
        exact PointedCurve.isCoordinateFamilyAt_const k
          (k.insertion.coord _).open_source (k.contMDiffOn_coord _)
          (fun y hy => ((contMDiffOn_of_mem_maximalAtlas (k.insertion.2 _).1).mdifferentiableOn
            (by simp) _ hy).mdifferentiableAt ((k.insertion.coord _).open_source.mem_nhds hy))
          hi (bijective_coordinateDifferential_of_preservesAt (k.preservesAt_coord hi)) 0
    obtain ⟨V', hV'⟩ := hband.exists_isMotion_const hV hℓ hφ hleft
      (fun u hu => (hright u hu).trans (by ring)) 0
    exact hV'.mul_expansions he t

end FarTopology.ConformalBlocks

end
