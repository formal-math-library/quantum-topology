/-
The perturbations with a reducible monopole are those of one cohomology class.
-/
import Canon.Lemmas.Manifold.WindingHomUniverse
import Canon.Lemmas.SeibergWitten.Chambers.PairingCriterion
import Canon.SeibergWitten.TuraevClass

/-!
# The class of the perturbations with a reducible monopole

A closed two-form `η` on a closed three-manifold is minus the curvature of a gauge field exactly
when its pairing with the angular form of every map to the circle is `4π` times the pairing of the
half Chern form: the angular forms of such maps are a lattice in the harmonic forms, on which the
wall form has to vanish.

## Main results

* `SeibergWitten.exists_reducible_iff_forall_integral`: the criterion.
* `SeibergWitten.exists_isMonopole_ae_eq_zero_iff`: reducible monopoles as gauge fields.
* `SeibergWitten.exists_isMonopole_ae_eq_zero_iff_of_isTuraevClass`: the criterion for monopoles,
  with the homology class of the field.
-/

universe u

open Set MeasureTheory AlgebraicTopology CategoryTheory Manifold Manifold.FrameHodge Module
open scoped Manifold ContDiff

noncomputable section

namespace SeibergWitten

open IsHalfChernClass (halfChernForm)

/-- A linear form which is bounded up to a set on which it vanishes is zero. -/
theorem eq_zero_of_forall_exists_norm_sub_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set V} {R : ℝ} (hS : ∀ v : V, ∃ l ∈ S, ‖v - l‖ ≤ R) (φ : V →L[ℝ] ℝ)
    (hφ : ∀ l ∈ S, φ l = 0) (v : V) : φ v = 0 := by
  have hb : ∀ v, |φ v| ≤ ‖φ‖ * R := fun v => by
    obtain ⟨l, hl, hle⟩ := hS v
    have h := (φ.le_opNorm (v - l)).trans (mul_le_mul_of_nonneg_left hle (norm_nonneg φ))
    rwa [map_sub, hφ l hl, sub_zero] at h
  by_contra hv
  obtain ⟨n, hn⟩ := exists_nat_gt (‖φ‖ * R / |φ v|)
  have h := hb ((n : ℝ) • v)
  rw [map_smul, smul_eq_mul, abs_mul, Nat.abs_cast] at h
  exact absurd h (not_le.2 ((div_lt_iff₀ (abs_pos.2 hv)).1 hn))

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {u : (x : M) → TangentSpace I x} {k : ℕ}
  {he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ}

/-- **The class of the perturbations with a reducible monopole.** -/
theorem exists_reducible_iff_forall_integral (o : Manifold.Orientation I M)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hu : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (hη : η ∈ closedTwoForms he k) :
    (∃ a : ↥(frameSobolevJets (Fin 3 → ℝ) he), ∀ᵐ x ∂frameVolume e, ∀ i : Fin 3,
      curvature he u x (a.1 x).1 (a.1 x).2 (i + 1) (i + 2)
        + η x ![e (i + 1) x, e (i + 2) x] = 0) ↔
      ∀ F : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ F → (∀ x, ‖F x‖ = 1) →
        integral I o (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I F) η) =
          4 * Real.pi * integral I o (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I F)
            (halfChernForm he u)) := by
  refine ⟨fun hex F hF h1 => ?_, fun hF => (exists_reducible_iff_wallCoord he hu hu0 hη).2 ?_⟩
  · obtain ⟨h, g, hh, hg, hgh⟩ := exists_harmonic_angularForm he hF h1
    have h2 := Chambers.integral_wedgeOne_sub_eq_wallCoord o ho hu hu0 hF (c := 1) hh hg
      (fun x i => by rw [one_mul, hgh x i]) hη
    rw [(exists_reducible_iff_wallCoord he hu hu0 hη).1 hex h hh, mul_zero] at h2
    exact (sub_eq_zero.1 h2).symm
  obtain ⟨n, h, hh, horth, hexp⟩ := exists_harmonic_basis he
  obtain ⟨R, hR⟩ := exists_bound_sub_angular he hh horth hexp
  have hsum : ∀ l : Fin n → ℝ, wallCoord he u η (∑ k, l k • h k) =
      ∑ k, l k * wallCoord he u η (h k) := fun l => by
    simp only [wallCoord, ← integral_const_mul]
    rw [← integral_finsetSum _ fun k _ => ((Chambers.integrable_sum_mul_harmonic
      (memLp_wallForm_and_closed he hu hu0 hη).1 (hh k)).const_mul (l k))]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  set φ : (Fin n → ℝ) →L[ℝ] ℝ := ∑ k, wallCoord he u η (h k) • ContinuousLinearMap.proj k with hφ
  have hφa : ∀ l, φ l = wallCoord he u η (∑ k, l k • h k) := fun l => by
    rw [hsum]
    simp [hφ, mul_comm]
  intro b hb
  rw [hexp b hb, ← hφa]
  refine eq_zero_of_forall_exists_norm_sub_le hR φ ?_ _
  rintro l ⟨F, hFs, hF1, hFl⟩
  have h2 := Chambers.integral_wedgeOne_sub_eq_wallCoord o ho hu hu0 hFs (c := 1)
    (h := ∑ k, l k • h k) (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hh k))
    (g := fun _ => 0) contMDiff_const
    (fun x i => by rw [hFl]; simp [frameDeriv_constant]) hη
  rw [hF F hFs hF1, sub_self, one_mul] at h2
  rw [hφa, ← h2]

omit [T2Space M] [CompactSpace M] in
/-- A monopole with vanishing spinor is a gauge field with curvature minus the perturbation. -/
theorem exists_isMonopole_ae_eq_zero_iff {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} :
    (∃ c : Configuration he, IsMonopole he u η c ∧ ∀ᵐ x ∂frameVolume e, (c.1 x).1.1 = 0) ↔
      ∃ a : ↥(frameSobolevJets (Fin 3 → ℝ) he), ∀ᵐ x ∂frameVolume e, ∀ i : Fin 3,
        curvature he u x (a.1 x).1 (a.1 x).2 (i + 1) (i + 2)
          + η x ![e (i + 1) x, e (i + 2) x] = 0 := by
  constructor
  · rintro ⟨c, hc, h0⟩
    refine ⟨oneFormOfConfiguration he c, ?_⟩
    filter_upwards [hc, h0, oneFormOfConfiguration_ae he c] with x hx hx0 hxa i
    have h2 := congrFun (congrArg Prod.snd hx) i
    simp only [seibergWittenAt, hx0] at h2
    have h3 : quadratic (direction he u x) 0 (Pi.single i 1) = 0 := by
      simp [quadratic, spinorInner, clifford]
      rfl
    rw [h3, Complex.zero_im, mul_zero, zero_sub, Prod.snd_zero, Pi.zero_apply, neg_eq_zero] at h2
    rw [hxa]
    exact h2
  · rintro ⟨a, ha⟩
    refine ⟨reducibleConfiguration he a, ?_, ?_⟩
    · filter_upwards [ha, reducibleConfiguration_ae he a] with x hx hxa
      rw [hxa, seibergWittenAt_reducible]
      exact Prod.ext rfl (funext fun i => by
        simp only [hx i, neg_zero, Prod.snd_zero, Pi.zero_apply])
    · filter_upwards [reducibleConfiguration_ae he a] with x hxa
      rw [hxa]

/-- **Reducible monopoles exist for the perturbations of one class**, four times pi times the class
of the field. -/
theorem exists_isMonopole_ae_eq_zero_iff_of_isTuraevClass (o : Manifold.Orientation I M)
    {g : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)} (hg : IsTuraevClass o he u g)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (hη : η ∈ closedTwoForms he k) :
    (∃ c : Configuration he, IsMonopole he u η c ∧ ∀ᵐ x ∂frameVolume e, (c.1 x).1.1 = 0) ↔
      ∀ (θ : M → ℂ) (α : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ),
        ContMDiff I 𝓘(ℝ, ℂ) ∞ θ → IsWindingHom θ α →
          integral I o (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I θ) η) =
            4 * Real.pi * α g := by
  obtain ⟨-, -, ho, hu, hu0, hdeg⟩ := hg
  rw [exists_isMonopole_ae_eq_zero_iff, exists_reducible_iff_forall_integral o ho hu hu0 hη]
  refine ⟨fun h θ α hθ hα => ?_, fun h F hF h1 => ?_⟩
  · rw [h θ hθ hα.2.1, ← hdeg θ α hθ hα]
    rfl
  · obtain ⟨α, hα⟩ := exists_isWindingHom_of_compact I hF.continuous h1
    rw [h F α hF hα, ← hdeg F α hF hα]
    rfl

end SeibergWitten

end
