/-
Tubes about the binding of an open book that lie in a given open tube.
-/
import Canon.Lemmas.Knot.ThinnedTube
import Canon.Lemmas.Knot.TubeScaleOrientation
import Canon.Lemmas.FurtherProofs.ContactClass.Untwist.TurnedBook

/-!
# Inner tubes

All solid tori of a tube, even those of large radius, can be made to lie in a given open tube,
while they still cover a given compact part of it.

## Main results

* `RefinedNotions.OpenBookClass.exists_innerTube`
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.OpenBookClass

open FurtherProofs.ContactClass Knot

/-- Shrinking a grown point gives the point back. -/
theorem radialShrink_radialGrow {s : ℝ} {v : ℂ} (hv : s * Complex.normSq v < 1) :
    radialShrink s (radialGrow s v) = v := by
  have h1 : 0 < 1 - s * Complex.normSq v := by linarith
  have h2 : 1 + s * Complex.normSq (radialGrow s v) = (1 - s * Complex.normSq v)⁻¹ := by
    rw [radialGrow, Complex.real_smul, Complex.normSq_mul, Complex.normSq_ofReal, ← sq, inv_pow,
      Real.sq_sqrt h1.le]
    field_simp
    ring
  rw [radialShrink, h2, Real.sqrt_inv, inv_inv, radialGrow, smul_smul,
    mul_inv_cancel₀ (Real.sqrt_pos.2 h1).ne', one_smul]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Link (𝓡 3) M n} {o : Manifold.Orientation (𝓡 3) M}
  {T : Tube L} {ρ : M → ℂ} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The open solid tori lie in the closed ones. -/
theorem openTube_subset_closedTube (T : Tube L) : T.openTube ⊆ T.closedTube :=
  iUnion_mono fun _ => image_mono (prod_mono_right Metric.ball_subset_closedBall)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The link lies in the open solid tori. -/
theorem carrier_subset_openTube (T : Tube L) : L.carrier ⊆ T.openTube := iUnion_subset fun i => by
  rintro _ ⟨t, rfl⟩
  exact mem_iUnion.2 ⟨i, (t, 0), ⟨mem_univ _, Metric.mem_ball_self one_pos⟩, T.core i t⟩

/-- **Inner tubes.**  The tube can be made to lie in its open solid tori, where it still covers a
given compact set. -/
theorem exists_innerTube [T2Space M] (h : IsTurnedBook o T ρ H) {C : Set M} (hC : IsCompact C)
    (hCT : C ⊆ T.openTube) :
    ∃ S : Tube L, IsTurnedBook o S ρ H ∧ C ⊆ S.openTube ∧ ∀ i p, S i p ∈ T.openTube := by
  have hlt : ∀ w : ℂ, ‖radialShrink 1 w‖ < 1 := fun w => by
    have h1 := mul_normSq_radialShrink_lt zero_le_one w
    rwa [one_mul, Complex.normSq_eq_norm_sq, sq_lt_one_iff₀ (norm_nonneg _)] at h1
  have h01 : ∀ i : Fin n, (0 : ℝ) ≤ (fun _ => 1 : Fin n → ℝ) i := fun _ => zero_le_one
  have hk0 : ∀ k : ℕ, (0 : ℝ) < k + 1 := fun k => k.cast_add_one_pos
  let S : ℕ → Tube L := fun k => (T.squeeze (fun _ => 1) h01).scale (k + 1) (hk0 k).ne'
  have hS : ∀ (k : ℕ) i t w, S k i (t, w) = T i (t, radialShrink 1 (((k + 1 : ℝ) : ℂ) * w)) :=
    fun k i t w => rfl
  have hmem : ∀ (k : ℕ) i t {w : ℂ}, ‖w‖ < k + 1 → T i (t, radialShrink 1 w) ∈ (S k).openTube :=
    fun k i t {w} hw => mem_iUnion.2 ⟨i, (t, ((k + 1 : ℝ) : ℂ)⁻¹ * w), ⟨mem_univ _, by
      rwa [mem_ball_zero_iff, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (hk0 k).le, inv_mul_lt_iff₀ (hk0 k), mul_one]⟩, by
      rw [hS, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 (hk0 k).ne')]⟩
  have hmono : Monotone fun k => (S k).openTube := fun k l hkl => iUnion_subset fun i => by
    rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    rw [hS]
    refine hmem l i t ?_
    rw [mem_ball_zero_iff] at hw
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hk0 k).le]
    have h2 : (k : ℝ) ≤ l := Nat.cast_le.2 hkl
    nlinarith [norm_nonneg w, hk0 k]
  obtain ⟨k, hk⟩ := hC.elim_directed_cover (fun k => (S k).openTube)
    (fun k => (S k).isOpen_openTube) (fun x hx => by
      obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 (hCT hx)
      obtain ⟨k, hk⟩ := exists_nat_gt ‖radialGrow 1 w‖
      rw [← radialShrink_radialGrow (s := 1) (v := w) (by
        rwa [one_mul, Complex.normSq_eq_norm_sq, sq_lt_one_iff₀ (norm_nonneg w),
          ← mem_ball_zero_iff])]
      exact mem_iUnion.2 ⟨k, hmem k i t (hk.trans (lt_add_one _))⟩) hmono.directed_le
  refine ⟨S k, { h with
    preservesOrientation := Tube.scale_preservesOrientation
      (Export.SphereGluing.preservesOrientation_squeeze h.preservesOrientation _ h01) (hk0 k)
    angle_tube := fun i t w hw => ?_
    turn_tube := ?_ }, hk, fun i p => mem_iUnion.2
      ⟨i, _, ⟨mem_univ _, mem_ball_zero_iff.2 (hlt _)⟩, (hS k i p.1 p.2).symm⟩⟩
  · set v : ℂ := ((k + 1 : ℝ) : ℂ) * w with hv
    have h2 : 0 < (√(1 + 1 * Complex.normSq v))⁻¹ * (k + 1) := mul_pos (inv_pos.2
      (Real.sqrt_pos.2 (by linarith [Complex.normSq_nonneg v]))) (hk0 k)
    have h3 : radialShrink 1 v = (((√(1 + 1 * Complex.normSq v))⁻¹ * (k + 1) : ℝ) : ℂ) * w := by
      rw [radialShrink, Complex.real_smul, Complex.ofReal_mul, mul_assoc]
    have h4 := Complex.ofReal_ne_zero.2 h2.ne'
    rw [hS, h3, h.angle_tube i t _ (mul_ne_zero h4 hw), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg h2.le, Complex.ofReal_mul _ ‖w‖, mul_div_mul_left _ _ h4]
  · rintro i ⟨t, w⟩ - u
    refine (h.turn_tube i _ (hlt _).le u).trans (congrArg (fun v => T i (t, v)) ?_)
    show (Circle.exp u : ℂ) * radialShrink 1 (((k + 1 : ℝ) : ℂ) * w) =
      radialShrink 1 (((k + 1 : ℝ) : ℂ) * ((Circle.exp u : ℂ) * w))
    rw [mul_left_comm, radialShrink, radialShrink, Complex.normSq_mul (Circle.exp u : ℂ),
      Circle.normSq_coe, one_mul, one_mul, mul_smul_comm]

end RefinedNotions.OpenBookClass
