/-
Configurations carried along a given conjugation.
-/
import Canon.Lemmas.Manifold.FrameVolumeFinite
import Canon.Lemmas.SeibergWitten.Cylinder.EndInvariance.ReadConjugation
import Canon.Lemmas.SeibergWitten.Cylinder.EndSolutions.Conjugate

/-!
# Transport along a conjugation

A map `g` to the unit quaternions which conjugates one direction into another has derivatives
bounded by half the one-form of the conjugation and the derivatives of the two directions: the
part of `dg` along the direction is half the one-form and the part across it is seen by the
directions.  So when two configurations near a reference in `L²_1` are conjugate by `g`, it
carries a monopole near the reference, with spinor at bounded distance from the first, to a
monopole near the reference, whose distance from the second is that of the first two pointwise.

## Main results

* `SeibergWitten.norm_frameDeriv_le_of_conjugating`: the derivative of the map.
* `SeibergWitten.Cylinder.IsConjugate.exists_transport`: configurations carried along.
* `SeibergWitten.Cylinder.IsConjugate.exists_transport_memLp`: with square integrable derivatives.
* `SeibergWitten.Cylinder.IsConjugate.exists_transport_monopole`: monopoles carried along.
-/

open scoped Manifold ContDiff Quaternion Matrix
open Set Quaternion Manifold MeasureTheory

noncomputable section

namespace SeibergWitten

private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- An imaginary quaternion is bounded by its part along a unit vector and its product with it. -/
private theorem norm_imQ_le {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (r : Fin 3 → ℝ) :
    ‖imQ r‖ ≤ |r ⬝ᵥ n| + ‖imQ (n ⨯₃ r)‖ := by
  have h : normSq (imQ r) = (r ⬝ᵥ n) ^ 2 + normSq (imQ (n ⨯₃ r)) := by
    simp only [dotProduct, Fin.sum_univ_three] at hn ⊢
    simp [Quaternion.normSq_def', imQ_re, imQ_imI, imQ_imJ, imQ_imK, cross_apply]
    linear_combination (-(r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2)) * hn
  rw [Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_eq_norm_mul_self] at h
  nlinarith [abs_nonneg (r ⬝ᵥ n), sq_abs (r ⬝ᵥ n), norm_nonneg (imQ r),
    norm_nonneg (imQ (n ⨯₃ r))]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u v : (x : M) → TangentSpace I x}

/-- **A map which conjugates one direction into another** has derivative bounded by half the
one-form and the derivatives of the two directions. -/
theorem norm_frameDeriv_le_of_conjugating
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {g : M → ℍ[ℝ]}
    (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g) (hg1 : ∀ x, normSq (g x) = 1)
    (hgc : ∀ x, imQ (direction he v x) = star (g x) * imQ (direction he u x) * g x)
    {x : M} (hn : direction he u x ⬝ᵥ direction he u x = 1) (i : Fin 3) :
    ‖frameDeriv e i g x‖ ≤ |conjugationForm he u g x i| / 2 +
      (‖imQ (frameDeriv e i (direction he u) x)‖ +
        ‖imQ (frameDeriv e i (direction he v) x)‖) / 2 := by
  set n := direction he u x
  set r := mulFrameVec e g i x
  have h1 : ‖g x‖ = 1 := norm_eq_one_of_normSq (hg1 x)
  have hv : ‖imQ (frameDeriv e i (direction he v) x)‖ =
      ‖imQ (frameDeriv e i (direction he u) x) + (2 : ℝ) • imQ (n ⨯₃ r)‖ := by
    rw [frameDeriv_direction_conj hdir hg hg1 hgc i x, imQ_conjVec, norm_mul, norm_mul,
      norm_star, h1, one_mul, mul_one, imQ_add, imQ_smul]
  have hcross := norm_sub_le (imQ (frameDeriv e i (direction he u) x) +
    (2 : ℝ) • imQ (n ⨯₃ r)) (imQ (frameDeriv e i (direction he u) x))
  rw [add_sub_cancel_left, ← hv, norm_smul, Real.norm_eq_abs, abs_two] at hcross
  have hθ : |conjugationForm he u g x i| = 2 * |r ⬝ᵥ n| := by
    rw [conjugationForm, abs_mul, abs_two]
  rw [frameDeriv_eq_imQ_mulFrameVec_mul hg hg1, norm_mul, h1, mul_one]
  linarith [norm_imQ_le hn r]

namespace Cylinder

variable {a b p : M → C₇}

/-- A pair multiplied by a unit quaternion has the same norm. -/
private theorem norm_mul_unit {q : C₇} {g : ℍ[ℝ]} (hg : normSq g = 1) :
    ‖((q.1 * g, q.2) : C₇)‖ = ‖q‖ := by
  rw [Prod.norm_mk, norm_mul, norm_eq_one_of_normSq hg, mul_one, ← Prod.norm_def]

/-- The configuration carried along is smooth. -/
private theorem contMDiff_transport (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    {g : M → ℍ[ℝ]} (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g) (hp : ContMDiff I 𝓘(ℝ, C₇) ∞ p) :
    ContMDiff I 𝓘(ℝ, C₇) ∞ fun x => ((p x).1 * g x, (p x).2 + conjugationForm he u g x) :=
  (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
    ((ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hp) hg).prodMk_space
    (((ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hp).add
      (contMDiff_conjugationForm hdir hg))

/-- **Every configuration is carried along a conjugation**, at the same distance pointwise and
with spinor of the same norm. -/
theorem IsConjugate.exists_transport (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (h : IsConjugate he (u, a) (v, b)) (hp : ContMDiff I 𝓘(ℝ, C₇) ∞ p) :
    ∃ k : M → C₇, ContMDiff I 𝓘(ℝ, C₇) ∞ k ∧ IsConjugate he (u, p) (v, k) ∧
      (∀ x, ‖k x - b x‖ = ‖p x - a x‖) ∧ ∀ x, ‖(k x).1‖ = ‖(p x).1‖ := by
  obtain ⟨g, hg, hg1, hgc, hgf⟩ := h
  dsimp only at hgc hgf
  refine ⟨fun x => ((p x).1 * g x, (p x).2 + conjugationForm he u g x),
    contMDiff_transport hdir hg hp, ⟨g, hg, hg1, hgc, fun _ => rfl⟩, fun x => ?_, fun x => ?_⟩
  · rw [hgf x, Prod.mk_sub_mk, ← sub_mul, add_sub_add_right_eq_sub, ← Prod.fst_sub,
      ← Prod.snd_sub, norm_mul_unit (hg1 x)]
  · rw [norm_mul, norm_eq_one_of_normSq (hg1 x), mul_one]

omit [IsManifold I ∞ M] in
/-- The derivative of a configuration carried along, less the derivative of the second. -/
private theorem norm_frameDeriv_transport_sub_le {g : M → ℍ[ℝ]}
    (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g) (hg1 : ∀ x, normSq (g x) = 1) {k : M → C₇}
    (ha : ContMDiff I 𝓘(ℝ, C₇) ∞ a) (hb : ContMDiff I 𝓘(ℝ, C₇) ∞ b)
    (hp : ContMDiff I 𝓘(ℝ, C₇) ∞ p) (hk : ContMDiff I 𝓘(ℝ, C₇) ∞ k)
    (he' : ∀ y, k y - b y = (((p y).1 - (a y).1) * g y, (p y).2 - (a y).2)) (i : Fin 3) (x : M) :
    ‖frameDeriv e i k x - frameDeriv e i b x‖ ≤
      ‖frameDeriv e i p x - frameDeriv e i a x‖ +
        ‖(p x).1 - (a x).1‖ * ‖frameDeriv e i g x‖ := by
  have hd : ∀ {q q' : M → C₇}, ContMDiff I 𝓘(ℝ, C₇) ∞ q → ContMDiff I 𝓘(ℝ, C₇) ∞ q' →
      frameDeriv e i (fun y => q y - q' y) x = frameDeriv e i q x - frameDeriv e i q' x :=
    fun hq hq' => congrArg (fun L : TangentSpace I x →L[ℝ] C₇ => L (e i x))
      ((hq.mdifferentiableAt (by simp)).hasMFDerivAt.sub
        (hq'.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  have hpa : ContMDiff I 𝓘(ℝ, C₇) ∞ fun y => p y - a y := hp.sub ha
  have h1 : (frameDeriv e i k x - frameDeriv e i b x).1 =
      (p x - a x).1 * frameDeriv e i g x + (frameDeriv e i p x - frameDeriv e i a x).1 * g x := by
    rw [← hd hk hb, ← hd hp ha]
    refine (frameDeriv_clm_apply e i (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ))
      ((hk.sub hb).mdifferentiableAt (by simp))).symm.trans ?_
    show frameDeriv e i (fun y => (k y - b y).1) x = _
    simp only [he']
    refine (frameDeriv_fun_mul e i (p := fun y => (p y - a y).1)
      (((ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hpa).mdifferentiableAt
        (by simp)) (hg.mdifferentiableAt (by simp))).trans ?_
    congr 2
    exact frameDeriv_clm_apply e i (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ))
      (hpa.mdifferentiableAt (by simp))
  have h2 : (frameDeriv e i k x - frameDeriv e i b x).2 =
      (frameDeriv e i p x - frameDeriv e i a x).2 := by
    rw [← hd hk hb, ← hd hp ha]
    refine (frameDeriv_clm_apply e i (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))
      ((hk.sub hb).mdifferentiableAt (by simp))).symm.trans ?_
    show frameDeriv e i (fun y => (k y - b y).2) x = _
    simp only [he']
    exact frameDeriv_clm_apply e i (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))
      (hpa.mdifferentiableAt (by simp))
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · rw [h1, add_comm]
    refine (norm_add_le _ _).trans (add_le_add ?_ (norm_mul_le _ _))
    rw [norm_mul, norm_eq_one_of_normSq (hg1 x), mul_one]
    exact norm_fst_le _
  · rw [h2]
    exact (norm_snd_le _).trans (le_add_of_nonneg_right (by positivity))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {R : M → C₇}

omit [BoundarylessManifold I M] in
/-- **Carried along a conjugation**, a configuration keeps square integrable derivatives of its
difference, when the one-forms of the conjugate configurations differ by a square integrable one,
the spinors stay at bounded distance and the directions have bounded derivatives. -/
theorem IsConjugate.exists_transport_memLp
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x ⬝ᵥ direction he u x = 1) {D : ℝ}
    (hDu : ∀ x i, ‖imQ (frameDeriv e i (direction he u) x)‖ ≤ D)
    (hDv : ∀ x i, ‖imQ (frameDeriv e i (direction he v) x)‖ ≤ D)
    (h : IsConjugate he (u, a) (v, b)) (ha : ContMDiff I 𝓘(ℝ, C₇) ∞ a)
    (hb : ContMDiff I 𝓘(ℝ, C₇) ∞ b) (hθ : MemLp (fun x => (b x).2 - (a x).2) 2 (frameVolume e))
    (hp : ContMDiff I 𝓘(ℝ, C₇) ∞ p) (hpa : MemLp (fun x => p x - a x) 2 (frameVolume e))
    (hdpa : ∀ i, MemLp (fun x => frameDeriv e i p x - frameDeriv e i a x) 2 (frameVolume e))
    {K : ℝ} (hK : ∀ x, ‖(p x).1 - (a x).1‖ ≤ K) :
    ∃ k : M → C₇, ContMDiff I 𝓘(ℝ, C₇) ∞ k ∧ IsConjugate he (u, p) (v, k) ∧
      (∀ x, ‖k x - b x‖ = ‖p x - a x‖) ∧ (∀ x, ‖(k x).1‖ = ‖(p x).1‖) ∧
      ∀ i, MemLp (fun x => frameDeriv e i k x - frameDeriv e i b x) 2 (frameVolume e) := by
  obtain ⟨g, hg, hg1, hgc, hgf⟩ := h
  dsimp only at hgc hgf
  set k₀ : M → C₇ := fun x => ((p x).1 * g x, (p x).2 + conjugationForm he u g x)
  have hk₀ : ContMDiff I 𝓘(ℝ, C₇) ∞ k₀ := contMDiff_transport hdir hg hp
  have hsub : ∀ y, k₀ y - b y = (((p y).1 - (a y).1) * g y, (p y).2 - (a y).2) := fun y => by
    rw [hgf y, Prod.mk_sub_mk, sub_mul, add_sub_add_right_eq_sub]
  refine ⟨k₀, hk₀, ⟨g, hg, hg1, hgc, fun _ => rfl⟩, fun y => by
      rw [hsub y, ← Prod.fst_sub, ← Prod.snd_sub, norm_mul_unit (hg1 y)],
    fun x => by rw [norm_mul, norm_eq_one_of_normSq (hg1 x), mul_one], fun i => ?_⟩
  have hdc : ∀ {q : M → C₇}, ContMDiff I 𝓘(ℝ, C₇) ∞ q →
      Continuous fun x => frameDeriv e i q x := fun hq =>
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hq).continuous
  refine (((hdpa i).norm.add (hθ.norm.const_mul (K / 2))).add (hpa.norm.const_mul D)).mono'
    ((hdc hk₀).sub (hdc hb)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  refine (norm_frameDeriv_transport_sub_le hg hg1 ha hb hp hk₀ hsub i x).trans ?_
  simp only [Pi.add_apply]
  have hg' := norm_frameDeriv_le_of_conjugating hdir hg hg1 hgc (hn x) i
  have hθx : |conjugationForm he u g x i| ≤ ‖(b x).2 - (a x).2‖ := by
    rw [← Real.norm_eq_abs, hgf x, add_sub_cancel_left]
    exact norm_le_pi_norm _ i
  have hD : 0 ≤ D := (norm_nonneg _).trans (hDu x i)
  set q := ‖(p x).1 - (a x).1‖
  set t := |conjugationForm he u g x i|
  have h0 : 0 ≤ q := norm_nonneg _
  have hq : q ≤ ‖p x - a x‖ := norm_fst_le (p x - a x)
  calc _ ≤ ‖frameDeriv e i p x - frameDeriv e i a x‖ + q * (t / 2 + D) := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (hg'.trans ?_) h0)
        linarith [hDu x i, hDv x i]
    _ ≤ _ := by
        linarith [mul_le_mul (hK x) hθx (abs_nonneg _) (h0.trans (hK x)),
          mul_le_mul_of_nonneg_right hq hD]

/-- **A monopole is carried along a conjugation of configurations near the reference** to a
monopole near the reference, when the spinors stay at bounded distance and the directions have
bounded derivatives. -/
theorem IsConjugate.exists_transport_monopole
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x ⬝ᵥ direction he u x = 1) {D : ℝ}
    (hDu : ∀ x i, ‖imQ (frameDeriv e i (direction he u) x)‖ ≤ D)
    (hDv : ∀ x i, ‖imQ (frameDeriv e i (direction he v) x)‖ ≤ D)
    (h : IsConjugate he (u, a) (v, b)) (ha : ContMDiff I 𝓘(ℝ, C₇) ∞ a)
    (ha2 : MemLp (fun x => a x - R x) 2 (frameVolume e))
    (hda : ∀ i, MemLp (fun x => frameDeriv e i a x - frameDeriv e i R x) 2 (frameVolume e))
    (hb : ContMDiff I 𝓘(ℝ, C₇) ∞ b) (hb2 : MemLp (fun x => b x - R x) 2 (frameVolume e))
    (hdb : ∀ i, MemLp (fun x => frameDeriv e i b x - frameDeriv e i R x) 2 (frameVolume e))
    (hp : IsEndMonopole he u η R p) {K : ℝ} (hK : ∀ x, ‖(p x).1 - (a x).1‖ ≤ K) :
    ∃ k : M → C₇, IsEndMonopole he v η R k ∧ IsConjugate he (u, p) (v, k) ∧
      (∀ x, ‖k x - b x‖ = ‖p x - a x‖) ∧ ∀ x, ‖(k x).1‖ = ‖(p x).1‖ := by
  have hpa : MemLp (fun x => p x - a x) 2 (frameVolume e) :=
    (hp.memLp_sub.sub ha2).ae_eq (ae_of_all _ fun x => sub_sub_sub_cancel_right _ _ _)
  obtain ⟨k, hk, hc, hkb, hk1, hdk⟩ := h.exists_transport_memLp hdir hn hDu hDv ha hb
    (((ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)).comp_memLp' (hb2.sub ha2)).ae_eq
      (ae_of_all _ fun x => by simp))
    hp.contMDiff hpa
    (fun i => ((hp.memLp_frameDeriv_sub i).sub (hda i)).ae_eq
      (ae_of_all _ fun x => sub_sub_sub_cancel_right _ _ _)) hK
  refine ⟨k, ⟨hk, fun x => norm_eq_zero.1 ?_, ?_, fun i => ?_⟩, hc, hkb, hk1⟩
  · rw [hc.norm_seibergWittenAt hdir hn hp.contMDiff η x, hp.equation x, norm_zero]
  · have h1 : MemLp (fun x => k x - b x) 2 (frameVolume e) :=
      hpa.norm.mono' (hk.continuous.sub hb.continuous).aestronglyMeasurable
        (ae_of_all _ fun x => (hkb x).le)
    exact (h1.add hb2).ae_eq (ae_of_all _ fun x => sub_add_sub_cancel _ _ _)
  · exact ((hdk i).add (hdb i)).ae_eq (ae_of_all _ fun x => sub_add_sub_cancel _ _ _)

end Cylinder

end SeibergWitten

end
