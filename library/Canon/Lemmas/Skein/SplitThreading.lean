/-
The Kauffman bracket of framed links on two sides of a plane.
-/
import Canon.Lemmas.Manifold.DiscTheoremLarge
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Skein.CableBands
import Canon.Lemmas.Skein.ChebyshevFrobenius.ThreadSpectators
import Canon.Lemmas.Skein.ChebyshevFrobenius.TrivialComponent
import Canon.Lemmas.Skein.ComplexPlaneBracket
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.Threading

/-!
# Threads on two sides of a plane

## Main results

* `Skein.exists_embedding_halfSpace`: a compact subset of an open half-space is fixed by an
  embedding of the space into this half-space.
* `Skein.bracket_threadFamily_append`: the bracket of threads on two sides of a plane is the
  product of the two brackets.
-/

open Set Function Metric Polynomial
open scoped Manifold ContDiff

noncomputable section

namespace Skein

/-- A compact subset of an open half-space is fixed by an orientation-preserving embedding of the
space into this half-space. -/
theorem exists_embedding_halfSpace {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : IsCompact S)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) {c : ℝ} (h : ∀ x ∈ S, c < inner ℝ u x) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), ContMDiff (𝓡 3) (𝓡 3) ∞ φ ∧
      Injective φ ∧
      (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) φ ∧
      (∀ x, c < inner ℝ u (φ x)) ∧ ∀ x ∈ S, φ x = x := by
  have hu0 : 0 < ‖u‖ := norm_pos_iff.2 hu
  obtain ⟨R, hR0, hRc, hR⟩ : ∃ R : ℝ, 0 < R ∧ c < R * ‖u‖ ^ 2 ∧
      ∀ x ∈ S, ‖x‖ ^ 2 < 2 * R * (inner ℝ u x - c) := by
    obtain ⟨C, hC⟩ := (hS.image_of_continuousOn (f := fun x => ‖x‖ ^ 2 / (inner ℝ u x - c))
      (((continuous_norm.pow 2).continuousOn).div
        ((continuous_const.inner continuous_id).sub continuous_const).continuousOn
        fun x hx => (sub_pos.2 (h x hx)).ne')).bddAbove
    have hm : 0 < max (max C 1) (c / ‖u‖ ^ 2 + 1) :=
      lt_max_of_lt_left (lt_max_of_lt_right one_pos)
    refine ⟨_, hm, ?_, fun x hx => ?_⟩
    · rw [← div_lt_iff₀ (by positivity)]
      exact (lt_add_one _).trans_le (le_max_right _ _)
    have h1 := hC (mem_image_of_mem _ hx)
    have h2 := sub_pos.2 (h x hx)
    rw [div_le_iff₀ h2] at h1
    nlinarith [mul_le_mul_of_nonneg_right ((le_max_left C 1).trans (le_max_left _
      (c / ‖u‖ ^ 2 + 1))) h2.le, mul_pos hm h2]
  set b := (R * ‖u‖ ^ 2 - c) / ‖u‖ with hb
  have hb0 : 0 < b := div_pos (sub_pos.2 hRc) hu0
  have hbu : ‖u‖ * b = R * ‖u‖ ^ 2 - c := mul_div_cancel₀ _ hu0.ne'
  have hball : S ⊆ ball (R • u) b := fun x hx => by
    rw [mem_ball, dist_eq_norm]
    refine lt_of_pow_lt_pow_left₀ 2 hb0.le (lt_of_mul_lt_mul_left ?_ (sq_nonneg ‖u‖))
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hR0.le,
      real_inner_comm, ← mul_pow, hbu]
    nlinarith [mul_lt_mul_of_pos_left (hR x hx) (pow_pos hu0 2), sq_nonneg c]
  obtain ⟨r, ⟨hr, hrb⟩, hSr⟩ := exists_pos_lt_subset_ball hb0 hS.isClosed hball
  obtain ⟨φ, hφ, hφi, hφo, hφb, hφr⟩ := Manifold.exists_isLocalDiffeomorph_smul (n := 3) hr hrb
  have hA : ∀ c : EuclideanSpace ℝ (Fin 3), ContMDiff (𝓡 3) (𝓡 3) ∞ fun x => c + x := fun c =>
    (contDiff_const.add contDiff_id).contMDiff
  have hM : ContMDiff (𝓡 3) (𝓡 3) ∞ fun x : EuclideanSpace ℝ (Fin 3) => r⁻¹ • x :=
    (contDiff_const_smul _).contMDiff
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨(fun x => R • u + x) ∘ φ ∘ (fun x => r⁻¹ • x) ∘ fun x => -(R • u) + x,
    (hA _).comp (hφ.contMDiff.comp (hM.comp (hA _))),
    (add_right_injective _).comp (hφi.comp ((smul_right_injective _ (inv_ne_zero hr.ne')).comp
      (add_right_injective _))), ?_, fun x => ?_, fun x hx => ?_⟩
  · exact (Manifold.Orientation.euclidean_preserves_add_left _).comp
      (hφo.comp ((preserves_smul_euclidean (inv_pos.2 hr)).comp
        (Manifold.Orientation.euclidean_preserves_add_left _) (hM.mdifferentiable h0)
        ((hA _).mdifferentiable h0)) (hφ.contMDiff.mdifferentiable h0)
        ((hM.comp (hA _)).mdifferentiable h0)) ((hA _).mdifferentiable h0)
      ((hφ.contMDiff.comp (hM.comp (hA _))).mdifferentiable h0)
  · set v := φ (r⁻¹ • (-(R • u) + x)) with hv
    have h1 : ‖v‖ < b := mem_ball_zero_iff.1 (hφb _)
    have h2 := (abs_le.1 (abs_real_inner_le_norm u v)).1
    show c < inner ℝ u (R • u + v)
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    nlinarith
  · have h1 : ‖x - R • u‖ < r := by simpa [dist_eq_norm] using hSr hx
    have h2 : r⁻¹ • (x - R • u) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
      exact (inv_mul_le_one₀ hr).2 h1.le
    show R • u + φ (r⁻¹ • (-(R • u) + x)) = x
    rw [neg_add_eq_sub, hφr _ h2, smul_inv_smul₀ hr.ne', add_sub_cancel]

variable {R : Type*} [CommRing R]

/-- **The bracket of threads on two sides of a plane** is the product of the brackets of the
threads on either side. -/
theorem bracket_threadFamily_append (A : Rˣ) {n m : ℕ}
    {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {c : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : IsBandFamily (𝓡 3) b) (hc : IsBandFamily (𝓡 3) c) {u : EuclideanSpace ℝ (Fin 3)}
    (hu : u ≠ 0) {a : ℝ} (hbu : ∀ x ∈ bandSet b, inner ℝ u x < a)
    (hcu : ∀ x ∈ bandSet c, a < inner ℝ u x) (P : Fin n → R[X]) (Q : Fin m → R[X]) :
    SkeinModule.bracket A (threadFamily (Manifold.Orientation.euclidean 3) A (Fin.append P Q)
        (Fin.append b c)) =
      SkeinModule.bracket A (threadFamily (Manifold.Orientation.euclidean 3) A P b) *
        SkeinModule.bracket A (threadFamily (Manifold.Orientation.euclidean 3) A Q c) := by
  have hbc : Disjoint (bandSet b) (bandSet c) :=
    Set.disjoint_left.2 fun x hx hx' => lt_asymm (hbu x hx) (hcu x hx')
  obtain ⟨φ, hφ, hφi, hφo, hφu, hφb⟩ := exists_embedding_halfSpace
    (FramedLink.isCompact_coe (⟨bandSet b, n, b, hb, rfl⟩ : FramedLink (𝓡 3) _)) (neg_ne_zero.2 hu)
    (c := -a) fun x hx => by rw [inner_neg_left]; exact neg_lt_neg (hbu x hx)
  obtain ⟨ψ, hψ, hψi, hψo, hψu, hψc⟩ := exists_embedding_halfSpace
    (FramedLink.isCompact_coe (⟨bandSet c, m, c, hc, rfl⟩ : FramedLink (𝓡 3) _)) hu hcu
  have hd : Disjoint (range φ) (range ψ) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    have h1 := hφu x
    have h2 := hψu y
    rw [inner_neg_left] at h1
    rw [hy] at h2
    linarith
  obtain ⟨B, hB⟩ := SkeinModule.exists_bilinear_union (R := R) (A := A) hφ hφi hφo hψ hψi hψo hd
  have h1 : threadFamily (Manifold.Orientation.euclidean 3) A (Fin.append P Q) (Fin.append b c) =
      B (threadFamily (Manifold.Orientation.euclidean 3) A P b)
        (threadFamily (Manifold.Orientation.euclidean 3) A Q c) := by
    have h3 : ∀ k, SkeinModule.mk (Manifold.Orientation.euclidean 3) R A
        (cable (𝓡 3) (Fin.append b c) k) =
        B (SkeinModule.mk _ R A (cable (𝓡 3) b fun i => k (Fin.castAdd m i)))
          (SkeinModule.mk _ R A (cable (𝓡 3) c fun j => k (Fin.natAdd n j))) := fun k => by
      refine (hB _ _ _ ?_).symm
      rw [((EqOn.image_eq fun x hx => hφb x (coe_cable_subset b _ hx)).trans (image_id _)),
        ((EqOn.image_eq fun x hx => hψc x (coe_cable_subset c _ hx)).trans (image_id _)),
        coe_cable_eq_bandSet_cableBands (hb.append hc hbc), coe_cable_eq_bandSet_cableBands hb,
        coe_cable_eq_bandSet_cableBands hc, bandSet_cableBands_append]
    rw [thread_eq_threadSum, funext h3, threadSum_append P Q fun k₁ k₂ =>
      B (SkeinModule.mk _ R A (cable (𝓡 3) b k₁)) (SkeinModule.mk _ R A (cable (𝓡 3) c k₂))]
    exact (congrArg (threadSum P) (funext fun k₁ => (map_threadSum (B _) Q _).symm)).trans
      (map_threadSum (B.flip (threadFamily _ A Q c)) P _).symm
  have h2 : B (SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅)
      (SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅) =
      SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅ := hB _ _ _ (by simp)
  rw [h1, ComplexPlane.eq_bracket_smul_mk_empty A (threadFamily _ A P b),
    ComplexPlane.eq_bracket_smul_mk_empty A (threadFamily _ A Q c)]
  simp [h2, FramedLink.bracket_empty, mul_comm]

end Skein
