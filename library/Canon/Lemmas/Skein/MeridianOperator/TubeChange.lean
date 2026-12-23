/-
The meridian bands of two tubes of a knot of the 3-sphere give the same class in the skein
module of the complement.
-/
import Canon.Lemmas.Knot.TubeAmbient
import Canon.Lemmas.Knot.TubeShrink
import Canon.Lemmas.Skein.BallExistence
import Canon.Lemmas.Skein.MeridianOperator.BandPath
import Canon.Lemmas.Skein.MeridianOperator.CoreFamilySmall

/-!
# Meridian bands of two tubes

Let `A` and `B` be tubes of a knot `K` of the 3-sphere and `L` a framed link of the complement of
`K` outside the closed tube of `B`.  The union of `L` with the band around a meridian circle of
`B` of radius `1`, of any half-width `0 < δ < π`, and the union of `L` with the band of
half-width `1` around a meridian circle of `A` of a small radius have the same class in the
skein module of the complement (`Skein.exists_pos_mk_union_band_eq`).

The band of `B` is first made of half-width `1` and pushed towards the knot by the radial
shrinking of `B` which reads `A ∘ G` for an embedding `G` of the solid torus; then it is moved
along the two core families of `Knot.Tube.exists_isCoreFamily_change`, which join `G` to a
twist, possibly reflected, of the solid torus; the twist and the reflection preserve the annuli
`[-1, 1] × S¹(ρ)`.  For a small radius all these bands stay off `L`.
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A convex combination of two positive numbers is positive. -/
theorem convexComb_pos {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    0 < (1 - s) * a + s * b := by
  rcases h0.eq_or_lt with h | h
  · rw [← h]
    simpa using ha
  · have h2 := mul_nonneg (sub_nonneg.2 h1) ha.le
    have h3 := mul_pos h hb
    linarith

/-- The radial shrinking does not increase norms. -/
theorem norm_radialShrink_le {s : ℝ} (hs : 0 ≤ s) (w : ℂ) : ‖Knot.radialShrink s w‖ ≤ ‖w‖ := by
  have h1 : (1 : ℝ) ≤ √(1 + s * Complex.normSq w) := by
    rw [Real.one_le_sqrt]
    have := mul_nonneg hs (Complex.normSq_nonneg w)
    linarith
  rw [Knot.radialShrink, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
  exact mul_le_of_le_one_left (norm_nonneg w) (inv_le_one_of_one_le₀ h1)

/-- A twist of the solid torus, possibly reflected in the discs, preserves the annuli
`J × S¹(ρ)`. -/
theorem image_twist_prod_sphere {Γ : ℝ × ℂ → ℝ × ℂ} {k : ℤ} {ε : Bool}
    (hΓ : ∀ p : ℝ × ℂ, Γ p = (p.1, Complex.exp (k * p.1 * Complex.I) *
      (if ε then p.2 else (starRingEnd ℂ) p.2)))
    (J : Set ℝ) (ρ : ℝ) : Γ '' (J ×ˢ sphere (0 : ℂ) ρ) = J ×ˢ sphere (0 : ℂ) ρ := by
  have hn : ∀ t : ℝ, ‖Complex.exp (k * t * Complex.I)‖ = 1 := fun t => by
    have h : ((k : ℂ) * (t : ℂ) * Complex.I) = ((k * t : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h, Complex.norm_exp_ofReal_mul_I]
  ext ⟨t, w⟩
  constructor
  · rintro ⟨⟨s, v⟩, ⟨hs, hv⟩, h⟩
    rw [hΓ] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    simp only at h1 h2
    subst h1
    refine ⟨hs, ?_⟩
    rw [mem_sphere_zero_iff_norm] at hv ⊢
    rw [← h2, norm_mul, hn, one_mul]
    cases ε
    · simpa using hv
    · simpa using hv
  · rintro ⟨ht, hw⟩
    rw [mem_sphere_zero_iff_norm] at hw
    have hw' : ‖(Complex.exp (k * t * Complex.I))⁻¹ * w‖ = ρ := by
      rw [norm_mul, norm_inv, hn, inv_one, one_mul, hw]
    have hc : Complex.exp (k * t * Complex.I) * ((Complex.exp (k * t * Complex.I))⁻¹ * w) = w :=
      mul_inv_cancel_left₀ (Complex.exp_ne_zero _) w
    cases ε
    · refine ⟨(t, (starRingEnd ℂ) ((Complex.exp (k * t * Complex.I))⁻¹ * w)), ⟨ht, ?_⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, RCLike.norm_conj, hw']
      · rw [hΓ]
        simp only [Bool.false_eq_true, if_false, Complex.conj_conj]
        rw [hc]
    · refine ⟨(t, (Complex.exp (k * t * Complex.I))⁻¹ * w), ⟨ht, ?_⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, hw']
      · rw [hΓ]
        simp only [if_true]
        rw [hc]

/-- **Meridian bands of two tubes.**  Let `A` and `B` be tubes of a knot of the 3-sphere and `L`
a framed link of the complement outside the closed tube of `B`.  For every small radius `ρ`, the
union of `L` with the band of half-width `1` around the meridian circle of radius `ρ` of `A` and
the union of `L` with the band of half-width `δ` around the meridian circle of radius `1` of `B`
have the same class in the skein module of the complement. -/
theorem exists_pos_mk_union_band_eq (A B : Knot.Tube K)
    (o : Manifold.Orientation (𝓡 3) K.complement) (R : Type*) [CommRing R] (q : Rˣ)
    {L : FramedLink (𝓡 3) K.complement}
    (hL : Disjoint (Subtype.val '' (L : Set K.complement)) B.closedTube) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ → ∀ δ : ℝ, 0 < δ → δ < Real.pi →
      ∀ L₁ L₂ : FramedLink (𝓡 3) K.complement,
        Subtype.val '' (L₁ : Set K.complement) = Subtype.val '' (L : Set K.complement) ∪
          A 0 '' (Icc (-1 : ℝ) 1 ×ˢ sphere (0 : ℂ) ρ) →
        Subtype.val '' (L₂ : Set K.complement) = Subtype.val '' (L : Set K.complement) ∪
          B 0 '' (Icc (-δ) δ ×ˢ sphere (0 : ℂ) 1) →
        SkeinModule.mk o R q L₁ = SkeinModule.mk o R q L₂ := by
  have hπ := Real.pi_gt_three
  obtain ⟨S, G, k, ε, Γ₃, Γ₄, hS, -, hAG, -, hΓ₃, hΓ₄, h3G, h43, h4⟩ :=
    A.exists_isCoreFamily_change B 0
  -- the link is closed and off the knot
  have hC : IsClosed (Subtype.val '' (L : Set K.complement)) :=
    (L.isCompact_coe.image continuous_subtype_val).isClosed
  have hCK : Disjoint (Subtype.val '' (L : Set K.complement)) K.carrier := by
    refine disjoint_left.2 ?_
    rintro _ ⟨y, -, rfl⟩ hy
    exact y.2 hy
  obtain ⟨ρ₃, hρ₃, hsmall₃⟩ := A.exists_pos_forall_apply_isCoreFamily_notMem 0 hΓ₃ hC hCK
  obtain ⟨ρ₄, hρ₄, hsmall₄⟩ := A.exists_pos_forall_apply_isCoreFamily_notMem 0 hΓ₄ hC hCK
  refine ⟨min 1 (min ρ₃ ρ₄), lt_min one_pos (lt_min hρ₃ hρ₄), ?_⟩
  intro ρ hρ hρle δ hδ hδπ L₁ L₂ hL₁ hL₂
  have hρ1 : ρ ≤ 1 := hρle.trans (min_le_left _ _)
  have hρ3 : ρ ≤ ρ₃ := hρle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ4 : ρ ≤ ρ₄ := hρle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the bands of the two core families of `A`, of radius `ρ`, stay off the link
  have hoff₃ : ∀ u ∈ Icc (0 : ℝ) 1, Disjoint (Subtype.val '' (L : Set K.complement))
      (A 0 '' (Γ₃ u '' (Icc (-1 : ℝ) 1 ×ˢ sphere (0 : ℂ) ρ))) := by
    intro u hu
    refine disjoint_left.2 ?_
    rintro _ hx ⟨-, ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩, rfl⟩
    exact hsmall₃ u hu t w ((mem_sphere_zero_iff_norm.1 hw).le.trans hρ3) hx
  have hoff₄ : ∀ u ∈ Icc (0 : ℝ) 1, Disjoint (Subtype.val '' (L : Set K.complement))
      (A 0 '' (Γ₄ u '' (Icc (-1 : ℝ) 1 ×ˢ sphere (0 : ℂ) ρ))) := by
    intro u hu
    refine disjoint_left.2 ?_
    rintro _ hx ⟨-, ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩, rfl⟩
    exact hsmall₄ u hu t w ((mem_sphere_zero_iff_norm.1 hw).le.trans hρ4) hx
  -- the intermediate framed links
  obtain ⟨M₁, hM₁⟩ := FramedLink.exists_union_coreBand A hΓ₃ 1 one_pos (by linarith) hρ L
    (hoff₃ 1 z1)
  obtain ⟨M₂, hM₂⟩ := FramedLink.exists_union_coreBand A hΓ₃ 0 one_pos (by linarith) hρ L
    (hoff₃ 0 z0)
  -- first step: along the radial shrinking of `B`
  have hσ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hs0 : ∀ u, 0 ≤ Real.smoothTransition u := Real.smoothTransition.nonneg
  have hs1 : ∀ u, Real.smoothTransition u ≤ 1 := Real.smoothTransition.le_one
  have step₁ : SkeinModule.mk o R q L₂ = SkeinModule.mk o R q M₁ := by
    refine mk_eq_of_coreBand_path B (Knot.isCoreFamily_radialShrink hS)
      (δ := fun u => (1 - Real.smoothTransition u) * δ + Real.smoothTransition u * 1)
      (ρ := fun u => (1 - Real.smoothTransition u) * 1 + Real.smoothTransition u * ρ)
      (((contDiff_const.sub hσ).mul contDiff_const).add (hσ.mul contDiff_const))
      (((contDiff_const.sub hσ).mul contDiff_const).add (hσ.mul contDiff_const))
      (fun u _ => ⟨convexComb_pos hδ one_pos (hs0 u) (hs1 u), ?_⟩)
      (fun u => convexComb_pos one_pos hρ (hs0 u) (hs1 u)) o R q (L := L) (fun u _ => ?_) ?_ ?_
    · have h := convexComb_pos (sub_pos.2 hδπ) (show (0 : ℝ) < Real.pi - 1 by linarith)
        (hs0 u) (hs1 u)
      have e : (1 - Real.smoothTransition u) * (Real.pi - δ) +
          Real.smoothTransition u * (Real.pi - 1) = Real.pi -
            ((1 - Real.smoothTransition u) * δ + Real.smoothTransition u * 1) := by ring
      linarith
    · refine hL.mono_right ?_
      rintro _ ⟨-, ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩, rfl⟩
      refine mem_iUnion.2 ⟨0, _, ⟨mem_univ _, ?_⟩, rfl⟩
      rw [mem_closedBall_zero_iff]
      refine (norm_radialShrink_le (mul_nonneg hS (hs0 u)) w).trans ?_
      rw [mem_sphere_zero_iff_norm.1 hw]
      have := mul_le_mul_of_nonneg_left hρ1 (hs0 u)
      linarith
    · rw [hL₂]
      congr 1
      simp only [Real.smoothTransition.zero, mul_zero, Knot.radialShrink_zero_left, sub_zero,
        one_mul, zero_mul, add_zero, image_id']
    · rw [hM₁]
      congr 1
      simp only [Real.smoothTransition.one, mul_one, sub_self, zero_mul, zero_add, one_mul]
      rw [image_image, image_image]
      refine image_congr fun p _ => ?_
      rw [h3G, hAG]
  -- second step: back along the first core family of `A`
  have step₂ : SkeinModule.mk o R q M₁ = SkeinModule.mk o R q M₂ := by
    refine mk_eq_of_coreBand_path A (hΓ₃.reparam (φ := fun u => 1 - u)
      (contDiff_const.sub contDiff_id)) (δ := fun _ => 1) (ρ := fun _ => ρ) contDiff_const
      contDiff_const (fun _ _ => ⟨one_pos, by linarith⟩) (fun _ => hρ) o R q (L := L)
      (fun u hu => hoff₃ (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩) ?_ ?_
    · rw [hM₁, sub_zero]
    · rw [hM₂, sub_self]
  -- third step: along the second core family of `A`
  have step₃ : SkeinModule.mk o R q M₂ = SkeinModule.mk o R q L₁ := by
    refine mk_eq_of_coreBand_path A hΓ₄ (δ := fun _ => 1) (ρ := fun _ => ρ) contDiff_const
      contDiff_const (fun _ _ => ⟨one_pos, by linarith⟩) (fun _ => hρ) o R q (L := L) hoff₄ ?_ ?_
    · rw [hM₂]
      congr 2
      exact image_congr fun p _ => (h43 p).symm
    · rw [hL₁, image_twist_prod_sphere h4]
  rw [← step₃, ← step₂, ← step₁]

end Skein
