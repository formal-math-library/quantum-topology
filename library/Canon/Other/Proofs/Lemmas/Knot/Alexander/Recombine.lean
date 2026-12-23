import Canon.Other.Proofs.Lemmas.Knot.Alexander.Push

/-!
# Two roundable halves of a surface cut along a circle

Let a surface meet a box about the origin in the vertical unit cylinder, and let both halves,
each closed off by a standard cap inside the box, be roundable. Then so is the surface: one of the
two halves has the other outside it, and is pushed across the ball it bounds onto a cap.

## Main results

* `Canon.Alexander.isRoundable_union`
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.Alexander

/-- The reflection in the horizontal plane. -/
def flipSnd : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) :=
  ((ContinuousLinearEquiv.refl ℝ ℂ).prodCongr (ContinuousLinearEquiv.neg ℝ)).toDiffeomorph

/-- The reflection in coordinates. -/
@[simp] lemma flipSnd_apply (p : ℂ × ℝ) : flipSnd p = (p.1, -p.2) := rfl

/-- The reflection turns cylinders over. -/
lemma image_flipSnd_cylinder (I : Set ℝ) : flipSnd '' cylinder I = cylinder (Neg.neg ⁻¹' I) := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨hq.1, by simpa using hq.2⟩
  · intro hp
    exact ⟨(p.1, -p.2), ⟨hp.1, hp.2⟩, by simp⟩

/-- The reflection exchanges the two caps. -/
lemma image_flipSnd_capAbove (b : ℝ) : flipSnd '' capAbove b = capBelow (-b) := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨neg_le_neg hq.1, by rw [flipSnd_apply, hq.2]; congr 1; ring⟩
  · intro hp
    refine ⟨(p.1, -p.2), ⟨by linarith [hp.1], ?_⟩, by simp⟩
    show ‖p.1‖ ^ 2 = _
    rw [hp.2]; congr 1; ring

/-- The reflection exchanges the two caps. -/
lemma image_flipSnd_capBelow (a : ℝ) : flipSnd '' capBelow a = capAbove (-a) := by
  have h := image_flipSnd_capAbove (-a)
  rw [neg_neg] at h
  rw [← h, ← image_comp]
  simp [Function.comp_def]

variable {κ : ℝ} {P Q : Set (ℂ × ℝ)}

/-- A point of the box is on the capped lower half only on its cylinder or on the cap. -/
lemma not_mem_lower (hQ : Q ∩ cutBox κ = cylinder (Icc (-5) (-2))) {p : ℂ × ℝ}
    (hp : p ∈ cutBox κ) (hc : ‖p.1‖ = 1 → -2 < p.2)
    (hcap : -2 ≤ p.2 → ‖p.1‖ ^ 2 ≠ capProfile (p.2 + 2)) : p ∉ Q ∪ capAbove (-2) := by
  rintro (h | h)
  · have h' : p ∈ cylinder (Icc (-5) (-2)) := hQ ▸ ⟨h, hp⟩
    exact not_le.2 (hc h'.1) h'.2.2
  · exact hcap h.1 (by simpa [sub_neg_eq_add] using h.2)

/-- A segment which misses the sphere's image keeps to one side. -/
lemma mem_exterior_iff_of_segment {F : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {S : Set (ℂ × ℝ)}
    (hF : F '' roundSphere = S) {p q : ℂ × ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • p + s • q ∉ S) :
    p ∈ F '' roundExterior ↔ q ∈ F '' roundExterior := by
  have hd : Disjoint (segment ℝ p q) (F '' roundSphere) := by
    rw [hF, segment_eq_image]
    refine disjoint_left.2 ?_
    rintro _ ⟨s, hs, rfl⟩
    exact h s hs
  have hne : ∀ {r}, r ∈ F '' roundBall → r ∉ F '' roundExterior := by
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
    exact lt_asymm (ha : sqNorm a < 1) (F.injective hba ▸ hb : 1 < sqNorm a)
  rcases subset_inside_or_outside (convex_segment p q).isPreconnected hd with h' | h'
  · simp [hne (h' (left_mem_segment ℝ p q)), hne (h' (right_mem_segment ℝ p q))]
  · simp [h' (left_mem_segment ℝ p q), h' (right_mem_segment ℝ p q)]

/-- Membership in the trivial box. -/
lemma mem_iff_of_inter_cutBox {R : Set (ℂ × ℝ)} {I : Set ℝ} (hR : R ∩ cutBox κ = cylinder I)
    (p : ℂ × ℝ) (hp : p ∈ cutBox κ) :
    (Homeomorph.refl (ℂ × ℝ)).toOpenPartialHomeomorph p ∈ R ↔ p ∈ cylinder I :=
  ⟨fun h => hR ▸ ⟨h, hp⟩, fun h => ((Set.ext_iff.1 hR p).2 h).1⟩

/-- A point of the exterior is outside the closed ball. -/
lemma not_mem_image_le {F : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {p : ℂ × ℝ} (h : p ∈ F '' roundExterior) :
    p ∉ F '' {u | sqNorm u ≤ 1} := by
  rintro ⟨a, ha, rfl⟩
  exact not_lt.2 (show sqNorm a ≤ 1 from ha) (F.injective.mem_set_image.1 h)

/-- A sphere bounding the capped lower half is parametrised so that near the upper hemisphere it
is the puck. -/
theorem exists_puck_germ (hκ : 0 < κ) (hQbox : Q ∩ cutBox κ = cylinder (Icc (-5) (-2)))
    {F₀ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hF₀ : F₀ '' roundSphere = Q ∪ capAbove (-2))
    (h0 : (0 : ℂ × ℝ) ∈ F₀ '' roundExterior) {G : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}
    (hG2 : ∀ p, (G p).2 = -5 / 2 + 3 / 2 * p.2)
    (hG : ∀ p, ∃ c : ℝ, 0 < c ∧
      ‖(G p).1‖ ^ 2 - capProfile (-3 - (G p).2) * capProfile ((G p).2 + 2) = c * (sqNorm p - 1)) :
    ∃ (F : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (N : Set (ℂ × ℝ)), F '' roundSphere = Q ∪ capAbove (-2) ∧
      F '' roundExterior = F₀ '' roundExterior ∧ IsOpen N ∧
      roundSphere ∩ {u | 0 ≤ u.2} ⊆ N ∧ ∀ u ∈ N, F u = G u := by
  let F' := F₀.toHomeomorph.toOpenPartialHomeomorph
  obtain ⟨θ, N, hθ, -, hN, hAN, hNG⟩ := exists_turn_eq_puck
    (κ := (Homeomorph.refl (ℂ × ℝ)).toOpenPartialHomeomorph) (F₀ := F') (I := 𝓘(ℝ, ℂ × ℝ)) hκ
    (subset_univ _) contMDiff_id.contMDiffOn contMDiff_id.contMDiffOn rfl
    F₀.contMDiff.contMDiffOn F₀.symm.contMDiff.contMDiffOn (mem_iff_of_inter_cutBox hQbox)
    (hF₀.trans (congrArg (Q ∪ ·) (image_id _).symm)) (not_mem_image_le h0) hG2 hG
  have hF : (θ.trans F₀) '' roundSphere = Q ∪ capAbove (-2) := by
    rw [Diffeomorph.coe_trans, image_comp, hθ, hF₀]
  exact ⟨θ.trans F₀, N, hF, image_exterior_eq (hF.trans hF₀.symm), hN, hAN,
    fun u hu => (hNG u hu).2⟩

/-- The push across the ball of the lower half when the origin is outside it. -/
theorem isRoundable_union_of_exterior (hκ : 0 < κ) (hP : IsCompact P)
    (hPbox : P ∩ cutBox κ = cylinder (Icc 2 5)) (hQbox : Q ∩ cutBox κ = cylinder (Icc (-5) (-2)))
    (hPQ : Disjoint P Q) (h1 : IsRoundable (P ∪ capBelow 2))
    {F₀ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hF₀ : F₀ '' roundSphere = Q ∪ capAbove (-2))
    (h0 : (0 : ℂ × ℝ) ∈ F₀ '' roundExterior) :
    IsRoundable (P ∪ cylinder (Icc (-2) 2) ∪ Q) := by
  have hc : IsPreconnected (P ∪ capBelow 2) := h1.isConnected.isPreconnected
  obtain ⟨Ψ, -, hΨ⟩ := exists_diffeomorph_pushAcross
    (κ := (Homeomorph.refl (ℂ × ℝ)).toOpenPartialHomeomorph)
    (F₀ := F₀.toHomeomorph.toOpenPartialHomeomorph) (I := 𝓘(ℝ, ℂ × ℝ)) hκ (subset_univ _)
    contMDiff_id.contMDiffOn contMDiff_id.contMDiffOn rfl F₀.contMDiff.contMDiffOn
    F₀.symm.contMDiff.contMDiffOn isOpen_univ (subset_univ _) (subset_univ _) hP
    (mem_iff_of_inter_cutBox hPbox) (mem_iff_of_inter_cutBox hQbox) hPQ
    (by simpa using hc) (hF₀.trans (congrArg (Q ∪ ·) (image_id _).symm)) (not_mem_image_le h0)
  refine IsRoundable.of_image Ψ ?_
  simp only [Homeomorph.toOpenPartialHomeomorph_apply, Homeomorph.refl_apply, image_id] at hΨ
  rwa [hΨ]

/-- A surface meeting the box in the cylinder is roundable when both its halves closed off by caps
are. -/
theorem isRoundable_union (hκ : 0 < κ) (hP : IsCompact P) (hQ : IsCompact Q) (hPQ : Disjoint P Q)
    (hPbox : P ∩ cutBox κ = cylinder (Icc 2 5)) (hQbox : Q ∩ cutBox κ = cylinder (Icc (-5) (-2)))
    (h1 : IsRoundable (P ∪ capBelow 2)) (h2 : IsRoundable (Q ∪ capAbove (-2))) :
    IsRoundable (P ∪ cylinder (Icc (-2) 2) ∪ Q) := by
  obtain ⟨F₁, hF₁⟩ := id h1
  obtain ⟨F₂, hF₂⟩ := id h2
  have hbox : ∀ {y : ℂ × ℝ}, y ∈ cutBox κ ↔ (y.1, -y.2) ∈ cutBox κ := fun {y} => by
    simp only [cutBox, mem_prod, mem_Icc]
    constructor <;> rintro ⟨h, h', h''⟩ <;> exact ⟨h, by linarith, by linarith⟩
  have hflipbox : ∀ R : Set (ℂ × ℝ), flipSnd '' R ∩ cutBox κ = flipSnd '' (R ∩ cutBox κ) := by
    intro R
    ext y
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hb⟩
      exact ⟨w, ⟨hw, hbox.2 hb⟩, rfl⟩
    · rintro ⟨w, ⟨hw, hb⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, hbox.1 hb⟩
  by_cases h0 : (0 : ℂ × ℝ) ∈ F₂ '' roundExterior
  · exact isRoundable_union_of_exterior hκ hP hPbox hQbox hPQ h1 hF₂ h0
  refine IsRoundable.of_image flipSnd ?_
  rw [image_union, image_union, image_flipSnd_cylinder,
    show Neg.neg ⁻¹' Icc (-2 : ℝ) 2 = Icc (-2) 2 by ext z; simp [and_comm, neg_le],
    union_comm (flipSnd '' P) (cylinder _), union_comm, ← union_assoc]
  have hF : (F₁.trans flipSnd) '' roundSphere = flipSnd '' P ∪ capAbove (-2) := by
    rw [Diffeomorph.coe_trans, image_comp, hF₁, image_union, image_flipSnd_capBelow]
  refine isRoundable_union_of_exterior (F₀ := F₁.trans flipSnd) hκ (hQ.image flipSnd.continuous)
    ?_ ?_ ((disjoint_image_iff flipSnd.injective).2 hPQ.symm) ?_ hF ?_
  · rw [hflipbox, hQbox, image_flipSnd_cylinder]
    congr 1; ext z; simp
  · rw [hflipbox, hPbox, image_flipSnd_cylinder]
    congr 1; ext z; simp [and_comm, neg_le, le_neg]
  · have h := h2.image flipSnd
    rwa [image_union, image_flipSnd_capAbove, neg_neg] at h
  -- the origin cannot be inside both
  have h0' : (0 : ℂ × ℝ) ∈ F₁ '' roundExterior := by
    by_contra h1'
    have hd : ∀ y ∈ P ∪ capBelow 2, y ∉ Q ∪ capAbove (-2) := by
      rintro y (hy | hy) (hy' | hy')
      · exact disjoint_left.1 hPQ hy hy'
      · obtain ⟨hz, hn⟩ := mem_capAbove_bounds hy'
        have h := (show y ∈ P ∩ cutBox κ from ⟨hy, mem_closedBall_zero_iff.2 (by linarith),
          by linarith [hz.1], by linarith [hz.2]⟩)
        rw [hPbox] at h
        linarith [h.2.1, hz.2]
      · obtain ⟨hz, hn⟩ := mem_capBelow_bounds hy
        have h := (show y ∈ Q ∩ cutBox κ from ⟨hy', mem_closedBall_zero_iff.2 (by linarith),
          by linarith [hz.1], by linarith [hz.2]⟩)
        rw [hQbox] at h
        linarith [h.2.2, hz.1]
      · linarith [(mem_capAbove_bounds hy').1.2, (mem_capBelow_bounds hy).1.1]
    have key : ∀ {F : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {S : Set (ℂ × ℝ)}, F '' roundSphere = S →
        (0 : ℂ × ℝ) ∉ F '' roundExterior → ∀ {a : ℝ},
        (∀ s ∈ Ico (0 : ℝ) 1, ((0 : ℂ), s * a) ∉ S) → ((0 : ℂ), a) ∉ S →
        ((0 : ℂ), a) ∈ F '' roundBall := by
      intro F S hS hn a ha ha1
      have hd' : Disjoint (segment ℝ (0 : ℂ × ℝ) ((0 : ℂ), a)) (F '' roundSphere) := by
        rw [hS, segment_eq_image]
        refine disjoint_left.2 ?_
        rintro _ ⟨s, hs, rfl⟩
        have e : (1 - s) • (0 : ℂ × ℝ) + s • ((0 : ℂ), a) = (0, s * a) := by
          refine Prod.ext ?_ ?_ <;> simp
        simp only [e]
        rcases hs.2.lt_or_eq with h | rfl
        · exact ha s ⟨hs.1, h⟩
        · simpa using ha1
      exact ((subset_inside_or_outside (convex_segment _ _).isPreconnected hd').resolve_right
        fun h => hn (h (left_mem_segment ℝ _ _))) (right_mem_segment ℝ _ _)
    have hax : ∀ s ∈ Icc (-2 : ℝ) 2, ((0 : ℂ), s) ∈ cutBox κ := fun s hs =>
      ⟨mem_closedBall_zero_iff.2 (by simp; linarith), by linarith [hs.1], by linarith [hs.2]⟩
    have hout : ∀ (R : Set (ℂ × ℝ)) (I : Set ℝ), R ∩ cutBox κ = cylinder I →
        ∀ s ∈ Icc (-2 : ℝ) 2, ((0 : ℂ), s) ∉ R := fun R I hR s hs hm => by
      have h : ((0 : ℂ), s) ∈ cylinder I := hR ▸ ⟨hm, hax s hs⟩
      simpa using h.1
    have hQax : ∀ s ∈ Icc (0 : ℝ) 1, ((0 : ℂ), s) ∉ Q ∪ capAbove (-2) := fun s hs => by
      rintro (h | h)
      · exact hout Q _ hQbox s ⟨by linarith [hs.1], by linarith [hs.2]⟩ h
      · linarith [(mem_capAbove_bounds h).1.2, hs.1]
    have hPax : ∀ s ∈ Icc (-1 : ℝ) 0, ((0 : ℂ), s) ∉ P ∪ capBelow 2 := fun s hs => by
      rintro (h | h)
      · exact hout P _ hPbox s ⟨by linarith [hs.1], by linarith [hs.2]⟩ h
      · linarith [(mem_capBelow_bounds h).1.1, hs.2]
    have e1 : ((0 : ℂ), (1 : ℝ)) ∈ F₂ '' roundBall :=
      key hF₂ h0 (fun s hs => by simpa using hQax s ⟨hs.1, hs.2.le⟩)
        (hQax 1 ⟨zero_le_one, le_rfl⟩)
    have e2 : ((0 : ℂ), (-1 : ℝ)) ∈ F₁ '' roundBall :=
      key hF₁ h1' (fun s hs => hPax _ ⟨by linarith [hs.2], by linarith [hs.1]⟩)
        (hPax (-1) ⟨le_rfl, by norm_num⟩)
    have hne : ∀ {F : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {y}, y ∈ F '' roundBall →
        y ∉ F '' roundExterior := by
      rintro F _ ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
      exact lt_asymm (ha : sqNorm a < 1) (F.injective hba ▸ hb : 1 < sqNorm a)
    have s1 : F₁ '' roundSphere ⊆ F₂ '' roundBall := by
      rw [hF₁]
      exact (subset_inside_or_outside h1.isConnected.isPreconnected
        (hF₂ ▸ disjoint_left.2 hd)).resolve_right
          fun h => hne e1 (h (Or.inr axis_one_mem_capBelow))
    have hm : ((0 : ℂ), (-1 : ℝ)) ∈ Q ∪ capAbove (-2) := Or.inr ⟨by norm_num, by
      rw [capProfile_eq_mul]; norm_num⟩
    obtain ⟨a, ha, hae⟩ := inside_subset_of_subset s1 e2
    obtain ⟨b, hb, hbe⟩ := (hF₂ ▸ hm : ((0 : ℂ), (-1 : ℝ)) ∈ F₂ '' roundSphere)
    exact (ha : sqNorm a < 1).ne (F₂.injective (hbe.trans hae.symm) ▸ hb)
  obtain ⟨u, hu, hue⟩ := h0'
  exact ⟨u, hu, by simp [hue]⟩

end Canon.Alexander

end
