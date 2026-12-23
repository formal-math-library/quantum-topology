import Canon.Other.Proofs.Lemmas.Manifold.IdealFlip.TriangleBoundary

/-!
# The triangle as a polygon and as a cone over its rim

For `N ≥ 3` the rim of the standard triangle is run through once in the time `N`, the first and the
last unit of time on the two sides at the origin and the rest on the side opposite, so that the
triangle is a polygon with `N` corners. A map of the cone over a rim loop that respects its
identifications descends to the triangle.

## Main definitions

* `Canon.polygonRim`: the loop.
* `Canon.rimCone`: the point at height `r` over a point of the rim, seen from an interior point.

## Main results

* `Canon.exists_cone_descend`: a map of the cone descends.
* `Canon.exists_rim_relabel`: a map of the triangle, its rim run through by another loop.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon

/-- The rim of the standard triangle, run through once in the time `N`. -/
def polygonRim (N : ℝ) (t : ℝ) : EuclideanPlane :=
  if t ≤ 1 then t • EuclideanSpace.single 0 1
  else if t ≤ N - 1 then
    (1 - (t - 1) / (N - 2)) • EuclideanSpace.single 0 1 +
      ((t - 1) / (N - 2)) • EuclideanSpace.single 1 1
  else (N - t) • EuclideanSpace.single 1 1

variable {N t : ℝ}

lemma polygonRim_of_le_one (ht : t ≤ 1) : polygonRim N t = t • EuclideanSpace.single 0 1 :=
    if_pos ht

lemma polygonRim_of_mem_middle (ht : t ∈ Icc 1 (N - 1)) :
    polygonRim N t = (1 - (t - 1) / (N - 2)) • EuclideanSpace.single 0 1 +
      ((t - 1) / (N - 2)) • EuclideanSpace.single 1 1 := by
  rcases ht.1.eq_or_lt with rfl | h
  · rw [polygonRim_of_le_one le_rfl]
    simp
  · rw [polygonRim, if_neg h.not_ge, if_pos ht.2]

lemma polygonRim_of_le (hN : 2 < N) (ht : N - 1 ≤ t) :
    polygonRim N t = (N - t) • EuclideanSpace.single 1 1 := by
  rcases ht.eq_or_lt with rfl | h
  · rw [polygonRim_of_mem_middle ⟨by linarith, le_rfl⟩]
    have : (N - 1 - 1) / (N - 2) = 1 := by rw [div_eq_one_iff_eq (by linarith)]; ring
    simp [this]
  · rw [polygonRim, if_neg (by linarith), if_neg (by linarith)]

lemma polygonRim_zero : polygonRim N 0 = 0 := by simp [polygonRim_of_le_one zero_le_one]

lemma polygonRim_self (hN : 2 < N) : polygonRim N N = 0 := by simp [polygonRim_of_le hN
    (show N - 1 ≤ N by linarith)]

lemma continuousOn_polygonRim (hN : 2 < N) : ContinuousOn (polygonRim N) (Icc 0 N) := by
  have h₁ : ContinuousOn (polygonRim N) (Icc 0 1) :=
    (show Continuous fun t : ℝ => t • (EuclideanSpace.single 0 1 : EuclideanPlane) by
      fun_prop).continuousOn.congr fun t ht => polygonRim_of_le_one ht.2
  have h₂ : ContinuousOn (polygonRim N) (Icc 1 (N - 1)) :=
    (show Continuous fun t : ℝ => (1 - (t - 1) / (N - 2)) • EuclideanSpace.single 0 1 +
      ((t - 1) / (N - 2)) • (EuclideanSpace.single 1 1 : EuclideanPlane) by
      fun_prop).continuousOn.congr fun t ht => polygonRim_of_mem_middle ht
  have h₃ : ContinuousOn (polygonRim N) (Icc (N - 1) N) :=
    (show Continuous fun t : ℝ => (N - t) • (EuclideanSpace.single 1 1 : EuclideanPlane) by
      fun_prop).continuousOn.congr fun t ht => polygonRim_of_le hN ht.1
  have h := (h₁.union_of_isClosed h₂ isClosed_Icc isClosed_Icc)
  rw [Icc_union_Icc_eq_Icc zero_le_one (by linarith)] at h
  have h' := h.union_of_isClosed h₃ isClosed_Icc isClosed_Icc
  rwa [Icc_union_Icc_eq_Icc (by linarith) (by linarith)] at h'

lemma polygonRim_mem (hN : 2 < N) (ht : t ∈ Icc 0 N) :
    polygonRim N t ∈ stdTriangle \ stdTriangleInterior := by
  obtain ⟨h0, hN'⟩ := ht
  rcases le_total t 1 with h | h
  · rw [polygonRim_of_le_one h]
    refine ⟨⟨?_, ?_, ?_⟩, fun hi => ?_⟩
    · simpa
    · simp
    · simpa
    · simpa using hi.2.1
  rcases le_total t (N - 1) with h' | h'
  · rw [polygonRim_of_mem_middle ⟨h, h'⟩]
    have hu : (t - 1) / (N - 2) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    refine ⟨⟨?_, ?_, ?_⟩, fun hi => ?_⟩
    · simpa using hu.2
    · simpa using hu.1
    · simp
    · simpa using hi.2.2
  · rw [polygonRim_of_le hN h']
    refine ⟨⟨?_, ?_, ?_⟩, fun hi => ?_⟩
    · simp
    · simp; linarith
    · simp; linarith
    · simpa using hi.1

lemma injOn_polygonRim (hN : 2 < N) : InjOn (polygonRim N) (Ico 0 N) := by
  rintro s ⟨hs0, hsN⟩ t ⟨ht0, htN⟩ h
  have key : ∀ s, 0 ≤ s → s < N →
      (s ≤ 1 ∧ polygonRim N s 0 = s ∧ polygonRim N s 1 = 0) ∨
      (1 < s ∧ s ≤ N - 1 ∧ polygonRim N s 0 + polygonRim N s 1 = 1 ∧
        polygonRim N s 1 = (s - 1) / (N - 2) ∧ 0 < polygonRim N s 1) ∨
      (N - 1 < s ∧ polygonRim N s 0 = 0 ∧ polygonRim N s 1 = N - s ∧ 0 < N - s ∧ N - s < 1) := by
    intro s h0 hs
    rcases le_or_gt s 1 with h1 | h1
    · exact .inl ⟨h1, by simp [polygonRim_of_le_one h1], by simp [polygonRim_of_le_one h1]⟩
    rcases le_or_gt s (N - 1) with h2 | h2
    · refine .inr (.inl ⟨h1, h2, ?_, ?_, ?_⟩) <;> simp [polygonRim_of_mem_middle ⟨h1.le, h2⟩]
      exact div_pos (by linarith) (by linarith)
    · exact .inr (.inr ⟨h2, by simp [polygonRim_of_le hN h2.le], by simp [polygonRim_of_le hN h2.le],
        by linarith, by linarith⟩)
  rcases key s hs0 hsN with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4, a5⟩ <;>
    rcases key t ht0 htN with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3, b4, b5⟩ | ⟨b1, b2, b3, b4, b5⟩ <;>
    simp only [h] at * <;>
    first
      | linarith
      | (have := div_left_inj' (show N - 2 ≠ 0 by linarith) |>.1 (a4.symm.trans b4); linarith)

lemma image_polygonRim (hN : 2 < N) :
    polygonRim N '' Icc 0 N = stdTriangle \ stdTriangleInterior := by
  refine subset_antisymm (image_subset_iff.2 fun t ht => polygonRim_mem hN ht) ?_
  rintro z ⟨⟨h0, h1, h2⟩, hi⟩
  by_cases hz1 : z 1 = 0
  · refine ⟨z 0, ⟨h0, by linarith⟩, ?_⟩
    rw [polygonRim_of_le_one (by linarith)]
    ext i; fin_cases i <;> simp [hz1]
  by_cases hz0 : z 0 = 0
  · refine ⟨N - z 1, ⟨by linarith, by linarith⟩, ?_⟩
    rw [polygonRim_of_le hN (by linarith)]
    ext i; fin_cases i <;> simp [hz0]
  have hs : z 0 + z 1 = 1 := le_antisymm h2 (not_lt.1 fun h =>
    hi ⟨lt_of_le_of_ne h0 (Ne.symm hz0), lt_of_le_of_ne h1 (Ne.symm hz1), h⟩)
  refine ⟨1 + z 1 * (N - 2), ⟨by nlinarith, by nlinarith⟩, ?_⟩
  rw [polygonRim_of_mem_middle ⟨by nlinarith, by nlinarith⟩]
  ext i; fin_cases i <;> simp [mul_div_assoc, div_self (show N - 2 ≠ 0 by linarith)]
  linarith

/-- The interior point from which the cone is seen. -/
def rimCentre : EuclideanPlane :=
  (1 / 4 : ℝ) • EuclideanSpace.single 0 1 + (1 / 4 : ℝ) • EuclideanSpace.single 1 1

lemma rimCentre_mem : rimCentre ∈ stdTriangleInterior := by
  norm_num [rimCentre, stdTriangleInterior]

/-- The point at height `r` on the segment from the centre to `p`. -/
def rimCone (r : ℝ) (p : EuclideanPlane) : EuclideanPlane := rimCentre + r • (p - rimCentre)

lemma rimCone_zero (p : EuclideanPlane) : rimCone 0 p = rimCentre := by simp [rimCone]

lemma rimCone_one (p : EuclideanPlane) : rimCone 1 p = p := by simp [rimCone]

lemma rimCone_mem {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {p : EuclideanPlane} (hp : p ∈ stdTriangle) :
    rimCone r p ∈ stdTriangle :=
  convex_stdTriangle.add_smul_sub_mem (stdTriangleInterior_subset rimCentre_mem) hp hr

lemma rimCone_mem_interior {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) {p : EuclideanPlane}
    (hp : p ∈ stdTriangle) : rimCone r p ∈ stdTriangleInterior := by
  rw [← interior_stdTriangle]
  have h := convex_stdTriangle.combo_interior_self_mem_interior
    (interior_stdTriangle.symm ▸ rimCentre_mem : rimCentre ∈ interior stdTriangle) hp
    (sub_pos.2 hr.2) hr.1 (by ring)
  convert h using 1
  simp only [rimCone, smul_sub, sub_smul, one_smul]
  abel

lemma eq_of_rimCone_eq {r r' : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hr' : r' ∈ Icc (0 : ℝ) 1)
    {p p' : EuclideanPlane} (hp : p ∈ stdTriangle \ stdTriangleInterior)
    (hp' : p' ∈ stdTriangle \ stdTriangleInterior) (h : rimCone r p = rimCone r' p') :
    r = r' ∧ (r = 0 ∨ p = p') := by
  wlog hle : r' ≤ r generalizing r r' p p'
  · obtain ⟨e, h'⟩ := this hr' hr hp' hp h.symm (not_le.1 hle).le
    exact ⟨e.symm, h'.imp (fun h0 => e.symm.trans h0) Eq.symm⟩
  rcases hr.1.eq_or_lt with rfl | hpos
  · exact ⟨le_antisymm hr'.1 hle, .inl rfl⟩
  have hp_eq : p = rimCone (r' / r) p' := by
    have h' : r • (p - rimCentre) = r' • (p' - rimCentre) := add_left_cancel h
    rw [rimCone, div_eq_inv_mul, mul_smul, ← h', inv_smul_smul₀ hpos.ne', add_sub_cancel]
  rcases hle.eq_or_lt with rfl | hlt
  · rw [div_self hpos.ne', rimCone_one] at hp_eq
    exact ⟨rfl, .inr hp_eq⟩
  · exact absurd (hp_eq ▸ rimCone_mem_interior
      ⟨div_nonneg hr'.1 hr.1, (div_lt_one hpos).2 hlt⟩ hp'.1) hp.2

lemma exists_rimCone_eq {z : EuclideanPlane} (hz : z ∈ stdTriangle) :
    ∃ r ∈ Icc (0 : ℝ) 1, ∃ p ∈ stdTriangle \ stdTriangleInterior, rimCone r p = z := by
  rcases eq_or_ne z rimCentre with rfl | hne
  · exact ⟨0, by simp, stdTriangleVertex 0, stdTriangleVertex_mem_boundary 0, rimCone_zero _⟩
  -- follow the ray from the centre up to the rim
  let h : ℝ → ℝ := fun s => min ((rimCone s z) 0) (min ((rimCone s z) 1)
    (1 - (rimCone s z) 0 - (rimCone s z) 1))
  have hc : Continuous h := by simp only [h, rimCone]; fun_prop
  have h1 : 0 ≤ h 1 := by
    simp only [h, rimCone_one]
    exact le_min hz.1 (le_min hz.2.1 (by linarith [hz.2.2]))
  obtain ⟨S, hS, hneg⟩ : ∃ S, 1 ≤ S ∧ h S < 0 := by
    set a := z 0 - 1 / 4
    set b := z 1 - 1 / 4
    have hab : a < 0 ∨ b < 0 ∨ 0 < a + b := by
      by_contra hc
      push Not at hc
      refine hne ?_
      ext i; fin_cases i <;> simp [rimCentre, a, b] at hc ⊢ <;> linarith
    have hcoord : ∀ s, (rimCone s z) 0 = 1 / 4 + s * a ∧ (rimCone s z) 1 = 1 / 4 + s * b := fun s =>
      ⟨by simp [rimCone, rimCentre, a], by simp [rimCone, rimCentre, b]⟩
    rcases hab with ha | hb | hp
    · refine ⟨max 1 (1 / -a), le_max_left _ _, (min_le_left _ _).trans_lt ?_⟩
      have h2 := mul_le_mul_of_nonneg_right (le_max_right 1 (1 / -a)) (neg_nonneg.2 ha.le)
      rw [div_mul_cancel₀ 1 (neg_ne_zero.2 ha.ne)] at h2
      rw [(hcoord _).1]
      linarith
    · refine ⟨max 1 (1 / -b), le_max_left _ _,
        ((min_le_right _ _).trans (min_le_left _ _)).trans_lt ?_⟩
      have h2 := mul_le_mul_of_nonneg_right (le_max_right 1 (1 / -b)) (neg_nonneg.2 hb.le)
      rw [div_mul_cancel₀ 1 (neg_ne_zero.2 hb.ne)] at h2
      rw [(hcoord _).2]
      linarith
    · refine ⟨max 1 (1 / (a + b)), le_max_left _ _,
        ((min_le_right _ _).trans (min_le_right _ _)).trans_lt ?_⟩
      have h2 := mul_le_mul_of_nonneg_right (le_max_right 1 (1 / (a + b))) hp.le
      rw [div_mul_cancel₀ 1 hp.ne'] at h2
      rw [(hcoord _).1, (hcoord _).2]
      linarith
  obtain ⟨s, ⟨hs1, -⟩, hs⟩ :=
    intermediate_value_Icc' hS hc.continuousOn ⟨hneg.le, h1⟩
  refine ⟨s⁻¹, ⟨by positivity, inv_le_one_of_one_le₀ hs1⟩, rimCone s z,
    ⟨⟨?_, ?_, ?_⟩, fun hi => ?_⟩,
    ?_⟩
  · exact hs.symm.le.trans (min_le_left _ _)
  · exact hs.symm.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  · linarith [hs.symm.le.trans ((min_le_right ((rimCone s z) 0) _).trans (min_le_right _ _))]
  · have h' : 0 < h s := lt_min hi.1 (lt_min hi.2.1 (by linarith [hi.2.2]))
    rw [hs] at h'
    exact lt_irrefl _ h'
  · simp [rimCone, smul_smul, inv_mul_cancel₀ (show s ≠ 0 by linarith)]

/-- A loop that runs once round the rim of the standard triangle in the time `L`. -/
structure IsRimLoop (L : ℝ) (β : ℝ → EuclideanPlane) : Prop where
  pos : 0 < L
  continuousOn : ContinuousOn β (Icc 0 L)
  injOn : InjOn β (Ico 0 L)
  closed : β L = β 0
  image : β '' Icc 0 L = stdTriangle \ stdTriangleInterior

lemma isRimLoop_polygonRim (hN : 2 < N) : IsRimLoop N (polygonRim N) :=
  ⟨by linarith, continuousOn_polygonRim hN, injOn_polygonRim hN, by rw [polygonRim_self hN,
    polygonRim_zero],
    image_polygonRim hN⟩

/-- A map of the cone over a rim loop that is constant at the top and takes one value at the two
ends of each level descends to the triangle. -/
theorem exists_cone_descend {X : Type*} [TopologicalSpace X] {L : ℝ} {β : ℝ → EuclideanPlane}
    (hβ : IsRimLoop L β) {F : ℝ → ℝ → X}
    (hF : ContinuousOn (fun q : ℝ × ℝ => F q.1 q.2) (Icc 0 1 ×ˢ Icc 0 L)) {x₀ : X}
    (h0 : ∀ t ∈ Icc 0 L, F 0 t = x₀) (hL : ∀ r ∈ Icc (0 : ℝ) 1, F r L = F r 0) :
    ∃ G : EuclideanPlane → X, ContinuousOn G stdTriangle ∧
      (∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 L, G (rimCone r (β t)) = F r t) ∧
      ((∀ r ∈ Ico (0 : ℝ) 1, ∀ r' ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico 0 L, ∀ t' ∈ Ico 0 L,
        F r t = F r' t' → r = r' ∧ (r = 0 ∨ t = t')) → InjOn G stdTriangleInterior) ∧
      G '' stdTriangleInterior = (fun q : ℝ × ℝ => F q.1 q.2) '' (Ico 0 1 ×ˢ Ico 0 L) := by
  set D : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 L
  set C : ℝ × ℝ → EuclideanPlane := fun q => rimCone q.1 (β q.2)
  have hβm : ∀ t ∈ Icc 0 L, β t ∈ stdTriangle \ stdTriangleInterior := fun t ht =>
    hβ.image.subset (mem_image_of_mem β ht)
  -- a point of the rim is met at a time before the end
  have hrep : ∀ p ∈ stdTriangle \ stdTriangleInterior, ∃ t ∈ Ico 0 L, β t = p := fun p hp => by
    obtain ⟨t, ht, rfl⟩ := hβ.image.superset hp
    rcases ht.2.eq_or_lt with rfl | h
    · exact ⟨0, ⟨le_rfl, hβ.pos⟩, hβ.closed.symm⟩
    · exact ⟨t, ⟨ht.1, h⟩, rfl⟩
  have hnorm : ∀ t ∈ Icc 0 L, ∃ t' ∈ Ico 0 L, β t' = β t ∧
      ∀ r ∈ Icc (0 : ℝ) 1, F r t' = F r t := fun t ht => by
    rcases ht.2.eq_or_lt with rfl | h
    · exact ⟨0, ⟨le_rfl, hβ.pos⟩, hβ.closed.symm, fun r hr => (hL r hr).symm⟩
    · exact ⟨t, ⟨ht.1, h⟩, rfl, fun r _ => rfl⟩
  have hfib : ∀ q ∈ D, ∀ q' ∈ D, C q = C q' → F q.1 q.2 = F q'.1 q'.2 := by
    rintro ⟨r, t⟩ ⟨hr, ht⟩ ⟨r', t'⟩ ⟨hr', ht'⟩ h
    obtain ⟨rfl, h' | h'⟩ := eq_of_rimCone_eq hr hr' (hβm t ht) (hβm t' ht') h
    · simp only at h' ⊢
      rw [h', h0 t ht, h0 t' ht']
    · obtain ⟨s, hs, hβs, hFs⟩ := hnorm t ht
      obtain ⟨s', hs', hβs', hFs'⟩ := hnorm t' ht'
      have : s = s' := hβ.injOn hs hs' (by rw [hβs, hβs']; exact h')
      simp only at hr hr' ⊢
      rw [← hFs r hr, ← hFs' r hr, this]
  have hsur : ∀ z ∈ stdTriangle, ∃ q ∈ D, q.2 < L ∧ C q = z := fun z hz => by
    obtain ⟨r, hr, p, hp, rfl⟩ := exists_rimCone_eq hz
    obtain ⟨t, ht, rfl⟩ := hrep p hp
    exact ⟨(r, t), ⟨hr, Ico_subset_Icc_self ht⟩, ht.2, rfl⟩
  classical
  set G : EuclideanPlane → X := fun z =>
    F (Function.invFunOn C D z).1 (Function.invFunOn C D z).2
  have hG : ∀ q ∈ D, G (C q) = F q.1 q.2 := fun q hq =>
    hfib _ (Function.invFunOn_mem ⟨q, hq, rfl⟩) q hq (Function.invFunOn_eq ⟨q, hq, rfl⟩)
  have hDc : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have hCc : ContinuousOn C D :=
    continuousOn_const.add (continuousOn_fst.smul ((hβ.continuousOn.comp continuousOn_snd
      fun q hq => hq.2).sub continuousOn_const))
  refine ⟨G, continuousOn_iff_isClosed.2 fun K hK => ?_, fun r hr t ht => hG (r, t) ⟨hr, ht⟩,
    fun hF' z hz w hw h => ?_, ?_⟩
  · obtain ⟨u, hu, hue⟩ := continuousOn_iff_isClosed.1 hF K hK
    refine ⟨C '' (D ∩ u), ((hDc.inter_right hu).image_of_continuousOn
      (hCc.mono inter_subset_left)).isClosed, ?_⟩
    ext z
    constructor
    · rintro ⟨hzK, hz⟩
      obtain ⟨q, hq, -, rfl⟩ := hsur z hz
      rw [mem_preimage, hG q hq] at hzK
      exact ⟨⟨q, ⟨hq, (hue.subset ⟨hzK, hq⟩).1⟩, rfl⟩, hz⟩
    · rintro ⟨⟨q, ⟨hq, hqu⟩, rfl⟩, hz⟩
      refine ⟨?_, hz⟩
      rw [mem_preimage, hG q hq]
      exact (hue.superset ⟨hqu, hq⟩).1
  · obtain ⟨⟨r, t⟩, ⟨hr, ht⟩, htL, rfl⟩ := hsur z (stdTriangleInterior_subset hz)
    obtain ⟨⟨r', t'⟩, ⟨hr', ht'⟩, htL', rfl⟩ := hsur w (stdTriangleInterior_subset hw)
    rw [hG (r, t) ⟨hr, ht⟩, hG (r', t') ⟨hr', ht'⟩] at h
    have hlt : ∀ r t, r ∈ Icc (0 : ℝ) 1 → t ∈ Icc 0 L →
        C (r, t) ∈ stdTriangleInterior → r ∈ Ico (0 : ℝ) 1 := fun r t hr ht h =>
      ⟨hr.1, hr.2.lt_of_ne fun e => (hβm t ht).2 (by
        have : C (r, t) = β t := by simp [C, e, rimCone_one]
        rwa [← this])⟩
    obtain ⟨rfl, h' | rfl⟩ := hF' r (hlt r t hr ht hz) r' (hlt r' t' hr' ht' hw) t ⟨ht.1, htL⟩ t'
      ⟨ht'.1, htL'⟩ h
    · simp only [C, h', rimCone_zero]
    · rfl
  · refine subset_antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨⟨r, t⟩, ⟨hr, ht⟩, htL, rfl⟩ := hsur z (stdTriangleInterior_subset hz)
      refine ⟨(r, t), ⟨⟨hr.1, hr.2.lt_of_ne fun e => (hβm t ht).2 ?_⟩, ht.1, htL⟩,
        (hG _ ⟨hr, ht⟩).symm⟩
      have : C (r, t) = β t := by
        change r = 1 at e
        simp [C, e, rimCone_one]
      rwa [← this]
    · rintro _ ⟨⟨r, t⟩, ⟨hr, ht⟩, rfl⟩
      exact ⟨C (r, t), rimCone_mem_interior hr (hβm t (Ico_subset_Icc_self ht)).1,
        hG (r, t) ⟨Ico_subset_Icc_self hr, Ico_subset_Icc_self ht⟩⟩

namespace IsRimLoop

variable {L : ℝ} {β : ℝ → EuclideanPlane}

lemma mem (hβ : IsRimLoop L β) (ht : t ∈ Icc 0 L) : β t ∈ stdTriangle \ stdTriangleInterior :=
  hβ.image.subset (mem_image_of_mem β ht)

lemma exists_eq (hβ : IsRimLoop L β) {p : EuclideanPlane}
    (hp : p ∈ stdTriangle \ stdTriangleInterior) : ∃ t ∈ Ico 0 L, β t = p := by
  obtain ⟨t, ht, rfl⟩ := hβ.image.superset hp
  rcases ht.2.eq_or_lt with rfl | h
  exacts [⟨0, ⟨le_rfl, hβ.pos⟩, hβ.closed.symm⟩, ⟨t, ⟨ht.1, h⟩, rfl⟩]

/-- A rim loop in another parameter. -/
lemma comp (hβ : IsRimLoop L β) {L' : ℝ} (hL' : 0 < L') {μ : ℝ → ℝ}
    (hμ : ContinuousOn μ (Icc 0 L')) (hm : StrictMonoOn μ (Icc 0 L')) (h0 : μ 0 = 0)
    (h1 : μ L' = L) : IsRimLoop L' (β ∘ μ) := by
  have hmem : MapsTo μ (Icc 0 L') (Icc 0 L) := fun t ht =>
    ⟨h0 ▸ hm.monotoneOn (left_mem_Icc.2 hL'.le) ht ht.1,
      h1 ▸ hm.monotoneOn ht (right_mem_Icc.2 hL'.le) ht.2⟩
  refine ⟨hL', hβ.continuousOn.comp hμ hmem, fun s hs t ht h => ?_, ?_, ?_⟩
  · have hI : ∀ u ∈ Ico 0 L', μ u ∈ Ico 0 L := fun u hu => ⟨(hmem (Ico_subset_Icc_self hu)).1,
      h1 ▸ hm (Ico_subset_Icc_self hu) (right_mem_Icc.2 hL'.le) hu.2⟩
    exact hm.injOn (Ico_subset_Icc_self hs) (Ico_subset_Icc_self ht)
      (hβ.injOn (hI s hs) (hI t ht) h)
  · simp [h0, h1, hβ.closed]
  · refine (image_comp β μ _).trans (Eq.trans ?_ hβ.image)
    refine congrArg (β '' ·) (subset_antisymm (image_subset_iff.2 hmem) ?_)
    have h := intermediate_value_Icc hL'.le hμ
    rwa [h0, h1] at h

/-- A rim loop started later. -/
lemma shift (hβ : IsRimLoop L β) {s : ℝ} (hs : s ∈ Icc 0 L) :
    IsRimLoop L fun t => if t ≤ L - s then β (t + s) else β (t + s - L) := by
  set γ : ℝ → EuclideanPlane := fun t => if t ≤ L - s then β (t + s) else β (t + s - L)
  have h₁ : ∀ t ≤ L - s, γ t = β (t + s) := fun t ht => if_pos ht
  have h₂ : ∀ t, L - s ≤ t → γ t = β (t + s - L) := fun t ht => by
    rcases ht.eq_or_lt with rfl | h
    · rw [h₁ _ le_rfl, sub_add_cancel, sub_self, hβ.closed]
    · exact if_neg h.not_ge
  have hc₁ : ContinuousOn γ (Icc 0 (L - s)) :=
    (hβ.continuousOn.comp (by fun_prop)
      fun t ht => ⟨by linarith [ht.1, hs.1], by linarith [ht.2]⟩).congr fun t ht => h₁ t ht.2
  have hc₂ : ContinuousOn γ (Icc (L - s) L) :=
    (hβ.continuousOn.comp (by fun_prop)
      fun t ht => ⟨by linarith [ht.1], by linarith [ht.2, hs.2]⟩).congr fun t ht => h₂ t ht.1
  have hc := hc₁.union_of_isClosed hc₂ isClosed_Icc isClosed_Icc
  rw [Icc_union_Icc_eq_Icc (by linarith [hs.2]) (by linarith [hs.1])] at hc
  refine ⟨hβ.pos, hc, fun a ha b hb h => ?_, ?_, ?_⟩
  · have key : ∀ u ∈ Ico 0 L, ∃ w ∈ Ico 0 L, γ u = β w ∧ (w = u + s ∨ w = u + s - L) :=
      fun u hu => by
        rcases lt_or_ge u (L - s) with hlt | hge
        · exact ⟨u + s, ⟨by linarith [hu.1, hs.1], by linarith⟩, h₁ u hlt.le, .inl rfl⟩
        · exact ⟨u + s - L, ⟨by linarith, by linarith [hu.2, hs.2]⟩, h₂ u hge, .inr rfl⟩
    obtain ⟨w, hw, ew, hwa⟩ := key a ha
    obtain ⟨w', hw', ew', hwb⟩ := key b hb
    have e := hβ.injOn hw hw' (ew.symm.trans (h.trans ew'))
    rcases hwa with hwa | hwa <;> rcases hwb with hwb | hwb <;>
      linarith [ha.1, ha.2, hb.1, hb.2]
  · show γ L = γ 0
    rw [h₂ L (by linarith [hs.1]), h₁ 0 (by linarith [hs.2]), add_sub_cancel_left, zero_add]
  · refine subset_antisymm ?_ fun p hp => ?_
    · rintro _ ⟨t, ht, rfl⟩
      rcases le_total t (L - s) with h | h
      · rw [h₁ t h]; exact hβ.mem ⟨by linarith [ht.1, hs.1], by linarith⟩
      · rw [h₂ t h]; exact hβ.mem ⟨by linarith, by linarith [ht.2, hs.2]⟩
    · obtain ⟨w, hw, rfl⟩ := hβ.exists_eq hp
      rcases le_or_gt s w with h | h
      · exact ⟨w - s, ⟨by linarith, by linarith [hw.2, hs.1]⟩,
          (h₁ _ (by linarith [hw.2])).trans (by rw [sub_add_cancel])⟩
      · exact ⟨w - s + L, ⟨by linarith [hw.1, hs.2], by linarith⟩,
          (h₂ _ (by linarith [hw.1])).trans (congrArg β (by ring))⟩

end IsRimLoop

/-- A map of the triangle gives one that takes along a rim loop the values of the first along
another and has the same values inside. -/
theorem exists_rim_relabel {X : Type*} [TopologicalSpace X] {G : EuclideanPlane → X}
    (hG : ContinuousOn G stdTriangle) {L : ℝ} {β β' : ℝ → EuclideanPlane} (hβ : IsRimLoop L β)
    (hβ' : IsRimLoop L β') :
    ∃ H : EuclideanPlane → X, ContinuousOn H stdTriangle ∧
      (∀ t ∈ Icc 0 L, H (β t) = G (β' t)) ∧
      (InjOn G stdTriangleInterior → InjOn H stdTriangleInterior) ∧
      H '' stdTriangleInterior = G '' stdTriangleInterior := by
  have hm : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 L, rimCone q.1 (β' q.2) ∈ stdTriangle := fun q hq =>
    rimCone_mem hq.1 (hβ'.mem hq.2).1
  obtain ⟨H, hHc, hHe, hHi, hHim⟩ := exists_cone_descend hβ (F := fun r t => G (rimCone r (β' t)))
    (hG.comp (continuousOn_const.add (continuousOn_fst.smul ((hβ'.continuousOn.comp continuousOn_snd
      fun q hq => hq.2).sub continuousOn_const))) hm)
    (x₀ := G rimCentre) (fun t _ => by rw [rimCone_zero]) (fun r _ => by rw [hβ'.closed])
  refine ⟨H, hHc, fun t ht => ?_, fun hi => hHi ?_, hHim.trans (subset_antisymm ?_ ?_)⟩
  · simpa [rimCone_one] using hHe 1 (right_mem_Icc.2 zero_le_one) t ht
  · intro r hr r' hr' t ht t' ht' h
    obtain ⟨e, e'⟩ := eq_of_rimCone_eq (Ico_subset_Icc_self hr) (Ico_subset_Icc_self hr')
      (hβ'.mem (Ico_subset_Icc_self ht)) (hβ'.mem (Ico_subset_Icc_self ht'))
      (hi (rimCone_mem_interior hr (hβ'.mem (Ico_subset_Icc_self ht)).1)
        (rimCone_mem_interior hr' (hβ'.mem (Ico_subset_Icc_self ht')).1) h)
    exact ⟨e, e'.imp id fun h => hβ'.injOn ht ht' h⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact mem_image_of_mem G (rimCone_mem_interior hq.1 (hβ'.mem (Ico_subset_Icc_self hq.2)).1)
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨r, hr, p, hp, rfl⟩ := exists_rimCone_eq (stdTriangleInterior_subset hz)
    obtain ⟨t, ht, rfl⟩ := hβ'.exists_eq hp
    exact ⟨(r, t), ⟨⟨hr.1, hr.2.lt_of_ne fun e => hp.2 (by rwa [e, rimCone_one] at hz)⟩, ht⟩, rfl⟩

end Canon

end
