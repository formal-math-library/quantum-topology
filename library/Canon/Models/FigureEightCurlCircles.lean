import Canon.Models.FigureEightCurl

open Set Real Khovanov Khovanov.PlaneDiagram

namespace FigureEightCurl

/-- The projection of the figure-eight curl to the plane.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
noncomputable def curlProj (t : ℝ) : ℝ × ℝ := (curlFun t).1

/-- The projection of the curl is continuous.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma continuous_curlProj : Continuous curlProj := by
  unfold curlProj curlFun; fun_prop

/-- The projection of the curl has period `1`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma curlProj_add_int (t : ℝ) (k : ℤ) : curlProj (t + k) = curlProj t := by
  simp only [curlProj, curlFun]
  rw [show 2 * π * (t + k) = 2 * π * t + k * (2 * π) by ring, sin_add_int_mul_two_pi,
    cos_add_int_mul_two_pi]

/-- The projection of the curl has period `1`, shifted back.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma curlProj_sub_int (t : ℝ) (k : ℤ) : curlProj (t - k) = curlProj t := by
  rw [← curlProj_add_int (t - k) k, sub_add_cancel]

/-- An interval shifted by a whole number has the same picture under the curl.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma curlProj_image_Icc_sub_int (a b : ℝ) (k : ℤ) :
    curlProj '' Icc (a - k) (b - k) = curlProj '' Icc a b := by
  ext w
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t + k, ⟨by linarith [ht.1], by linarith [ht.2]⟩, curlProj_add_int t k⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t - k, ⟨by linarith [ht.1], by linarith [ht.2]⟩, curlProj_sub_int t k⟩

/-- The picture of the curl is the range of its projection.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma curl_image_eq_range : curl.image = range curlProj := by
  ext x
  simp only [PlaneDiagram.image, mem_iUnion, mem_range]
  exact ⟨fun ⟨_, t, ht⟩ => ⟨t, ht⟩, fun ⟨t, ht⟩ => ⟨(0 : Fin 1), t, ht⟩⟩

/-- Two parameters with one point of the picture differ by a whole number or both lie at the
crossing.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma curlProj_eq {s t : ℝ} (h : curlProj s = curlProj t) :
    (∃ k : ℤ, t = s + k) ∨ (sin (2 * π * s) = 0 ∧ sin (2 * π * t) = 0) := by
  by_cases he : curlFun s = curlFun t
  · exact Or.inl (curl.eq (0 : Fin 1) (0 : Fin 1) s t he).2
  · obtain ⟨h1, h2, -, -⟩ := curl_double h he
    exact Or.inr ⟨h1, h2⟩

/-- No whole number lies strictly between `0` and `1`.

No printed source: plumbing.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma int_not_mem_Ioo (k : ℤ) (h0 : 0 < (k : ℝ)) (h1 : (k : ℝ) < 1) : False := by
  have a : (0 : ℤ) < k := by exact_mod_cast h0
  have b : k < 1 := by exact_mod_cast h1
  omega

/-- Two parameters less than a turn apart, one of them off the crossing, have distinct points.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma curlProj_ne {s t : ℝ} (hst : s < t) (hts : t < s + 1)
    (h0 : sin (2 * π * s) ≠ 0 ∨ sin (2 * π * t) ≠ 0) : curlProj s ≠ curlProj t := by
  intro h
  rcases curlProj_eq h with ⟨k, hk⟩ | ⟨hs, ht⟩
  · exact int_not_mem_Ioo k (by linarith) (by linarith)
  · rcases h0 with h0 | h0
    · exact h0 hs
    · exact h0 ht

/-- The sine of `2πt` is positive on `(0, 1/2)`.

No printed source: plumbing.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma sin_two_pi_pos {t : ℝ} (h0 : 0 < t) (h1 : t < 1 / 2) : 0 < sin (2 * π * t) :=
  sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])

/-- The sine of `2πt` is negative on `(1/2, 1)`.

No printed source.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma sin_two_pi_neg {t : ℝ} (h0 : 1 / 2 < t) (h1 : t < 1) : sin (2 * π * t) < 0 := by
  have h : 0 < sin (2 * π * t - π) :=
    sin_pos_of_pos_of_lt_pi (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
  rw [sin_sub_pi] at h
  linarith

/-- A point of the picture on the rim of a set is not in its interior.

No printed source.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma not_mem_interior_of_mem_frontier {K : Set (ℝ × ℝ)} {w : ℝ × ℝ} (h : w ∈ frontier K) :
    w ∉ interior K :=
  h.2

/-- The leg of a branch in direction `1` leaves `K` at the end `b` of an arc `[a, b]` round `p`
whose inner points lie inside `K` and whose end `b` does not.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma legExit_one_eq {D : PlaneDiagram} {K : Set (ℝ × ℝ)} {i : Fin D.n} {p a b : ℝ}
    {y : ℝ × ℝ} (hp : p ∈ Ioo a b) (hin : ∀ t ∈ Ioo a b, (D.toFun i t).1 ∈ interior K)
    (hb : (D.toFun i b).1 ∉ interior K) (h : D.LegExit K i p 1 y) : y = (D.toFun i b).1 := by
  obtain ⟨δ, hδ, hy, hyK, hδ'⟩ := h
  simp only [SignType.coe_one, one_mul] at hy hδ'
  rcases lt_trichotomy δ (b - p) with hlt | heq | hgt
  · exact (hyK (by rw [← hy]; exact hin (p + δ) ⟨by linarith [hp.1], by linarith⟩)).elim
  · rw [← hy, heq, add_sub_cancel]
  · exact (hb (by
      have := hδ' (b - p) ⟨by linarith [hp.2], hgt⟩
      rwa [add_sub_cancel] at this)).elim

/-- The leg of a branch in direction `-1` leaves `K` at the end `a` of an arc `[a, b]` round `p`
whose inner points lie inside `K` and whose end `a` does not.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma legExit_neg_one_eq {D : PlaneDiagram} {K : Set (ℝ × ℝ)} {i : Fin D.n} {p a b : ℝ}
    {y : ℝ × ℝ} (hp : p ∈ Ioo a b) (hin : ∀ t ∈ Ioo a b, (D.toFun i t).1 ∈ interior K)
    (ha : (D.toFun i a).1 ∉ interior K) (h : D.LegExit K i p (-1) y) : y = (D.toFun i a).1 := by
  obtain ⟨δ, hδ, hy, hyK, hδ'⟩ := h
  simp only [SignType.coe_neg, SignType.coe_one, neg_mul, one_mul, ← sub_eq_add_neg] at hy hδ'
  rcases lt_trichotomy δ (p - a) with hlt | heq | hgt
  · exact (hyK (by rw [← hy]; exact hin (p - δ) ⟨by linarith, by linarith [hp.2]⟩)).elim
  · rw [← hy, heq, sub_sub_cancel]
  · exact (ha (by
      have := hδ' (p - a) ⟨by linarith [hp.1], hgt⟩
      rwa [sub_sub_cancel] at this)).elim

/-- Points of a set `S` joined by a preconnected subset lie in one component of `S`.

No printed source.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma mk_eq_mk_of_isPreconnected {X : Type*} [TopologicalSpace X] {S T : Set X}
    (hT : IsPreconnected T) (hTS : T ⊆ S) {p q : X} (hp : p ∈ T) (hq : q ∈ T) :
    ConnectedComponents.mk (⟨p, hTS hp⟩ : S) = ConnectedComponents.mk ⟨q, hTS hq⟩ := by
  rw [ConnectedComponents.coe_eq_coe']
  have hT' : IsPreconnected ((Subtype.val : S → X) ⁻¹' T) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 hTS]
    exact hT
  exact hT'.subset_connectedComponent (show (⟨q, hTS hq⟩ : S) ∈ _ from hq) hp

/-- A connected set of the plane has one piece.

No printed source: plumbing.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma ncomp_eq_one_of_isConnected {C : Set (ℝ × ℝ)} (h : IsConnected C) :
    CurveDiagram.ncomp C = 1 := by
  have := isConnected_iff_connectedSpace.1 h
  obtain ⟨w, hw⟩ := h.nonempty
  unfold CurveDiagram.ncomp
  exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨ConnectedComponents.mk ⟨w, hw⟩⟩⟩

/-- The union of two disjoint closed connected sets of the plane has two pieces.

No printed source: plumbing.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma ncomp_union_eq_two {S₁ S₂ : Set (ℝ × ℝ)} (h₁ : IsClosed S₁) (h₂ : IsClosed S₂)
    (hd : Disjoint S₁ S₂) (c₁ : IsConnected S₁) (c₂ : IsConnected S₂) :
    CurveDiagram.ncomp (S₁ ∪ S₂) = 2 := by
  obtain ⟨u, hu⟩ := c₁.nonempty
  obtain ⟨v, hv⟩ := c₂.nonempty
  set X := S₁ ∪ S₂
  have hclopen : IsClopen ((Subtype.val : X → ℝ × ℝ) ⁻¹' S₂) := by
    refine ⟨h₂.preimage continuous_subtype_val, ?_⟩
    have hc : (Subtype.val : X → ℝ × ℝ) ⁻¹' S₂ = ((Subtype.val : X → ℝ × ℝ) ⁻¹' S₁)ᶜ := by
      ext a
      simp only [mem_preimage, mem_compl_iff]
      exact ⟨fun ha ha1 => disjoint_left.1 hd ha1 ha, fun ha => a.2.resolve_left ha⟩
    rw [hc]
    exact (h₁.preimage continuous_subtype_val).isOpen_compl
  let F : Bool → ConnectedComponents X := fun c =>
    if c then ConnectedComponents.mk ⟨u, Or.inl hu⟩ else ConnectedComponents.mk ⟨v, Or.inr hv⟩
  have hne :
      ConnectedComponents.mk (⟨u, Or.inl hu⟩ : X) ≠ ConnectedComponents.mk ⟨v, Or.inr hv⟩ := by
    rw [Ne, ConnectedComponents.coe_eq_coe']
    intro h
    have := hclopen.connectedComponent_subset (show (⟨v, Or.inr hv⟩ : X) ∈ _ from hv) h
    exact disjoint_left.1 hd hu this
  have hF : Function.Bijective F := by
    refine ⟨fun c c' h => ?_, fun w => ?_⟩
    · cases c <;> cases c'
      · rfl
      · exact absurd h.symm hne
      · exact absurd h hne
      · rfl
    · obtain ⟨⟨w, hw⟩, rfl⟩ := ConnectedComponents.surjective_coe w
      rcases hw with hw | hw
      · exact ⟨true, mk_eq_mk_of_isPreconnected c₁.isPreconnected subset_union_left hu hw⟩
      · exact ⟨false, mk_eq_mk_of_isPreconnected c₂.isPreconnected subset_union_right hv hw⟩
  unfold CurveDiagram.ncomp
  rw [← Nat.card_congr (Equiv.ofBijective F hF)]
  simp

/-- The curl off the interior of a disc round its crossing, for normalised ends of the two arcs
`[A₁, B₁] ∋ 0`, `[A₂, B₂] ∋ 1/2`: the arcs follow each other round the curl, and the rest of the
curl is the two disjoint arcs `[B₁, A₂]` and `[B₂, A₁ + 1]`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
theorem curl_outside_disc (K : Set (ℝ × ℝ)) {A₁ B₁ A₂ B₂ : ℝ}
    (hA₁ : A₁ < 0) (hB₁ : 0 < B₁) (hA₂ : A₂ < 1 / 2) (hB₂ : 1 / 2 < B₂)
    (hI₁ : ∀ t ∈ Ioo A₁ B₁, curlProj t ∈ interior K)
    (hI₂ : ∀ t ∈ Ioo A₂ B₂, curlProj t ∈ interior K)
    (hK : range curlProj ∩ K = curlProj '' Icc A₁ B₁ ∪ curlProj '' Icc A₂ B₂)
    (hmeet : curlProj '' Icc A₁ B₁ ∩ curlProj '' Icc A₂ B₂ = {((0 : ℝ), (0 : ℝ))})
    (hrim : range curlProj ∩ frontier K =
      {curlProj A₁, curlProj B₁, curlProj A₂, curlProj B₂}) :
    B₁ ≤ A₂ ∧ B₂ ≤ A₁ + 1 ∧
      range curlProj \ interior K = curlProj '' Icc B₁ A₂ ∪ curlProj '' Icc B₂ (A₁ + 1) ∧
      Disjoint (curlProj '' Icc B₁ A₂) (curlProj '' Icc B₂ (A₁ + 1)) := by
  have hfr : ∀ w ∈ ({curlProj A₁, curlProj B₁, curlProj A₂, curlProj B₂} : Set (ℝ × ℝ)),
      w ∉ interior K := fun w hw =>
    not_mem_interior_of_mem_frontier (hrim.symm ▸ hw : w ∈ range curlProj ∩ frontier K).2
  have hsin0 : ∀ t, curlProj t = ((0 : ℝ), (0 : ℝ)) → sin (2 * π * t) = 0 :=
    fun t h => congrArg Prod.snd h
  have h1 : B₁ ≤ A₂ := by
    by_contra hc
    push Not at hc
    set t := (max A₂ 0 + min B₁ (1 / 2)) / 2
    have hlo : max A₂ 0 < min B₁ (1 / 2) :=
      max_lt (lt_min hc hA₂) (lt_min hB₁ (by norm_num))
    have ht1 : max A₂ 0 < t := by simp only [t]; linarith
    have ht2 : t < min B₁ (1 / 2) := by simp only [t]; linarith
    have hx : curlProj t ∈ curlProj '' Icc A₁ B₁ ∩ curlProj '' Icc A₂ B₂ :=
      ⟨⟨t, ⟨by linarith [le_max_right A₂ 0], by linarith [min_le_left B₁ (1 / 2)]⟩, rfl⟩,
        ⟨t, ⟨by linarith [le_max_left A₂ 0], by linarith [min_le_right B₁ (1 / 2)]⟩, rfl⟩⟩
    rw [hmeet] at hx
    have := hsin0 t hx
    have := sin_two_pi_pos (t := t) (by linarith [le_max_right A₂ 0])
      (by linarith [min_le_right B₁ (1 / 2)])
    linarith
  have h2 : B₂ ≤ A₁ + 1 := by
    by_contra hc
    push Not at hc
    set t := (max (A₁ + 1) (1 / 2) + min B₂ 1) / 2
    have hlo : max (A₁ + 1) (1 / 2) < min B₂ 1 :=
      max_lt (lt_min hc (by linarith)) (lt_min hB₂ (by norm_num))
    have ht1 : max (A₁ + 1) (1 / 2) < t := by simp only [t]; linarith
    have ht2 : t < min B₂ 1 := by simp only [t]; linarith
    have hx : curlProj t ∈ curlProj '' Icc A₁ B₁ ∩ curlProj '' Icc A₂ B₂ := by
      refine ⟨⟨t - ((1 : ℤ) : ℝ), ⟨?_, ?_⟩, curlProj_sub_int t 1⟩,
        ⟨t, ⟨by linarith [le_max_right (A₁ + 1) (1 / 2)], by linarith [min_le_left B₂ 1]⟩, rfl⟩⟩
      · push_cast; linarith [le_max_left (A₁ + 1) (1 / 2)]
      · push_cast; linarith [min_le_right B₂ 1]
    rw [hmeet] at hx
    have := hsin0 t hx
    have := sin_two_pi_neg (t := t) (by linarith [le_max_right (A₁ + 1) (1 / 2)])
      (by linarith [min_le_right B₂ 1])
    linarith
  have hA₁' : curlProj (A₁ + 1) = curlProj A₁ := by
    have := curlProj_add_int A₁ 1
    push_cast at this
    exact this
  have hinK : ∀ t, curlProj t ∈ K → ∃ s, (s ∈ Icc A₁ B₁ ∨ s ∈ Icc A₂ B₂) ∧
      curlProj s = curlProj t := by
    intro t ht
    have : curlProj t ∈ range curlProj ∩ K := ⟨⟨t, rfl⟩, ht⟩
    rw [hK] at this
    rcases this with ⟨s, hs, e⟩ | ⟨s, hs, e⟩
    · exact ⟨s, Or.inl hs, e⟩
    · exact ⟨s, Or.inr hs, e⟩
  have hsub : curlProj '' Icc B₁ A₂ ∪ curlProj '' Icc B₂ (A₁ + 1) ⊆
      range curlProj \ interior K := by
    rintro w (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · refine ⟨⟨t, rfl⟩, fun hint => ?_⟩
      rcases eq_or_lt_of_le ht.1 with e | hlt1
      · exact hfr _ (by simp [← e]) hint
      rcases eq_or_lt_of_le ht.2 with e | hlt2
      · exact hfr _ (by simp [e]) hint
      have hst : sin (2 * π * t) ≠ 0 := (sin_two_pi_pos (by linarith) (by linarith)).ne'
      obtain ⟨s, hs | hs, e⟩ := hinK t (interior_subset hint)
      · exact curlProj_ne (s := s) (t := t) (by linarith [hs.2]) (by linarith [hs.1])
          (Or.inr hst) e
      · exact curlProj_ne (s := t) (t := s) (by linarith [hs.1]) (by linarith [hs.2])
          (Or.inl hst) e.symm
    · refine ⟨⟨t, rfl⟩, fun hint => ?_⟩
      rcases eq_or_lt_of_le ht.1 with e | hlt1
      · exact hfr _ (by simp [← e]) hint
      rcases eq_or_lt_of_le ht.2 with e | hlt2
      · exact hfr _ (by simp [e, hA₁']) hint
      have hst : sin (2 * π * t) ≠ 0 := (sin_two_pi_neg (by linarith) (by linarith)).ne
      obtain ⟨s, hs | hs, e⟩ := hinK t (interior_subset hint)
      · exact curlProj_ne (s := s) (t := t) (by linarith [hs.2]) (by linarith [hs.1])
          (Or.inr hst) e
      · exact curlProj_ne (s := s) (t := t) (by linarith [hs.2]) (by linarith [hs.1])
          (Or.inr hst) e
  refine ⟨h1, h2, Subset.antisymm ?_ hsub, ?_⟩
  · rintro w ⟨⟨t, rfl⟩, hw⟩
    set n := ⌊t - A₁⌋
    have hn1 : (n : ℝ) ≤ t - A₁ := Int.floor_le _
    have hn2 : t - A₁ < n + 1 := Int.lt_floor_add_one _
    set t' := t - n
    have e : curlProj t' = curlProj t := curlProj_sub_int t n
    rw [← e] at hw ⊢
    have ht'1 : A₁ ≤ t' := by simp only [t']; linarith
    have ht'2 : t' < A₁ + 1 := by simp only [t']; linarith
    rcases eq_or_lt_of_le ht'1 with e1 | e1
    · exact Or.inr ⟨A₁ + 1, ⟨h2, le_rfl⟩, by rw [hA₁', e1]⟩
    by_cases hB : t' < B₁
    · exact (hw (hI₁ t' ⟨e1, hB⟩)).elim
    push Not at hB
    by_cases hA : t' ≤ A₂
    · exact Or.inl ⟨t', ⟨hB, hA⟩, rfl⟩
    push Not at hA
    by_cases hB2 : t' < B₂
    · exact (hw (hI₂ t' ⟨hA, hB2⟩)).elim
    push Not at hB2
    exact Or.inr ⟨t', ⟨hB2, ht'2.le⟩, rfl⟩
  · rw [disjoint_left]
    rintro w ⟨t, ht, rfl⟩ ⟨s, hs, e⟩
    exact curlProj_ne (s := t) (t := s) (by linarith [hs.1, ht.2]) (by linarith [hs.2, ht.1])
      (Or.inl (sin_two_pi_pos (by linarith [ht.1]) (by linarith [ht.2])).ne') e.symm

/-- The curl at `t + 1` is the curl at `t`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma curlProj_add_one (t : ℝ) : curlProj (t + 1) = curlProj t := by
  have := curlProj_add_int t 1
  push_cast at this
  exact this

/-- The count of pieces of a resolution of the curl, read off its arcs: the curl off the interior
of a disc `K` round the crossing, with the two arcs `[A₁, B₁] ∋ 0`, `[A₂, B₂] ∋ 1/2` in `K`,
together with two disjoint closed connected sets `R₁`, `R₂` in `K` (the smoothing arcs), `R₁`
through the end `B₁` and `R₂` through `A₁`; for `b = false` `R₁` goes on to `B₂` and `R₂` to `A₂`,
for `b = true` `R₁` goes to `A₂` and `R₂` to `B₂`. The set has one piece for `false`, two for
`true`.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
theorem curl_ncomp_of_arcs (b : Bool) (K C R₁ R₂ : Set (ℝ × ℝ)) {A₁ B₁ A₂ B₂ : ℝ}
    (hA₁ : A₁ < 0) (hB₁ : 0 < B₁) (hA₂ : A₂ < 1 / 2) (hB₂ : 1 / 2 < B₂)
    (hI₁ : ∀ t ∈ Ioo A₁ B₁, curlProj t ∈ interior K)
    (hI₂ : ∀ t ∈ Ioo A₂ B₂, curlProj t ∈ interior K)
    (hK : range curlProj ∩ K = curlProj '' Icc A₁ B₁ ∪ curlProj '' Icc A₂ B₂)
    (hmeet : curlProj '' Icc A₁ B₁ ∩ curlProj '' Icc A₂ B₂ = {((0 : ℝ), (0 : ℝ))})
    (hrim : range curlProj ∩ frontier K =
      {curlProj A₁, curlProj B₁, curlProj A₂, curlProj B₂})
    (hC : C = (range curlProj \ interior K) ∪ (R₁ ∪ R₂)) (hR : R₁ ∪ R₂ ⊆ K)
    (hRd : Disjoint R₁ R₂) (c₁ : IsConnected R₁) (c₂ : IsConnected R₂) (k₁ : IsClosed R₁)
    (k₂ : IsClosed R₂) (hy₁ : curlProj B₁ ∈ R₁) (hy₂ : curlProj A₁ ∈ R₂)
    (hz₁ : curlProj (if b then A₂ else B₂) ∈ R₁) (hz₂ : curlProj (if b then B₂ else A₂) ∈ R₂) :
    CurveDiagram.ncomp C = if b then 2 else 1 := by
  obtain ⟨h1, h2, hout, hdis⟩ := curl_outside_disc K hA₁ hB₁ hA₂ hB₂ hI₁ hI₂ hK hmeet hrim
  have cP₁ : IsConnected (curlProj '' Icc B₁ A₂) :=
    (isConnected_Icc h1).image _ continuous_curlProj.continuousOn
  have cP₂ : IsConnected (curlProj '' Icc B₂ (A₁ + 1)) :=
    (isConnected_Icc h2).image _ continuous_curlProj.continuousOn
  have kP₁ : IsClosed (curlProj '' Icc B₁ A₂) :=
    (isCompact_Icc.image continuous_curlProj).isClosed
  have kP₂ : IsClosed (curlProj '' Icc B₂ (A₁ + 1)) :=
    (isCompact_Icc.image continuous_curlProj).isClosed
  have mB₁ : curlProj B₁ ∈ curlProj '' Icc B₁ A₂ := ⟨B₁, ⟨le_rfl, h1⟩, rfl⟩
  have mA₂ : curlProj A₂ ∈ curlProj '' Icc B₁ A₂ := ⟨A₂, ⟨h1, le_rfl⟩, rfl⟩
  have mB₂ : curlProj B₂ ∈ curlProj '' Icc B₂ (A₁ + 1) := ⟨B₂, ⟨le_rfl, h2⟩, rfl⟩
  have mA₁ : curlProj A₁ ∈ curlProj '' Icc B₂ (A₁ + 1) :=
    ⟨A₁ + 1, ⟨h2, le_rfl⟩, curlProj_add_one A₁⟩
  have hfour : ∀ w, w ∈ curlProj '' Icc B₁ A₂ ∪ curlProj '' Icc B₂ (A₁ + 1) → w ∈ K →
      w = curlProj A₁ ∨ w = curlProj B₁ ∨ w = curlProj A₂ ∨ w = curlProj B₂ := by
    intro w hw hwK
    rw [← hout] at hw
    have hw' : w ∈ range curlProj ∩ frontier K := ⟨hw.1, subset_closure hwK, hw.2⟩
    rw [hrim] at hw'
    simpa only [mem_insert_iff, mem_singleton_iff] using hw'
  rw [hout] at hC
  cases b
  · simp only [Bool.false_eq_true, if_false] at hz₁ hz₂ ⊢
    apply ncomp_eq_one_of_isConnected
    have X1 : IsConnected (curlProj '' Icc B₁ A₂ ∪ R₁) :=
      IsConnected.union ⟨_, mB₁, hy₁⟩ cP₁ c₁
    have X2 : IsConnected (curlProj '' Icc B₁ A₂ ∪ R₁ ∪ curlProj '' Icc B₂ (A₁ + 1)) :=
      IsConnected.union ⟨_, Or.inr hz₁, mB₂⟩ X1 cP₂
    have X3 : IsConnected (curlProj '' Icc B₁ A₂ ∪ R₁ ∪ curlProj '' Icc B₂ (A₁ + 1) ∪ R₂) :=
      IsConnected.union ⟨_, Or.inr mA₁, hy₂⟩ X2 c₂
    rw [hC]
    convert X3 using 1
    ext w
    simp only [mem_union]
    tauto
  · simp only [if_true] at hz₁ hz₂ ⊢
    have e : curlProj '' Icc B₁ A₂ ∪ curlProj '' Icc B₂ (A₁ + 1) ∪ (R₁ ∪ R₂) =
        (curlProj '' Icc B₁ A₂ ∪ R₁) ∪ (curlProj '' Icc B₂ (A₁ + 1) ∪ R₂) := by
      ext w
      simp only [mem_union]
      tauto
    rw [hC, e]
    refine ncomp_union_eq_two (kP₁.union k₁) (kP₂.union k₂) ?_
      (IsConnected.union ⟨_, mB₁, hy₁⟩ cP₁ c₁) (IsConnected.union ⟨_, mA₁, hy₂⟩ cP₂ c₂)
    rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    refine ⟨⟨hdis, ?_⟩, ?_, hRd⟩
    · rw [disjoint_left]
      intro w hw hw2
      rcases hfour w (Or.inl hw) (hR (Or.inr hw2)) with rfl | rfl | rfl | rfl
      · exact disjoint_left.1 hdis hw mA₁
      · exact disjoint_left.1 hRd hy₁ hw2
      · exact disjoint_left.1 hRd hz₁ hw2
      · exact disjoint_left.1 hdis hw mB₂
    · rw [disjoint_left]
      intro w hw hw2
      rcases hfour w (Or.inr hw2) (hR (Or.inl hw)) with rfl | rfl | rfl | rfl
      · exact disjoint_left.1 hRd hw hy₂
      · exact disjoint_left.1 hdis mB₁ hw2
      · exact disjoint_left.1 hdis mA₂ hw2
      · exact disjoint_left.1 hRd hw hz₂

/-- The direction of the under leg joined to the over leg `e` at the negative crossing of the curl:
`e` for the `0`-resolution, `-e` for the `1`-resolution.

No printed source: plumbing.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
lemma smoothing_direction (b : Bool) (e : SignType) :
    ((if b then 1 else -1) * -1 * e : SignType) = if b then -e else e := by
  revert b e
  decide

/-- Every smoothing of the curl's crossing in a disc `K`, the curl kept off the interior of `K`,
has one piece for the `0`-resolution and two for the `1`-resolution, whatever the disc and the
smoothing arcs.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
theorem curl_ncomp_of_isSmoothingAt (b : Bool) (K C : Set (ℝ × ℝ))
    (hoff : C \ interior K = curl.image \ interior K)
    (hsm : curl.IsSmoothingAt ((0 : ℝ), (0 : ℝ)) b K C) :
    CurveDiagram.ncomp C = if b then 2 else 1 := by
  obtain ⟨-, -, -, -, -, i, p, j, q, hcr, y, z, γ, hleg, hdisj, hCK, a₁, b₁, a₂, b₂, hp, hq,
    himK, -, -, hint1, hint2, hmeet, hrim⟩ := hsm
  have hsign := curl_crossingSign hcr
  obtain ⟨hp0, hq0, hp1, hq1⟩ := curl_crossing_branches hcr
  obtain ⟨m, hm⟩ : ∃ m : ℤ, p = 0 + m :=
    exists_int_of_sin_cos (by rw [mul_zero, sin_zero, hp0]) (by rw [mul_zero, cos_zero, hp1])
  obtain ⟨n, hn⟩ : ∃ n : ℤ, q = 1 / 2 + n :=
    exists_int_of_sin_cos (by rw [angle_half, sin_pi, hq0]) (by rw [angle_half, cos_pi, hq1])
  rw [zero_add] at hm
  change ∀ t ∈ Ioo a₁ b₁, curlProj t ∈ interior K at hint1
  change ∀ t ∈ Ioo a₂ b₂, curlProj t ∈ interior K at hint2
  rw [curl_image_eq_range] at himK hoff hrim
  change range curlProj ∩ K = curlProj '' Icc a₁ b₁ ∪ curlProj '' Icc a₂ b₂ at himK
  change curlProj '' Icc a₁ b₁ ∩ curlProj '' Icc a₂ b₂ = {((0 : ℝ), (0 : ℝ))} at hmeet
  change range curlProj ∩ frontier K =
    {curlProj a₁, curlProj b₁, curlProj a₂, curlProj b₂} at hrim
  have hnot : ∀ w ∈ ({curlProj a₁, curlProj b₁, curlProj a₂, curlProj b₂} : Set (ℝ × ℝ)),
      w ∉ interior K := fun w hw =>
    not_mem_interior_of_mem_frontier (hrim.symm ▸ hw : w ∈ range curlProj ∩ frontier K).2
  have nb₁ : curlProj b₁ ∉ interior K := hnot _ (by simp)
  have na₁ : curlProj a₁ ∉ interior K := hnot _ (by simp)
  have nb₂ : curlProj b₂ ∉ interior K := hnot _ (by simp)
  have na₂ : curlProj a₂ ∉ interior K := hnot _ (by simp)
  have hy1 : y 1 = curlProj b₁ :=
    legExit_one_eq (D := curl) (i := i) hp hint1 nb₁ (hleg 1 (by simp)).1
  have hy2 : y (-1) = curlProj a₁ :=
    legExit_neg_one_eq (D := curl) (i := i) hp hint1 na₁ (hleg (-1) (by simp)).1
  have hz : ∀ e ∈ ({1, -1} : Set SignType),
      curl.LegExit K j q (if b then -e else e) (z e) := fun e he => by
    have := (hleg e he).2.1
    rwa [hsign, smoothing_direction] at this
  have hzb1 : z (if b then -1 else 1) = curlProj b₂ := by
    have := hz (if b then -1 else 1) (by cases b <;> simp)
    cases b
    · exact legExit_one_eq (D := curl) (i := j) hq hint2 nb₂ (by simpa using this)
    · exact legExit_one_eq (D := curl) (i := j) hq hint2 nb₂ (by simpa using this)
  have hzb2 : z (if b then 1 else -1) = curlProj a₂ := by
    have := hz (if b then 1 else -1) (by cases b <;> simp)
    cases b
    · exact legExit_neg_one_eq (D := curl) (i := j) hq hint2 na₂ (by simpa using this)
    · exact legExit_neg_one_eq (D := curl) (i := j) hq hint2 na₂ (by simpa using this)
  have hC : C = (range curlProj \ interior K) ∪ (range (γ 1) ∪ range (γ (-1))) := by
    ext w
    constructor
    · intro hw
      by_cases hi : w ∈ interior K
      · right; rw [← hCK]; exact ⟨hw, interior_subset hi⟩
      · left; rw [← hoff]; exact ⟨hw, hi⟩
    · rintro (hw | hw)
      · rw [← hoff] at hw; exact hw.1
      · rw [← hCK] at hw; exact hw.1
  have hR : range (γ 1) ∪ range (γ (-1)) ⊆ K := by rw [← hCK]; exact inter_subset_right
  have mem0 : ∀ e, y e ∈ range (γ e) := fun e => ⟨0, (γ e).source⟩
  have mem1 : ∀ e, z e ∈ range (γ e) := fun e => ⟨1, (γ e).target⟩
  refine curl_ncomp_of_arcs b K C (range (γ 1)) (range (γ (-1)))
    (A₁ := a₁ - m) (B₁ := b₁ - m) (A₂ := a₂ - n) (B₂ := b₂ - n)
    (by linarith [hp.1]) (by linarith [hp.2]) (by linarith [hq.1]) (by linarith [hq.2])
    (fun t ht => by
      rw [← curlProj_add_int t m]; exact hint1 _ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (fun t ht => by
      rw [← curlProj_add_int t n]; exact hint2 _ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (by rw [curlProj_image_Icc_sub_int, curlProj_image_Icc_sub_int]; exact himK)
    (by rw [curlProj_image_Icc_sub_int, curlProj_image_Icc_sub_int]; exact hmeet)
    (by rw [curlProj_sub_int, curlProj_sub_int, curlProj_sub_int, curlProj_sub_int]; exact hrim)
    hC hR hdisj (isConnected_range (γ 1).continuous) (isConnected_range (γ (-1)).continuous)
    (isCompact_range (γ 1).continuous).isClosed (isCompact_range (γ (-1)).continuous).isClosed
    (by rw [curlProj_sub_int, ← hy1]; exact mem0 1)
    (by rw [curlProj_sub_int, ← hy2]; exact mem0 (-1)) ?_ ?_
  · cases b
    · simp only [Bool.false_eq_true, if_false] at hzb1 ⊢
      rw [curlProj_sub_int, ← hzb1]; exact mem1 1
    · simp only [if_true] at hzb2 ⊢
      rw [curlProj_sub_int, ← hzb2]; exact mem1 1
  · cases b
    · simp only [Bool.false_eq_true, if_false] at hzb2 ⊢
      rw [curlProj_sub_int, ← hzb2]; exact mem1 (-1)
    · simp only [if_true] at hzb1 ⊢
      rw [curlProj_sub_int, ← hzb1]; exact mem1 (-1)

/-- Every resolution `D(L)` of the curl has one piece when its crossing is not in `L` and two when
it is, whatever the disc and the smoothing arcs chosen.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
theorem curl_ncomp_of_isResolution {L : Finset (ℝ × ℝ)} {C : Set (ℝ × ℝ)}
    (hC : curl.IsResolution L C) :
    CurveDiagram.ncomp C = if ((0 : ℝ), (0 : ℝ)) ∈ L then 2 else 1 := by
  classical
  obtain ⟨-, K, -, hoff, hsm⟩ := hC
  have hx : ((0 : ℝ), (0 : ℝ)) ∈ curl.crossings := by rw [curl_crossings]; rfl
  have h := hsm _ hx
  rw [curl_crossings, biUnion_singleton] at hoff
  rw [curl_ncomp_of_isSmoothingAt _ _ C hoff h]
  by_cases hL : ((0 : ℝ), (0 : ℝ)) ∈ L <;> simp [hL]

/-- `numCircles` of a set of crossings is `k` as soon as some resolution of it exists and every
resolution has `k` pieces.

See more: Khovanov, A categorification of the Jones polynomial, §4.2 (unnumbered), pdf p. 14.
Catalogue: none; auxiliary to qt-def-adequate-diagram. -/
theorem numCircles_eq_of_forall_isResolution (D : PlaneDiagram) (L : Finset (ℝ × ℝ)) (k : ℕ)
    (hex : ∃ C, D.IsResolution L C)
    (h : ∀ C, D.IsResolution L C → CurveDiagram.ncomp C = k) : D.numCircles L = k :=
  h _ (Classical.epsilon_spec hex)

end FigureEightCurl
