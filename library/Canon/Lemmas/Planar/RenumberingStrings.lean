import Canon.Lemmas.Planar.MarkOrder
import Canon.Skein.Planar.Tangle

/-!
# The strings of a tangle under renumbering

A diffeomorphism that renumbers the internal discs of a tangle permutes its strings, keeps the
numbers of arcs and of closed strings, and keeps which marked points are joined by a string.

## Main statements

* `PlanarAlgebra.RenumberingStrings.l_eq_of_isRenumbering`: closed strings are counted alike.
* `PlanarAlgebra.RenumberingStrings.joins_iff_of_isRenumbering`: joins are kept.
* `PlanarAlgebra.RenumberingStrings.joins_unique`: a marked point is joined to one disc only.
-/

open Set PlanarAlgebra Metric

namespace PlanarAlgebra.RenumberingStrings

/-- The image of the unit interval under a curve is closed. -/
theorem isClosed_curve_image (C : CurveSystem) (r : Fin C.m ⊕ Fin C.l) :
    IsClosed (C.curve r '' Icc 0 1) :=
  (isCompact_Icc.image (C.smooth r).continuous).isClosed

/-- A curve is connected. -/
theorem isPreconnected_curve_image (C : CurveSystem) (r : Fin C.m ⊕ Fin C.l) :
    IsPreconnected (C.curve r '' Icc 0 1) :=
  isPreconnected_Icc.image _ (C.smooth r).continuous.continuousOn

/-- The first point of a curve is one of its points. -/
theorem curve_zero_mem (C : CurveSystem) (r : Fin C.m ⊕ Fin C.l) :
    C.curve r 0 ∈ C.curve r '' Icc 0 1 :=
  ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩

/-- The first point of a curve lies in the support. -/
theorem curve_zero_mem_support (C : CurveSystem) (r : Fin C.m ⊕ Fin C.l) :
    C.curve r 0 ∈ C.support :=
  mem_iUnion.2 ⟨r, curve_zero_mem C r⟩

/-- A connected part of the support of a curve system that meets a curve lies in that curve. -/
theorem subset_curve_image {C : CurveSystem} {K : Set ℂ} (hK : IsPreconnected K)
    (hKs : K ⊆ C.support) (s : Fin C.m ⊕ Fin C.l) {z : ℂ} (hzK : z ∈ K)
    (hzs : z ∈ C.curve s '' Icc 0 1) : K ⊆ C.curve s '' Icc 0 1 := by
  have hU : K ⊆ C.curve s '' Icc 0 1 ∪ ⋃ r : {r // r ≠ s}, C.curve r.1 '' Icc 0 1 := by
    intro y hy
    obtain ⟨r, hr⟩ := mem_iUnion.1 (hKs hy)
    by_cases hrs : r = s
    · exact Or.inl (hrs ▸ hr)
    · exact Or.inr (mem_iUnion.2 ⟨⟨r, hrs⟩, hr⟩)
  have hD : K ∩ (C.curve s '' Icc 0 1 ∩ ⋃ r : {r // r ≠ s}, C.curve r.1 '' Icc 0 1) = ∅ := by
    refine eq_empty_of_forall_notMem fun y hy => ?_
    obtain ⟨_, hys, hy'⟩ := hy
    obtain ⟨⟨r, hr⟩, hyr⟩ := mem_iUnion.1 hy'
    exact Set.disjoint_left.1 (C.disjoint (Ne.symm hr)) hys hyr
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hK _ _ (isClosed_curve_image C s)
      (isClosed_iUnion_of_finite fun r : {r // r ≠ s} => isClosed_curve_image C r.1) hU hD
      with h | h
  · exact h
  · obtain ⟨⟨r, hr⟩, hzr⟩ := mem_iUnion.1 (h hzK)
    exact absurd hzr (Set.disjoint_left.1 (C.disjoint (Ne.symm hr)) hzs)

/-- A homeomorphism of the plane that carries one curve system onto another carries each curve
into the curve that contains the image of one of its points. -/
theorem image_subset_of_mem {C C' : CurveSystem} (φ : ℂ ≃ₜ ℂ)
    (h : φ '' C.support = C'.support) (s : Fin C.m ⊕ Fin C.l) (r : Fin C'.m ⊕ Fin C'.l)
    {z : ℂ} (hz : z ∈ C.curve s '' Icc 0 1) (hr : φ z ∈ C'.curve r '' Icc 0 1) :
    φ '' (C.curve s '' Icc 0 1) ⊆ C'.curve r '' Icc 0 1 := by
  refine subset_curve_image ((isPreconnected_curve_image C s).image _
    φ.continuous.continuousOn) ?_ r (mem_image_of_mem φ hz) hr
  rw [← h]
  exact image_mono (subset_iUnion (fun s => C.curve s '' Icc 0 1) s)

/-- Curve systems with homeomorphic supports, by a homeomorphism of the plane, have equally many
curves. -/
theorem card_eq_of_image_support {C C' : CurveSystem} (φ : ℂ ≃ₜ ℂ)
    (h : φ '' C.support = C'.support) : C.m + C.l = C'.m + C'.l := by
  have h' : φ.symm '' C'.support = C.support := by
    rw [← h]
    exact φ.symm_image_image C.support
  have hf : ∀ s : Fin C.m ⊕ Fin C.l, ∃ r, φ (C.curve s 0) ∈ C'.curve r '' Icc 0 1 := by
    intro s
    have hmem : φ (C.curve s 0) ∈ C'.support := by
      rw [← h]
      exact mem_image_of_mem φ (curve_zero_mem_support C s)
    exact mem_iUnion.1 hmem
  have hg : ∀ r : Fin C'.m ⊕ Fin C'.l, ∃ s, φ.symm (C'.curve r 0) ∈ C.curve s '' Icc 0 1 := by
    intro r
    have hmem : φ.symm (C'.curve r 0) ∈ C.support := by
      rw [← h']
      exact mem_image_of_mem φ.symm (curve_zero_mem_support C' r)
    exact mem_iUnion.1 hmem
  choose f hf using hf
  choose g hg using hg
  have hgf : ∀ s, g (f s) = s := by
    intro s
    by_contra hne
    have hsub := image_subset_of_mem φ.symm h' (f s) s (hf s)
      (by rw [φ.symm_apply_apply]; exact curve_zero_mem C s)
    exact Set.disjoint_left.1 (C.disjoint hne) (hg (f s))
      (hsub (mem_image_of_mem φ.symm (curve_zero_mem C' (f s))))
  have hfg : ∀ r, f (g r) = r := by
    intro r
    by_contra hne
    have hsub := image_subset_of_mem φ h (g r) r (hg r)
      (by rw [φ.apply_symm_apply]; exact curve_zero_mem C' r)
    exact Set.disjoint_left.1 (C'.disjoint hne) (hf (g r))
      (hsub (mem_image_of_mem φ (curve_zero_mem C (g r))))
  have hcard := Fintype.card_congr (⟨f, g, hgf, hfg⟩ : (Fin C.m ⊕ Fin C.l) ≃ (Fin C'.m ⊕ Fin C'.l))
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard
  exact hcard

/-- The arcs of a tangle have twice as many ends as there are arcs, namely the marked points. -/
theorem m_mul_two_eq_ncard (T : PlanarTangle) :
    T.diagram.curves.m * 2 = {p | ∃ i, p ∈ T.diagram.marks i}.ncard := by
  rw [← T.diagram.ends.image_eq, T.diagram.ends.injOn.ncard_image, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]

/-- Renumbering keeps the number of arcs. -/
theorem m_eq_of_isRenumbering {T S : PlanarTangle} {σ : Fin T.diagram.n ≃ Fin S.diagram.n}
    (h : T.IsRenumbering S σ) : T.diagram.curves.m = S.diagram.curves.m := by
  obtain ⟨φ, -, -, hd, -, -⟩ := h
  have hmk : ∀ i j, (i = 0 ∧ j = 0 ∨ ∃ a, i = Fin.succ a ∧ j = (σ a).succ) →
      φ '' ↑(T.diagram.marks i) = ↑(S.diagram.marks j) := fun i j hij => (hd i j hij).2.2.1
  have himg : φ '' {p | ∃ i, p ∈ T.diagram.marks i} = {q | ∃ j, q ∈ S.diagram.marks j} := by
    ext q
    constructor
    · rintro ⟨p, ⟨i, hi⟩, rfl⟩
      cases i using Fin.cases with
      | zero =>
        refine ⟨0, ?_⟩
        rw [← Finset.mem_coe, ← hmk 0 0 (Or.inl ⟨rfl, rfl⟩)]
        exact mem_image_of_mem φ hi
      | succ a =>
        refine ⟨(σ a).succ, ?_⟩
        rw [← Finset.mem_coe, ← hmk a.succ (σ a).succ (Or.inr ⟨a, rfl, rfl⟩)]
        exact mem_image_of_mem φ hi
    · rintro ⟨j, hj⟩
      cases j using Fin.cases with
      | zero =>
        rw [← Finset.mem_coe, ← hmk 0 0 (Or.inl ⟨rfl, rfl⟩)] at hj
        obtain ⟨p, hp, rfl⟩ := hj
        exact ⟨p, ⟨0, hp⟩, rfl⟩
      | succ b =>
        rw [← Finset.mem_coe, ← hmk (σ.symm b).succ b.succ
          (Or.inr ⟨σ.symm b, rfl, by rw [σ.apply_symm_apply]⟩)] at hj
        obtain ⟨p, hp, rfl⟩ := hj
        exact ⟨p, ⟨_, hp⟩, rfl⟩
  have h2 : T.diagram.curves.m * 2 = S.diagram.curves.m * 2 := by
    rw [m_mul_two_eq_ncard, m_mul_two_eq_ncard, ← himg,
      Set.ncard_image_of_injective _ φ.injective]
  omega

/-- Renumbering keeps the number of closed strings. -/
theorem l_eq_of_isRenumbering {T S : PlanarTangle} {σ : Fin T.diagram.n ≃ Fin S.diagram.n}
    (h : T.IsRenumbering S σ) : T.diagram.curves.l = S.diagram.curves.l := by
  have hm := m_eq_of_isRenumbering h
  obtain ⟨φ, -, -, -, hs, -⟩ := h
  have := card_eq_of_image_support φ hs
  omega

/-- A diffeomorphism that carries a disc with its marked points and star onto another carries
the marked point of each index onto the one of the same index. -/
theorem isMark_transport {T S : PlanarTangle} {i : Fin (T.diagram.n + 1)}
    {j : Fin (S.diagram.n + 1)} {φ : ℂ ≃ₜ ℂ} (hφ : IsOrientedDiffeo φ)
    (hd : φ '' T.diagram.disc i = S.diagram.disc j)
    (hm : φ '' ↑(T.diagram.marks i) = ↑(S.diagram.marks j)) (hs : φ '' T.star i = S.star j)
    {a : ℕ} {p : ℂ} (h : T.IsMark i a p) : S.IsMark j a (φ p) := by
  obtain ⟨hp, w, hw, hr⟩ := StarTensor.isMark_iff.1 h
  have hp' : φ p ∈ S.diagram.marks j := by
    have hmem : φ p ∈ φ '' ↑(T.diagram.marks i) := mem_image_of_mem _ hp
    rw [hm] at hmem
    exact hmem
  refine StarTensor.isMark_iff.2 ⟨hp', φ w, hs ▸ mem_image_of_mem _ hw, ?_⟩
  rw [← StarTensor.markOrder T S i j φ hφ hd hm hs w hw (φ w) (hs ▸ mem_image_of_mem _ hw) p hp,
    hr]

/-- A renumbering can be undone. -/
theorem isRenumbering_symm {T S : PlanarTangle} {σ : Fin T.diagram.n ≃ Fin S.diagram.n}
    (h : T.IsRenumbering S σ) : S.IsRenumbering T σ.symm := by
  obtain ⟨φ, hφ, hB, hd, hs, hb⟩ := h
  refine ⟨φ.symm, ⟨hφ.2.1, hφ.1, StarTensor.diffeo_det_symm_pos hφ⟩, ?_, ?_, ?_, ?_⟩
  · conv_lhs => rw [← hB]
    exact φ.symm_image_image _
  · intro j i hij
    have hij' : i = 0 ∧ j = 0 ∨ ∃ a, i = Fin.succ a ∧ j = (σ a).succ := by
      rcases hij with ⟨rfl, rfl⟩ | ⟨b, rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨σ.symm b, rfl, by rw [σ.apply_symm_apply]⟩
    obtain ⟨h1, h2, h3, h4⟩ := hd i j hij'
    exact ⟨by rw [← h1]; exact φ.symm_image_image _, h2.symm,
      by rw [← h3]; exact φ.symm_image_image _, by rw [← h4]; exact φ.symm_image_image _⟩
  · rw [← hs]
    exact φ.symm_image_image _
  · rw [← hb]
    exact φ.symm_image_image _

/-- Renumbering carries a string between marked points of internal discs to a string between
the marked points of the same indices of the renumbered discs. -/
theorem joins_of_isRenumbering {T S : PlanarTangle} {σ : Fin T.diagram.n ≃ Fin S.diagram.n}
    (h : T.IsRenumbering S σ) {i j : Fin T.diagram.n} {a b : ℕ}
    (hj : T.Joins i.succ a j.succ b) : S.Joins (σ i).succ a (σ j).succ b := by
  obtain ⟨φ, hφ, -, hd, hs, -⟩ := h
  obtain ⟨s, e, h₁, h₂⟩ := hj
  obtain ⟨d₁, -, m₁, t₁⟩ := hd i.succ (σ i).succ (Or.inr ⟨i, rfl, rfl⟩)
  obtain ⟨d₂, -, m₂, t₂⟩ := hd j.succ (σ j).succ (Or.inr ⟨j, rfl, rfl⟩)
  have h₁' := isMark_transport hφ d₁ m₁ t₁ h₁
  have h₂' := isMark_transport hφ d₂ m₂ t₂ h₂
  obtain ⟨⟨s₁, e₁⟩, -, he₁⟩ := S.diagram.ends.surjOn ⟨_, h₁'.1⟩
  obtain ⟨⟨s₂, e₂⟩, -, he₂⟩ := S.diagram.ends.surjOn ⟨_, h₂'.1⟩
  have hin₁ : φ (T.diagram.curves.endpoint (s, e)) ∈
      S.diagram.curves.curve (.inl s₁) '' Icc 0 1 :=
    he₁ ▸ StarTensor.endpoint_mem_arc _ s₁ e₁
  have hin₂ : φ (T.diagram.curves.endpoint (s, !e)) ∈
      S.diagram.curves.curve (.inl s₂) '' Icc 0 1 :=
    he₂ ▸ StarTensor.endpoint_mem_arc _ s₂ e₂
  have hsub := image_subset_of_mem φ hs (.inl s) (.inl s₁)
    (StarTensor.endpoint_mem_arc _ s e) hin₁
  have hs₁₂ : s₁ = s₂ := Sum.inl_injective (StarTensor.curve_eq_of_mem _
    (hsub (mem_image_of_mem φ (StarTensor.endpoint_mem_arc _ s (!e)))) hin₂)
  subst hs₁₂
  have hne : e₁ ≠ e₂ := by
    intro he
    subst he
    have hpq := T.diagram.ends.injOn (mem_univ _) (mem_univ _) (φ.injective (he₁.symm.trans he₂))
    have := congrArg Prod.snd hpq
    simp at this
  refine ⟨s₁, e₁, he₁.symm ▸ h₁', ?_⟩
  have he : (!e₁) = e₂ := by
    cases e₁ <;> cases e₂ <;> simp at hne ⊢
  rw [he, he₂]
  exact h₂'

/-- Renumbering keeps which marked points of the internal discs are joined. -/
theorem joins_iff_of_isRenumbering {T S : PlanarTangle}
    {σ : Fin T.diagram.n ≃ Fin S.diagram.n} (h : T.IsRenumbering S σ) {i j : Fin T.diagram.n}
    {a b : ℕ} : T.Joins i.succ a j.succ b ↔ S.Joins (σ i).succ a (σ j).succ b := by
  refine ⟨joins_of_isRenumbering h, fun hS => ?_⟩
  have hT := joins_of_isRenumbering (isRenumbering_symm h) hS
  rwa [σ.symm_apply_apply, σ.symm_apply_apply] at hT

/-- Two internal discs with a common marked point are equal. -/
theorem eq_of_mem_marks {T : PlanarTangle} {i j : Fin T.diagram.n} {p : ℂ}
    (hi : p ∈ T.diagram.marks i.succ) (hj : p ∈ T.diagram.marks j.succ) : i = j := by
  by_contra hne
  exact Set.disjoint_left.1 (T.diagram.disjoint hne)
    (image_mono sphere_subset_closedBall (T.diagram.marks_sub i.succ hi))
    (image_mono sphere_subset_closedBall (T.diagram.marks_sub j.succ hj))

/-- The string at a marked point of a disc leads to one internal disc only. -/
theorem joins_unique {T : PlanarTangle} {i : Fin (T.diagram.n + 1)} {j k : Fin T.diagram.n}
    {a b c : ℕ} (hj : T.Joins i a j.succ b) (hk : T.Joins i a k.succ c) : j = k := by
  obtain ⟨s, e, h₁, h₂⟩ := hj
  obtain ⟨s', e', h₁', h₂'⟩ := hk
  have hse := T.diagram.ends.injOn (mem_univ _) (mem_univ _) (StarTensor.isMark_unique h₁ h₁')
  obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hse
  exact eq_of_mem_marks h₂.1 h₂'.1

end PlanarAlgebra.RenumberingStrings
