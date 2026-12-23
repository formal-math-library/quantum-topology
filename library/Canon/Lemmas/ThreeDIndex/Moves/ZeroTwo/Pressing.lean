/-
Motions of a space that press columns flat.
-/
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.Columns

/-!
# Pressing columns flat

A map `φ` of `B × [0, 1]` into a compact Hausdorff space fills a part of the space with columns.
Sliding the points along the columns is a motion of the space that runs through homeomorphisms, and
at its end it may press parts of the columns flat.

## Main results

* `SpineCalculus.Pillow.exists_pressing_of_columns`: the motion given by a monotone map of each
  column.
* `SpineCalculus.Pillow.eq_or_exists_column_of_eq`: the points that it brings together.
-/

noncomputable section

open Set Topology
open scoped unitInterval

namespace SpineCalculus.Pillow

variable {M B : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [TopologicalSpace B]
  [CompactSpace B]

/-- A height on the way from `h` to `k`, reached at the time `s`. -/
def slideHeight (s h k : I) : I :=
  ⟨(1 - s) * h + s * k, convex_Icc (0 : ℝ) 1 h.2 k.2 (sub_nonneg.2 s.2.2) s.2.1 (by ring)⟩

/-- **Pressing columns flat.**  Let `φ` fill a part of the space with columns, injectively and
openly over `U` except at the ends of the columns.  A monotone map `m` of the columns that keeps
their ends, and keeps every column not over `U` that is not a single point, is the end of a motion
of the space through homeomorphisms, which moves no point off the columns over `U`. -/
theorem exists_pressing_of_columns {φ : B × I → M} (hφ : Continuous φ) {U : Set B}
    (hinj : ∀ b ∈ U, ∀ h, 0 < h → h < 1 → ∀ q, φ q = φ (b, h) → q = (b, h))
    (hopen : IsOpen (φ '' (U ×ˢ Ioo 0 1))) {m : B × I → I} (hm : Continuous m)
    (hmono : ∀ b, Monotone fun h => m (b, h)) (hm0 : ∀ b, m (b, 0) = 0) (hm1 : ∀ b, m (b, 1) = 1)
    (hout : ∀ b ∉ U, (∀ h, m (b, h) = h) ∨ ∀ h k, φ (b, h) = φ (b, k)) :
    ∃ H : C(I × M, M), IsPressing H ∧ (∀ b h, H (1, φ (b, h)) = φ (b, m (b, h))) ∧
      ∀ s, ∀ p ∉ φ '' (U ×ˢ Ioo 0 1), H (s, p) = p := by
  classical
  set V : Set (B × I) := U ×ˢ Ioo 0 1 with hVdef
  -- the motion of the columns
  let G : I × (B × I) → B × I := fun p => (p.2.1, slideHeight p.1 p.2.2 (m p.2))
  have hG : Continuous G := by
    refine (continuous_fst.comp continuous_snd).prodMk (Continuous.subtype_mk ?_ _)
    have := hm.comp (continuous_snd (X := I))
    fun_prop
  have hV : ∀ x y, x ∈ V → φ y = φ x → y = x := fun x y hx h => hinj _ hx.1 _ hx.2.1 hx.2.2 _ h
  have hstrict : ∀ s : I, s < 1 → ∀ b, StrictMono fun h => slideHeight s h (m (b, h)) :=
    fun s hs b h k hhk => by
      have h1 : (h : ℝ) < k := hhk
      have h2 : (m (b, h) : ℝ) ≤ m (b, k) := hmono b hhk.le
      have h3 : (s : ℝ) < 1 := hs
      have h4 := s.2.1
      show (1 - s : ℝ) * h + s * m (b, h) < (1 - s) * k + s * m (b, k)
      nlinarith [mul_pos (sub_pos.2 h3) (sub_pos.2 h1), mul_nonneg h4 (sub_nonneg.2 h2)]
  have hend0 : ∀ s b, slideHeight s 0 (m (b, 0)) = 0 := fun s b => by
    rw [hm0]; ext; simp [slideHeight]
  have hend1 : ∀ s b, slideHeight s 1 (m (b, 1)) = 1 := fun s b => by
    rw [hm1]; ext; simp [slideHeight]
  have hGV : ∀ s < 1, ∀ x, x ∈ V ↔ G (s, x) ∈ V := fun s hs x => by
    refine and_congr_right fun _ => and_congr ?_ ?_
    · rw [← (hstrict s hs x.1).lt_iff_lt, hend0]
    · rw [← (hstrict s hs x.1).lt_iff_lt, hend1]
  have hfix : ∀ s, ∀ x ∉ V, φ (G (s, x)) = φ x := fun s x hx => by
    by_cases hb : x.1 ∈ U
    · have h01 : x.2 = 0 ∨ x.2 = 1 := by
        by_contra h
        push Not at h
        exact hx ⟨hb, unitInterval.pos_iff_ne_zero.2 h.1, unitInterval.lt_one_iff_ne_one.2 h.2⟩
      obtain ⟨b, h⟩ := x
      obtain rfl | rfl := h01
      · exact congrArg (fun z => φ (b, z)) (hend0 s b)
      · exact congrArg (fun z => φ (b, z)) (hend1 s b)
    · obtain h | h := hout _ hb
      · refine congrArg φ (Prod.ext rfl (Subtype.ext ?_))
        show (1 - s : ℝ) * x.2 + s * m (x.1, x.2) = x.2
        rw [h]
        ring
      · exact h _ _
  -- the motion of the space
  let Φ : I × M → M := fun p => if h : p.2 ∈ φ '' V then φ (G (p.1, h.choose)) else p.2
  have hΦ : ∀ s x, Φ (s, φ x) = φ (G (s, x)) := fun s x => by
    by_cases h : φ x ∈ φ '' V
    · simp only [Φ, dif_pos h]
      exact congrArg (fun z => φ (G (s, z))) (hV _ x h.choose_spec.1 h.choose_spec.2.symm).symm
    · simp only [Φ, dif_neg h]
      exact (hfix s x fun hx => h (mem_image_of_mem φ hx)).symm
  have hΦout : ∀ s, ∀ p ∉ φ '' V, Φ (s, p) = p := fun s p h => by simp only [Φ, dif_neg h]
  have hΦc : Continuous Φ := by
    have hcover : (univ : Set (I × M)) = univ ×ˢ range φ ∪ univ ×ˢ (φ '' V)ᶜ :=
      (eq_univ_of_forall fun p => (em (p.2 ∈ range φ)).imp (fun h => ⟨trivial, h⟩)
        fun h => ⟨trivial, fun hV => h (image_subset_range _ _ hV)⟩).symm
    rw [← continuousOn_univ, hcover]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_univ.prod (isCompact_range hφ).isClosed) (isClosed_univ.prod hopen.isClosed_compl)
    · let π : I × (B × I) → ↥((univ : Set I) ×ˢ range φ) := fun p =>
        ⟨(p.1, φ p.2), trivial, mem_range_self p.2⟩
      have hπ : Continuous π := (continuous_fst.prodMk (hφ.comp continuous_snd)).subtype_mk _
      have hπs : Function.Surjective π := fun ⟨⟨s, p⟩, _, x, hx⟩ =>
        ⟨(s, x), Subtype.ext (Prod.ext rfl hx)⟩
      rw [continuousOn_iff_continuous_domRestrict,
        (hπ.isClosedMap.isQuotientMap hπ hπs).continuous_iff]
      exact (hφ.comp hG).congr fun p => (hΦ p.1 p.2).symm
    · exact continuous_snd.continuousOn.congr fun p hp => hΦout p.1 p.2 hp.2
  refine ⟨⟨Φ, hΦc⟩, ⟨fun p => ?_, fun s hs => isHomeomorph_iff_continuous_bijective.2
    ⟨hΦc.comp (Continuous.prodMk_right s), ?_, ?_⟩⟩, fun b h => ?_, hΦout⟩
  · show Φ (0, p) = p
    by_cases hp : p ∈ φ '' V
    · obtain ⟨x, -, rfl⟩ := hp
      rw [hΦ]
      refine congrArg φ (Prod.ext rfl (Subtype.ext ?_))
      simp [G, slideHeight]
    · exact hΦout 0 p hp
  · intro p q hpq
    change Φ (s, p) = Φ (s, q) at hpq
    by_cases hp : p ∈ φ '' V <;> by_cases hq : q ∈ φ '' V
    · obtain ⟨x, hx, rfl⟩ := hp
      obtain ⟨y, hy, rfl⟩ := hq
      rw [hΦ, hΦ] at hpq
      have h1 := hV _ _ ((hGV s hs y).1 hy) hpq
      obtain ⟨b, h⟩ := x
      obtain ⟨c, k⟩ := y
      obtain ⟨rfl, h2⟩ := Prod.ext_iff.1 h1
      exact congrArg (fun z => φ (_, z)) ((hstrict s hs _).injective h2)
    · obtain ⟨x, hx, rfl⟩ := hp
      rw [hΦ, hΦout s q hq] at hpq
      exact absurd ⟨_, (hGV s hs x).1 hx, hpq⟩ hq
    · obtain ⟨y, hy, rfl⟩ := hq
      rw [hΦ, hΦout s p hp] at hpq
      exact absurd ⟨_, (hGV s hs y).1 hy, hpq.symm⟩ hp
    · rwa [hΦout s p hp, hΦout s q hq] at hpq
  · intro q
    by_cases hq : q ∈ φ '' V
    · obtain ⟨⟨b, k⟩, -, rfl⟩ := hq
      have hc : Continuous fun h => slideHeight s h (m (b, h)) :=
        continuous_snd.comp (hG.comp (continuous_const.prodMk (Continuous.prodMk_right b)))
      have hk : k ∈ Icc (slideHeight s 0 (m (b, 0))) (slideHeight s 1 (m (b, 1))) := by
        rw [hend0, hend1]
        exact ⟨unitInterval.nonneg', unitInterval.le_one'⟩
      obtain ⟨h, -, hh⟩ := intermediate_value_Icc (zero_le_one (α := I)) hc.continuousOn hk
      exact ⟨φ (b, h), (hΦ s _).trans (congrArg (fun z => φ (b, z)) hh)⟩
    · exact ⟨q, hΦout s q hq⟩
  · refine (hΦ 1 (b, h)).trans (congrArg (fun z => φ (b, z)) (Subtype.ext ?_))
    show (1 - ((1 : I) : ℝ)) * h + ((1 : I) : ℝ) * m (b, h) = m (b, h)
    simp

omit [TopologicalSpace M] [T2Space M] [CompactSpace M] [TopologicalSpace B] [CompactSpace B] in
/-- **The points brought together.**  If the columns over `U` have different lower ends and no point
below the upper end is carried to it, then two points with one image at the end of the motion are
equal or lie in one column, where they have one image. -/
theorem eq_or_exists_column_of_eq {φ : B × I → M} {U : Set B}
    (hinj : ∀ b ∈ U, ∀ h, 0 < h → h < 1 → ∀ q, φ q = φ (b, h) → q = (b, h))
    (hlow : ∀ b ∈ U, ∀ c ∈ U, φ (b, 0) = φ (c, 0) → b = c) {m : B × I → I}
    (hm0 : ∀ b, m (b, 0) = 0) (hlt : ∀ b ∈ U, ∀ h < 1, m (b, h) < 1) {H : M → M}
    (hH : ∀ b h, H (φ (b, h)) = φ (b, m (b, h))) (hout : ∀ p ∉ φ '' (U ×ˢ Ioo 0 1), H p = p)
    {p q : M} (hpq : H p = H q) :
    p = q ∨ ∃ b ∈ U, ∃ h k, φ (b, h) = p ∧ φ (b, k) = q ∧ m (b, h) = m (b, k) := by
  have key : ∀ {p q : M}, p ∈ φ '' (U ×ˢ Ioo 0 1) → H p = H q →
      ∃ b ∈ U, ∃ h k, φ (b, h) = p ∧ φ (b, k) = q ∧ m (b, h) = m (b, k) := by
    rintro _ q ⟨⟨b, h⟩, ⟨hb, -, h1⟩, rfl⟩ e
    rw [hH] at e
    by_cases hq : q ∈ φ '' (U ×ˢ Ioo 0 1)
    · obtain ⟨⟨c, k⟩, ⟨hc, -, k1⟩, rfl⟩ := hq
      rw [hH] at e
      obtain h0 | h0 := (unitInterval.nonneg' (t := m (b, h))).eq_or_lt
      · obtain k0 | k0 := (unitInterval.nonneg' (t := m (c, k))).eq_or_lt
        · rw [← h0, ← k0] at e
          obtain rfl := hlow b hb c hc e
          exact ⟨b, hb, h, k, rfl, rfl, h0.symm.trans k0⟩
        · obtain ⟨rfl, e⟩ := Prod.ext_iff.1 (hinj c hc _ k0 (hlt c hc k k1) _ e)
          exact ⟨_, hb, h, k, rfl, rfl, e⟩
      · obtain ⟨rfl, e⟩ := Prod.ext_iff.1 (hinj b hb _ h0 (hlt b hb h h1) _ e.symm)
        exact ⟨_, hb, h, k, rfl, rfl, e.symm⟩
    · rw [hout q hq] at e
      obtain h0 | h0 := (unitInterval.nonneg' (t := m (b, h))).eq_or_lt
      · exact ⟨b, hb, h, 0, rfl, by rw [← e, ← h0], by rw [hm0, ← h0]⟩
      · exact absurd ⟨(b, m (b, h)), ⟨hb, h0, hlt b hb h h1⟩, e⟩ hq
  by_cases hp : p ∈ φ '' (U ×ˢ Ioo 0 1)
  · exact .inr (key hp hpq)
  by_cases hq : q ∈ φ '' (U ×ˢ Ioo 0 1)
  · obtain ⟨b, hb, h, k, h1, h2, h3⟩ := key hq hpq.symm
    exact .inr ⟨b, hb, k, h, h2, h1, h3.symm⟩
  · exact .inl (by rwa [hout p hp, hout q hq] at hpq)

end SpineCalculus.Pillow

end
