import Canon.Models.TangleStacking.UnitLawLeft

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- The labelled points of the lower move of `T` are those of `T` moved by the lower squeeze. -/
theorem labelledPoints_lowerMove (T : RibbonTangle Lab) {η : ℝ} (hη : 0 < η)
    (hη' : η ≤ 1 / 8) :
    labelledPointsU (lowerMove T hη hη') =
      movePoint (vertMap (lowerSqueezeU η)) '' labelledPointsU T := by
  ext p
  constructor
  · rintro ⟨x, hx, hl⟩
    exact ⟨(T.toFun x, T.label (compOf x)), ⟨x, rfl, rfl⟩, Prod.ext hx hl⟩
  · rintro ⟨q, ⟨x, hx, hl⟩, rfl⟩
    refine ⟨x, ?_, hl⟩
    show vertMap (lowerSqueezeU η) (T.toFun x) = _
    rw [hx]
    rfl

/-- Every value of the lower squeeze between its values at `a ≤ b` is taken on `[a, b]`. -/
theorem exists_lowerSqueeze_eq {η a b v : ℝ} (hab : a ≤ b)
    (hv : v ∈ Icc (lowerSqueezeU η a) (lowerSqueezeU η b)) :
    ∃ h ∈ Icc a b, lowerSqueezeU η h = v :=
  intermediate_value_Icc hab (contDiff_lowerSqueezeU η).continuous.continuousOn hv

section Right

variable {V T S : RibbonTangle Lab} {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 16)
  (hT : StraightAt T (8 * η))

include hη hη'

/-- The values of the lower squeeze used below. -/
theorem lowerSqueeze_values :
    lowerSqueezeU η 0 = 0 ∧ lowerSqueezeU η 1 = 1 ∧ lowerSqueezeU η (4 * η) = 4 * η / 2 ∧
      lowerSqueezeU η (1 - 4 * η) = (1 - 4 * η) / 2 :=
  ⟨lowerSqueeze_eq_self hη (by linarith) 0 (Or.inl hη.le),
    lowerSqueeze_eq_self hη (by linarith) 1 (Or.inr (by linarith)),
    lowerSqueeze_of_mem hη le_rfl (by linarith),
    lowerSqueeze_of_mem hη (by linarith) le_rfl⟩

include hT

/-- The lower move of `T` has only labelled points of `S`. -/
theorem lowerMove_subset_right (hV : V.source = T.target)
    (hv : ∀ (b : Fin V.bands) (t s : I), (V.toFun (.inl (b, t, s))).2.1 = 0 ∧
      (V.toFun (.inl (b, t, s))).1 = (V.toFun (.inl (b, 0, s))).1)
    (h : T.IsStacking V S) :
    labelledPointsU (lowerMove T hη (by linarith)) ⊆ labelledPointsU S := by
  obtain ⟨r0, r1, r4, r4'⟩ := lowerSqueeze_values hη hη'
  have mono : StrictMono (lowerSqueezeU η) :=
    strictMono_of_deriv_pos (deriv_lowerSqueeze_pos hη (by linarith))
  rw [labelledPoints_lowerMove, labelledPoints_of_isStacking h]
  rintro _ ⟨q, hq, rfl⟩
  have hh := height_mem_Icc_of_mem hq
  obtain ⟨⟨x, y, v⟩, a⟩ := q
  dsimp only at hh
  rcases lt_or_ge v (4 * η) with hA | hA
  · obtain ⟨k, hk, s, hqe⟩ := mem_bottomStrip hT (by linarith) hq (by dsimp only; linarith)
    dsimp only at hqe
    rw [hqe, movePoint_stripPoint]
    have hr0 : 0 ≤ lowerSqueezeU η v := r0 ▸ mono.monotone hh.1
    have hr4 : lowerSqueezeU η v < 4 * η / 2 := r4 ▸ mono hA
    left
    refine ⟨stripPoint T.source k hk (2 * lowerSqueezeU η v) s,
      bottomStrip_mem hT k hk (by linarith) (by linarith) (by linarith) s, ?_⟩
    rw [lowerHalf_stripPoint]
    exact stripPoint_height_congr _ _ _ (by ring) _
  rcases le_or_gt v (1 - 4 * η) with hC | hC
  · left
    refine ⟨((x, y, v), a), hq, ?_⟩
    show ((x, y, v / 2), a) = ((x, y, lowerSqueezeU η v), a)
    rw [lowerSqueeze_of_mem hη hA hC]
  · obtain ⟨k, hk, s, hqe⟩ := mem_topStrip hT (by linarith) hq (by dsimp only; linarith)
    dsimp only at hqe
    rw [hqe, movePoint_stripPoint]
    have hr1 : lowerSqueezeU η v ≤ 1 := r1 ▸ mono.monotone hh.2
    have hr4' : (1 - 4 * η) / 2 < lowerSqueezeU η v := r4' ▸ mono hC
    rcases lt_or_ge (lowerSqueezeU η v) (1 / 2) with hB | hB
    · left
      refine ⟨stripPoint T.target k hk (2 * lowerSqueezeU η v) s,
        topStrip_mem hT k hk (by linarith) (by linarith) (by linarith) s, ?_⟩
      rw [lowerHalf_stripPoint]
      exact stripPoint_height_congr _ _ _ (by ring) _
    · right
      refine ⟨stripPoint V.source k (hV ▸ hk) (2 * lowerSqueezeU η v - 1) s,
        strip_mem_of_vertical hv _ _ (by linarith) (by linarith) s, ?_⟩
      rw [upperHalf_stripPoint, stripPoint_congr hV]
      exact stripPoint_height_congr _ _ _ (by ring) _

/-- Every labelled point of `S` is a labelled point of the lower move of `T`. -/
theorem subset_lowerMove_right (hV : V.source = T.target) (hw : V.target = V.source)
    (ha : V.annuli = 0)
    (hv : ∀ (b : Fin V.bands) (t s : I), (V.toFun (.inl (b, t, s))).2.1 = 0 ∧
      (V.toFun (.inl (b, t, s))).1 = (V.toFun (.inl (b, 0, s))).1)
    (h : T.IsStacking V S) :
    labelledPointsU S ⊆ labelledPointsU (lowerMove T hη (by linarith)) := by
  obtain ⟨r0, r1, r4, r4'⟩ := lowerSqueeze_values hη hη'
  rw [labelledPoints_lowerMove, labelledPoints_of_isStacking h]
  rintro _ (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
  · have hh := height_mem_Icc_of_mem hq
    obtain ⟨⟨x, y, v⟩, a⟩ := q
    dsimp only at hh
    rcases lt_or_ge v (4 * η) with hA | hA
    · obtain ⟨k, hk, s, hqe⟩ := mem_bottomStrip hT (by linarith) hq (by dsimp only; linarith)
      dsimp only at hqe
      rw [hqe, lowerHalf_stripPoint]
      obtain ⟨h', hh', hr⟩ := exists_lowerSqueeze_eq (show (0 : ℝ) ≤ 4 * η by linarith)
        (show v / 2 ∈ Icc _ _ by rw [r0, r4]; constructor <;> linarith [hh.1, hh.2])
      refine ⟨stripPoint T.source k hk h' s,
        bottomStrip_mem hT k hk hh'.1 (by linarith [hh'.2]) (by linarith [hh'.2]) s, ?_⟩
      rw [movePoint_stripPoint, hr]
    rcases le_or_gt v (1 - 4 * η) with hC | hC
    · refine ⟨((x, y, v), a), hq, ?_⟩
      show ((x, y, lowerSqueezeU η v), a) = ((x, y, v / 2), a)
      rw [lowerSqueeze_of_mem hη hA hC]
    · obtain ⟨k, hk, s, hqe⟩ := mem_topStrip hT (by linarith) hq (by dsimp only; linarith)
      dsimp only at hqe
      rw [hqe, lowerHalf_stripPoint]
      obtain ⟨h', hh', hr⟩ := exists_lowerSqueeze_eq (show 1 - 4 * η ≤ 1 by linarith)
        (show v / 2 ∈ Icc _ _ by rw [r1, r4']; constructor <;> linarith [hh.1, hh.2])
      refine ⟨stripPoint T.target k hk h' s,
        topStrip_mem hT k hk (by linarith [hh'.1]) hh'.2 (by linarith [hh'.1]) s, ?_⟩
      rw [movePoint_stripPoint, hr]
  · obtain ⟨k, hk, s, hqe⟩ := mem_strip_of_vertical hw ha hv hq
    have hh := height_mem_Icc_of_mem hq
    obtain ⟨⟨x, y, v⟩, a⟩ := q
    dsimp only at hqe hh
    rw [hqe, upperHalf_stripPoint, stripPoint_congr hV]
    obtain ⟨h', hh', hr⟩ := exists_lowerSqueeze_eq (show 1 - 4 * η ≤ 1 by linarith)
      (show (1 + v) / 2 ∈ Icc _ _ by rw [r1, r4']; constructor <;> linarith [hh.1, hh.2])
    refine ⟨stripPoint T.target k (hV ▸ hk) h' s,
      topStrip_mem hT k (hV ▸ hk) (by linarith [hh'.1]) hh'.2 (by linarith [hh'.1]) s, ?_⟩
    rw [movePoint_stripPoint, hr]

/-- The annuli of the lower move of `T` are those of `T` squeezed into the lower half: flags of
`S`. -/
theorem annuliRefine_lowerMove_right (h : T.IsStacking V S) :
    AnnuliRefine (lowerMove T hη (by linarith)) S := by
  refine annuliRefine_of_subset fun j q hq => ?_
  obtain ⟨γ, hγ, rfl⟩ := hq
  have hmem : flagMap (fun p => (p.1, p.2.1, p.2.2 / 2)) (T.toFun ∘ γ, T.label (.inr j)) ∈
      ⋃ c, S.flagsOf c :=
    h.1 (Or.inl (mem_image_of_mem _ (mem_iUnion.2 ⟨.inr j, γ, hγ, rfl⟩)))
  convert hmem using 1
  refine Prod.ext (funext fun v => ?_) rfl
  obtain ⟨θ, s, -, -, rfl⟩ := hγ
  have key : ¬ ((T.toFun (.inr (j, Circle.exp (θ v), s v))).2.2 < 8 * η ∨
      1 - 8 * η < (T.toFun (.inr (j, Circle.exp (θ v), s v))).2.2) := fun hh => by
    obtain ⟨b, e, t, s', -, hy⟩ := hT.2.2 _ hh
    cases hy
  push Not at key
  show vertMap (lowerSqueezeU η) (T.toFun (.inr (j, Circle.exp (θ v), s v))) = _
  simp only [vertMap, flagMap, Function.comp_apply]
  rw [lowerSqueeze_of_mem hη (by linarith [key.1]) (by linarith [key.2])]
  rfl

end Right

/-- **The right unit law.** A stacking `S` of `T` with a vertical tangle `V` on the target of `T`
(no annuli, bands in the front plane with horizontal position independent of the height) is
isotopic to `T`. -/
theorem isStacking_vertical_right (T V S : RibbonTangle Lab) (hV : V.source = T.target)
    (hV' : V.target = T.target) (ha : V.annuli = 0)
    (hv : ∀ (b : Fin V.bands) (t s : I), (V.toFun (.inl (b, t, s))).2.1 = 0 ∧
      (V.toFun (.inl (b, t, s))).1 = (V.toFun (.inl (b, 0, s))).1)
    (hs : S.source = T.source) (ht : S.target = T.target) (h : T.IsStacking V S) :
    S.Isotopic T := by
  obtain ⟨ε, hT⟩ := exists_straightAt T
  set η := min ε (1 / 2) / 8 with hηdef
  have hε := hT.1
  have hη : 0 < η := by positivity
  have hη' : η ≤ 1 / 16 := by
    have := min_le_right ε (1 / 2)
    linarith
  have hT' : StraightAt T (8 * η) :=
    hT.mono (by positivity) (by rw [hηdef]; linarith [min_le_left ε (1 / 2)])
  have hXS : (lowerMove T hη (by linarith)).Isotopic S :=
    isotopic_of_labelledPoints_eqU (lowerMove_subset_right hη hη' hT' hV hv h)
      (subset_lowerMove_right hη hη' hT' hV (hV'.trans hV.symm) ha hv h)
      (annuliRefine_lowerMove_right hη hη' hT' h) hs.symm ht.symm
  exact isotopic_symm (isotopic_trans (isotopic_lowerMove T hη _) hXS)

end TangleStacking
