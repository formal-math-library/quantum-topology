import Canon.Models.TangleStacking.VerticalStrips

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- If every forward flag on an annulus of `T` is a flag of `T'`, then `T` refines `T'` on annuli
(each such flag is a concatenation of one piece). -/
theorem annuliRefine_of_subset {T T' : RibbonTangle Lab}
    (h : ∀ j, T.flagsOf (.inr j) ⊆ ⋃ c, T'.flagsOf c) : AnnuliRefine T T' := by
  intro j q hq
  obtain ⟨q₁, q₂⟩ := q
  refine ⟨0, ![0, 1], ?_, rfl, rfl, fun i => ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  · have hi : i = 0 := Fin.ext (by have := i.isLt; simp only [Fin.val_zero]; omega)
    subst hi
    convert h j hq using 2
    funext v
    simp

/-- Two tangles with the same labelled points and the same ends, the first refining the second on
annuli, are isotopic. -/
theorem isotopic_of_labelledPoints_eqU {T T' : RibbonTangle Lab}
    (h₁ : labelledPointsU T ⊆ labelledPointsU T') (h₂ : labelledPointsU T' ⊆ labelledPointsU T)
    (ha : AnnuliRefine T T') (hs : T.source = T'.source) (ht : T.target = T'.target) :
    T.Isotopic T' := by
  have hmem : ∀ (R : RibbonTangle Lab) (x : (Fin R.bands × I × I) ⊕ (Fin R.annuli × Circle × I)),
      (R.toFun x, R.label (compOf x)) ∈ labelledPointsU R := fun R x => ⟨x, rfl, rfl⟩
  have hK : range T.toFun = range T'.toFun := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      obtain ⟨x', hx', -⟩ := h₁ (hmem T x)
      exact ⟨x', hx'⟩
    · rintro _ ⟨x, rfl⟩
      obtain ⟨x', hx', -⟩ := h₂ (hmem T' x)
      exact ⟨x', hx'⟩
  refine isotopic_of_range_eqU hK (fun x => ?_) ha hs ht
  obtain ⟨x', hx', hl⟩ := h₁ (hmem T x)
  exact ⟨x', hx', hl⟩

/-- The labelled points of the upper move of `T` are those of `T` moved by the upper squeeze. -/
theorem labelledPoints_upperMove (T : RibbonTangle Lab) {η : ℝ} (hη : 0 < η)
    (hη' : η ≤ 1 / 8) :
    labelledPointsU (upperMove T hη hη') =
      movePoint (vertMap (upperSqueezeU η)) '' labelledPointsU T := by
  ext p
  constructor
  · rintro ⟨x, hx, hl⟩
    exact ⟨(T.toFun x, T.label (compOf x)), ⟨x, rfl, rfl⟩, Prod.ext hx hl⟩
  · rintro ⟨q, ⟨x, hx, hl⟩, rfl⟩
    refine ⟨x, ?_, hl⟩
    show vertMap (upperSqueezeU η) (T.toFun x) = _
    rw [hx]
    rfl

/-- A strip point squeezed into the lower half. -/
theorem lowerHalf_stripPoint (w : List (Lab × Bool)) (k : ℕ) (hk : k < w.length) (v : ℝ)
    (s : I) : lowerHalf (stripPoint w k hk v s) = stripPoint w k hk (v / 2) s := rfl

/-- A strip point squeezed into the upper half. -/
theorem upperHalf_stripPoint (w : List (Lab × Bool)) (k : ℕ) (hk : k < w.length) (v : ℝ)
    (s : I) : upperHalf (stripPoint w k hk v s) = stripPoint w k hk ((1 + v) / 2) s := rfl

/-- A strip point moved vertically. -/
theorem movePoint_stripPoint (r : ℝ → ℝ) (w : List (Lab × Bool)) (k : ℕ) (hk : k < w.length)
    (v : ℝ) (s : I) : movePoint (vertMap r) (stripPoint w k hk v s) = stripPoint w k hk (r v) s :=
  rfl

/-- Strip points over equal words are equal. -/
theorem stripPoint_congr {w w' : List (Lab × Bool)} (h : w = w') (k : ℕ) (hk : k < w.length)
    (v : ℝ) (s : I) : stripPoint w k hk v s = stripPoint w' k (h ▸ hk) v s := by
  subst h
  rfl

/-- Strip points at equal heights are equal. -/
theorem stripPoint_height_congr (w : List (Lab × Bool)) (k : ℕ) (hk : k < w.length) {v v' : ℝ}
    (h : v = v') (s : I) : stripPoint w k hk v s = stripPoint w k hk v' s := by
  rw [h]

/-- Every value of the upper squeeze between its values at `a ≤ b` is taken on `[a, b]`. -/
theorem exists_upperSqueeze_eq {η a b v : ℝ} (hab : a ≤ b)
    (hv : v ∈ Icc (upperSqueezeU η a) (upperSqueezeU η b)) :
    ∃ h ∈ Icc a b, upperSqueezeU η h = v :=
  intermediate_value_Icc hab (contDiff_upperSqueezeU η).continuous.continuousOn hv

section Left

variable {V T S : RibbonTangle Lab} {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 16)
  (hT : StraightAt T (8 * η))

include hη hη'

/-- The values of the upper squeeze used below. -/
theorem upperSqueeze_values :
    upperSqueezeU η 0 = 0 ∧ upperSqueezeU η 1 = 1 ∧ upperSqueezeU η (4 * η) = (1 + 4 * η) / 2 ∧
      upperSqueezeU η (1 - 4 * η) = (1 + (1 - 4 * η)) / 2 :=
  ⟨upperSqueeze_of_le hη (by linarith) (by linarith),
    upperSqueeze_of_ge hη (by linarith) (by linarith),
    upperSqueeze_of_mem hη le_rfl (by linarith),
    upperSqueeze_of_mem hη (by linarith) le_rfl⟩

include hT

/-- The upper move of `T` has only labelled points of `S`. -/
theorem upperMove_subset_left (hV : V.source = T.source)
    (hv : ∀ (b : Fin V.bands) (t s : I), (V.toFun (.inl (b, t, s))).2.1 = 0 ∧
      (V.toFun (.inl (b, t, s))).1 = (V.toFun (.inl (b, 0, s))).1)
    (h : V.IsStacking T S) :
    labelledPointsU (upperMove T hη (by linarith)) ⊆ labelledPointsU S := by
  obtain ⟨r0, r1, r4, r4'⟩ := upperSqueeze_values hη hη'
  have mono := strictMono_upperSqueeze hη (by linarith)
  rw [labelledPoints_upperMove, labelledPoints_of_isStacking h]
  rintro _ ⟨q, hq, rfl⟩
  have hh := height_mem_Icc_of_mem hq
  obtain ⟨⟨x, y, v⟩, a⟩ := q
  dsimp only at hh
  rcases lt_or_ge v (4 * η) with hA | hA
  · obtain ⟨k, hk, s, hqe⟩ := mem_bottomStrip hT (by linarith) hq (by dsimp only; linarith)
    dsimp only at hqe
    rw [hqe, movePoint_stripPoint]
    have hr0 : 0 ≤ upperSqueezeU η v := r0 ▸ mono.monotone hh.1
    have hr4 : upperSqueezeU η v < (1 + 4 * η) / 2 := r4 ▸ mono hA
    rcases le_or_gt (upperSqueezeU η v) (1 / 2) with hB | hB
    · left
      refine ⟨stripPoint V.source k (hV ▸ hk) (2 * upperSqueezeU η v) s,
        strip_mem_of_vertical hv _ _ (by linarith) (by linarith) s, ?_⟩
      rw [lowerHalf_stripPoint, stripPoint_congr hV]
      exact stripPoint_height_congr _ _ _ (by ring) _
    · right
      refine ⟨stripPoint T.source k hk (2 * upperSqueezeU η v - 1) s,
        bottomStrip_mem hT k hk (by linarith) (by linarith) (by linarith) s, ?_⟩
      rw [upperHalf_stripPoint]
      exact stripPoint_height_congr _ _ _ (by ring) _
  rcases le_or_gt v (1 - 4 * η) with hC | hC
  · right
    refine ⟨((x, y, v), a), hq, ?_⟩
    show ((x, y, (1 + v) / 2), a) = ((x, y, upperSqueezeU η v), a)
    rw [upperSqueeze_of_mem hη hA hC]
  · obtain ⟨k, hk, s, hqe⟩ := mem_topStrip hT (by linarith) hq (by dsimp only; linarith)
    dsimp only at hqe
    rw [hqe, movePoint_stripPoint]
    have hr1 : upperSqueezeU η v ≤ 1 := r1 ▸ mono.monotone hh.2
    have hr4' : (1 + (1 - 4 * η)) / 2 < upperSqueezeU η v := r4' ▸ mono hC
    right
    refine ⟨stripPoint T.target k hk (2 * upperSqueezeU η v - 1) s,
      topStrip_mem hT k hk (by linarith) (by linarith) (by linarith) s, ?_⟩
    rw [upperHalf_stripPoint]
    exact stripPoint_height_congr _ _ _ (by ring) _

/-- Every labelled point of `S` is a labelled point of the upper move of `T`. -/
theorem subset_upperMove_left (hV : V.source = T.source) (hw : V.target = V.source)
    (ha : V.annuli = 0)
    (hv : ∀ (b : Fin V.bands) (t s : I), (V.toFun (.inl (b, t, s))).2.1 = 0 ∧
      (V.toFun (.inl (b, t, s))).1 = (V.toFun (.inl (b, 0, s))).1)
    (h : V.IsStacking T S) :
    labelledPointsU S ⊆ labelledPointsU (upperMove T hη (by linarith)) := by
  obtain ⟨r0, r1, r4, r4'⟩ := upperSqueeze_values hη hη'
  rw [labelledPoints_upperMove, labelledPoints_of_isStacking h]
  rintro _ (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
  · obtain ⟨k, hk, s, hqe⟩ := mem_strip_of_vertical hw ha hv hq
    have hh := height_mem_Icc_of_mem hq
    obtain ⟨⟨x, y, v⟩, a⟩ := q
    dsimp only at hqe hh
    rw [hqe, lowerHalf_stripPoint, stripPoint_congr hV]
    obtain ⟨h', hh', hr⟩ := exists_upperSqueeze_eq (show (0 : ℝ) ≤ 4 * η by linarith)
      (show v / 2 ∈ Icc _ _ by rw [r0, r4]; constructor <;> linarith [hh.1, hh.2])
    refine ⟨stripPoint T.source k (hV ▸ hk) h' s,
      bottomStrip_mem hT k (hV ▸ hk) hh'.1 (by linarith [hh'.2]) (by linarith [hh'.2]) s, ?_⟩
    rw [movePoint_stripPoint, hr]
  · have hh := height_mem_Icc_of_mem hq
    obtain ⟨⟨x, y, v⟩, a⟩ := q
    dsimp only at hh
    rcases lt_or_ge v (4 * η) with hA | hA
    · obtain ⟨k, hk, s, hqe⟩ := mem_bottomStrip hT (by linarith) hq (by dsimp only; linarith)
      dsimp only at hqe
      rw [hqe, upperHalf_stripPoint]
      obtain ⟨h', hh', hr⟩ := exists_upperSqueeze_eq (show (0 : ℝ) ≤ 4 * η by linarith)
        (show (1 + v) / 2 ∈ Icc _ _ by rw [r0, r4]; constructor <;> linarith [hh.1, hh.2])
      refine ⟨stripPoint T.source k hk h' s,
        bottomStrip_mem hT k hk hh'.1 (by linarith [hh'.2]) (by linarith [hh'.2]) s, ?_⟩
      rw [movePoint_stripPoint, hr]
    rcases le_or_gt v (1 - 4 * η) with hC | hC
    · refine ⟨((x, y, v), a), hq, ?_⟩
      show ((x, y, upperSqueezeU η v), a) = ((x, y, (1 + v) / 2), a)
      rw [upperSqueeze_of_mem hη hA hC]
    · obtain ⟨k, hk, s, hqe⟩ := mem_topStrip hT (by linarith) hq (by dsimp only; linarith)
      dsimp only at hqe
      rw [hqe, upperHalf_stripPoint]
      obtain ⟨h', hh', hr⟩ := exists_upperSqueeze_eq
        (show 1 - 4 * η ≤ 1 by linarith)
        (show (1 + v) / 2 ∈ Icc _ _ by rw [r1, r4']; constructor <;> linarith [hh.1, hh.2])
      refine ⟨stripPoint T.target k hk h' s,
        topStrip_mem hT k hk (by linarith [hh'.1]) hh'.2 (by linarith [hh'.1]) s, ?_⟩
      rw [movePoint_stripPoint, hr]

/-- The annuli of the upper move of `T` are those of `T` squeezed into the upper half: flags of
`S`. -/
theorem annuliRefine_upperMove_left (h : V.IsStacking T S) :
    AnnuliRefine (upperMove T hη (by linarith)) S := by
  refine annuliRefine_of_subset fun j q hq => ?_
  obtain ⟨γ, hγ, rfl⟩ := hq
  have hmem : flagMap (fun p => (p.1, p.2.1, (1 + p.2.2) / 2)) (T.toFun ∘ γ, T.label (.inr j)) ∈
      ⋃ c, S.flagsOf c :=
    h.1 (Or.inr (mem_image_of_mem _ (mem_iUnion.2 ⟨.inr j, γ, hγ, rfl⟩)))
  convert hmem using 1
  refine Prod.ext (funext fun v => ?_) rfl
  obtain ⟨θ, s, -, -, rfl⟩ := hγ
  have key : ¬ ((T.toFun (.inr (j, Circle.exp (θ v), s v))).2.2 < 8 * η ∨
      1 - 8 * η < (T.toFun (.inr (j, Circle.exp (θ v), s v))).2.2) := fun hh => by
    obtain ⟨b, e, t, s', -, hy⟩ := hT.2.2 _ hh
    cases hy
  push Not at key
  show vertMap (upperSqueezeU η) (T.toFun (.inr (j, Circle.exp (θ v), s v))) = _
  simp only [vertMap, flagMap, Function.comp_apply]
  rw [upperSqueeze_of_mem hη (by linarith [key.1]) (by linarith [key.2])]
  rfl

end Left

/-- **The left unit law.** A stacking `S` of a vertical tangle `V` on the source of `T` (no
annuli, bands in the front plane with horizontal position independent of the height) with `T` is
isotopic to `T`. -/
theorem isStacking_vertical_left (V T S : RibbonTangle Lab) (hV : V.source = T.source)
    (hV' : V.target = T.source) (ha : V.annuli = 0)
    (hv : ∀ (b : Fin V.bands) (t s : I), (V.toFun (.inl (b, t, s))).2.1 = 0 ∧
      (V.toFun (.inl (b, t, s))).1 = (V.toFun (.inl (b, 0, s))).1)
    (hs : S.source = T.source) (ht : S.target = T.target) (h : V.IsStacking T S) :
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
  have hXS : (upperMove T hη (by linarith)).Isotopic S :=
    isotopic_of_labelledPoints_eqU (upperMove_subset_left hη hη' hT' hV hv h)
      (subset_upperMove_left hη hη' hT' hV (hV'.trans hV.symm) ha hv h)
      (annuliRefine_upperMove_left hη hη' hT' h) hs.symm ht.symm
  exact isotopic_symm (isotopic_trans (isotopic_upperMove T hη _) hXS)

end TangleStacking
