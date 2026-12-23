import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.PushRegion

/-!
# Charts of a filled region that are straight at the rim

The chart of a filled region may be taken to be, on a neighbourhood of the rim, the tube read
diagonally: the squeeze that carries this neighbourhood off the pinched product, transported once
by the chart and once by the tube, gives two homeomorphisms whose quotient fixes what is outside
the region and straightens the chart.

## Main results

* `Canon.Crossing.Pinch.IsFilling.exists_normalChart`
-/

noncomputable section

open Set Function Topology Filter

namespace Canon

variable {X : Type*} [TopologicalSpace X] {S T O : Set X} {C : Crossing S T O}

/-- A homeomorphism of the plane that moves the first coordinate back by `2 η` near the origin
and only points of the square of side `16 η`, and keeps what is below zero or above the diagonal. -/
private theorem exists_planeSqueeze {η : ℝ} (hη : 0 < η) :
    ∃ g : ℝ × ℝ ≃ₜ ℝ × ℝ, (∀ q, (g q).2 = q.2 ∧ (g q).1 ≤ q.1) ∧
      (∀ q, 8 * η < |q.1| ∨ 8 * η < |q.2| → g q = q) ∧
      ∀ q, |q.1| ≤ 4 * η → |q.2| ≤ 4 * η → (g q).1 = q.1 - 2 * η := by
  let β : ℝ → ℝ := fun x => max 0 (min 1 (2 - |x| / (4 * η)))
  have hβ : ∀ x, β x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hβ0 : ∀ x, 8 * η ≤ |x| → β x = 0 := fun x hx => max_eq_left ((min_le_right _ _).trans (by
    linarith [(le_div_iff₀ (show 0 < 4 * η by positivity)).2 (show 2 * (4 * η) ≤ |x| by linarith)]))
  have hβ1 : ∀ x, |x| ≤ 4 * η → β x = 1 := fun x hx => by
    have := (div_le_one (show 0 < 4 * η by positivity)).2 hx
    simp only [β, min_eq_left (show (1 : ℝ) ≤ 2 - |x| / (4 * η) by linarith),
      max_eq_right zero_le_one]
  have hlip : ∀ x y, |β x - β y| ≤ |x - y| / (4 * η) := fun x y => by
    refine (abs_max_sub_max_le_max 0 _ 0 _).trans (max_le (by simp; positivity) ?_)
    refine (abs_min_sub_min_le_max 1 _ 1 _).trans (max_le (by simp; positivity) ?_)
    rw [sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos (show 0 < 4 * η by positivity),
      abs_sub_comm x y]
    exact (div_le_div_iff_of_pos_right (by positivity)).2 (abs_abs_sub_abs_le_abs_sub y x)
  have hmono : ∀ z, StrictMono fun b => b - 2 * η * β z * β b := fun z b c hbc => by
    have h1 : |β c - β b| ≤ (c - b) / (4 * η) := by
      simpa [abs_of_pos (sub_pos.2 hbc)] using hlip c b
    have h2 : 2 * η * β z * |β c - β b| ≤ (c - b) / 2 := by
      calc 2 * η * β z * |β c - β b| ≤ 2 * η * ((c - b) / (4 * η)) :=
            mul_le_mul (mul_le_of_le_one_right (by positivity) (hβ z).2) h1 (abs_nonneg _)
              (by positivity)
        _ = (c - b) / 2 := by field_simp; ring
    have h3 : 2 * η * β z * (β c - β b) ≤ 2 * η * β z * |β c - β b| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg (by positivity) (hβ z).1)
    show b - _ < c - _
    linarith
  let f : ℝ × ℝ → ℝ × ℝ := fun q => (q.1 - 2 * η * β q.2 * β q.1, q.2)
  have hfix : ∀ q, 8 * η < |q.1| ∨ 8 * η < |q.2| → f q = q := fun q hq => by
    rcases hq with h | h <;> simp [f, hβ0 _ h.le]
  have hc : Continuous f := by fun_prop
  have hb : Bijective f := by
    refine ⟨fun q q' e => ?_, fun ⟨b, z⟩ => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 e
      simp only [f] at h1 h2
      rw [← h2] at h1
      exact Prod.ext ((hmono q.2).injective h1) h2
    · obtain ⟨c, -, hc'⟩ := intermediate_value_Icc (a := min b (-(9 * η))) (b := max b (9 * η))
        (by linarith [min_le_right b (-(9 * η)), le_max_right b (9 * η)])
        (f := fun c => c - 2 * η * β z * β c) (by fun_prop) (show b ∈ _ by
          have h1 : 8 * η ≤ |min b (-(9 * η))| := by
            have := min_le_right b (-(9 * η))
            rw [abs_of_neg (by linarith)]
            linarith
          have h2 : 8 * η ≤ |max b (9 * η)| := by
            have := le_max_right b (9 * η)
            rw [abs_of_pos (by linarith)]
            linarith
          simp only [hβ0 _ h1, hβ0 _ h2, mul_zero, sub_zero]
          exact ⟨min_le_left _ _, le_max_left _ _⟩)
      exact ⟨(c, z), Prod.ext hc' rfl⟩
  obtain ⟨g, hg⟩ := SolidTorus.exists_homeomorph_of_bijective hc hb
    ((isCompact_Icc (a := -(8 * η)) (b := 8 * η)).prod (isCompact_Icc (a := -(8 * η)) (b := 8 * η)))
    fun q hq => hfix q <| by
      by_contra h
      push Not at h
      exact hq ⟨abs_le.1 h.1, abs_le.1 h.2⟩
  refine ⟨g, fun q => ?_, fun q hq => (congrFun hg q).trans (hfix q hq), fun q h1 h2 => ?_⟩
  · rw [congrFun hg q]
    exact ⟨rfl, sub_le_self _ (mul_nonneg (mul_nonneg (by positivity) (hβ _).1) (hβ _).1)⟩
  · rw [congrFun hg q]
    simp [f, hβ1 _ h1, hβ1 _ h2]

namespace Crossing

namespace Pinch

variable {P : C.Pinch} {h : (S ∩ O : Set X) × ℝ → X} [T2Space X]

/-- A filled region has a chart that is the tube read diagonally near the rim, is the identity
below and the pairing above, and keeps `T` below the depth and `S` not below zero. -/
theorem IsFilling.exists_normalChart (hh : P.IsFilling h)
    (hY : HasPlaneCharts (S ∩ O : Set X)) (hOo : IsOpen O) (hO : HasSpaceChartsOn O) :
    ∃ (U : Set ((S ∩ O : Set X) × ℝ)) (J : (S ∩ O : Set X) × ℝ → X) (η : ℝ),
      0 < η ∧ η ≤ P.width / 16 ∧ IsOpen U ∧ P.region ⊆ U ∧ IsOpenEmbedding (U.domRestrict J) ∧
      MapsTo J U O ∧ J '' P.region = h '' P.region ∧
      (∀ y ∈ P.part, J (y, 0) = y ∧ J (y, P.depth y) = P.pair y) ∧
      (∀ q ∈ U, (J q ∈ T → q.2 ≤ P.depth q.1) ∧ (J q ∈ S → 0 ≤ q.2)) ∧
      ∀ p ∈ P.rim, ∀ b z : ℝ, |b| < η → |z| < η → (C.crossLeft (p, halfClamp b), z) ∈ U ∧
        J (C.crossLeft (p, halfClamp b), z) = C.tube (p, halfClamp z, halfClamp (b - z)) := by
  classical
  obtain ⟨U, J, hU, hreg, hj, hJO, hJh, hgood, hout⟩ := hh.exists_chart hY hOo hO
  obtain ⟨U₀, hU₀, -, hU₀i, -, hU₀g, hU₀W⟩ := hh.exists_sides hY hOo hO
  have hw := P.width_pos
  have hw' := P.width_le
  set W := h '' P.region
  let m : (S ∩ T ∩ O : Set X) × ℝ × ℝ → (S ∩ O : Set X) × ℝ := fun q =>
    (C.crossLeft (q.1, halfClamp q.2.1), q.2.2)
  have hmc : Continuous m :=
    (C.continuous_crossLeft.comp (continuous_fst.prodMk
      (continuous_halfClamp.comp (continuous_fst.comp continuous_snd)))).prodMk
      (continuous_snd.comp continuous_snd)
  have hdepth : ∀ p ∈ P.rim, ∀ b : ℝ, |b| < P.width / 2 →
      P.depth (C.crossLeft (p, halfClamp b)) = b := fun p hp b hb => by
    have e : (halfClamp b : ℝ) = b := halfClamp_of_abs_le (by linarith)
    rw [P.depth_crossLeft hp (by rw [e]; linarith), e]
    obtain ⟨h1, h2⟩ := abs_lt.1 hb
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  -- a box at the rim in both charts
  obtain ⟨r, hr, hrw, hrU⟩ : ∃ r > 0, r ≤ P.width / 64 ∧
      ∀ p ∈ P.rim, ∀ q : ℝ × ℝ, |q.1| ≤ r → |q.2| ≤ r → m (p, q) ∈ U ∩ U₀ := by
    obtain ⟨u, v, -, hv, hPu, h0v, huv⟩ := generalized_tube_lemma P.isCompact_rim
      (isCompact_singleton (x := ((0 : ℝ), (0 : ℝ)))) ((hU.inter hU₀).preimage hmc) (by
        rintro ⟨p, z⟩ ⟨hp, (rfl : z = _)⟩
        have hd0 := hdepth p hp 0 (by simp; linarith)
        have hy := (P.depth_nonneg_iff _).1 hd0.ge
        exact ⟨hreg ⟨le_rfl, hd0.ge⟩, (hU₀g _ hy).1⟩)
    obtain ⟨e, he, hev⟩ := Metric.isOpen_iff.1 hv _ (singleton_subset_iff.1 h0v)
    refine ⟨min (e / 2) (P.width / 64), lt_min (by linarith) (by linarith), min_le_right _ _,
      fun p hp q hb hz => huv ⟨hPu hp, hev ?_⟩⟩
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
    exact (max_le hb hz).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  set η := r / 16 with hηdef
  have hη : 0 < η := by positivity
  set B : Set (ℝ × ℝ) := Ioo (-r) r ×ˢ Ioo (-r) r
  have hBo : IsOpen B := isOpen_Ioo.prod isOpen_Ioo
  have hBle : ∀ q : B, |q.1.1| < r ∧ |q.1.2| < r := fun q => ⟨abs_lt.2 q.2.1, abs_lt.2 q.2.2⟩
  have hBhc : ∀ x : ℝ, |x| ≤ 2 * r → (halfClamp x : ℝ) = x := fun x hx =>
    halfClamp_of_abs_le (by linarith)
  let jJ : P.rim × B → X := fun q => J (m (q.1, q.2))
  let jm : P.rim × B → X := fun q => C.tube (q.1, halfClamp q.2.1.2, halfClamp (q.2.1.1 - q.2.1.2))
  have hIoo : IsOpenEmbedding (Subtype.val : Ioo (-1 : ℝ) 1 → ℝ) :=
    isOpen_Ioo.isOpenEmbedding_subtypeVal
  have hrimv : IsOpenEmbedding (Subtype.val : P.rim → (S ∩ T ∩ O : Set X)) :=
    P.isClopen_rim.isOpen.isOpenEmbedding_subtypeVal
  have hjm : IsOpenEmbedding jm := by
    refine C.isOpenEmbedding_tube.comp (hrimv.prodMap
      (.of_comp (g := Prod.map Subtype.val Subtype.val)
        (fun q : B => (halfClamp q.1.2, halfClamp (q.1.1 - q.1.2))) (hIoo.prodMap hIoo) ?_) :)
    let L : ℝ × ℝ ≃ₜ ℝ × ℝ :=
      { toFun := fun q => (q.2, q.1 - q.2)
        invFun := fun q => (q.1 + q.2, q.1)
        left_inv := fun q => by simp
        right_inv := fun q => by simp }
    convert L.isOpenEmbedding.comp hBo.isOpenEmbedding_subtypeVal using 1
    funext q
    obtain ⟨h1, h2⟩ := hBle q
    exact Prod.ext (hBhc _ (by linarith)) (hBhc _ ((abs_sub _ _).trans (by linarith)))
  have hjJ : IsOpenEmbedding jJ := by
    have hm' : IsOpenEmbedding fun q : P.rim × B => m (q.1, q.2) := by
      refine ((C.isOpenEmbedding_crossLeft.prodMap IsOpenEmbedding.id).comp
        ((Homeomorph.prodAssoc _ _ _).symm.isOpenEmbedding.comp (hrimv.prodMap
          (.of_comp (g := Prod.map Subtype.val id) (fun q : B => (halfClamp q.1.1, q.1.2))
            (hIoo.prodMap IsOpenEmbedding.id) ?_))) :)
      convert hBo.isOpenEmbedding_subtypeVal using 1
      funext q
      exact Prod.ext (hBhc _ (by linarith [(hBle q).1])) rfl
    have hmU : ∀ q : P.rim × B, m (q.1, q.2) ∈ U := fun q =>
      (hrU _ q.1.2 q.2 (hBle q.2).1.le (hBle q.2).2.le).1
    exact hj.comp (.of_comp (g := Subtype.val) (fun q : P.rim × B => (⟨_, hmU q⟩ : U))
      hU.isOpenEmbedding_subtypeVal hm')
  -- the two charts off the pinched product and on the graphs
  let Reg : P.rim × B → Prop := fun q => 0 ≤ q.2.1.2 ∧ q.2.1.2 ≤ q.2.1.1
  have hmreg : ∀ q : P.rim × B, m (q.1, q.2) ∈ P.region ↔ Reg q := fun q => by
    show (_ ∧ _ ≤ P.depth _) ↔ _
    rw [hdepth _ q.1.2 _ (by linarith [(hBle q.2).1])]
  have hmodel : ∀ q : P.rim × B, P.model (m (q.1, q.2)) = jm q := fun q => by
    obtain ⟨h1, h2⟩ := hBle q.2
    have hd := hdepth _ q.1.2 q.2.1.1 (by linarith)
    obtain ⟨p, -, hpe, e⟩ := P.model_of_abs_depth_le (q := m (q.1, q.2))
      (by rw [hd]; linarith) (.inl (show |q.2.1.2| ≤ _ by linarith))
      (.inl (show |P.depth _ - q.2.1.2| ≤ _ by
        rw [hd]; exact (abs_sub _ _).trans (by linarith)))
    rw [hd] at hpe e
    obtain rfl : (q.1 : (S ∩ T ∩ O : Set X)) = p := (Prod.ext_iff.1 (C.injective_crossLeft hpe)).1
    exact e
  have heq : ∀ q : P.rim × B, q.2.1.2 ≤ 0 ∨ q.2.1.1 ≤ q.2.1.2 → jJ q = jm q := fun q hq => by
    rw [← hmodel]
    by_cases hr : m (q.1, q.2) ∈ P.region
    · obtain ⟨h0, h1⟩ := (hmreg q).1 hr
      have hy := P.mem_part_of_mem_region hr
      have hd := hdepth _ q.1.2 q.2.1.1 (by linarith [(hBle q.2).1])
      show J (m (q.1, q.2)) = _
      rw [hJh hr]
      rcases hq with hz | hz
      · rw [show m (q.1, q.2) = ((m (q.1, q.2)).1, (0 : ℝ)) from Prod.ext rfl (le_antisymm hz h0),
          hh.apply_zero _ hy, P.model_zero hy]
      · rw [show m (q.1, q.2) = ((m (q.1, q.2)).1, P.depth (m (q.1, q.2)).1) from
          Prod.ext rfl ((le_antisymm h1 hz).trans hd.symm), hh.apply_depth _ hy, P.model_depth hy]
    · exact (hout _ (hrU _ q.1.2 q.2 (hBle q.2).1.le (hBle q.2).2.le).1 hr).1
  have hW : ∀ q : P.rim × B, (jJ q ∈ W ↔ Reg q) ∧ (jm q ∈ W ↔ Reg q) := fun q => by
    obtain ⟨hqU, hqU₀⟩ := hrU _ q.1.2 q.2 (hBle q.2).1.le (hBle q.2).2.le
    refine ⟨⟨fun hq => ?_, fun hq => ⟨_, (hmreg q).2 hq, (hJh ((hmreg q).2 hq)).symm⟩⟩, ?_⟩
    · by_contra hr
      exact (hout _ hqU fun h' => hr ((hmreg q).1 h')).2 hq
    · rw [← hmodel, hU₀W _ hqU₀, hmreg]
  -- the squeeze
  obtain ⟨g, hg, hgfix, hgnear⟩ := exists_planeSqueeze hη
  have hgB : ∀ q, q ∈ B ↔ g q ∈ B := fun q => by
    have hsup : ∀ q : ℝ × ℝ, ¬ (8 * η < |q.1| ∨ 8 * η < |q.2|) → q ∈ B := fun q h' => by
      push Not at h'
      exact ⟨abs_lt.1 (by linarith [h'.1]), abs_lt.1 (by linarith [h'.2])⟩
    by_cases h' : 8 * η < |(g q).1| ∨ 8 * η < |(g q).2|
    · rw [g.injective (hgfix _ h')]
    · refine iff_of_true ?_ (hsup _ h')
      by_contra hq
      exact hq (by rw [← hgfix q (by_contra fun h'' => hq (hsup q h''))]; exact hsup _ h')
  let Λ : P.rim × B ≃ₜ P.rim × B := (Homeomorph.refl P.rim).prodCongr (g.subtype hgB)
  set K : Set (P.rim × B) := {q | |q.2.1.1| ≤ 8 * η ∧ |q.2.1.2| ≤ 8 * η}
  have hK : IsCompact K := by
    have h1 : IsCompact {q : B | |q.1.1| ≤ 8 * η ∧ |q.1.2| ≤ 8 * η} := by
      refine Subtype.isCompact_iff.2 ?_
      convert (isCompact_Icc (a := -(8 * η)) (b := 8 * η)).prod
        (isCompact_Icc (a := -(8 * η)) (b := 8 * η)) using 1
      ext q
      exact ⟨fun ⟨a, ha, e⟩ => e ▸ ⟨abs_le.1 ha.1, abs_le.1 ha.2⟩, fun hq =>
        ⟨⟨q, abs_lt.1 ((abs_le.2 hq.1).trans_lt (by linarith)),
          abs_lt.1 ((abs_le.2 hq.2).trans_lt (by linarith))⟩,
          ⟨abs_le.2 hq.1, abs_le.2 hq.2⟩, rfl⟩⟩
    convert (isCompact_iff_isCompact_univ.1 P.isCompact_rim).prod h1 using 1
    ext q
    simp [K]
  have hΛK : ∀ q ∉ K, Λ q = q := fun q hq => Prod.ext rfl (Subtype.ext (hgfix q.2.1 (by
    by_contra h'
    push Not at h'
    exact hq h')))
  obtain ⟨LJ, hLJ, hLJfix⟩ := exists_homeomorph_extend hjJ Λ hK hΛK
  obtain ⟨Lm, hLm, hLmfix⟩ := exists_homeomorph_extend hjm Λ hK hΛK
  let G := LJ.trans Lm.symm
  have hΛeq : ∀ q, q.2.1.2 ≤ 0 ∨ q.2.1.1 ≤ q.2.1.2 → jJ (Λ q) = jm (Λ q) := fun q hq => heq _ <| by
    show (g q.2.1).2 ≤ 0 ∨ (g q.2.1).1 ≤ (g q.2.1).2
    rw [(hg q.2.1).1]
    exact hq.imp_right (hg q.2.1).2.trans
  have hGeq : ∀ q, jJ (Λ q) = jm (Λ q) → G (jJ q) = jm q := fun q hq => by
    show Lm.symm (LJ (jJ q)) = jm q
    rw [hLJ, hq, ← hLm, Lm.symm_apply_apply]
  have hGfix : ∀ x, (∀ q, x = jm q → q.2.1.2 ≤ 0 ∨ q.2.1.1 ≤ q.2.1.2) →
      (∀ q, x = jJ q → q.2.1.2 ≤ 0 ∨ q.2.1.1 ≤ q.2.1.2) → G x = x := fun x hxm hxJ => by
    by_cases hx : ∃ q, x = jJ q
    · obtain ⟨q, rfl⟩ := hx
      rw [hGeq q (hΛeq q (hxJ q rfl)), heq q (hxJ q rfl)]
    · show Lm.symm (LJ x) = x
      rw [hLJfix x fun ⟨q, _, e⟩ => hx ⟨q, e.symm⟩, Lm.symm_apply_eq]
      refine (hLmfix x fun ⟨q, _, e⟩ => hx ⟨q, ?_⟩).symm
      rw [heq q (hxm q e.symm), e]
  have hout' : ∀ x ∉ W, G x = x := fun x hx => hGfix x
    (fun q e => by
      have : ¬ Reg q := fun h' => hx (e ▸ (hW q).2.2 h')
      by_contra hc
      push Not at hc
      exact this ⟨hc.1.le, hc.2.le⟩)
    (fun q e => by
      have : ¬ Reg q := fun h' => hx (e ▸ (hW q).1.2 h')
      by_contra hc
      push Not at hc
      exact this ⟨hc.1.le, hc.2.le⟩)
  have hgraph : ∀ w ∈ P.region, w.2 = 0 ∨ w.2 = P.depth w.1 → G (J w) = J w := by
    intro w hw hw0
    have hy := P.mem_part_of_mem_region hw
    have hwm : J w = P.model w ∧ w ∈ U₀ := by
      rw [hJh hw]
      obtain ⟨y, z⟩ := w
      rcases hw0 with (rfl : z = 0) | (rfl : z = P.depth y)
      · exact ⟨(hh.apply_zero y hy).trans (P.model_zero hy).symm, (hU₀g y hy).1⟩
      · exact ⟨(hh.apply_depth y hy).trans (P.model_depth hy).symm, (hU₀g y hy).2⟩
    have key : ∀ q : P.rim × B, m (q.1, q.2) = w → q.2.1.2 ≤ 0 ∨ q.2.1.1 ≤ q.2.1.2 := fun q e => by
      subst e
      rw [hdepth _ q.1.2 q.2.1.1 (by linarith [(hBle q.2).1])] at hw0
      exact hw0.imp (fun h' => h'.le) fun h' => h'.ge
    refine hGfix _ (fun q e => key q ?_) (fun q e => key q ?_)
    · rw [hwm.1, ← hmodel] at e
      exact (hU₀i hwm.2 (hrU _ q.1.2 q.2 (hBle q.2).1.le (hBle q.2).2.le).2 e).symm
    · exact (congrArg Subtype.val (hj.injective (a₁ := ⟨_, hreg hw⟩)
        (a₂ := ⟨_, (hrU _ q.1.2 q.2 (hBle q.2).1.le (hBle q.2).2.le).1⟩) e)).symm
  have hGW : G '' W = W := by
    ext x
    refine ⟨fun ⟨w, hw, e⟩ => by_contra fun hx => ?_,
      fun hx => ⟨G.symm x, ?_, G.apply_symm_apply x⟩⟩
    · exact hx ((G.injective (e.trans (hout' x hx).symm)) ▸ hw)
    · by_contra hc
      have := hout' _ hc
      rw [G.apply_symm_apply] at this
      exact hc (this ▸ hx)
  have hGO : ∀ x ∈ O, G x ∈ O := fun x hx => by
    by_cases hxW : x ∈ W
    · obtain ⟨q, hq, e⟩ : G x ∈ W := hGW.subset ⟨x, hxW, rfl⟩
      exact e ▸ hh.mapsTo hq
    · rwa [hout' x hxW]
  have hGq : ∀ q ∈ U, q ∉ P.region → G (J q) = J q := fun q hq hqr => hout' _ (hout q hq hqr).2
  refine ⟨U, G ∘ J, η, hη, by linarith, hU, hreg, G.isOpenEmbedding.comp hj,
    fun q hq => hGO _ (hJO hq), ?_, fun y hy => ⟨?_, ?_⟩, fun q hq => ?_, fun p hp b z hb hz => ?_⟩
  · rw [image_comp, hJh.image_eq]
    exact hGW
  · have hw0 : ((y, (0 : ℝ)) : (S ∩ O : Set X) × ℝ) ∈ P.region :=
      ⟨le_rfl, (P.depth_nonneg_iff y).2 hy⟩
    rw [comp_apply, hgraph _ hw0 (.inl rfl), hJh hw0, hh.apply_zero y hy]
  · have hw1 : (y, P.depth y) ∈ P.region := ⟨(P.depth_nonneg_iff y).2 hy, le_rfl⟩
    rw [comp_apply, hgraph _ hw1 (.inr rfl), hJh hw1, hh.apply_depth y hy]
  · by_cases hqr : q ∈ P.region
    · exact ⟨fun _ => hqr.2, fun _ => hqr.1⟩
    · rw [comp_apply, hGq q hq hqr]
      exact hgood q hq
  · have hq : ((b, z) : ℝ × ℝ) ∈ B := ⟨abs_lt.1 (by linarith), abs_lt.1 (by linarith)⟩
    refine ⟨(hrU p hp (b, z) (by simp only; linarith) (by simp only; linarith)).1, ?_⟩
    obtain ⟨hz1, hz2⟩ := abs_lt.1 hz
    obtain ⟨hb1, hb2⟩ := abs_lt.1 hb
    refine hGeq (⟨p, hp⟩, ⟨(b, z), hq⟩) (heq _ ?_)
    show (g (b, z)).2 ≤ 0 ∨ (g (b, z)).1 ≤ (g (b, z)).2
    rw [(hg (b, z)).1, hgnear (b, z) (by simp only; linarith) (by simp only; linarith)]
    by_cases hz0 : z ≤ 0
    · exact .inl hz0
    · exact .inr (show b - 2 * η ≤ z by linarith [not_le.1 hz0])

end Pinch

end Crossing

end Canon

end
