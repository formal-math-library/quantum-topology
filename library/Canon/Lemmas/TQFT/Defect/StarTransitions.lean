/-
The change between two star charts.
-/
import Canon.Lemmas.TQFT.Defect.StarPieces

/-!
# The change between two star charts

Two star charts at a point of a line match pages with pages; the number of pages is the same, the
signs `ε α * η` of corresponding pages agree, and the cyclic order is kept or reversed according
to the change of the sign of the line.

* `IsStarChart.exists_pageMap`, `IsStarChart.exists_sectorMap`: pages and sectors are matched.
* `IsStarChart.card_eq`: the number of pages is the same.
* `IsStarChart.sign_eq`, `IsStarChart.order_eq`: signs and cyclic order.
-/

open Set Filter Topology TopologicalSpace SignedModel Metric Complex
open scoped Real

noncomputable section

universe u

namespace OrientedStratified.Stratification

open Book

variable {X : Type u} [TopologicalSpace X] {S : Stratification halfSpace 3 X}
  {e e' : OpenPartialHomeomorph X (SignedModel (halfSpace 3))} {x : X} {p p' : ℕ}
  {ε : Fin p → ℤˣ} {ε' : Fin p' → ℤˣ} {η η' : ℤˣ}

theorem Book.onPageAt_congr_wedge {p : ℕ} {m j : ℤ} {v : Fin 3 → ℝ}
    (h : InWedge p (pageAt p m) v) (hj : OnPageAt p j v) : OnPageAt p m v :=
  hj.congr (dvd_of_inWedge hj.1 h (by rw [← pageAt_add, add_sub_cancel]))

/-- The pages of one star chart lie on pages of the other. -/
theorem IsStarChart.exists_pageMap (h : S.IsStarChart ε η x e) (h' : S.IsStarChart ε' η' x e')
    (hp : 0 < p) : 0 < p' ∧ ∃ f : ℤ → ℤ, ∀ m, ∀ᶠ y in 𝓝 x,
      OnPageAt p m (coords e y) → OnPageAt p' (f m) (coords e' y) := by
  have key : ∀ m, 0 < p' ∧ ∃ j, ∀ᶠ y in 𝓝 x,
      OnPageAt p m (coords e y) → OnPageAt p' j (coords e' y) := by
    intro m
    obtain ⟨A, hA, hAm, hev⟩ := h.positive.exists_piece h.mem_axis
      (e'.open_source.mem_nhds h'.mem_source) (pageAt p m) (isPreconnected_singleton (x := (0 : ℝ)))
    have hsheet : ∀ a ∈ A, 0 < p' ∧ ∃ j, OnPageAt p' j (coords e' a) := by
      intro a ha
      obtain ⟨ha', hae, r, hr, s, rfl, heq⟩ := hAm a ha
      refine (h'.sheet_iff_page ha').1 ((h.sheet_iff_page hae).2 ⟨hp, m, ?_⟩)
      rw [heq, add_zero]
      exact onPageAt_polar hp m hr _
    obtain ⟨y₀, ⟨-, -, hy₀m⟩, hy₀⟩ := ((h.frequently_page hp m).and_eventually hev).exists
    have hy₀A : y₀ ∈ A := hy₀ _ hy₀m.re_pos 0 rfl (by rw [add_zero]; exact hy₀m.eq_polar)
    obtain ⟨hp', j, hj⟩ := hsheet y₀ hy₀A
    refine ⟨hp', j, ?_⟩
    have hK : IsPreconnected (coords e' '' A) := hA.image _ fun a ha =>
      (continuousAt_coords (hAm a ha).1).continuousWithinAt
    have hsub := subset_inWedge (p := p') (c := 0) hK (mem_image_of_mem _ hy₀A)
      (by rw [zero_add]; exact hj.1)
      (by
        rintro _ ⟨a, ha, rfl⟩
        obtain ⟨-, i, hi⟩ := hsheet a ha
        exact ⟨i, by rw [zero_add]; exact hi.1⟩)
    filter_upwards [hev] with y hy hym
    have hyA : y ∈ A := hy _ hym.re_pos 0 rfl (by rw [add_zero]; exact hym.eq_polar)
    obtain ⟨-, i, hi⟩ := hsheet y hyA
    exact onPageAt_congr_wedge (by simpa using hsub _ (mem_image_of_mem _ hyA)) hi
  refine ⟨(key 0).1, ?_⟩
  choose f hf using fun m => (key m).2
  exact ⟨f, hf⟩

/-- The sectors of one star chart lie in sectors of the other. -/
theorem IsStarChart.exists_sectorMap (h : S.IsStarChart ε η x e) (h' : S.IsStarChart ε' η' x e')
    (hp : 0 < p) (hp' : 0 < p') (k : ℤ) : ∃ j, ∀ᶠ y in 𝓝 x,
      InWedge p (sectorAt p k) (coords e y) → InWedge p' (sectorAt p' j) (coords e' y) := by
  obtain ⟨A, hA, hAm, hev⟩ := h.positive.exists_piece h.mem_axis
    (e'.open_source.mem_nhds h'.mem_source) (sectorAt p k)
    (isPreconnected_Ioo (a := -(π / p)) (b := π / p))
  have hsec : ∀ a ∈ A, ∃ j, InWedge p' (sectorAt p' j) (coords e' a) := by
    intro a ha
    obtain ⟨ha', hae, r, hr, s, hs, heq⟩ := hAm a ha
    have hb : a ∈ S.stratum 3 := h.bulk_of_inWedge hae (k := k) <| by
      rw [heq]
      exact inWedge_polar hr (abs_lt.2 hs)
    obtain ⟨h1, h2⟩ := (h'.bulk_iff_page ha').1 hb
    exact exists_sector hp' h1 (h2 hp')
  have hmemA : ∀ {y}, (∀ r > 0, ∀ s ∈ Ioo (-(π / p)) (π / p),
      coords e y = polar r (sectorAt p k + s) (coords e y 2) → y ∈ A) →
      InWedge p (sectorAt p k) (coords e y) → y ∈ A := fun hy hyk => by
    obtain ⟨r, hr, s, hs, heq⟩ := hyk.eq_polar
    exact hy r hr s hs heq
  obtain ⟨y₀, ⟨-, -, hy₀k⟩, hy₀⟩ := ((h.frequently_sector hp k).and_eventually hev).exists
  obtain ⟨j, hj⟩ := hsec y₀ (hmemA hy₀ hy₀k)
  have hshift : ∀ i, sectorAt p' i = sectorAt p' 0 + pageAt p' i := fun i => by
    rw [sectorAt_eq p' 0 i, sub_zero]
  have hK : IsPreconnected (coords e' '' A) := hA.image _ fun a ha =>
    (continuousAt_coords (hAm a ha).1).continuousWithinAt
  have hsub := subset_inWedge (p := p') (c := sectorAt p' 0) hK
    (mem_image_of_mem _ (hmemA hy₀ hy₀k)) (by rw [← hshift]; exact hj)
    (by
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨i, hi⟩ := hsec a ha
      exact ⟨i, by rw [← hshift]; exact hi⟩)
  refine ⟨j, ?_⟩
  filter_upwards [hev] with y hy hyk
  rw [hshift]
  exact hsub _ (mem_image_of_mem _ (hmemA hy hyk))

theorem IsStarChart.dvd_of_pageMap (h : S.IsStarChart ε η x e) (hp : 0 < p) {m m' j j' : ℤ}
    {e' : OpenPartialHomeomorph X (SignedModel (halfSpace 3))}
    (hm : ∀ᶠ y in 𝓝 x, OnPageAt p m (coords e y) → OnPageAt p' j (coords e' y))
    (hm' : ∀ᶠ y in 𝓝 x, OnPageAt p m' (coords e y) → OnPageAt p' j' (coords e' y))
    (hd : (p : ℤ) ∣ m' - m) : (p' : ℤ) ∣ j' - j := by
  obtain ⟨y, ⟨-, -, hy⟩, h1, h2⟩ := ((h.frequently_page hp m).and_eventually (hm.and hm')).exists
  exact (h1 hy).dvd (h2 (hy.congr hd))

/-- The pages of a star chart are matched injectively. -/
theorem IsStarChart.card_le (h : S.IsStarChart ε η x e) (h' : S.IsStarChart ε' η' x e')
    (hp : 0 < p) : p ≤ p' := by
  obtain ⟨hp', φ, hφ⟩ := h.exists_pageMap h' hp
  obtain ⟨-, ψ, hψ⟩ := h'.exists_pageMap h hp'
  have hback : ∀ m, (p : ℤ) ∣ ψ (φ m) - m := fun m => by
    obtain ⟨y, ⟨-, -, hy⟩, h1, h2⟩ :=
      ((h.frequently_page hp m).and_eventually ((hφ m).and (hψ (φ m)))).exists
    exact hy.dvd (h2 (h1 hy))
  let F : Fin p → Fin p' := fun α => index hp' (φ (α : ℤ))
  have hF : Function.Injective F := by
    intro α β hab
    have h1 : (p' : ℤ) ∣ φ β - φ α := by
      have ha := dvd_index_sub hp' (φ (α : ℤ))
      have hb := dvd_index_sub hp' (φ (β : ℤ))
      rw [show (index hp' (φ (α : ℤ)) : ℤ) = index hp' (φ (β : ℤ)) from
        congrArg (fun i : Fin p' => (i : ℤ)) hab]
        at ha
      simpa using dvd_sub ha hb
    have h2 : (p : ℤ) ∣ ψ (φ β) - ψ (φ α) :=
      h'.dvd_of_pageMap hp' (hψ _) (hψ _) h1
    have h3 : (p : ℤ) ∣ (β : ℤ) - α := by
      have := dvd_add (dvd_sub h2 (hback β)) (hback α)
      rwa [show ψ (φ β) - ψ (φ α) - (ψ (φ β) - β) + (ψ (φ α) - α) = (β : ℤ) - α by ring] at this
    have := index_congr hp h3
    rwa [index_natCast, index_natCast, eq_comm] at this
  simpa using Fintype.card_le_of_injective F hF

theorem IsStarChart.card_eq (h : S.IsStarChart ε η x e) (h' : S.IsStarChart ε' η' x e') :
    p = p' := by
  rcases Nat.eq_zero_or_pos p with hp | hp <;> rcases Nat.eq_zero_or_pos p' with hp' | hp'
  · omega
  · exact le_antisymm (by omega) (h'.card_le h hp')
  · exact le_antisymm (h.card_le h' hp) (by omega)
  · exact le_antisymm (h.card_le h' hp) (h'.card_le h hp')

/-- The height and the radius on a page as a linear map into space. -/
def pageEmb (φ : ℝ) : (Fin 2 → ℝ) →L[ℝ] Fin 3 → ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => polar (w 0) φ (w 1)
      map_add' := fun v w => by ext i; fin_cases i <;> simp [polar, add_mul]
      map_smul' := fun a v => by ext i; fin_cases i <;> simp [polar, mul_assoc] }

theorem pageEmb_apply (φ : ℝ) (w : Fin 2 → ℝ) : pageEmb φ w = polar (w 0) φ (w 1) :=
  rfl

/-- The radius and the height in the frame of the angle `φ`. -/
def frame (φ : ℝ) (v : Fin 3 → ℝ) : Fin 2 → ℝ :=
  ![(rot φ v).re, v 2]

theorem continuous_frame (φ : ℝ) : Continuous (frame φ) := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [frame, rot] <;> fun_prop

theorem pageCoords_index {p : ℕ} (hp : 0 < p) (m : ℤ) (v : Fin 3 → ℝ) :
    pageCoords (index hp m) v = frame (pageAt p m) v := by
  rw [pageCoords_eq, frame, rot_pageAt_congr (dvd_index_sub hp m)]

theorem frame_polar (φ r z : ℝ) : frame φ (polar r φ z) = ![r, z] := by
  have h := rot_polar φ r 0 z
  rw [add_zero] at h
  rw [frame, h, polar_two]
  simp

theorem IsStarChart.sheet_coords_frame (h : S.IsStarChart ε η x e) (hp : 0 < p) {m : ℤ} {y : X}
    (hy : y ∈ e.source) (hm : OnPageAt p m (coords e y)) :
    S.HasCoordinates 2 (ε (index hp m)) (fun z => frame (pageAt p m) (coords e z)) y :=
  (h.sheet_coords y hy _ (hm.onPage hp)).congr
    (Eventually.of_forall fun _ _ => (pageCoords_index hp m _).symm)

/-- Matched pages have the same sign after multiplication with the sign of the line. -/
theorem IsStarChart.sign_eq (h : S.IsStarChart ε η x e) (h' : S.IsStarChart ε' η' x e')
    (hpos : 0 < coords e x 2) (hp : 0 < p) (hp' : 0 < p') {m j : ℤ}
    (hmj : ∀ᶠ y in 𝓝 x, OnPageAt p m (coords e y) → OnPageAt p' j (coords e' y)) :
    ε' (index hp' j) * η' = ε (index hp m) * η := by
  obtain ⟨hpos', g₁, hg₁, hg₁e⟩ := exists_transition h.positive h'.positive hpos
  obtain ⟨δ, hδ, l, hl, hle, hev⟩ := h.positive.exists_lift
  set c := coords e x with hc
  have hlx : l c = x := hev.self_of_nhds.2
  have hin : ∀ᶠ v in 𝓝 c, v ∈ ball c δ ∩ halfSpace 3 :=
    inter_mem (ball_mem_nhds _ hδ)
      (mem_of_superset (isOpen_interior.mem_nhds (mem_interior_halfSpace.2 hpos)) interior_subset)
  have hlc : ContinuousAt l c := hl.continuousAt hin
  have hl_tendsto : Tendsto l (𝓝 c) (𝓝 x) := by simpa [hlx] using hlc.tendsto
  have hgood : ∀ᶠ y in 𝓝 x, y ∈ e.source ∧ y ∈ e'.source ∧ 0 < coords e' y 2 ∧
      (OnPageAt p m (coords e y) → OnPageAt p' j (coords e' y)) := by
    filter_upwards [e.open_source.mem_nhds h.mem_source, e'.open_source.mem_nhds h'.mem_source,
      (continuousAt_coords h'.mem_source).eventually
        ((isOpen_lt continuous_const (continuous_apply 2)).mem_nhds hpos'), hmj] with y a b c d
    exact ⟨a, b, c, d⟩
  let φ := pageAt p m
  let ψ := pageAt p' j
  let a : Fin 2 → ℝ := ![0, c 2]
  have hca : pageEmb φ a = c := by
    ext i
    fin_cases i <;> simp [a, pageEmb_apply, polar, hc, h.mem_axis.1, h.mem_axis.2]
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 <|
    ((pageEmb φ).continuous.tendsto' a c hca).eventually (hin.and (hl_tendsto.eventually hgood))
  let k : (Fin 2 → ℝ) → Fin 2 → ℝ := fun w => frame ψ (coords e' (l (pageEmb φ w)))
  have haxis : ∀ w ∈ ball a ρ, w 0 = 0 →
      coords e' (l (pageEmb φ w)) 0 = 0 ∧ coords e' (l (pageEmb φ w)) 1 = 0 := by
    intro w hw h0
    obtain ⟨hwin, h1, h2, -, -⟩ := hball w hw
    refine (h'.line_iff _ h2).1 ((h.line_iff _ h1).2 ?_)
    rw [(hle _ hwin).2]
    simp [pageEmb_apply, polar, h0]
  have hpage : ∀ w ∈ ball a ρ, 0 < w 0 → OnPageAt p' j (coords e' (l (pageEmb φ w))) := by
    intro w hw h0
    obtain ⟨hwin, -, -, -, h4⟩ := hball w hw
    refine h4 ?_
    rw [(hle _ hwin).2, pageEmb_apply]
    exact onPageAt_polar hp m h0 _
  have hform : ∀ w ∈ ball a ρ, 0 ≤ w 0 → coords e' (l (pageEmb φ w)) =
      polar (k w 0) ψ (k w 1) := by
    intro w hw h0
    rcases h0.eq_or_lt with h0 | h0
    · obtain ⟨h5, h6⟩ := haxis w hw h0.symm
      ext i
      fin_cases i <;> simp [k, frame, polar, rot_eq_zero ⟨h5, h6⟩, h5, h6]
    · exact (hpage w hw h0).eq_polar
  have hkinj : InjOn k (ball a ρ ∩ {w | 0 ≤ w 0}) := by
    rintro w ⟨hw, hw0⟩ w' ⟨hw', hw0'⟩ heq
    obtain ⟨hwin, -, h2, -, -⟩ := hball w hw
    obtain ⟨hwin', -, h2', -, -⟩ := hball w' hw'
    have h5 : l (pageEmb φ w) = l (pageEmb φ w') :=
      h'.positive.eq_of_coords h2 h2' (by rw [hform w hw hw0, hform w' hw' hw0', heq])
    have h6 : pageEmb φ w = pageEmb φ w' := by
      rw [← (hle _ hwin).2, ← (hle _ hwin').2, h5]
    have h7 := congrArg (frame φ) h6
    rw [pageEmb_apply, pageEmb_apply, frame_polar, frame_polar] at h7
    ext i
    fin_cases i
    · simpa using congrFun h7 0
    · simpa using congrFun h7 1
  have hkc : ContinuousOn k (ball a ρ ∩ {w | 0 ≤ w 0}) := by
    intro w hw
    obtain ⟨hwin, -, h2, -, -⟩ := hball w hw.1
    have hl' : ContinuousWithinAt (fun v => l (pageEmb φ v)) (ball a ρ ∩ {w | 0 ≤ w 0}) w :=
      (hl _ hwin).comp (pageEmb φ).continuous.continuousWithinAt fun v hv => (hball v hv.1).1
    have hc' : ContinuousAt (fun z => frame ψ (coords e' z)) ((fun v => l (pageEmb φ v)) w) :=
      (continuous_frame ψ).continuousAt.comp (continuousAt_coords h2)
    exact ContinuousAt.comp_continuousWithinAt (f := fun v => l (pageEmb φ v))
      (g := fun z => frame ψ (coords e' z)) hc' hl'
  -- the derivative along the line
  obtain ⟨g, A, hgA, hA, hge⟩ := ((h.line_coords x h.mem_source h.mem_stratum_one)).exists_transition
    (h'.line_coords x h'.mem_source h'.mem_stratum_one)
  have hb : HasDerivAt (fun s => k ![0, s] 1) (A ![1] 0) (a 1) := by
    have h1 : HasDerivAt (fun s : ℝ => g ![s] 0) (A ![1] 0) (c 2) := by
      have hlin : HasDerivAt (fun s : ℝ => (![s] : Fin 1 → ℝ)) ![1] (c 2) := by
        refine hasDerivAt_pi.2 fun i => ?_
        fin_cases i
        exact hasDerivAt_id' (c 2)
      exact hasDerivAt_pi.1 (hgA.comp_hasDerivAt (c 2) hlin) 0
    refine h1.congr_of_eventuallyEq ?_
    have ht : Tendsto (fun s : ℝ => pageEmb φ ![0, s]) (𝓝 (a 1)) (𝓝 c) := by
      have : Continuous fun s : ℝ => pageEmb φ ![0, s] := by fun_prop
      exact this.tendsto' _ _ hca
    filter_upwards [ht.eventually (hin.and (hl_tendsto.eventually
      (hge.and (e.open_source.mem_nhds h.mem_source))))] with s hs
    obtain ⟨hwin, h1, h2⟩ := hs
    have hcs := (hle _ hwin).2
    have hline : l (pageEmb φ ![0, s]) ∈ S.stratum 1 :=
      (h.line_iff _ h2).2 (by rw [hcs]; simp [pageEmb_apply, polar])
    have h3 := congrFun (h1 hline) 0
    rw [hcs, pageEmb_apply] at h3
    simp [polar_two] at h3
    simp [k, frame, pageEmb_apply, h3]
  have hdet1 : A.det = A ![1] 0 := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', Matrix.det_fin_one]
    have h1 : (Pi.single 0 1 : Fin 1 → ℝ) = ![1] := by
      ext i
      fin_cases i
      simp
    simp [LinearMap.toMatrix'_apply, h1]
  rw [hdet1] at hA
  have hb0 : A ![1] 0 ≠ 0 := fun h0 => by simp [h0] at hA
  have key := HalfPlane.eventually_det_mul_pos (a := a) (by simp [a]) hρ hkc hkinj
    (fun w hw h0 => by simp [k, frame, rot_eq_zero (haxis w hw h0)])
    (fun w hw h0 => by simpa [k, frame] using (hpage w hw h0).re_pos) hb hb0
  -- a point of the page near the axis
  obtain ⟨w, hwpos, hwkey, hwball⟩ : ∃ w : Fin 2 → ℝ, 0 < w 0 ∧ (∀ L : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ,
      0 < w 0 → HasFDerivAt k L w → L.det ≠ 0 → 0 < L.det * A ![1] 0) ∧ w ∈ ball a ρ := by
    have ht : Tendsto (fun t : ℝ => (![t, c 2] : Fin 2 → ℝ)) (𝓝[>] 0) (𝓝 a) :=
      ((by fun_prop : Continuous fun t : ℝ => (![t, c 2] : Fin 2 → ℝ)).tendsto' 0 _ rfl).mono_left
        nhdsWithin_le_nhds
    have hfr : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t, ht0, h1, h2⟩ :=
      (hfr.and (ht.eventually (key.and (ball_mem_nhds _ hρ)))).exists
    exact ⟨![t, c 2], by simpa using ht0, h1, h2⟩
  obtain ⟨hwin, h1, h2, -, -⟩ := hball w hwball
  set y := l (pageEmb φ w) with hy
  have hym : OnPageAt p m (coords e y) := by
    rw [(hle _ hwin).2, pageEmb_apply]
    exact onPageAt_polar hp m hwpos _
  obtain ⟨g₂, B, hg₂, hB, hg₂e⟩ := (h.sheet_coords_frame hp h1 hym).exists_transition
    (h'.sheet_coords_frame hp' h2 (hpage w hwball hwpos))
  have hq : frame φ (coords e y) = w := by
    rw [(hle _ hwin).2, pageEmb_apply, frame_polar]
    ext i
    fin_cases i <;> rfl
  rw [hq] at hg₂
  have hk : HasFDerivAt k B w := by
    refine hg₂.congr_of_eventuallyEq ?_
    have hlw : Tendsto (fun v => l (pageEmb φ v)) (𝓝 w) (𝓝 y) :=
      ((hl.comp (pageEmb φ).continuous.continuousOn fun v hv => (hball v hv).1).continuousAt
        (isOpen_ball.mem_nhds hwball)).tendsto
    filter_upwards [hlw.eventually hg₂e, isOpen_ball.mem_nhds hwball,
      (isOpen_lt continuous_const (continuous_apply 0)).mem_nhds hwpos] with v hv hvb hv0
    obtain ⟨hvin, hv1, -, -, -⟩ := hball v hvb
    have hvm : OnPageAt p m (coords e (l (pageEmb φ v))) := by
      rw [(hle _ hvin).2, pageEmb_apply]
      exact onPageAt_polar hp m hv0 _
    have := hv ((h.sheet_iff_page hv1).2 ⟨hp, m, hvm⟩)
    have hvq : frame φ (coords e (l (pageEmb φ v))) = v := by
      rw [(hle _ hvin).2, pageEmb_apply, frame_polar]
      ext i
      fin_cases i <;> rfl
    rw [hvq] at this
    exact this.symm
  have hB0 : B.det ≠ 0 := fun h0 => by simp [h0] at hB
  have h3 := hwkey B hwpos hk hB0
  -- compare the signs
  rcases Int.units_eq_one_or (ε (index hp m)) with hε | hε <;>
    rcases Int.units_eq_one_or (ε' (index hp' j)) with hε' | hε' <;>
    rcases Int.units_eq_one_or η with hη | hη <;>
    rcases Int.units_eq_one_or η' with hη' | hη' <;>
    simp only [hε, hε', hη, hη', SignedModel.sign, mul_one, one_mul, mul_neg, neg_mul,
      neg_neg, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg] at hA hB ⊢ <;>
    nlinarith

/-- Above the middle of a page lies the sector after it. -/
theorem Book.inWedge_next {p : ℕ} {m : ℤ} {v : Fin 3 → ℝ} (h : InWedge p (pageAt p m) v)
    (him : 0 < (rot (pageAt p m) v).im) : InWedge p (sectorAt p m) v := by
  have ha : 0 < arg (rot (pageAt p m) v) :=
    lt_of_le_of_ne (arg_nonneg_iff.2 him.le) fun h0 =>
      him.ne' (arg_eq_zero_iff.1 h0.symm).2
  rw [Book.eq_polar (pageAt p m) v,
    show pageAt p m + arg (rot (pageAt p m) v) = sectorAt p m + (arg (rot (pageAt p m) v) - π / p) by
      rw [sectorAt]; ring]
  exact inWedge_polar (norm_pos_iff.2 h.1) (abs_lt.2 ⟨by linarith, by linarith [abs_lt.1 h.2]⟩)

/-- Below the middle of a page lies the sector before it. -/
theorem Book.inWedge_prev {p : ℕ} {m : ℤ} {v : Fin 3 → ℝ} (h : InWedge p (pageAt p m) v)
    (him : (rot (pageAt p m) v).im < 0) : InWedge p (sectorAt p (m - 1)) v := by
  have ha : arg (rot (pageAt p m) v) < 0 := arg_neg_iff.2 him
  rw [Book.eq_polar (pageAt p m) v,
    show pageAt p m + arg (rot (pageAt p m) v) =
      sectorAt p (m - 1) + (arg (rot (pageAt p m) v) + π / p) by
      rw [sectorAt, pageAt, pageAt]; push_cast; ring]
  exact inWedge_polar (norm_pos_iff.2 h.1)
    (abs_lt.2 ⟨by linarith [abs_lt.1 h.2], by linarith⟩)

/-- Points of the sectors on both sides of a page point are as near as wanted. -/
theorem Book.frequently_beside {p : ℕ} {m : ℤ} {v : Fin 3 → ℝ} (h : OnPageAt p m v) {s : ℝ}
    (hs : s ≠ 0) : ∃ᶠ w in 𝓝 v, 0 < s * (rot (pageAt p m) w).im := by
  have hf : Tendsto (fun t : ℝ => polar (rot (pageAt p m) v).re (pageAt p m + s * t) (v 2))
      (𝓝[>] 0) (𝓝 v) :=
    ((continuous_polar.comp (g := fun q : ℝ × ℝ × ℝ => polar q.1 q.2.1 q.2.2)
      (f := fun t : ℝ => ((rot (pageAt p m) v).re, pageAt p m + s * t, v 2)) (by fun_prop)).tendsto'
        0 v (by
          show polar _ (pageAt p m + s * 0) _ = v
          rw [mul_zero, add_zero]
          exact h.eq_polar.symm)).mono_left nhdsWithin_le_nhds
  refine hf.frequently (Eventually.frequently ?_)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, |s * t| < π :=
    nhdsWithin_le_nhds (((by fun_prop : Continuous fun t : ℝ => |s * t|).tendsto' 0 0
      (by simp)).eventually (gt_mem_nhds Real.pi_pos))
  filter_upwards [hev, self_mem_nhdsWithin] with t ht ht0
  have ht0 : (0 : ℝ) < t := ht0
  rw [rot_polar]
  show 0 < s * ((rot (pageAt p m) v).re * Real.sin (s * t))
  rcases hs.lt_or_gt with hs | hs
  · nlinarith [Real.sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_neg_of_pos hs ht0) (abs_lt.1 ht).1,
      h.re_pos, mul_pos (neg_pos.2 hs) h.re_pos]
  · nlinarith [Real.sin_pos_of_pos_of_lt_pi (mul_pos hs ht0) (abs_lt.1 ht).2, h.re_pos,
      mul_pos hs h.re_pos]

theorem toWall_tail_eq (c : ℝ) (v : Fin 3 → ℝ) : Fin.tail (toWall c v) = frame c v := by
  rw [frame, ← toWall_tail]
  ext i
  fin_cases i <;> rfl

/-- Next to a matched pair of pages the two charts see the same sides if the sign of the line is
kept and opposite sides otherwise. -/
theorem IsStarChart.eventually_side (h : S.IsStarChart ε η x e) (h' : S.IsStarChart ε' η' x e')
    (hp : 0 < p) (hp' : 0 < p') {m j : ℤ} {y : X} (hy : y ∈ e.source) (hy' : y ∈ e'.source)
    (hpos : 0 < coords e y 2) (hym : OnPageAt p m (coords e y))
    (hyj : OnPageAt p' j (coords e' y)) (hsign : ε' (index hp' j) * η' = ε (index hp m) * η) :
    ∀ᶠ z in 𝓝 y, (rot (pageAt p m) (coords e z)).im ≠ 0 →
      0 < sign (η * η') * ((rot (pageAt p m) (coords e z)).im *
        (rot (pageAt p' j) (coords e' z)).im) := by
  obtain ⟨hpos', g, hg, hge⟩ := Stratification.exists_transition
    (⟨h.positive.1, hy, h.positive.2.2⟩ : S.IsPositiveChart y e)
    (⟨h'.positive.1, hy', h'.positive.2.2⟩ : S.IsPositiveChart y e') hpos
  obtain ⟨g₂, B, hg₂, hB, hg₂e⟩ := (h.sheet_coords_frame hp hy hym).exists_transition
    (h'.sheet_coords_frame hp' hy' hyj)
  rw [show ε (index hp m) * ε' (index hp' j) = η * η' by
    rcases Int.units_eq_one_or (ε (index hp m)) with hε | hε <;>
      rcases Int.units_eq_one_or (ε' (index hp' j)) with hε' | hε' <;>
      rcases Int.units_eq_one_or η with hη | hη <;>
      rcases Int.units_eq_one_or η' with hη' | hη' <;> simp_all] at hB
  set Q := toWall (pageAt p m) with hQ
  set Q' := toWall (pageAt p' j) with hQ'
  set v := coords e y with hv
  let G : (Fin 3 → ℝ) → Fin 3 → ℝ := fun u => Q' (g (Q.symm u))
  have hG : IsOrientationPreservingAt G (Q v) := by
    have hd : 0 < (Q.symm : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ).det := by
      have h1 : (Q : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ).det *
          (Q.symm : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ).det = 1 := by
        rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ← LinearMap.det_comp,
          show ((Q : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] _) ∘ₗ
            ((Q.symm : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] _) = LinearMap.id from
            LinearMap.ext fun u => Q.apply_symm_apply u, LinearMap.det_id]
      rw [hQ, det_toWall, one_mul] at h1
      rw [hQ, h1]
      exact one_pos
    have h1 := IsOrientationPreservingAt.comp (g := (Q.symm : (Fin 3 → ℝ) → Fin 3 → ℝ)) (k := g)
      (x := Q v) (by simpa using hg)
      ((Q.symm : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ).isOrientationPreservingAt_of_det_pos hd (Q v))
    exact IsOrientationPreservingAt.comp (g := g ∘ Q.symm) (k := Q')
      ((Q' : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ).isOrientationPreservingAt_of_det_pos
        (by rw [det_toWall]; exact one_pos) _) h1
  have hmap : map (fun z => Q (coords e z)) (𝓝 y) = 𝓝 (Q v) := by
    rw [show (fun z => Q (coords e z)) = Q.toHomeomorph ∘ coords e from rfl, ← Filter.map_map,
      map_coords_of_pos hy hpos, Homeomorph.map_nhds_eq]
    rfl
  have key : ∀ {P : (Fin 3 → ℝ) → Prop},
      (∀ᶠ u in 𝓝 (Q v), P u) ↔ ∀ᶠ z in 𝓝 y, P (Q (coords e z)) := by
    intro P
    rw [← hmap, eventually_map]
  have hGe : ∀ᶠ z in 𝓝 y, G (Q (coords e z)) = Q' (coords e' z) := by
    filter_upwards [hge] with z hz
    simp [G, hz]
  have hmapG : 𝓝 (G (Q v)) ≤ map G (𝓝 (Q v)) := by
    rw [hGe.self_of_nhds, ← hmap, Filter.map_map]
    refine le_of_eq (.trans ?_ (map_congr (hGe.mono fun z hz => hz.symm)))
    rw [show (fun z => Q' (coords e' z)) = Q'.toHomeomorph ∘ coords e' from rfl, ← Filter.map_map,
      map_coords_of_pos hy' hpos', Homeomorph.map_nhds_eq]
    rfl
  have hnear : ∀ᶠ z in 𝓝 y, z ∈ e.source ∧ z ∈ e'.source ∧
      InWedge p (pageAt p m) (coords e z) ∧ InWedge p' (pageAt p' j) (coords e' z) := by
    filter_upwards [e.open_source.mem_nhds hy, e'.open_source.mem_nhds hy',
      (continuousAt_coords hy).eventually ((isOpen_inWedge p _).mem_nhds hym.1),
      (continuousAt_coords hy').eventually ((isOpen_inWedge p' _).mem_nhds hyj.1)] with z a b c d
    exact ⟨a, b, c, d⟩
  have hpage : ∀ᶠ z in 𝓝 y,
      ((rot (pageAt p m) (coords e z)).im = 0 ↔ z ∈ S.stratum 2) ∧
      ((rot (pageAt p' j) (coords e' z)).im = 0 ↔ z ∈ S.stratum 2) := by
    filter_upwards [hnear] with z hz
    obtain ⟨h1, h2, h3, h4⟩ := hz
    exact ⟨⟨fun h0 => (h.sheet_iff_page h1).2 ⟨hp, m, h3, h0⟩, fun h0 =>
        let ⟨_, i, hi⟩ := (h.sheet_iff_page h1).1 h0
        (onPageAt_congr_wedge h3 hi).2⟩,
      ⟨fun h0 => (h'.sheet_iff_page h2).2 ⟨hp', j, h4, h0⟩, fun h0 =>
        let ⟨_, i, hi⟩ := (h'.sheet_iff_page h2).1 h0
        (onPageAt_congr_wedge h4 hi).2⟩⟩
  have hplane : ∀ᶠ u in 𝓝 (Q v), G u 0 = 0 ↔ u 0 = 0 := key.2 <| by
    filter_upwards [hGe, hpage] with z hz hzp
    rw [hz, hQ, hQ', toWall_apply_zero, toWall_apply_zero, neg_eq_zero, neg_eq_zero]
    exact hzp.2.trans hzp.1.symm
  have htail : ∀ᶠ u in 𝓝 (Q v), u 0 = 0 → Fin.tail (G u) = g₂ (Fin.tail u) := key.2 <| by
    filter_upwards [hGe, hpage, hg₂e] with z hz hzp hz₂ h0
    rw [hQ, toWall_apply_zero, neg_eq_zero] at h0
    rw [hz, hQ, hQ', toWall_tail_eq, toWall_tail_eq, hz₂ (hzp.1.1 h0)]
  have hB0 : B.det ≠ 0 := fun h0 => by simp [h0] at hB
  have := key.1 (hG.eventually_side hmapG (by rw [hQ, toWall_apply_zero, hym.2, neg_zero]) hplane
    (by rw [hQ, toWall_tail_eq]; exact hg₂) hB0 htail)
  filter_upwards [this, hGe] with z hz hz' h0
  have h5 := hz (by rw [hQ, toWall_apply_zero]; simpa using h0)
  rw [hz', hQ, hQ', toWall_apply_zero, toWall_apply_zero] at h5
  rcases Int.units_eq_one_or (η * η') with hτ | hτ <;>
    simp only [hτ, SignedModel.sign, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg,
      one_mul, neg_mul] at hB ⊢ <;> nlinarith

/-- The cyclic order of the pages is kept when the sign of the line is, and reversed otherwise. -/
theorem IsStarChart.order_eq (h : S.IsStarChart ε η x e) (h' : S.IsStarChart ε' η' x e')
    (hpos : 0 < coords e x 2) (hp : 0 < p) (hp' : 0 < p') {f : ℤ → ℤ}
    (hf : ∀ m, ∀ᶠ y in 𝓝 x, OnPageAt p m (coords e y) → OnPageAt p' (f m) (coords e' y)) (m : ℤ) :
    (p' : ℤ) ∣ f m - f 0 - (η * η' : ℤˣ) * m := by
  choose s hs using fun k => h.exists_sectorMap h' hp hp' k
  set τ := η * η' with hτ
  -- the sectors on the two sides of page `m`
  have key : ∀ m, (τ = 1 → (p' : ℤ) ∣ s m - f m ∧ (p' : ℤ) ∣ s (m - 1) - (f m - 1)) ∧
      (τ = -1 → (p' : ℤ) ∣ s m - (f m - 1) ∧ (p' : ℤ) ∣ s (m - 1) - f m) := by
    intro m
    obtain ⟨y, ⟨hy, hypos, hym⟩, hyj, hy', hsec⟩ := ((h.frequently_page hp m).and_eventually
      ((hf m).and (Filter.Eventually.and (e'.open_source.mem_nhds h'.mem_source)
        ((hs m).and (hs (m - 1))).eventually_nhds))).exists
    have hside := h.eventually_side h' hp hp' hy hy' hypos hym (hyj hym)
      (h.sign_eq h' hpos hp hp' (hf m))
    have hwedge := ((continuousAt_coords hy).eventually ((isOpen_inWedge p _).mem_nhds hym.1)).and
      ((continuousAt_coords hy').eventually ((isOpen_inWedge p' _).mem_nhds (hyj hym).1))
    have beside : ∀ t : ℝ, t ≠ 0 → ∃ z, 0 < t * (rot (pageAt p m) (coords e z)).im ∧
        InWedge p (pageAt p m) (coords e z) ∧ InWedge p' (pageAt p' (f m)) (coords e' z) ∧
        0 < sign τ * ((rot (pageAt p m) (coords e z)).im *
          (rot (pageAt p' (f m)) (coords e' z)).im) ∧
        (InWedge p (sectorAt p m) (coords e z) → InWedge p' (sectorAt p' (s m)) (coords e' z)) ∧
        (InWedge p (sectorAt p (m - 1)) (coords e z) →
          InWedge p' (sectorAt p' (s (m - 1))) (coords e' z)) := by
      intro t ht
      have h1 := frequently_beside hym ht
      rw [← map_coords_of_pos hy hypos, frequently_map] at h1
      obtain ⟨z, hz, ⟨h2, h3⟩, h4, h5, h6⟩ :=
        (h1.and_eventually (hwedge.and (hside.and hsec))).exists
      exact ⟨z, hz, h2, h3, h4 (fun h0 => by simp [h0] at hz), h5, h6⟩
    obtain ⟨z, hz, z1, z2, z3, z4, -⟩ := beside 1 one_ne_zero
    obtain ⟨w, hw, w1, w2, w3, -, w4⟩ := beside (-1) (by norm_num)
    rw [one_mul] at hz
    rw [neg_one_mul, neg_pos] at hw
    have hzs := z4 (inWedge_next z1 hz)
    have hws := w4 (inWedge_prev w1 hw)
    have same : ∀ {a b : ℤ} {v : Fin 3 → ℝ}, InWedge p' (sectorAt p' a) v →
        InWedge p' (sectorAt p' b) v → (p' : ℤ) ∣ a - b :=
      fun ha hb => dvd_of_inWedge hb ha (sectorAt_eq p' _ _)
    constructor <;> intro hτ1 <;>
      simp only [hτ1, SignedModel.sign, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg,
        one_mul, neg_mul, neg_pos] at z3 w3
    · exact ⟨same hzs (inWedge_next z2 (by nlinarith)),
        same hws (inWedge_prev w2 (by nlinarith))⟩
    · exact ⟨same hzs (inWedge_prev z2 (by nlinarith)),
        same hws (inWedge_next w2 (by nlinarith))⟩
  have step : ∀ m, (p' : ℤ) ∣ f (m + 1) - f m - (τ : ℤ) := by
    intro m
    rcases Int.units_eq_one_or τ with h1 | h1
    · have a := ((key m).1 h1).1
      have b := ((key (m + 1)).1 h1).2
      rw [add_sub_cancel_right] at b
      have := dvd_sub a b
      rwa [show s m - f m - (s m - (f (m + 1) - 1)) = f (m + 1) - f m - (τ : ℤ) by
        rw [h1, Units.val_one]; ring] at this
    · have a := ((key m).2 h1).1
      have b := ((key (m + 1)).2 h1).2
      rw [add_sub_cancel_right] at b
      have := dvd_sub a b
      rwa [show s m - (f m - 1) - (s m - f (m + 1)) = f (m + 1) - f m - (τ : ℤ) by
        rw [h1, Units.val_neg, Units.val_one]; ring] at this
  induction m using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have := dvd_add ih (step i)
    rwa [show f i - f 0 - (τ : ℤ) * i + (f (i + 1) - f i - τ) =
      f (i + 1) - f 0 - (τ : ℤ) * (i + 1) by ring] at this
  | pred i ih =>
    have h1 := step (-(i : ℤ) - 1)
    rw [sub_add_cancel] at h1
    have := dvd_sub ih h1
    rwa [show f (-i) - f 0 - (τ : ℤ) * -i - (f (-i) - f (-i - 1) - τ) =
      f (-i - 1) - f 0 - (τ : ℤ) * (-i - 1) by ring] at this

end OrientedStratified.Stratification
