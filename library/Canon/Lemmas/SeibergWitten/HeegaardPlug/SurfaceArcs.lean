/-
The arcs of the surface of a disc, and their limits at its ends.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ChartForms
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineChart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NarrowLimit
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestingArcs
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ShortSurface

/-!
# The arcs of the surface of a disc

At each time the surface of a holomorphic disc consists of arcs: in the pages, along the lines
behind them, and on the axes of the handles, if we leave out the points near the basepoint. At the
ends of the disc the arcs come to rest. So small motions take them to each other there.

## Main definition

* `SeibergWitten.HeegaardPlug.AlignedField.arcs`: the arcs.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.exists_isSmallMotion_arcs`: the motions.
-/

open Complex Filter FloerAnalysis Function HeegaardFloer Manifold Metric Set SymmetricProductSpace
open SeibergWitten.VortexSurface Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The lines that a moving field follows come to rest. -/
theorem IsGuide.exists_hasExpLimit {σ K κ ℓ η μ d D ς : ℝ} {ν : ℂ × ℝ → ℂ} {h : ℝ → ℝ}
    {ξ : ℝ × ℝ → ℂ} {V : ℝ × ℂ × ℝ → ℂ × ℝ} (hξ : IsGuide σ K κ ℓ η μ d D ν h ξ V) (hκ : 0 < κ)
    (hς : ς = 1 ∨ ς = -1) : ∃ L : ℝ → ℂ, ∀ J ⊆ Ioo (-ℓ) D,
      HasExpLimit κ ς (Ioo (-ℓ) D) J ξ fun x => L x.2 := by
  refine HasExpLimit.exists_limit isOpen_Ioo hκ hς hξ.contDiffOn_curve fun N => ⟨fun k _ => ?_⟩
  obtain ⟨C, hC⟩ := hξ.exists_norm_le k
  refine ⟨C, fun x hx => (hC x.1 x.2 hx.2).trans_eq ?_⟩
  have h1 : |x.1| = ς * x.1 := by
    have h1 := hx.1
    rcases hς with rfl | rfl
    · rw [one_mul] at h1 ⊢
      exact abs_of_nonneg h1
    · rw [neg_one_mul] at h1 ⊢
      exact abs_of_nonpos (neg_nonneg.1 h1)
  rw [h1, neg_mul]

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- **The arcs in the pages** come to rest at the ends of a disc. -/
private theorem isArcFamily_pages [RiemannSurface S] (F : PlugField o ι a b c thin T L)
    {κ₀ κ ς R : ℝ} (hς : ς = 1 ∨ ς = -1) (hκ : 0 < κ) (hκ₀ : κ ≤ κ₀) {θ : ℝ → ℝ} {b' : ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hθR : ∀ t, R < ς * θ t) (hθb : ∀ t, b' ≤ ς * t → θ t = t)
    (hθ0 : ∀ t, ς * t < 1 → θ t = θ 0) (hε : ε ∈ Ioo 0 (1 / 2)) {p : Fin g → S} {U : Set S}
    {W : Fin g → Set S} {Q : Fin g → ℝ × ℝ → S}
    (hW : ∀ i, IsOpen (W i) ∧ p i ∈ W i ∧ W i ⊆ U ∩ (chartAt ℂ (p i)).source)
    (hd : Pairwise (Disjoint on W)) (hU : c.symm 0 ∉ U)
    (hQ : ∀ x : ℝ × ℝ, R < ς * x.1 → x.2 ∈ Icc (1 + ε) (2 - ε) → ∀ i, Q i x ∈ W i)
    (hQ' : ∀ i, ∀ κ ≤ κ₀, ∀ N, ContDiffOn ℝ ∞ (fun x => chartAt ℂ (p i) (Q i x))
        ({t | R < ς * t} ×ˢ Ioo (1 + ε) (2 - ε)) ∧
      DerivBoundOn N (fun x => Real.exp (-(κ * (ς * x.1))))
        (fun x => chartAt ℂ (p i) (Q i x) - chartAt ℂ (p i) (p i))
        ({t | R < ς * t} ×ˢ Ioo (1 + ε) (2 - ε))) :
    IsArcFamily κ ς (fun i q => F.page (lineChart (p i) 0 q))
      (fun i => (lineChart (p i) 0).source ∩ lineChart (p i) 0 ⁻¹' W i ×ˢ Ioo (1 + ε) (2 - ε))
      (fun i x => chartAt ℂ (p i) (Q i (θ x.1, x.2)) - chartAt ℂ (p i) (p i)) fun _ _ => 0 := by
  have hF {i : Fin g} {q : S × ℝ} (hq : q ∈ W i ×ˢ Ioo (1 + ε) (2 - ε)) : q ∈ F.page.source :=
    PlugField.mem_page_source_of_mem_Ioo (fun h => hU (h ▸ ((hW i).2.2 hq.1).1))
      ⟨by linarith [hq.2.1, hε.1], by linarith [hq.2.2, hε.1]⟩
  have hmem {i : Fin g} {x : S} (hx : x ∈ W i) {t : ℝ} (ht : t ∈ Ioo (1 + ε) (2 - ε)) :
      (chartAt ℂ (p i) x - chartAt ℂ (p i) (p i), t) ∈ (lineChart (p i) 0).source ∩
        lineChart (p i) 0 ⁻¹' W i ×ˢ Ioo (1 + ε) (2 - ε) := by
    have h1 := ((hW i).2.2 hx).2
    refine ⟨mem_lineChart_source.2 ?_, ?_⟩
    · simpa using (chartAt ℂ (p i)).map_source h1
    · rw [mem_preimage, lineChart_apply, add_sub_cancel, zero_add, (chartAt ℂ (p i)).left_inv h1]
      exact ⟨hx, ht⟩
  have hsnd (i : Fin g) : Prod.snd '' ((lineChart (p i) 0).source ∩
      lineChart (p i) 0 ⁻¹' W i ×ˢ Ioo (1 + ε) (2 - ε)) = Ioo (1 + ε) (2 - ε) := by
    refine subset_antisymm ?_ fun t ht => ⟨_, hmem (hW i).2.1 ht, rfl⟩
    rintro _ ⟨q, hq, rfl⟩
    simpa [lineChart_apply] using hq.2.2
  constructor
  · exact fun i => (lineChart (p i) 0).isOpen_inter_preimage ((hW i).1.prod isOpen_Ioo)
  · exact fun i q hq => (isSmoothChart_lineChart.trans F.isSmoothChart_page).isLocalDiffeomorphAt
      ⟨hq.1, hF hq.2⟩
  · intro i K hK hKD
    simp only [hsnd] at hKD ⊢
    refine .of_clock (u := fun x => chartAt ℂ (p i) (Q i x) - chartAt ℂ (p i) (p i)) isOpen_Ioo hKD
      hς hκ hK hθ hθR hθb ((hQ' i κ hκ₀ 0).1.sub contDiffOn_const) contDiffOn_const
      (fun _ _ => rfl) fun N => ?_
    simpa [Pi.sub_def] using (hQ' i κ hκ₀ N).2.mono_set (prod_mono_right hKD)
  · intro i x hx
    rw [hsnd] at hx
    refine ⟨hmem (hQ (θ x.1, x.2) (hθR x.1) (Ioo_subset_Icc_self hx) i) hx, ?_⟩
    simpa using hmem (hW i).2.1 hx
  · intro i t τ ht hτ
    simp only [hθ0 t ht]
  · intro i j q q' hq hq' h t
    have h1 := F.page.injOn (hF hq.2) (hF hq'.2) h
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (hd hij) hq.2.1 (h1 ▸ hq'.2.1)
    have h2 : q.2 = q'.2 := by simpa [lineChart_apply] using congrArg Prod.snd h1
    rw [h2]

namespace AlignedField

/-- The coordinates of the collars are continuous. -/
theorem continuousAt_collar (N : AlignedField F A H P ν ε δ μ B) (hμ : 0 < μ) (hd : 0 ≤ d)
    (j : Fin g ⊕ Fin g) {z : ℂ} (hz : |z.im| < δ) : ContinuousAt (P j) z := by
  have h0 : (0 : ℝ) ∈ Ioo (-δ) (μ / 16) :=
    ⟨neg_neg_of_pos ((abs_nonneg _).trans_lt hz), by positivity⟩
  have h1 : ∀ᶠ z' in 𝓝 z, (F.page.symm (N.line j (z', 0))).1 = P j z' := by
    filter_upwards [(isOpen_lt (f := fun z : ℂ => |z.im|) (by fun_prop)
      continuous_const).mem_nhds hz] with z' hz'
    rw [N.line_eq_page j z' 0 hz' h0, F.page.left_inv (N.page_mem j z' 0 hz' h0)]
  refine ContinuousAt.congr ?_ h1
  have h2 : ContinuousAt (fun z : ℂ => N.line j (z, 0)) z :=
    ((N.isLineStrip j).contMDiffAt (z, 0) ⟨⟨h0.1, N.delay_pos hμ hd j⟩, by simpa⟩).continuousAt.comp
      (f := fun z : ℂ => (z, (0 : ℝ))) (by fun_prop)
  refine (ContinuousAt.comp (f := fun z : ℂ => N.line j (z, 0))
    (F.page.symm.continuousAt ?_) h2).fst
  rw [N.line_eq_page j z 0 hz h0]
  exact F.page.map_source (N.page_mem j z 0 hz h0)

section Lines

variable {N : AlignedField F A H P ν ε δ μ B} {K κ ℓ η ς : ℝ} {q : ℂ → SymmetricProductSpace S g}
  {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
  {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} (h : N.IsGuided K κ ℓ η q G ξ V)

include h

/-- The limits of the lines run in the strips, too. -/
theorem IsGuided.abs_im_limit_lt (hμ : 0 < μ) {j : Fin g ⊕ Fin g} {t : ℝ}
    (ht : t ∈ Ico 0 (N.delay j)) {z : ℂ} (hz : Tendsto (fun s => ξ j (ς * s, t)) atTop (𝓝 z)) :
    |z.im| < η * N.height j t := by
  have h1 : |z.im| ≤ K * μ * N.height j t := le_of_tendsto ((continuous_im.tendsto z).comp hz).abs
    (.of_forall fun s => (le_add_of_nonneg_right (abs_nonneg _)).trans
      ((h.isGuide j).norm_curve_le (ς * s) t ht).1)
  have h2 : 0 < N.height j t := mul_pos (pow_pos hμ 2) (pow_pos (H.stretch_pos _) 2)
  linarith [mul_lt_mul_of_pos_right h.mul_lt h2, abs_nonneg z.im]

/-- **The lines behind the pages** come to rest at the ends of a disc. -/
private theorem IsGuided.isArcFamily_lines (hμ : 0 < μ) (hκ : 0 < κ) (hς : ς = 1 ∨ ς = -1)
    {κ' R : ℝ} (hκ' : 0 < κ') (hκκ : κ' ≤ κ) (hR : 0 ≤ R) {θ : ℝ → ℝ} {b' : ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hθR : ∀ t, R < ς * θ t) (hθb : ∀ t, b' ≤ ς * t → θ t = t)
    (hθ0 : ∀ t, ς * t < 1 → θ t = θ 0)
    {L : Fin g ⊕ Fin g → ℝ → ℂ} (hL : ∀ j, ∀ J ⊆ Ioo (-ℓ) (N.delay j),
      HasExpLimit κ ς (Ioo (-ℓ) (N.delay j)) J (ξ j) fun x => L j x.2)
    {O : Fin g ⊕ Fin g → Set (ℂ × ℝ)} (hO : ∀ j, IsOpen (O j))
    (hOD : ∀ j, O j ⊆ lineDomain δ μ (-δ) (N.delay j)) {r : ℝ} (hr : 0 < r) (hrℓ : r ≤ ℓ)
    (hOL : ∀ j t, |t| < r → (L j t, t) ∈ O j ∧ ∀ s, R < ς * s → (ξ j (s, t), t) ∈ O j) :
    IsArcFamily κ' ς N.line (fun j => N.strip η j ∪ O j ∩ Prod.snd ⁻¹' Ioo (-r) r)
      (fun j x => ξ j (θ x.1, x.2)) fun j x => L j x.2 := by
  have hD (j : Fin g ⊕ Fin g) : N.strip η j ∪ O j ∩ Prod.snd ⁻¹' Ioo (-r) r ⊆
      lineDomain δ μ (-δ) (N.delay j) := by
    rintro p (hp | hp)
    exacts [h.mem_lineDomain j p hp.1 hp.2.le, hOD j hp.1]
  have hmem (j : Fin g ⊕ Fin g) (x : ℝ × ℝ) (hx : x.2 ∈ Ioo (-r) (N.delay j)) :
      (ξ j (θ x.1, x.2), x.2) ∈ N.strip η j ∪ O j ∩ Prod.snd ⁻¹' Ioo (-r) r ∧
        (L j x.2, x.2) ∈ N.strip η j ∪ O j ∩ Prod.snd ⁻¹' Ioo (-r) r := by
    obtain h0 | h0 := le_or_gt x.2 0
    · have h1 : |x.2| < r := by
        rw [abs_of_nonpos h0]
        linarith [hx.1]
      exact ⟨.inr ⟨(hOL j x.2 h1).2 _ (hθR x.1), abs_lt.1 h1⟩, .inr ⟨(hOL j x.2 h1).1, abs_lt.1 h1⟩⟩
    · exact ⟨.inl (h.mem_strip hμ j _ ⟨h0, hx.2⟩), .inl ⟨⟨h0, hx.2⟩, h.abs_im_limit_lt hμ
        ⟨h0.le, hx.2⟩ ((hL j _ subset_rfl).tendsto hκ hς ⟨by linarith [hx.1], hx.2⟩)⟩⟩
  have hsnd (j : Fin g ⊕ Fin g) : Prod.snd '' (N.strip η j ∪ O j ∩ Prod.snd ⁻¹' Ioo (-r) r) =
      Ioo (-r) (N.delay j) := by
    refine subset_antisymm ?_ fun t ht => ⟨_, (hmem j (0, t) ht).1, rfl⟩
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨?_, (hD j hp).1.2⟩
    rcases hp with hp | hp
    exacts [(neg_nonpos.2 hr.le).trans_lt hp.1.1, hp.2.1]
  have hτ (j : Fin g ⊕ Fin g) : -zeroSign j ≠ 0 := by
    obtain h1 | h1 := zeroSign_eq j <;> simp [h1]
  constructor
  · exact fun j => (N.isOpen_strip η j).union ((hO j).inter (isOpen_Ioo.preimage continuous_snd))
  · exact fun j p hp => (N.isLineStrip j).isLocalDiffeomorphAt (hτ j) (hD j hp)
  · intro j J hJ hJD
    rw [hsnd] at hJD ⊢
    have h1 : Ioo (-r) (N.delay j) ⊆ Ioo (-ℓ) (N.delay j) := Ioo_subset_Ioo_left (neg_le_neg hrℓ)
    have h2 := (hL j J (hJD.trans h1)).mono_rate hκκ
    exact .of_clock isOpen_Ioo hJD hς hκ' hJ hθ hθR hθb
      (h2.contDiffOn.mono (prod_mono (subset_univ _) h1))
      (h2.contDiffOn_limit.mono (prod_mono_right h1)) h2.limit_eq fun N =>
        (h2.derivBoundOn N).mono_set fun x hx => ⟨hR.trans (le_of_lt hx.1), hx.2⟩
  · intro j x hx
    rw [hsnd] at hx
    exact hmem j x hx
  · intro j t τ ht hτ
    simp only [hθ0 t ht]
  · intro i j p q hp hq hpq t
    obtain ⟨rfl, h1⟩ := N.eq_of_line_eq (hD i hp) (hD j hq) hpq
    rw [h1]

/-- The limits of the lines begin at the points of the limit of the disc. -/
private theorem IsGuided.mem_points_limit [RiemannSurface S] (hμ : 0 < μ) (hd : 0 ≤ d)
    {j : Fin g ⊕ Fin g} {t : ℝ} (ht : t ∈ Ioc (-ℓ) 0) (ht' : 2 * ε - 1 ≤ t) {x : ℂ}
    (hx : |x.im| < δ) (hL : Tendsto (fun s => ξ j (ς * s, t)) atTop (𝓝 x))
    {z : SymmetricProductSpace S g} (hq : ∀ s ∈ Icc ε (1 - ε),
      Tendsto (fun t => narrowDisc ε μ q ⟨s, ς * t⟩) atTop (𝓝 z)) : P j x ∈ points z := by
  refine mem_points_of_tendsto (hq (1 / 2 + zeroSign j * (1 / 2 - ε + t)) ?_)
    ((N.continuousAt_collar hμ hd j hx).tendsto.comp hL)
    (.of_forall fun s => (h.points_eq j (ς * s) t ht _).2 ⟨j, rfl, rfl⟩)
  obtain h1 | h1 := zeroSign_eq j <;> rw [h1] <;> constructor <;> linarith [ht.2]

/-- **The edges of the pages** at an end of a disc. -/
private theorem IsGuided.exists_edge [RiemannSurface S] (hμ : 0 < μ) (hκ : 0 < κ) (hℓ : 0 < ℓ)
    (hd : 0 ≤ d) (hε : ε < 1 / 2) (hς : ς = 1 ∨ ς = -1) (j : Fin g ⊕ Fin g) {L : ℝ → ℂ}
    (hL : HasExpLimit κ ς (Ioo (-ℓ) (N.delay j)) (Ioo (-ℓ) (N.delay j)) (ξ j) fun x => L x.2)
    {p : Fin g → S} (hq : ∀ s ∈ Icc ε (1 - ε),
      Tendsto (fun t => narrowDisc ε μ q ⟨s, ς * t⟩) atTop (𝓝 (SymmetricProductSpace.mk p)))
    {W : Fin g → Set S} (hW : ∀ i, IsOpen (W i) ∧ p i ∈ W i) :
    ∃ (k : Fin g) (O : Set (ℂ × ℝ)) (r R : ℝ), p k = P j (L 0) ∧ IsOpen O ∧
      (∀ x ∈ O, x ∈ lineDomain δ μ (-δ) (N.delay j) ∧ |x.1.im| < η * N.height j x.2 ∧
        P j x.1 ∈ W k) ∧ 0 < r ∧
      ∀ t, |t| < r → (L t, t) ∈ O ∧ ∀ s, R < ς * s → (ξ j (s, t), t) ∈ O := by
  have hj := N.delay_pos hμ hd j
  have h0 : (0 : ℝ) ∈ Ioo (-ℓ) (N.delay j) := ⟨neg_neg_of_pos hℓ, hj⟩
  have h1 := hL.tendsto hκ hς h0
  have h2 := h.abs_im_limit_lt hμ ⟨le_rfl, hj⟩ h1
  have h4 := h2.trans_le (h.mul_height_le j hμ ((mul_pos_iff_of_pos_right
    (mul_pos (pow_pos hμ 2) (pow_pos (H.stretch_pos _) 2))).1 ((abs_nonneg _).trans_lt h2)) hj)
  have h3 : (L 0, 0) ∈ lineDomain δ μ (-δ) (N.delay j) :=
    ⟨⟨neg_neg_of_pos ((abs_nonneg _).trans_lt h4), hj⟩, by simpa using h4⟩
  have h5 := N.continuousAt_collar hμ hd j h4
  obtain ⟨k, hk⟩ := mem_points_mk.1 (h.mem_points_limit hμ hd ⟨h0.1, le_rfl⟩ (by linarith) h4 h1 hq)
  let E : Set (ℂ × ℝ) :=
    {x | x ∈ lineDomain δ μ (-δ) (N.delay j) ∧ |x.1.im| < η * N.height j x.2 ∧ P j x.1 ∈ W k}
  have h6 : E ∈ 𝓝 (L 0, 0) := by
    have h7 : ContinuousAt (fun x : ℂ × ℝ => P j x.1) (L 0, 0) :=
      h5.comp (f := fun x : ℂ × ℝ => x.1) (x := (L 0, 0)) continuousAt_fst
    have h8 : Continuous fun x : ℂ × ℝ => η * N.height j x.2 := continuous_const.mul
      ((contDiff_neckHeight H.contDiff_stretch).continuous.comp continuous_snd)
    exact ((N.isLineStrip j).isOpen.eventually_mem h3).and (((isOpen_lt (f := fun x : ℂ × ℝ =>
      |x.1.im|) (by fun_prop) h8).eventually_mem h2).and
        (h7.eventually ((hW k).1.eventually_mem (show P j (L 0) ∈ W k from hk ▸ (hW k).2))))
  have h7 := interior_mem_nhds.2 h6
  have h8 : ContinuousAt L 0 := by
    have h8 := (hL.contDiffOn_limit.contDiffAt (x := (0, 0))
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, h0⟩)).continuousAt
    exact h8.comp (f := fun t : ℝ => ((0 : ℝ), t)) (x := 0) (by fun_prop)
  have h9 : Tendsto (fun x : ℝ × ℝ => (ξ j (ς * x.1, x.2), x.2)) (atTop ×ˢ 𝓝 0) (𝓝 (L 0, 0)) := by
    have h9 := ((hL.tendsto_sub hκ hς).mono_left (prod_mono_right _ (le_principal_iff.2
      (isOpen_Ioo.mem_nhds h0)))).add (h8.tendsto.comp tendsto_snd)
    exact (h9.congr fun x => by simp).prodMk_nhds tendsto_snd |>.trans_eq (by simp)
  obtain ⟨pa, ha, pb, hb, hab⟩ := eventually_prod_iff.1 (h9.eventually h7)
  obtain ⟨R, hR⟩ := eventually_atTop.1 ha
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1
    (hb.and ((h8.prodMk continuousAt_id).eventually h7))
  refine ⟨k, _, r, R, hk, isOpen_interior, fun x hx => (interior_subset hx : x ∈ E), hr,
    fun t ht => ?_⟩
  obtain ⟨e1, e2⟩ := hr' t (by simpa using ht)
  refine ⟨e2, fun s hs => ?_⟩
  have e3 : (ξ j (ς * (ς * s), t), t) ∈ interior E := hab (hR _ hs.le) e1
  rwa [show ς * (ς * s) = s by rcases hς with rfl | rfl <;> ring] at e3

end Lines

variable (N : AlignedField F A H P ν ε δ μ B)

/-- The arcs through the points of the tuples `z` of the pages, the points `ξ j` of the lines behind
them, and the axes of the handles. -/
def arcs (z : ℝ → SymmetricProductSpace S g) (ξ : Fin g ⊕ Fin g → ℝ → ℂ) : Set M :=
  {y | ∃ t ∈ Icc (1 + ε) (2 - ε), ∃ p ∈ points (z t), F.page (p, t) = y} ∪
  {y | ∃ j, ∃ t ∈ Ico 0 (N.delay j), N.line j (ξ j t, t) = y} ∪
  {y | ∃ j, ∃ r ∈ Icc 0 (H.radius 0), N.handle j (spacePoint (r, 0)) = y}

/-- The arcs in parts: those in the pages, those along the lines, and the axes. -/
private theorem arcs_eq {z : ℝ → SymmetricProductSpace S g} {ξ : Fin g ⊕ Fin g → ℝ → ℂ}
    {Q : Fin g → ℝ → S} {k : Fin g ⊕ Fin g → Fin g} {r : ℝ} (hr : r ∈ Icc 0 (1 - 2 * ε))
    {r' : Fin g ⊕ Fin g → ℝ} (hr' : ∀ j, r' j ∈ Ico 0 (N.delay j))
    (hz : ∀ t ∈ Icc (1 + ε) (2 - ε), z t = SymmetricProductSpace.mk fun i => Q i t)
    (hl : ∀ j, ∀ t ∈ Icc (-r) 0, N.line j (ξ j t, t) =
      F.page (Q (k j) (3 / 2 - zeroSign j * (1 / 2 - ε + t)), 3 / 2 - zeroSign j * (1 / 2 - ε + t)))
    (hk : ∀ (j : Fin g ⊕ Fin g) i, ∃ j', zeroSign j' = zeroSign j ∧ k j' = i) :
    N.arcs z ξ = (⋃ i, (fun t => F.page (Q i t, t)) '' Icc (1 + ε + r) (2 - ε - r)) ∪
      (⋃ j, (fun t => N.line j (ξ j t, t)) '' Icc (-r) (r' j)) ∪
        ((⋃ j, (fun t => N.line j (ξ j t, t)) '' Ioo (r' j) (N.delay j)) ∪
          {y | ∃ j, ∃ r ∈ Icc 0 (H.radius 0), N.handle j (spacePoint (r, 0)) = y}) := by
  refine subset_antisymm ?_ ?_
  · rintro y ((⟨t, ht, p, hp, rfl⟩ | ⟨j, t, ht, rfl⟩) | hy)
    · rw [hz t ht] at hp
      obtain ⟨i, rfl⟩ := mem_points_mk.1 hp
      have h1 (j : Fin g ⊕ Fin g) {σ : ℝ} (hσ : σ ∈ Icc (-r) 0)
          (hj : 3 / 2 - zeroSign j * (1 / 2 - ε + σ) = t) : F.page (Q i t, t) ∈
            ⋃ j, (fun t => N.line j (ξ j t, t)) '' Icc (-r) (r' j) := by
        obtain ⟨j', h1, rfl⟩ := hk j i
        refine mem_iUnion.2 ⟨j', σ, ⟨hσ.1, hσ.2.trans (hr' j').1⟩, ?_⟩
        simp only [hl j' σ hσ, h1, hj]
      rcases lt_or_ge t (1 + ε + r) with h2 | h2
      · exact .inl (.inr (h1 (.inl i) (σ := 1 + ε - t) ⟨by linarith, by linarith [ht.1]⟩
          (by simp only [zeroSign, Sum.elim_inl]; ring)))
      rcases lt_or_ge (2 - ε - r) t with h3 | h3
      · exact .inl (.inr (h1 (.inr i) (σ := t - 2 + ε) ⟨by linarith, by linarith [ht.2]⟩
          (by simp only [zeroSign, Sum.elim_inr]; ring)))
      exact .inl (.inl (mem_iUnion.2 ⟨i, t, ⟨h2, h3⟩, rfl⟩))
    · rcases le_or_gt t (r' j) with h1 | h1
      · exact .inl (.inr (mem_iUnion.2 ⟨j, t, ⟨by linarith [hr.1, ht.1], h1⟩, rfl⟩))
      · exact .inr (.inl (mem_iUnion.2 ⟨j, t, ⟨h1, ht.2⟩, rfl⟩))
    · exact .inr (.inr hy)
  · have h1 (i : Fin g) {t : ℝ} (ht : t ∈ Icc (1 + ε) (2 - ε)) : F.page (Q i t, t) ∈ N.arcs z ξ :=
      .inl (.inl ⟨t, ht, _, hz t ht ▸ mem_points_mk.2 ⟨i, rfl⟩, rfl⟩)
    rintro y ((hy | hy) | hy | hy)
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hy
      exact h1 i ⟨by linarith [ht.1, hr.1], by linarith [ht.2, hr.1]⟩
    · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hy
      rcases le_or_gt 0 t with h2 | h2
      · exact .inl (.inr ⟨j, t, ⟨h2, ht.2.trans_lt (hr' j).2⟩, rfl⟩)
      · simp only [hl j t ⟨ht.1, h2.le⟩]
        refine h1 _ ?_
        obtain h3 | h3 := zeroSign_eq j <;> rw [h3] <;> constructor <;> linarith [ht.1, hr.2]
    · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hy
      exact .inl (.inr ⟨j, t, ⟨(hr' j).1.trans ht.1.le, ht.2⟩, rfl⟩)
    · exact .inr hy

variable {N} {K κ ℓ η ς : ℝ} {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
  {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}

/-- **The arcs of the surface of a disc** come to rest at its ends. There small motions take them to
each other, and to their limits. -/
theorem IsGuided.exists_isSmallMotion_arcs [RiemannSurface S] [Nonempty S] [T2Space M]
    [CompactSpace M] {f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (h : N.IsGuided K κ ℓ η (fun ζ => stripForm f (ζ.re, ζ.im)) G ξ V) (hT : 6 < T)
    (hTi : Irrational T) (hε : ε ∈ Ioo 0 (1 / 2)) (hμ : 0 < μ) (hκ : 0 < κ) (hℓ : 0 < ℓ)
    (hd : 0 ≤ d) (hB : H.radius 0 < B)
    (hFA : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) → F.page q ∉ A) (hς : ς = 1 ∨ ς = -1)
    {p : Fin g → S} (hp : Injective p) {U : Set S} (hU : IsOpen U) (hpU : ∀ i, p i ∈ U)
    (hU0 : c.symm 0 ∉ U) (hUF : ∀ x ∈ U, F.height x = 0)
    (hz : ConvergesExponentially 𝓘(ℝ, Fin g → ℂ) (fun x => stripForm f (x.1, ς * x.2))
      (SymmetricProductSpace.mk p))
    (hz' : ∀ W ∈ 𝓝 (SymmetricProductSpace.mk p), ∃ R,
      MapsTo (fun x => stripForm f (x.1, ς * x.2)) (halfStrip R) W)
    {E : Set M} (hEp : ∀ q ∈ F.page.source, q.2 ∈ Icc (1 + ε) (2 - ε) → F.page q ∉ E)
    (hEs : ∀ j, ∀ p ∈ N.strip η j, p.2 ≤ N.delay j - μ → N.line j p ∉ E) {O : Set (M × M)}
    (hO : O ∈ 𝓝ˢ (diagonal M)) {δ' : ℝ} (hδ' : 0 < δ') :
    let z (s t : ℝ) := narrowDisc ε μ (fun ζ => stripForm f (ζ.re, ζ.im)) ⟨2 - t, s⟩
    ∃ L : Fin g ⊕ Fin g → ℝ → ℂ,
      (∀ j, ∀ t ∈ Ico 0 (N.delay j), Tendsto (fun s => ξ j (ς * s, t)) atTop (𝓝 (L j t))) ∧
      ∀ᶠ b in atTop, ∀ Y ∈ ({N.arcs (z (ς * b)) fun j t => ξ j (ς * b, t),
          N.arcs (fun _ => SymmetricProductSpace.mk p) L} : Set (Set M)),
        ∃ φ : ℝ → M → M, IsSmallMotion N.frame δ' φ ∧ (∀ t, Bijective (φ t)) ∧
          (∀ t y, (y, φ t y) ∈ O) ∧
          (∀ t, ∀ y ∈ E ∪ F.short.image F.short.radius, φ t y = y) ∧
          ∀ s, b ≤ ς * s → φ s '' N.arcs (z s) (fun j t => ξ j (s, t)) = Y := by
  intro z
  obtain ⟨W, Q, κ₀, R₀, hκ₀, hW, hWd, hQ, hQ'⟩ :=
    exists_points_narrowDisc (ε := ε) hς hμ hε.2 hp hU hpU hz hz'
  choose L hL using fun j => (h.isGuide j).exists_hasExpLimit hκ hς
  have hq (s : ℝ) (hs : s ∈ Icc ε (1 - ε)) : Tendsto (fun t => narrowDisc ε μ
      (fun ζ => stripForm f (ζ.re, ζ.im)) ⟨s, ς * t⟩) atTop (𝓝 (SymmetricProductSpace.mk p)) := by
    refine fun W hW => ?_
    obtain ⟨R, hR⟩ := exists_forall_narrowDisc_mem hμ hε.2 (hz' W hW)
    exact (eventually_ge_atTop R).mono fun t ht => hR s hs t ht
  choose k O' r₀ R₁ hk hO' hOD hr₀ hOL using fun j => h.exists_edge hμ hκ hℓ hd hε.2 hς j
    (hL j _ subset_rfl) hq fun i => ⟨(hW i).1, (hW i).2.1⟩
  obtain ⟨r, ⟨⟨hrr, hrℓ⟩, hrε⟩, hr⟩ := (((((eventually_all.2 fun j => Ioc_mem_nhdsGT (hr₀ j)).and
    (Ioc_mem_nhdsGT hℓ)).and (Ioc_mem_nhdsGT (show 0 < 1 - 2 * ε by linarith [hε.2])))).and
      self_mem_nhdsWithin).exists
  replace hrr (j : Fin g ⊕ Fin g) : r ≤ r₀ j := (hrr j).2
  replace hrℓ : r ≤ ℓ := hrℓ.2
  replace hrε : r ≤ 1 - 2 * ε := hrε.2
  replace hr : 0 < r := hr
  obtain ⟨R, ⟨hR, hR₀⟩, hR₁⟩ := (((eventually_ge_atTop (0 : ℝ)).and (eventually_ge_atTop R₀)).and
    (eventually_all.2 fun j => eventually_ge_atTop (R₁ j))).exists
  obtain ⟨θ, b', hθ, hθR, hθb, hθ0⟩ := exists_clock hς R
  have hκ' : 0 < min κ κ₀ := lt_min hκ hκ₀
  have h1 := isArcFamily_pages F hς hκ' (min_le_right κ κ₀) hθ (fun t => hR₀.trans_lt (hθR t)) hθb
    hθ0 hε hW hWd hU0 (fun x hx hx' => (hQ x hx hx').1) hQ'
  have h2 := h.isArcFamily_lines hμ hκ hς hκ' (min_le_left κ κ₀) hR hθ hθR hθb hθ0 hL hO'
    (fun j x hx => (hOD j x hx).1) hr hrℓ fun j t ht => ⟨(hOL j t (ht.trans_le (hrr j))).1,
      fun s hs => (hOL j t (ht.trans_le (hrr j))).2 s ((hR₁ j).trans_lt hs)⟩
  have hzQ {s t : ℝ} (hs : R < ς * s) (ht : t ∈ Icc (1 + ε) (2 - ε)) :
      (∀ i, Q i (s, t) ∈ W i) ∧ z s t = SymmetricProductSpace.mk fun i => Q i (s, t) :=
    (hQ (s, t) (hR₀.trans_lt hs) ht).imp_right Eq.symm
  -- the points of the collars near the edges of the pages
  let τ (j : Fin g ⊕ Fin g) (t : ℝ) : ℝ := 3 / 2 - zeroSign j * (1 / 2 - ε + t)
  have hτ (j : Fin g ⊕ Fin g) {t : ℝ} (ht : t ∈ Ioc (-r) 0) : τ j t ∈ Icc (1 + ε) (2 - ε) := by
    obtain h3 | h3 := zeroSign_eq j <;> simp only [τ, h3] <;> constructor <;> linarith [ht.1, ht.2]
  have hpage {j : Fin g ⊕ Fin g} {x : ℂ × ℝ} (hx : x ∈ lineDomain δ μ (-δ) (N.delay j))
      (hx0 : x.2 ≤ 0) : (P j x.1, τ j x.2) ∈ F.page.source ∧
        N.line j x = F.page (P j x.1, τ j x.2) := by
    have h3 : |x.1.im| < δ := by simpa [hx0] using hx.2
    have h4 : x.2 ∈ Ioo (-δ) (μ / 16) := ⟨hx.1.1, hx0.trans_lt (by positivity)⟩
    exact ⟨N.page_mem j _ _ h3 h4, N.line_eq_page j _ _ h3 h4⟩
  have hOt (j : Fin g ⊕ Fin g) {t : ℝ} (ht : t ∈ Ioc (-r) 0) : |t| < r₀ j := by
    rw [abs_of_nonpos ht.2]
    linarith [ht.1, hrr j]
  have hPk {j : Fin g ⊕ Fin g} {x : ℂ × ℝ} (hx : x ∈ O' j) {q : Fin g → S} (hq : ∀ i, q i ∈ W i)
      (hxq : P j x.1 ∈ points (SymmetricProductSpace.mk q)) : P j x.1 = q (k j) := by
    obtain ⟨i, hi⟩ := mem_points_mk.1 hxq
    obtain rfl : i = k j := by
      by_contra hij
      exact disjoint_left.1 (hWd hij) (hq i) (hi ▸ (hOD j x hx).2.2)
    exact hi.symm
  have hpt (j : Fin g ⊕ Fin g) (s : ℝ) {t : ℝ} (ht : t ∈ Ioc (-r) 0) (x : S) :
      x ∈ points (z s (τ j t)) ↔ ∃ i, zeroSign i = zeroSign j ∧ x = P i (ξ i (s, t)) := by
    rw [← h.points_eq j s t ⟨by linarith [ht.1], ht.2⟩]
    simp only [z, τ]
    ring_nf
  have hlξ (j : Fin g ⊕ Fin g) {s t : ℝ} (hs : R < ς * s) (ht : t ∈ Ioc (-r) 0) :
      N.line j (ξ j (s, t), t) = F.page (Q (k j) (s, τ j t), τ j t) := by
    have h3 := (hOL j t (hOt j ht)).2 s ((hR₁ j).trans_lt hs)
    have h4 := hzQ hs (hτ j ht)
    rw [(hpage (hOD j _ h3).1 ht.2).2, hPk h3 h4.1 (h4.2 ▸ (hpt j s ht _).2 ⟨j, rfl, rfl⟩)]
  have hlL (j : Fin g ⊕ Fin g) {t : ℝ} (ht : t ∈ Ioc (-r) 0) :
      N.line j (L j t, t) = F.page (p (k j), τ j t) := by
    have h3 := (hOL j t (hOt j ht)).1
    have h4 := (hOD j _ h3).1
    have h5 : t ∈ Ioo (-ℓ) (N.delay j) := ⟨by linarith [ht.1], h4.1.2⟩
    rw [(hpage h4 ht.2).2, hPk h3 (fun i => (hW i).2.1) (h.mem_points_limit hμ hd ⟨h5.1, ht.2⟩
      (by linarith [ht.1]) (by simpa [ht.2] using h4.2) ((hL j _ subset_rfl).tendsto hκ hς h5) hq)]
  have hki (j : Fin g ⊕ Fin g) (i : Fin g) : ∃ j', zeroSign j' = zeroSign j ∧ k j' = i := by
    have h3 : ς * (ς * (R + 1)) = R + 1 := by rcases hς with rfl | rfl <;> ring
    have h4 : R < ς * (ς * (R + 1)) := by linarith
    have h5 : (0 : ℝ) ∈ Ioc (-r) 0 := ⟨neg_neg_of_pos hr, le_rfl⟩
    have h6 := hzQ h4 (hτ j h5)
    obtain ⟨j', h7, h8⟩ := (hpt j (ς * (R + 1)) h5 (Q i (ς * (R + 1), τ j 0))).1
      (h6.2 ▸ mem_points_mk.2 ⟨i, rfl⟩)
    refine ⟨j', h7, ?_⟩
    by_contra h9
    have h10 := (hOL j' 0 (hOt j' h5)).2 _ ((hR₁ j').trans_lt h4)
    exact disjoint_left.1 (hWd h9) (hOD j' _ h10).2.2 (h8 ▸ h6.1 i)
  -- the arcs in the pages and along the lines agree
  have hlc (i : Fin g) {x : S} (hx : x ∈ W i) (t : ℝ) :
      lineChart (p i) 0 (chartAt ℂ (p i) x - chartAt ℂ (p i) (p i), t) = (x, t) := by
    rw [lineChart_apply, add_sub_cancel, zero_add, (chartAt ℂ (p i)).left_inv ((hW i).2.2 hx).2]
  have hFs {i : Fin g} {x : S × ℝ} (hx : x ∈ W i ×ˢ Ioo (1 + ε) (2 - ε)) : x ∈ F.page.source :=
    PlugField.mem_page_source_of_mem_Ioo (fun h => hU0 (h ▸ ((hW i).2.2 hx.1).1))
      ⟨by linarith [hx.2.1, hε.1], by linarith [hx.2.2, hε.1]⟩
  have hDl {j : Fin g ⊕ Fin g} {x : ℂ × ℝ}
      (hx : x ∈ N.strip η j ∪ O' j ∩ Prod.snd ⁻¹' Ioo (-r) r) :
      x ∈ lineDomain δ μ (-δ) (N.delay j) := by
    rcases hx with hx | hx
    exacts [h.mem_lineDomain j x hx.1 hx.2.le, (hOD j x hx.1).1]
  let n : Fin g ⊕ (Fin g ⊕ Fin g) → ℂ × ℝ → M :=
    Sum.elim (fun i x => F.page (lineChart (p i) 0 x)) N.line
  let D : Fin g ⊕ (Fin g ⊕ Fin g) → Set (ℂ × ℝ) := Sum.elim
    (fun i => (lineChart (p i) 0).source ∩ lineChart (p i) 0 ⁻¹' W i ×ˢ Ioo (1 + ε) (2 - ε))
    fun j => N.strip η j ∪ O' j ∩ Prod.snd ⁻¹' Ioo (-r) r
  let u : Fin g ⊕ (Fin g ⊕ Fin g) → ℝ × ℝ → ℂ :=
    Sum.elim (fun i x => chartAt ℂ (p i) (Q i (θ x.1, x.2)) - chartAt ℂ (p i) (p i))
      fun j x => ξ j (θ x.1, x.2)
  let u' : Fin g ⊕ (Fin g ⊕ Fin g) → ℝ × ℝ → ℂ := Sum.elim (fun _ _ => 0) fun j x => L j x.2
  have h3 : IsArcFamily (min κ κ₀) ς n D u u' := h1.sum h2 <| by
    intro i j x hx y hy hxy s
    have hv := hFs hx.2
    have hy0 : y.2 ≤ 0 := by
      by_contra! h0
      exact hFA _ hv hx.2.2 (hxy ▸ N.line_mem j y (hDl hy) h0)
    have h3 := hpage (hDl hy) hy0
    have h4 := F.page.injOn hv h3.1 (hxy.trans h3.2)
    have h5 : x.2 = τ j y.2 := by simpa [lineChart_apply] using congrArg Prod.snd h4
    have hy1 := hy.resolve_left fun h => h.1.1.not_ge hy0
    have hy2 : y.2 ∈ Ioc (-r) 0 := ⟨hy1.2.1, hy0⟩
    obtain rfl : i = k j := by
      by_contra hij
      exact disjoint_left.1 (hWd hij) hx.2.1 (h4 ▸ (hOD j y hy1.1).2.2)
    simp only [hlξ j (hθR s) hy2, h5, hlc _ ((hzQ (hθR s) (hτ j hy2)).1 _)]
  -- the arcs do not meet the short orbit
  have hshort {y : M} (hy : y ∈ F.short.image F.short.radius) : y ∉ ⋃ j, n j '' D j := by
    intro hy'
    obtain ⟨i | j, x, hx, rfl⟩ := mem_iUnion.1 hy'
    · obtain ⟨p, hp, h4⟩ := hy
      refine PlugField.page_ne_short_of_height hT hTi (hFs hx.2) ?_ hp h4.symm
      exact eventually_of_mem ((hW i).1.mem_nhds hx.2.1) fun p hp => hUF p ((hW i).2.2 hp).1
    · exact N.line_notMem_short hT hTi hμ hd j (hDl hx) hy
  -- where nothing moves
  have hN (j : Fin g ⊕ Fin g) : 2 * μ < N.delay j := by nlinarith [N.lt_delay j]
  have hξ0 (j : Fin g ⊕ Fin g) (s : ℝ) {t : ℝ} (ht : t ∈ Ioo (N.delay j - μ) (N.delay j)) :
      ξ j (s, t) = 0 := (h.isGuide j).curve_eq_zero s t ⟨ht.1.le, ht.2⟩
  have hL0 (j : Fin g ⊕ Fin g) {t : ℝ} (ht : t ∈ Ioo (N.delay j - μ) (N.delay j)) : L j t = 0 := by
    refine tendsto_nhds_unique ((hL j _ subset_rfl).tendsto hκ hς
      ⟨by linarith [ht.1, hN j], ht.2⟩) ?_
    simp only [hξ0 j _ ht, tendsto_const_nhds]
  have haxis (j : Fin g ⊕ Fin g) {r : ℝ} (hr : r ∈ Icc 0 (H.radius 0)) :
      N.handle j (spacePoint (r, 0)) ∉ ⋃ k, n k '' D k := by
    intro hy
    obtain ⟨i | i, x, hx, hxy⟩ := mem_iUnion.1 hy
    · refine hFA _ (hFs hx.2) hx.2.2 ((show F.page _ = _ from hxy) ▸ N.handle_subset j
        ((N.handle j).map_source (N.axis_mem_source j ?_)))
      exact (abs_of_nonneg hr.1).trans_lt (hr.2.trans_lt hB)
    · exact N.line_ne_axis hB (hDl hx) hr hxy
  have hE {y : M} (hy : y ∈ E) (hyD : y ∈ ⋃ k, n k '' D k) : ∃ j, ∃ x ∈ D (.inr j),
      n (.inr j) x = y ∧ x.2 ∈ Ioo (N.delay j - μ) (N.delay j) := by
    obtain ⟨i | j, x, hx, rfl⟩ := mem_iUnion.1 hyD
    · exact absurd hy (hEp _ (hFs hx.2) (Ioo_subset_Icc_self hx.2.2))
    refine ⟨j, x, hx, rfl, ?_, (hDl hx).1.2⟩
    by_contra! h4
    rcases lt_or_ge 0 x.2 with h5 | h5
    · refine hEs j x ?_ h4 hy
      rcases hx with hx | hx
      exacts [hx, ⟨⟨h5, (hOD j x hx.1).1.1.2⟩, (hOD j x hx.1).2.1⟩]
    · have h6 := hpage (hDl hx) h5
      have h7 := hx.resolve_left fun h => h.1.1.not_ge h5
      exact hEp _ h6.1 (hτ j ⟨h7.2.1, h5⟩) (h6.2 ▸ hy)
  let K' : Fin g ⊕ (Fin g ⊕ Fin g) → Set ℝ := Sum.elim
    (fun _ => Icc (1 + ε + r / 2) (2 - ε - r / 2)) fun j => Icc (-(r / 2)) (N.delay j - μ / 2)
  have hK' (k) : IsCompact (K' k) := by
    rcases k with i | j
    exacts [isCompact_Icc, isCompact_Icc]
  have hKD (k) : K' k ⊆ Prod.snd '' D k := by
    rcases k with i | j
    · intro t ht
      refine ⟨(chartAt ℂ (p i) (p i) - chartAt ℂ (p i) (p i), t),
        ⟨mem_lineChart_source.2 (by simp), ?_⟩, rfl⟩
      rw [mem_preimage, hlc i (hW i).2.1]
      exact ⟨(hW i).2.1, by linarith [ht.1], by linarith [ht.2]⟩
    · intro t ht
      have h4 : t < N.delay j := ht.2.trans_lt (by linarith)
      rcases lt_or_ge 0 t with h5 | h5
      · exact ⟨_, .inl (h.mem_strip hμ j 0 ⟨h5, h4⟩), rfl⟩
      · have h6 : t ∈ Ioc (-r) 0 := ⟨by linarith [ht.1], h5⟩
        exact ⟨_, .inr ⟨(hOL j t (hOt j h6)).1, h6.1, h5.trans_lt hr⟩, rfl⟩
  refine ⟨L, fun j t ht => (hL j _ subset_rfl).tendsto hκ hς ⟨by linarith [ht.1], ht.2⟩, ?_⟩
  filter_upwards [h3.exists_isSmallMotion N.isFrame hκ' hς hK' hKD hO hδ', eventually_ge_atTop b',
    eventually_gt_atTop R] with b hb hb' hbR Y hY
  have hςb : ς * (ς * b) = b := by rcases hς with rfl | rfl <;> ring
  obtain ⟨v, hv, q, Ξ, z', rfl, hz₁, hl₁, hΞ, hv₁, hv₂⟩ :
      ∃ v ∈ ({fun k x => u k (ς * b, x.2), u'} : Set (Fin g ⊕ (Fin g ⊕ Fin g) → ℝ × ℝ → ℂ)),
        ∃ (q : Fin g → ℝ → S) (Ξ : Fin g ⊕ Fin g → ℝ → ℂ) (z' : ℝ → SymmetricProductSpace S g),
          N.arcs z' Ξ = Y ∧
          (∀ t ∈ Icc (1 + ε) (2 - ε), z' t = SymmetricProductSpace.mk fun i => q i t) ∧
          (∀ j, ∀ t ∈ Ioc (-r) 0, N.line j (Ξ j t, t) = F.page (q (k j) (τ j t), τ j t)) ∧
          (∀ j, ∀ t ∈ Ioo (N.delay j - μ) (N.delay j), Ξ j t = 0) ∧
          (∀ i, ∀ t ∈ Icc (1 + ε) (2 - ε), lineChart (p i) 0 (v (.inl i) (0, t), t) = (q i t, t)) ∧
          ∀ j t, v (.inr j) (0, t) = Ξ j t := by
    have hθb' : θ (ς * b) = ς * b := hθb _ (hςb.symm ▸ hb')
    have hbR' : R < ς * (ς * b) := hςb.symm ▸ hbR
    rcases hY with rfl | rfl
    · refine ⟨_, .inl rfl, fun i t => Q i (ς * b, t), fun j t => ξ j (ς * b, t), _, rfl,
        fun t ht => (hzQ hbR' ht).2, fun j t ht => hlξ j hbR' ht, fun j t ht => hξ0 j _ ht,
        fun i t ht => ?_, fun j t => ?_⟩
      · simp only [u, Sum.elim_inl, hθb', hlc i ((hzQ hbR' ht).1 i)]
      · simp only [u, Sum.elim_inr, hθb']
    · refine ⟨_, .inr rfl, fun i _ => p i, L, _, rfl, fun t ht => rfl, fun j t ht => hlL j ht,
        fun j t ht => hL0 j ht, fun i t ht => ?_, fun j t => rfl⟩
      simpa [u'] using hlc i (hW i).2.1 t
  obtain ⟨φ, hφ, hφb, hφO, hφU, hφD, hφK⟩ := hb v hv
  have hφ0 (s : ℝ) {j : Fin g ⊕ Fin g} {x : ℂ × ℝ} (hx : x ∈ D (.inr j))
      (hx' : x.2 ∈ Ioo (N.delay j - μ) (N.delay j)) : φ s (n (.inr j) x) = n (.inr j) x :=
    hφD (.inr j) x hx (fun t => (hξ0 j _ hx').trans ((hv₂ j _).trans (hΞ j _ hx')).symm) s
  refine ⟨φ, hφ, hφb, hφO, fun s y hy => ?_, fun s hs => ?_⟩
  · rcases hy with hy | hy
    · by_cases hyD : y ∈ ⋃ k, n k '' D k
      · obtain ⟨j, x, hx, rfl, hx'⟩ := hE hy hyD
        exact hφ0 s hx hx'
      · exact hφU s y hyD
    · exact hφU s y (hshort hy)
  have hs' : R < ς * s := hbR.trans_le hs
  have hθs : θ s = s := hθb s (hb'.trans hs)
  have hr2 : r / 2 ∈ Icc 0 (1 - 2 * ε) := ⟨by positivity, by linarith⟩
  have hr' (j : Fin g ⊕ Fin g) : N.delay j - μ / 2 ∈ Ico 0 (N.delay j) :=
    ⟨by linarith [hN j], by linarith⟩
  have hr2' {t : ℝ} (ht : t ∈ Icc (-(r / 2)) 0) : t ∈ Ioc (-r) 0 := ⟨by linarith [ht.1], ht.2⟩
  rw [N.arcs_eq hr2 hr' (fun t ht => (hzQ hs' ht).2) (fun j t ht => hlξ j hs' (hr2' ht)) hki,
    N.arcs_eq hr2 hr' hz₁ (fun j t ht => hl₁ j t (hr2' ht)) hki]
  simp only [image_union, image_iUnion, image_image]
  congr 1
  · congr 1
    · refine iUnion_congr fun i => image_congr fun t ht => ?_
      have ht' : t ∈ Icc (1 + ε) (2 - ε) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h4 := hφK s hs (.inl i) t ht
      simp only [n, u, Sum.elim_inl, hθs, hlc i ((hzQ hs' ht').1 i), hv₁ i t ht'] at h4
      exact h4
    · refine iUnion_congr fun j => image_congr fun t ht => ?_
      have h4 := hφK s hs (.inr j) t ht
      simp only [n, u, Sum.elim_inr, hθs, hv₂] at h4
      exact h4
  · congr 1
    · refine iUnion_congr fun j => image_congr fun t ht => ?_
      have ht' : t ∈ Ioo (N.delay j - μ) (N.delay j) := ⟨by linarith [ht.1], ht.2⟩
      have h4 := hφ0 s (x := (ξ j (s, t), t)) (.inl (h.mem_strip hμ j s
        ⟨by linarith [ht'.1, hN j], ht.2⟩)) ht'
      rw [hΞ j t ht', ← hξ0 j s ht']
      exact h4
    · refine (image_congr ?_).trans (image_id _)
      rintro _ ⟨j, r, hr, rfl⟩
      exact hφU s _ (haxis j hr)

end AlignedField

end SeibergWitten.HeegaardPlug
