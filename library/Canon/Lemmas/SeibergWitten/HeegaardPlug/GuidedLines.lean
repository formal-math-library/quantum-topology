/-
The surface of a holomorphic disc behind the pages.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClosedSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedPlanes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestingField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ShortLines

/-!
# The surface of a disc behind the pages

In the coordinates along the lines behind the pages the surface of a holomorphic disc is the graph
of a curve, also near the edges of the pages. So it is a holomorphic curve there for a moving field
that follows the disc.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.mem_surface_iff`: the surface in coordinates.
* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.isCurveAt_line`: behind the pages.
* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.isCurveAt_edge`: at the edges of the pages.
-/

open Complex Filter HeegaardFloer Manifold Metric Set SeibergWitten.VortexSurface
open SymmetricProductSpace Topology
open scoped ComplexConjugate ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The quarter turn takes each vector to its positive side. -/
theorem im_conj_mul_quarterTurn_nonneg {ν : ℂ} (hν : 0 < ν.im) (a : ℂ) :
    0 ≤ (conj a * quarterTurn ν a).im := by
  have h1 : (conj a * quarterTurn ν a).im =
      ((a.re * ν.im - a.im * ν.re) ^ 2 + a.im ^ 2) / ν.im := by
    rw [eq_div_iff hν.ne']
    simp [quarterTurn]
    field_simp
    ring
  rw [h1]
  positivity

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

theorem zeroSign_eq (j : Fin g ⊕ Fin g) : zeroSign j = 1 ∨ zeroSign j = -1 := by
  cases j <;> simp [zeroSign]

private theorem neg_zeroSign_eq (j : Fin g ⊕ Fin g) : -zeroSign j = 1 ∨ -zeroSign j = -1 := by
  cases j <;> simp [zeroSign]

omit [ChartedSpace ℂ S] in
/-- Tuples without elements have no points. -/
theorem nonempty_of_mem_points {x : SymmetricProductSpace S g} {p : S} (hp : p ∈ points x) :
    Nonempty (Fin g) := by
  obtain ⟨v, rfl⟩ := SymmetricProductSpace.mk_surjective x
  exact ⟨(mem_points_mk.1 hp).choose⟩

namespace AlignedField

/-- The lines behind the pages do not meet each other. -/
theorem eq_of_line_eq (N : AlignedField F A H P ν ε δ μ B) {i j : Fin g ⊕ Fin g} {p p' : ℂ × ℝ}
    (hp : p ∈ lineDomain δ μ (-δ) (N.delay i)) (hp' : p' ∈ lineDomain δ μ (-δ) (N.delay j))
    (h : N.line i p = N.line j p') : i = j ∧ p.2 = p'.2 := by
  obtain rfl | hij := eq_or_ne i j
  · obtain ⟨k, rfl⟩ := ((N.isLineStrip i).eq_iff p p' hp hp').1 h
    exact ⟨rfl, rfl⟩
  · exact absurd (.inr ⟨p', hp', h.symm⟩)
      (disjoint_left.1 (N.disjoint hij) (.inr ⟨p, hp, rfl⟩))

/-- The points of the strip times the surface that belong to the lines near the pages. -/
theorem discMap_eq (N : AlignedField F A H P ν ε δ μ B) (j : Fin g ⊕ Fin g) {z : ℂ}
    (hz : |z.im| < δ) (s : ℝ) {t : ℝ} (ht : t ∈ Ioo (-δ) (μ / 16)) :
    discMap F.height F.page (⟨1 / 2 + zeroSign j * (1 / 2 - ε + t), s⟩, P j z) =
      (s, N.line j (z, t)) := by
  rw [N.line_eq_page j z t hz ht, discMap, N.height_eq_zero j z hz, sub_zero]
  congr 3
  ring

theorem isOpen_strip (N : AlignedField F A H P ν ε δ μ B) (η : ℝ) (j : Fin g ⊕ Fin g) :
    IsOpen (N.strip η j) :=
  (isOpen_Ioo.preimage continuous_snd).inter (isOpen_lt (f := fun p : ℂ × ℝ => |p.1.im|)
    (by fun_prop) (continuous_const.mul
      ((contDiff_neckHeight H.contDiff_stretch).continuous.comp continuous_snd)))

theorem delay_pos (N : AlignedField F A H P ν ε δ μ B) (hμ : 0 < μ) (hd : 0 ≤ d)
    (j : Fin g ⊕ Fin g) : 0 < N.delay j :=
  lt_of_le_of_lt (by positivity) (N.lt_delay j)

namespace IsGuided

variable {N : AlignedField F A H P ν ε δ μ B} {K κ ℓ η : ℝ} {q : ℂ → SymmetricProductSpace S g}
  {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
  {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} (h : N.IsGuided K κ ℓ η q G ξ V)

include h

/-- The edges of the pages lie in the collars. -/
theorem abs_im_edge_lt (hμ : 0 < μ) (hd : 0 ≤ d) (j : Fin g ⊕ Fin g) (s : ℝ) :
    0 < δ ∧ |(ξ j (s, 0)).im| < δ := by
  obtain ⟨h1, h2⟩ := (h.curve_mem j hμ s ⟨le_rfl, N.delay_pos hμ hd j⟩).2
  exact ⟨by linarith [h1.1], by simpa using h2⟩

/-- The points of the disc in the collars belong to the surface behind the pages. -/
theorem exists_line_eq {ζ : ℂ} {t : ℝ} (ht : t ∈ Ioc (-ℓ) 0) (ht' : t ∈ Ioo (-δ) (μ / 16))
    (hξ : ∀ i, |(ξ i (ζ.im, t)).im| < δ) (hζ : ζ.re = ε - t ∨ ζ.re = 1 - ε + t) {p : S}
    (hp : p ∈ points (narrowDisc ε μ q ζ)) :
    ∃ i, discMap F.height F.page (ζ, p) = (ζ.im, N.line i (ξ i (ζ.im, t), t)) := by
  obtain ⟨k⟩ := nonempty_of_mem_points hp
  obtain ⟨j, hj⟩ : ∃ j : Fin g ⊕ Fin g, ζ = ⟨1 / 2 + zeroSign j * (1 / 2 - ε + t), ζ.im⟩ := by
    obtain h1 | h1 := hζ
    · exact ⟨.inr k, Complex.ext (by rw [h1]; simp [zeroSign]; ring) rfl⟩
    · exact ⟨.inl k, Complex.ext (by rw [h1]; simp [zeroSign]; ring) rfl⟩
  obtain ⟨i, hi, rfl⟩ := (h.points_eq j ζ.im t ht p).1 (hj ▸ hp)
  refine ⟨i, Eq.trans ?_ (N.discMap_eq i (hξ i) ζ.im ht')⟩
  rw [hi, ← hj]

/-- The edges of the disc are on the lines behind the pages. -/
theorem exists_line_eq_edge (hμ : 0 < μ) (hℓ : 0 < ℓ) (hd : 0 ≤ d) {ζ : ℂ} {p : S}
    (hp : p ∈ points (narrowDisc ε μ q ζ)) (hζ : ζ.re = ε ∨ ζ.re = 1 - ε) :
    ∃ i, discMap F.height F.page (ζ, p) = (ζ.im, N.line i (ξ i (ζ.im, 0), 0)) := by
  obtain ⟨k⟩ := nonempty_of_mem_points hp
  have h1 (i : Fin g ⊕ Fin g) := h.abs_im_edge_lt hμ hd i ζ.im
  exact h.exists_line_eq ⟨by linarith, le_rfl⟩ ⟨by linarith [(h1 (.inl k)).1], by linarith⟩
    (fun i => (h1 i).2) (by simpa using hζ) hp

/-- **The surface of a disc in the coordinates of the lines** behind the pages. -/
theorem mem_surface_iff (hμ : 0 < μ) (hℓ : 0 < ℓ) (hd : 0 ≤ d) (hB : H.radius 0 < B)
    (hε : ε ∈ Ioo 0 (1 / 2)) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A)
    {j : Fin g ⊕ Fin g} {p : ℂ × ℝ} (hp : p ∈ lineDomain δ μ (-δ) (N.delay j)) {x : ℝ × M}
    (hx : N.line j p = x.2)
    (h0 : p.2 ≤ 0 → -ℓ < p.2 ∧ 2 * ε - 1 < p.2 ∧ ∀ i, |(ξ i (x.1, p.2)).im| < δ) :
    x ∈ N.surface q ξ ↔ N.line j (ξ j (x.1, p.2), p.2) = x.2 := by
  have hδ := (h.abs_im_edge_lt hμ hd j 0).1
  have hi (i : Fin g ⊕ Fin g) (t : ℝ) (ht : (ξ i (x.1, t), t) ∈ lineDomain δ μ (-δ) (N.delay i))
      (hxi : N.line i (ξ i (x.1, t), t) = x.2) : N.line j (ξ j (x.1, p.2), p.2) = x.2 := by
    obtain ⟨rfl, rfl⟩ := N.eq_of_line_eq ht hp (hxi.trans hx.symm)
    exact hxi
  constructor
  · rintro ((⟨ζ, hζ, p', hp', hpc, rfl⟩ | ⟨i, t, ht, hxi⟩) | ⟨i, r, hr, hxi⟩)
    · have h1 : (p', 2 - ζ.re) ∈ F.page.source :=
        PlugField.mem_page_source_of_mem_Ioo hpc
          ⟨by linarith [hζ.2, hε.1], by linarith [hζ.1, hε.1]⟩
      obtain h2 | h2 := le_or_gt p.2 0
      · obtain ⟨h3, h4, h5⟩ := h0 h2
        have hpδ := hp.2.trans_le (mul_exp_max_le hδ.le hμ _)
        have h6 : p.2 ∈ Ioo (-δ) (μ / 16) := ⟨hp.1.1, by linarith⟩
        have h7 := F.page.injOn (N.page_mem j p.1 p.2 hpδ h6) h1
          ((N.line_eq_page j p.1 p.2 hpδ h6).symm.trans hx)
        have h8 : P j p.1 = p' := congrArg Prod.fst h7
        have h9 : ζ.re = 1 / 2 + zeroSign j * (1 / 2 - ε + p.2) := by
          have h9 : 3 / 2 - zeroSign j * (1 / 2 - ε + p.2) = 2 - ζ.re := congrArg Prod.snd h7
          linarith
        have h10 : (discMap F.height F.page (ζ, p')).1 = ζ.im := by
          simp [discMap, ← h8, N.height_eq_zero j p.1 hpδ]
        rw [h10] at hi h5 ⊢
        obtain ⟨i, hi'⟩ := h.exists_line_eq ⟨h3, h2⟩ h6 h5 (by
          obtain h11 | h11 := zeroSign_eq j <;> rw [h11] at h9
          · exact .inr (by linarith)
          · exact .inl (by linarith)) hp'
        refine hi i p.2 ⟨⟨hp.1.1, ?_⟩, ?_⟩ (congrArg Prod.snd hi').symm
        · exact h2.trans_lt (N.delay_pos hμ hd i)
        · simpa [h2] using h5 i
      · have h3 : ζ.re = ε ∨ ζ.re = 1 - ε := by
          by_contra h3
          rw [not_or] at h3
          have h4 : N.line j p = F.page (p', 2 - ζ.re) := hx
          refine hF _ h1 ⟨?_, ?_⟩ (h4 ▸ N.line_mem j p hp h2)
          · linarith [lt_of_le_of_ne hζ.2 h3.2]
          · linarith [lt_of_le_of_ne hζ.1 (Ne.symm h3.1)]
        obtain ⟨i, h4⟩ := h.exists_line_eq_edge hμ hℓ hd hp' h3
        have h5 := (h.curve_mem i hμ ζ.im ⟨le_rfl, N.delay_pos hμ hd i⟩).2
        exact absurd (N.eq_of_line_eq h5 hp ((congrArg Prod.snd h4).symm.trans hx.symm)).2.symm
          h2.ne'
    · exact hi i t ((h.curve_mem i hμ x.1 ht).2) hxi
    · exact absurd (hx.trans hxi.symm) (N.line_ne_axis hB hp hr)
  · intro hxj
    obtain h1 | h1 := le_or_gt 0 p.2
    · exact .inl (.inr ⟨j, p.2, ⟨h1, hp.1.2⟩, hxj⟩)
    · obtain ⟨h2, h3, h4⟩ := h0 h1.le
      have h5 : p.2 ∈ Ioo (-δ) (μ / 16) := ⟨hp.1.1, by linarith⟩
      refine .inl (.inl ⟨⟨1 / 2 + zeroSign j * (1 / 2 - ε + p.2), x.1⟩, ?_, P j (ξ j (x.1, p.2)),
        (h.points_eq j x.1 p.2 ⟨h2, h1.le⟩ _).2 ⟨j, rfl, rfl⟩, fun h6 => ?_,
        (N.discMap_eq j (h4 j) x.1 h5).trans (Prod.ext rfl hxj)⟩)
      · obtain h6 | h6 := zeroSign_eq j <;> rw [h6] <;> constructor <;> simp only <;> linarith
      · have h7 := N.page_mem j _ p.2 (h4 j) h5
        rw [F.page_source] at h7
        exact h7.1 h6

theorem contDiffAt_curve (j : Fin g ⊕ Fin g) (s : ℝ) {t : ℝ} (ht : t ∈ Ioo (-ℓ) (N.delay j)) :
    ∀ᶠ y in 𝓝 (s, t), ContDiffAt ℝ ∞ (ξ j) y := by
  have hU : IsOpen ((univ : Set ℝ) ×ˢ Ioo (-ℓ) (N.delay j)) := isOpen_univ.prod isOpen_Ioo
  filter_upwards [hU.mem_nhds ⟨trivial, ht⟩] with y hy
    using (h.isGuide j).contDiffOn_curve.contDiffAt (hU.mem_nhds hy)

/-- A box in which the coordinates along the lines are defined. -/
theorem exists_box (hμ : 0 < μ) (hℓ : 0 < ℓ) (hd : 0 ≤ d) (hε : ε < 1 / 2) (j : Fin g ⊕ Fin g)
    (s : ℝ) {t : ℝ} (ht : t ∈ Ico 0 (N.delay j)) : ∃ r > 0, ∀ y : ℝ × ℝ,
      |y.1 - s| < r → |y.2 - t| < r → (ξ j y, y.2) ∈ lineDomain δ μ (-δ) (N.delay j) ∧
        (y.2 ≤ 0 → -ℓ < y.2 ∧ 2 * ε - 1 < y.2 ∧ ∀ i, |(ξ i y).im| < δ) := by
  have h1 : ∀ᶠ y : ℝ × ℝ in 𝓝 (s, t), (ξ j y, y.2) ∈ lineDomain δ μ (-δ) (N.delay j) :=
    ((h.contDiffAt_curve j s ⟨by linarith [ht.1], ht.2⟩).self_of_nhds.continuousAt.prodMk
      continuousAt_snd).eventually_mem
        ((N.isLineStrip j).isOpen.mem_nhds ((h.curve_mem j hμ s ht).2))
  have h2 : ∀ᶠ y : ℝ × ℝ in 𝓝 (s, t),
      y.2 ≤ 0 → -ℓ < y.2 ∧ 2 * ε - 1 < y.2 ∧ ∀ i, |(ξ i y).im| < δ := by
    have h3 (k : ℝ) (hk : k < t) : ∀ᶠ y : ℝ × ℝ in 𝓝 (s, t), k < y.2 :=
      (continuous_snd.tendsto (s, t)).eventually (lt_mem_nhds hk)
    obtain rfl | h0 := eq_or_lt_of_le ht.1
    · have h4 : ∀ᶠ y : ℝ × ℝ in 𝓝 (s, 0), ∀ i, |(ξ i y).im| < δ := eventually_all.2 fun i => by
        exact (continuous_im.abs.continuousAt.comp (h.contDiffAt_curve i s
          ⟨by linarith, N.delay_pos hμ hd i⟩).self_of_nhds.continuousAt).eventually
            (eventually_lt_nhds (h.abs_im_edge_lt hμ hd i s).2)
      filter_upwards [h3 (-ℓ) (by linarith), h3 (2 * ε - 1) (by linarith), h4] with y h5 h6 h7 _
        using ⟨h5, h6, h7⟩
    · filter_upwards [h3 0 h0] with y h5 h6 using absurd h6 (not_le.2 h5)
  obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
  exact ⟨r, hr, fun y hy hy' => h3 y (by
    rw [mem_ball, Prod.dist_eq]
    exact max_lt hy hy')⟩

/-- Near the lines behind the pages the surface is the graph of the curve. -/
theorem eventually_mem_surface_iff (hμ : 0 < μ) (hℓ : 0 < ℓ) (hd : 0 ≤ d) (hB : H.radius 0 < B)
    (hε : ε ∈ Ioo 0 (1 / 2)) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A)
    {j : Fin g ⊕ Fin g} {s t : ℝ} {r : ℝ} (hr : 0 < r) (hD : ∀ y : ℝ × ℝ,
      |y.1 - s| < r → |y.2 - t| < r → (ξ j y, y.2) ∈ lineDomain δ μ (-δ) (N.delay j) ∧
        (y.2 ≤ 0 → -ℓ < y.2 ∧ 2 * ε - 1 < y.2 ∧ ∀ i, |(ξ i y).im| < δ)) :
    ∀ᶠ x in 𝓝 (s, N.line j (ξ j (s, t), t)), x ∈ N.surface q ξ ↔
      ∃ t', |t' - t| < r ∧ N.line j (ξ j (x.1, t'), t') = x.2 := by
  have hτ : -zeroSign j ≠ 0 := by obtain h1 | h1 := neg_zeroSign_eq j <;> simp [h1]
  have h1 : (ξ j (s, t), t) ∈ lineDomain δ μ (-δ) (N.delay j) :=
    (hD (s, t) (by simpa) (by simpa)).1
  have h2 := (N.isLineStrip j).isLocalDiffeomorphAt hτ h1
  have h3 : Tendsto (fun x : ℝ × M => h2.localInverse x.2) (𝓝 (s, N.line j (ξ j (s, t), t)))
      (𝓝 (ξ j (s, t), t)) := by
    have h3 := h2.localInverse_contMDiffAt.continuousAt.tendsto
    rw [h2.localInverse_left_inv h2.localInverse_mem_target] at h3
    exact h3.comp (continuous_snd.tendsto _)
  have h4 : ∀ᶠ x : ℝ × M in 𝓝 (s, N.line j (ξ j (s, t), t)), N.line j (h2.localInverse x.2) = x.2 :=
    (continuous_snd.tendsto (s, N.line j (ξ j (s, t), t))).eventually
      h2.localInverse_eventuallyEq_right
  have h5 : ∀ᶠ x : ℝ × M in 𝓝 (s, N.line j (ξ j (s, t), t)), |x.1 - s| < r :=
    (((continuous_fst.sub continuous_const).abs).tendsto' _ 0 (by simp)).eventually
      (eventually_lt_nhds hr)
  have h6 : ∀ᶠ p : ℂ × ℝ in 𝓝 (ξ j (s, t), t), |p.2 - t| < r :=
    (((continuous_snd.sub continuous_const).abs).tendsto' _ 0 (by simp)).eventually
      (eventually_lt_nhds hr)
  filter_upwards [h4, h5, h3.eventually h6,
    h3.eventually ((N.isLineStrip j).isOpen.mem_nhds h1)] with x e1 e2 e3 e4
  rw [h.mem_surface_iff hμ hℓ hd hB hε hF e4 e1 (hD (x.1, (h2.localInverse x.2).2) e2 e3).2]
  refine ⟨fun h7 => ⟨_, e3, h7⟩, fun ⟨t', ht', h7⟩ => ?_⟩
  obtain ⟨-, h8⟩ := N.eq_of_line_eq (hD (x.1, t') e2 ht').1 e4 (h7.trans e1.symm)
  rwa [← h8]

/-- The surface behind the pages is holomorphic. -/
theorem isCurveAt_line (hμ : 0 < μ) (hℓ : 0 < ℓ) (hd : 0 ≤ d) (hB : H.radius 0 < B)
    (hε : ε ∈ Ioo 0 (1 / 2)) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A)
    (j : Fin g ⊕ Fin g) (s : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 (N.delay j)) :
    IsCurveAt G (N.surface q ξ) (s, N.line j (ξ j (s, t), t)) := by
  obtain ⟨r, hr, hD⟩ := h.exists_box hμ hℓ hd hε.2 j s ⟨ht.1.le, ht.2⟩
  refine (N.isLineStrip j).isCurveAt (ν := N.turn j) (V := fun y => V j (y.1, ξ j y, y.2))
    (x := (s, t)) (neg_zeroSign_eq j) hr (h.contDiffAt_curve j s ⟨by linarith [ht.1], ht.2⟩)
    (fun y hy hy' => (hD y hy hy').1) ?_ (h.eventually_mem_surface_iff hμ hℓ hd hB hε hF hr hD)
  filter_upwards [(continuous_snd.tendsto (s, t)).eventually (isOpen_Ioo.mem_nhds ht)] with y hy
  have h1 := h.mem_strip hμ j y.1 hy
  obtain ⟨k, hk, h2⟩ := (h.isGuide j).exists_smul_eq y.1 y.2 hy
  refine ⟨h.frame_eq _, h.isLineMap j _ h1, h.im_turn_pos j _ h1,
    (h.isGuide j).turnSq_eq_one y.1 y.2 hy, h.vector_field j y.1 _ h1, k, hk, h2.trans ?_⟩
  simp [sub_eq_add_neg]

/-- The surface is holomorphic at the edges of the pages. -/
theorem isCurveAt_edge [T2Space M] (hμ : 0 < μ) (hℓ : 0 < ℓ) (hd : 0 ≤ d) (hB : H.radius 0 < B)
    (hε : ε ∈ Ioo 0 (1 / 2)) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A)
    (j : Fin g ⊕ Fin g) (s : ℝ) : IsCurveAt G (N.surface q ξ) (s, N.line j (ξ j (s, 0), 0)) := by
  have hj := N.delay_pos hμ hd j
  obtain ⟨r, hr, hD⟩ := h.exists_box hμ hℓ hd hε.2 j s ⟨le_rfl, hj⟩
  have h0 := (hD (s, 0) (by simpa) (by simpa)).1
  have hξ := h.contDiffAt_curve j s (t := 0) ⟨by linarith, hj⟩
  have hp : ContinuousAt (fun y : ℝ × ℝ => (ξ j y, y.2)) (s, 0) :=
    hξ.self_of_nhds.continuousAt.prodMk continuousAt_snd
  refine (N.isLineStrip j).isCurveAt (ν := N.turn j) (V := fun _ => (0, 1))
    (x := (s, 0)) (neg_zeroSign_eq j) hr hξ
    (fun y hy hy' => (hD y hy hy').1) ?_ (h.eventually_mem_surface_iff hμ hℓ hd hB hε hF hr hD)
  have h1 : ∀ᶠ y : ℝ × ℝ in 𝓝 (s, 0), y.2 ∈ Ioo (-μ) (μ / 16) :=
    (continuous_snd.tendsto (s, (0 : ℝ))).eventually
      (isOpen_Ioo.mem_nhds ⟨by simpa, by simp only; positivity⟩)
  have h2 : ContinuousAt (N.line j) (ξ j (s, 0), 0) :=
    ((N.isLineStrip j).contMDiffAt _ h0).continuousAt
  have h3 := h.eventually_field_eq_line hμ h0 fun h3 => absurd h3.1 (not_le.2 (by positivity))
  filter_upwards [h1, hp.eventually ((N.isLineStrip j).isOpen.mem_nhds h0),
    hp.eventually (h2.eventually h3)] with y e1 e2 e3
  have h4 : μ * (d + 2) < N.delay j := N.lt_delay j
  have h5 : N.IsLineMap (-zeroSign j) (N.turn j (ξ j y, y.2)) (N.line j) (ξ j y, y.2) := by
    rw [turn, stripTurn, if_pos (by linarith [e1.2] : y.2 < μ)]
    exact N.isLineMap j _ _ ⟨e2.1.1, by nlinarith [e1.2]⟩ e2.2
  have h6 := h5.im_pos
  have h7 := (h.isGuide j).fderiv_apply y.1 y.2 e1
  have h8 : -zeroSign j * -zeroSign j = 1 := by obtain h8 | h8 := neg_zeroSign_eq j <;> simp [h8]
  refine ⟨h.frame_eq _, h5, h6, by simp [turnSq], ?_, 1 + (conj (fderiv ℝ (ξ j) y (1, 0)) *
    quarterTurn (N.turn j (ξ j y, y.2)) (fderiv ℝ (ξ j) y (1, 0))).im,
      by linarith [im_conj_mul_quarterTurn_nonneg h6 (fderiv ℝ (ξ j) y (1, 0))], ?_⟩
  · rw [h5.mfderiv_apply, smul_smul, h8, one_smul, e3, ExactField.vector, h.frame_eq]
    rfl
  · have h9 : fderiv ℝ (ξ j) y (0, 1) = (-zeroSign j : ℝ) *
      quarterTurn (N.turn j (ξ j y, y.2)) (fderiv ℝ (ξ j) y (1, 0)) := by simpa using h7
    rw [h9, mul_left_comm, im_ofReal_mul, ← mul_assoc, h8, one_mul]
    simp

/-- Along the lines behind the pages the field has length one, to second order. -/
theorem dotProduct_self_line (hμ : 0 < μ) (j : Fin g ⊕ Fin g) (s : ℝ) {t : ℝ}
    (ht : t ∈ Ioo 0 (N.delay j)) :
    (G s).field (N.line j (ξ j (s, t), t)) ⬝ᵥ (G s).field (N.line j (ξ j (s, t), t)) = 1 ∧
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun q : ℝ × M => (G q.1).field q.2 ⬝ᵥ (G q.1).field q.2)
        (s, N.line j (ξ j (s, t), t)) = 0 := by
  have h1 := h.mem_strip hμ j s ht
  refine ⟨(h.exists_leftMul_eq hμ j s t ht).1, (N.isLineStrip j).mfderiv_dotProduct_self
    (ν := N.turn j) (V := V j) (x := (s, ξ j (s, t), t)) (neg_zeroSign_eq j)
    ((h.curve_mem j hμ s ⟨ht.1.le, ht.2⟩).2) ?_ ((h.isGuide j).hasFDerivAt_turnSq s t ht)⟩
  filter_upwards [(continuous_snd.tendsto (s, ξ j (s, t), t)).eventually
    ((N.isOpen_strip η j).mem_nhds h1)] with y hy
  exact ⟨h.frame_eq _, h.isLineMap j _ hy, h.im_turn_pos j _ hy, h.vector_field j y.1 _ hy⟩

end IsGuided

end AlignedField

end SeibergWitten.HeegaardPlug
