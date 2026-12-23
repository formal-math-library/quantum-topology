/-
The surface of a holomorphic disc near the short orbit.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedSurface

/-!
# The surface of a disc near the short orbit

The surface of a holomorphic disc runs in the pages of an aligned field, along the lines behind them
and on the axes of the handles. Only the part in the pages comes near the short orbit, at bounded
parameters of the disc. Off the pages and the lines near them the surface does not move.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.eventually_height_eq_zero`: the height of the pages in
  the collars.
* `SeibergWitten.HeegaardPlug.IsPlugDiagram.exists_abs_im_le`: the disc near the basepoint.
* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.mem_surface_iff_of_mem_short`: the surface near
  the short orbit.
* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.mem_surface_of_mem`: the part of the surface
  that does not move.
-/

open Complex Filter FloerAnalysis HeegaardFloer Metric Set SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ} {F : PlugField o ι a b c thin T L}
  {A : Set M} {w d : ℝ} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

namespace AlignedField

/-- In the collars the height of the pages is zero. -/
theorem eventually_height_eq_zero (N : AlignedField F A H P ν ε δ μ B) (hμ : 0 < μ)
    (hd : 0 ≤ d) (j : Fin g ⊕ Fin g) {z : ℂ} (hz : |z.im| < δ) :
    ∀ᶠ p in 𝓝 (P j z), F.height p = 0 := by
  have hδ : 0 < δ := (abs_nonneg _).trans_lt hz
  have h0 : (0 : ℝ) ∈ Ioo (-δ) (μ / 16) := ⟨by linarith, by positivity⟩
  have hD : (z, (0 : ℝ)) ∈ lineDomain δ μ (-δ) (N.delay j) :=
    ⟨⟨by simpa, N.delay_pos hμ hd j⟩, by simpa⟩
  have hs : -zeroSign j ≠ 0 := by obtain h | h := zeroSign_eq j <;> simp [h]
  obtain ⟨Φ, h1, hΦ⟩ := (N.isLineStrip j).isLocalDiffeomorphAt hs hD
  have h2 : map (N.line j) (𝓝 (z, 0)) = 𝓝 (N.line j (z, 0)) := by
    rw [hΦ h1, map_congr (hΦ.eventuallyEq_of_mem (Φ.open_source.mem_nhds h1))]
    exact Φ.toOpenPartialHomeomorph.map_nhds_eq h1
  have h3 := N.page_mem j z 0 hz h0
  have h4 : ∀ᶠ x in 𝓝 (N.line j (z, 0)), ∃ p : ℂ × ℝ, |p.1.im| < δ ∧ p.2 ∈ Ioo (-δ) (μ / 16) ∧
      N.line j p = x := by
    rw [← h2, eventually_map]
    have h5 : Continuous fun p : ℂ × ℝ => |p.1.im| := by fun_prop
    filter_upwards [h5.continuousAt.eventually (gt_mem_nhds hz),
      continuousAt_snd.eventually (isOpen_Ioo.mem_nhds h0)] with p h6 h7 using ⟨p, h6, h7, rfl⟩
  rw [N.line_eq_page j z 0 hz h0] at h4
  set t₀ := 3 / 2 - zeroSign j * (1 / 2 - ε + 0)
  have h5 : ContinuousAt (fun p : S => (p, t₀)) (P j z) := by fun_prop
  filter_upwards [h5.eventually ((F.page.continuousAt h3).eventually h4),
    h5.eventually (F.page.open_source.mem_nhds h3)] with p ⟨q, h6, h7, h8⟩ h9
  rw [N.line_eq_page j q.1 q.2 h6 h7] at h8
  have h10 : P j q.1 = p := congrArg Prod.fst (F.page.injOn (N.page_mem j q.1 q.2 h6 h7) h9 h8)
  exact h10 ▸ N.height_eq_zero j q.1 h6

/-- The axes of the handles do not meet the tube about the short orbit. -/
theorem axis_notMem_short (N : AlignedField F A H P ν ε δ μ B) (hT : 6 < T) (hTi : Irrational T)
    (hμ : 0 < μ) (hd : 0 ≤ d) (hδ : 0 < δ) (j : Fin g ⊕ Fin g) {r : ℝ} (hr : r ∈ Ico 0 B) :
    N.handle j (spacePoint (r, 0)) ∉ F.short.image F.short.radius := by
  rintro ⟨p, hp, h⟩
  obtain h0 | h0 := eq_or_lt_of_le hr.1
  · have h1 : spacePoint (r, 0) = 0 := by
      ext i
      fin_cases i <;> simp [spacePoint, ← h0]
    rw [h1, N.handle_zero] at h
    have h2 : F.field (F.short p) = 0 := by
      rw [h]
      obtain i | i := j
      · exact (F.isFlatZero_lower i).field_zero
      · exact (F.isFlatZero_upper i).field_zero
    rw [F.field_short p hp] at h2
    exact one_ne_zero (congrFun h2 0)
  · obtain ⟨t, h1, h2⟩ := N.exists_page_eq_axis j r ⟨h0, hr.2⟩
    exact PlugField.page_ne_short_of_height hT hTi h1
      (N.eventually_height_eq_zero hμ hd j (by simpa)) hp (h2.trans h.symm)

/-- The lines behind the pages do not meet the tube about the short orbit. -/
theorem line_notMem_short (N : AlignedField F A H P ν ε δ μ B) (hT : 6 < T) (hTi : Irrational T)
    (hμ : 0 < μ) (hd : 0 ≤ d) (j : Fin g ⊕ Fin g) {p : ℂ × ℝ}
    (hp : p ∈ lineDomain δ μ (-δ) (N.delay j)) : N.line j p ∉ F.short.image F.short.radius := by
  rintro ⟨p', hp', h⟩
  have hδ : 0 < δ := by
    by_contra! h1
    have := (abs_nonneg _).trans_lt hp.2
    nlinarith [Real.exp_pos (-2 * max p.2 0 / μ)]
  obtain ⟨t, h1, h2⟩ := N.exists_page_eq_line j p hp
  exact PlugField.page_ne_short_of_height hT hTi h1 (N.eventually_height_eq_zero hμ hd j
    (hp.2.trans_le (mul_exp_max_le hδ.le hμ _))) hp' (h2.trans h.symm)

end AlignedField

section Disc

variable [RiemannSurface S] [CompactSpace S] {x y : SymmetricProductSpace S g}
  {f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}

/-- The parameters of the narrow disc are those of the disc, off the edges. -/
theorem narrow_mem {ε μ : ℝ} (hε : ε < 1 / 2) (hμ : 0 < μ) {ζ : ℂ} (hζ : ζ.re ∈ Icc ε (1 - ε)) :
    (ζ - (ε - μ : ℝ)) / (1 - 2 * ε + 2 * μ : ℝ) ∈ verticalStrip 0 1 := by
  have h0 : 0 < 1 - 2 * ε + 2 * μ := by linarith
  change ((ζ - (ε - μ : ℝ)) / (1 - 2 * ε + 2 * μ : ℝ)).re ∈ Ioo 0 1
  rw [div_ofReal_re, sub_re, ofReal_re]
  exact ⟨div_pos (by linarith [hζ.1]) h0, (div_lt_one h0).2 (by linarith [hζ.2])⟩

omit [CompactSpace S] in
/-- At early and late times a disc does not come near the basepoint. -/
theorem IsPlugDiagram.exists_forall_notMem (hD : IsPlugDiagram a b c T)
    (hf : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y f) :
    ∃ R : ℝ, ∀ ζ ∈ verticalStrip 0 1, R < |ζ.im| → ∀ p ∈ points (stripForm f (ζ.re, ζ.im)),
      p ∉ c.symm '' closedBall 0 1 := by
  have hK : IsClosed (c.symm '' closedBall (0 : ℂ) 1) :=
    ((isCompact_closedBall 0 1).image_of_continuousOn (c.continuousOn_symm.mono
      ((closedBall_subset_closedBall (by norm_num)).trans hD.closedBall_subset))).isClosed
  have h1 {z : SymmetricProductSpace S g} (hz : z ∈ torus (range ∘ a)) :
      {s | ∀ p ∈ points s, p ∈ (c.symm '' closedBall (0 : ℂ) 1)ᶜ} ∈ 𝓝 z := by
    refine (isOpen_setOf_forall_mem hK.isOpen_compl).mem_nhds ?_
    obtain ⟨v, hv, rfl⟩ := hz
    intro p hp hpc
    obtain ⟨k, rfl⟩ := mem_points_mk.1 hp
    exact disjoint_left.1 (hD.disjoint_lower k) (hv k)
      (image_mono (closedBall_subset_closedBall (by norm_num)) hpc)
  have h2 : x ∈ torus (range ∘ a) :=
    hf.1 ⟨-I, by simp⟩ rfl ▸ hf.2.2.1 ⟨-I, by simp⟩ (by simp) (by simp)
  have h3 : y ∈ torus (range ∘ a) :=
    hf.2.1 ⟨I, by simp⟩ rfl ▸ hf.2.2.1 ⟨I, by simp⟩ (by simp) (by simp)
  obtain ⟨R, hR⟩ := StripDisc.exists_mapsTo_halfStrip_bot hf (h1 h2)
  obtain ⟨R', hR'⟩ := StripDisc.exists_mapsTo_halfStrip_top hf (h1 h3)
  refine ⟨max R R', fun ζ hζ h4 p hp => ?_⟩
  obtain h5 | h5 := lt_max_iff.1 (h4.trans_eq (abs_eq_max_neg (a := ζ.im)))
  · exact hR' (x := (ζ.re, ζ.im)) ⟨Ioo_subset_Icc_self hζ, (le_max_right R R').trans h5.le⟩ p hp
  · have h6 := hR (x := (ζ.re, -ζ.im)) ⟨Ioo_subset_Icc_self hζ, (le_max_left R R').trans h5.le⟩ p
    simp only [neg_neg] at h6
    exact h6 hp

omit [CompactSpace S] in
/-- A disc comes near the basepoint at bounded times only. -/
theorem IsPlugDiagram.exists_abs_im_le (hD : IsPlugDiagram a b c T) {ε μ : ℝ} (hε : ε < 1 / 2)
    (hμ : 0 < μ) (hf : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y f) :
    ∃ R : ℝ, ∀ ζ : ℂ, ζ.re ∈ Icc ε (1 - ε) →
      ∀ p ∈ points (narrowDisc ε μ (fun ζ => stripForm f (ζ.re, ζ.im)) ζ),
        p ∈ c.symm '' closedBall 0 1 → |ζ.im| ≤ R := by
  obtain ⟨R, hR⟩ := hD.exists_forall_notMem hf
  have hl : 0 < 1 - 2 * ε + 2 * μ := by linarith
  refine ⟨R * (1 - 2 * ε + 2 * μ), fun ζ hζ p hp hpc => ?_⟩
  by_contra! h1
  refine hR _ (narrow_mem hε hμ hζ) ?_ p hp hpc
  rwa [div_ofReal_im, sub_im, ofReal_im, sub_zero, abs_div, abs_of_pos hl, lt_div_iff₀ hl]

end Disc

namespace AlignedField

namespace IsGuided

variable {N : AlignedField F A H P ν ε δ μ B} {K κ ℓ η : ℝ} {q : ℂ → SymmetricProductSpace S g}
  {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {V' : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}
  (h : N.IsGuided K κ ℓ η q G ξ V')

include h

/-- At the edges of the pages the disc does not meet the basepoint. -/
theorem re_mem_Ioo (hμ : 0 < μ) (hℓ : 0 < ℓ) (hd : 0 ≤ d) {ζ : ℂ} (hζ : ζ.re ∈ Icc ε (1 - ε))
    (hp : c.symm 0 ∈ points (narrowDisc ε μ q ζ)) : ζ.re ∈ Ioo ε (1 - ε) := by
  by_contra h0
  have h1 : ζ.re = ε ∨ ζ.re = 1 - ε := by
    by_contra! h1
    exact h0 ⟨lt_of_le_of_ne hζ.1 h1.1.symm, lt_of_le_of_ne hζ.2 h1.2⟩
  obtain ⟨k, -⟩ : ∃ k : Fin g, True := by
    obtain ⟨v, hv⟩ := SymmetricProductSpace.mk_surjective (narrowDisc ε μ q ζ)
    obtain ⟨k, -⟩ := mem_points_mk.1 (hv ▸ hp)
    exact ⟨k, trivial⟩
  obtain ⟨j, hj⟩ : ∃ j : Fin g ⊕ Fin g, ζ = ⟨1 / 2 + zeroSign j * (1 / 2 - ε + 0), ζ.im⟩ := by
    obtain h2 | h2 := h1
    · exact ⟨.inr k, Complex.ext (by rw [h2]; simp [zeroSign]) rfl⟩
    · exact ⟨.inl k, Complex.ext (by rw [h2]; simp [zeroSign]; ring) rfl⟩
  rw [hj] at hp
  obtain ⟨i, -, hi⟩ := (h.points_eq j ζ.im 0 ⟨by linarith, le_rfl⟩ _).1 hp
  obtain ⟨h2, h3⟩ := h.abs_im_edge_lt hμ hd i ζ.im
  have h4 := N.page_mem i _ 0 h3 ⟨by linarith, by positivity⟩
  rw [F.page_source] at h4
  exact h4.1 hi.symm

/-- In the tube about the short orbit the surface of a disc runs in the pages. -/
theorem mem_surface_iff_of_mem_short (hT : 6 < T) (hTi : Irrational T) (hμ : 0 < μ) (hd : 0 ≤ d)
    (hB : H.radius 0 < B) {x : ℝ × M} (hx : x.2 ∈ F.short.image F.short.radius) :
    x ∈ N.surface q ξ ↔
      ∃ ζ : ℂ, ζ.re ∈ Icc ε (1 - ε) ∧ ∃ p ∈ points (narrowDisc ε μ q ζ), p ≠ c.symm 0 ∧
        discMap F.height F.page (ζ, p) = x := by
  refine ⟨?_, fun h1 => .inl (.inl h1)⟩
  rintro ((h1 | ⟨j, t, ht, h1⟩) | ⟨j, r, hr, h1⟩)
  · exact h1
  · exact absurd (h1 ▸ hx) (N.line_notMem_short hT hTi hμ hd j (h.curve_mem j hμ x.1 ht).2)
  · have h2 := (h.abs_im_edge_lt hμ hd j 0).1
    exact absurd (h1 ▸ hx) (N.axis_notMem_short hT hTi hμ hd h2 j ⟨hr.1, hr.2.trans_lt hB⟩)

/-- The surface of a disc does not meet the short orbit. -/
theorem ne_short_of_mem_surface (hT : 6 < T) (hTi : Irrational T) (hμ : 0 < μ) (hd : 0 ≤ d)
    (hB : H.radius 0 < B) (hε : 0 < ε) {x : ℝ × M} (hx : x ∈ N.surface q ξ) (t : ℝ) :
    x.2 ≠ F.short (t, 0) := by
  intro h0
  have h1 : x.2 ∈ F.short.image F.short.radius :=
    ⟨(t, 0), by simpa using F.short.radius_pos, h0.symm⟩
  obtain ⟨ζ, hζ, p, -, hp, rfl⟩ := (h.mem_surface_iff_of_mem_short hT hTi hμ hd hB h1).1 hx
  have h2 := (F.winding_eq_zero_iff _).2 ⟨t, h0⟩
  rw [discMap, F.winding_page _ (PlugField.mem_page_source_of_mem_Ioo hp
    ⟨by linarith [hζ.2], by linarith [hζ.1]⟩)] at h2
  exact exp_ne_zero _ h2

/-- Off the pages and the lines near them the surface of a disc does not move. -/
theorem mem_surface_of_mem (hμ : 0 < μ) (hd : 0 ≤ d) (hε : ε ∈ Ioo 0 (1 / 2)) {V : Set M}
    (hVp : ∀ q ∈ F.page.source, q.2 ∈ Icc (1 + ε) (2 - ε) → F.page q ∉ V)
    (hVs : ∀ j, ∀ p ∈ N.strip η j, p.2 ≤ N.delay j - μ → N.line j p ∉ V) {s t : ℝ} {x : M}
    (hx : x ∈ V) (hs : (s, x) ∈ N.surface q ξ) : (t, x) ∈ N.surface q ξ := by
  obtain (⟨ζ, hζ, p, -, hp, h1⟩ | ⟨j, τ, hτ, h1⟩) | ⟨j, r, hr, h1⟩ := hs
  · refine absurd hx ?_
    rw [← show F.page (p, 2 - ζ.re) = x from congrArg Prod.snd h1]
    exact hVp _ (PlugField.mem_page_source_of_mem_Ioo hp
      ⟨by linarith [hζ.2, hε.1], by linarith [hζ.1, hε.1]⟩)
      ⟨by linarith [hζ.2], by linarith [hζ.1]⟩
  · obtain h2 | h2 := le_or_gt τ (N.delay j - μ)
    · refine absurd hx ?_
      change N.line j (ξ j (s, τ), τ) = x at h1
      rw [← h1]
      obtain h3 | h3 := eq_or_lt_of_le hτ.1
      · obtain ⟨h4, h5⟩ := h.abs_im_edge_lt hμ hd j s
        have h6 : (0 : ℝ) ∈ Ioo (-δ) (μ / 16) := ⟨by linarith, by positivity⟩
        rw [← h3, N.line_eq_page j _ 0 h5 h6]
        refine hVp _ (N.page_mem j _ 0 h5 h6) ?_
        obtain h7 | h7 := zeroSign_eq j <;> rw [h7] <;> constructor <;> linarith [hε.2]
      · exact hVs j _ ⟨⟨h3, hτ.2⟩, (h.curve_mem j hμ s hτ).1⟩ h2
    · refine .inl (.inr ⟨j, τ, hτ, ?_⟩)
      rw [(h.isGuide j).curve_eq_zero _ _ ⟨h2.le, hτ.2⟩] at h1 ⊢
      exact h1
  · exact .inr ⟨j, r, hr, h1⟩

end IsGuided

end AlignedField

end SeibergWitten.HeegaardPlug
