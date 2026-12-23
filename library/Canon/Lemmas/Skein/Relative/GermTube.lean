/-
Thin bands along a family of germs of relative framed links.
-/
import Canon.Lemmas.Skein.Relative.Classes
import Canon.Lemmas.Skein.Relative.EndCollar
import Canon.Lemmas.Skein.Relative.IsoNarrow
import Canon.Lemmas.Skein.Relative.Push
import Canon.Lemmas.Skein.Wall.GermSlice
import Canon.Lemmas.Skein.Wall.ThinArc

/-!
# Thin bands along a family of germs of relative framed links

An isotopy of relative framed links is usually described along the centre lines of the bands
only: closed curves and arcs move, together with the directions in which the bands leave them,
while the bands of full width may well meet each other on the way.  This file shows that this is
enough, as for framed links (`Skein.FramedLink.isotopic_of_isBandGerm_family`).

The maps `b i`, `a j` *parametrise a relative framed link on the bands of width `ε` with collars
of size `δ`* (`Skein.IsRelLinkParamOn`) when the conditions of `Skein.IsRelLinkParam` hold at the
parameters `|t| ≤ ε` of the closed bands and, for the rectangles, at the parameters `(σ, t)` with
`|t| ≤ ε` or `σ ≤ δ` or `1 - δ ≤ σ`: a band of width `ε` about the centre line together with the
two end collars of full width.  For `ε = 0` this is a *germ* of a relative framed link along its
centre lines and its end collars; for `ε = 1` it is a parametrisation of a relative framed link.

## Main definitions

* `Skein.rectNear δ ε`: the parameters `(σ, t)` of the rectangle `[0, 1] × [-1, 1]` with
  `|t| ≤ ε` or `σ ≤ δ` or `1 - δ ≤ σ`.
* `Skein.IsRelLinkParamOn I N ξ δ ε b a`: the conditions of a parametrisation of a relative
  framed link on the bands of width `ε` with collars of size `δ`.

## Main results

* `Skein.exists_pos_forall_isRelLinkParamOn`: tubular neighbourhoods with a parameter.  A jointly
  smooth family of germs with collars of size `δ > 0`, `u ∈ [0, 1]`, consists of
  parametrisations on the bands of one width `ε > 0`.
* `Skein.IsRelLinkParamOn.isRelLinkParam_narrow`: the bands narrowed by a taper inside the width
  parametrise a relative framed link.
* `Skein.exists_isTaper_isRelFamily_narrow`: one taper narrows a family of germs to a family of
  relative framed links.
* `Skein.eqvGen_relBandIsotopic_of_germ_family`,
  `Skein.Directed.RelSkeinModule.mk_eq_mk_of_germ_family`: if the two ends of a family of germs
  parametrise relative framed links, these are joined by a chain of isotopies of bands and have the
  same class in the relative skein module.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein

open KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W}

/-- The parameters `(σ, t)` of the rectangle `[0, 1] × [-1, 1]` which lie within `ε` of the
centre line, `|t| ≤ ε`, or in one of the two end collars of size `δ`, `σ ≤ δ` or `1 - δ ≤ σ`. -/
def rectNear (δ ε : ℝ) : Set (ℝ × ℝ) :=
  {p | p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ∧ (|p.2| ≤ ε ∨ p.1 ≤ δ ∨ 1 - δ ≤ p.1)}

variable (I N ξ) in
/-- The maps `b i` and `a j` **parametrise a relative framed link on the bands of width `ε` with
collars of size `δ`**, in the region `N` with the framed points `ξ`: the conditions of
`Skein.IsRelLinkParam` hold at the parameters `(s, t)`, `|t| ≤ ε`, of the closed bands and at the
parameters of the rectangles in `Skein.rectNear δ ε`, that is within `ε` of the centre line or in
one of the two end collars of size `δ`.  Nothing is asked of the other parameters.  For `ε = 0`
this is a germ of a relative framed link along its centre lines and end collars. -/
structure IsRelLinkParamOn (δ ε : ℝ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W) :
    Prop where
  /-- The closed bands are smooth. -/
  contMDiff : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b i)
  /-- The closed bands have period `1`. -/
  periodic : ∀ i s t, b i (s + 1, t) = b i (s, t)
  /-- The closed bands are immersed at the parameters of width `ε`. -/
  injective_mfderiv : ∀ i s t, |t| ≤ ε →
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, t))
  /-- The closed bands of width `ε` are embedded and pairwise disjoint. -/
  band_injective : ∀ i j s t s' t', |t| ≤ ε → |t'| ≤ ε → b i (s, t) = b j (s', t') →
    i = j ∧ t = t' ∧ ∃ z : ℤ, s' = s + z
  /-- The closed bands of width `ε` lie in the interior of the region, off the boundary of the
  manifold. -/
  band_mem : ∀ i s t, |t| ≤ ε → b i (s, t) ∈ interior N ∧ I.IsInteriorPoint (b i (s, t))
  /-- The rectangles are smooth. -/
  contMDiffOn : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (a j) (Icc 0 1 ×ˢ Icc (-1) 1)
  /-- The rectangles are immersed near the centre lines and on the collars. -/
  injective_mfderivWithin : ∀ j, ∀ p ∈ rectNear δ ε, Function.Injective
    (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (a j) (Icc 0 1 ×ˢ Icc (-1) 1) p)
  /-- Near the centre lines and on the collars the rectangles are embedded and pairwise
  disjoint. -/
  arc_injective : ∀ j j', ∀ p ∈ rectNear δ ε, ∀ p' ∈ rectNear δ ε, a j p = a j' p' →
    j = j' ∧ p = p'
  /-- The closed bands of width `ε` miss the rectangles near the centre lines and on the
  collars. -/
  band_ne_arc : ∀ i j s t, |t| ≤ ε → ∀ p ∈ rectNear δ ε, b i (s, t) ≠ a j p
  /-- Near the centre lines and on the collars the rectangles lie in the region and meet its
  boundary exactly in their two ends. -/
  arc_mem : ∀ j, ∀ p ∈ rectNear δ ε,
    a j p ∈ N ∧ (a j p ∈ regionBoundary I N ↔ p.1 = 0 ∨ p.1 = 1)
  /-- The ends of the rectangles are framed points: the first against its direction, the second
  along it. -/
  ends : ∀ j, ∃ i i', ∀ t ∈ Icc (-1 : ℝ) 1, a j (0, t) = ξ i (-t) ∧ a j (1, t) = ξ i' t
  /-- Every framed point is an end of a rectangle. -/
  surjective : ∀ i, ∃ j, a j (0, 0) = ξ i 0 ∨ a j (1, 0) = ξ i 0

variable {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} {δ ε : ℝ}

omit [T2Space W] [IsManifold I ∞ W] in
/-- The rectangle parameters near the centre line or in the collars are parameters of the
rectangle. -/
theorem rectNear_subset (δ ε : ℝ) : rectNear δ ε ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
  fun _ hp => hp.1

/-- The set of parameters near the centre line grows with the width. -/
theorem rectNear_mono (δ : ℝ) {ε ε' : ℝ} (h : ε' ≤ ε) : rectNear δ ε' ⊆ rectNear δ ε :=
  fun _ hp => ⟨hp.1, hp.2.imp_left fun h' => h'.trans h⟩

/-- The centre line with the two collars is compact. -/
theorem isCompact_rectNear_zero (δ : ℝ) : IsCompact (rectNear δ 0) := by
  have h1 : IsClosed {p : ℝ × ℝ | |p.2| ≤ 0 ∨ p.1 ≤ δ ∨ 1 - δ ≤ p.1} := by
    have e : {p : ℝ × ℝ | |p.2| ≤ 0 ∨ p.1 ≤ δ ∨ 1 - δ ≤ p.1} =
        {p : ℝ × ℝ | |p.2| ≤ 0} ∪ ({p : ℝ × ℝ | p.1 ≤ δ} ∪ {p : ℝ × ℝ | 1 - δ ≤ p.1}) := rfl
    rw [e]
    exact (isClosed_le (by fun_prop) continuous_const).union
      ((isClosed_le (by fun_prop) continuous_const).union
        (isClosed_le continuous_const (by fun_prop)))
  exact (isCompact_Icc.prod isCompact_Icc).inter_right h1

/-- A parameter of the rectangle within `ε` of the centre line or in a collar is within `ε` of
a point of the centre line or of a collar. -/
theorem exists_mem_rectNear_zero_dist_le {p : ℝ × ℝ} (hε : 0 ≤ ε) (hp : p ∈ rectNear δ ε) :
    ∃ p₀ ∈ rectNear δ 0, dist p p₀ ≤ ε := by
  by_cases h : |p.2| ≤ ε
  · refine ⟨(p.1, 0), ⟨⟨hp.1.1, by norm_num⟩, Or.inl (by simp)⟩, ?_⟩
    rw [Prod.dist_eq]
    simpa [Real.dist_eq] using h
  · refine ⟨p, ⟨hp.1, Or.inr (hp.2.resolve_left h)⟩, ?_⟩
    rw [dist_self]
    exact hε

/-- The bands narrowed by a taper inside the width parametrise a relative framed link: closed
bands of a width `c ≤ ε`, rectangles of a width which is at most `ε` outside the two collars and
is `1` at the two ends. -/
theorem IsRelLinkParamOn.isRelLinkParam_narrow (h : IsRelLinkParamOn I N ξ δ ε b a) {c : ℝ}
    {w : ℝ → ℝ} (ht : IsTaper c w) (hc : c ≤ ε)
    (hw : ∀ σ ∈ Icc (0 : ℝ) 1, δ < σ → σ < 1 - δ → w σ ≤ ε) :
    IsRelLinkParam I N ξ (thinBand c b) (narrowArc (fun _ => w) a) := by
  have habs : ∀ t : ℝ, |t| ≤ 1 → |c * t| ≤ ε := fun t ht' => by
    rw [abs_mul, abs_of_pos ht.pos]
    exact (mul_le_of_le_one_right ht.pos.le ht').trans hc
  have hmaps : MapsTo (fun q : ℝ × ℝ => ((q.1, w q.1 * q.2) : ℝ × ℝ))
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (rectNear δ ε) := by
    rintro ⟨s, t⟩ ⟨hs, ht'⟩
    have h1 : |w s * t| ≤ w s := by
      rw [abs_mul, abs_of_pos (ht.width_pos s hs)]
      exact mul_le_of_le_one_right (ht.width_pos s hs).le (abs_le.2 ht')
    refine ⟨⟨hs, abs_le.1 (h1.trans (ht.width_le_one s hs))⟩, ?_⟩
    by_cases h2 : s ≤ δ
    · exact Or.inr (Or.inl h2)
    · by_cases h3 : 1 - δ ≤ s
      · exact Or.inr (Or.inr h3)
      · exact Or.inl (h1.trans (hw s hs (not_le.1 h2) (not_le.1 h3)))
  have hmaps' : MapsTo (fun q : ℝ × ℝ => ((q.1, w q.1 * q.2) : ℝ × ℝ))
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    fun q hq => rectNear_subset δ ε (hmaps hq)
  have hρ : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((q.1, w q.1 * q.2) : ℝ × ℝ) :=
    contDiff_fst.prodMk ((ht.contDiff.comp contDiff_fst).mul contDiff_snd)
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))
  refine ⟨⟨fun i => ?_, fun i s t => ?_, fun i s t ht' => ?_,
    fun i j s t s' t' ht' ht'' heq => ?_, fun i s t ht' => ?_⟩, fun i s t ht' => ?_,
    fun j => ?_, fun j p hp => ?_, fun j j' p hp p' hp' heq => ?_,
    fun i j s t ht' p hp => ?_, fun j p hp => ?_, fun j => ?_, fun i => ?_⟩
  · exact (h.contMDiff i).comp (contDiff_widthAffine 0 c).contMDiff
  · rw [thinBand_apply, thinBand_apply]
    exact h.periodic i s _
  · refine injective_mfderiv_comp_widthAffine (h.contMDiff i) 0 ht.pos.ne' (s, t) ?_
    rw [widthAffine_apply, zero_add]
    exact h.injective_mfderiv i s (c * t) (habs t ht')
  · rw [thinBand_apply, thinBand_apply] at heq
    obtain ⟨hij, htt, hz⟩ := h.band_injective i j s (c * t) s' (c * t') (habs t ht')
      (habs t' ht'') heq
    exact ⟨hij, mul_left_cancel₀ ht.pos.ne' htt, hz⟩
  · rw [thinBand_apply]
    exact (h.band_mem i s (c * t) (habs t ht')).2
  · rw [thinBand_apply]
    exact (h.band_mem i s (c * t) (habs t ht')).1
  · exact (h.contMDiffOn j).comp hρ.contMDiff.contMDiffOn hmaps'
  · have hwd : DifferentiableAt ℝ w p.1 := (ht.contDiff.differentiable (by simp)).differentiableAt
    exact injective_mfderivWithin_comp (h.contMDiffOn j) hD hmaps' hp
      (hρ.differentiable (by simp)).differentiableAt
      (injective_fderiv_narrow p hwd (ht.width_pos p.1 hp.1).ne')
      (h.injective_mfderivWithin j _ (hmaps hp))
  · obtain ⟨hjj, hpp⟩ := h.arc_injective j j' _ (hmaps hp) _ (hmaps hp') heq
    subst hjj
    refine ⟨rfl, ?_⟩
    have hpp' : ((p.1, w p.1 * p.2) : ℝ × ℝ) = (p'.1, w p'.1 * p'.2) := hpp
    obtain ⟨h1, h2⟩ := Prod.mk.inj hpp'
    rw [← h1] at h2
    exact Prod.ext h1 (mul_left_cancel₀ (ht.width_pos p.1 hp.1).ne' h2)
  · rw [thinBand_apply]
    exact h.band_ne_arc i j s (c * t) (habs t ht') _ (hmaps hp)
  · exact h.arc_mem j _ (hmaps hp)
  · obtain ⟨i, i', hii⟩ := h.ends j
    refine ⟨i, i', fun t ht' => ?_⟩
    rw [narrowArc_apply, narrowArc_apply, ht.width_zero, ht.width_one, one_mul]
    exact hii t ht'
  · obtain ⟨j, hj⟩ := h.surjective i
    refine ⟨j, ?_⟩
    rw [narrowArc_apply, narrowArc_apply, mul_zero, mul_zero]
    exact hj

/-- A parametrisation of a relative framed link is one on the bands of full width. -/
theorem IsRelLinkParam.isRelLinkParamOn (h : IsRelLinkParam I N ξ b a) (δ : ℝ) :
    IsRelLinkParamOn I N ξ δ 1 b a := by
  obtain ⟨hb, hbN, hsm, himm, hinj, hba, hbd, hend, hall⟩ := h
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, fun i s t ht => ⟨hbN i s t ht, hb.2.2.2.2 i s t ht⟩,
    hsm, fun j p hp => himm j p hp.1, fun j j' p hp p' hp' => hinj j j' p hp.1 p' hp'.1,
    fun i j s t ht p hp => hba i j s t ht p hp.1, fun j p hp => hbd j p hp.1, hend, hall⟩

omit [T2Space W] [IsManifold I ∞ W] in
/-- A parametrisation on the bands of width `ε` is one on the bands of any smaller width. -/
theorem IsRelLinkParamOn.mono (h : IsRelLinkParamOn I N ξ δ ε b a) {ε' : ℝ} (hε : ε' ≤ ε) :
    IsRelLinkParamOn I N ξ δ ε' b a :=
  ⟨h.contMDiff, h.periodic, fun i s t ht => h.injective_mfderiv i s t (ht.trans hε),
    fun i j s t s' t' ht ht' => h.band_injective i j s t s' t' (ht.trans hε) (ht'.trans hε),
    fun i s t ht => h.band_mem i s t (ht.trans hε), h.contMDiffOn,
    fun j p hp => h.injective_mfderivWithin j p (rectNear_mono δ hε hp),
    fun j j' p hp p' hp' => h.arc_injective j j' p (rectNear_mono δ hε hp) p'
      (rectNear_mono δ hε hp'),
    fun i j s t ht p hp => h.band_ne_arc i j s t (ht.trans hε) p (rectNear_mono δ hε hp),
    fun j p hp => h.arc_mem j p (rectNear_mono δ hε hp), h.ends, h.surjective⟩

/-! ### Three compactness arguments -/

omit [T2Space W] in
/-- A jointly continuous family of maps of the plane, of period `1` in the first variable, which
sends the lines `t = 0` into an open set for the times of `[0, 1]`, sends the strips `|t| ≤ ε`
into it, for some `ε > 0`. -/
theorem exists_pos_forall_strip_mem {f : ℝ → ℝ × ℝ → W}
    (hf : Continuous fun q : ℝ × ℝ × ℝ => f q.1 q.2)
    (hper : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, f u (s + 1, t) = f u (s, t)) {O : Set W} (hO : IsOpen O)
    (hcore : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, f u (s, 0) ∈ O) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, |t| ≤ ε → f u (s, t) ∈ O := by
  set K : Set (ℝ × ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ)) with hK
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_singleton)
  obtain ⟨η, hη, hmain⟩ := exists_pos_forall_mem_of_mem_nhdsWithin
    (D := (univ : Set (ℝ × ℝ × ℝ))) (Q := (fun q : ℝ × ℝ × ℝ => f q.1 q.2) ⁻¹' O) hKc
    (fun x hx => mem_nhdsWithin_of_mem_nhds ((hO.preimage hf).mem_nhds (by
      obtain ⟨hu, -, ht⟩ := hx
      have h0 : x.2.2 = 0 := ht
      change f x.1 x.2 ∈ O
      rw [show x.2 = (x.2.1, 0) from Prod.ext rfl h0]
      exact hcore x.1 hu x.2.1)))
  refine ⟨η / 2, half_pos hη, fun u hu s t ht => ?_⟩
  have hs₀ := toIcoMod_mem_Ico (one_pos : (0 : ℝ) < 1) 0 s
  rw [zero_add] at hs₀
  have hfs : f u (toIcoMod (one_pos : (0 : ℝ) < 1) 0 s, t) = f u (s, t) :=
    NormalBand.periodic_toIcoMod (c := fun s' : ℝ => f u (s', t)) (fun s' => hper u hu s' t)
      one_pos s
  rw [← hfs]
  refine hmain (u, toIcoMod (one_pos : (0 : ℝ) < 1) 0 s, t) (mem_univ _)
    (u, toIcoMod (one_pos : (0 : ℝ) < 1) 0 s, 0) ⟨hu, ⟨hs₀.1, hs₀.2.le⟩, rfl⟩ ?_
  rw [Prod.dist_eq, Prod.dist_eq]
  simp only [dist_self, Real.dist_eq, sub_zero]
  rw [max_eq_right (abs_nonneg t), max_eq_right (abs_nonneg t)]
  linarith

omit [T2Space W] in
/-- A family of maps of the rectangle, jointly continuous on the rectangle, which sends a
compact set `K₀` of parameters into an open set for the times of `[0, 1]`, sends the parameters
of the rectangle within some `ε > 0` of `K₀` into it. -/
theorem exists_pos_forall_rect_mem {g : ℝ → ℝ × ℝ → W}
    (hg : ContinuousOn (fun q : ℝ × ℝ × ℝ => g q.1 q.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)))
    {O : Set W} (hO : IsOpen O) {K₀ : Set (ℝ × ℝ)} (hK₀ : IsCompact K₀)
    (hK₀D : K₀ ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
    (hcore : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ K₀, g u p ∈ O) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ p₀ ∈ K₀,
      dist p p₀ < ε → g u p ∈ O := by
  obtain ⟨η, hη, hmain⟩ := exists_pos_forall_mem_of_mem_nhdsWithin
    (D := (univ : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (Q := (fun q : ℝ × ℝ × ℝ => g q.1 q.2) ⁻¹' O) (isCompact_Icc.prod hK₀)
    (fun x hx => (hg x ⟨mem_univ _, hK₀D hx.2⟩).preimage_mem_nhdsWithin
      (hO.mem_nhds (hcore x.1 hx.1 x.2 hx.2)))
  refine ⟨η, hη, fun u hu p hp p₀ hp₀ hd => ?_⟩
  refine hmain (u, p) ⟨mem_univ _, hp⟩ (u, p₀) ⟨hu, hp₀⟩ ?_
  rw [Prod.dist_eq, dist_self]
  exact max_lt hη hd

/-- A jointly continuous family `f u` of maps of the plane, of period `1` in the first variable,
and a family `g u` of maps of the rectangle, jointly continuous on the rectangle, such that for
the times of `[0, 1]` the lines `t = 0` of `f u` miss the image under `g u` of a compact set
`K₀` of parameters: then the strips `|t| ≤ ε` of `f u` miss the images under `g u` of the
parameters of the rectangle within `ε` of `K₀`, for some `ε > 0`. -/
theorem exists_pos_forall_strip_ne_rect {f g : ℝ → ℝ × ℝ → W}
    (hf : Continuous fun q : ℝ × ℝ × ℝ => f q.1 q.2)
    (hper : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, f u (s + 1, t) = f u (s, t))
    (hg : ContinuousOn (fun q : ℝ × ℝ × ℝ => g q.1 q.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)))
    {K₀ : Set (ℝ × ℝ)} (hK₀ : IsCompact K₀) (hK₀D : K₀ ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
    (hne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, ∀ p ∈ K₀, f u (s, 0) ≠ g u p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, |t| ≤ ε →
      ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ p₀ ∈ K₀, dist p p₀ < ε → f u (s, t) ≠ g u p := by
  set F : ℝ × (ℝ × ℝ) × (ℝ × ℝ) → W := fun x => f x.1 x.2.1 with hF
  set G : ℝ × (ℝ × ℝ) × (ℝ × ℝ) → W := fun x => g x.1 x.2.2 with hG
  set D : Set (ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
    univ ×ˢ (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) with hD
  have hFc : Continuous F :=
    hf.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hGc : ContinuousOn G D :=
    hg.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
      fun x hx => ⟨mem_univ _, hx.2.2⟩
  set K : Set (ℝ × (ℝ × ℝ) × (ℝ × ℝ)) :=
    Icc (0 : ℝ) 1 ×ˢ ((Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ)) ×ˢ K₀) with hK
  have hKc : IsCompact K :=
    isCompact_Icc.prod ((isCompact_Icc.prod isCompact_singleton).prod hK₀)
  obtain ⟨η, hη, hmain⟩ := exists_pos_forall_mem_of_mem_nhdsWithin (D := D)
    (Q := {x | F x ≠ G x}) hKc (fun x hx => by
      obtain ⟨hu, ⟨-, ht⟩, hp⟩ := hx
      have h0 : x.2.1.2 = 0 := ht
      have hFG : F x ≠ G x := by
        simp only [hF, hG]
        rw [show x.2.1 = (x.2.1.1, 0) from Prod.ext rfl h0]
        exact hne x.1 hu x.2.1.1 x.2.2 hp
      obtain ⟨V₁, V₂, hV₁, hV₂, hx₁, hx₂, hdisj⟩ := t2_separation hFG
      have h1 : F ⁻¹' V₁ ∈ 𝓝[D] x :=
        mem_nhdsWithin_of_mem_nhds ((hV₁.preimage hFc).mem_nhds hx₁)
      have h2 : G ⁻¹' V₂ ∈ 𝓝[D] x :=
        (hGc x ⟨mem_univ _, mem_univ _, hK₀D hp⟩).preimage_mem_nhdsWithin (hV₂.mem_nhds hx₂)
      filter_upwards [h1, h2] with y hy₁ hy₂ heq
      exact disjoint_left.1 hdisj hy₁ (heq ▸ hy₂))
  refine ⟨η / 2, half_pos hη, fun u hu s t ht p hp p₀ hp₀ hd => ?_⟩
  have hs₀ := toIcoMod_mem_Ico (one_pos : (0 : ℝ) < 1) 0 s
  rw [zero_add] at hs₀
  have hfs : f u (toIcoMod (one_pos : (0 : ℝ) < 1) 0 s, t) = f u (s, t) :=
    NormalBand.periodic_toIcoMod (c := fun s' : ℝ => f u (s', t)) (fun s' => hper u hu s' t)
      one_pos s
  rw [← hfs]
  refine hmain (u, (toIcoMod (one_pos : (0 : ℝ) < 1) 0 s, t), p) ⟨mem_univ _, mem_univ _, hp⟩
    (u, (toIcoMod (one_pos : (0 : ℝ) < 1) 0 s, 0), p₀) ⟨hu, ⟨⟨hs₀.1, hs₀.2.le⟩, rfl⟩, hp₀⟩ ?_
  rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
  simp only [dist_self, Real.dist_eq, sub_zero]
  rw [max_eq_right (abs_nonneg t)]
  refine max_lt hη (max_lt ?_ ?_) <;> linarith

/-! ### The tube lemma -/

/-- **Tubular neighbourhoods of germs of relative framed links, with a uniform width.**  Let
`(b u, a u)` be a jointly smooth family of germs of relative framed links with collars of size
`δ > 0`, for `u ∈ [0, 1]`: the conditions of a parametrisation hold along the centre lines and on
the two end collars of every rectangle.  Then there is `ε > 0` such that for every `u ∈ [0, 1]`
they hold on the bands of width `ε`. -/
theorem exists_pos_forall_isRelLinkParamOn {b : ℝ → Fin n → ℝ × ℝ → W}
    {a : ℝ → Fin m → ℝ × ℝ → W}
    (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => b q.1 i q.2)
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => a q.1 j q.2)
      (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)))
    (hδ : 0 < δ) (hg : ∀ u ∈ Icc (0 : ℝ) 1, IsRelLinkParamOn I N ξ δ 0 (b u) (a u)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Icc (0 : ℝ) 1, IsRelLinkParamOn I N ξ δ ε (b u) (a u) := by
  set D : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 with hD
  have hDu : UniqueDiffOn ℝ D :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))
  have hDc : Convex ℝ D := (convex_Icc 0 1).prod (convex_Icc (-1) 1)
  have h00 : |(0 : ℝ)| ≤ 0 := by simp
  -- the open set of the points of the region off its boundary
  set O : Set W := interior N ∩ I.interior W with hOdef
  have hO : IsOpen O := isOpen_interior.inter (I.isOpen_interior (n := ∞) (by simp))
  have hOmem : ∀ x : W, x ∈ O ↔ x ∈ N \ regionBoundary I N := fun x =>
    (mem_diff_regionBoundary_iff (I := I)).symm
  -- the closed bands
  have hbg : ∀ u ∈ Icc (0 : ℝ) 1, IsBandGerm I (b u) := fun u hu =>
    ⟨(hg u hu).contMDiff, (hg u hu).periodic,
      fun i s => (hg u hu).injective_mfderiv i s 0 h00,
      fun i j s s' heq => by
        obtain ⟨h1, -, h3⟩ := (hg u hu).band_injective i j s 0 s' 0 h00 h00 heq
        exact ⟨h1, h3⟩,
      fun i s => ((hg u hu).band_mem i s 0 h00).2⟩
  obtain ⟨ε₁, hε₁, hB1⟩ := exists_pos_forall_injective_mfderiv_of_isBandGerm hb hbg
  obtain ⟨ε₂, hε₂, hB2⟩ := exists_pos_forall_eq_of_isBandGerm hb hbg
  have hB3 : ∀ i : Fin n, ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, |t| ≤ ε →
      b u i (s, t) ∈ interior N := fun i =>
    exists_pos_forall_strip_mem (hb i).continuous (fun u hu => (hg u hu).periodic i)
      isOpen_interior fun u hu s => ((hg u hu).band_mem i s 0 h00).1
  choose ε₃ hε₃ hB3 using hB3
  obtain ⟨ε₃', hε₃', hε₃le⟩ := NormalBand.exists_pos_forall_le ε₃ hε₃
  -- the rectangles: immersion
  set K₀ : Set (ℝ × ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ rectNear δ 0 with hK₀
  have hK₀c : IsCompact K₀ := isCompact_Icc.prod (isCompact_rectNear_zero δ)
  have hK₀D : K₀ ⊆ (univ : Set ℝ) ×ˢ D := fun x hx => ⟨mem_univ _, hx.2.1⟩
  have hA1 : ∀ j : Fin m, ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ Metric.thickening ε K₀ ∩ univ ×ˢ D,
      Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => a x.1 j q) D x.2) :=
    fun j => exists_pos_forall_injective_mfderivWithin_slice_prod hDu (ha j) hK₀c hK₀D
      fun x hx => (hg x.1 hx.1).injective_mfderivWithin j x.2 hx.2
  choose ε₄ hε₄ hA1 using hA1
  obtain ⟨ε₄', hε₄', hε₄le⟩ := NormalBand.exists_pos_forall_le ε₄ hε₄
  -- the rectangles: injectivity
  set K : Set (ℝ × ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ D with hK
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hKD : K ⊆ (univ : Set ℝ) ×ˢ D := fun x hx => ⟨mem_univ _, hx.2⟩
  set h : ℝ × ℝ × ℝ → ℝ := fun x => min |x.2.2| (min (x.2.1 - δ) (1 - δ - x.2.1)) with hh
  have hhc : Continuous h := by fun_prop
  have hlevel : ∀ (η : ℝ) (x : ℝ × ℝ × ℝ), 0 ≤ η → x.2 ∈ rectNear δ η → h x ≤ η := by
    intro η x hη hx
    simp only [hh, min_le_iff]
    rcases hx.2 with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  have hlevel0 : ∀ x ∈ K, h x ≤ 0 → x.2 ∈ rectNear δ 0 := by
    intro x hx hx0
    simp only [hh, min_le_iff] at hx0
    refine ⟨hx.2, ?_⟩
    rcases hx0 with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  obtain ⟨ε₅, hε₅, hA2⟩ := exists_pos_forall_eq_slice_prod hDu hDc ha hKc hKD hhc
    (fun i j x hx y hy hx0 hy0 hxy heq => by
      have heq' : a x.1 i x.2 = a x.1 j y.2 := by rw [← hxy] at heq; exact heq
      obtain ⟨hij, hp⟩ := (hg x.1 hx.1).arc_injective i j x.2 (hlevel0 x hx hx0) y.2
        (hlevel0 y hy hy0) heq'
      exact ⟨hij, Prod.ext hxy hp⟩)
    (fun j x hx hx0 => (hg x.1 hx.1).injective_mfderivWithin j x.2 (hlevel0 x hx hx0))
  -- the closed bands against the rectangles
  have hA3 : ∀ p : Fin n × Fin m, ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, |t| ≤ ε →
      ∀ q ∈ D, ∀ q₀ ∈ rectNear δ 0, dist q q₀ < ε → b u p.1 (s, t) ≠ a u p.2 q := fun p =>
    exists_pos_forall_strip_ne_rect (hb p.1).continuous (fun u hu => (hg u hu).periodic p.1)
      (ha p.2).continuousOn (isCompact_rectNear_zero δ) (rectNear_subset δ 0)
      fun u hu s q hq => (hg u hu).band_ne_arc p.1 p.2 s 0 h00 q hq
  choose ε₆ hε₆ hA3 using hA3
  obtain ⟨ε₆', hε₆', hε₆le⟩ := NormalBand.exists_pos_forall_le ε₆ hε₆
  -- the rectangles: in the region, off its boundary away from the ends
  set K₁ : Set (ℝ × ℝ) := Icc δ (1 - δ) ×ˢ ({0} : Set ℝ) with hK₁
  have hK₁c : IsCompact K₁ := isCompact_Icc.prod isCompact_singleton
  have hK₁D : K₁ ⊆ D := fun q hq =>
    ⟨⟨hδ.le.trans hq.1.1, hq.1.2.trans (by linarith)⟩, by
      rw [show q.2 = 0 from hq.2]
      constructor <;> norm_num⟩
  have hA4 : ∀ j : Fin m, ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ q ∈ D, ∀ q₀ ∈ K₁,
      dist q q₀ < ε → a u j q ∈ O := fun j =>
    exists_pos_forall_rect_mem (ha j).continuousOn hO hK₁c hK₁D fun u hu q hq => by
      have hq0 : q ∈ rectNear δ 0 :=
        ⟨hK₁D hq, Or.inl (by rw [show q.2 = 0 from hq.2]; exact h00)⟩
      have hmem := (hg u hu).arc_mem j q hq0
      rw [hOmem]
      refine ⟨hmem.1, fun hbd => ?_⟩
      rcases hmem.2.1 hbd with h1 | h1
      · linarith [hq.1.1]
      · linarith [hq.1.2]
  choose ε₇ hε₇ hA4 using hA4
  obtain ⟨ε₇', hε₇', hε₇le⟩ := NormalBand.exists_pos_forall_le ε₇ hε₇
  -- the common width
  set ε : ℝ := min (min (min ε₁ ε₂) (min ε₃' (ε₄' / 2))) (min ε₅ (min (ε₆' / 2) (ε₇' / 2)))
    with hε
  have hεpos : 0 < ε := by
    simp only [hε, lt_min_iff]
    exact ⟨⟨⟨hε₁, hε₂⟩, hε₃', half_pos hε₄'⟩, hε₅, half_pos hε₆', half_pos hε₇'⟩
  have hle1 : ε ≤ ε₁ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hle2 : ε ≤ ε₂ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hle3 : ε ≤ ε₃' := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hle4 : ε ≤ ε₄' / 2 :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hle5 : ε ≤ ε₅ := (min_le_right _ _).trans (min_le_left _ _)
  have hle6 : ε ≤ ε₆' / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hle7 : ε ≤ ε₇' / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ε, hεpos, fun u hu => ?_⟩
  have hgu := hg u hu
  refine ⟨hgu.contMDiff, hgu.periodic, fun i s t ht => (hB1 u hu i s t (ht.trans hle1)).1,
    fun i j s t s' t' ht ht' heq =>
      hB2 u hu i j s t s' t' (ht.trans hle2) (ht'.trans hle2) heq,
    fun i s t ht => ⟨hB3 i u hu s t (ht.trans (hle3.trans (hε₃le i))),
      (hB1 u hu i s t (ht.trans hle1)).2⟩,
    hgu.contMDiffOn, fun j p hp => ?_, fun j j' p hp p' hp' heq => ?_,
    fun i j s t ht p hp => ?_, fun j p hp => ?_, hgu.ends, hgu.surjective⟩
  · obtain ⟨p₀, hp₀, hd⟩ := exists_mem_rectNear_zero_dist_le hεpos.le hp
    refine hA1 j (u, p) ⟨Metric.mem_thickening_iff.2 ⟨(u, p₀), ⟨hu, hp₀⟩, ?_⟩, mem_univ _, hp.1⟩
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    have := hε₄le j
    linarith
  · obtain ⟨hjj, hpp⟩ := hA2 j j' (u, p) ⟨hu, hp.1⟩ (u, p') ⟨hu, hp'.1⟩
      ((hlevel ε (u, p) hεpos.le hp).trans hle5) ((hlevel ε (u, p') hεpos.le hp').trans hle5)
      rfl heq
    exact ⟨hjj, (Prod.mk.inj hpp).2⟩
  · obtain ⟨p₀, hp₀, hd⟩ := exists_mem_rectNear_zero_dist_le hεpos.le hp
    have h6 := hε₆le (i, j)
    exact hA3 (i, j) u hu s t (by linarith) p hp.1 p₀ hp₀ (by linarith)
  · by_cases hp0 : p ∈ rectNear δ 0
    · exact hgu.arc_mem j p hp0
    · have h1 : |p.2| ≤ ε := hp.2.resolve_right fun h' => hp0 ⟨hp.1, Or.inr h'⟩
      have h2 : δ < p.1 := not_le.1 fun h' => hp0 ⟨hp.1, Or.inr (Or.inl h')⟩
      have h3 : p.1 < 1 - δ := not_le.1 fun h' => hp0 ⟨hp.1, Or.inr (Or.inr h')⟩
      have hd : dist p (p.1, 0) < ε₇ j := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, max_eq_right (abs_nonneg _)]
        have := hε₇le j
        linarith
      have hmem : a u j p ∈ O := hA4 j u hu p hp.1 (p.1, 0) ⟨⟨h2.le, h3.le⟩, rfl⟩ hd
      rw [hOmem] at hmem
      exact ⟨hmem.1, iff_of_false hmem.2 fun h' => by rcases h' with h' | h' <;> linarith⟩

/-! ### Families of germs -/

/-- **One taper narrows a family of germs to a family of relative framed links.**  Let
`(b u, a u)` be a jointly smooth family of germs of relative framed links with collars of size
`δ > 0`, for `u ∈ [0, 1]`.  Then there is a taper `(c, w)` such that the closed bands of width
`c` and the rectangles of width `w` of all these germs parametrise relative framed links. -/
theorem exists_isTaper_isRelFamily_narrow {b : ℝ → Fin n → ℝ × ℝ → W}
    {a : ℝ → Fin m → ℝ × ℝ → W}
    (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => b q.1 i q.2)
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => a q.1 j q.2)
      (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)))
    (hδ : 0 < δ) (hg : ∀ u ∈ Icc (0 : ℝ) 1, IsRelLinkParamOn I N ξ δ 0 (b u) (a u)) :
    ∃ (c : ℝ) (w : ℝ → ℝ), IsTaper c w ∧
      IsRelFamily I N ξ (fun u => thinBand c (b u)) fun u => narrowArc (fun _ => w) (a u) := by
  obtain ⟨ε, hε, hon⟩ := exists_pos_forall_isRelLinkParamOn hb ha hδ hg
  have hc0 : 0 < min ε 1 := lt_min hε one_pos
  have ht : IsTaper (min ε 1) (taperFun δ (min ε 1)) := isTaper_taperFun hc0 (min_le_right _ _)
  refine ⟨min ε 1, taperFun δ (min ε 1), ht, fun i => ?_, fun j => ?_, fun u hu => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => ((q.1, (q.2.1, min ε 1 * q.2.2)) : ℝ × ℝ × ℝ) :=
      contDiff_fst.prodMk (contDiff_snd.fst.prodMk (contDiff_const.mul contDiff_snd.snd))
    have h2 : (fun q : ℝ × ℝ × ℝ => thinBand (min ε 1) (b q.1) i q.2) =
        (fun q : ℝ × ℝ × ℝ => b q.1 i q.2) ∘
          fun q : ℝ × ℝ × ℝ => ((q.1, (q.2.1, min ε 1 * q.2.2)) : ℝ × ℝ × ℝ) := by
      funext q
      simp [thinBand, widthAffine]
    rw [h2]
    exact (hb i).comp h1.contMDiff
  · have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
        ((q.1, (q.2.1, taperFun δ (min ε 1) q.2.1 * q.2.2)) : ℝ × ℝ × ℝ) :=
      contDiff_fst.prodMk (contDiff_snd.fst.prodMk
        ((ht.contDiff.comp contDiff_snd.fst).mul contDiff_snd.snd))
    have h2 : MapsTo (fun q : ℝ × ℝ × ℝ =>
        ((q.1, (q.2.1, taperFun δ (min ε 1) q.2.1 * q.2.2)) : ℝ × ℝ × ℝ))
        (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
        (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) := by
      rintro ⟨u, s, t⟩ ⟨-, hs, ht'⟩
      refine ⟨mem_univ _, hs, abs_le.1 ?_⟩
      rw [abs_mul, abs_of_pos (ht.width_pos s hs)]
      exact (mul_le_of_le_one_right (ht.width_pos s hs).le (abs_le.2 ht')).trans
        (ht.width_le_one s hs)
    exact (ha j).comp h1.contMDiff.contMDiffOn h2
  · refine (hon u hu).isRelLinkParam_narrow ht (min_le_left _ _) fun σ _ h1 h2 => ?_
    rw [taperFun_eq hδ h1.le h2.le]
    exact min_le_left _ _

/-- **Isotopies along centre lines.**  Let `(b u, a u)` be a jointly smooth family of germs of
relative framed links with collars of size `δ > 0`, for `u ∈ [0, 1]`, whose two ends `u = 0` and
`u = 1` parametrise relative framed links.  Then these two links are joined by a chain of
isotopies of bands: each is narrowed by one taper, and the narrowed germs form an isotopy. -/
theorem eqvGen_relBandIsotopic_of_germ_family {b : ℝ → Fin n → ℝ × ℝ → W}
    {a : ℝ → Fin m → ℝ × ℝ → W}
    (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => b q.1 i q.2)
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => a q.1 j q.2)
      (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)))
    (hδ : 0 < δ) (hg : ∀ u ∈ Icc (0 : ℝ) 1, IsRelLinkParamOn I N ξ δ 0 (b u) (a u))
    (h0 : IsRelLinkParam I N ξ (b 0) (a 0)) (h1 : IsRelLinkParam I N ξ (b 1) (a 1)) :
    Relation.EqvGen (Directed.RelBandIsotopic I N ξ) (bandSet (b 0) ∪ arcSet (a 0))
      (bandSet (b 1) ∪ arcSet (a 1)) := by
  obtain ⟨c, w, ht, hfam⟩ := exists_isTaper_isRelFamily_narrow hb ha hδ hg
  have e0 := h0.relBandIsotopic_narrow ht.pos ht.le_one (w := fun _ => w) (fun _ => ht.contDiff)
    (fun _ => ht.width_pos) (fun _ => ht.width_le_one) fun _ => ⟨ht.width_zero, ht.width_one⟩
  have e1 := h1.relBandIsotopic_narrow ht.pos ht.le_one (w := fun _ => w) (fun _ => ht.contDiff)
    (fun _ => ht.width_pos) (fun _ => ht.width_le_one) fun _ => ⟨ht.width_zero, ht.width_one⟩
  exact (Relation.EqvGen.rel _ _ e0).trans _ _ _
    ((Relation.EqvGen.rel _ _ hfam.relBandIsotopic).trans _ _ _
      (Relation.EqvGen.rel _ _ e1).symm)

/-- **Germs of isotopies give equal classes.**  The two ends of a jointly smooth family of germs
of relative framed links with collars of size `δ > 0`, if they parametrise relative framed
links, have the same class in the relative skein module. -/
theorem Directed.RelSkeinModule.mk_eq_mk_of_germ_family (o : Manifold.Orientation I W) (R : Type*)
    [CommRing R] (A : Rˣ) {b : ℝ → Fin n → ℝ × ℝ → W} {a : ℝ → Fin m → ℝ × ℝ → W}
    (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => b q.1 i q.2)
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => a q.1 j q.2)
      (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)))
    (hδ : 0 < δ) (hg : ∀ u ∈ Icc (0 : ℝ) 1, IsRelLinkParamOn I N ξ δ 0 (b u) (a u))
    (h0 : IsRelLinkParam I N ξ (b 0) (a 0)) (h1 : IsRelLinkParam I N ξ (b 1) (a 1)) :
    Directed.RelSkeinModule.mk o N ξ R A (bandSet (b 0) ∪ arcSet (a 0)) =
      Directed.RelSkeinModule.mk o N ξ R A (bandSet (b 1) ∪ arcSet (a 1)) := by
  have key : ∀ L L' : Set W, Relation.EqvGen (Directed.RelBandIsotopic I N ξ) L L' →
      Directed.RelSkeinModule.mk o N ξ R A L = Directed.RelSkeinModule.mk o N ξ R A L' := by
    intro L L' h
    induction h with
    | rel L L' h => exact Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o N ξ R A h
    | refl L => rfl
    | symm L L' _ ih => exact ih.symm
    | trans L L' L'' _ _ ih ih' => exact ih.trans ih'
  exact key _ _ (eqvGen_relBandIsotopic_of_germ_family hb ha hδ hg h0 h1)

end Skein
