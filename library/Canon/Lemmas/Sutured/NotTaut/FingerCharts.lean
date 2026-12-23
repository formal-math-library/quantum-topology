/-
Rectangles for fingers at the closed pieces of a diagram with two separated families.
-/
import Canon.Lemmas.FloerAnalysis.BP.DiscRectangle
import Canon.Lemmas.FloerAnalysis.BP.StraightenedSegment
import Canon.Lemmas.Sutured.NotTaut.FingerArcs
import Canon.Lemmas.Sutured.NotTaut.FingerSystem
import Canon.Lemmas.Sutured.NotTaut.PieceForest

/-!
# Rectangles for fingers

The arc out of a closed piece to a region that reaches the boundary has a thin rectangle about it
in which the lower circles are verticals.  Changing the first coordinate by an increasing map of
the line into the segment makes it the rectangle of a finger: the axis is the tube circle of the
piece, the piece is to its right and the parent to its left, and from the level one on it is in
no closed piece.

## Main results

* `Sutured.exists_levelMap`: the change of coordinate.
* `Sutured.BalancedDiagram.exists_fingerChart`: the rectangle about one arc.
* `Sutured.BalancedDiagram.exists_fingerCharts`: the rectangles of all closed pieces.
-/

open Set Function Filter Topology Metric
open FloerAnalysis.BP (IsDisc)
open Manifold3 (circleSet)
open scoped Manifold ContDiff

noncomputable section

namespace Sutured

/-- An increasing smooth map of the line into an interval about the origin that fixes the origin
and takes a given positive value of the interval at one. -/
theorem exists_levelMap {a t b : ℝ} (ha : a < 0) (ht : 0 < t) (htb : t < b) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ u, 0 < deriv σ u) ∧ σ 0 = 0 ∧ σ 1 = t ∧
      ∀ u, σ u ∈ Ioo a b := by
  have hb : 0 < b := ht.trans htb
  have hQ : a * (b - t) < 0 := mul_neg_of_neg_of_pos ha (by linarith)
  have hE₀ : 1 < b * (a - t) / (a * (b - t)) := by
    rw [one_lt_div_of_neg hQ]
    nlinarith [mul_pos ht (show 0 < b - a by linarith)]
  set k := Real.log (b * (a - t) / (a * (b - t))) with hk
  have hk0 : 0 < k := Real.log_pos hE₀
  have hek : Real.exp k = b * (a - t) / (a * (b - t)) := Real.exp_log (one_pos.trans hE₀)
  have hden : ∀ u, a * Real.exp (k * u) - b < 0 := fun u => by
    linarith [mul_neg_of_neg_of_pos ha (Real.exp_pos (k * u))]
  refine ⟨fun u => a * b * (Real.exp (k * u) - 1) / (a * Real.exp (k * u) - b), ?_, fun u => ?_,
    by simp, ?_, fun u => ⟨?_, ?_⟩⟩
  · have he : ContDiff ℝ ∞ fun u => Real.exp (k * u) :=
      Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
    exact (contDiff_const.mul (he.sub contDiff_const)).div
      ((contDiff_const.mul he).sub contDiff_const) fun u => (hden u).ne
  · have he : HasDerivAt (fun u => Real.exp (k * u)) (Real.exp (k * u) * k) u := by
      simpa using ((hasDerivAt_id u).const_mul k).exp
    have hd := ((he.sub_const 1).const_mul (a * b)).fun_div ((he.const_mul a).sub_const b) (hden u).ne
    rw [hd.deriv]
    refine div_pos ?_ (pow_two_pos_of_ne_zero (hden u).ne)
    have := mul_pos (mul_pos (mul_pos (neg_pos.2 ha) hb) (mul_pos hk0 (Real.exp_pos (k * u))))
      (show 0 < b - a by linarith)
    linarith
  · dsimp only
    rw [mul_one, hek, eq_comm, eq_div_iff (by rw [← hek, ← mul_one k]; exact (hden 1).ne)]
    field_simp [hQ.ne, ha.ne, (show b - t ≠ 0 by linarith)]
    ring
  · rw [lt_div_iff_of_neg (hden u)]
    nlinarith [mul_pos (mul_pos (neg_pos.2 ha) (Real.exp_pos (k * u)))
      (show 0 < b - a by linarith)]
  · rw [div_lt_iff_of_neg (hden u)]
    nlinarith [mul_pos hb (show 0 < b - a by linarith)]

namespace BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (D : BalancedDiagram γ)

/-- **One rectangle.**  An arc on the axis of a disc that starts at an upper circle, the
imaginary axis, and crosses the lower circles transversally before a last stretch off them gives
a rectangle of a finger inside the disc, with the lower circles the verticals at some levels and
the real axis run along the arc by an increasing change of coordinate. -/
theorem exists_fingerChart {Φ : ℂ → D.Surface} {O : Set ℂ} (hΦ : IsDisc Φ O) {j₀ : Fin D.size}
    (hup : ∀ z ∈ O, ∀ j, Φ z ∈ range (D.upper j) ↔ j = j₀ ∧ z.re = 0) {a t b : ℝ} (ha : a < 0)
    (ht : 0 < t) (htb : t < b) (hseg : ∀ x ∈ Icc a b, (x : ℂ) ∈ O)
    (hleft : ∀ x ∈ Icc a 0, Φ x ∉ circleSet D.lower)
    (hright : ∀ x ∈ Icc t b, Φ x ∉ circleSet D.lower)
    (htr : ∀ l s, ∀ x ∈ Icc a b, D.lower l s = Φ x → FloerAnalysis.signedArea
      (HeegaardFloer.velocity (D.lower l) s)
      (FloerAnalysis.curveVelocity (fun u : ℝ => Φ u) x) ≠ 0) :
    ∃ (chart : ℂ → D.Surface) (levels : Finset ℝ) (σ : ℝ → ℝ),
      IsDisc chart fingerBox ∧ chart '' fingerBox ⊆ Φ '' O ∧ (levels : Set ℝ) ⊆ Ioo 0 1 ∧
      (∀ z ∈ fingerBox, chart z ∈ circleSet D.lower ↔ z.re ∈ levels) ∧
      (∀ z ∈ fingerBox, ∀ j, chart z ∈ range (D.upper j) ↔ j = j₀ ∧ z.re = 0) ∧
      Continuous σ ∧ StrictMono σ ∧ σ 0 = 0 ∧ σ 1 = t ∧ (∀ u, σ u ∈ Ioo a b) ∧
      ∀ u : ℝ, chart u = Φ (σ u) := by
  classical
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
  have hb : 0 < b := ht.trans htb
  obtain ⟨L, δ, T, hδ, hLs, hTd, hTm, hTlow, hTid, hTside⟩ :=
    hΦ.exists_straightened ha hb hseg D.lower_isSmoothEmbedding D.lower_pairwise_disjoint htr
      hleft (hright b ⟨htb.le, le_rfl⟩)
  obtain ⟨σ, hσ, hσ', hσ0, hσ1, hσm⟩ := exists_levelMap ha ht htb
  have hmono : StrictMono σ := strictMono_of_deriv_pos hσ'
  have hR : MapsTo (fun z : ℂ => (⟨σ z.re, δ * z.im⟩ : ℂ)) fingerBox
      (Ioo a b ×ℂ Ioo (-δ) δ) := fun z hz =>
    ⟨hσm z.re, show δ * z.im ∈ Ioo (-δ) δ from ⟨by nlinarith [hz.2.1], by nlinarith [hz.2.2]⟩⟩
  refine ⟨fun z => Φ (T ⟨σ z.re, δ * z.im⟩), L.preimage σ hmono.injective.injOn, σ,
    hTd.comp_rectangle isOpen_fingerBox hσ hσ' (contDiff_const.mul contDiff_id)
      (fun u => by simp [hδ]) hR, ?_, fun u hu => ?_, fun z hz => ?_, fun z hz j => ?_,
    hσ.continuous, hmono, hσ0, hσ1, hσm, fun u => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact mem_image_of_mem _ (hTm (hR hz))
  · have hu' : σ u ∈ L := Finset.mem_preimage.1 hu
    refine ⟨hmono.lt_iff_lt.1 (hσ0.symm ▸ (hLs hu').1), hmono.lt_iff_lt.1 (hσ1.symm ▸ ?_)⟩
    by_contra hle
    have hmem : ((σ u : ℝ) : ℂ) ∈ Ioo a b ×ℂ Ioo (-δ) δ :=
      ⟨by simpa using hσm u, by simpa using (neg_lt_zero.2 hδ), by simpa using hδ⟩
    refine hright (σ u) ⟨not_lt.1 hle, (hσm u).2.le⟩ ?_
    rw [← hTid _ (hσm u)]
    exact (hTlow _ hmem).2 (by simpa using hu')
  · rw [Finset.mem_preimage]
    exact hTlow _ (hR hz)
  · rw [hup _ (hTm (hR hz)) j, (hTside _ (hR hz)).1]
    exact and_congr_right fun _ => hmono.injective.eq_iff' hσ0
  · show Φ (T ⟨σ (u : ℂ).re, δ * (u : ℂ).im⟩) = Φ (σ u)
    rw [Complex.ofReal_re, Complex.ofReal_im, mul_zero, ← Complex.ofReal_def,
      hTid _ (hσm u)]

/-- **The rectangles.**  The closed pieces left by two disjoint families form a forest, and each
has a rectangle of a finger along which its tube circle leaves it for a region that reaches the
boundary; the rectangles are disjoint and avoid given points off the circles. -/
theorem exists_fingerCharts {Pl Pu : Finset (Fin D.size)}
    (hsep : ∀ i ∈ Pl, ∀ j ∈ Pu, Disjoint (range (D.lower i)) (range (D.upper j)))
    {P : Set D.Surface} (hP : P.Finite) (hPc : Disjoint P (circleSet D.lower ∪ circleSet D.upper)) :
    ∃ (n : ℕ) (piece : Fin n → Set D.Surface) (sample : Fin n → D.Surface)
      (parent : Fin n → Option (Fin n)) (arc : Fin n → Fin D.size)
      (chart : Fin n → ℂ → D.Surface) (levels : Fin n → Finset ℝ),
      (∀ C, piece C = connectedComponentIn
        ((⋃ i ∈ Pl, range (D.lower i)) ∪ ⋃ j ∈ Pu, range (D.upper j))ᶜ (sample C)) ∧
      Injective piece ∧
      (∀ C, Disjoint (closure (D.inclusion '' piece C)) ((𝓡∂ 3).boundary M)) ∧
      (∀ x ∉ (⋃ i ∈ Pl, range (D.lower i)) ∪ ⋃ j ∈ Pu, range (D.upper j),
        Disjoint (closure (D.inclusion '' connectedComponentIn
          ((⋃ i ∈ Pl, range (D.lower i)) ∪ ⋃ j ∈ Pu, range (D.upper j))ᶜ x))
            ((𝓡∂ 3).boundary M) → ∃ C, x ∈ piece C) ∧
      WellFounded (fun C' C => parent C = some C') ∧ (∀ C, arc C ∈ Pu) ∧ Injective arc ∧
      (Pairwise fun C C' => Disjoint (chart C '' fingerBox) (chart C' '' fingerBox)) ∧
      (∀ C, sample C ∉ circleSet D.lower ∪ circleSet D.upper ∧
        ∀ C', sample C ∉ chart C' '' fingerBox) ∧
      ∀ C, IsDisc (chart C) fingerBox ∧ Disjoint (chart C '' fingerBox) P ∧
        (levels C : Set ℝ) ⊆ Ioo 0 1 ∧
        (∀ z ∈ fingerBox, chart C z ∈ circleSet D.lower ↔ z.re ∈ levels C) ∧
        (∀ z ∈ fingerBox, ∀ j, chart C z ∈ range (D.upper j) ↔ j = arc C ∧ z.re = 0) ∧
        (∀ z ∈ fingerBox, 0 < z.re → (∀ c ∈ levels C, z.re < c) → chart C z ∈ piece C) ∧
        (∀ z ∈ fingerBox, z.re < 0 → ∀ C', chart C z ∈ piece C' ↔ parent C = some C') ∧
        ∀ z ∈ fingerBox, 1 ≤ z.re → ∀ C', chart C z ∉ piece C' := by
  classical
  obtain ⟨n, piece, parent, arc, hpiece, hinj, hclosed, hex, hwf, harc, harcinj, hdisc⟩ :=
    D.exists_pieceForest hsep
  choose sample hsample hpeq using hpiece
  choose seed Os hseedD hball hseed using hdisc
  have hS : (P ∪ range sample).Finite := hP.union (finite_range sample)
  obtain ⟨Φ, O, hΦd, hΦ⟩ := D.exists_fingerArcs harcinj
    (fun C => (hseedD C).mono isOpen_ball (hball C)) (fun C z hz => (hseed C z hz).1)
    (fun C z hz => (hseed C z hz).2.1) hS
    (disjoint_union_left.2 ⟨hPc, disjoint_left.2 fun _ ⟨C, hC⟩ => hC ▸ hsample C⟩)
  choose hΦD hΦP hΦup a t b d ha hd ht htb hseg hlow hnear hout htr using hΦ
  choose chart levels σ hchart himg hlev hclow hcup hσc hσm hσ0 hσ1 hσI hreal using fun C =>
    D.exists_fingerChart (hΦD C) (hΦup C) (ha C) (ht C) (htb C) (hseg C)
      (fun x hx => hlow C x ⟨hx.1, hx.2.trans (hd C).le⟩)
      (fun x hx h => (hout C x hx).1 (Or.inl h)) (htr C)
  set W := (⋃ i ∈ Pl, range (D.lower i)) ∪ ⋃ j ∈ Pu, range (D.upper j) with hWdef
  have hWsub : W ⊆ circleSet D.lower ∪ circleSet D.upper :=
    union_subset_union (iUnion₂_subset fun i _ => subset_iUnion (fun i => range (D.lower i)) i)
      (iUnion₂_subset fun j _ => subset_iUnion (fun j => range (D.upper j)) j)
  have hmemS : ∀ C, Disjoint (chart C '' fingerBox) (P ∪ range sample) := fun C =>
    (hΦP C).mono_left (himg C)
  -- points joined off the walls are in the same pieces
  have hjoin : ∀ C, ∀ z ∈ fingerBox, ∀ u ∈ Ioo (-8 : ℝ) 8,
      (∀ v ∈ uIcc u z.re, v ∉ levels C ∧ v ≠ 0) →
      ∀ C', chart C z ∈ piece C' ↔ chart C (u : ℂ) ∈ piece C' := by
    intro C z hz u hu hv C'
    set B : Set ℂ := uIcc u z.re ×ℂ Ioo (-1 : ℝ) 1
    have hBbox : B ⊆ fingerBox := fun w hw => ⟨ordConnected_Ioo.uIcc_subset hu hz.1 hw.1, hw.2⟩
    have hpre : IsPreconnected (chart C '' B) :=
      (((convex_uIcc u z.re).linear_preimage Complex.reLm).inter
        ((convex_Ioo (-1 : ℝ) 1).linear_preimage Complex.imLm)).isPreconnected.image _
        ((hchart C).contMDiffOn.continuousOn.mono hBbox)
    have hoff : chart C '' B ⊆ Wᶜ := by
      rintro _ ⟨w, hw, rfl⟩ hW
      rcases hWsub hW with h | h
      · exact (hv _ hw.1).1 ((hclow C w (hBbox hw)).1 h)
      · obtain ⟨j, hj⟩ := mem_iUnion.1 h
        exact (hv _ hw.1).2 ((hcup C w (hBbox hw) j).1 hj).2
    have hzB : chart C z ∈ chart C '' B := mem_image_of_mem _ ⟨right_mem_uIcc, hz.2⟩
    have huB : chart C (u : ℂ) ∈ chart C '' B :=
      mem_image_of_mem _ ⟨by simp, by simp⟩
    have hzu : connectedComponentIn Wᶜ (chart C z) = connectedComponentIn Wᶜ (chart C (u : ℂ)) :=
      (connectedComponentIn_eq (hpre.subset_connectedComponentIn hzB hoff huB))
    rw [hpeq C']
    constructor <;> intro h <;> rw [connectedComponentIn_eq h]
    · rw [hzu]
      exact mem_connectedComponentIn (hoff huB)
    · rw [← hzu]
      exact mem_connectedComponentIn (hoff hzB)
  -- near the circle the arc is in the small disc
  have hseedσ : ∀ C, ∀ u : ℝ, σ C u ≤ d C →
      ∃ w ∈ ball (0 : ℂ) 1, w.re = σ C u ∧ chart C (u : ℂ) = seed C w := fun C u hu => by
    obtain ⟨w, hw, hwr, hwe⟩ := hnear C (σ C u) ⟨(hσI C u).1.le, hu⟩
    exact ⟨w, hw, hwr, (hreal C u).trans hwe⟩
  refine ⟨n, piece, sample, parent, arc, chart, levels, hpeq, hinj, hclosed, hex, hwf, harc,
    harcinj, fun C C' h => (hΦd h).mono (himg C) (himg C'),
    fun C => ⟨hsample C, fun C' h => disjoint_left.1 (hmemS C') h (Or.inr ⟨C, rfl⟩)⟩,
    fun C => ⟨hchart C, (hmemS C).mono_right subset_union_left, hlev C, hclow C, hcup C,
      fun z hz hpos hlt => ?_, fun z hz hneg C' => ?_, fun z hz hge C' h => ?_⟩⟩
  · -- the right side
    obtain ⟨u, hu0, huz, hud⟩ : ∃ u : ℝ, 0 < u ∧ u ≤ z.re ∧ σ C u ≤ d C := by
      have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ≤ z.re ∧ σ C u ≤ d C :=
        (Eventually.and (Iic_mem_nhds hpos) ((hσc C).continuousAt.eventually
          (Iic_mem_nhds (show σ C 0 < d C by rw [hσ0]; exact hd C)))).filter_mono nhdsWithin_le_nhds
      obtain ⟨u, ⟨h1, h2⟩, h3⟩ := (hev.and self_mem_nhdsWithin).exists
      exact ⟨u, h3, h1, h2⟩
    obtain ⟨w, hw, hwr, hwe⟩ := hseedσ C u hud
    refine (hjoin C z hz u ⟨by linarith, by linarith [hz.1.2]⟩ (fun v hv => ?_) C).2 ?_
    · rw [uIcc_of_le huz] at hv
      exact ⟨fun hl => (hv.2.trans_lt (hlt v hl)).ne rfl, (hu0.trans_le hv.1).ne'⟩
    · rw [hwe]
      exact (hseed C w hw).2.2.1 (by rw [hwr, ← hσ0 C]; exact hσm C hu0)
  · -- the left side
    have hlt : σ C z.re < 0 := hσ0 C ▸ hσm C hneg
    obtain ⟨w, hw, hwr, hwe⟩ := hseedσ C z.re (hlt.le.trans (hd C).le)
    rw [hjoin C z hz z.re hz.1 (fun v hv => ?_) C', hwe]
    · exact (hseed C w hw).2.2.2 (by rwa [hwr]) C'
    · rw [uIcc_self, mem_singleton_iff] at hv
      exact ⟨fun hl => by linarith [(hlev C hl).1], by linarith⟩
  · -- the tip
    have h1 : chart C ((1 : ℝ) : ℂ) ∈ piece C' :=
      (hjoin C z hz 1 ⟨by norm_num, by norm_num⟩ (fun v hv => by
        rw [uIcc_of_le hge] at hv
        exact ⟨fun hl => by linarith [(hlev C hl).2, hv.1], by linarith [hv.1]⟩) C').1 h
    rw [hreal C 1, hσ1] at h1
    obtain ⟨hoff, q, hq, hqb⟩ := hout C (t C) ⟨le_rfl, (htb C).le⟩
    rw [hpeq C'] at h1
    refine disjoint_left.1 (hclosed C') (closure_mono (image_mono ?_) hq) hqb
    rw [hpeq C', connectedComponentIn_eq h1]
    exact connectedComponentIn_mono _ (compl_subset_compl.2 hWsub)

end BalancedDiagram

end Sutured

end
