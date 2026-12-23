/-
A sheet of a sutured piece as a decomposing surface of the sutured manifold.
-/
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Canon.Lemmas.Links5.Proofs.SuturedCut.CrossingArcs
import Canon.Lemmas.Links5.Proofs.SuturedCut.SheetTube

/-!
# The decomposing surface of a sheet

Let the sutured manifold `(M, γ)` be a copy of a piece with narrow annuli, and let `φ` cut out a
sheet of the piece.  The sheet is then a decomposing surface of `(M, γ)`.  Its product neighbourhood
may be taken such that the second coordinate is, up to any small factor, the imaginary part of `φ`
times a given positive function.

## Main results

* `Links5.SuturedCut.exists_decomposingSurface`
-/

open scoped Manifold ContDiff
open Set Function Sutured Canon.Sutured

noncomputable section

namespace Links5.SuturedCut

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {oN : Manifold.Orientation (𝓡 3) N}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- **A sheet is a decomposing surface** of every copy of the piece with narrow annuli.  The
coordinate across it may be taken proportional to `im φ * k`, with any small factor `ρ`. -/
theorem exists_decomposingSurface {P : Piece N} {φ : N → ℂ} (hφ : P.IsSheet φ) {U : Set N}
    (hU : IsOpen U) {k : N → ℝ} (hk : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ k U)
    (hUk : ∀ x, 0 ≤ P.height x → 0 < (φ x).re → x ∈ U ∧ 0 < k x) :
    ∃ κ > 0, ∀ δ ∈ Ioo 0 κ, ∀ e : M → N, γ.IsSideCopy oN P.height P.sign e →
      (∀ i z, ∀ t ∈ Icc (-1 : ℝ) 1, P.sign (e (γ.collar i (z, t))) = δ * t) →
      e '' γ.annuli = {y | P.height y = 0 ∧ |P.sign y| ≤ δ} →
      e '' γ.rPlus = {y | P.height y = 0 ∧ δ ≤ P.sign y} →
      e '' γ.rMinus = {y | P.height y = 0 ∧ P.sign y ≤ -δ} →
      ∀ ρ ∈ Ioo 0 κ, ∃ S : DecomposingSurface γ, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ x,
        x ∈ S.tube '' {p | p.2 = t} ↔
          0 < (φ (e x)).re ∧ |(φ (e x)).im| ≤ 1 / 2 ∧ (φ (e x)).im * k (e x) = ρ * t := by
  -- the function may be taken smooth everywhere
  obtain ⟨k', hk', hkk'⟩ := SeeleyExtension.exists_contMDiff_eqOn_of_local (I := 𝓡 3) (f := k)
    (isCompact_nearSheet hφ).isClosed fun x hx =>
      ⟨U, hU.mem_nhds (hUk x hx.1 hx.2.1).1, k, hk, fun _ _ => rfl⟩
  have hk0 : ∀ x, 0 ≤ P.height x → 0 < (φ x).re → |(φ x).im| ≤ 1 / 2 → 0 < k' x :=
    fun x h1 h2 h3 => hkk' (x := x) ⟨h1, h2, h3⟩ ▸ (hUk x h1 h2).2
  obtain ⟨Φ, X, κ, r, hΦ, hκ, hr, hcross⟩ := exists_crossFlow hφ hk' hk0
  obtain ⟨Ψ, Y, δ₂, hΨ, hδ₂, hrim⟩ := exists_rimFlow hφ
  refine ⟨min (min κ δ₂) (r / 2), lt_min (lt_min hκ hδ₂) (half_pos hr),
    fun δ hδ e he hA hann hplus hminus ρ hρ => ?_⟩
  obtain ⟨hδ, hδlt⟩ := hδ
  obtain ⟨hρ, hρr⟩ := hρ
  simp only [lt_min_iff] at hδlt hρr
  have hbd0 : ∀ x ∈ (𝓡∂ 3).boundary M, P.height (e x) = 0 := fun x hx =>
    he.image_boundary.subset (mem_image_of_mem e hx)
  have hbd : ∀ x ∈ (𝓡∂ 3).boundary M, (x ∈ γ.rPlus ↔ δ ≤ P.sign (e x)) ∧
      (x ∈ γ.rMinus ↔ P.sign (e x) ≤ -δ) ∧ (x ∈ γ.annuli ↔ |P.sign (e x)| ≤ δ) := fun x hx => by
    rw [← he.isEmbedding.injective.mem_set_image (s := γ.rPlus),
      ← he.isEmbedding.injective.mem_set_image (s := γ.rMinus),
      ← he.isEmbedding.injective.mem_set_image (s := γ.annuli), hplus, hminus, hann]
    simp [hbd0 x hx]
  -- the tube
  have hre : Continuous fun z => (φ z).re := Complex.continuous_re.comp hφ.contMDiff.continuous
  have hv := hφ.contMDiff_im
  set u : N → ℝ := fun z => (φ z).im * k' z
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u := hv.mul hk'
  set O : Set N := {x | 0 < (φ x).re} ∩ {x | |(φ x).im| < 1 / 2} ∩ {x | |u x| < 2 * ρ}
  have hO : IsOpen O := ((isOpen_lt continuous_const hre).inter
    (isOpen_lt hv.continuous.abs continuous_const)).inter
      (isOpen_lt hu.continuous.abs continuous_const)
  have hfrom := fun x (hx : x ∈ P.sheet φ) τ (hτ : |τ| < 2 * ρ) =>
    hcross x hx.1 (by simp [hx.2]) (by simp [hx.2]) (by simp [hx.2, hr.le]) τ (by linarith)
  have hux : ∀ x ∈ P.sheet φ, u x = 0 := fun x hx => by simp [u, hx.2]
  have hsheet : ∀ z, 0 ≤ P.height z → 0 < (φ z).re → |(φ z).im| ≤ 1 / 2 → |u z| < 2 * ρ →
      Φ (-u z) z ∈ P.sheet φ := fun z hz h1 h2 h3 => by
    obtain ⟨h4, h5, h6, h7, -⟩ := hcross z hz h1 h2 (show |u z| ≤ r by linarith) (-u z)
      (by rw [abs_neg]; linarith)
    refine ⟨h7, hφ.eq_one_of_im_eq_zero h7 ?_ h5.le⟩
    exact (mul_eq_zero.1 (h4.trans (add_neg_cancel _))).resolve_right (hk0 _ h7 h5 h6.le).ne'
  obtain ⟨cs, hS⟩ := hφ.exists_isSheetSurface
  obtain ⟨tube, htube, hts, hto, htd, htb⟩ := exists_sheetTube hS he hu hΦ hρ hO
    (fun x hx τ hτ => by
      obtain ⟨h1, h2, h3, h4, -⟩ := hfrom x hx τ hτ
      have h5 : u (Φ τ x) = τ := h1.trans (by rw [show (φ x).im * k' x = 0 from hux x hx, zero_add])
      exact ⟨⟨h4, ⟨h2, h3⟩, show |u (Φ τ x)| < 2 * ρ by rwa [h5]⟩, h5⟩)
    (fun z hz => ⟨hz.2.2, hsheet z hz.1 hz.2.1.1 (le_of_lt hz.2.1.2) hz.2.2⟩)
    fun x hx τ hτ => (hfrom x hx τ hτ).2.2.2.2.1
  have htr : ∀ t ∈ Icc (-1 : ℝ) 1, |ρ * t| < 2 * ρ := fun t ht => by
    rw [abs_mul, abs_of_pos hρ]
    nlinarith [abs_le.2 ht]
  -- its levels
  have hlevel : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ x, x ∈ tube '' {p | p.2 = t} ↔
      0 < (φ (e x)).re ∧ |(φ (e x)).im| ≤ 1 / 2 ∧ (φ (e x)).im * k (e x) = ρ * t := by
    intro t ht x
    have hx : 0 ≤ P.height (e x) := he.range_eq.subset (mem_range_self x)
    constructor
    · rintro ⟨⟨y, t⟩, rfl, rfl⟩
      obtain ⟨h1, h2, h3, h4, -⟩ := hfrom y y.2 _ (htr t ht)
      rw [htube _ (abs_le.2 ht)]
      refine ⟨h2, h3.le, ?_⟩
      rw [← hkk' (x := Φ (ρ * t) y) ⟨h4, h2, h3.le⟩, h1]
      simp [y.2.2]
    · rintro ⟨h1, h2, h3⟩
      rw [← hkk' (x := e x) ⟨hx, h1, h2⟩] at h3
      have h4 : u (e x) = ρ * t := h3
      refine ⟨(⟨Φ (-u (e x)) (e x), hsheet _ hx h1 h2 (h4 ▸ htr t ht)⟩, t), rfl,
        he.isEmbedding.injective ((htube (_, t) (abs_le.2 ht)).trans ?_)⟩
      show Φ (ρ * t) (Φ (-u (e x)) (e x)) = e x
      rw [← hΦ.map_add, ← h4, add_neg_cancel, hΦ.map_zero]
  have hmiddle : ∀ x, x ∈ tube '' {p | p.2 = 0} ↔ φ (e x) = 1 := fun x => by
    rw [hlevel 0 (by norm_num) x, mul_zero]
    refine ⟨fun ⟨h1, h2, h3⟩ => ?_, fun h => by simp [h]⟩
    have hx : 0 ≤ P.height (e x) := he.range_eq.subset (mem_range_self x)
    exact hφ.eq_one_of_im_eq_zero hx ((mul_eq_zero.1 h3).resolve_right (hUk _ hx h1).2.ne') h1.le
  let S : DecomposingSurface γ :=
    { Surface := P.sheet φ
      isManifold := hS.isManifold
      compactSpace := isCompact_iff_compactSpace.1 <| P.isCompactSide.isCompact.inter_right
        (isClosed_eq hφ.contMDiff.continuous continuous_const)
      tube := tube
      isDecomposingTube := by
        refine ⟨hts, hto, htd, htb, fun y hy => ?_, fun x hx t ht => ?_, fun i y hy => Or.inl ?_⟩
        · exact absurd hy.2 (he.tori_eq ▸ notMem_empty y)
        · have h0 := hbd _ ((htb (x, 0)).2 hx)
          have h1 := hbd _ ((htb (x, t)).2 hx)
          have h2 := (hfrom x x.2 _ (htr t ht)).2.2.2.2.2 ((hS.mem_boundary x).1 hx)
          have h3 := h2 δ ⟨by linarith, hδlt.1.1⟩
          have h4 := h2 (-δ) ⟨by linarith [hδlt.1.1], by linarith⟩
          rw [htube (x, t) (abs_le.2 ht)] at h1
          rw [htube (x, 0) (by simp), mul_zero, hΦ.map_zero] at h0
          rw [h0.1, h0.2.1, h0.2.2, h1.1, h1.2.1, h1.2.2, abs_le, abs_le]
          exact ⟨h3.1, h4.2, and_congr h4.1 h3.2⟩
        · exact isCrossingArc_connectedComponentIn hφ hΨ hδ
            (fun x hx hxs τ hτ => hrim x hx (hxs.trans hδlt.1.2.le) τ (by linarith [hδlt.1.2]))
            he hA (fun x hx hxs => (hbd x hx).2.2.2 hxs) hmiddle i hy }
  exact ⟨S, hlevel⟩

end Links5.SuturedCut

end
