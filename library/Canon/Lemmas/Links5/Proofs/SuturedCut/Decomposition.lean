/-
Cutting a sutured piece along a sheet is a decomposition of the sutured manifold.
-/
import Canon.Lemmas.Analysis.PointPush
import Canon.Lemmas.Links5.Proofs.SuturedCut.Band
import Canon.Lemmas.Links5.Proofs.SuturedCut.Criterion
import Canon.Lemmas.Links5.Proofs.SuturedCut.Rounding
import Canon.Lemmas.Links5.Proofs.SuturedCut.Surface
import Canon.Lemmas.Links5.Proofs.SuturedCut.Transverse
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.Shrink

/-!
# Sheet cuts are decompositions

Let the sutured manifold `(M, γ)` be a copy of a piece, and let `φ` cut out a sheet of the piece.
The sheet is a decomposing surface of `(M, γ)`, and the rounded cuts of small width are the sutured
manifold that results from cutting along it.

## Main definitions

* `Links5.SuturedCut.DecomposesIntoCuts`

## Main results

* `Links5.SuturedCut.exists_isDecomposition`
-/

open scoped Manifold ContDiff
open Set Function Sutured Canon.Sutured

noncomputable section

namespace Links5.SuturedCut

/-- An increasing smooth function that is small and positive at zero and the identity from `y`
on. -/
theorem exists_profile {y b : ℝ} (hy : 0 < y) (hb : 0 < b) : ∃ m : ℝ → ℝ, ContDiff ℝ ∞ m ∧
    StrictMono m ∧ 0 < m 0 ∧ m 0 < b ∧ ∀ t, y ≤ t → m t = t := by
  obtain ⟨m, hm, hd, -, hid, h0⟩ := SmoothReparam.exists_contDiff_deriv_pos_apply_eq_of_mem
    (a := -1) (b := y) (p := 0) (q := min b y / 2) (by norm_num) hy
    (by linarith [lt_min hb hy]) (by linarith [min_le_right b y])
  refine ⟨m, hm, strictMono_of_deriv_pos hd, ?_, ?_, hid⟩ <;> rw [h0]
  · exact half_pos (lt_min hb hy)
  · linarith [min_le_left b y]

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {oN : Manifold.Orientation (𝓡 3) N}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- The narrow rounded cuts of the piece `P` along the sheet of `φ` are decompositions along the
surface `S`, with any suture functions that have the right signs on their edges. -/
def DecomposesIntoCuts (S : DecomposingSurface γ) (oN : Manifold.Orientation (𝓡 3) N) (P : Piece N)
    (φ : N → ℂ) : Prop :=
  ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ s : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s →
    (∀ x, P.cutHeight φ ε x = 0 →
      (0 < s x ↔ 0 < P.cutSign φ x) ∧ (s x = 0 ↔ P.cutSign φ x = 0)) →
    ∀ (M' : Type) [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
      [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M']
      (o' : Manifold.Orientation (𝓡∂ 3) M') (γ' : SuturedManifold o') (f : M' → N),
      γ'.IsSideCopy oN (P.cutHeight φ ε) s f → S.IsDecomposition γ'

/-- **Sheet cuts are decompositions** along the sheet. -/
theorem exists_isDecomposition {P : Piece N} {φ : N → ℂ} (hφ : P.IsSheet φ) {e₀ : M → N}
    (he₀ : γ.IsSideCopy oN P.height P.sign e₀) :
    ∃ (S : DecomposingSurface γ) (e : M → N), γ.IsSideCopy oN P.height P.sign e ∧
      e '' S.carrier = P.sheet φ ∧ DecomposesIntoCuts S oN P φ := by
  have hT := he₀.tori_eq
  obtain ⟨κ₁, hκ₁, y, hy, hround⟩ := exists_roundingMap (oN := oN) hφ
  obtain ⟨κ₃, hκ₃, hband⟩ := exists_cornerBand hφ
  obtain ⟨m, hm, hmono, hm0, hmb, hmy⟩ := exists_profile (lt_min hy hκ₃)
    (lt_min hκ₁ (show 0 < κ₃ / 4 by positivity))
  rw [lt_min_iff] at hmb
  have hmh : ∀ x, 0 ≤ P.height x → 0 < m (P.height x) := fun x hx =>
    hm0.trans_le (hmono.monotone hx)
  -- the surface
  have hmP : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => m (P.height x) :=
    hm.contMDiff.comp P.isCompactSide.contMDiff
  have hre : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => (φ x).re :=
    Complex.reCLM.contDiff.contMDiff.comp hφ.contMDiff
  have hk : ∀ x, 0 ≤ P.height x → 0 < (φ x).re → 0 < √(2 * m (P.height x) / (1 + (φ x).re)) :=
    fun x hx hx' => Real.sqrt_pos.2 (div_pos (by linarith [hmh x hx]) (by linarith))
  obtain ⟨κ₄, hκ₄, hsurf⟩ := exists_decomposingSurface (oN := oN) (γ := γ) hφ
    (U := {x | 0 < m (P.height x) ∧ -1 < (φ x).re})
    ((isOpen_lt continuous_const hmP.continuous).inter (isOpen_lt continuous_const hre.continuous))
    (k := fun x => √(2 * m (P.height x) / (1 + (φ x).re)))
    (fun x ⟨(h1 : 0 < m (P.height x)), (h2 : -1 < (φ x).re)⟩ =>
      have h3 : 0 < 1 + (φ x).re := by linarith
      ((Real.contDiffAt_sqrt (div_pos (mul_pos two_pos h1) h3).ne').contMDiffAt.comp x
        ((contMDiffAt_const.mul (hmP x)).div₀ (contMDiffAt_const.add (hre x))
          h3.ne')).contMDiffWithinAt)
    fun x hx hx' => ⟨⟨hmh x hx, by linarith⟩, hk x hx hx'⟩
  obtain ⟨e, δ, hδ, hδκ, he, heC, heA, heP, heM, -⟩ :=
    exists_narrowCopy he₀ (lt_min (lt_min hκ₁ hκ₃) hκ₄)
  rw [lt_min_iff, lt_min_iff] at hδκ
  obtain ⟨ρ, hρ, hρκ⟩ := exists_between hκ₄
  obtain ⟨S, hS⟩ := hsurf δ ⟨hδ, hδκ.2⟩ e he heC heA heP heM ρ ⟨hρ, hρκ⟩
  obtain ⟨ε₁, hε₁, hround⟩ := hround m hm.continuous hmono hm0 hmb.1
    (fun t ht => hmy t ((min_le_left _ _).trans ht)) δ ⟨hδ, hδκ.1.1⟩
  obtain ⟨ε₂, hε₂, hband⟩ := hband m hm.continuous hmono hm0
    (by rw [hmy κ₃ (min_le_right _ _)]; linarith [hmb.2]) δ ⟨hδ, hδκ.1.2⟩
  obtain ⟨ε₃, -, hε₃⟩ := hφ.exists_isAdmissibleWidth one_pos
  refine ⟨S, e, he, ?_, min (min ε₁ ε₂) (min ε₃ (min (ρ ^ 2) (m 0 / 4))),
    lt_min (lt_min hε₁ hε₂) (lt_min hε₃.1 (lt_min (by positivity) (by positivity))),
    fun ε hε s hs hss M' _ _ _ _ _ o' γ' f hf => ?_⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hy : 0 ≤ P.height (e x) := he.range_eq.subset (mem_range_self x)
      obtain ⟨h1, -, h2⟩ := (hS 0 (by norm_num) x).1 hx
      rw [mul_zero, mul_eq_zero, or_iff_left (hk _ hy h1).ne'] at h2
      exact ⟨hy, hφ.eq_one_of_im_eq_zero hy h2 h1.le⟩
    · rintro ⟨hy, h1⟩
      obtain ⟨x, rfl⟩ := he.range_eq.superset hy
      exact ⟨x, (hS 0 (by norm_num) x).2 (by simp [h1]), rfl⟩
  obtain ⟨hε0, hεlt⟩ := hε
  simp only [lt_min_iff] at hεlt
  obtain ⟨⟨hεr, hεb⟩, hεa, hερ, hεm⟩ := hεlt
  -- the surface with a product neighbourhood of the width of the cut
  have hκ : √ε / ρ ∈ Ioc (0 : ℝ) 1 :=
    ⟨div_pos (Real.sqrt_pos.2 hε0) hρ, (div_le_one hρ).2 (Real.sqrt_le_iff.2 ⟨hρ.le, hερ.le⟩)⟩
  rw [← S.isDecomposition_shrink_iff hT hκ]
  have hS' : IsSheetTube (S.shrink hT hκ) P φ e m ε := fun t ht x => by
    have h1 : (S.shrink hT hκ).tube '' {p | p.2 = t} = S.tube '' {p | p.2 = √ε / ρ * t} := by
      ext y
      constructor
      · rintro ⟨⟨z, t⟩, rfl, rfl⟩
        exact ⟨(z, _), rfl, rfl⟩
      · rintro ⟨⟨z, t'⟩, rfl, rfl⟩
        exact ⟨(z, t), rfl, rfl⟩
    rw [h1, hS _ (abs_le.1 ?_), ← mul_assoc, mul_div_cancel₀ _ hρ.ne']
    rw [abs_mul, abs_of_pos hκ.1]
    exact mul_le_one₀ hκ.2 (abs_nonneg _) (abs_le.2 ht)
  obtain ⟨f', Ψ, hf', hΨc, hΨi, hΨr, hΨB, hΨA, hΨP, hΨM, K, hK, hKf, hKm⟩ :=
    hround ε ⟨hε0, hεr⟩ s hs hss (fun x hx hsx =>
      surjective_mfderiv_of_isSideCopy (hε₃.2 ε ⟨hε0, hεa.le⟩).1 hs hf hx hsx) M' o' γ' f hf
  obtain ⟨d, hdc, hdi, hd0, hdr, hdδ⟩ := hband ε ⟨hε0, hεb⟩
  refine isDecomposition_of_map hφ he hS' hmono hε0 (by linarith) hδ heA heP heM hf.tori_eq
    (fun x hx => isLocalDiffeomorphAt_of_isSideCopy hf' hx) hf'.preservesAt (fun x => ?_) hΨc hΨi
    hΨr hΨB hΨA hΨP hΨM hK hKf hKm hdc hdi hd0 hdr hdδ
  have h0 : 0 ≤ P.cutHeight φ ε (f' x) := hf'.range_eq.subset (mem_range_self x)
  exact pos_of_mul_pos_right (hε0.trans_le (sub_nonneg.1 h0)) (Complex.normSq_nonneg _)

end Links5.SuturedCut

end
