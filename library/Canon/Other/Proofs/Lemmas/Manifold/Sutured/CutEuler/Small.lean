import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.EdgeCurves
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.NearEdge
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.SheetPart

/-!
# The Euler characteristics of the parts of a thin cut

For every small width the plus part of the edge of a cut has the Euler characteristic of `R₊` and
the sheet together, and the minus part that of `R₋` and the sheet together.

## Main results

* `Canon.Sutured.Piece.IsSheet.exists_hasEulerChar_cut`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ}

namespace Piece

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- An onto differential stays onto under an onto linear map of the values. -/
theorem surjective_mfderiv_clm_comp {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V →L[ℝ] W) (hL : Surjective L) {G : N → V}
    {x : N} (hG : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) G x)
    (h : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) G x)) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, W) (fun y => L (G y)) x) := fun w => by
  obtain ⟨v, hv⟩ := hL w
  obtain ⟨u, hu⟩ := h v
  refine ⟨u, ?_⟩
  have hcomp := (L.hasFDerivAt (x := G x)).hasMFDerivAt.comp x hG.hasMFDerivAt
  rw [show (fun y => L (G y)) = L ∘ G from rfl]
  erw [hcomp.mfderiv]
  exact (congrArg L hu).trans hv

/-- For every small width the plus part of the edge of the cut has the Euler characteristic of
`R₊` and the sheet together. -/
theorem IsSheet.exists_hasEulerChar_plus (hφ : P.IsSheet φ) (o : ManifoldOrientation (𝓡 3) N) :
    ∃ ε₀ > (0 : ℝ), ∃ r s : ℤ, HasEulerChar P.rPlus r ∧ HasEulerChar (P.sheet φ) s ∧
      ∀ ε ∈ Ioc 0 ε₀,
        HasEulerChar ↥{z | P.cutHeight φ ε z = 0 ∧ 0 ≤ P.cutSign φ z} (r + s) := by
  obtain ⟨C⟩ := hφ.nonempty_cutCollar
  obtain ⟨B⟩ := C.nonempty_bounds hφ
  obtain ⟨c, hc, hsmall⟩ := B.exists_isThin
  obtain ⟨ε₁, hε₁, hthin⟩ := hsmall c ⟨hc, le_rfl⟩
  obtain ⟨δ, hδle, hδ⟩ := hφ.exists_isAdmissibleWidth hε₁
  have hrim := hφ.hasEulerChar_rim
  obtain ⟨e, he⟩ := Chartwise.IsCompactSide.exists_hasEulerChar_edge P.isCompactSide o
  obtain ⟨ℓ, b, hℓ, hb, hR⟩ := C.exists_split_rPlus hφ
    (e := e) he hrim P.hasEulerChar_sutures hφ.finite_rim_inter_sutures
  have hS : ∀ ε ∈ Ioc 0 δ, ∃ s, HasEulerChar (P.sheet φ) s ∧
      HasEulerChar ↥{z | P.cutHeight φ ε z = 0 ∧ 0 ≤ P.cutSign φ z} (b - ℓ + s) := by
    intro ε hε
    have hB := hthin ε ⟨hε.1, hε.2.trans hδle⟩
    obtain ⟨e', he'⟩ := Chartwise.IsCompactSide.exists_hasEulerChar_edge (hδ.2 ε hε).1 o
    obtain ⟨s, hs, hU₁, hmid⟩ := hB.exists_hasEulerChar_sheetPart hφ he' hrim
    refine ⟨s, hs, ?_⟩
    have hU₂ := hB.hasEulerChar_nearEdge hφ hrim hℓ hb
    set A : Set N := {z | P.cutHeight φ ε z = 0 ∧ 0 ≤ P.cutSign φ z}
    set O₁ : Set N := {z | P.height z < c}
    set O₂ : Set N := {z | c / 2 < P.height z}
    have h1 : A ∩ O₁ =
        {z | P.cutHeight φ ε z = 0 ∧ P.height z < c ∧ 0 ≤ P.cutSign φ z} :=
      Set.ext fun z => ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩
    have h2 : A ∩ O₂ =
        {z | P.cutHeight φ ε z = 0 ∧ c / 2 < P.height z ∧ 0 ≤ P.cutSign φ z} :=
      Set.ext fun z => ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩
    have h12 : (A ∩ O₁) ∩ (A ∩ O₂) =
        {z | P.cutHeight φ ε z = 0 ∧ P.height z ∈ Ioo (c / 2) c ∧ 0 ≤ P.cutSign φ z} :=
      Set.ext fun z => ⟨fun h => ⟨h.1.1.1, ⟨h.2.2, h.1.2⟩, h.1.1.2⟩,
        fun h => ⟨⟨⟨h.1, h.2.2⟩, h.2.1.2⟩, ⟨h.1, h.2.2⟩, h.2.1.1⟩⟩
    rw [show b - ℓ + s = b - ℓ + s - 0 by ring]
    refine (HasEulerChar.of_cover_subset (A := A) (U := A ∩ O₁) (V := A ∩ O₂)
      (isOpen_lt P.continuous_height continuous_const)
      (isOpen_lt continuous_const P.continuous_height) (inter_comm _ _) (inter_comm _ _)
      (fun z hz => ?_) (by rwa [h12])).1 (by rwa [h1]) (by rwa [h2])
    rcases lt_or_ge (P.height z) c with h | h
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr ⟨hz, show c / 2 < P.height z by linarith [hB.height_pos]⟩
  obtain ⟨s, hs, -⟩ := hS δ ⟨hδ.1, le_rfl⟩
  refine ⟨δ, hδ.1, b - ℓ, s, hR, hs, fun ε hε => ?_⟩
  obtain ⟨s', hs', h⟩ := hS ε hε
  rwa [hs.unique hs']

/-- The piece with the two parts of its edge exchanged. -/
def neg (P : Piece N) : Piece N where
  height := P.height
  sign x := -P.sign x
  filled := P.filled
  isCompactSide := P.isCompactSide
  contMDiff_sign := P.contMDiff_sign.neg
  transverse x hx hs := surjective_mfderiv_clm_comp
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ))
    (fun v => ⟨(v.1, -v.2), Prod.ext rfl (neg_neg v.2)⟩)
    ((P.isCompactSide.contMDiff.prodMk_space P.contMDiff_sign x).mdifferentiableAt (by simp))
    (P.transverse x hx (by rwa [abs_neg] at hs))
  isConnected := P.isConnected
  filled_subset := fun x hx => ⟨(P.filled_subset hx).1, by simp [(P.filled_subset hx).2]⟩
  filled_components x hx := by
    simpa only [neg_eq_zero] using P.filled_components x hx

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- The plus part of the exchanged piece is the minus part. -/
theorem rPlus_neg : P.neg.rPlus = P.rMinus := by
  ext x
  simp [rPlus, rMinus, neg]

omit [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] in
/-- The conjugate of a map to the plane has the same gauge. -/
theorem cutGauge_conj (z : N) : cutGauge (starRingEnd ℂ ∘ φ) z = cutGauge φ z := by
  have h : Complex.normSq (starRingEnd ℂ (φ z) - 1) = Complex.normSq (φ z - 1) := by
    simp [Complex.normSq_apply]
  simp only [cutGauge, comp_apply, h]

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- The conjugate map is a sheet of the exchanged piece. -/
theorem IsSheet.neg (hφ : P.IsSheet φ) : P.neg.IsSheet (starRingEnd ℂ ∘ φ) := by
  have hone : ∀ x, (starRingEnd ℂ ∘ φ) x = 1 ↔ φ x = 1 := fun x => by
    rw [comp_apply, ← map_one (starRingEnd ℂ), (starRingEnd ℂ).injective.eq_iff, map_one]
  have him : ∀ x : N, ((starRingEnd ℂ ∘ φ) x).im = -(φ x).im := fun x => by simp
  have himf : (fun y => ((starRingEnd ℂ ∘ φ) y).im) = fun y => -(φ y).im := funext him
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im :=
    Complex.imCLM.contMDiff.comp hφ.contMDiff
  refine ⟨Complex.conjCLE.toContinuousLinearMap.contMDiff.comp hφ.contMDiff,
    fun x hx => by simpa using hφ.norm_eq_one x hx, fun x hx h1 h0 => ?_, fun x hx h1 => ?_,
    fun x hx hs h1 => ?_, fun x hx h1 => hφ.ne_one_of_filled x hx ((hone x).1 h1)⟩
  · rw [himf] at h0
    refine hφ.regular x hx ((hone x).1 h1) ?_
    refine ContinuousLinearMap.ext fun w => ?_
    have hcomp := (-ContinuousLinearMap.id ℝ ℝ).hasFDerivAt.hasMFDerivAt.comp x
      ((hu x).mdifferentiableAt (by simp)).hasMFDerivAt
    have h0' : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) ((-ContinuousLinearMap.id ℝ ℝ) ∘ fun y => (φ y).im) x = 0 :=
      h0
    erw [hcomp.mfderiv] at h0'
    exact neg_eq_zero.1 (DFunLike.congr_fun h0' w)
  · rw [show (fun y => (P.neg.height y, ((starRingEnd ℂ ∘ φ) y).im)) =
      fun y => (P.height y, -(φ y).im) from funext fun y => by rw [him]; rfl]
    exact surjective_mfderiv_clm_comp
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ))
      (fun v => ⟨(v.1, -v.2), Prod.ext rfl (neg_neg v.2)⟩)
      ((P.isCompactSide.contMDiff.prodMk_space hu x).mdifferentiableAt (by simp))
      (hφ.transverse x hx ((hone x).1 h1))
  · rw [show (fun y => (P.neg.height y, P.neg.sign y, ((starRingEnd ℂ ∘ φ) y).im)) =
      fun y => (P.height y, -P.sign y, -(φ y).im) from funext fun y => by rw [him]; rfl]
    exact surjective_mfderiv_clm_comp
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod (-ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
      (fun v => ⟨(v.1, -v.2), Prod.ext rfl (neg_neg v.2)⟩)
      ((P.isCompactSide.contMDiff.prodMk_space (P.contMDiff_sign.prodMk_space hu) x
        ).mdifferentiableAt (by simp))
      (hφ.transverse_sutures x hx (neg_eq_zero.1 hs) ((hone x).1 h1))

/-- For every small width the parts of the edge of the cut have the Euler characteristics of
`R₊`, `R₋` and the sheet together. -/
theorem IsSheet.exists_hasEulerChar_cut (hφ : P.IsSheet φ)
    (o : ManifoldOrientation (𝓡 3) N) :
    ∃ ε₀ > (0 : ℝ), ∃ r r' s : ℤ, HasEulerChar P.rPlus r ∧ HasEulerChar P.rMinus r' ∧
      HasEulerChar (P.sheet φ) s ∧ ∀ ε ∈ Ioc 0 ε₀,
        HasEulerChar ↥{z | P.cutHeight φ ε z = 0 ∧ 0 ≤ P.cutSign φ z} (r + s) ∧
          HasEulerChar ↥{z | P.cutHeight φ ε z = 0 ∧ P.cutSign φ z ≤ 0} (r' + s) := by
  obtain ⟨ε₁, h₁, r, s, hr, hs, hplus⟩ := hφ.exists_hasEulerChar_plus o
  obtain ⟨ε₂, h₂, r', s', hr', hs', hminus⟩ := hφ.neg.exists_hasEulerChar_plus o
  have hsheet : P.neg.sheet (starRingEnd ℂ ∘ φ) = P.sheet φ := by
    ext x
    refine and_congr Iff.rfl ?_
    rw [comp_apply, ← map_one (starRingEnd ℂ), (starRingEnd ℂ).injective.eq_iff, map_one]
  rw [hsheet] at hs'
  rw [rPlus_neg] at hr'
  refine ⟨min ε₁ ε₂, lt_min h₁ h₂, r, r', s, hr, hr', hs, fun ε hε =>
    ⟨hplus ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩, ?_⟩⟩
  have hset : {z | P.neg.cutHeight (starRingEnd ℂ ∘ φ) ε z = 0 ∧
      0 ≤ P.neg.cutSign (starRingEnd ℂ ∘ φ) z} =
      {z | P.cutHeight φ ε z = 0 ∧ P.cutSign φ z ≤ 0} := by
    ext z
    have e1 : P.neg.cutHeight (starRingEnd ℂ ∘ φ) ε z = P.cutHeight φ ε z := by
      simp only [cutHeight, cutGauge_conj]
      rfl
    have e2 : P.neg.cutSign (starRingEnd ℂ ∘ φ) z = -P.cutSign φ z := by
      simp only [cutSign, cutGauge_conj, comp_apply, Complex.conj_im,
        show P.neg.sign z = -P.sign z from rfl, show P.neg.height z = P.height z from rfl]
      ring
    simp only [mem_ofPred_eq, e1, e2, neg_nonneg]
  have h := hminus ε ⟨hε.1, hε.2.trans (min_le_right _ _)⟩
  rw [hset] at h
  rwa [hs.unique hs']

end Piece

end Canon.Sutured

end
