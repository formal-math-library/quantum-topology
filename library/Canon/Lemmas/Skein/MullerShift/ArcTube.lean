/-
A tube about the knot closing an arc next to the boundary.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Skein.CoreTube
import Canon.Lemmas.Skein.MullerShift.ArcGerm
import Canon.Lemmas.Skein.MullerShift.ArcKnot
import Canon.Lemmas.Skein.Projections
import Canon.Skein.Algebra
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The tube of the knot of an arc

The middle of the core of a band and the closing piece of its two ends form a knot in the
interior of the thickened surface.  A band along this knot is built which is the given band in
the middle, turns inside an open half-plane at the ends to a constant direction, and turns on to
the real direction of the coordinates over the closing piece.  The tube along it is exact on the
real axis over the closing piece, so the ends of the arc left out meet it on the negative real
axis only, away from the knot.

## Main statement

* `Skein.IsArcChart.exists_arcTube`: the tube.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Skein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A map of a strip of length more than one which agrees with its translate where both are given
extends to a periodic map, whose differential on the axis is injective if that of the map is. -/
private theorem exists_periodic_extension {f : ℝ × ℝ → S × ℝ}
    (hf : ∀ p : ℝ × ℝ, p.1 ∈ Ioo (1 / 4 : ℝ) (7 / 4) →
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ f p)
    (hper : ∀ τ ∈ Ioo (1 / 4 : ℝ) (3 / 4), ∀ x, f (τ + 1, x) = f (τ, x))
    (hinj : ∀ τ ∈ Ico (1 / 2 : ℝ) (3 / 2),
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) f (τ, 0))) :
    ∃ β : ℝ × ℝ → S × ℝ, ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ β ∧
      (∀ τ x, β (τ + 1, x) = β (τ, x)) ∧
      (∀ s, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) β (s, 0))) ∧
      ∀ p : ℝ × ℝ, p.1 ∈ Ioo (1 / 4 : ℝ) (7 / 4) → β p = f p := by
  let β : ℝ × ℝ → S × ℝ := fun p => f (Int.fract (p.1 - 1 / 2) + 1 / 2, p.2)
  have hshift : ∀ (k : ℤ) (p : ℝ × ℝ), β (p.1 - k, p.2) = β p := fun k p => by
    simp only [β]
    rw [show p.1 - (k : ℝ) - 1 / 2 = p.1 - 1 / 2 - k by ring, Int.fract_sub_intCast]
  have hval : ∀ p : ℝ × ℝ, p.1 ∈ Ioo (1 / 4 : ℝ) (7 / 4) → β p = f p := by
    rintro ⟨u, x⟩ hu
    simp only [mem_Ioo] at hu
    show f (Int.fract (u - 1 / 2) + 1 / 2, x) = f (u, x)
    rcases lt_or_ge u (1 / 2) with h | h
    · rw [show Int.fract (u - 1 / 2) = u + 1 / 2 from Int.fract_eq_iff.2
        ⟨by linarith [hu.1], by linarith, -1, by push_cast; ring⟩,
        show u + 1 / 2 + 1 / 2 = u + 1 by ring]
      exact hper u ⟨hu.1, by linarith⟩ x
    rcases lt_or_ge u (3 / 2) with h' | h'
    · rw [Int.fract_eq_self.2 ⟨by linarith, by linarith⟩, show u - 1 / 2 + 1 / 2 = u by ring]
    · rw [show Int.fract (u - 1 / 2) = u - 3 / 2 from Int.fract_eq_iff.2
        ⟨by linarith, by linarith [hu.2], 1, by push_cast; ring⟩,
        show u - 3 / 2 + 1 / 2 = u - 1 by ring,
        ← hper (u - 1) ⟨by linarith, by linarith [hu.2]⟩ x, sub_add_cancel]
  have hloc : ∀ p : ℝ × ℝ, ∃ k : ℤ, p.1 - k ∈ Ico (1 / 2 : ℝ) (3 / 2) ∧
      β =ᶠ[𝓝 p] f ∘ fun q => q + (-(k : ℝ), 0) := by
    intro p
    refine ⟨⌊p.1 - 1 / 2⌋, ⟨by linarith [Int.floor_le (p.1 - 1 / 2)],
      by linarith [Int.lt_floor_add_one (p.1 - 1 / 2)]⟩, ?_⟩
    have hopen : IsOpen {q : ℝ × ℝ | q.1 - ⌊p.1 - 1 / 2⌋ ∈ Ioo (1 / 4 : ℝ) (7 / 4)} :=
      isOpen_Ioo.preimage (continuous_fst.sub continuous_const)
    filter_upwards [hopen.mem_nhds (show p.1 - ⌊p.1 - 1 / 2⌋ ∈ Ioo (1 / 4 : ℝ) (7 / 4) from
      ⟨by linarith [Int.floor_le (p.1 - 1 / 2)],
        by linarith [Int.lt_floor_add_one (p.1 - 1 / 2)]⟩)] with q hq
    rw [← hshift ⌊p.1 - 1 / 2⌋ q, hval _ hq]
    exact congrArg f (Prod.ext (by simp [sub_eq_add_neg]) (by simp))
  have hT : ∀ k : ℤ, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      fun q : ℝ × ℝ => q + (-(k : ℝ), 0) := fun k =>
    (contDiff_id.add contDiff_const).contMDiff
  refine ⟨β, fun p => ?_, fun τ x => ?_, fun s => ?_, hval⟩
  · obtain ⟨k, hk, he⟩ := hloc p
    refine ContMDiffAt.congr_of_eventuallyEq (ContMDiffAt.comp p (hf _ ?_) (hT k p)) he
    simp only [Prod.fst_add, mem_Ioo]
    constructor <;> linarith [hk.1, hk.2]
  · simpa using (hshift 1 (τ + 1, x)).symm
  · obtain ⟨k, hk, he⟩ := hloc (s, 0)
    have hf' := (hf ((s, 0) + (-(k : ℝ), 0)) (by
      simp only [Prod.fst_add, mem_Ioo]
      constructor <;> linarith [hk.1, hk.2])).mdifferentiableAt (by simp)
    rw [he.mfderiv_eq, mfderiv_comp (s, (0 : ℝ)) hf' ((hT k _).mdifferentiableAt (by simp))]
    rw [mfderiv_eq_fderiv (f := fun q : ℝ × ℝ => q + (-(k : ℝ), 0)), fderiv_add_const,
        fderiv_fun_id]
    intro v w hvw
    have he' : ((s, 0) : ℝ × ℝ) + (-(k : ℝ), 0) = (s - k, 0) := by simp [sub_eq_add_neg]
    have hi := hinj (s - k) hk
    rw [← he'] at hi
    exact hi hvw

/-- The parameter on the band of a parameter of the knot next to `1`. -/
private def wrap (τ : ℝ) : ℝ :=
  if τ ≤ 1 then τ else τ - 1

private theorem wrap_eventuallyEq {τ : ℝ} (h : τ ≠ 1) :
    ∃ k : ℝ, wrap =ᶠ[𝓝 τ] (fun u => u - k) ∧ wrap τ = τ - k ∧ (k = 0 ∧ τ < 1 ∨ k = 1 ∧ 1 < τ) := by
  rcases h.lt_or_gt with h | h
  · exact ⟨0, eventually_of_mem (isOpen_Iio.mem_nhds h) fun u (hu : u < 1) => by
      simp [wrap, hu.le], by simp [wrap, h.le], Or.inl ⟨rfl, h⟩⟩
  · exact ⟨1, eventually_of_mem (isOpen_Ioi.mem_nhds h) fun u (hu : 1 < u) => by
      simp [wrap, not_le.2 hu], by simp [wrap, not_le.2 h], Or.inr ⟨rfl, h⟩⟩

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Inside its rectangle a band is smooth with injective differential. -/
private theorem band_at_interior {b : ℝ × ℝ → S × ℝ}
    (hb : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ b bandRect)
    (hinj : ∀ p ∈ bandRect,
      Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) b bandRect p))
    {p : ℝ × ℝ} (h1 : p.1 ∈ Ioo (0 : ℝ) 1) (h2 : |p.2| < 1) :
    bandRect ∈ 𝓝 p ∧ ContMDiffAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ b p ∧
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) b p) := by
  have hn : bandRect ∈ 𝓝 p :=
    mem_of_superset (prod_mem_nhds (Icc_mem_nhds h1.1 h1.2)
      (Icc_mem_nhds (abs_lt.1 h2).1 (abs_lt.1 h2).2)) (Subset.refl _)
  refine ⟨hn, hb.contMDiffAt hn, ?_⟩
  rw [← mfderivWithin_of_mem_nhds hn]
  exact hinj p (mem_of_mem_nhds hn)

namespace IsArcChart

variable {x₀ : S} {h₀ h₁ R : ℝ} {O : Set (S × ℝ)} {κ : S × ℝ → ℂ × ℝ} {χ : ℂ × ℝ → S × ℝ}
  {b : ℝ × ℝ → S × ℝ} {t₁ tb tA η : ℝ} {P₀ P₁ : ℂ} {ℓ ℓg zg : ℝ → ℂ} {cg τg : ℝ → ℝ}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The coordinates of the core and of the closing piece. -/
private theorem closing_mem (h : IsArcChart x₀ h₀ h₁ R O κ χ)
    (hgerm₀ : ∀ t ∈ Icc 0 t₁, b (t, 0) ∈ O) (hgerm₁ : ∀ t ∈ Icc (1 - t₁) 1, b (t, 0) ∈ O)
    (hc : IsArcClosing (coreCoord κ b) t₁ tb tA η ℓ ℓg zg cg τg) (hηR : η < R)
    (htb : 0 < tb) :
    ∀ τ ∈ Ioo (1 - t₁) (1 + t₁), 0 < (zg τ).re ∧ ‖zg τ‖ < R ∧ (zg τ, cg τ) ∈ arcBox R := by
  intro τ hτ
  have hre := hc.re_pos τ hτ
  suffices hn : ‖zg τ‖ < R from ⟨hre, hn, hre.le, hn⟩
  rcases lt_or_ge τ (1 - tb) with h1 | h1
  · have e := congrArg Prod.fst (hc.left τ ⟨hτ.1, h1.le⟩)
    simp only [coreCoord] at e
    rw [e]
    exact (h.toCoord_mem _ (hgerm₁ τ ⟨hτ.1.le, by linarith⟩)).1.2
  rcases lt_or_ge (1 + tb) τ with h2 | h2
  · have e := congrArg Prod.fst (hc.right τ ⟨h2.le, hτ.2⟩)
    simp only [coreCoord] at e
    rw [e]
    exact (h.toCoord_mem _ (hgerm₀ (τ - 1) ⟨by linarith, by linarith [hτ.2]⟩)).1.2
  · exact (hc.small τ ⟨h1, h2⟩).trans_lt hηR

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A band along the knot. -/
private theorem exists_arcBand (h : IsArcChart x₀ h₀ h₁ R O κ χ)
    (hb : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ b bandRect)
    (hinj : ∀ p ∈ bandRect,
      Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) b bandRect p))
    (htb : 0 < tb) (htbA : tb < tA) (htA : tA < t₁) (ht₁ : t₁ ≤ 1 / 4)
    (hgerm₀ : ∀ t ∈ Icc 0 t₁, b (t, 0) ∈ O ∧ 0 < (bandCoordDeriv κ b t (1, 0)).2 ∧
      0 < (acrossCore κ b t * (starRingEnd ℂ) P₀).re ∧
      HasFDerivWithinAt (κ ∘ b) (bandCoordDeriv κ b t) bandRect (t, 0))
    (hgerm₁ : ∀ t ∈ Icc (1 - t₁) 1, b (t, 0) ∈ O ∧ 0 < (bandCoordDeriv κ b t (1, 0)).2 ∧
      0 < (acrossCore κ b t * (starRingEnd ℂ) P₁).re ∧
      HasFDerivWithinAt (κ ∘ b) (bandCoordDeriv κ b t) bandRect (t, 0))
    (hc : IsArcClosing (coreCoord κ b) t₁ tb tA η ℓ ℓg zg cg τg) (hηR : η < R) :
    ∃ (β : ℝ × ℝ → S × ℝ) (σ : ℝ), 0 < σ ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ β ∧
      (∀ τ x, β (τ + 1, x) = β (τ, x)) ∧
      (∀ s, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) β (s, 0))) ∧
      (∀ t ∈ Icc tb (1 - tb), β (t, 0) = b (t, 0)) ∧
      ∀ τ ∈ Icc (1 - tA) (1 + tA), ∀ x : ℝ, |x| ≤ σ → β (τ, x) = χ (zg τ + x, cg τ) := by
  classical
  have hbox := h.closing_mem (fun t ht => (hgerm₀ t ht).1) (fun t ht => (hgerm₁ t ht).1) hc hηR htb
  obtain ⟨a₁, a₂, a₃, a₄, hA1, h12, h23, h34, h41⟩ :
      ∃ a₁ a₂ a₃ a₄, tA < a₁ ∧ a₁ < a₂ ∧ a₂ < a₃ ∧ a₃ < a₄ ∧ a₄ < t₁ := by
    refine ⟨tA + (t₁ - tA) / 5, tA + 2 * (t₁ - tA) / 5, tA + 3 * (t₁ - tA) / 5,
      tA + 4 * (t₁ - tA) / 5, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  let φ₂ : ContDiffBump (1 : ℝ) := ⟨a₁, a₂, by linarith, h12⟩
  let φ₃ : ContDiffBump (1 : ℝ) := ⟨a₂, a₃, by linarith, h23⟩
  have hdist : ∀ τ : ℝ, dist τ 1 = |τ - 1| := fun τ => Real.dist_eq τ 1
  have h2zero : ∀ τ, φ₃ τ ≠ 1 → φ₂ τ = 0 ∧ a₂ < |τ - 1| := fun τ hne => by
    have h' : a₂ < |τ - 1| := not_le.1 fun hle =>
      hne (φ₃.one_of_mem_closedBall (Metric.mem_closedBall.2 ((hdist τ).trans_le hle)))
    exact ⟨φ₂.zero_of_le_dist (le_of_lt ((hdist τ).symm ▸ h')), h'⟩
  have h3one : ∀ τ, |τ - 1| ≤ a₂ → φ₃ τ = 1 := fun τ hle =>
    φ₃.one_of_mem_closedBall (Metric.mem_closedBall.2 ((hdist τ).trans_le hle))
  have h2one : ∀ τ, |τ - 1| ≤ a₁ → φ₂ τ = 1 := fun τ hle =>
    φ₂.one_of_mem_closedBall (Metric.mem_closedBall.2 ((hdist τ).trans_le hle))
  let V : ℝ → ℂ := fun τ =>
    Complex.exp (((1 - φ₂ τ : ℝ) : ℂ) * (if τ ≤ 1 then Complex.log P₁ else Complex.log P₀))
  have hV1 : ∀ τ, |τ - 1| ≤ a₁ → V τ = 1 := fun τ hτ => by simp [V, h2one τ hτ]
  have hV : ∀ τ, ContDiffAt ℝ ∞ V τ := by
    intro τ
    rcases lt_trichotomy τ 1 with hlt | rfl | hgt
    · refine ((((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub φ₂.contDiff)).mul
        contDiff_const).cexp).contDiffAt (x := τ)).congr_of_eventuallyEq
          (f := fun u => Complex.exp (((1 - φ₂ u : ℝ) : ℂ) * Complex.log P₁)) ?_
      exact eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun u (hu : u < 1) => by
        simp [V, hu.le]
    · refine (contDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq ?_
      exact eventually_of_mem (Metric.closedBall_mem_nhds (1 : ℝ) (show 0 < a₁ by linarith))
        fun u hu => hV1 u ((hdist u).symm.trans_le hu)
    · refine ((((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub φ₂.contDiff)).mul
        contDiff_const).cexp).contDiffAt (x := τ)).congr_of_eventuallyEq
          (f := fun u => Complex.exp (((1 - φ₂ u : ℝ) : ℂ) * Complex.log P₀)) ?_
      exact eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun u (hu : 1 < u) => by
        simp [V, not_le.2 hu]
  -- the band in coordinates
  let B : ℝ × ℝ → ℂ × ℝ := fun p =>
    (1 - φ₃ p.1) • κ (b (wrap p.1, p.2)) + φ₃ p.1 • (zg p.1 + p.2 • V p.1, cg p.1)
  have hB1 : ∀ p : ℝ × ℝ, φ₃ p.1 = 1 → B p = (zg p.1 + p.2 • V p.1, cg p.1) := fun p hp => by
    simp only [B, hp, sub_self, zero_smul, one_smul, zero_add]
  have hwrap : ∀ τ ∈ Icc (1 - t₁) (1 + t₁),
      wrap τ ∈ Icc 0 t₁ ∪ Icc (1 - t₁) 1 := by
    intro τ hτ
    by_cases hle : τ ≤ 1
    · exact Or.inr (by simpa [wrap, hle] using And.intro (by linarith [hτ.1]) hle)
    · exact Or.inl (by
        simp only [wrap, if_neg hle]
        exact ⟨by linarith [not_le.1 hle], by linarith [hτ.2]⟩)
  have hG : ∀ τ ∈ Ioo (1 - t₁) (1 + t₁), tb < |τ - 1| →
      κ (b (wrap τ, 0)) = (zg τ, cg τ) := by
    intro τ hτ hfar
    rcases lt_abs.1 hfar with h' | h'
    · rw [show wrap τ = τ - 1 by simp [wrap, show ¬τ ≤ 1 by linarith],
        hc.right τ ⟨by linarith, hτ.2⟩]
      rfl
    · rw [show wrap τ = τ by simp [wrap, show τ ≤ 1 by linarith],
        hc.left τ ⟨hτ.1, by linarith⟩]
      rfl
  have hB0 : ∀ τ ∈ Ioo (1 - t₁) (1 + t₁), B (τ, 0) = (zg τ, cg τ) := by
    intro τ hτ
    by_cases hone : φ₃ τ = 1
    · simp [hB1 (τ, 0) hone]
    · simp only [B, hG τ hτ (by linarith [(h2zero τ hone).2]), zero_smul, add_zero, ← add_smul,
        sub_add_cancel, one_smul]
  have hzg : ∀ τ ∈ Ioo (1 - t₁) (1 + t₁), ContDiffAt ℝ ∞ (fun u => (zg u, cg u)) τ :=
    fun τ hτ => hc.contDiffOn.contDiffAt (isOpen_Ioo.mem_nhds hτ)
  have hBs : ∀ p : ℝ × ℝ, p.1 ∈ Ioo (1 - t₁) (1 + t₁) → |p.2| < 1 →
      b (wrap p.1, p.2) ∈ O → ContDiffAt ℝ ∞ B p := by
    intro p hp hy hpO
    have hgg : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => (zg q.1, cg q.1)) p :=
      (hzg _ hp).comp p contDiffAt_fst
    have hsecond : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => (zg q.1 + q.2 • V q.1, cg q.1)) p :=
      (hgg.fst.add (contDiffAt_snd.smul ((hV p.1).comp p contDiffAt_fst))).prodMk hgg.snd
    by_cases hne : p.1 = 1
    · refine hsecond.congr_of_eventuallyEq ?_
      have ho : IsOpen {q : ℝ × ℝ | |q.1 - 1| < a₂} :=
        isOpen_lt (by fun_prop) continuous_const
      filter_upwards [ho.mem_nhds (show |p.1 - 1| < a₂ by rw [hne]; simp; linarith)] with q hq
      exact hB1 q (h3one _ (le_of_lt hq))
    obtain ⟨k, hk, hkv, hk'⟩ := wrap_eventuallyEq hne
    have hw : wrap p.1 ∈ Ioo (0 : ℝ) 1 := by
      rw [hkv]
      rcases hk' with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ <;> constructor <;> linarith [hp.1, hp.2]
    obtain ⟨hn, hbs, -⟩ := band_at_interior hb hinj (p := (wrap p.1, p.2)) hw hy
    have hκb : ContDiffAt ℝ ∞ (κ ∘ b) (wrap p.1, p.2) :=
      contMDiffAt_iff_contDiffAt.1
        (((h.contMDiffOn_toCoord _ hpO).contMDiffAt (h.isOpen.mem_nhds hpO)).comp _ hbs)
    have hkb' : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => κ (b (wrap q.1, q.2))) p := by
      have : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => κ (b (q.1 - k, q.2))) p := by
        rw [hkv] at hκb
        exact ContDiffAt.comp (f := fun q : ℝ × ℝ => (q.1 - k, q.2)) p hκb
          ((contDiffAt_fst.sub contDiffAt_const).prodMk contDiffAt_snd)
      refine this.congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hk] with q hq
      rw [show wrap q.1 = q.1 - k from hq]
    exact ((contDiffAt_const.sub (φ₃.contDiff.contDiffAt.comp p contDiffAt_fst)).smul hkb').add
      ((φ₃.contDiff.contDiffAt.comp p contDiffAt_fst).smul hsecond)
  -- the width
  obtain ⟨σ, hσ, hσ1, hσO, hσB⟩ : ∃ σ > 0, σ < 1 ∧
      (∀ τ ∈ Icc (1 - a₄) (1 + a₄), ∀ y : ℝ, |y| ≤ σ → b (wrap τ, y) ∈ O) ∧
      ∀ τ ∈ Icc (1 - a₄) (1 + a₄), ∀ y : ℝ, |y| ≤ σ → 0 < (B (τ, y)).1.re ∧
        ‖(B (τ, y)).1‖ < R := by
    have hO' : ∀ K : Set ℝ, IsCompact K → K ⊆ Icc 0 1 → (∀ t ∈ K, b (t, 0) ∈ O) →
        ∀ᶠ y in 𝓝 (0 : ℝ), ∀ t ∈ K, y ∈ Icc (-1 : ℝ) 1 → b (t, y) ∈ O := by
      intro K hK hK1 hKO
      suffices ∀ᶠ y in 𝓝 (0 : ℝ), ∀ t ∈ K, t ∈ Icc (0 : ℝ) 1 → y ∈ Icc (-1 : ℝ) 1 → b (t, y) ∈ O
        from this.mono fun y hy t ht hy1 => hy t ht (hK1 ht) hy1
      refine hK.eventually_forall_of_forall_eventually fun t ht => ?_
      have hcw : b ⁻¹' O ∈ 𝓝[bandRect] (t, 0) :=
        (hb.continuousOn _ ⟨hK1 ht, by norm_num, by norm_num⟩).preimage_mem_nhdsWithin
          (h.isOpen.mem_nhds (hKO t ht))
      obtain ⟨U, hU, htU, hUs⟩ := mem_nhdsWithin.1 hcw
      have hint : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, t), (z.2, z.1) ∈ U :=
        continuous_swap.continuousAt.preimage_mem_nhds (x := (0, t)) (hU.mem_nhds htU)
      filter_upwards [hint] with z hz hz1 hz2
      exact hUs ⟨hz, hz1, hz2⟩
    have e1 := hO' (Icc 0 a₄) isCompact_Icc (Icc_subset_Icc_right (by linarith))
      fun t ht => (hgerm₀ t ⟨ht.1, by linarith [ht.2]⟩).1
    have e2 := hO' (Icc (1 - a₄) 1) isCompact_Icc (Icc_subset_Icc_left (by linarith))
      fun t ht => (hgerm₁ t ⟨by linarith [ht.1], ht.2⟩).1
    have e3 : ∀ᶠ y in 𝓝 (0 : ℝ), ∀ τ ∈ Icc (1 - a₄) (1 + a₄),
        0 < (B (τ, y)).1.re ∧ ‖(B (τ, y)).1‖ < R := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun τ hτ => ?_
      have hτ' : τ ∈ Ioo (1 - t₁) (1 + t₁) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have hO0 : b (wrap τ, 0) ∈ O := by
        rcases hwrap τ (Ioo_subset_Icc_self hτ') with h' | h'
        · exact (hgerm₀ _ h').1
        · exact (hgerm₁ _ h').1
      have hcB : ContinuousAt (fun z : ℝ × ℝ => B (z.2, z.1)) (0, τ) :=
        ContinuousAt.comp (g := B) (hBs (τ, 0) hτ' (by simp) hO0).continuousAt
          continuous_swap.continuousAt
      have hopen : IsOpen {w : ℂ × ℝ | 0 < w.1.re ∧ ‖w.1‖ < R} :=
        (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).inter
          (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const)
      exact hcB.preimage_mem_nhds (hopen.mem_nhds (by
        show 0 < (B (τ, 0)).1.re ∧ _
        rw [hB0 τ hτ']
        exact ⟨(hbox τ hτ').1, (hbox τ hτ').2.1⟩))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 ((e1.and e2).and e3)
    refine ⟨min (ε / 2) (1 / 2), by positivity, (min_le_right _ _).trans_lt (by norm_num),
      fun τ hτ y hy => ?_, fun τ hτ y hy => ?_⟩
    · have hy1 : y ∈ Icc (-1 : ℝ) 1 := abs_le.1 (hy.trans ((min_le_right _ _).trans (by norm_num)))
      have hy' : dist y 0 < ε := by
        rw [Real.dist_eq, sub_zero]
        exact (hy.trans (min_le_left _ _)).trans_lt (by linarith)
      by_cases hle : τ ≤ 1
      · rw [show wrap τ = τ by simp [wrap, hle]]
        exact (hball hy').1.2 τ ⟨hτ.1, hle⟩ hy1
      · rw [show wrap τ = τ - 1 by simp [wrap, hle]]
        exact (hball hy').1.1 (τ - 1) ⟨by linarith, by linarith [hτ.2]⟩ hy1
    · refine (hball ?_).2 τ hτ
      rw [Real.dist_eq, sub_zero]
      exact (hy.trans (min_le_left _ _)).trans_lt (by linarith)
  let cut : ContDiffBump (0 : ℝ) := ⟨σ / 2, σ, by linarith, by linarith⟩
  let q : ℝ → ℝ := fun x => cut x * x
  have hqs : ContDiff ℝ ∞ q := cut.contDiff.mul contDiff_id
  have hqσ : ∀ x, |q x| ≤ σ := fun x => by
    rw [abs_mul, abs_of_nonneg cut.nonneg]
    by_cases hx : σ ≤ |x|
    · rw [cut.zero_of_le_dist (by simpa [Real.dist_eq] using hx), zero_mul]
      exact hσ.le
    · exact (mul_le_of_le_one_left (abs_nonneg _) cut.le_one).trans (not_le.1 hx).le
  have hqid : ∀ x, |x| ≤ σ / 2 → q x = x := fun x hx => by
    simp only [q, cut.one_of_mem_closedBall
      (Metric.mem_closedBall.2 (by simpa [Real.dist_eq] using hx)), one_mul]
  have hq0 : q 0 = 0 := hqid 0 (by simp; linarith)
  -- the band on a strip
  let f : ℝ × ℝ → S × ℝ := fun p =>
    if |p.1 - 1| < a₄ then χ (B (p.1, q p.2)) else b (wrap p.1, q p.2)
  have hmem4 : ∀ {τ : ℝ}, |τ - 1| < a₄ → τ ∈ Icc (1 - a₄) (1 + a₄) ∧
      τ ∈ Ioo (1 - t₁) (1 + t₁) := fun hτ => by
    rw [abs_lt] at hτ
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hout : ∀ p : ℝ × ℝ, a₃ < |p.1 - 1| → f p = b (wrap p.1, q p.2) := by
    intro p hp
    show (if _ then _ else _) = _
    split_ifs with h4
    · have hz : φ₃ p.1 = 0 := φ₃.zero_of_le_dist (le_of_lt ((hdist p.1).symm ▸ hp))
      rw [show B (p.1, q p.2) = κ (b (wrap p.1, q p.2)) by simp [B, hz]]
      exact (h.toCoord_mem _ (hσO _ (hmem4 h4).1 _ (hqσ _))).2
    · rfl
  have hq2 : ∀ x, |q x| < 1 := fun x => (hqσ x).trans_lt hσ1
  have hchart : ∀ p : ℝ × ℝ, |p.1 - 1| < a₄ →
      ContDiffAt ℝ ∞ (fun r : ℝ × ℝ => B (r.1, q r.2)) p ∧
      f =ᶠ[𝓝 p] (fun r => χ (B (r.1, q r.2))) ∧
      arcBox R ∈ 𝓝 (B (p.1, q p.2)) := by
    intro p hp
    obtain ⟨h4, h1⟩ := hmem4 hp
    refine ⟨ContDiffAt.comp (g := B) (f := fun r : ℝ × ℝ => (r.1, q r.2)) p
      (hBs (p.1, q p.2) h1 (hq2 _) (hσO _ h4 _ (hqσ _)))
      (contDiffAt_fst.prodMk (hqs.contDiffAt.comp p contDiffAt_snd)), ?_, ?_⟩
    · have ho : IsOpen {r : ℝ × ℝ | |r.1 - 1| < a₄} := isOpen_lt (by fun_prop) continuous_const
      exact eventually_of_mem (ho.mem_nhds hp) fun r hr => if_pos hr
    · have hopen : IsOpen {w : ℂ × ℝ | 0 < w.1.re ∧ ‖w.1‖ < R} :=
        (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).inter
          (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const)
      exact mem_of_superset (hopen.mem_nhds (hσB _ h4 _ (hqσ _))) fun w hw => ⟨hw.1.le, hw.2⟩
  have hplain : ∀ p : ℝ × ℝ, p.1 ∈ Ioo (1 / 4 : ℝ) (7 / 4) → a₃ < |p.1 - 1| → ∃ k : ℝ,
      f =ᶠ[𝓝 p] b ∘ (fun r => (r.1 - k, q r.2)) ∧ (p.1 - k ∈ Ioo (0 : ℝ) 1) ∧
      wrap p.1 = p.1 - k := by
    intro p hp hfar
    obtain ⟨k, hk, hkv, hk'⟩ :=
      wrap_eventuallyEq (τ := p.1) (fun he => by rw [he] at hfar; simp at hfar; linarith)
    refine ⟨k, ?_, ?_, hkv⟩
    · have ho : IsOpen {r : ℝ × ℝ | a₃ < |r.1 - 1|} := isOpen_lt continuous_const (by fun_prop)
      filter_upwards [ho.mem_nhds hfar, continuous_fst.continuousAt.preimage_mem_nhds hk]
        with r hr hr'
      rw [hout r hr, show wrap r.1 = r.1 - k from hr']
      rfl
    · rcases hk' with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ <;> constructor <;> linarith [hp.1, hp.2]
  have hfs : ∀ p : ℝ × ℝ, p.1 ∈ Ioo (1 / 4 : ℝ) (7 / 4) →
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ f p := by
    intro p hp
    by_cases h4 : |p.1 - 1| < a₄
    · obtain ⟨hcd, he, hn⟩ := hchart p h4
      exact (ContMDiffAt.comp p (h.contMDiffOn_ofCoord.contMDiffAt hn)
        (contMDiffAt_iff_contDiffAt.2 hcd)).congr_of_eventuallyEq he
    · obtain ⟨k, he, hk, -⟩ := hplain p hp (h34.trans_le (not_lt.1 h4))
      exact (ContMDiffAt.comp p (band_at_interior hb hinj (p := (p.1 - k, q p.2)) hk (hq2 _)).2.1
        ((contDiff_fst.sub contDiff_const).prodMk (hqs.comp contDiff_snd)).contMDiff.contMDiffAt
        ).congr_of_eventuallyEq he
  have hfper : ∀ τ ∈ Ioo (1 / 4 : ℝ) (3 / 4), ∀ x, f (τ + 1, x) = f (τ, x) := by
    intro τ hτ x
    rw [hout (τ + 1, x) (by simp; rw [abs_of_pos (by linarith [hτ.1])]; linarith [hτ.1]),
      hout (τ, x) (by simp; rw [abs_of_neg (by linarith [hτ.2])]; linarith [hτ.2])]
    simp [wrap, show τ ≤ 1 by linarith [hτ.2], show ¬τ ≤ 0 by linarith [hτ.1]]
  -- the differential along the core
  have hq' : HasDerivAt q 1 0 :=
    (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq
      (eventually_of_mem (Metric.closedBall_mem_nhds (0 : ℝ) (by linarith : (0 : ℝ) < σ / 2))
        fun x hx => hqid x (by simpa [Real.dist_eq] using hx))
  have hBinj : ∀ τ, |τ - 1| < a₄ → Injective (fderiv ℝ B (τ, 0)) := by
    intro τ hτ
    obtain ⟨h4, h1⟩ := hmem4 hτ
    have hD := ((hBs (τ, 0) h1 (by simp) (hσO τ h4 0 (by simp; linarith))).differentiableAt
      (by simp)).hasFDerivAt
    obtain ⟨D, hD', hDeq⟩ : ∃ D, HasFDerivAt B D (τ, 0) ∧ fderiv ℝ B (τ, 0) = D := ⟨_, hD, rfl⟩
    have hd1 : D (1, 0) = deriv (fun u => (zg u, cg u)) τ := by
      refine ((hD'.comp_hasDerivAt τ ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ (0 : ℝ)))
        ).congr_of_eventuallyEq ?_).deriv.symm
      exact eventually_of_mem (isOpen_Ioo.mem_nhds h1) fun u hu => (hB0 u hu).symm
    have hc2 : 0 < (D (1, 0)).2 := by
      have hdd := ((hzg τ h1).differentiableAt (by simp)).hasDerivAt
      have := (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt τ hdd
      rw [hd1, show (deriv (fun u => (zg u, cg u)) τ).2 = deriv cg τ from this.deriv.symm]
      exact hc.deriv_pos τ h1
    have hline : HasDerivAt (fun y : ℝ => B (τ, y)) (D (0, 1)) 0 :=
      hD'.comp_hasDerivAt 0 ((hasDerivAt_const (0 : ℝ) τ).prodMk (hasDerivAt_id _))
    suffices key : ∀ a c : ℝ, a • D (1, 0) + c • D (0, 1) = 0 → a = 0 ∧ c = 0 by
      rw [hDeq, injective_iff_map_eq_zero]
      rintro ⟨a, c⟩ hv
      have e : ((a, c) : ℝ × ℝ) = a • (1, 0) + c • (0, 1) := by simp
      rw [e, map_add, map_smul, map_smul] at hv
      obtain ⟨rfl, rfl⟩ := key a c hv
      rfl
    intro a c hac
    by_cases hone : φ₃ τ = 1
    · have hline' : HasDerivAt (fun y : ℝ => B (τ, y)) (V τ, 0) 0 := by
        refine ((((hasDerivAt_id (0 : ℝ)).smul_const (V τ)).const_add (zg τ)).prodMk
          (hasDerivAt_const (0 : ℝ) (cg τ))).congr_of_eventuallyEq
          (Eventually.of_forall fun y => hB1 (τ, y) hone) |>.congr_deriv ?_
        simp
      rw [hline.unique hline'] at hac
      have h2 := congrArg Prod.snd hac
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero,
        Prod.snd_zero] at h2
      have ha : a = 0 := (mul_eq_zero.1 h2).resolve_right hc2.ne'
      have h1' := congrArg Prod.fst hac
      simp only [ha, zero_smul, zero_add, Prod.smul_fst, Prod.fst_zero, smul_eq_zero] at h1'
      exact ⟨ha, h1'.resolve_right (Complex.exp_ne_zero _)⟩
    obtain ⟨hφ2, hfar⟩ := h2zero τ hone
    have hfar' : tb < |τ - 1| := by linarith
    obtain ⟨k, hk, hkv, hk'⟩ :=
      wrap_eventuallyEq (τ := τ) (fun he => by rw [he] at hfar'; simp at hfar'; linarith)
    set t := wrap τ with ht
    obtain ⟨P, hP, hVP, hpos, hder⟩ : ∃ P : ℂ, 0 < (acrossCore κ b t * (starRingEnd ℂ) P).re ∧
        V τ = P ∧ 0 < (bandCoordDeriv κ b t (1, 0)).2 ∧
        HasFDerivWithinAt (κ ∘ b) (bandCoordDeriv κ b t) bandRect (t, 0) := by
      rcases hk' with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
      · obtain ⟨-, hh1, hh2, hh3⟩ := hgerm₁ t ⟨by rw [hkv]; linarith [h1.1], by rw [hkv]; linarith⟩
        refine ⟨P₁, hh2, ?_, hh1, hh3⟩
        simp only [V, hφ2, sub_zero, Complex.ofReal_one, one_mul, if_pos h'.le]
        exact Complex.exp_log fun h0 => by simp [h0] at hh2
      · obtain ⟨-, hh1, hh2, hh3⟩ := hgerm₀ t ⟨by rw [hkv]; linarith, by rw [hkv]; linarith [h1.2]⟩
        refine ⟨P₀, hh2, ?_, hh1, hh3⟩
        simp only [V, hφ2, sub_zero, Complex.ofReal_one, one_mul, if_neg (not_le.2 h')]
        exact Complex.exp_log fun h0 => by simp [h0] at hh2
    have ht01 : t ∈ Ioo (0 : ℝ) 1 := by
      rw [hkv]
      rcases hk' with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ <;> constructor <;> linarith [h1.1, h1.2]
    have hderAt := hder.hasFDerivAt (band_at_interior hb hinj (p := (t, 0)) ht01 (by simp)).1
    -- the two partial derivatives
    have hd1' : D (1, 0) = bandCoordDeriv κ b t (1, 0) := by
      have hcomp : HasDerivAt (fun u : ℝ => κ (b (u - k, 0))) (bandCoordDeriv κ b t (1, 0)) τ := by
        rw [hkv] at hderAt ⊢
        exact hderAt.comp_hasDerivAt (f := fun u : ℝ => (u - k, (0 : ℝ))) τ
          (((hasDerivAt_id τ).sub_const k).prodMk (hasDerivAt_const τ (0 : ℝ)))
      rw [hd1]
      refine (hcomp.congr_of_eventuallyEq ?_).deriv
      have ho : IsOpen {u : ℝ | tb < |u - 1|} := isOpen_lt continuous_const (by fun_prop)
      filter_upwards [isOpen_Ioo.mem_nhds h1, ho.mem_nhds hfar', hk] with u hu hu' hu''
      rw [← show wrap u = u - k from hu'']
      exact (hG u hu hu').symm
    have hd2' : D (0, 1) = (1 - φ₃ τ) • bandCoordDeriv κ b t (0, 1) + φ₃ τ • (P, 0) := by
      refine hline.unique ?_
      refine HasDerivAt.add ?_ ?_
      · exact (hderAt.comp_hasDerivAt (f := fun y : ℝ => (t, y)) 0
          ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id _))).const_smul (1 - φ₃ τ)
      · refine (((((hasDerivAt_id (0 : ℝ)).smul_const (V τ)).const_add (zg τ)).prodMk
          (hasDerivAt_const (0 : ℝ) (cg τ))).congr_deriv ?_).const_smul (φ₃ τ)
        simp [hVP]
    rw [hd1', hd2'] at hac
    set d := bandCoordDeriv κ b t
    set μ := φ₃ τ
    have h2 := congrArg Prod.snd hac
    have h1' := congrArg Prod.fst hac
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero,
      Prod.snd_zero] at h2
    simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_zero] at h1'
    have ha : a = -(c * (1 - μ) * ((d (0, 1)).2 / (d (1, 0)).2)) := by
      field_simp
      linarith
    have hkey : c • ((1 - μ) • acrossCore κ b t + μ • P) = 0 := by
      rw [← h1', ha]
      simp only [acrossCore, smul_sub, smul_add, smul_smul, neg_smul]
      module
    rcases smul_eq_zero.1 hkey with hc0 | hc0
    · exact ⟨by rw [ha, hc0]; ring, hc0⟩
    · exfalso
      have := congrArg (fun w : ℂ => (w * (starRingEnd ℂ) P).re) hc0
      simp only [add_mul, Complex.add_re, smul_mul_assoc, Complex.smul_re, smul_eq_mul, zero_mul,
        Complex.zero_re, Complex.mul_conj, Complex.ofReal_re] at this
      have hμ0 : 0 ≤ μ := φ₃.nonneg
      have hμ1 : μ ≤ 1 := φ₃.le_one
      rcases hμ1.eq_or_lt with h' | h'
      · exact hone h'
      · nlinarith [mul_nonneg hμ0 (Complex.normSq_nonneg P), mul_pos (sub_pos.2 h') hP]
  have hfinj : ∀ τ ∈ Ico (1 / 2 : ℝ) (3 / 2),
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) f (τ, 0)) := by
    intro τ hτ
    have hτ' : τ ∈ Ioo (1 / 4 : ℝ) (7 / 4) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    by_cases h4 : |τ - 1| < a₄
    · obtain ⟨hcd, he, hn⟩ := hchart (τ, 0) h4
      have hκ : κ ∘ f =ᶠ[𝓝 ((τ, 0) : ℝ × ℝ)] fun r => B (r.1, q r.2) := by
        filter_upwards [he, hcd.continuousAt.preimage_mem_nhds hn] with r hr hr'
        rw [comp, hr]
        exact (h.ofCoord_mem _ hr').2
      have hfO : f (τ, 0) ∈ O := by
        rw [he.self_of_nhds]
        exact (h.ofCoord_mem _ (mem_of_mem_nhds hn)).1
      have hκd : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) κ (f (τ, 0)) :=
        ((h.contMDiffOn_toCoord _ hfO).contMDiffAt (h.isOpen.mem_nhds hfO)).mdifferentiableAt
          (by simp)
      have hcomp := mfderiv_comp (τ, (0 : ℝ)) hκd ((hfs _ hτ').mdifferentiableAt (by simp))
      have hder : HasFDerivAt (fun r : ℝ × ℝ => B (r.1, q r.2)) (fderiv ℝ B (τ, 0)) (τ, 0) := by
        have hB' := ((hBs (τ, q 0) (hmem4 h4).2 (hq2 _)
          (hσO _ (hmem4 h4).1 _ (hqσ _))).differentiableAt (by simp)).hasFDerivAt
        rw [hq0] at hB'
        have hid : HasFDerivAt (fun r : ℝ × ℝ => (r.1, q r.2))
            (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (τ, 0) := by
          refine (hasFDerivAt_id ((τ, 0) : ℝ × ℝ)).congr_of_eventuallyEq ?_
          have ho : IsOpen {r : ℝ × ℝ | |r.2| < σ / 2} := isOpen_lt (by fun_prop) continuous_const
          filter_upwards [ho.mem_nhds (show |(0 : ℝ)| < σ / 2 by simp; linarith)] with r hr
          simp [hqid r.2 (le_of_lt hr)]
        have := HasFDerivAt.comp (g := B) (f := fun r : ℝ × ℝ => (r.1, q r.2))
          ((τ, 0) : ℝ × ℝ) (by simpa [hq0] using hB') hid
        rwa [ContinuousLinearMap.comp_id] at this
      refine Injective.of_comp
        (f := mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) κ (f (τ, 0))) ?_
      rw [← ContinuousLinearMap.coe_comp, ← hcomp, mfderiv_eq_fderiv, hκ.fderiv_eq, hder.fderiv]
      exact hBinj τ h4
    · obtain ⟨k, he, hk, -⟩ := hplain (τ, 0) hτ' (h34.trans_le (not_lt.1 h4))
      have hT : HasFDerivAt (fun r : ℝ × ℝ => (r.1 - k, q r.2))
          (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (τ, 0) := by
        have h1 : HasFDerivAt (fun r : ℝ × ℝ => r.1 - k) (ContinuousLinearMap.fst ℝ ℝ ℝ) (τ, 0) :=
          (hasFDerivAt_fst).sub_const k
        have h2 : HasFDerivAt (fun r : ℝ × ℝ => q r.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (τ, 0) := by
          have e := hq'.hasFDerivAt.comp ((τ, 0) : ℝ × ℝ)
            (hasFDerivAt_snd (𝕜 := ℝ) (p := ((τ, 0) : ℝ × ℝ)))
          have e' : (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)).comp
              (ContinuousLinearMap.snd ℝ ℝ ℝ) = ContinuousLinearMap.snd ℝ ℝ ℝ :=
            ContinuousLinearMap.ext fun v => by simp
          rwa [e'] at e
        simpa using h1.prodMk h2
      obtain ⟨-, hbs, hbi⟩ := band_at_interior hb hinj (p := (τ - k, q 0)) hk (hq2 _)
      rw [he.mfderiv_eq, mfderiv_comp (τ, (0 : ℝ)) (hbs.mdifferentiableAt (by simp))
        hT.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hT.fderiv]
      exact hbi.comp injective_id
  obtain ⟨β, hβ, hβper, hβinj, hβf⟩ := exists_periodic_extension hfs hfper hfinj
  refine ⟨β, σ / 2, by linarith, hβ, hβper, hβinj, fun t ht => ?_, fun τ hτ x hx => ?_⟩
  · -- the middle
    obtain ⟨u, hu, hut, hwu⟩ : ∃ u, u ∈ Ioo (1 / 4 : ℝ) (7 / 4) ∧ β (u, 0) = β (t, 0) ∧
        wrap u = t := by
      rcases le_or_gt t (1 / 2) with h' | h'
      · exact ⟨t + 1, ⟨by linarith [ht.1], by linarith⟩, hβper t 0,
          by simp [wrap, show ¬t ≤ 0 by linarith [ht.1]]⟩
      · exact ⟨t, ⟨by linarith, by linarith [ht.2]⟩, rfl,
          by simp [wrap, show t ≤ 1 by linarith [ht.2]]⟩
    rw [← hut, hβf (u, 0) hu]
    by_cases h4 : |u - 1| < a₄
    · rw [show f (u, 0) = χ (B (u, q 0)) from if_pos h4, hq0, hB0 u (hmem4 h4).2]
      have htu : tb ≤ |u - 1| := by
        by_cases hle : u ≤ 1
        · simp only [wrap, if_pos hle] at hwu
          rw [abs_of_nonpos (by linarith)]
          linarith [ht.2]
        · simp only [wrap, if_neg hle] at hwu
          rw [abs_of_pos (by linarith)]
          linarith [ht.1]
      rcases le_or_gt u 1 with hle | hgt
      · have hu' : u = t := by simpa [wrap, hle] using hwu
        rw [abs_of_nonpos (by linarith)] at htu
        rw [hc.left u ⟨(hmem4 h4).2.1, by linarith⟩, coreCoord, hu']
        exact (h.toCoord_mem _ (hgerm₁ t ⟨by linarith [(hmem4 h4).2.1], by linarith⟩).1).2
      · have hu' : u - 1 = t := by simpa [wrap, not_le.2 hgt] using hwu
        rw [abs_of_pos (by linarith)] at htu
        rw [hc.right u ⟨by linarith, (hmem4 h4).2.2⟩, coreCoord, hu']
        exact (h.toCoord_mem _ (hgerm₀ t ⟨by linarith, by linarith [(hmem4 h4).2.2]⟩).1).2
    · rw [show f (u, 0) = b (wrap u, q 0) from if_neg h4, hq0, hwu]
  · have hτ1 : |τ - 1| ≤ tA := abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    rw [hβf (τ, x) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩,
      show f (τ, x) = χ (B (τ, q x)) from if_pos (hτ1.trans_lt (by linarith)),
      hB1 (τ, q x) (h3one τ (hτ1.trans (by linarith))), hV1 τ (hτ1.trans (by linarith)),
      hqid x hx]
    simp [Complex.real_smul]

/-- **The tube of the knot of an arc.** -/
theorem exists_arcTube [T2Space S] (h : IsArcChart x₀ h₀ h₁ R O κ χ)
    (o : Manifold.Orientation (𝓡∂ 2) S)
    (hb : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ b bandRect)
    (hinj : ∀ p ∈ bandRect,
      Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) b bandRect p))
    (hbinj : InjOn b bandRect)
    (hbd : ∀ p ∈ bandRect, b p ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔ p.1 = 0 ∨ p.1 = 1)
    (htb : 0 < tb) (htbA : tb < tA) (htA : tA < t₁) (ht₁ : t₁ ≤ 1 / 4)
    (hgerm₀ : ∀ t ∈ Icc 0 t₁, b (t, 0) ∈ O ∧ 0 < (bandCoordDeriv κ b t (1, 0)).2 ∧
      0 < (acrossCore κ b t * (starRingEnd ℂ) P₀).re ∧
      HasFDerivWithinAt (κ ∘ b) (bandCoordDeriv κ b t) bandRect (t, 0))
    (hgerm₁ : ∀ t ∈ Icc (1 - t₁) 1, b (t, 0) ∈ O ∧ 0 < (bandCoordDeriv κ b t (1, 0)).2 ∧
      0 < (acrossCore κ b t * (starRingEnd ℂ) P₁).re ∧
      HasFDerivWithinAt (κ ∘ b) (bandCoordDeriv κ b t) bandRect (t, 0))
    (hgraph : ∀ t, t ∈ Icc 0 t₁ ∪ Icc (1 - t₁) 1 →
      ℓ (coreCoord κ b t).2 = (coreCoord κ b t).1)
    (hc : IsArcClosing (coreCoord κ b) t₁ tb tA η ℓ ℓg zg cg τg) (hηR : η < R)
    (hsep : ∀ τ ∈ Icc (1 - tb) (1 + tb),
      χ (zg τ, cg τ) ∉ (fun t => b (t, 0)) '' Icc t₁ (1 - t₁))
    {V : Set (S × ℝ)} (hV : IsOpen V) (hbV : ∀ t ∈ Icc tb (1 - tb), b (t, 0) ∈ V)
    (hcV : ∀ τ ∈ Icc (1 - tb) (1 + tb), χ (zg τ, cg τ) ∈ V) :
    ∃ (Ψ : ℝ × ℂ → S × ℝ) (ε : ℝ), 0 < ε ∧ (∀ t w, Ψ (t + 1, w) = Ψ (t, w)) ∧
      (∀ p : ℝ × ℂ, ‖p.2‖ < 1 →
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ Ψ p) ∧
      (∀ (t t' : ℝ) (w w' : ℂ), ‖w‖ < 1 → ‖w'‖ < 1 → Ψ (t, w) = Ψ (t', w') →
        w = w' ∧ ∃ k : ℤ, t = t' + k) ∧
      (∀ p : ℝ × ℂ, ‖p.2‖ < 1 →
        ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).IsInteriorPoint (Ψ p) ∧ Ψ p ∈ V) ∧
      (∀ t ∈ Icc tb (1 - tb), Ψ (t, 0) = b (t, 0)) ∧
      (∀ τ ∈ Icc (1 - tA) (1 + tA), ∀ x : ℝ, |x| < 1 →
        Ψ (τ, (x : ℂ)) = χ (zg τ + (ε * x : ℝ), cg τ)) ∧
      ∀ (t : ℝ) (ζ : ℂ), ‖ζ‖ < 1 →
        Ψ (t, ζ) ∈ (fun u => b (u, 0)) '' (Ico 0 tb ∪ Ioc (1 - tb) 1) →
        (∃ k : ℤ, t + k ∈ Icc (1 - tb) (1 + tb)) ∧ ζ.im = 0 ∧ ζ.re < 0 := by
  classical
  have hbox := h.closing_mem (fun t ht => (hgerm₀ t ht).1) (fun t ht => (hgerm₁ t ht).1) hc hηR htb
  obtain ⟨β, σ, hσ, hβ, hβper, hβinj, hβb, hβχ⟩ :=
    h.exists_arcBand hb hinj htb htbA htA ht₁ hgerm₀ hgerm₁ hc hηR
  have hmemA : ∀ {τ}, τ ∈ Icc (1 - tb) (1 + tb) → τ ∈ Icc (1 - tA) (1 + tA) ∧
      τ ∈ Ioo (1 - t₁) (1 + t₁) := fun hτ =>
    ⟨⟨by linarith [hτ.1], by linarith [hτ.2]⟩, ⟨by linarith [hτ.1], by linarith [hτ.2]⟩⟩
  have hclose : ∀ τ ∈ Icc (1 - tb) (1 + tb), β (τ, 0) = χ (zg τ, cg τ) := fun τ hτ => by
    simpa using hβχ τ (hmemA hτ).1 0 (by simpa using hσ.le)
  have hshift : ∀ (k : ℤ) (τ x : ℝ), β (τ + k, x) = β (τ, x) := fun k τ x => by
    simpa using ((show Periodic (fun u => β (u, x)) 1 from fun u => hβper u x).int_mul k) τ
  -- the parameters of the knot, and where its points are
  have hcls : ∀ s : ℝ, ∃ (k : ℤ) (u : ℝ), s = u + k ∧
      (u ∈ Icc (1 - tb) (1 + tb) ∧ β (s, 0) = χ (zg u, cg u) ∨
        u ∈ Ioo tb (1 - tb) ∧ β (s, 0) = b (u, 0)) := by
    intro s
    have h0 := Int.fract_nonneg (s - tb)
    have h1 := Int.fract_lt_one (s - tb)
    have he : s = tb + Int.fract (s - tb) + ⌊s - tb⌋ := by
      rw [Int.fract]
      ring
    by_cases hmid : Int.fract (s - tb) ∈ Ioo 0 (1 - 2 * tb)
    · refine ⟨⌊s - tb⌋, tb + Int.fract (s - tb), he,
        Or.inr ⟨⟨by linarith [hmid.1], by linarith [hmid.2]⟩, ?_⟩⟩
      conv_lhs => rw [he]
      rw [hshift]
      exact hβb _ ⟨by linarith [hmid.1], by linarith [hmid.2]⟩
    · rcases eq_or_lt_of_le h0 with hz | hz
      · refine ⟨⌊s - tb⌋ - 1, 1 + tb, by push_cast; linarith,
          Or.inl ⟨⟨by linarith, le_rfl⟩, ?_⟩⟩
        rw [← hclose _ ⟨by linarith, le_rfl⟩,
          show s = 1 + tb + ((⌊s - tb⌋ - 1 : ℤ) : ℝ) by push_cast; linarith, hshift]
      · have hge : 1 - 2 * tb ≤ Int.fract (s - tb) := not_lt.1 fun h' => hmid ⟨hz, h'⟩
        refine ⟨⌊s - tb⌋, tb + Int.fract (s - tb), he,
          Or.inl ⟨⟨by linarith, by linarith⟩, ?_⟩⟩
        rw [← hclose _ ⟨by linarith, by linarith⟩]
        conv_lhs => rw [he]
        rw [hshift]
  have hmono : StrictMonoOn cg (Ioo (1 - t₁) (1 + t₁)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) hc.contDiffOn.continuousOn.snd fun τ hτ => ?_
    rw [interior_Ioo] at hτ
    exact hc.deriv_pos τ hτ
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, ((t, 0) : ℝ × ℝ) ∈ bandRect :=
    fun t ht => ⟨ht, by norm_num, by norm_num⟩
  have hbeq : ∀ {t t' : ℝ}, t ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (0 : ℝ) 1 → b (t, 0) = b (t', 0) →
      t = t' := fun ht ht' he => congrArg Prod.fst (hbinj (hin _ ht) (hin _ ht') he)
  have hκc : ∀ u ∈ Icc (1 - tb) (1 + tb), κ (χ (zg u, cg u)) = (zg u, cg u) := fun u hu =>
    (h.ofCoord_mem _ (hbox u (hmemA hu).2).2.2).2
  have hCB : ∀ u ∈ Icc (1 - tb) (1 + tb), ∀ w ∈ Ioo tb (1 - tb),
      χ (zg u, cg u) ≠ b (w, 0) := by
    intro u hu w hw he
    by_cases hwm : w ∈ Icc t₁ (1 - t₁)
    · exact hsep u hu ⟨w, hwm, he.symm⟩
    have hG : coreCoord κ b w = (zg u, cg u) := by rw [coreCoord, ← he, hκc u hu]
    rw [mem_Icc, not_and_or, not_le, not_le] at hwm
    rcases hwm with hwl | hwr
    · have hr := hc.right (w + 1) ⟨by linarith [hw.1], by linarith⟩
      rw [add_sub_cancel_right, hG] at hr
      have := hmono.injOn ⟨by linarith [hw.1], by linarith⟩ (hmemA hu).2 (congrArg Prod.snd hr)
      linarith [hu.2, hw.1]
    · have hl := hc.left w ⟨hwr, hw.2.le⟩
      rw [hG] at hl
      have := hmono.injOn ⟨hwr, by linarith [hw.2]⟩ (hmemA hu).2 (congrArg Prod.snd hl)
      linarith [hu.1, hw.2]
  have hcore : ∀ s s', β (s, 0) = β (s', 0) → ∃ k : ℤ, s' = s + k := by
    intro s s' he
    obtain ⟨k, u, rfl, hu⟩ := hcls s
    obtain ⟨k', u', rfl, hu'⟩ := hcls s'
    suffices u = u' from ⟨k' - k, by push_cast; linarith⟩
    rcases hu with ⟨hu, e⟩ | ⟨hu, e⟩ <;> rcases hu' with ⟨hu', e'⟩ | ⟨hu', e'⟩
    · rw [e, e'] at he
      have := congrArg κ he
      rw [hκc u hu, hκc u' hu'] at this
      exact hmono.injOn (hmemA hu).2 (hmemA hu').2 (congrArg Prod.snd this)
    · exact absurd (e.symm.trans (he.trans e')) (hCB u hu u' hu')
    · exact absurd (e'.symm.trans (he.symm.trans e)) (hCB u' hu' u hu)
    · exact hbeq ⟨by linarith [hu.1], by linarith [hu.2]⟩ ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
        (e.symm.trans (he.trans e'))
  have hbint : ∀ s, ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).IsInteriorPoint (β (s, 0)) ∧ β (s, 0) ∈ V := by
    intro s
    obtain ⟨k, u, -, ⟨hu, e⟩ | ⟨hu, e⟩⟩ := hcls s <;> rw [e]
    · refine ⟨?_, hcV u hu⟩
      refine (ModelWithCorners.isInteriorPoint_or_isBoundaryPoint _).resolve_right fun hbp => ?_
      have := (h.boundary_iff _ (hbox u (hmemA hu).2).2.2).1 hbp
      linarith [(hbox u (hmemA hu).2).1]
    · refine ⟨?_, hbV u ⟨hu.1.le, hu.2.le⟩⟩
      refine (ModelWithCorners.isInteriorPoint_or_isBoundaryPoint _).resolve_right fun hbp => ?_
      rcases (hbd _ (hin u ⟨by linarith [hu.1], by linarith [hu.2]⟩)).1 hbp with h' | h'
      · linarith [hu.1, show u = 0 from h']
      · linarith [hu.2, show u = 1 from h']
  -- the extension of the band
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by simp
  obtain ⟨Ψ₀, hΨ₀, hΨ₀per, hΨ₀b, hpres⟩ := CoreTube.exists_preservesAt_axis (thickenedOrientation o)
    hE hβ hβper hβinj fun s => (hbint s).1
  have hax : ∀ s : ℝ, Ψ₀ !₂[s, 0, 0] = β (s, 0) := fun s => by
    rw [hΨ₀b _ (by simp)]
    simp
  obtain ⟨r, hr, hbox₁, hboxinj⟩ := CoreTube.exists_pos_forall_preservesAt_box hΨ₀ hΨ₀per hax hpres
    hcore hV fun s => (hbint s).2
  have hplane : ∀ a x : ℝ, Ψ₀ !₂[a, x, 0] = β (a, x) := fun a x => by
    rw [hΨ₀b _ (by simp)]
    simp
  -- where the ends enter the tube
  have hrσ : 0 < min r σ := lt_min hr hσ
  have hdist : ∀ τ₀ ∈ Ioo (1 - t₁) (1 + t₁), ∀ g : ℝ → ℂ, ContinuousAt g τ₀ → g τ₀ = zg τ₀ →
      ∃ δ > 0, ∀ τ, |τ - τ₀| ≤ δ → |(zg τ).re - (g τ).re| < min r σ := by
    intro τ₀ hτ₀ g hg hg0
    have hz : ContinuousAt zg τ₀ :=
      (hc.contDiffOn.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hτ₀)).fst
    have hd : ContinuousAt (fun τ => |(zg τ).re - (g τ).re|) τ₀ :=
      ((Complex.continuous_re.continuousAt.comp hz).sub
        (Complex.continuous_re.continuousAt.comp hg)).abs
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
      (hd.preimage_mem_nhds (isOpen_Iio.mem_nhds (show |(zg τ₀).re - (g τ₀).re| < min r σ by
        rwa [hg0, sub_self, abs_zero])))
    exact ⟨δ / 2, by linarith, fun τ hτ => hball (by rw [Real.dist_eq]; linarith)⟩
  have hGc : ∀ t ∈ Ioo (0 : ℝ) 1, b (t, 0) ∈ O → ContinuousAt (coreCoord κ b) t := fun t ht hO =>
    ContinuousAt.comp (g := κ) (f := fun u : ℝ => b (u, 0))
      (h.contMDiffOn_toCoord.continuousOn.continuousAt (h.isOpen.mem_nhds hO))
      (ContinuousAt.comp (g := b) (f := fun u : ℝ => ((u, 0) : ℝ × ℝ))
        (band_at_interior hb hinj (p := (t, 0)) ht (by simp)).2.1.continuousAt (by fun_prop))
  obtain ⟨δ₁, hδ₁, hnear₁⟩ := hdist (1 - tb) ⟨by linarith, by linarith⟩
    (fun τ => (coreCoord κ b τ).1)
    (hGc _ ⟨by linarith, by linarith⟩ (hgerm₁ _ ⟨by linarith, by linarith⟩).1).fst
    (congrArg Prod.fst (hc.left (1 - tb) ⟨by linarith, le_rfl⟩)).symm
  obtain ⟨δ₀, hδ₀, hnear₀⟩ := hdist (1 + tb) ⟨by linarith, by linarith⟩
    (fun τ => (coreCoord κ b (τ - 1)).1)
    (ContinuousAt.comp (g := fun u => (coreCoord κ b u).1)
      (by
        rw [add_sub_cancel_left]
        exact (hGc _ ⟨htb, by linarith⟩ (hgerm₀ _ ⟨htb.le, by linarith⟩).1).fst) (by fun_prop))
    (congrArg Prod.fst (hc.right (1 + tb) ⟨le_rfl, by linarith⟩)).symm
  set δ := min (min δ₁ δ₀) (tb / 4)
  have hδ₁' : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₀' : δ ≤ δ₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₀) (by linarith)
  have hδb : δ ≤ tb / 4 := min_le_right _ _
  -- the rest of the ends stays away
  set L' := (fun u => b (u, 0)) '' (Icc 0 (tb - δ) ∪ Icc (1 - tb + δ) 1)
  have hL' : IsClosed L' := ((isCompact_Icc.union isCompact_Icc).image_of_continuousOn
    (hb.continuousOn.comp (by fun_prop) fun u hu => hin u (by
      rcases hu with hu | hu
      · exact ⟨hu.1, by linarith [hu.2]⟩
      · exact ⟨by linarith [hu.1], hu.2⟩))).isClosed
  have hL'core : ∀ s, β (s, 0) ∉ L' := by
    rintro s ⟨t, ht, he⟩
    have ht' : (t < tb ∨ 1 - tb < t) ∧ t ∈ Icc (0 : ℝ) 1 := by
      rcases ht with ht | ht
      · exact ⟨Or.inl (by linarith [ht.2]), ht.1, by linarith [ht.2]⟩
      · exact ⟨Or.inr (by linarith [ht.1]), by linarith [ht.1], ht.2⟩
    obtain ⟨k, u, -, ⟨hu, e⟩ | ⟨hu, e⟩⟩ := hcls s <;> simp only [e] at he
    · rcases eq_or_lt_of_le hu.1 with hu1 | hu1
      · subst hu1
        rw [hc.left (1 - tb) ⟨by linarith, le_rfl⟩, coreCoord,
          (h.toCoord_mem _ (hgerm₁ _ ⟨by linarith, by linarith⟩).1).2] at he
        have := hbeq ht'.2 ⟨by linarith, by linarith⟩ he
        rcases ht'.1 with h' | h' <;> linarith
      rcases eq_or_lt_of_le hu.2 with hu2 | hu2
      · subst hu2
        rw [hc.right (1 + tb) ⟨le_rfl, by linarith⟩, coreCoord, add_sub_cancel_left,
          (h.toCoord_mem _ (hgerm₀ _ ⟨htb.le, by linarith⟩).1).2] at he
        have := hbeq ht'.2 ⟨htb.le, by linarith⟩ he
        rcases ht'.1 with h' | h' <;> linarith
      have hG : coreCoord κ b t = (zg u, cg u) := by rw [coreCoord, he, hκc u hu]
      have hg := hgraph t (by
        rcases ht with ht | ht
        · exact Or.inl ⟨ht.1, by linarith [ht.2]⟩
        · exact Or.inr ⟨by linarith [ht.1], ht.2⟩)
      rw [hG] at hg
      have := hc.apart u ⟨hu1, hu2⟩
      rw [hg] at this
      exact lt_irrefl _ this
    · have := hbeq ht'.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩ he
      rcases ht'.1 with h' | h' <;> linarith [hu.1, hu.2]
  obtain ⟨ρ, hρ, hρL⟩ : ∃ ρ > 0, ∀ q : EuclideanSpace ℝ (Fin 3), |q 1| ≤ ρ → |q 2| ≤ ρ →
      Ψ₀ q ∉ L' := by
    have hev : ∀ᶠ a in 𝓝 ((0, 0) : ℝ × ℝ), ∀ τ ∈ Icc (0 : ℝ) 1, Ψ₀ !₂[τ, a.1, a.2] ∉ L' := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun τ _ => ?_
      have hcont : Continuous fun z : (ℝ × ℝ) × ℝ => Ψ₀ !₂[z.2, z.1.1, z.1.2] :=
        hΨ₀.continuous.comp (by fun_prop)
      exact hcont.continuousAt.preimage_mem_nhds (hL'.isOpen_compl.mem_nhds (by
        rw [mem_compl_iff, hax]
        exact hL'core τ))
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨ρ / 2, by linarith, fun q h1 h2 => ?_⟩
    rw [← CoreTube.apply_add_int_smul hΨ₀per (-⌊q 0⌋) q]
    have he : q + (-⌊q 0⌋) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) =
        !₂[Int.fract (q 0), q 1, q 2] := by
      ext j
      rw [CoreTube.add_zsmul_single_apply]
      fin_cases j <;> simp [Int.fract, sub_eq_add_neg]
    rw [he]
    refine hball (y := (q 1, q 2)) ?_ _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
    exact max_lt (by linarith) (by linarith)
  -- the scaling
  set ε := min (min r σ) ρ
  have hε : 0 < ε := lt_min hrσ hρ
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun j => EuclideanSpace.single j 1
  let L : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (e 0) +
      (ε • Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight (e 1) +
      (ε • Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight (e 2)
  have hL : ∀ p : ℝ × ℂ, L p = !₂[p.1, ε * p.2.re, ε * p.2.im] := fun p => by
    ext j
    fin_cases j <;> simp [L, e]
  have hLin : Injective L := by
    intro p p' he
    rw [hL, hL] at he
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) he
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) he
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) he
    simp at h0 h1 h2
    exact Prod.ext h0
      (Complex.ext (h1.resolve_right hε.ne') (h2.resolve_right hε.ne'))
  have hLbij : Bijective L := ⟨hLin,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) (by simp [Complex.finrank_real_complex])).1 hLin⟩
  have hsmallL : ∀ p : ℝ × ℂ, ‖p.2‖ < 1 → |L p 1| ≤ ε ∧ |L p 2| ≤ ε := by
    intro p hp
    rw [hL]
    constructor
    · simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, abs_mul, abs_of_pos hε]
      exact mul_le_of_le_one_right hε.le ((Complex.abs_re_le_norm _).trans hp.le)
    · simp only [Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, abs_mul,
        abs_of_pos hε]
      exact mul_le_of_le_one_right hε.le ((Complex.abs_im_le_norm _).trans hp.le)
  have hεr : ε ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hεσ : ε ≤ σ := (min_le_left _ _).trans (min_le_right _ _)
  have hdiff : ∀ p : ℝ × ℂ, ‖p.2‖ < 1 →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (Ψ₀ ∘ L) p := by
    intro p hp
    have hpr := (hbox₁ (L p) ((hsmallL p hp).1.trans hεr) ((hsmallL p hp).2.trans hεr)).1
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall fun y => (hΨ₀.comp L.contMDiff) y) ?_
    rw [mfderiv_comp p (hΨ₀.mdifferentiableAt (by simp))
      L.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, L.fderiv]
    exact Bijective.comp (g := mfderiv (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Ψ₀ (L p)) (f := L)
      ⟨injective_mfderiv_of_preservesAt hpr, surjective_mfderiv_of_preservesAt hpr⟩ hLbij
  refine ⟨Ψ₀ ∘ L, ε, hε, fun t w => ?_, hdiff, fun t t' w w' hw hw' he => ?_,
    fun p hp => ⟨?_, (hbox₁ (L p) ((hsmallL p hp).1.trans hεr) ((hsmallL p hp).2.trans hεr)).2⟩,
    fun t ht => ?_, fun τ hτ x hx => ?_, fun t ζ hζ hmem => ?_⟩
  · simp only [comp]
    rw [← hΨ₀per (L (t, w))]
    congr 1
    rw [hL, hL]
    ext j
    fin_cases j <;> simp
  · obtain ⟨k, hk⟩ := hboxinj _ _ ((hsmallL (t', w') hw').1.trans hεr)
      ((hsmallL (t', w') hw').2.trans hεr) ((hsmallL (t, w) hw).1.trans hεr)
      ((hsmallL (t, w) hw).2.trans hεr) he.symm
    rw [hL, hL] at hk
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hk
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hk
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hk
    simp at h0 h1 h2
    exact ⟨Complex.ext (h1.resolve_right hε.ne') (h2.resolve_right hε.ne'), k, h0⟩
  · exact ((hdiff p hp).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint
  · simp only [comp, hL, Complex.zero_re, Complex.zero_im, mul_zero]
    rw [hax]
    exact hβb t ht
  · simp only [comp, hL, Complex.ofReal_re, Complex.ofReal_im, mul_zero]
    rw [hplane, hβχ τ hτ (ε * x) (by
      rw [abs_mul, abs_of_pos hε]
      exact (mul_le_of_le_one_right hε.le hx.le).trans hεσ)]
  -- the ends
  obtain ⟨t', ht', he⟩ := hmem
  simp only [comp] at he
  obtain ⟨hs1, hs2⟩ := hsmallL (t, ζ) hζ
  have hnot : t' ∉ Icc 0 (tb - δ) ∪ Icc (1 - tb + δ) 1 := fun hin' =>
    hρL _ (hs1.trans (min_le_right _ _)) (hs2.trans (min_le_right _ _)) ⟨t', hin', he⟩
  obtain ⟨τ, d, hτ, hd, hdb⟩ : ∃ τ d : ℝ, τ ∈ Icc (1 - tb) (1 + tb) ∧
      (0 < d ∧ d < min r σ) ∧ β (τ, -d) = b (t', 0) := by
    simp only [mem_union, not_or, mem_Icc, not_and_or, not_le] at hnot
    rcases ht' with ht' | ht'
    · have htd : tb - δ < t' := hnot.1.resolve_left (not_lt.2 ht'.1)
      obtain ⟨h1, h2, h3⟩ := hc.leg_right (t' + 1) ⟨by linarith, by linarith [ht'.2]⟩
      have hn := hnear₀ (t' + 1) (abs_le.2 ⟨by linarith, by linarith [ht'.2]⟩)
      simp only [add_sub_cancel_right] at h1 h2 h3 hn
      rw [abs_of_pos (sub_pos.2 h3)] at hn
      refine ⟨t' + 1, (zg (t' + 1)).re - (coreCoord κ b t').1.re,
        ⟨by linarith, by linarith [ht'.2]⟩, ⟨sub_pos.2 h3, hn⟩, ?_⟩
      rw [hβχ _ ⟨by linarith [ht'.1], by linarith [ht'.2]⟩ _ (by
        rw [abs_neg, abs_of_pos (sub_pos.2 h3)]
        exact hn.le.trans (min_le_right _ _)),
        show (zg (t' + 1) + ((-((zg (t' + 1)).re - (coreCoord κ b t').1.re) : ℝ) : ℂ),
          cg (t' + 1)) = coreCoord κ b t' from
          Prod.ext (Complex.ext (by simp) (by simp [h2])) h1]
      exact (h.toCoord_mem _ (hgerm₀ t' ⟨ht'.1, by linarith [ht'.2]⟩).1).2
    · have htd : t' < 1 - tb + δ := hnot.2.resolve_right (not_lt.2 ht'.2)
      obtain ⟨h1, h2, h3⟩ := hc.leg_left t' ⟨ht'.1, by linarith⟩
      have hn := hnear₁ t' (abs_le.2 ⟨by linarith [ht'.1], by linarith⟩)
      rw [abs_of_pos (sub_pos.2 h3)] at hn
      refine ⟨t', (zg t').re - (coreCoord κ b t').1.re, ⟨ht'.1.le, by linarith [ht'.2]⟩,
        ⟨sub_pos.2 h3, hn⟩, ?_⟩
      rw [hβχ _ ⟨by linarith [ht'.1], by linarith [ht'.2]⟩ _ (by
        rw [abs_neg, abs_of_pos (sub_pos.2 h3)]
        exact hn.le.trans (min_le_right _ _)),
        show (zg t' + ((-((zg t').re - (coreCoord κ b t').1.re) : ℝ) : ℂ), cg t') =
          coreCoord κ b t' from Prod.ext (Complex.ext (by simp) (by simp [h2])) h1]
      exact (h.toCoord_mem _ (hgerm₁ t' ⟨by linarith [ht'.1], ht'.2⟩).1).2
  obtain ⟨k, hk⟩ := hboxinj (L (t, ζ)) !₂[τ, -d, 0] (hs1.trans hεr) (hs2.trans hεr)
    (by simpa [abs_of_pos hd.1] using hd.2.le.trans (min_le_left _ _)) (by simpa using hr.le)
    (by rw [hplane, hdb, ← he])
  rw [hL] at hk
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hk
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hk
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hk
  simp at h0 h1 h2
  refine ⟨⟨k, h0 ▸ hτ⟩, h2.resolve_left hε.ne', ?_⟩
  nlinarith [hd.1]

end IsArcChart

end Skein

end
