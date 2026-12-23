/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Skein.EndWeightBoundary
import Canon.Lemmas.Skein.HalfPlaneBand
import Canon.Lemmas.Skein.TangleComponents
import Canon.Lemmas.Skein.Wall.ArcNormalForm
import Canon.Lemmas.Skein.Wall.Basic
import Canon.Lemmas.Skein.Wall.ReparamParam
import Canon.Lemmas.Skein.Wall.StrandParam

/-!
# Standard strands in the picture of an exchange of states

In the picture of an exchange of states the first tangle consists, inside the image of the
standard half-ball under the chart `ψ` and the change of heights `f`, of two strands ending on
the boundary.  This file gives the tangle a parametrisation in which both strands are standard:
the arc through a strand runs along it with constant speed and with the vertical transversals
of the strand.

* `Skein.KRel.exists_param_reverse`: a rectangle of a boundary tangle can be read backwards.
* `Skein.KRel.exists_arc_normalForm_end`: the normal form of a rectangle along a strand
  (`Skein.IsTangleParam.exists_arc_normalForm`) for a strand leaving either end.
* `Skein.KRel.strand ψ f b φ`: the strand over the half-line `x₁ = b` with the height profile
  `φ`, a smooth embedded rectangle with injective differential which meets the boundary in its
  end `t = 0`.
* `Skein.KRel.IsStrandOf ψ f B b φ`: the set `B` contains this strand and is the strand near
  it; then the strand lies in one rectangle of every parametrisation of `B`
  (`Skein.KRel.IsStrandOf.exists_arc`) and is a neighbourhood in `B` of its points off the ends
  (`Skein.KRel.IsStrandOf.exists_nhds_inter_subset`).
* `Skein.KRel.exists_param_standard_strands`: both strands standard.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

namespace KRel

/-! ### The normal form of a rectangle along a strand leaving either end -/

section Normal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- **A rectangle of a boundary tangle with one arc reversed.**  Reading the rectangle `j`
backwards gives a parametrisation of the same boundary tangle with the same ends, the states
being carried along. -/
theorem exists_param_reverse (hp : IsTangleParam I X c a) {L : Type*} (σ : Fin m → Bool → L)
    (j : Fin m) :
    ∃ (a' : Fin m → ℝ × ℝ → S × ℝ) (σ' : Fin m → Bool → L), IsTangleParam I X c a' ∧
      bandSystemSet c a' = bandSystemSet c a ∧ bandEnds a' σ' = bandEnds a σ ∧
      (∀ p, a' j p = a j (1 - p.1, p.2)) ∧ ∀ j', j' ≠ j → a' j' = a j' := by
  classical
  set κ : Fin m → ℝ → ℝ := fun j' => if j' = j then fun t => 1 - t else id with hκdef
  have hκ : ∀ j', ContDiff ℝ ∞ (κ j') ∧ (∀ t, deriv (κ j') t ≠ 0) ∧
      κ j' '' Icc 0 1 = Icc 0 1 := by
    intro j'
    by_cases hj : j' = j
    · have h1 : κ j' = fun t => 1 - t := by rw [hκdef]; exact if_pos hj
      rw [h1]
      refine ⟨contDiff_const.sub contDiff_id, fun t => ?_, ?_⟩
      · have h2 : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub 1
        rw [h2.deriv]
        norm_num
      · rw [Set.image_const_sub_Icc]
        norm_num
    · have h1 : κ j' = id := by rw [hκdef]; exact if_neg hj
      rw [h1]
      exact ⟨contDiff_id, fun t => by rw [deriv_id]; exact one_ne_zero, image_id _⟩
  obtain ⟨h1, h2, h3⟩ := hp.reparam (Equiv.refl (Fin n)) (Equiv.refl (Fin m))
    (ρ := fun _ => id) (κ := κ)
    (fun i => ⟨contDiff_id, fun s => by rw [deriv_id]; exact one_ne_zero,
      Or.inl fun s => rfl⟩) hκ
  refine ⟨fun j' p => a j' (κ j' p.1, p.2), _, h1, h2, h3 σ, fun p => ?_, fun j' hj => ?_⟩
  · show a j (κ j p.1, p.2) = a j (1 - p.1, p.2)
    rw [hκdef]
    simp
  · funext p
    show a j' (κ j' p.1, p.2) = a j' p
    rw [hκdef]
    simp [hj]

variable [T2Space S] [IsManifold I ∞ S]

/-- **Normal form of a rectangle of a boundary tangle along a strand leaving either end.**  Let
`F` be a strand inside the rectangle `a j` of a boundary tangle, as in
`Skein.IsTangleParam.exists_arc_normalForm`, whose end `t = 0` lies in one of the two ends of
`a j`.  Then the boundary tangle has a parametrisation, with the same closed bands, the same
other rectangles and the same ends, whose rectangle `j` is `F (8 ρ t, s)` for `t ≤ 1/8`.  If the
strand leaves the end `t = 1` of `a j` (`e = true`) the rectangle is read backwards; the points
`a j (fromEnd e t, s)` with `t ≥ 1/2` outside the strand have the parameters `(t, s)`. -/
theorem exists_arc_normalForm_end (hp : IsTangleParam I X c a) {L : Type*}
    (σ : Fin m → Bool → L) (j : Fin m) {F : ℝ × ℝ → S × ℝ}
    (hF : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ F bandRect) (hFinj : InjOn F bandRect)
    (hFd : ∀ p ∈ bandRect,
      Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) F bandRect p))
    (hFsub : F '' bandRect ⊆ a j '' bandRect)
    (hFbd : ∀ p ∈ bandRect, (F p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔ p.1 = 0))
    (hFmono : StrictMonoOn (fun s => (F (0, s)).2) (Icc (-1) 1))
    (hFopen : ∀ p ∈ bandRect, 0 < p.1 → p.1 < 1 →
      ∃ V ∈ 𝓝 (F p), V ∩ a j '' bandRect ⊆ F '' bandRect)
    {ρ : ℝ} (hρ : 1 / 8 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ (a' : Fin m → ℝ × ℝ → S × ℝ) (σ' : Fin m → Bool → L) (e : Bool),
      IsTangleParam I X c a' ∧ bandSystemSet c a' = bandSystemSet c a ∧
      bandEnds a' σ' = bandEnds a σ ∧ (∀ j', j' ≠ j → a' j' = a j') ∧
      (∃ s ∈ Icc (-1 : ℝ) 1, F (0, 0) = a j (fromEnd e 0, s)) ∧
      (∀ t ∈ Icc (0 : ℝ) (1 / 8), ∀ s ∈ Icc (-1 : ℝ) 1, a' j (t, s) = F (8 * ρ * t, s)) ∧
      ∀ p ∈ bandRect, 1 / 2 ≤ p.1 → a j (fromEnd e p.1, p.2) ∉ F '' bandRect →
        a' j p = a j (fromEnd e p.1, p.2) := by
  have h00 : ((0, 0) : ℝ × ℝ) ∈ bandRect :=
    ⟨⟨le_rfl, zero_le_one⟩, ⟨by norm_num, zero_le_one⟩⟩
  obtain ⟨q, hq, hqF⟩ := hFsub (mem_image_of_mem F h00)
  have hqb : q.1 = 0 ∨ q.1 = 1 := by
    rw [← hp.1.2.2.2.2.1 j q hq, hqF]
    exact (hFbd _ h00).2 rfl
  rcases hqb with hq0 | hq1
  · -- the strand leaves the end `t = 0`
    have hq' : q = (0, q.2) := Prod.ext hq0 rfl
    obtain ⟨a', h1, h2, h3, h4, -, h6, h7⟩ := hp.exists_arc_normalForm j hF hFinj hFd hFsub hFbd
      ⟨q.2, hq.2, by rw [← hq', hqF]⟩ hFmono hFopen hρ hρ1
    exact ⟨a', σ, false, h1, h2, h3 σ, h4, ⟨q.2, hq.2, by rw [← hqF, hq']; rfl⟩, h6, h7⟩
  · -- the strand leaves the end `t = 1`: read the rectangle backwards
    have hq' : q = (1, q.2) := Prod.ext hq1 rfl
    obtain ⟨a₁, σ₁, hp₁, hset₁, hends₁, hrev, hoth⟩ := exists_param_reverse hp σ j
    have hmem : ∀ p ∈ bandRect, ((1 - p.1, p.2) : ℝ × ℝ) ∈ bandRect := fun p hpR =>
      ⟨⟨by linarith [hpR.1.2], by linarith [hpR.1.1]⟩, hpR.2⟩
    have himg : a₁ j '' bandRect = a j '' bandRect := by
      ext x
      constructor
      · rintro ⟨p, hpR, rfl⟩
        exact ⟨_, hmem p hpR, (hrev p).symm⟩
      · rintro ⟨p, hpR, rfl⟩
        refine ⟨(1 - p.1, p.2), hmem p hpR, ?_⟩
        rw [hrev]
        simp
    obtain ⟨a', h1, h2, h3, h4, -, h6, h7⟩ := hp₁.exists_arc_normalForm j hF hFinj hFd
      (himg ▸ hFsub) hFbd ⟨q.2, hq.2, by rw [hrev, ← hqF, hq']; simp⟩ hFmono
      (fun p hpR h0 h1 => himg ▸ hFopen p hpR h0 h1) hρ hρ1
    refine ⟨a', σ₁, true, h1, h2.trans hset₁, (h3 σ₁).trans hends₁,
      fun j' hj => (h4 j' hj).trans (hoth j' hj), ⟨q.2, hq.2, ?_⟩, h6, fun p hpR hp2 hpF => ?_⟩
    · rw [← hqF, hq']
      simp [fromEnd]
    · have h8 : a₁ j p = a j (fromEnd true p.1, p.2) := hrev p
      rw [← h8] at hpF ⊢
      exact h7 p hpR hp2 hpF

end Normal

/-! ### Strands in the picture of a chart at the boundary -/

section Strand

/-- The strand over the half-line `x₁ = b` of the half-plane with the height profile `φ`, as a
rectangle in the thickened half-plane: `(x, s) ↦ ((3 x, b), φ (3 x) + s / 4)`. -/
def modelStrand (b : ℝ) (φ : ℝ → ℝ) (p : ℝ × ℝ) : EuclideanHalfSpace 2 × ℝ :=
  (halfPlanePt (3 * p.1) b, φ (3 * p.1) + p.2 / 4)

/-- The strand over the half-line `x₁ = b` with the height profile `φ` in the picture of the
chart `ψ` and the change of heights `f`. -/
def strand {S : Type*} (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ) (b : ℝ) (φ : ℝ → ℝ)
    (p : ℝ × ℝ) : S × ℝ :=
  Prod.map ψ f (modelStrand b φ p)

theorem halfPlanePt_eq_pt (x y : ℝ) : halfPlanePt x y = HalfPlaneBand.pt x y :=
  halfPlane_ext (by rw [halfPlanePt_val_zero, HalfPlaneBand.pt_val_zero])
    (by rw [halfPlanePt_val_one, HalfPlaneBand.pt_val_one])

theorem modelStrand_eq_band (b : ℝ) (φ : ℝ → ℝ) :
    modelStrand b φ = HalfPlaneBand.band (fun p : ℝ × ℝ => 3 * p.1) (fun _ => b)
      (fun p => φ (3 * p.1) + p.2 / 4) := by
  funext p
  rw [modelStrand, halfPlanePt_eq_pt]
  rfl

/-- The first coordinate of a point of a model strand. -/
theorem modelStrand_val_zero (b : ℝ) (φ : ℝ → ℝ) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    (modelStrand b φ p).1.val 0 = 3 * p.1 := by
  rw [modelStrand, halfPlanePt_val_zero, max_eq_left (by linarith [hp.1.1])]

/-- A model strand is smooth on the rectangle. -/
theorem contMDiffOn_modelStrand (b : ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (modelStrand b φ) bandRect := by
  rw [modelStrand_eq_band]
  refine HalfPlaneBand.contMDiffOn_band (contDiff_const.mul contDiff_fst).contDiffOn
    contDiff_const.contDiffOn ?_ fun q hq => by linarith [hq.1.1]
  exact ((hφ.comp (contDiff_const.mul contDiff_fst)).add
    (contDiff_snd.div_const 4)).contDiffOn

/-- The differential of a model strand is injective. -/
theorem injective_mfderivWithin_modelStrand (b : ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (modelStrand b φ) bandRect p) := by
  rw [modelStrand_eq_band]
  have hx : HasFDerivAt (fun q : ℝ × ℝ => 3 * q.1)
      ((3 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst.const_mul 3
  have hφd : HasDerivAt φ (deriv φ (3 * p.1)) (3 * p.1) :=
    (hφ.differentiable (by simp) _).hasDerivAt
  have hz1 : HasFDerivAt (fun q : ℝ × ℝ => φ (3 * q.1))
      (deriv φ (3 * p.1) • ((3 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
    hφd.comp_hasFDerivAt p hx
  have hz2 : HasFDerivAt (fun q : ℝ × ℝ => q.2 / 4)
      ((4 : ℝ)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    simpa [div_eq_inv_mul] using (hasFDerivAt_snd (p := p)).const_mul (4 : ℝ)⁻¹
  refine HalfPlaneBand.injective_mfderivWithin_band hp
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_bandRect p hp))
    hx.hasFDerivWithinAt (hasFDerivWithinAt_const b p bandRect)
    (hz1.add hz2).hasFDerivWithinAt (fun q hq => by linarith [hq.1.1]) fun v h1 _ h3 => ?_
  have hv1 : v.1 = 0 := by
    have : (3 : ℝ) * v.1 = 0 := h1
    linarith
  have hv2 : v.2 = 0 := by
    have : deriv φ (3 * p.1) * (3 * v.1) + (4 : ℝ)⁻¹ * v.2 = 0 := h3
    rw [hv1] at this
    linarith
  exact Prod.ext hv1 hv2

/-- A change of heights is strictly increasing. -/
theorem strictMono_of_isHeightChange {f : ℝ → ℝ} (hf : IsHeightChange f) : StrictMono f :=
  strictMono_of_deriv_pos hf.2

/-- The end `t = 0` of a strand is run through upwards. -/
theorem strictMonoOn_strand_end {S : Type*} {f : ℝ → ℝ} (hf : IsHeightChange f)
    (ψ : EuclideanHalfSpace 2 → S) (b : ℝ) (φ : ℝ → ℝ) :
    StrictMonoOn (fun s => (strand ψ f b φ (0, s)).2) (Icc (-1 : ℝ) 1) := by
  intro s _ s' _ hlt
  exact strictMono_of_isHeightChange hf (by simp only; linarith)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}

/-- The picture map of a chart at the boundary and a change of heights is smooth. -/
theorem contMDiff_prodMap (hψ : IsOrientedHalfDisc o ψ) (hf : IsHeightChange f) :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ (Prod.map ψ f) :=
  hψ.1.prodMap hf.1.contMDiff

/-- The differential of the picture map is bijective at every point. -/
theorem bijective_mfderiv_prodMap (hψ : IsOrientedHalfDisc o ψ) (hf : IsHeightChange f)
    (q : EuclideanHalfSpace 2 × ℝ) :
    Bijective (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Prod.map ψ f) q) := by
  have h1 : MDifferentiableAt (𝓡∂ 2) I ψ q.1 := hψ.1.mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f q.2 :=
    hf.1.contMDiff.mdifferentiableAt (by simp)
  rw [mfderiv_prodMap h1 h2]
  have hb1 : Bijective (mfderiv (𝓡∂ 2) I ψ q.1) := by
    obtain ⟨A, hA, -⟩ := hψ.2.1 q.1
    have : ⇑A = ⇑(mfderiv (𝓡∂ 2) I ψ q.1) := funext hA
    rw [← this]
    exact A.bijective
  have hb2 : Bijective (fderiv ℝ f q.2) := by
    have hd : deriv f q.2 ≠ 0 := (hf.2 q.2).ne'
    constructor
    · intro v w hvw
      rw [fderiv_eq_smul_deriv, fderiv_eq_smul_deriv, smul_eq_mul, smul_eq_mul] at hvw
      exact mul_right_cancel₀ hd hvw
    · intro y
      refine ⟨y / deriv f q.2, ?_⟩
      rw [fderiv_eq_smul_deriv, smul_eq_mul, div_mul_cancel₀ y hd]
  have hb2' : Bijective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f q.2) := by
    rw [mfderiv_eq_fderiv]
    exact hb2
  exact hb1.prodMap hb2'

/-- A strand is smooth on the rectangle. -/
theorem contMDiffOn_strand (hψ : IsOrientedHalfDisc o ψ) (hf : IsHeightChange f) (b : ℝ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (strand ψ f b φ) bandRect :=
  (contMDiff_prodMap hψ hf).comp_contMDiffOn (contMDiffOn_modelStrand b hφ)

/-- The differential of a strand is injective. -/
theorem injective_mfderivWithin_strand (hψ : IsOrientedHalfDisc o ψ) (hf : IsHeightChange f)
    (b : ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (strand ψ f b φ) bandRect p) := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) bandRect p :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_bandRect p hp)
  have hcomp := mfderiv_comp_mfderivWithin p
    ((contMDiff_prodMap hψ hf).mdifferentiableAt (by simp) (x := modelStrand b φ p))
    ((contMDiffOn_modelStrand b hφ p hp).mdifferentiableWithinAt (by simp)) hu
  have hstr : strand ψ f b φ = Prod.map ψ f ∘ modelStrand b φ := rfl
  rw [hstr, hcomp]
  exact (bijective_mfderiv_prodMap hψ hf _).injective.comp
    (injective_mfderivWithin_modelStrand b hφ hp)

/-- A strand over a half-line of the half-disc is embedded. -/
theorem injOn_strand (hψ : IsOrientedHalfDisc o ψ) (hf : IsHeightChange f) {b : ℝ}
    (hb : |b| ≤ 3) (φ : ℝ → ℝ) : InjOn (strand ψ f b φ) bandRect := by
  intro p hp p' hp' h
  have hmem : ∀ q ∈ bandRect, halfPlanePt (3 * q.1) b ∈ standardHalfDisc := fun q hq =>
    halfPlanePt_mem_standardHalfDisc (by linarith [hq.1.2]) hb
  have h1 : halfPlanePt (3 * p.1) b = halfPlanePt (3 * p'.1) b :=
    hψ.2.2.1 (hmem p hp) (hmem p' hp') (congrArg Prod.fst h)
  have h2 := congrArg (fun x : EuclideanHalfSpace 2 => x.val 0) h1
  simp only [halfPlanePt_val_zero] at h2
  rw [max_eq_left (by linarith [hp.1.1]), max_eq_left (by linarith [hp'.1.1])] at h2
  have h3 : p.1 = p'.1 := by linarith
  have h4 : φ (3 * p.1) + p.2 / 4 = φ (3 * p'.1) + p'.2 / 4 :=
    (strictMono_of_isHeightChange hf).injective (congrArg Prod.snd h)
  rw [h3] at h4
  exact Prod.ext h3 (by linarith)

/-- A point of a strand lies on the boundary exactly when it lies on the end `t = 0`. -/
theorem strand_mem_boundary_iff (hψ : IsOrientedHalfDisc o ψ) (b : ℝ) (φ : ℝ → ℝ) {p : ℝ × ℝ}
    (hp : p ∈ bandRect) :
    strand ψ f b φ p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔ p.1 = 0 := by
  rw [ModelWithCorners.boundary_of_boundaryless_right]
  constructor
  · rintro ⟨h, -⟩
    have h1 := (hψ.2.2.2 _).1 h
    rw [halfPlanePt_val_zero, max_eq_left (by linarith [hp.1.1])] at h1
    linarith
  · intro h
    refine ⟨(hψ.2.2.2 _).2 ?_, mem_univ _⟩
    rw [halfPlanePt_val_zero, h, mul_zero, max_self]


/-- The picture map is injective on the half-ball. -/
theorem injOn_prodMap (hψ : IsOrientedHalfDisc o ψ) (hf : IsHeightChange f) :
    InjOn (Prod.map ψ f) standardHalfBall := fun _ hq _ hq' h =>
  Prod.ext (hψ.2.2.1 hq.1 hq'.1 (congrArg Prod.fst h))
    ((strictMono_of_isHeightChange hf).injective (congrArg Prod.snd h))

/-- Two strands over different half-lines of the half-disc are disjoint: their points lie over
different points of the surface. -/
theorem eq_of_strand_fst_eq (hψ : IsOrientedHalfDisc o ψ) {b b' : ℝ} (hb : |b| ≤ 3)
    (hb' : |b'| ≤ 3) (φ φ' : ℝ → ℝ) {p p' : ℝ × ℝ} (hp : p ∈ bandRect) (hp' : p' ∈ bandRect)
    (h : (strand ψ f b φ p).1 = (strand ψ f b' φ' p').1) : b = b' := by
  have h1 : halfPlanePt (3 * p.1) b = halfPlanePt (3 * p'.1) b' :=
    hψ.2.2.1 (halfPlanePt_mem_standardHalfDisc (by linarith [hp.1.2]) hb)
      (halfPlanePt_mem_standardHalfDisc (by linarith [hp'.1.2]) hb') h
  have h2 := congrArg (fun x : EuclideanHalfSpace 2 => x.val 1) h1
  simpa only [halfPlanePt_val_one] using h2

variable [FiniteDimensional ℝ E]

/-- The picture map is a local homeomorphism at the points off the boundary: it maps the
neighbourhoods of such a point onto neighbourhoods of its image. -/
theorem map_prodMap_nhds_eq (hψ : IsOrientedHalfDisc o ψ) (hf : IsHeightChange f)
    {q : EuclideanHalfSpace 2 × ℝ} (hq : 0 < q.1.val 0) :
    Filter.map (Prod.map ψ f) (𝓝 q) = 𝓝 (Prod.map ψ f q) := by
  have hint : ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).IsInteriorPoint q := by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    intro hb
    have hb' : q ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ) := hb
    have h1 : HalfPlaneBand.band (fun _ : Unit => q.1.val 0) (fun _ => q.1.val 1)
        (fun _ => q.2) () = q := by
      refine Prod.ext (halfPlane_ext ?_ ?_) rfl
      · change (HalfPlaneBand.pt (q.1.val 0) (q.1.val 1)).val 0 = q.1.val 0
        rw [HalfPlaneBand.pt_val_zero, max_eq_left hq.le]
      · exact HalfPlaneBand.pt_val_one _ _
    rw [← h1, HalfPlaneBand.band_mem_boundary_iff] at hb'
    exact not_le.2 hq hb'
  obtain ⟨Φ, hqΦ, heq⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞)
    (by simp) hint (Filter.Eventually.of_forall fun y => contMDiff_prodMap hψ hf y)
    (bijective_mfderiv_prodMap hψ hf q)
  have h1 : Prod.map ψ f =ᶠ[𝓝 q] Φ :=
    Filter.eventuallyEq_of_mem (Φ.open_source.mem_nhds hqΦ) heq
  rw [Filter.map_congr h1, heq hqΦ]
  exact Φ.toOpenPartialHomeomorph.map_nhds_eq hqΦ

/-- The set `B` contains the strand over the half-line `x₁ = b` with the height profile `φ` in
the picture of the chart `ψ` and the change of heights `f`, and inside the image of the
half-ball it is this strand near the half-line. -/
structure IsStrandOf (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ) (B : Set (S × ℝ)) (b : ℝ)
    (φ : ℝ → ℝ) : Prop where
  /-- The height profile is smooth. -/
  contDiff : ContDiff ℝ ∞ φ
  /-- The half-line lies well inside the half-disc. -/
  abs_le_two : |b| ≤ 2
  /-- The strand lies inside the half-ball, off its top and bottom. -/
  height_mem : ∀ x ∈ Icc (0 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, φ x + s / 4 ∈ Ioo (-3 : ℝ) 3
  /-- The points of the strand belong to the set. -/
  mem : ∀ q ∈ standardHalfBall, q.1.val 1 = b → |q.2 - φ (q.1.val 0)| ≤ 1 / 4 →
    Prod.map ψ f q ∈ B
  /-- Near the half-line the set is the strand. -/
  eq_of_mem : ∀ q ∈ standardHalfBall, Prod.map ψ f q ∈ B → |q.1.val 1 - b| < 1 →
    q.1.val 1 = b ∧ |q.2 - φ (q.1.val 0)| ≤ 1 / 4

namespace IsStrandOf

variable {B : Set (S × ℝ)} {b : ℝ} {φ : ℝ → ℝ}

omit [IsManifold I ∞ S] [FiniteDimensional ℝ E] [ChartedSpace H S] [TopologicalSpace S] in
/-- The points of a model strand lie in the half-ball. -/
theorem modelStrand_mem (h : IsStrandOf ψ f B b φ) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    modelStrand b φ p ∈ standardHalfBall :=
  ⟨halfPlanePt_mem_standardHalfDisc (by linarith [hp.1.2]) (h.abs_le_two.trans (by norm_num)),
    Ioo_subset_Icc_self
      (h.height_mem _ ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩ _ hp.2)⟩

omit [IsManifold I ∞ S] [FiniteDimensional ℝ E] [ChartedSpace H S] [TopologicalSpace S] in
/-- The strand lies in the set. -/
theorem image_subset (h : IsStrandOf ψ f B b φ) : strand ψ f b φ '' bandRect ⊆ B := by
  rintro _ ⟨p, hp, rfl⟩
  refine h.mem _ (h.modelStrand_mem hp) (halfPlanePt_val_one _ _) ?_
  rw [modelStrand_val_zero b φ hp]
  change |φ (3 * p.1) + p.2 / 4 - φ (3 * p.1)| ≤ 1 / 4
  rw [add_sub_cancel_left, abs_le]
  constructor <;> linarith [hp.2.1, hp.2.2]

/-- Near a point of the strand off its two ends the set is the strand. -/
theorem exists_nhds_inter_subset (h : IsStrandOf ψ f B b φ) (hψ : IsOrientedHalfDisc o ψ)
    (hf : IsHeightChange f) {p : ℝ × ℝ} (hp : p ∈ bandRect) (h0 : 0 < p.1) (h1 : p.1 < 1) :
    ∃ V ∈ 𝓝 (strand ψ f b φ p), V ∩ B ⊆ strand ψ f b φ '' bandRect := by
  set q₀ := modelStrand b φ p with hq₀
  have hq₀0 : q₀.1.val 0 = 3 * p.1 := modelStrand_val_zero b φ hp
  set U : Set (EuclideanHalfSpace 2 × ℝ) :=
    {q | q.1.val 0 < 3 ∧ |q.1.val 1 - b| < 1 ∧ |q.2| < 3} with hU
  have hc0 : Continuous fun q : EuclideanHalfSpace 2 × ℝ => q.1.val 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
      (continuous_subtype_val.comp continuous_fst)
  have hc1 : Continuous fun q : EuclideanHalfSpace 2 × ℝ => q.1.val 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
      (continuous_subtype_val.comp continuous_fst)
  have hUo : IsOpen U :=
    (isOpen_lt hc0 continuous_const).inter
      ((isOpen_lt (hc1.sub continuous_const).abs continuous_const).inter
        (isOpen_lt continuous_snd.abs continuous_const))
  have hq₀U : q₀ ∈ U := by
    refine ⟨by rw [hq₀0]; linarith, ?_, ?_⟩
    · have : q₀.1.val 1 = b := halfPlanePt_val_one _ _
      rw [this, sub_self, abs_zero]
      exact one_pos
    · have h2 := h.height_mem (3 * p.1) ⟨by linarith, by linarith⟩ p.2 hp.2
      exact abs_lt.2 ⟨h2.1, h2.2⟩
  refine ⟨Prod.map ψ f '' U, ?_, ?_⟩
  · have hm := map_prodMap_nhds_eq hψ hf (q := q₀) (by rw [hq₀0]; linarith)
    change Prod.map ψ f '' U ∈ 𝓝 (Prod.map ψ f q₀)
    rw [← hm]
    exact Filter.image_mem_map (hUo.mem_nhds hq₀U)
  · rintro _ ⟨⟨q, ⟨hq0, hq1, hq2⟩, rfl⟩, hqB⟩
    have hq00 : 0 ≤ q.1.val 0 := q.1.property
    have hqHB : q ∈ standardHalfBall := by
      refine ⟨fun k => ?_, ⟨by linarith [(abs_lt.1 hq2).1], by linarith [(abs_lt.1 hq2).2]⟩⟩
      fin_cases k
      · change |q.1.val 0| ≤ 3
        rw [abs_of_nonneg hq00]
        exact hq0.le
      · change |q.1.val 1| ≤ 3
        have h2 := abs_le.1 h.abs_le_two
        have h3 := abs_lt.1 hq1
        exact abs_le.2 ⟨by linarith, by linarith⟩
    obtain ⟨hqb, hqφ⟩ := h.eq_of_mem q hqHB hqB hq1
    have hqφ' := abs_le.1 hqφ
    refine ⟨(q.1.val 0 / 3, 4 * (q.2 - φ (q.1.val 0))),
      ⟨⟨by positivity, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
    have hmul : 3 * (q.1.val 0 / 3) = q.1.val 0 := by ring
    change Prod.map ψ f (halfPlanePt (3 * (q.1.val 0 / 3)) b,
      φ (3 * (q.1.val 0 / 3)) + 4 * (q.2 - φ (q.1.val 0)) / 4) = Prod.map ψ f q
    rw [hmul]
    congr 1
    refine Prod.ext (halfPlane_ext ?_ ?_) ?_
    · rw [halfPlanePt_val_zero, max_eq_left hq00]
    · rw [halfPlanePt_val_one, hqb]
    · change φ (q.1.val 0) + 4 * (q.2 - φ (q.1.val 0)) / 4 = q.2
      ring

variable {X : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

omit [FiniteDimensional ℝ E] in
/-- A strand of a boundary tangle lies in one of its rectangles. -/
theorem exists_arc [T2Space S] (h : IsStrandOf ψ f (bandSystemSet c a) b φ)
    (hψ : IsOrientedHalfDisc o ψ) (hf : IsHeightChange f) (hp : IsTangleParam I X c a) :
    ∃ j, strand ψ f b φ '' bandRect ⊆ a j '' bandRect := by
  have h00 : ((0, 0) : ℝ × ℝ) ∈ bandRect :=
    ⟨⟨le_rfl, zero_le_one⟩, ⟨by norm_num, zero_le_one⟩⟩
  have hmem : strand ψ f b φ (0, 0) ∈ strand ψ f b φ '' bandRect := mem_image_of_mem _ h00
  obtain ⟨j, t, ht, s, hs, hts⟩ := hp.exists_end_of_mem_boundary (h.image_subset hmem)
    ((strand_mem_boundary_iff hψ b φ h00).2 rfl)
  have ht01 : t ∈ Icc (0 : ℝ) 1 := by
    rcases ht with rfl | rfl
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  refine ⟨j, fun y hy => ?_⟩
  have hpre : IsPreconnected (strand ψ f b φ '' bandRect) :=
    (isPreconnected_Icc.prod isPreconnected_Icc).image _
      (contMDiffOn_strand hψ hf b h.contDiff).continuousOn
  exact hp.mem_arc_of_joined ⟨(t, s), ⟨ht01, hs⟩, hts⟩
    (Joined.of_isPreconnected hpre h.image_subset hmem hy)

end IsStrandOf

omit [FiniteDimensional ℝ E] in
/-- In the picture of the two strands the set contains the upper strand. -/
theorem isStrandOf_upper (hψ : IsOrientedHalfDisc o ψ) (hf : IsHeightChange f)
    {B : Set (S × ℝ)}
    (h₁ : B ∩ Prod.map ψ f '' standardHalfBall =
      Prod.map ψ f '' (endStrands ∩ standardHalfBall)) :
    IsStrandOf ψ f B (-1) fun x => Real.smoothTransition (1 - x) := by
  refine ⟨Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id), by norm_num,
    fun x _ s hs => ?_, fun q hq hq1 hq2 => ?_, fun q hq hqB hq1 => ?_⟩
  · have h0 := Real.smoothTransition.nonneg (1 - x)
    have h1 := Real.smoothTransition.le_one (1 - x)
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · have : Prod.map ψ f q ∈ B ∩ Prod.map ψ f '' standardHalfBall := by
      rw [h₁]
      exact mem_image_of_mem _ ⟨Or.inl ⟨hq1, hq2⟩, hq⟩
    exact this.1
  · have : Prod.map ψ f q ∈ Prod.map ψ f '' (endStrands ∩ standardHalfBall) := by
      rw [← h₁]
      exact ⟨hqB, mem_image_of_mem _ hq⟩
    obtain ⟨q', ⟨hq'e, hq'H⟩, he⟩ := this
    have hqq : q' = q := injOn_prodMap hψ hf hq'H hq he
    rw [hqq] at hq'e
    rcases hq'e with hu | hl
    · exact hu
    · have h1 : q.1.val 1 = 1 := hl.1
      rw [h1] at hq1
      norm_num at hq1

omit [FiniteDimensional ℝ E] in
/-- In the picture of the two strands the set contains the lower strand. -/
theorem isStrandOf_lower (hψ : IsOrientedHalfDisc o ψ) (hf : IsHeightChange f)
    {B : Set (S × ℝ)}
    (h₁ : B ∩ Prod.map ψ f '' standardHalfBall =
      Prod.map ψ f '' (endStrands ∩ standardHalfBall)) :
    IsStrandOf ψ f B 1 fun _ => 0 := by
  refine ⟨contDiff_const, by norm_num, fun x _ s hs => ?_, fun q hq hq1 hq2 => ?_,
    fun q hq hqB hq1 => ?_⟩
  · exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · have : Prod.map ψ f q ∈ B ∩ Prod.map ψ f '' standardHalfBall := by
      rw [h₁]
      rw [sub_zero] at hq2
      exact mem_image_of_mem _ ⟨Or.inr ⟨hq1, hq2⟩, hq⟩
    exact this.1
  · have : Prod.map ψ f q ∈ Prod.map ψ f '' (endStrands ∩ standardHalfBall) := by
      rw [← h₁]
      exact ⟨hqB, mem_image_of_mem _ hq⟩
    obtain ⟨q', ⟨hq'e, hq'H⟩, he⟩ := this
    have hqq : q' = q := injOn_prodMap hψ hf hq'H hq he
    rw [hqq] at hq'e
    rcases hq'e with hu | hl
    · have h1 : q.1.val 1 = -1 := hu.1
      rw [h1] at hq1
      norm_num at hq1
    · exact ⟨hl.1, by rw [sub_zero]; exact hl.2⟩

/-! ### Both strands of an exchange of states standard -/

/-- **Both strands standard, at the speed `20`.**  In the picture of an exchange of states the
first tangle has a parametrisation with standard strands (`Skein.KRel.IsStrandParam`): the arc
`ju` leaves its end `eu` along the upper strand and the arc `jl` leaves its end `el` along the
lower strand, both with the constant speed `20` and the vertical transversals of the strands,
as far as `x₀ ≤ 5/2`, that is up to the distance `1/8` from the ends. -/
theorem exists_param_standard_strands_speed [T2Space S] (hψ : IsOrientedHalfDisc o ψ)
    (hf : IsHeightChange f) {L : Type*} {T₁ : StatedTangle I (I.boundary S) L}
    (h₁ : T₁.1.1 ∩ Prod.map ψ f '' standardHalfBall =
      Prod.map ψ f '' (endStrands ∩ standardHalfBall)) :
    ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ)
      (σ : Fin m → Bool → L) (ju jl : Fin m) (eu el : Bool)
      (h : IsStrandParam o ψ f c a ju jl eu el 20 20), T₁ = StatedTangle.ofParam h.param σ := by
  obtain ⟨n, m, c, a, σ, hp, hB, he⟩ := T₁.2
  rw [hB] at h₁
  set φu : ℝ → ℝ := fun x => Real.smoothTransition (1 - x) with hφu
  set φl : ℝ → ℝ := fun _ => 0 with hφl
  have hU : IsStrandOf ψ f (bandSystemSet c a) (-1) φu := isStrandOf_upper hψ hf h₁
  have hL : IsStrandOf ψ f (bandSystemSet c a) 1 φl := isStrandOf_lower hψ hf h₁
  have hτ : ∀ τ ∈ Icc (0 : ℝ) (5 / 2 / 20), τ ∈ Icc (0 : ℝ) (1 / 8) := fun τ hτ =>
    ⟨hτ.1, hτ.2.trans (by norm_num)⟩
  have hmul : ∀ τ : ℝ, 3 * (8 * (5 / 6) * τ) = 20 * τ := fun τ => by ring
  -- the upper strand
  obtain ⟨ju, hju⟩ := hU.exists_arc hψ hf hp
  obtain ⟨a₁, σ₁, -, hp₁, hset₁, hends₁, -, -, hnf₁, -⟩ := exists_arc_normalForm_end hp σ ju
    (contMDiffOn_strand hψ hf (-1) hU.contDiff) (injOn_strand hψ hf (by norm_num) φu)
    (fun p hpR => injective_mfderivWithin_strand hψ hf (-1) hU.contDiff hpR) hju
    (fun p hpR => strand_mem_boundary_iff hψ (-1) φu hpR) (strictMonoOn_strand_end hf ψ (-1) φu)
    (fun p hpR h0 h1 => by
      obtain ⟨V, hV, hVsub⟩ := hU.exists_nhds_inter_subset hψ hf hpR h0 h1
      refine ⟨V, hV, fun y hy => hVsub ⟨hy.1, ?_⟩⟩
      obtain ⟨q, hq, rfl⟩ := hy.2
      exact HalfPlaneBand.arc_mem_bandSystemSet c a ju hq)
    (ρ := 5 / 6) (by norm_num) (by norm_num)
  -- the lower strand
  have hL₁ : IsStrandOf ψ f (bandSystemSet c a₁) 1 φl := by rw [hset₁]; exact hL
  obtain ⟨jl, hjl⟩ := hL₁.exists_arc hψ hf hp₁
  obtain ⟨a₂, σ₂, e₂, hp₂, hset₂, hends₂, hoth₂, hend₂, hnf₂, hkeep₂⟩ :=
    exists_arc_normalForm_end hp₁ σ₁ jl
    (contMDiffOn_strand hψ hf 1 hL.contDiff) (injOn_strand hψ hf (by norm_num) φl)
    (fun p hpR => injective_mfderivWithin_strand hψ hf 1 hL.contDiff hpR) hjl
    (fun p hpR => strand_mem_boundary_iff hψ 1 φl hpR) (strictMonoOn_strand_end hf ψ 1 φl)
    (fun p hpR h0 h1 => by
      obtain ⟨V, hV, hVsub⟩ := hL₁.exists_nhds_inter_subset hψ hf hpR h0 h1
      refine ⟨V, hV, fun y hy => hVsub ⟨hy.1, ?_⟩⟩
      obtain ⟨q, hq, rfl⟩ := hy.2
      exact HalfPlaneBand.arc_mem_bandSystemSet c a₁ jl hq)
    (ρ := 5 / 6) (by norm_num) (by norm_num)
  have hT : T₁ = StatedTangle.ofParam hp₂ σ₂ :=
    Subtype.ext (Prod.ext (hB.trans (hset₁.symm.trans hset₂.symm))
      (he.trans (hends₁.symm.trans hends₂.symm)))
  have hinter : bandSystemSet c a₂ ∩ Prod.map ψ f '' standardHalfBall =
      Prod.map ψ f '' (endStrands ∩ standardHalfBall) := by
    rw [hset₂, hset₁]
    exact h₁
  have hlow : ∀ τ ∈ Icc (0 : ℝ) (5 / 2 / 20), ∀ s ∈ Icc (-1 : ℝ) 1,
      a₂ jl (fromEnd false τ, s) = lowerStrand ψ f (20 * τ, s) := by
    intro τ hτ' s hs
    change a₂ jl (τ, s) = _
    rw [hnf₂ τ (hτ τ hτ') s hs]
    change (ψ (halfPlanePt (3 * (8 * (5 / 6) * τ)) 1), f (0 + s / 4)) = _
    rw [hmul, zero_add]
    rfl
  have hup : ∀ τ ∈ Icc (0 : ℝ) (5 / 2 / 20), ∀ s ∈ Icc (-1 : ℝ) 1,
      a₁ ju (τ, s) = upperStrand ψ f (20 * τ, s) := by
    intro τ hτ' s hs
    rw [hnf₁ τ (hτ τ hτ') s hs]
    change (ψ (halfPlanePt (3 * (8 * (5 / 6) * τ)) (-1)),
      f (Real.smoothTransition (1 - 3 * (8 * (5 / 6) * τ)) + s / 4)) = _
    rw [hmul]
    rfl
  by_cases hj : ju = jl
  · -- both strands on one arc: the lower strand leaves its other end
    subst hj
    have h00 : ((0, 0) : ℝ × ℝ) ∈ bandRect :=
      ⟨⟨le_rfl, zero_le_one⟩, ⟨by norm_num, zero_le_one⟩⟩
    have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 8) := ⟨le_rfl, by norm_num⟩
    have h0mem' : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
    have he₂ : e₂ = true := by
      by_contra hne
      have hfalse : e₂ = false := by simpa using hne
      obtain ⟨s₁, hs₁, hs₁e⟩ := hend₂
      rw [hfalse] at hs₁e
      have h1 : (a₁ ju (0, s₁)).1 = (a₁ ju (0, 0)).1 :=
        (hp₁.2.1 ju 0 (mem_insert _ _) s₁ hs₁).2
      have h2 : a₁ ju (0, 0) = strand ψ f (-1) φu (0, 0) := by
        rw [hnf₁ 0 h0mem 0 h0mem', mul_zero]
      have h3 : (strand ψ f 1 φl (0, 0)).1 = (strand ψ f (-1) φu (0, 0)).1 := by
        rw [hs₁e, ← h2]
        exact h1
      have := eq_of_strand_fst_eq hψ (by norm_num) (by norm_num) φl φu h00 h00 h3
      norm_num at this
    refine ⟨n, m, c, a₂, σ₂, ju, ju, true, false,
      ⟨hp₂, hψ, hf, hinter, by norm_num, by norm_num, fun τ hτ' s hs => ?_, hlow⟩, hT⟩
    have hτ8 := hτ τ hτ'
    have hmem : ((1 - τ, s) : ℝ × ℝ) ∈ bandRect :=
      ⟨⟨by linarith [hτ8.2], by linarith [hτ8.1]⟩, hs⟩
    have hback : a₁ ju (fromEnd e₂ (1 - τ), s) = a₁ ju (τ, s) := by
      rw [he₂]
      change a₁ ju (1 - (1 - τ), s) = _
      rw [sub_sub_cancel]
    have hkeep := hkeep₂ (1 - τ, s) hmem (by change (1 : ℝ) / 2 ≤ 1 - τ; linarith [hτ8.2])
    rw [hback] at hkeep
    change a₂ ju (1 - τ, s) = _
    rw [hkeep ?_, hup τ hτ' s hs]
    rw [hnf₁ τ hτ8 s hs]
    rintro ⟨p', hp', hpe⟩
    have hτmem : ((8 * (5 / 6) * τ, s) : ℝ × ℝ) ∈ bandRect :=
      ⟨⟨by linarith [hτ8.1], by linarith [hτ8.2]⟩, hs⟩
    have := eq_of_strand_fst_eq hψ (by norm_num) (by norm_num) φl φu hp' hτmem
      (congrArg Prod.fst hpe)
    norm_num at this
  · refine ⟨n, m, c, a₂, σ₂, ju, jl, false, false,
      ⟨hp₂, hψ, hf, hinter, by norm_num, by norm_num, fun τ hτ' s hs => ?_, hlow⟩, hT⟩
    change a₂ ju (τ, s) = _
    rw [hoth₂ ju hj, hup τ hτ' s hs]

/-- **Both strands standard.**  In the picture of an exchange of states the first tangle has a
parametrisation with standard strands (`Skein.KRel.IsStrandParam`): the arc `ju` leaves its end
`eu` along the upper strand and the arc `jl` leaves its end `el` along the lower strand, with
constant speeds `μu`, `μl` and the vertical transversals of the strands, as far as
`x₀ ≤ 5/2`. -/
theorem exists_param_standard_strands [T2Space S] (hψ : IsOrientedHalfDisc o ψ)
    (hf : IsHeightChange f) {L : Type*} {T₁ : StatedTangle I (I.boundary S) L}
    (h₁ : T₁.1.1 ∩ Prod.map ψ f '' standardHalfBall =
      Prod.map ψ f '' (endStrands ∩ standardHalfBall)) :
    ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ)
      (σ : Fin m → Bool → L) (ju jl : Fin m) (eu el : Bool) (μu μl : ℝ)
      (h : IsStrandParam o ψ f c a ju jl eu el μu μl), T₁ = StatedTangle.ofParam h.param σ := by
  obtain ⟨n, m, c, a, σ, ju, jl, eu, el, h, hT⟩ := exists_param_standard_strands_speed hψ hf h₁
  exact ⟨n, m, c, a, σ, ju, jl, eu, el, 20, 20, h, hT⟩

end Strand

end KRel

end Skein
