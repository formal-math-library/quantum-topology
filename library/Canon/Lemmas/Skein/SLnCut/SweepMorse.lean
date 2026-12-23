import Canon.Lemmas.Reidemeister.Smooth.GenericIsotopy
import Canon.Lemmas.Skein.SLnCut.MorseLevels
import Canon.Lemmas.Skein.SLnCut.VertexStandard

/-!
# Nondegenerate critical points in a window

Small shears of the coordinate `x` by multiples of `h` and then of `y` are steps of a sweep which
keep the vertices standard.  For generic multiples all critical points of
`x` on the web at the levels of the window are nondegenerate.

## Main definitions

* `Skein.SLnCut.IsNondegenerate ψ U d c e`: the critical points at the levels are nondegenerate.

## Main results

* `Skein.SLnCut.IsSweepWindow.exists_isNondegenerate`: the steps.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory

noncomputable section

namespace Skein.SLnCut

open KRel Fibred Relation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n nC nE : ℕ}

/-- The critical points of `x` on the circles and edges at the levels `|x| ≤ d` of the window are
nondegenerate. -/
def IsNondegenerate (ψ : Coords → S × ℝ) (U : Set Coords) (d : ℝ)
    (c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) : Prop :=
  (∀ i t, InLevels ψ U d (c i t).proj → deriv (coordX ψ (c i)) t = 0 →
    deriv (deriv (coordX ψ (c i))) t ≠ 0) ∧
  ∀ j, ∀ t ∈ Ioo (0 : ℝ) 1, InLevels ψ U d (e j t).proj → deriv (coordX ψ (e j)) t = 0 →
    deriv (deriv (coordX ψ (e j))) t ≠ 0

variable [FiniteDimensional ℝ E] {o : Manifold.Orientation I S} {A : Set S}
  {ech : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : Coords → S × ℝ} {χ : Coords → ℝ} {U : Set Coords} {K : Set (S × ℝ)} {T : Set (ℝ × ℝ)}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

namespace IsSweepWindow

variable (hw : IsSweepWindow o A ech ψ χ U K)
include hw

/-- The derivative of a coordinate at a time inside is the coordinate of the velocity. -/
theorem hasDerivAt_coord {F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {s : Set ℝ} {t : ℝ}
    (hF : IsFramedCurve F s) (hs : s ∈ 𝓝 t) (hr : (F t).proj ∈ range ψ) (i : Fin 3) :
    HasDerivAt (fun r => fibreInv ψ (F r).proj i) (curveCoord ψ F s t i) t :=
  (HasFDerivAt.comp_hasDerivWithinAt t ((EuclideanSpace.proj i : Coords →L[ℝ] ℝ).hasFDerivAt)
    (hw.hasDerivWithinAt_curveCoord hF (mem_of_mem_nhds hs) hr)).hasDerivAt hs

/-- The coordinates of a framed curve are smooth where it is in the chart. -/
theorem contDiffOn_coord {F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {s O : Set ℝ}
    (hF : IsFramedCurve F s) (hO : O ⊆ s) (hr : ∀ t ∈ O, (F t).proj ∈ range ψ) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun r => fibreInv ψ (F r).proj i) O := fun t ht =>
  (contDiff_piLp_apply (p := 2) (i := i)).comp_contDiffWithinAt
    (contMDiffWithinAt_iff_contDiffWithinAt.1
      ((hw.isWallChart.isFibreChart.contMDiffAt_fibreInv (hr t ht)).comp_contMDiffWithinAt t
        ((hF.1 t (hO ht)).mono hO)))

variable [T2Space S] (hchart : ∀ x ∈ A, ∃ e ψ, IsWallChart o A e ψ ∧ x ∈ e.source) (hT : T.Finite)
  (hTd : ∀ a ∈ T, ∃ Φ : (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
    ⇑Φ = wallPush ψ χ a ∧ ∀ x : S × ℝ, x.1 ∈ I.boundary S → Φ x = x)
  (hgood : IsSweepGood n A ψ χ K T c e)
  {d d' : ℝ} (hd : d' < d) (hmargin : ∀ q ∈ tsupport χ, ψ q ∈ K → |q 0| ≤ d → q ∈ U)
include hchart hT hTd hgood hd hmargin

/-- **Nondegenerate critical points.**  By steps all critical points at the levels become
nondegenerate and the vertices stay standard. -/
theorem exists_isNondegenerate (hstd : IsStandardVertices ψ U d e) :
    ∃ c' e', ReflTransGen (SweepStep n A ψ χ K T) (c, e) (c', e') ∧
      IsSweepGood n A ψ χ K T c' e' ∧ IsStandardVertices ψ U d' e' ∧
        IsNondegenerate ψ U d' c' e' := by
  set γ : Fin nC ⊕ Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) := Sum.elim c e
  set s : Fin nC ⊕ Fin nE → Set ℝ := Sum.elim (fun _ => univ) fun _ => Icc 0 1
  set D : Fin nC ⊕ Fin nE → Set ℝ := Sum.elim (fun _ => univ) fun _ => Ioo 0 1
  have hfr : ∀ k, IsFramedCurve (γ k) (s k) := Sum.rec (fun i => (hgood.1.1 i).1)
    fun j => (hgood.1.2.1 j).1
  have hDs : ∀ k, ∀ t ∈ D k, s k ∈ 𝓝 t :=
    Sum.rec (fun i t _ => univ_mem) fun j t ht => Icc_mem_nhds ht.1 ht.2
  have hDsub : ∀ k, D k ⊆ s k := fun k t ht => mem_of_mem_nhds (hDs k t ht)
  have hus : ∀ k, UniqueDiffOn ℝ (s k) :=
    Sum.rec (fun _ => uniqueDiffOn_univ) fun _ => uniqueDiffOn_Icc zero_lt_one
  set O : Fin nC ⊕ Fin nE → Set ℝ := fun k => {t ∈ D k | (γ k t).proj ∈ ψ '' U}
  have hO : ∀ k, IsOpen (O k) := fun k => by
    refine ((hfr k).1.continuousOn.mono (hDsub k)).isOpen_inter_preimage ?_ hw.isOpen_image
    rcases k with i | j
    exacts [isOpen_univ, isOpen_Ioo]
  set X : Fin nC ⊕ Fin nE → Fin 3 → ℝ → ℝ := fun k i r => fibreInv ψ (γ k r).proj i
  have hX : ∀ k i, ContDiffOn ℝ ∞ (X k i) (O k) := fun k i =>
    hw.contDiffOn_coord (hfr k) (fun t ht => hDsub k ht.1)
      (fun t ht => image_subset_range _ _ ht.2) i
  have hgen : ∀ᵐ b ∂(volume : Measure ℝ), ∀ k, ∀ᵐ a ∂(volume : Measure ℝ), ∀ t ∈ O k,
      (deriv (X k 1) t ≠ 0 ∨ deriv (X k 2) t ≠ 0) →
      deriv (fun r => X k 0 r + b * X k 2 r + a * X k 1 r) t = 0 →
      deriv (deriv fun r => X k 0 r + b * X k 2 r + a * X k 1 r) t ≠ 0 :=
    ae_all_iff.2 fun k => ae_ae_nondegenerate (hO k) (hX k 0) (hX k 1) (hX k 2)
  obtain ⟨b, ⟨hs₁, hout₁, hlev₁⟩, hgen⟩ := Reidemeister.Smooth.exists_and_of_eventually_of_ae
    volume (0 : ℝ) (hw.eventually_isStandardVertices hchart hT hTd hgood
      (d' := (d + d') / 2) (by linarith) hmargin (shearField 2).contDiff hstd) hgen
  obtain ⟨a, ⟨hs₂, hout₂, hlev₂⟩, hgen⟩ := Reidemeister.Smooth.exists_and_of_eventually_of_ae
    volume (0 : ℝ) (hw.eventually_isStandardVertices hchart hT hTd hs₁.isSweepGood
      (d := (d + d') / 2)
      (d' := d') (by linarith) (fun q hq hqK hq0 => hmargin q hq hqK (hq0.trans (by linarith)))
      (shearField 1).contDiff hout₁) (ae_all_iff.2 hgen)
  refine ⟨_, _, (ReflTransGen.single hs₁).tail hs₂, hs₂.isSweepGood, hout₂, ?_⟩
  set f₁ := sweepShift ψ χ (shearField 2) b
  set f₂ := sweepShift ψ χ (shearField 1) a
  have hfr₁ : ∀ k, IsFramedCurve (moved f₁ γ k) (s k) := Sum.rec
    (fun i => (hs₁.isSweepGood.1.1 i).1) fun j => (hs₁.isSweepGood.1.2.1 j).1
  have hfr₂ : ∀ k, IsFramedCurve (moved f₂ (moved f₁ γ) k) (s k) := Sum.rec
    (fun i => (hs₂.isSweepGood.1.1 i).1) fun j => (hs₂.isSweepGood.1.2.1 j).1
  suffices key : ∀ k, ∀ t ∈ D k, InLevels ψ U d' (moved f₂ (moved f₁ γ) k t).proj →
      deriv (coordX ψ (moved f₂ (moved f₁ γ) k)) t = 0 →
      deriv (deriv (coordX ψ (moved f₂ (moved f₁ γ) k))) t ≠ 0 from
    ⟨fun i t => key (.inl i) t trivial, fun j t ht => key (.inr j) t ht⟩
  intro k t ht hl h0
  have hts := hDsub k ht
  have hK : ∀ {c' : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
      {e' : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)},
      IsSweepGood n A ψ χ K T c' e' → (Sum.elim c' e' k t).proj ∈ K := by
    intro c' e' hg
    refine interior_subset (hg.2.1 (mem_fst_webFrames_iff.2 ?_))
    rcases k with i | j
    exacts [.inl ⟨i, t, rfl⟩, .inr ⟨j, t, hts, rfl⟩]
  have hl₁ : InLevels ψ U ((d + d') / 2) (moved f₁ γ k t).proj := by
    refine (hlev₂ _ ?_ hl).1
    convert hK hs₁.isSweepGood using 1
    rcases k with i | j <;> rfl
  have hl₀ : InLevels ψ U d (γ k t).proj := (hlev₁ _ (hK hgood) hl₁).1
  have hns : 𝓝[s k] t = 𝓝 t := nhdsWithin_eq_nhds.2 (hDs k t ht)
  have he₁ := hw.fibreInv_moved (G := shearField 2) b (hfr k) hts hl₀.1
  have he₂ := hw.fibreInv_moved (G := shearField 1) a (hfr₁ k) hts hl₁.1
  rw [hns] at he₁ he₂
  have heq : coordX ψ (moved f₂ (moved f₁ γ) k) =ᶠ[𝓝 t]
      fun r => X k 0 r + b * X k 2 r + a * X k 1 r := by
    filter_upwards [he₁, he₂] with r h1 h2
    have h := h2.trans (congrArg (fun z : Coords => z + a • shearField 1 z) h1)
    refine (congrArg (fun z : Coords => z 0) h).trans ?_
    simp [shearField_apply, X, add_assoc]
  have hd1 : ∀ i, deriv (X k i) t = curveCoord ψ (γ k) (s k) t i := fun i =>
    (hw.hasDerivAt_coord (hfr k) (hDs k t ht) (image_subset_range _ _ hl₀.1) i).deriv
  rw [heq.deriv_eq] at h0
  rw [heq.deriv.deriv_eq]
  refine hgen k t ⟨ht, hl₀.1⟩ ?_ h0
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hdiff : ∀ i, DifferentiableAt ℝ (X k i) t := fun i =>
    (hw.hasDerivAt_coord (hfr k) (hDs k t ht) (image_subset_range _ _ hl₀.1) i).differentiableAt
  have h3 : deriv (X k 0) t = 0 := by
    have h := (((hdiff 0).hasDerivAt.add ((hdiff 2).hasDerivAt.const_mul b)).add
      ((hdiff 1).hasDerivAt.const_mul a)).deriv
    rw [h2, h1, mul_zero, mul_zero, add_zero, add_zero] at h
    exact h ▸ h0
  refine hw.curveCoord_ne_zero (hfr k) hts (image_subset_range _ _ hl₀.1) ?_
  rw [hd1] at h1 h2 h3
  ext i
  fin_cases i
  exacts [h3, h1, h2]

end IsSweepWindow

end Skein.SLnCut
