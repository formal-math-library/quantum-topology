/-
The gradient on a ray of spinors is smooth in every order.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.MeanTerm
import Canon.Lemmas.MonopoleFloer.Limits.PairFlow
import Canon.Lemmas.MonopoleFloer.Moduli.Cylinder

/-!
# The gradient on a ray in every order

On the cylinder the spinor of a configuration is a multiple `s φ` of a spinor on a ray, and the
equations use the gradient at `(a, s φ)` with its spinor part divided by `s`.  Like the gradient
itself it is the free operator up to terms which are smooth in every order from the second on, also
for `s = 0`.

## Main definitions

* `MonopoleFloer.scaledPair e s`: the pair of a triple with the spinor multiplied by `s`.
* `MonopoleFloer.rayField he u q s`: the gradient on the ray, with the direction of the gauge orbit.

## Main results

* `MonopoleFloer.exists_rayTerm`: the terms of order zero.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory UniformSpace Module
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

/-- The vector field on the triples `(ξ, a, φ)` for the spinors `s φ` of a ray: the gradient, with
its spinor part divided by `s`, and the direction of the gauge orbit given by `ξ`. -/
def rayField {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (q : Field Y → Field Y) (s : ℝ) (w : Extended Y) :
    Extended Y :=
  (fun y => orbitAdjoint he u 0 w.2 y + ∫ z, w.1 z ∂frameVolume e,
    rayGradient he u q s w.2 + orbitDirection he u w.2 w.1)

/-- The gradient on the ray differs from the unperturbed gradient by terms of order zero. -/
theorem rayField_eq {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (q : Field Y → Field Y) (s : ℝ) (w : Extended Y) :
    rayField he u q s w = pairField he u (fun _ => 0) w +
      (0, (quadraticPart he u (w.2.1, s • w.2.2) - quadraticPart he u w.2 +
        q (w.2.1, s • w.2.2)).1, blownPerturbation q ⟨w.2.1, s, w.2.2⟩) := by
  refine Prod.ext (by simp [rayField, pairField]) (Prod.ext (funext fun y => funext fun k => ?_)
    (funext fun y => ?_))
  · simp [rayField, pairField, rayGradient, gradient, quadraticPart,
      SeibergWitten.im_quadratic_eq_cliffordCLM]
    ring
  · simp [rayField, pairField, rayGradient, gradient, spinorGradient]
    abel

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}

variable (e) in
/-- The pair of a triple, with the spinor multiplied by `s`. -/
def scaledPair (s : ℝ) : End ℝ (FrameFields e.isFrame SpinorPair) :=
  fieldMul e (contMDiff_const (c := (extendedValue : ℝ × (Fin 3 → ℝ) × ℍ[ℝ] →L[ℝ] SpinorPair) ∘L
    .inr ℝ ℝ _ ∘L (.prodMap (.id ℝ _) (s • .id ℝ _)) ∘L .snd ℝ ℝ _ ∘L
      (extendedValue.symm : SpinorPair →L[ℝ] ℝ × (Fin 3 → ℝ) × ℍ[ℝ])))

/-- The pair of the section of a triple. -/
theorem coe_scaledPair (s : ℝ) {w : Extended Y} {v : FrameFields e.isFrame SpinorPair}
    (h : ⇑v = extendedSection w) : ⇑(scaledPair e s v) = extendedSection (0, w.2.1, s • w.2.2) := by
  funext y
  rw [scaledPair, fieldMul_apply, h, extendedSection_eq]
  exact congrArg (fun p => extendedValue (0, p.2.1, s • p.2.2))
    (extendedValue.symm_apply_apply (w.1 y, w.2.1 y, w.2.2 y))

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

/-- Taking the pair of a triple is bounded in every order. -/
theorem isScaleBounded_scaledPair {T : End ℝ (FrameFields e.isFrame SpinorPair)}
    {hT : SolvableOperator T} (h : IsJetScale hT) (s : ℝ) (n : ℕ) :
    hT.IsScaleBounded n n (scaledPair e s) := by
  obtain ⟨_, h1, -⟩ := fieldMul_mem_adjointableTerms (e := e) h
    (contMDiff_const (c := (extendedValue : ℝ × (Fin 3 → ℝ) × ℍ[ℝ] →L[ℝ] SpinorPair) ∘L
      .inr ℝ ℝ _ ∘L (.prodMap (.id ℝ _) (s • .id ℝ _)) ∘L .snd ℝ ℝ _ ∘L
        (extendedValue.symm : SpinorPair →L[ℝ] ℝ × (Fin 3 → ℝ) × ℍ[ℝ])))
  exact (h1 n).1

variable [T2Space Y] [ConnectedSpace Y] {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
include hu hu0

omit hu hu0 [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] in
/-- The terms of order zero as sections. -/
private theorem exists_rayField_add {q : Field Y → Field Y} {s : ℝ}
    {v g gs g₁ p m : FrameFields e.isFrame SpinorPair} {x : Field Y}
    (hv : ⇑v = extendedSection ((extendedSection.symm ⇑v).1, x))
    (hg : ⇑g = extendedSection (fun _ => ∫ z, (extendedSection.symm ⇑v).1 z ∂frameVolume e.toFun,
      gradient e.isFrame u (fun _ => 0) 0 + quadraticTerm e.isFrame u (extendedSection.symm ⇑v)))
    (hgs : ⇑gs = extendedSection (fun _ => ∫ z, (0 : Y → ℝ) z ∂frameVolume e.toFun,
      gradient e.isFrame u (fun _ => 0) 0 + quadraticTerm e.isFrame u (0, x.1, s • x.2)))
    (hg₁ : ⇑g₁ = extendedSection (fun _ => ∫ z, (0 : Y → ℝ) z ∂frameVolume e.toFun,
      gradient e.isFrame u (fun _ => 0) 0 + quadraticTerm e.isFrame u (0, x.1, (1 : ℝ) • x.2)))
    (hp : ⇑p = extendedSection (0, q (x.1, s • x.2)))
    (hm : ⇑m = extendedSection (0, 0, blownPerturbation q ⟨x.1, s, x.2⟩)) :
    ⇑(g + (gs - g₁ + p - spinorPart e (gs - g₁ + p)) + m) =
      extendedSection (rayField e.isFrame u q s (extendedSection.symm ⇑v)) +
        ⇑(freeOperator hn v) := by
  have h1 : (extendedSection.symm ⇑v).2 = x := by
    rw [hv, LinearEquiv.symm_apply_apply]
  have h2 : ⇑(gs - g₁ + p) = extendedSection (0, quadraticPart e.isFrame u (x.1, s • x.2) -
      quadraticPart e.isFrame u x + q (x.1, s • x.2)) := by
    rw [FrameFields.coe_add, FrameFields.coe_sub, hgs, hg₁, hp, ← map_sub, ← map_add]
    refine congrArg _ (Prod.ext (by simp) ?_)
    simp [quadraticTerm]
  have h3 : ⇑g = extendedSection (pairField e.isFrame u (fun _ => 0) (extendedSection.symm ⇑v)) +
      ⇑(freeOperator hn v) := by
    rw [hg, extendedSection_pairField]
    exact congrArg _ (Prod.ext rfl (add_zero _).symm)
  rw [FrameFields.coe_add, FrameFields.coe_add, FrameFields.coe_sub, spinorPart_eq h2, h2, h3, hm,
    rayField_eq, h1, map_add, ← map_sub, add_right_comm, add_assoc, ← map_add, add_right_comm]
  refine congrArg (· + _) (congrArg (_ + ·) (congrArg _ (Prod.ext ?_ (Prod.ext ?_ ?_)))) <;> simp

/-- **The gradient on a ray is smooth in every order**: what it adds to the free operator. -/
theorem exists_rayTerm {q : Field Y → Field Y} (hq : IsTame e.isFrame u q) (s : ℝ) :
    ∃ N : ℕ → Completion (FrameFields e.isFrame SpinorPair) →
        Completion (FrameFields e.isFrame SpinorPair), (∀ n, ContDiff ℝ ∞ (N n)) ∧
      ∀ v : FrameFields e.isFrame SpinorPair, ∃ w : FrameFields e.isFrame SpinorPair,
        ⇑w = extendedSection (rayField e.isFrame u q s (extendedSection.symm ⇑v)) ∧
          ∀ n, N n (hT.embed (n + 2) v) = hT.embed (n + 2) (w + freeOperator hn v) := by
  have h := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨M, N, N', hM⟩ := exists_isMeanTerm h (hasSmoothCore_freeOperator hu hu0 hn hT) hq
  choose Λ hΛ hΛM _ using fun n => hM.exists_lift (n + 2) (Nat.le_add_left 2 n)
  obtain ⟨G, hG, -, hGv⟩ := exists_quadraticMap hu hu0 (hT := hT)
  choose P hP hPv _ using fun n => exists_contDiff_pairMap h hq (Nat.le_add_left 2 n)
  have hσ (n : ℕ) : hT.IsScaleBounded n n (spinorPart e) := by
    obtain ⟨_, h1, -⟩ := fieldMul_mem_adjointableTerms (e := e) h
      (contMDiff_const (c := sectionSpinor))
    exact (h1 n).1
  let σ (n : ℕ) := SolvableOperator.scaleMap (hσ (n + 2))
  let ρ (r : ℝ) (n : ℕ) := SolvableOperator.scaleMap (isScaleBounded_scaledPair h r (n + 2))
  let A (n : ℕ) (x : Completion (FrameFields e.isFrame SpinorPair)) :=
    G n (ρ s n x) - G n (ρ 1 n x) + P n (ρ s n x)
  have hA (n : ℕ) : ContDiff ℝ ∞ (A n) :=
    (((hG n).comp (ρ s n).contDiff).sub ((hG n).comp (ρ 1 n).contDiff)).add
      ((hP n).comp (ρ s n).contDiff)
  refine ⟨fun n x => G n x + (A n x - σ n (A n x)) + σ n (Λ n (ρ s n x) (σ n x)), fun n =>
    ((hG n).add ((hA n).sub ((σ n).contDiff.comp (hA n)))).add ((σ n).contDiff.comp
      (((hΛ n).comp (ρ s n).contDiff).clm_apply (σ n).contDiff)), fun v => ?_⟩
  have hs : IsSmoothField (extendedSection.symm ⇑v).2 := (isSmoothExtended_symm v.contMDiff).2
  have hv : ⇑v = extendedSection ((extendedSection.symm ⇑v).1, (extendedSection.symm ⇑v).2) :=
    (extendedSection.apply_symm_apply ⇑v).symm
  have hρv (r : ℝ) : ⇑(scaledPair e r v) =
      extendedSection (0, (extendedSection.symm ⇑v).2.1, r • (extendedSection.symm ⇑v).2.2) :=
    coe_scaledPair r hv
  obtain ⟨g, hg, hg'⟩ := hGv v
  obtain ⟨gs, hgs, hgs'⟩ := hGv (scaledPair e s v)
  obtain ⟨g₁, hg₁, hg₁'⟩ := hGv (scaledPair e 1 v)
  rw [hρv, LinearEquiv.symm_apply_apply] at hgs hg₁
  let p := pairSection e.isFrame (isSmoothField_apply hq.smooth (isSmoothField_blowDown
    (c := ⟨(extendedSection.symm ⇑v).2.1, s, (extendedSection.symm ⇑v).2.2⟩) hs))
  have hb := extendedSection_blownPerturbation hq hM hu0 hn
    (c := ⟨(extendedSection.symm ⇑v).2.1, s, (extendedSection.symm ⇑v).2.2⟩) hs h
  have h1 : pairSection e.isFrame (isSmoothField_blowDown
      (c := ⟨(extendedSection.symm ⇑v).2.1, s, (extendedSection.symm ⇑v).2.2⟩) hs) =
        scaledPair e s v := FrameFields.ext' (hρv s).symm
  have h2 : spinorField e hs.2 = spinorPart e v := FrameFields.ext' (spinorPart_eq hv).symm
  rw [h1] at hb
  have h3 := exists_rayField_add (hn := hn) (q := q) (s := s) (p := p)
    (m := spinorPart e (M (scaledPair e s v) (spinorPart e v))) hv hg hgs hg₁ rfl
      (by rw [← h2]; exact hb.symm)
  refine ⟨_ - freeOperator hn v, (FrameFields.coe_sub _ _).trans (sub_eq_of_eq_add h3),
    fun n => ?_⟩
  have h4 (r : ℝ) : ρ r n (hT.embed (n + 2) v) = hT.embed (n + 2) (scaledPair e r v) :=
    SolvableOperator.scaleMap_embed _ v
  have h5 (w : FrameFields e.isFrame SpinorPair) :
      σ n (hT.embed (n + 2) w) = hT.embed (n + 2) (spinorPart e w) :=
    SolvableOperator.scaleMap_embed _ w
  have h6 : P n (hT.embed (n + 2) (scaledPair e s v)) = hT.embed (n + 2) p := hPv n _ p (by
    rw [hρv, LinearEquiv.symm_apply_apply]
    rfl)
  have h7 : A n (hT.embed (n + 2) v) = hT.embed (n + 2) (gs - g₁ + p) := by
    simp only [A, h4, hgs', hg₁', h6, map_add, map_sub]
  beta_reduce
  rw [sub_add_cancel, h7, h4, h5, h5, hΛM, h5, hg']
  simp only [map_add, map_sub]

end MonopoleFloer
