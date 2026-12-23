/-
Two representatives along one triangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Assembly.ReframeFamily
import Canon.Lemmas.Supplements.TriangleRatio.Ratio

/-!
# Two representatives along one triangle

Of two representatives along one map over a class of triangles the second, written in the frame of
the first, has another potential than the first.  The gap between the two potentials dies out at
the three ends, at the middle corner in its own coordinates, so it can be added gradually and the
two orientations of the determinant line have one ratio at both representatives.

## Main definitions

* `Supplements.TriangleRatio.DiesOut`: fields that may be added to a potential.
* `Supplements.TriangleRatio.potentialGap`: the gap between the potentials.

## Main results

* `Supplements.TriangleRatio.isContinuousTriangleFamily_addPotential`: adding a field gradually.
* `Supplements.TriangleRatio.diesOut_potentialGap`: the gap dies out.
* `Supplements.TriangleRatio.IsRatioAt.of_map_eq`: one ratio along one map.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer SingularInstanton
open FloerAnalysis (EndomorphismFamily TriangleClass)
open FloerAnalysis.Orientation (EndLimit endRegion frameChange endLimit_of_convergesAtEnd)
open FarFloer.Signs (FramedTriple IsTamedTriangleFamily IsFramedOn)
open FarFloer.ContactIndependence (IsOverTriangle IsContinuousTriangleFamily triangleOperator
  triangleSections triangleTargets triangleForms triangleStrip cornerPoint cornerRep
  cornerDerivative scaleBy frameStructure)

noncomputable section

namespace Supplements.TriangleRatio

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- The change between two frames along one map, through the frames in a chart. -/
theorem frameChange_eq_inverse_mul {r r' : StripRep d X} {S : Set (ℝ × ℝ)}
    (hr' : IsFramedOn r' S) {p : ℝ × ℝ} (hp : p ∈ S) (hm : r'.map p = r.map p) {z : X}
    (hz : r'.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) :
    frameChange r r' 0 p = Ring.inverse (r'.frameInChart z p) * r.frameInChart z p := by
  rw [FarFloer.Signs.frameChange_zero_eq]
  ext1 w
  rw [ContinuousLinearMap.comp_apply, FarFloer.Signs.coframe_eq_inverse hr' hp hz,
    FloerAnalysis.Orientation.trivializationAt_snd_eq hz, hm]
  rfl

/-- **The limits of a representative at an end.** -/
theorem exists_endLimits {r : StripRep d X} {σ : ℤˣ} {z : X} {S : Set (ℝ × ℝ)} {N : ℝ}
    (hS : endRegion σ N ⊆ S) (hr : IsFramedOn r S) (hp : ContDiffOn ℝ ∞ r.potential S)
    (he : r.HasEnd z σ) :
    ∃ (M : ℝ) (l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
      (∀ p ∈ endRegion σ M, p ∈ S ∧ r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, IsUnit (l s)) ∧ EndLimit (r.frameInChart z) l σ ∧
      EndLimit r.potential (fun s => Ring.inverse (l s) * derivWithin l (Icc 0 1) s) σ := by
  obtain ⟨l, l', hinv, hl, ⟨N₁, hN₁⟩, -, hf, hpl⟩ := he
  have hu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (l s) ∧ Ring.inverse (l s) = l' s := fun s hs =>
    ⟨⟨⟨l s, l' s, (hinv s hs).1, (hinv s hs).2⟩, rfl⟩,
      Ring.inverse_unit (⟨l s, l' s, (hinv s hs).1, (hinv s hs).2⟩ :
        ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))ˣ)⟩
  have hM : ∀ p ∈ endRegion σ (max N N₁), p ∈ S ∧
      r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source := fun p hp => by
    have h : max N N₁ < ((σ : ℤ) : ℝ) * p.2 := hp.2
    rw [max_lt_iff] at h
    exact ⟨hS ⟨hp.1, h.1⟩, hN₁ p hp.1 h.2.le⟩
  have hsub : endRegion σ (max N N₁) ⊆ S := fun p hp => (hM p hp).1
  refine ⟨max N N₁, l, hM, fun s hs => (hu s hs).1, endLimit_of_convergesAtEnd (fun p hp =>
    ((FarFloer.Signs.contDiffWithinAt_frameInChart hr (hsub hp) (hM p hp).2).1).mono hsub) hl hf,
    (endLimit_of_convergesAtEnd (hp.mono hsub) ?_ hpl).congr_limit fun s hs => ?_⟩
  · exact ((FloerAnalysis.Orientation.contDiffOn_inverse hl fun s hs => (hu s hs).1).mul
      (hl.derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)).congr fun s hs => by
        rw [(hu s hs).2]; rfl
  · show Ring.inverse (l s) * _ = _
    rw [(hu s hs).2]; rfl

/-- The potential of `r'` written in the frame of `r`, `A` being the structure in the frame of
`r'`, less the potential of `r`. -/
def potentialGap (r r' : StripRep d X) (A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (p : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  frameChange r' r 0 p * (fderivWithin ℝ (frameChange r r' 0) strip p (1, 0) +
    (A p * fderivWithin ℝ (frameChange r r' 0) strip p (0, 1) +
      r'.potential p * frameChange r r' 0 p)) - r.potential p

/-- **The gap of the potentials dies out at an end** of both representatives. -/
theorem endLimit_potentialGap {r r' : StripRep d X} {σ : ℤˣ} {z : X} {S : Set (ℝ × ℝ)} {N : ℝ}
    (hS : endRegion σ N ⊆ S) (hr : IsFramedOn r S) (hr' : IsFramedOn r' S)
    (hm : ∀ p ∈ S, r'.map p = r.map p) (hp : ContDiffOn ℝ ∞ r.potential S)
    (hp' : ContDiffOn ℝ ∞ r'.potential S) (he : r.HasEnd z σ) (he' : r'.HasEnd z σ)
    {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {a : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (ha : EndLimit A a σ) : EndLimit (potentialGap r r' A) (fun _ => 0) σ := by
  obtain ⟨M, l, hM, hl, hf, hpl⟩ := exists_endLimits hS hr hp he
  obtain ⟨M', l', hM', hl', hf', hpl'⟩ := exists_endLimits hS hr' hp' he'
  have hC : EndLimit (frameChange r r' 0) (fun s => Ring.inverse (l' s) * l s) σ :=
    ((hf'.inverse hl').mul hf).congr (T₀ := M' + 1) fun p hps hT => by
      obtain ⟨h, hz⟩ := hM' p ⟨hps, show M' < ((σ : ℤ) : ℝ) * p.2 by linarith⟩
      exact frameChange_eq_inverse_mul hr' h (hm p h) hz
  have hD : EndLimit (frameChange r' r 0) (fun s => Ring.inverse (l s) * l' s) σ :=
    ((hf.inverse hl).mul hf').congr (T₀ := M + 1) fun p hps hT => by
      obtain ⟨h, hz⟩ := hM p ⟨hps, show M < ((σ : ℤ) : ℝ) * p.2 by linarith⟩
      exact frameChange_eq_inverse_mul hr h (hm p h).symm hz
  have hT : EndLimit (fun q => fderivWithin ℝ (frameChange r r' 0) strip q (0, 1)) (fun _ => 0) σ :=
    (hC.fderivWithin_apply (0, 1)).congr_limit fun s _ => by
      show (0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) = (0 : ℝ) • _
      exact (zero_smul ℝ (derivWithin (fun s => Ring.inverse (l' s) * l s) (Icc 0 1) s)).symm
  have h := (hD.mul ((hC.fderivWithin_apply (1, 0)).add
    ((ha.mul hT).add (hpl'.mul hC)))).prodMk hpl
  refine (h.comp_contDiff (contDiff_fst.sub contDiff_snd)).congr_limit fun s hs => ?_
  have hu := uniqueDiffOn_Icc zero_lt_one s hs
  have hld := (hf'.contDiffOn_limit.differentiableOn (by simp)) s hs
  have hCd := (hC.contDiffOn_limit.differentiableOn (by simp)) s hs
  have hprod : ∀ t ∈ Icc (0 : ℝ) 1, l' t * (Ring.inverse (l' t) * l t) = l t := fun t ht => by
    rw [← mul_assoc, Ring.mul_inverse_cancel _ (hl' t ht), one_mul]
  have hd : derivWithin l (Icc 0 1) s = derivWithin l' (Icc 0 1) s * (Ring.inverse (l' s) * l s) +
      l' s * derivWithin (fun s => Ring.inverse (l' s) * l s) (Icc 0 1) s := by
    rw [← (hld.hasDerivWithinAt.mul hCd.hasDerivWithinAt).derivWithin hu]
    exact (derivWithin_congr hprod (hprod s hs)).symm
  have e : l' s * (Ring.inverse (l' s) * derivWithin l' (Icc 0 1) s *
      (Ring.inverse (l' s) * l s)) = derivWithin l' (Icc 0 1) s * (Ring.inverse (l' s) * l s) := by
    rw [mul_assoc (Ring.inverse (l' s)), ← mul_assoc (l' s), Ring.mul_inverse_cancel _ (hl' s hs),
      one_mul]
  dsimp only
  rw [one_smul, mul_zero, zero_add, mul_assoc (Ring.inverse (l s)), mul_add (l' s), e,
    hd, add_comm, sub_self]


section Add

variable {Tα Tβ Tγ : Set X} {x y v : X} {ψ : TriangleClass Tα Tβ Tγ x y v}
  {r r' : StripRep d X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {E : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
variable (r E) in
/-- The representative `r` with a multiple of the field `E` added to its potential. -/
def addPotential (τ : ℝ) : StripRep d X :=
  (r.map, r.frame, r.coframe, fun p => r.potential p + τ • E p)

/-- The field `E` is smooth on the triangle and dies out at the three ends of `r`, at the middle
corner in its coordinates. -/
structure DiesOut (r : StripRep d X) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    (E : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop where
  smooth : ContDiffOn ℝ ∞ E triangleStrip
  outer : ∀ σ : ℤˣ, EndLimit E (fun _ => 0) σ
  corner : EndLimit (fun q => scaleBy (starRingEnd ℂ (cornerDerivative q))
    (frameStructure r K (cornerPoint q)) * E (cornerPoint q)) (fun _ => 0) (-1)

variable (hK : IsTamedTriangleFamily Tα Tβ Tγ K) (hr : IsOverTriangle r K ψ) (hE : DiesOut r K E)
include hK hr hE

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] hK hr hE in
/-- At the middle corner the potential moves by the field read there. -/
theorem cornerRep_addPotential (τ : ℝ) (q : ℝ × ℝ) :
    (cornerRep (addPotential r E τ) K).potential q = (cornerRep r K).potential q +
      τ • (scaleBy (starRingEnd ℂ (cornerDerivative q)) (frameStructure r K (cornerPoint q)) *
        E (cornerPoint q)) := by
  refine ContinuousLinearMap.ext fun w => ?_
  show scaleBy _ (frameStructure r K (cornerPoint q))
    (r.potential (cornerPoint q) w + τ • E (cornerPoint q) w) = _
  rw [map_add, map_smul]
  rfl

/-- With the field added the representative still lies over the class. -/
theorem isOverTriangle_addPotential (τ : ℝ) : IsOverTriangle (addPotential r E τ) K ψ := by
  obtain ⟨hu, hf, hsm, hp, hedge, hx, hv, hy⟩ := id hr
  have hsm0 : ∀ {F : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {σ : ℤˣ}, EndLimit F (fun _ => 0) σ →
      EndLimit (fun p => τ • F p) (fun _ => 0) σ := fun h =>
    (h.comp_contDiff (contDiff_const_smul τ)).congr_limit fun s _ => (smul_zero τ).symm
  have hout : ∀ {σ : ℤˣ} {z : X}, r.HasEnd z σ → (addPotential r E τ).HasEnd z σ := fun {σ z} he =>
    FarFloer.Signs.hasEnd_add_potential (T := 0) he rfl rfl
      (hp.mono (FarFloer.Signs.endRegion_subset_triangleStrip σ)) (hsm0 (hE.outer σ))
      fun q _ _ => rfl
  exact ⟨hu, hf, hsm, hp.add (hE.smooth.const_smul τ), hedge, hout hx, hout hv,
    FarFloer.Signs.hasEnd_add_potential (T := 0) hy
      (by unfold cornerRep addPotential StripRep.map; rfl)
      (by unfold cornerRep addPotential StripRep.frame; rfl)
      (FarFloer.Signs.contDiffOn_cornerRep_potential hr (hK.contDiffOn_frameStructure hr))
      (hsm0 hE.corner) fun q _ _ => cornerRep_addPotential τ q⟩

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]

/-- **Adding a field gradually** that dies out is a continuous family. -/
theorem isContinuousTriangleFamily_addPotential :
    IsContinuousTriangleFamily (addPotential r E) (fun _ => K) x y v := by
  obtain ⟨h₁, -, hx, hv, hy, h₂, h₃, h₄⟩ := hK.isContinuousTriangleFamily_const hr
  obtain ⟨-, -, -, hp, -, hx', hv', hy'⟩ := id hr
  have hend : ∀ {R : ℝ → StripRep d X} {q₀ : StripRep d X} {z : X} {σ : ℤˣ}
      {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, q₀.HasEnd z σ → (∀ τ, (R τ).map = q₀.map) →
      (∀ τ, (R τ).frameInChart z = q₀.frameInChart z) →
      (∀ τ q, (R τ).potential q = q₀.potential q + τ • G q) → EndLimit G (fun _ => 0) σ →
      StripRep.HasUniformEnd R z σ := by
    intro R q₀ z σ G he hmap hfr hpot hG
    refine FarFloer.Signs.hasUniformEnd_of_close (FarFloer.Signs.hasUniformEnd_const_of_hasEnd he)
      fun ε hε => ?_
    obtain ⟨l, l', -, -, ⟨N₀, hN₀⟩, hlm, -, -⟩ := he
    obtain ⟨N₁, hN₁⟩ := FloerAnalysis.Orientation.exists_norm_sub_le_of_convergesAtEnd hlm hε
    obtain ⟨N₂, hN₂⟩ := hG.exists_norm_sub_le hε
    refine ⟨max N₀ (max N₁ N₂), fun τ hτ p hps hpR => ?_⟩
    simp only [max_le_iff] at hpR
    rw [hmap τ, hfr τ, hpot, sub_self, norm_zero, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hτ.1]
    refine ⟨hN₀ p hps hpR.1, hN₁ p hps hpR.2.1, hε.le, ?_⟩
    refine (mul_le_of_le_one_left (norm_nonneg _) hτ.2).trans ?_
    simpa using hN₂ p hps hpR.2.2
  have hcr := fun τ => FarFloer.Signs.cornerRep_map_frameInChart_congr K K (r := r)
    (q := addPotential r E τ) rfl rfl y
  refine ⟨h₁, ?_, hend hx' (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (hE.outer (-1)),
    hend hv' (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (hE.outer 1),
    hend hy' (fun τ => (hcr τ).1) (fun τ => (hcr τ).2) cornerRep_addPotential hE.corner, h₂, h₃, h₄⟩
  exact (hp.continuousOn.comp continuous_snd.continuousOn fun a ha => ha.2).add
    (continuousOn_fst.smul (hE.smooth.continuousOn.comp continuous_snd.continuousOn
      fun a ha => ha.2))

end Add

section Same

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X} {x y v : X}
  {ψ : TriangleClass Tα Tβ Tγ x y v} {r r' : StripRep d X}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  (hK : IsTamedTriangleFamily Tα Tβ Tγ K) (hr : IsOverTriangle r K ψ) (hr' : IsOverTriangle r' K ψ)
  (hm : ∀ p ∈ triangleStrip, r'.map p = r.map p)
include hK hr hr' hm

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- **The gap at the middle corner** is, in the coordinates there, that of the representatives
read there. -/
theorem scaleBy_mul_potentialGap {q : ℝ × ℝ} (hq : q ∈ strip) (hq0 : q.2 < 0) :
    scaleBy (starRingEnd ℂ (cornerDerivative q)) (frameStructure r K (cornerPoint q)) *
        potentialGap r r' (frameStructure r' K) (cornerPoint q) =
      potentialGap (cornerRep r K) (cornerRep r' K) (frameStructure r' K ∘ cornerPoint) q := by
  have hp := (FarFloer.Signs.cornerPoint_mem hq hq0).1
  set p := cornerPoint q with hpdef
  set c := cornerDerivative q
  set D := frameChange r' r 0 p
  set C := frameChange r r' 0 p
  set P := fderivWithin ℝ (frameChange r r' 0) strip p (1, 0) with hP
  set T := fderivWithin ℝ (frameChange r r' 0) strip p (0, 1) with hT
  set A := frameStructure r' K p with hA
  have hsq : A * A = -1 := hK.frameStructure_mul_self hr' hp
  have e : ∀ (r r' : StripRep d X), frameChange (cornerRep r K) (cornerRep r' K) 0 =
      frameChange r r' 0 ∘ cornerPoint := fun r r' => by
    simp only [FarFloer.Signs.frameChange_zero_eq]
    rfl
  have hAD : scaleBy (starRingEnd ℂ c) (frameStructure r K p) * D =
      D * scaleBy (starRingEnd ℂ c) A := by
    have e := FarFloer.Signs.frameStructure_mul_frameChange (K := K) (r := r') (r' := r)
      (hm p hp).symm (hr'.2.1 p hp).1 (hr.2.1 p hp).1
    refine ContinuousLinearMap.ext fun w => ?_
    have e' : ∀ z, frameStructure r K p (D z) = D (A z) := DFunLike.congr_fun e
    show scaleBy _ _ (D w) = D (scaleBy _ A w)
    simp only [scaleBy, add_apply, smul_apply, ContinuousLinearMap.id_apply, map_add, map_smul, e']
  have hdiff := FarFloer.Signs.differentiableWithinAt_frameChange hr hr' hm hp
  have h1 : fderivWithin ℝ (frameChange r r' 0 ∘ cornerPoint) strip q (1, 0) =
      c.re • P + c.im • T := by
    rw [FarFloer.Signs.fderivWithin_comp_cornerPoint hq hq0 hdiff]
    simp [c, P, T, p]
  have h2 : fderivWithin ℝ (frameChange r r' 0 ∘ cornerPoint) strip q (0, 1) =
      c.re • T - c.im • P := by
    rw [FarFloer.Signs.fderivWithin_comp_cornerPoint hq hq0 hdiff]
    simp only [c, P, T, p, mul_zero, mul_one, add_zero, zero_sub, neg_smul]
    abel
  simp only [potentialGap, e, h1, h2]
  show _ * (D * (P + (A * T + r'.potential p * C)) - r.potential p) =
    D * (c.re • P + c.im • T + (A * (c.re • T - c.im • P) +
      scaleBy (starRingEnd ℂ c) A * r'.potential p * C)) -
      scaleBy (starRingEnd ℂ c) (frameStructure r K p) * r.potential p
  rw [mul_sub, ← mul_assoc, hAD, mul_assoc, FarFloer.Signs.scaleBy_conj_mul_derivative hsq,
    add_assoc]

/-- **The gap of the potentials dies out** at the three ends. -/
theorem diesOut_potentialGap : DiesOut r K (potentialGap r r' (frameStructure r' K)) := by
  have hm' : ∀ p ∈ triangleStrip, r.map p = r'.map p := fun p hp => (hm p hp).symm
  have hf := FarFloer.Signs.isFramedOn_triangle hr
  have hf' := FarFloer.Signs.isFramedOn_triangle hr'
  obtain ⟨ha, a, hac⟩ := hK.exists_endLimit_frameStructure hr'
  have hC := FarFloer.Signs.contDiffOn_frameChange_zero hf hf' hm
  have hD := FarFloer.Signs.contDiffOn_frameChange_zero hf' hf hm'
  have hd := FarFloer.Signs.contDiffOn_fderivWithin_frameChange hr hr' hm
  refine ⟨(hD.clm_comp ((hd _).add (((hK.contDiffOn_frameStructure hr').clm_comp (hd _)).add
    (hr'.2.2.2.1.clm_comp hC)))).sub hr.2.2.2.1, fun σ => ?_, ?_⟩
  · obtain ⟨a, ha⟩ := ha σ
    have hS := FarFloer.Signs.endRegion_subset_triangleStrip σ
    rcases Int.units_eq_one_or σ with rfl | rfl
    · exact endLimit_potentialGap hS hf hf' hm hr.2.2.2.1 hr'.2.2.2.1 hr.2.2.2.2.2.2.1
        hr'.2.2.2.2.2.2.1 ha
    · exact endLimit_potentialGap hS hf hf' hm hr.2.2.2.1 hr'.2.2.2.1 hr.2.2.2.2.2.1
        hr'.2.2.2.2.2.1 ha
  · have hsub : endRegion (-1) 1 ⊆ endRegion (-1) 0 := fun q hq => ⟨hq.1, by
      have := hq.2
      simp only [mem_ofPred_eq] at this ⊢
      linarith⟩
    refine (endLimit_potentialGap Subset.rfl (FarFloer.Signs.isFramedOn_cornerRep hr)
      (FarFloer.Signs.isFramedOn_cornerRep hr')
      (fun q hq => hm _ (FarFloer.Signs.cornerPoint_mem_of_endRegion hq).1)
      ((FarFloer.Signs.contDiffOn_cornerRep_potential hr
        (hK.contDiffOn_frameStructure hr)).mono hsub)
      ((FarFloer.Signs.contDiffOn_cornerRep_potential hr'
        (hK.contDiffOn_frameStructure hr')).mono hsub) hr.2.2.2.2.2.2.2 hr'.2.2.2.2.2.2.2
      hac).congr (T₀ := 1) fun q hq hT => ?_
    exact scaleBy_mul_potentialGap hK hr hr' hm hq (by simp at hT; linarith)

end Same

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X} {x y v : X}
  {ψ : TriangleClass Tα Tβ Tγ x y v} {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)}
  {sgn sgn' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X → StripRep d X → StripBorder d → ℤ}
  {F : FramedTriple (d := d) Tα Tβ Tγ} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {r r' : StripRep d X} {ε : ℤˣ}

/-- **One ratio along one map.**  Two representatives along one map have the same ratio. -/
theorem IsRatioAt.of_map_eq (ho : IsClassOrientation 𝒦 ψ sgn)
    (ho' : IsClassOrientation 𝒦 ψ sgn') (hF : F.ExtendsLocally)
    (h𝒦 : ∀ K ∈ 𝒦, IsTamedTriangleFamily Tα Tβ Tγ K) (h : IsRatioAt sgn sgn' K r ε) (hK : K ∈ 𝒦)
    (hr : IsOverTriangle r K ψ) (hr' : IsOverTriangle r' K ψ)
    (hm : ∀ p ∈ triangleStrip, r'.map p = r.map p) : IsRatioAt sgn sgn' K r' ε := by
  have hT := h𝒦 K hK
  have hE := diesOut_potentialGap hT hr hr' hm
  set E := potentialGap r r' (frameStructure r' K)
  have h0 : addPotential r E 0 = r := by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun p => ?_)))
    show r.potential p + (0 : ℝ) • E p = r.potential p
    ext w : 1
    simp
  have h1 := (isRatioAt_iff_of_family ho ho' hF h𝒦 (K := fun _ => K) (r := addPotential r E)
    (fun τ _ => ⟨hK, isOverTriangle_addPotential hT hr hE τ⟩) continuousOn_const
    (isContinuousTriangleFamily_addPotential hT hr hE)).1 (h0.symm ▸ h)
  have hr₁ := isOverTriangle_addPotential hT hr hE 1
  obtain ⟨b, hb⟩ := exists_framing hF h𝒦 hK hr₁
  refine h1.reframe ho ho' hK hr₁ hr' hm (fun ξ hξ p hp => ?_) hb
  rw [FarFloer.Signs.reframe_zero_eq, FarFloer.Signs.reframe_zero_eq]
  have e : frameChange (addPotential r E 1) r' 0 = frameChange r r' 0 := by
    simp only [FarFloer.Signs.frameChange_zero_eq]
    rfl
  rw [e]
  refine FarFloer.Signs.triangleFieldOperator_fieldMul hp
    (FarFloer.Signs.differentiableWithinAt_frameChange hr hr' hm hp)
    (FarFloer.Signs.frameStructure_mul_frameChange (hm p hp) (hr.2.1 p hp).1 (hr'.2.1 p hp).1) ?_
    (FarFloer.Signs.differentiableWithinAt_strip hξ.1.2.1 hp)
  show _ = frameChange r r' 0 p * (r.potential p + (1 : ℝ) • E p)
  have hCD := FarFloer.Signs.frameChange_zero_mul (r := r) (r' := r') (hr.2.1 p hp).1
    (hr'.2.1 p hp).2
  have e1 : r.potential p + (1 : ℝ) • E p = frameChange r' r 0 p *
      (fderivWithin ℝ (frameChange r r' 0) strip p (1, 0) +
        (frameStructure r' K p * fderivWithin ℝ (frameChange r r' 0) strip p (0, 1) +
          r'.potential p * frameChange r r' 0 p)) := by
    ext w : 1
    simp [E, potentialGap]
  rw [e1, ← mul_assoc, hCD, one_mul, add_assoc]

end Supplements.TriangleRatio

end
