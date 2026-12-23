/-
The potential of a constant disc on the strip.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.ConstantDiscs
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.StaticRep
import Canon.Lemmas.FloerAnalysis.SquareStrip.FrameEnds
import Canon.Lemmas.FloerAnalysis.TR.DiagramFacts
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PotentialTerms
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WideFrame
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WidePotential
import Canon.Lemmas.Analysis.Calculus.EndomorphismProduct
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FloerAnalysis.SquareStrip.FrameSigns
import Canon.Lemmas.FloerAnalysis.SquareStrip.CoherentSigns

/-!
# The potential of a constant disc

A common point of the two tori is a constant disc. In the frame of a label its potential does not
depend on the time, and it is the potential of this label.

## Main results

* `SeibergWitten.HeegaardPlug.IsCornerFrame.gaugePotential_eq`: the potential of a constant disc.
* `SeibergWitten.HeegaardPlug.IsCornerFrame.exists_potential`: the potential of a label as a bounded
  function on the strip, and the one on the wide strip near it.
-/

open Complex FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.Orientation FloerAnalysis.TR
open HeegaardFloer Set
open scoped BoundedContinuousFunction ContDiff ENNReal

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {g : ℕ} {a b : Fin g → Circle → S} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : S}
  {F : FramedTori (d := g) (torus (range ∘ a)) (torus (range ∘ b))}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {δ ℓ : ℝ}
  {Γ : SymmetricProductSpace S g → ℤ → ℝ → ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
  {x : SymmetricProductSpace S g}

/-- The potential that a frame with rotations gives. -/
theorem inverse_mul_derivWithin_frame {K : (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} (hK : IsUnit K)
    (c : Fin g → ℝ) {l : ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} (hl : ContDiffOn ℝ ∞ l (Icc 0 1))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hls : IsUnit (l s)) :
    Ring.inverse (K * endRotation c s * l s) *
      derivWithin (fun s => K * endRotation c s * l s) (Icc 0 1) s = frameEnd l c s := by
  let B (s : ℝ) := K * endRotation c s
  have hB : IsUnit (B s) := hK.mul (isUnit_endRotation _ _)
  have hBd : ContDiffOn ℝ ∞ B (Icc 0 1) :=
    contDiffOn_const.clm_mul (contDiff_endRotation _).contDiffOn
  have h1 := inverse_mul_derivWithin_rotation hK c hs
  have h2 : derivWithin (fun s => B s * l s) (Icc 0 1) s =
      derivWithin B (Icc 0 1) s * l s + B s * derivWithin l (Icc 0 1) s :=
    derivWithin_fun_mul ((hBd s hs).differentiableWithinAt (by simp))
      ((hl s hs).differentiableWithinAt (by simp))
  have h3 : Ring.inverse (B s * l s) = Ring.inverse (l s) * Ring.inverse (B s) := by
    refine left_inv_eq_right_inv (Ring.inverse_mul_cancel _ (hB.mul hls)) ?_
    rw [mul_assoc, Ring.mul_inverse_cancel_left _ _ hls, Ring.mul_inverse_cancel _ hB]
  change Ring.inverse (B s * l s) * derivWithin (fun s => B s * l s) (Icc 0 1) s = _
  rw [h2, h3, mul_assoc, mul_add, ← mul_assoc _ _ (l s), h1, Ring.inverse_mul_cancel_left _ _ hB,
    add_comm]
  rfl

/-- **The potential of a constant disc** in the frame of a label. -/
theorem IsCornerFrame.gaugePotential_eq (hΓ : IsCornerFrame F P ν δ ℓ Γ)
    {D : RegularDisc p a b s x x (.const _ x) 0} {X : Fin g ⊕ Fin g → ℂ → ℂ} {ℓ' : ℝ}
    {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} (hG : IsWideFrame D P ν X ℓ' G) {k : ℤ}
    (hGE : ∀ q ∈ strip, ∀ v, GLUB.fibreDeriv D.chart (q, CR.rep D.curve q) (G q v) =
      F.frameβ x (endRotation (shiftEnd k (F.angle x)) q.1 (Γ x k 1 q.1 v))) {q : ℝ × ℝ}
    (hq : q ∈ strip) :
    gaugePotential (Transverse.chartRep D.chart (complexStructurePath _) (CR.rep D.curve)) G q =
      frameEnd (Γ x k 1) (shiftEnd k (F.angle x)) q.1 := by
  have hr := D.isOver_chartRep
  have hx := (mem_inter_of_isOver hr).1
  have hW := hΓ.isFramePath hx k
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  let l := Γ x k 1
  let a' := shiftEnd k (F.angle x)
  have hl : ContDiffOn ℝ ∞ l (Icc 0 1) := (hW.left 1 h1m).contDiffOn_limit
  have hlu (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : IsUnit (l s) := (hW.isUnit_end 1 h1m s hs).1
  -- the frame at the corner
  have hF : IsUnit ((F.frameβ x).restrictScalars ℝ) :=
    ContinuousLinearMap.isUnit_iff_bijective.2 (F.bijective_β x hx.2)
  have hBd : ContDiffOn ℝ ∞ (fun s => (F.frameβ x).restrictScalars ℝ * endRotation a' s)
      (Icc 0 1) := contDiffOn_const.clm_mul (contDiff_endRotation _).contDiffOn
  have h1 : EqOn (gaugePotential (Transverse.chartRep D.chart (complexStructurePath _)
      (CR.rep D.curve)) G) (fun q => frameEnd l a' q.1) openStrip := fun q hq => by
    refine (gaugePotential_const D.isDiscChart D.isHolomorphicDisk D.isSectionOf hG.contDiffOn
      (fun _ => hG.bijective) (fun _ => hG.smul_I) (hBd.clm_mul hl) hGE hq).trans
        (Eq.trans ?_ (inverse_mul_derivWithin_frame hF a' hl (Ioo_subset_Icc_self hq.1)
          (hlu _ (Ioo_subset_Icc_self hq.1))))
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hq.1.1 hq.1.2)]
  -- up to the edges
  refine h1.of_subset_closure (t := strip) ?_ ?_ (fun q hq => ⟨Ioo_subset_Icc_self hq.1, hq.2⟩)
    closure_openStrip.ge hq
  · have hd := hG.contDiffOn.fderivWithin TR.uniqueDiffOn_strip (m := ∞) le_rfl
    exact ((contDiffOn_inverse hG.contDiffOn fun q hq =>
      ContinuousLinearMap.isUnit_iff_bijective.2 (hG.bijective hq)).clm_mul
      (((hd.clm_apply contDiffOn_const).add ((contDiffOn_frameStructure hr).clm_mul
        (hd.clm_apply contDiffOn_const))).add (hr.2.2.2.1.clm_mul hG.contDiffOn))).continuousOn
  · have h2 : ContDiffOn ℝ ∞ (frameEnd l a') (Icc 0 1) :=
      (contDiffOn_inverse hl hlu).clm_mul
        ((hl.derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).add (contDiffOn_const.clm_mul hl))
    exact h2.continuousOn.comp continuousOn_fst fun q hq => hq.1

/-- **The potential of a label** as a bounded function on the strip, and the one on the wide strip
near it. Its terms are the one of the label. -/
theorem IsCornerFrame.exists_potential (hΓ : IsCornerFrame F P ν δ ℓ Γ)
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) {k : ℤ}
    {β : IntervalFunctions g 0 1 →L[ℝ] IntervalFunctions g 0 1}
    (hβ : IsSliceTerm (frameEnd (Γ x k 1) (shiftEnd k (F.angle x))) β) :
    let e := PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin g => ℂ
    ∃ Q : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g),
      pageStripTerm 0 1 Q = .const ℝ β ∧
      ∀ ε > 0, ∃ μ₀ > 0, ∀ μ ∈ Ioc 0 μ₀, ∀ c ∈ Icc (1 / 2 : ℝ) 1,
        ∃ S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g), ‖S - Q‖ ≤ ε ∧
          let k' := (c + 2 * μ) / c
          ∀ q ∈ strip, S q = (-(I / k')) • e.symm.toContinuousLinearMap.comp
            ((frameEnd (Γ x k 1) (shiftEnd k (F.angle x)) ((q.1 - -μ / c) / k')).comp
              e.toContinuousLinearMap) := by
  intro e
  have hW := hΓ.isFramePath hx k
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hl : ContDiffOn ℝ ∞ (Γ x k 1) (Icc 0 1) := (hW.left 1 h1m).contDiffOn_limit
  have hlu (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : IsUnit (Γ x k 1 s) := (hW.isUnit_end 1 h1m s hs).1
  let A := frameEnd (Γ x k 1) (shiftEnd k (F.angle x))
  have hA : ContDiffOn ℝ ∞ A (Icc 0 1) :=
    (contDiffOn_inverse hl hlu).clm_mul ((hl.derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).add
      (contDiffOn_const.clm_mul hl))
  -- a strip with this potential
  let r : StripRep g (SymmetricProductSpace S g) := (fun _ => x, 0, 0, fun q => A q.1)
  have hr : gaugePotential r (fun _ => 1) = fun q => A q.1 := by
    funext q
    simp only [gaugePotential, fderivWithin_fun_const, Ring.inverse_one]
    ext v : 1
    simp [StripRep.potential, r]
  have hE (σ : ℤˣ) : EndLimit (gaugePotential r fun _ => 1) A σ := hr ▸ EndLimit.of_fst hA σ
  obtain ⟨Q, hQ, hQ'⟩ := exists_potential_of_endLimit (r := r) (G := fun _ => 1)
    (hr ▸ hA.comp contDiffOn_fst fun q hq => hq.1) (hE (-1)) (hE 1)
  refine ⟨Q, BoundedContinuousFunction.ext fun t => IsSliceTerm.eq
    (isSliceTerm_pageStripTerm hQ t) hβ fun s _ => congrFun hr (s, t), fun ε hε => ?_⟩
  obtain ⟨μ₀, hμ₀, hS⟩ := hQ' ε hε
  refine ⟨μ₀, hμ₀, fun μ hμ c hc => ?_⟩
  obtain ⟨S, hS, hSQ⟩ := hS μ hμ c hc
  refine ⟨S, hSQ, fun q hq => (hS q hq).trans ?_⟩
  rw [widePotential, hr]
  simp [e, A]

end SeibergWitten.HeegaardPlug
