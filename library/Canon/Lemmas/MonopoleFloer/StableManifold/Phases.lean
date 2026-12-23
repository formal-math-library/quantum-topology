/-
The gauge transformations of a family of paths in Coulomb gauge.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.SmoothFamilies
import Canon.Lemmas.MonopoleFloer.Limits.LineTrajectories
import Canon.Lemmas.MonopoleFloer.StableManifold.Primitive

/-!
# The phases of a family of paths

The function of a triple in Coulomb gauge is the velocity of the phases of the gauge transformations
which lead back to temporal gauge.  The phases of a smooth family of paths are smooth in the
parameter, the time and the point.  If a path converges exponentially at early times, so do its
phases.

## Main results

* `MonopoleFloer.exists_phases`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}

/-- The triple of the function of a triple. -/
theorem coe_sub_pairProjection (v : FrameFields e.isFrame SpinorPair) :
    ⇑(v - pairProjection e v) = extendedSection ((extendedSection.symm ⇑v).1, 0) :=
  (congrArg₂ (· - ·) (extendedSection.apply_symm_apply ⇑v).symm (coe_pairProjection v)).trans
    ((map_sub extendedSection _ _).symm.trans (congrArg extendedSection
      (Prod.ext (sub_zero _) (sub_self _))))

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] {u : (x : Y) → TangentSpace (𝓡 3) x}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}

/-- The function of a triple depends continuously on it in every order. -/
theorem exists_functionPart (hj : IsJetScale hT) (n : ℕ) :
    ∃ L : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
      Completion (FrameFields e.isFrame SpinorPair), ∀ v : FrameFields e.isFrame SpinorPair,
        L (hT.embed n v) = hT.embed n (v - pairProjection e v) := by
  obtain ⟨_, h1, -⟩ := fieldMul_mem_adjointableTerms (e := e) hj
    (Z := fun _ => pairValue) contMDiff_const
  exact ⟨.id ℝ _ - SolvableOperator.scaleMap (h1 n).1, fun v => by
    rw [map_sub]
    exact congrArg (_ - ·) (SolvableOperator.scaleMap_embed (h1 n).1 v)⟩

/-- **The phases of a family of paths** in Coulomb gauge. -/
theorem exists_phases [T2Space Y] [ConnectedSpace Y]
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    {Z : ℝ → ℝ → FrameFields e.isFrame SpinorPair}
    (hZ : ∀ n, ContDiff ℝ ∞ fun p : ℝ × ℝ => hT.embed n (Z p.1 p.2)) :
    ∃ Θ : ℝ → ℝ → Y → ℝ, ContMDiff (𝓘(ℝ, Fin 2 → ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        (fun p : (Fin 2 → ℝ) × Y => Θ (p.1 0) (p.1 1) p.2) ∧ (∀ s y, Θ s 0 y = 0) ∧
      (∀ s t y, HasDerivAt (fun t => Θ s t y) ((extendedSection.symm ⇑(Z s t)).1 y) t) ∧
      ∀ s, (∃ z : FrameFields e.isFrame SpinorPair, (extendedSection.symm ⇑z).1 = 0 ∧ ∀ n, ∃ C,
          ∃ μ > 0, ∀ t ≤ 0, ‖hT.embed n (Z s t) - hT.embed n z‖ ≤ C * Real.exp (μ * t)) →
        ∃ f, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ TendsSmoothly e.toFun atBot (Θ s) f := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  have hcore := hasSmoothCore_freeOperator hu hu0 hn hT
  choose L hL using exists_functionPart (e := e) hj
  set w : ℝ → ℝ → FrameFields e.isFrame SpinorPair := fun s t => Z s t - pairProjection e (Z s t)
  have hw (n : ℕ) : ContDiff ℝ ∞ fun p : ℝ × ℝ => hT.embed n (w p.1 p.2) := by
    simp only [w, ← hL]
    exact (L n).contDiff.comp (hZ n)
  have hws (n : ℕ) (s : ℝ) : Continuous fun t => hT.embed n (w s t) :=
    Continuous.uncurry_left (f := fun s t => hT.embed n (w s t)) s (hw n).continuous
  obtain ⟨P, hP, hPe⟩ := exists_familyPrimitive hcore (w := fun p : ℝ × ℝ => w p.1 p.2) hw
  have hp : ContDiff ℝ ∞ fun x : Fin 2 → ℝ => (x 0, x 1) :=
    (contDiff_apply ℝ ℝ 0).prodMk (contDiff_apply ℝ ℝ 1)
  have hPs := contMDiff_of_contDiff_embed hj hcore (z := fun x : Fin 2 → ℝ => P (x 0, x 1))
    fun n => (hP n).comp hp
  have hPt (s : ℝ) : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(P (s, t)) := by
    have h1 : ContDiff ℝ ∞ fun t : ℝ => ![s, t] := contDiff_pi.2 fun i => by
      fin_cases i <;> [exact contDiff_const; exact contDiff_id]
    exact hPs.comp ((h1.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  refine ⟨fun s t => (extendedSection.symm ⇑(P (s, t))).1, contDiff_fst.contMDiff.comp
    (extendedValue.symm.contDiff.contMDiff.comp hPs), fun s y => ?_, fun s t y => ?_,
      fun s ⟨z, hz0, hz⟩ => ?_⟩
  · have h1 : P (s, 0) = 0 := hT.embed_injective 0 (by simp [hPe])
    beta_reduce
    rw [h1]
    exact congrFun (congrArg Prod.fst (map_zero extendedSection.symm)) y
  · have h2 : HasDerivAt (fun t => ∫ r in (0 : ℝ)..t, hT.embed 0 (w s r)) (hT.embed 0 (w s t)) t :=
      ((hws 0 s).integral_hasStrictDerivAt 0 t).hasDerivAt
    rw [show (fun t => ∫ r in (0 : ℝ)..t, hT.embed 0 (w s r)) = fun t => hT.embed 0 (P (s, t)) from
      funext fun t => (hPe 0 (s, t)).symm] at h2
    simp only [SolvableOperator.embed_zero] at h2
    have h3 := (hasDerivAt_components (hj.hasDerivAt_of_coe (hPt s) h2 y)).1
    rwa [coe_sub_pairProjection, LinearEquiv.symm_apply_apply] at h3
  · have h1 (n : ℕ) : L n (hT.embed n z) = 0 := by
      have h1 : z - pairProjection e z = 0 := FrameFields.ext' (by
        rw [coe_sub_pairProjection, hz0]
        exact map_zero extendedSection)
      rw [hL, h1, map_zero]
    obtain ⟨x, hx⟩ := exists_tendsto_atBot_of_integrableOn hcore (w := w s) (fun n => by
      obtain ⟨C, μ, hμ, hC⟩ := hz n
      refine ((integrableOn_exp_mul_Iic hμ 0).const_mul (‖L n‖ * C)).mono'
        (hws n s).aestronglyMeasurable
          ((ae_restrict_iff' measurableSet_Iic).2 (.of_forall fun t ht => ?_))
      rw [mul_assoc, ← hL, ← sub_zero (L n _), ← h1 n, ← map_sub]
      exact (L n).le_opNorm_of_le (hC t ht)) fun n t => hPe n (s, t)
    exact ⟨_, (isSmoothExtended_symm x.contMDiff).1,
      (tendsSmoothly_triple (hj.tendsSmoothly hx)).1⟩

end MonopoleFloer
