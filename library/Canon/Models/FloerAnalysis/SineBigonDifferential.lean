/-
The hat differential of the meridian and the sine wave with one free bigon.
-/
import Canon.Models.FloerAnalysis.SineBigonChart
import Canon.FloerAnalysis.HatComplex
import Canon.Lemmas.FloerAnalysis.HAT.Conclusion
import Canon.Lemmas.FloerAnalysis.HAT.Differential
import Canon.Lemmas.FloerAnalysis.NICE.ModelEmbedded

/-!
# A hat differential that is not zero

For the complex structure the classes from the angle `0` to the angle `π` that avoid the
basepoint and have a holomorphic disk reduce to the class of the free bigon, and by the Riemann
mapping theorem and the uniqueness of the disks of a bigon it has one disk up to translation.

## Main results

* `FloerAnalysis.SineBigon.hatDifferential_startGenerator_finishGenerator`: the coefficient is
  one.
-/

noncomputable section

namespace FloerAnalysis

namespace SineBigon

open Complex Metric Set Filter Topology HeegaardFloer HeegaardFloer.ModelDisk
open HeegaardFloer.PlaneModel
open scoped Manifold ContDiff Real

/-- The class of the bigon has Maslov index one and no other. -/
theorem isMaslovIndex_bigonClass_iff (μ : ℤ) :
    IsMaslovIndex (range ∘ diagram.lower) (range ∘ diagram.upper) bigonClass μ ↔ μ = 1 := by
  have h1 : IsMaslovIndex (range ∘ diagram.lower) (range ∘ diagram.upper) bigonClass 1 := by
    have hstart : start = fun _ => AngleTorus.mk (Circle.exp 0) 1 := by
      funext k
      simp [start]
    set Φ : (Fin 1 → AngleTorus) ≃ₘ^1⟮𝓘(ℂ, Fin 1 → ℂ), 𝓘(ℂ, Fin 1 → ℂ)⟯
        SymmetricProductSpace AngleTorus 1 :=
      ⟨TorusModel.symmDiffeomorph.toEquiv, TorusModel.symmDiffeomorph.contMDiff.of_le le_top,
        TorusModel.symmDiffeomorph.symm.contMDiff.of_le le_top⟩
    let ψ : WhitneyClass
        (torus.model (fun p : Fin 1 → AngleTorus => p) fun k => range (TorusSlopes.flat k))
        (torus.model (fun p : Fin 1 → AngleTorus => p) fun k => range (wave 1 k))
        (fun _ => AngleTorus.mk (Circle.exp 0) 1) finish :=
      Quot.mk _ ⟨bigon 1, hstart ▸ isWhitneyDisk_bigon 1⟩
    exact (MaslovTransport.hasClassMaslovIndex_classEquiv_iff Φ (fun _ => rfl) _ _ ψ 1).2
      ⟨bigon 1, hstart ▸ isWhitneyDisk_bigon 1, rfl, hstart ▸ hasMaslovIndex_bigon one_pos⟩
  exact ⟨fun h => FloerAnalysis.isMaslovIndex_unique (D := diagram) (x := startGenerator)
    (y := finishGenerator) h h1,
    fun h => h ▸ h1⟩

/-- The basepoint is off the curves. -/
theorem lowerPoint_mem_offCurves :
    lowerPoint ∈ offCurves (range ∘ TorusSlopes.flat) (range ∘ wave 1) := diagram.w_notMem 0

/-- The class of the bigon has multiplicity zero at the basepoint and no other. -/
theorem hasClassMultiplicity_bigonClass_iff (n : ℤ) :
    HasClassMultiplicity SymmetricProductSpace.mk (range ∘ TorusSlopes.flat) (range ∘ wave 1)
      lowerPoint bigonClass n ↔ n = 0 := by
  obtain ⟨f, hf, -, hf₀⟩ := exists_domain
  have h := hf lowerPoint lowerPoint_mem_offCurves n
  rwa [hf₀ _ lowerPoint_mem_offCurves lowerPoint_notMem] at h

/-- A class with a holomorphic disk and multiplicity zero at the basepoint is the class of the
bigon. -/
theorem eq_bigonClass_of_mem_unparametrizedModuli
    {ψ : WhitneyClass (torus (range ∘ TorusSlopes.flat)) (torus (range ∘ wave 1))
      startGenerator.1 finishGenerator.1}
    (h0 : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ TorusSlopes.flat) (range ∘ wave 1)
      lowerPoint ψ 0)
    {O : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)}
    (hO : O ∈ unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) StandardDisk.smulI
      (torus (range ∘ TorusSlopes.flat)) (torus (range ∘ wave 1)) startGenerator.1 finishGenerator.1
      ψ) :
    ψ = bigonClass := by
  obtain ⟨v, ⟨-, hW, rfl, hv⟩, -⟩ := hO
  refine eq_bigonClass_of_forall_ne hW fun z hz => ?_
  refine (NICE.hasClassMultiplicity_zero_iff hv hW lowerPoint_mem_offCurves).1 h0 z ?_
  rw [hz]
  exact SymmetricProductSpace.mem_points_mk.2 ⟨0, rfl⟩

/-- On the first arc the bigon follows the meridian. -/
theorem shape_mem_flat {ζ : ℂ} (hζ : ζ ∈ NICE.arc (-(π / 2)) (π / 2)) :
    shape ζ ∈ range (TorusSlopes.flat 0) := by
  obtain ⟨t, ht, rfl⟩ := hζ
  refine mem_range_flat.2 ?_
  rw [shape_eq]
  show Circle.exp (height (circlePt t : ℂ)) = 1
  rw [(height_of_norm_eq_one (norm_circlePt t)).1
    (by rw [re_circlePt]; exact cos_nonneg_of_mem ht), Circle.exp_zero]

/-- On the second arc the bigon follows the wave. -/
theorem shape_mem_wave {ζ : ℂ}
    (hζ : ζ ∈ NICE.arc (π / 2) (-(π / 2) + 2 * π)) :
    shape ζ ∈ range (wave 1 0) := by
  obtain ⟨t, ht, rfl⟩ := hζ
  rw [show -(π / 2) + 2 * π = 3 * π / 2 by ring] at ht
  refine mem_range_wave.2 ?_
  rw [shape_eq]
  show Circle.exp (height (circlePt t : ℂ)) =
    Circle.exp ((Circle.exp (angle (circlePt t : ℂ)) : ℂ).im)
  rw [(height_of_norm_eq_one (norm_circlePt t)).2
    (by rw [re_circlePt]; exact cos_nonpos_of_mem ht), Circle.coe_exp,
    Complex.exp_ofReal_mul_I_im]

/-- The moduli of the bigon class modulo translation are one point. -/
theorem ncard_unparametrizedModuli_bigonClass :
    (unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) StandardDisk.smulI
      (torus (range ∘ TorusSlopes.flat)) (torus (range ∘ wave 1)) startGenerator.1 finishGenerator.1
      bigonClass).ncard = 1 := by
  obtain ⟨f, hf, hf₁, hf₀⟩ := exists_domain
  obtain ⟨C, hK, hU, hS⟩ := exists_shapeChart
  have hp : NICE.IsParametrisationOf C shape :=
    ⟨continuousOn_shape, injOn_shape, hK.image_eq, hS.image_eq⟩
  set P := Cells.cellPair diagram
  have harc : ∀ {ξ : ℂ}, ‖ξ‖ = 1 → 0 ≤ ξ.re →
      ξ ∈ NICE.arc (-(π / 2)) (π / 2) := fun {ξ} h h' => by
    obtain ⟨t, ht, he⟩ := exists_circlePt_of_re_nonneg
      (z := ⟨ξ, mem_closedBall_zero_iff.2 h.le⟩) h h'
    exact ⟨t, ht, congrArg Subtype.val he⟩
  have harc' : ∀ {ξ : ℂ}, ‖ξ‖ = 1 → ξ.re ≤ 0 →
      ξ ∈ NICE.arc (π / 2) (-(π / 2) + 2 * π) := fun {ξ} h h' => by
    obtain ⟨t, ht, he⟩ := exists_circlePt_of_re_nonpos
      (z := ⟨ξ, mem_closedBall_zero_iff.2 h.le⟩) h h'
    exact ⟨t, by rw [show -(π / 2) + 2 * π = 3 * π / 2 by ring]; exact ht,
      congrArg Subtype.val he⟩
  have hx : SymmetricProductSpace.points startGenerator.1 =
      shape (circlePt (-(π / 2)) : ℂ) ::ₘ 0 := by
    rw [← isWhitneyDisk_bigonDisk.1 _ coe_circlePt_neg_pi_div_two, bigonDisk_eq]
    simp [SymmetricProductSpace.points_mk]
  have hy : SymmetricProductSpace.points finishGenerator.1 =
      shape (circlePt (π / 2) : ℂ) ::ₘ 0 := by
    rw [← isWhitneyDisk_bigonDisk.2.1 _ coe_circlePt_pi_div_two, bigonDisk_eq]
    simp [SymmetricProductSpace.points_mk]
  obtain ⟨M, rfl⟩ := NICE.exists_bigonModel P hp (x := startGenerator.1) (y := finishGenerator.1)
    startGenerator.2 finishGenerator.2 hf hf₁ hf₀
    (t₀ := -(π / 2)) (t₁ := π / 2) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (R := 0) (by simp) hx hy (i := 0) (j := 0) (fun ζ hζ => shape_mem_flat hζ)
    (fun ζ hζ => shape_mem_wave hζ)
    (fun ζ _ => eventually_nhdsWithin_of_forall fun ξ hξ h => by
      obtain ⟨h1, h2⟩ := re_nonneg_of_mem_flat (k := 0) (mem_closedBall_zero_iff.1 hξ) h
      exact harc h1 h2)
    (fun ζ _ => eventually_nhdsWithin_of_forall fun ξ hξ h => by
      obtain ⟨h1, h2⟩ := re_nonpos_of_mem_wave (k := 0) (mem_closedBall_zero_iff.1 hξ) h
      exact harc' h1 h2)
  obtain ⟨u, hW, -, -, hO, -⟩ := NICE.exists_singleton_bigon M
    (NICE.isClosed_circles P false) (NICE.isClosed_circles P true)
    (NICE.pairwise_disjoint_circles P false) (NICE.pairwise_disjoint_circles P true)
    (Cells.CurvePair.dense_off (P := P))
    (fun p hp hpU => hf₁ p hp (hU.image_eq ▸ hpU))
    (fun p hp hpK => hf₀ p hp (hK.image_eq ▸ hpK))
  rw [Set.ncard_eq_one]
  refine ⟨{v | IsTranslate u v}, Subset.antisymm ?_ ?_⟩
  · intro O hO'
    rw [← hO]
    exact mem_iUnion₂.2 ⟨bigonClass, hf, hO'⟩
  · intro O hO'
    rw [← hO] at hO'
    obtain ⟨ψ, hψ, hO''⟩ := mem_iUnion₂.1 hO'
    have h0 := (hψ lowerPoint lowerPoint_mem_offCurves 0).2
      (hf₀ _ lowerPoint_mem_offCurves lowerPoint_notMem).symm
    exact eq_bigonClass_of_mem_unparametrizedModuli h0 hO'' ▸ hO''

/-- **A coefficient one.** For the complex structure the hat differential of the diagram sends the
generator at the angle `0` to the generator at the angle `π` with coefficient one. -/
theorem hatDifferential_startGenerator_finishGenerator :
    diagram.hatDifferential
      (complexStructurePath (SymmetricProductSpace diagram.Surface diagram.d))
      (Finsupp.single startGenerator 1) finishGenerator = 1 := by
  classical
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ diagram.lower) ∩
      torus.model SymmetricProductSpace.mk (range ∘ diagram.upper)) := diagram.finite_generator
  refine (HatDifferential.single_apply startGenerator finishGenerator).trans ?_
  unfold diskCount
  refine (finsum_eq_single _ bigonClass fun ψ hψ => ?_).trans ?_
  swap
  · rw [if_pos ⟨(isMaslovIndex_bigonClass_iff 1).2 rfl,
      fun μ h => (isMaslovIndex_bigonClass_iff μ).1 h,
      fun _ n => hasClassMultiplicity_bigonClass_iff n⟩]
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 2) ncard_unparametrizedModuli_bigonClass
  · split_ifs with h
    · exact (congrArg (fun s : Set _ => ((s.ncard : ℕ) : ZMod 2))
        (Set.eq_empty_of_forall_notMem fun O hO => hψ
          (eq_bigonClass_of_mem_unparametrizedModuli ((h.2.2 0 0).2 rfl) hO))).trans (by simp)
    · rfl

end SineBigon

end FloerAnalysis
