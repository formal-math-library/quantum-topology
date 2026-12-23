/-
Centred decompositions from presented centred families.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Centred.Algebras
import Canon.Lemmas.QuantumGroup.Positivity.Centred.LineMatrix
import Canon.Lemmas.QuantumGroup.Positivity.Centred.Reduction

/-!
# Centred decompositions from presented families

When retracts are presented word by word by copies of the line modules, a centred family that
refines the retracts and has symmetric centres in a small range descends to the line modules and
gives a centred decomposition of the weight.

## Main results

* `QuantumGroup.PositivityRoute.hasCentredDecomposition_of_presentation`
-/

open Finset Module HodgeRiemann

noncomputable section

namespace QuantumGroup.PositivityRoute

variable {I : Type} [Fintype I] [LinearOrder I] {C : CartanDatum I} {ν : I → ℕ}

/-- The projections of the line modules on the words commute with the operators. -/
theorem single_comp_proj_mem_commutant [DecidableEq (Word ν)] (w : Word ν) :
    LinearMap.single ℝ (fun v => LineQuotient C v) w ∘ₗ LinearMap.proj w ∈
      commutant (lineOperator C ν) := by
  refine Subalgebra.mem_centralizer_iff ℝ |>.2 ?_
  rintro _ ⟨o, rfl⟩
  refine LinearMap.ext fun x => funext fun v => ?_
  by_cases hv : v = w
  · subst hv
    simp [lineOperator]
  · simp [lineOperator, Pi.single_eq_of_ne hv]

variable (C) in
/-- The projection of the line modules on a word. -/
def lineFactor [DecidableEq (Word ν)] (w : Word ν) : commutant (lineOperator C ν) :=
  ⟨_, single_comp_proj_mem_commutant w⟩

theorem lineFactor_apply [DecidableEq (Word ν)] (w : Word ν) (x : LineModules C ν) :
    (lineFactor C w : End ℝ (LineModules C ν)) x = Pi.single w (x w) := rfl

theorem lineFactor_mem [DecidableEq (Word ν)] (d₀ : ℤ) (w : Word ν) :
    lineFactor C w ∈ commutantDegree (lineOperator C ν) (lineWeights C ν d₀) 0 :=
  mem_commutantDegree.2 fun y x hx => by
    rw [add_zero, lineFactor_apply]
    refine (mem_lineWeights_iff C).2 fun v => ?_
    by_cases hv : v = w
    · subst hv
      rw [Pi.single_eq_same]
      exact (mem_lineWeights_iff C).1 hx v
    · exact Or.inl (Pi.single_eq_of_ne hv _)

theorem completeOrthogonalIdempotents_lineFactor [Fintype (Word ν)] [DecidableEq (Word ν)] :
    CompleteOrthogonalIdempotents (lineFactor C (ν := ν)) := by
  refine ⟨⟨fun w => Subtype.ext (LinearMap.ext fun x => ?_),
    fun v w hvw => Subtype.ext (LinearMap.ext fun x => ?_)⟩,
    Subtype.ext (LinearMap.ext fun x => ?_)⟩
  · simp [lineFactor_apply]
  · simp [lineFactor_apply, Pi.single_eq_of_ne hvw]
  · rw [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
    simp only [lineFactor_apply, Finset.univ_sum_single]
    rfl

/-- The matrix of a projection at `h = 0` is the diagonal idempotent. -/
theorem lineMatrix_lineFactor (w : Word ν) :
    lineMatrix C ν (lineFactor C w) = Matrix.single w w 1 :=
  Matrix.ext fun i j => LinearMap.ext fun a => by
    rw [lineMatrix_apply, lineEntry_apply, lineFactor_apply, Matrix.single_apply]
    by_cases hi : i = w
    · subst hi
      rw [Pi.single_eq_same]
      by_cases hj : j = i
      · subst hj
        rw [Pi.single_eq_same, lineReduce_lineClass, Polynomial.coeff_C_zero, if_pos ⟨rfl, rfl⟩]
        rfl
      · rw [Pi.single_eq_of_ne (Ne.symm hj), map_zero, if_neg fun h => hj h.2.symm]
        rfl
    · rw [Pi.single_eq_of_ne hi, map_zero, if_neg fun h => hi h.1.symm]
      rfl

variable {A : Word ν → Type} [∀ w, CommRing (A w)] [∀ w, Algebra ℝ (A w)]
  {L : ∀ w, LefschetzAlgebra (A w)} {Λ : Type} [CommRing Λ] [Algebra ℝ Λ]
  {ψ : ∀ w, Λ →ₐ[ℝ] A w} {p : ∀ w, End ℝ (A w)}

/-- A presented centred family with symmetric centres in a small range gives a centred
decomposition. -/
theorem hasCentredDecomposition_of_presentation [Fintype (Word ν)] [DecidableEq (Word ν)]
    {J β : Type} [Fintype J] [DecidableEq J] {d₀ : ℤ} {Ψ : (J → LineModules C ν) →ₗ[ℝ] Retract p}
    {N : Submodule ℝ (LineModules C ν)} {k : J → ℤ} {j₀ : J}
    {S₀ : Set (Option (symmetricPart ν))} {b : β → LineModules C ν} {gen top D : ℤ}
    (hP : Presentation (lineOperator C ν) (lineWeights C ν d₀) (retractMul ψ p) (retractWeights L p)
      Ψ N k j₀ S₀ b gen top)
    (hΦ : ∀ w, ∃ Φ : (J → LineQuotient C w) →ₗ[ℝ] A w,
      ∀ m, ((Ψ m w : LinearMap.range (p w)) : A w) = Φ fun j => m j w)
    (hD : 0 ≤ D) (htop : gen + 2 + D < top)
    {ι : Type} [Fintype ι] {pk : ι → Word ν} {z : ι → ℤ} {g : ι → commutant (retractMul ψ p)}
    (hg : IsCentredFamily (commutantDegree (retractMul ψ p) (retractWeights L p)) g z)
    (hc : CompleteOrthogonalIdempotents g) (hne : ∀ a, g a ≠ 0)
    (hfib : ∀ w, ((∑ a with pk a = w, g a : commutant (retractMul ψ p)) : End ℝ (Retract p)) =
      retractFactor p w)
    (hsymm : HasSymmetricCentres (commutantDegree (retractMul ψ p) (retractWeights L p)) g z pk)
    (hz : ∀ a a', z a - z a' ≤ D) : HasCentredDecomposition C ν := by
  obtain ⟨f, cl, hext, hf⟩ := hP.exists_isPositiveExtension hD htop
  have hω : ∀ w, f (lineFactor C w) = ∑ a with pk a = w, g a := fun w => by
    refine Subtype.ext (LinearMap.ext fun q => ?_)
    obtain ⟨m, rfl⟩ := hP.surjective q
    rw [hfib, hf]
    funext v
    refine Subtype.ext ?_
    obtain ⟨Φ, hΦv⟩ := hΦ v
    rw [hΦv]
    by_cases hv : v = w
    · subst hv
      simp only [lineFactor_apply, Pi.single_eq_same, ← hΦv]
      simp [retractFactor]
    · simp only [lineFactor_apply, Pi.single_eq_of_ne hv]
      rw [show (fun _ : J => (0 : LineQuotient C v)) = 0 from rfl, map_zero]
      simp [retractFactor, Pi.single_eq_of_ne hv]
  obtain ⟨ε, hε, hεc, hεfib, hlink⟩ := hext.exists_isCentredFamily hg hc (lineFactor_mem d₀)
    completeOrthogonalIdempotents_lineFactor pk (fun w => (hω w).symm) hz
  have hεne : ∀ a, ε a ≠ 0 := fun a h0 => by
    obtain ⟨x, hx, hxfix, hx0⟩ := (hlink a a).2
      ⟨g a, by simpa using hg.mem_zero a, by rw [(hg.idem a).eq, (hg.idem a).eq], hne a⟩
    rw [h0, mul_zero] at hxfix
    exact hx0 hxfix.symm
  refine hasCentredDecomposition_of_lineFamily pk z ε hε hεc hεne
    (fun w => (congrArg _ (by convert hεfib w)).trans (lineMatrix_lineFactor w)) fun w i s => ?_
  simp only [hlink]
  exact hsymm w i s

end QuantumGroup.PositivityRoute
