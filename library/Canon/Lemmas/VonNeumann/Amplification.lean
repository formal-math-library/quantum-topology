import Canon.Lemmas.VonNeumann.UltrastrongDensity
import Canon.Subfactor.Factor

/-!
# The amplification of a von Neumann algebra to a square-summable sum of copies

For a von Neumann algebra `R` on `H` and a nonempty index type `ι`, the operators `x ⊕ x ⊕ ⋯`
with `x` in `R` form a von Neumann algebra on `ℓ²(ι, H)`, which is a factor when `R` is one.

## Main results

* `Bicommutant.exists_mem_ampCLM_eq`: an operator of the bicommutant of the amplified algebra is
  the amplification of an operator of `R`.
* `VonNeumannAlgebra.amplification`: the amplified von Neumann algebra.
* `VonNeumannAlgebra.IsFactorB.amplification`: the amplification of a factor is a factor.
-/

open scoped InnerProductSpace

namespace Bicommutant

variable {ι : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- The matrix unit `e i j ⊗ y` of `ℓ²(ι, H)` sends a family `v` to the family concentrated at
`i` with value `y (v j)`. -/
private theorem matrixUnit_apply [DecidableEq ι] (y : H →L[ℂ] H) (i j : ι)
    (v : lp (fun _ : ι => H) 2) :
    (lp.singleContinuousLinearMap ℂ (fun _ : ι => H) 2 i).comp
      (y.comp (lp.evalCLM ℂ (fun _ : ι => H) 2 j)) v = lp.single 2 i (y (v j)) := rfl

omit [CompleteSpace H] in
/-- The amplification is injective when there is at least one copy. -/
theorem ampCLM_injective [Nonempty ι] {x y : H →L[ℂ] H}
    (h : (VonNeumannAlgebra.ampCLM x : lp (fun _ : ι => H) 2 →L[ℂ] lp (fun _ : ι => H) 2) =
      VonNeumannAlgebra.ampCLM y) : x = y := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  ext w
  have h1 := congrArg (fun v : lp (fun _ : ι => H) 2 => v i)
    (congrArg (fun T : lp (fun _ : ι => H) 2 →L[ℂ] lp (fun _ : ι => H) 2 =>
      T (lp.single 2 i w)) h)
  simpa [ampCLM_single] using h1

/-- An operator on `ℓ²(ι, H)` of the bicommutant of the amplification of the von Neumann algebra
`R` is the amplification of an operator of `R`. -/
theorem exists_mem_ampCLM_eq [Nonempty ι] (R : VonNeumannAlgebra H)
    {T : lp (fun _ : ι => H) 2 →L[ℂ] lp (fun _ : ι => H) 2}
    (hT : T ∈ Set.centralizer (Set.centralizer
      ((R.toStarSubalgebra.map (ampStarAlgHom ι) : StarSubalgebra ℂ _) : Set _))) :
    ∃ x ∈ R, VonNeumannAlgebra.ampCLM x = T := by
  classical
  obtain ⟨o⟩ := ‹Nonempty ι›
  have key : ∀ y ∈ R.commutant, ∀ (i : ι) (w : H),
      T (lp.single 2 i (y w)) = lp.single 2 i (y (lpEntry T o o w)) := by
    intro y hy i w
    set F := (lp.singleContinuousLinearMap ℂ (fun _ : ι => H) 2 i).comp
      (y.comp (lp.evalCLM ℂ (fun _ : ι => H) 2 o)) with hF
    have hFmem : F ∈ Set.centralizer
        ((R.toStarSubalgebra.map (ampStarAlgHom ι) : StarSubalgebra ℂ _) : Set _) := by
      rintro _ ⟨a, ha, rfl⟩
      ext v : 1
      change VonNeumannAlgebra.ampCLM a (F v) = F (VonNeumannAlgebra.ampCLM a v)
      rw [hF, matrixUnit_apply, matrixUnit_apply, ampCLM_single]
      have h1 : a * y = y * a := VonNeumannAlgebra.mem_commutant_iff.mp hy a ha
      exact congrArg (lp.single 2 i) (congrArg (fun S : H →L[ℂ] H => S (v o)) h1)
    have h2 := congrArg (fun S : lp (fun _ : ι => H) 2 →L[ℂ] lp (fun _ : ι => H) 2 =>
      S (lp.single 2 o w)) (hT F hFmem)
    simp only [mul_apply_eq_comp, hF, matrixUnit_apply, lp.single_apply_self] at h2
    exact h2.symm
  refine ⟨lpEntry T o o, ?_, ?_⟩
  · rw [← R.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
    intro y hy
    ext w
    have h1 := key y hy o w
    have h2 : (T (lp.single 2 o (y w))) o = y (lpEntry T o o w) := by
      rw [h1, lp.single_apply_self]
    exact h2.symm
  · have hsingle : ∀ (i : ι) (w : H),
        T (lp.single 2 i w) = VonNeumannAlgebra.ampCLM (lpEntry T o o) (lp.single 2 i w) := by
      intro i w
      rw [ampCLM_single]
      simpa using key 1 (one_mem _) i w
    ext v : 1
    have hsum := lp.hasSum_single (p := 2) (by norm_num) v
    have h1 := (VonNeumannAlgebra.ampCLM (lpEntry T o o)).hasSum hsum
    have h2 := T.hasSum hsum
    simp only [hsingle] at h2
    exact h1.unique h2

end Bicommutant

namespace VonNeumannAlgebra

variable (ι : Type*) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The operators `x ⊕ x ⊕ ⋯` on `ℓ²(ι, H)` with `x` in the von Neumann algebra `R`, as a von
Neumann algebra. -/
noncomputable def amplification [Nonempty ι] (R : VonNeumannAlgebra H) :
    VonNeumannAlgebra (lp (fun _ : ι => H) 2) where
  toStarSubalgebra := R.toStarSubalgebra.map (Bicommutant.ampStarAlgHom ι)
  centralizer_centralizer' := by
    refine Set.Subset.antisymm (fun T hT => ?_) Set.subset_centralizer_centralizer
    obtain ⟨x, hx, rfl⟩ := Bicommutant.exists_mem_ampCLM_eq R hT
    exact ⟨x, hx, rfl⟩

variable {ι}

/-- The elements of the amplification are the amplifications of the elements of `R`. -/
theorem mem_amplification_iff [Nonempty ι] {R : VonNeumannAlgebra H}
    {T : lp (fun _ : ι => H) 2 →L[ℂ] lp (fun _ : ι => H) 2} :
    T ∈ R.amplification ι ↔ ∃ x ∈ R, ampCLM x = T := Iff.rfl

/-- The amplification of an element of `R` is in the amplification of `R`. -/
theorem ampCLM_mem_amplification [Nonempty ι] {R : VonNeumannAlgebra H} {x : H →L[ℂ] H}
    (hx : x ∈ R) : (ampCLM x : lp (fun _ : ι => H) 2 →L[ℂ] _) ∈ R.amplification ι :=
  ⟨x, hx, rfl⟩

/-- The amplification of a factor is a factor. -/
theorem IsFactorB.amplification [Nonempty ι] {R : VonNeumannAlgebra H} (hR : R.IsFactorB) :
    (R.amplification ι).IsFactorB := by
  intro z hz hz'
  obtain ⟨x, hx, rfl⟩ := mem_amplification_iff.mp hz
  obtain ⟨c, rfl⟩ := hR x hx (mem_commutant_iff.mpr fun y hy =>
    Bicommutant.ampCLM_injective (ι := ι) (by
      rw [ampCLM_mul, ampCLM_mul]
      exact mem_commutant_iff.mp hz' _ (ampCLM_mem_amplification hy)))
  exact ⟨c, by rw [ampCLM_smul, ampCLM_one]⟩

end VonNeumannAlgebra
