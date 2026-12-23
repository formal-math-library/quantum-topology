import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.FormalModel
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.TraceEquality
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Spectrum

/-!
# Equal traces of words in the model of coloured sums

For families of simples over the regular parameters and simples at parameter one at the same
weights, the traces of products of the classical letters at `ℏ` and of the compressed letters of
the families at `exp (ℏ / (2 M))` agree when the weight of the first colour is big: at the formal
point the latter traces are the series of the former.

## Main results

* `Canon.WeightRepresentation.trace_prod_letter_eq_colourSum`
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Canon.WeightRepresentation

open FiniteType KZ QuantumGroup SerreAlgebra

variable {I : Type} [DecidableEq I] [Fintype I] {D : CartanDatum I}
  {t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ} {R : Type} [Fintype R] [DecidableEq R]

/-- In the model of coloured sums the traces of products of the classical and of the compressed
quantum letters agree. -/
theorem trace_prod_letter_eq_colourSum (hD : D.IsFiniteType) (hg : Finset.univ.gcd D.d = 1)
    (ht : IsStandardCasimir D t)
    {ℏ : ℂ} (hℏ : ∀ r : ℚ, ℏ ≠ Real.pi * Complex.I * r) [Algebra RegularRing ℂ]
    (hψ : algebraMap RegularRing ℂ regularVar = Complex.exp (ℏ / (2 * D.weightDenominator)))
    (bA : BraidedCategory (WeightRepresentation D.weightLattice (regularVar ^ D.weightDenominator)))
    (hbA : ∀ U U', IsRMatrixBraiding (fun μ ν => regularVar ^ D.weightExponent μ ν)
      (bA.braiding U U').hom)
    (wt : R → I → ℤ) (l : I → ℤ)
    (P : (I → ℤ) → WeightRepresentation D.weightLattice (regularVar ^ D.weightDenominator))
    (Q : (I → ℤ) → WeightRepresentation D.weightLattice (1 : ℂˣ))
    (hP : ∀ c (T : Type) [Field T] [CharZero T] [Algebra RegularRing T],
      (baseParameter T (regularVar ^ D.weightDenominator) = 1 ∨
        ∀ n : ℕ, 0 < n → baseParameter T (regularVar ^ D.weightDenominator) ^ n ≠ 1) →
      ∃ v φ, IsHighest ((P (colourWeight l wt c)).baseChange T) (colourWeight l wt c) v φ)
    (hQ : ∀ c, ∃ v φ, IsHighest (Q (colourWeight l wt c)) (colourWeight l wt c) v φ)
    {N : ℕ}
    (hUK : IsBig (((piRep fun r => P (wt r)).tensorPower N).baseChange (FractionRing RegularRing))
      l)
    (hUC : IsBig (((piRep fun r => P (wt r)).tensorPower N).baseChange ℂ) l) (μ : I → ℤ) :
    letI YQ := piRep fun c => Q (colourWeight l wt c)
    letI := LieRingModule.compLieHom YQ.space (serreAction YQ)
    letI : LieModule ℂ (D.lieAlgebra ℂ) YQ.space := LieModule.compLieHom YQ.space (serreAction YQ)
    letI π₀ : Module.End ℂ YQ.space :=
      (colourUnit Q (colourWeight l wt) ⟨(none, none), rfl⟩).toLinearMap
    letI πZ : Module.End ℂ YQ.space :=
      (∑ r, colourUnit Q (colourWeight l wt) (movingPair l wt ⟨(r, r), rfl⟩)).toLinearMap
    letI γ : ColourPair wt → Module.End ℂ YQ.space := fun u =>
      (colourUnit Q (colourWeight l wt) (movingPair l wt u)).toLinearMap
    ∀ (hmem : ∀ a : TwistLetter N (ColourPair wt), ∀ v ∈ letterSpace D π₀ πZ N (l + μ),
        wordOperator t (letterPlace γ) (letterWord a) ℏ v ∈ letterSpace D π₀ πZ N (l + μ))
      (w : List (TwistLetter N (ColourPair wt))),
      LinearMap.trace ℂ (letterSpace D π₀ πZ N (l + μ))
          (w.map fun a =>
            (wordOperator t (letterPlace γ) (letterWord a) ℏ).restrict (hmem a)).prod =
        LinearMap.trace ℂ _ (w.map fun a => singularMap (compressedLetter
          (mapBaseChange ℂ (fixedIncl fun c => P (colourWeight l wt c)))
          (mapBaseChange ℂ (movingIncl fun c => P (colourWeight l wt c)))
          (mapBaseChange ℂ (fixedProj fun c => P (colourWeight l wt c)))
          (mapBaseChange ℂ (movingProj fun c => P (colourWeight l wt c)))
          (baseChangePair ℂ (bA.braiding (piRep fun c => P (colourWeight l wt c))
            (piRep fun c => P (colourWeight l wt c))).hom)
          (baseChangePair ℂ (bA.braiding (piRep fun r => P (wt r)) (piRep fun r => P (wt r))).hom)
          (fun u => mapBaseChange ℂ (colourUnit P wt u)) N a) (l + μ)).prod := by
  classical
  let wC := colourWeight l wt
  let YQ := piRep fun c => Q (wC c)
  let := LieRingModule.compLieHom YQ.space (serreAction YQ)
  let : LieModule ℂ (D.lieAlgebra ℂ) YQ.space := LieModule.compLieHom YQ.space (serreAction YQ)
  have : FiniteDimensional ℂ YQ.space := YQ.finite
  intro hmem w
  have := hD.1
  let M := D.weightDenominator
  have hM : 0 < M := D.weightDenominator_pos
  have he : ∀ μ ν, (D.weightExponent μ ν : ℚ) = M * D.weightForm μ ν := D.weightExponent_cast
  have htq := ht.isQuasitriangularTensor hD
  obtain ⟨d, τ, F, R₂, E, Φ, h⟩ := ht.exists_isFormalData hD
  -- the formal point
  let := (regularHom (formalExp (1 / (2 * M) : ℂ)) (isUnit_geom_formalExp _)).toAlgebra
  have hc : (1 / (2 * M) : ℂ) ≠ 0 :=
    one_div_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 hM.ne'))
  have hinj : Function.Injective (algebraMap RegularRing (PowerSeries ℂ)) :=
    regularHom_formalExp_injective hc
  have hφ : baseParameter (PowerSeries ℂ) regularVar = formalExp (1 / (2 * M) : ℂ) :=
    map_regularVar _ _
  -- the equivariant operators
  have hcomm : ∀ (f : YQ ⟶ YQ) x,
      Commute f.toLinearMap (LieModule.toEnd ℂ (D.lieAlgebra ℂ) YQ.space x) := fun f x =>
    LinearMap.ext fun y => map_serreAction f x y
  let u₁ : R → ColourPair wC := fun r => movingPair l wt ⟨(r, r), rfl⟩
  let πZ : Module.End ℂ YQ.space := (∑ r, colourUnit Q wC (u₁ r)).toLinearMap
  let γ : ColourPair wt → Module.End ℂ YQ.space := fun u =>
    (colourUnit Q wC (movingPair l wt u)).toLinearMap
  have hπγ : ∀ u, Commute πZ (γ u) := fun u => by
    have h' := congrArg Hom.toLinearMap (movingProj_comp_movingIncl_comm Q l wt u)
    rw [movingProj_comp_movingIncl] at h'
    exact h'.symm
  -- the complex point and the field of fractions
  let K := FractionRing RegularRing
  have hK : Function.Injective (algebraMap RegularRing K) := IsFractionRing.injective _ _
  have : CharZero K :=
    charZero_of_injective_ringHom
      ((algebraMap RegularRing K).comp (algebraMap ℚ RegularRing)).injective
  have hqA : ∀ n : ℕ, 0 < n → (regularVar ^ M : RegularRingˣ) ^ n ≠ 1 := fun n hn e =>
    regularVar_pow_ne_one (M * n) (Nat.mul_pos hM hn) (by rwa [pow_mul])
  have hψM : baseParameter ℂ (regularVar ^ M) =
      Units.mk0 (Complex.exp (ℏ / 2)) (Complex.exp_ne_zero _) := by
    rw [← zpow_natCast, baseParameter_regularVar_zpow_exp hM hψ (w := 1) (by simp)]
    simp
  obtain ⟨vK, φK, hLK⟩ : ∃ v φ, IsHighest ((P l).baseChange K) l v φ :=
    hP none K (Or.inr (baseParameter_pow_ne_one hqA hK))
  obtain ⟨vC, φC, hLC⟩ : ∃ v φ, IsHighest ((P l).baseChange ℂ) l v φ :=
    hP none ℂ (Or.inr (hψM ▸ exp_half_pow_ne_one hℏ))
  refine trace_prod_letter_eq_compressed hD htq h.val_Φ h.val_E (hcomm _) (hcomm _)
    (fun u => hcomm _) hπγ (a := 1 / (2 * M)) hinj (congrArg Units.val hφ)
    (hψ.trans (by rw [div_mul_eq_mul_div, one_mul]))
    (mem_braidDomain_standardCasimir hD ht hℏ) hK hLK hUK hLC hUC μ (fun w m =>
      coeff_trace_compressedLetter_colourSum wt l P Q N hD hg hM D.weightExponent he htq h hφ
        hP hQ (hbA _ _) (hbA _ _) w (l + μ) m) w

end Canon.WeightRepresentation

end
