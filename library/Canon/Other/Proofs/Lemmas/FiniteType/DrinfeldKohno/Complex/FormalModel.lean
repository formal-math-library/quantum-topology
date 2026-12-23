import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.FormalData
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.FormalIso
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.FormalTrace
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.Specialisation

/-!
# The formal traces of words in a coloured sum of families

Let families of representations over the regular parameters specialise to simples, and let
representations at parameter one be the simples of the same weights. At the formal point
`v = exp (ℏ/(2M))` the formal deformation of the coloured sum of the latter is the extension of that
of the families, and a braiding by the R-matrix over the regular parameters extends to the one of
the deformation. So the traces of words
in the compressed letters of the families are the series of the traces of the classical series on
the space of the letters.

## Main results

* `Canon.WeightRepresentation.coeff_trace_compressedLetter_colourSum`
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Canon.WeightRepresentation

open FiniteType KZ QuantumGroup SerreAlgebra EnvelopingPower FormalQuantumGroup

variable {I : Type} [DecidableEq I] [Fintype I] {D : CartanDatum I}

omit [Fintype I] in
/-- The extension of a sum of operators to a deformation is the sum of the extensions. -/
theorem formalDeformationHom_sum {V : Type} [AddCommGroup V] [Module ℂ V]
    [LieRingModule (D.lieAlgebra ℂ) V] [LieModule ℂ (D.lieAlgebra ℂ) V] [FiniteDimensional ℂ V]
    {d : I → ℂˣ} (τ : EnvelopingTrivialisation D d) (hD : D.IsFiniteType) {q : (PowerSeries ℂ)ˣ}
    (hq : ∀ i, q ^ D.d i = FormalQuantumGroup.q d i) {ι : Type*} [Fintype ι]
    (f : ι → Module.End ℂ V) (hf : ∀ r x, Commute (f r) (LieModule.toEnd ℂ (D.lieAlgebra ℂ) V x))
    (h : ∀ x, Commute (∑ r, f r) (LieModule.toEnd ℂ (D.lieAlgebra ℂ) V x)) :
    formalDeformationHom V τ hD hq (∑ r, f r) h =
      ∑ r, formalDeformationHom V τ hD hq (f r) (hf r) := by
  refine hom_ext ?_
  let lin : (formalDeformation V τ hD hq ⟶ formalDeformation V τ hD hq) →+
      Module.End (PowerSeries ℂ) (formalDeformation V τ hD hq).space :=
    { toFun := Hom.toLinearMap, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change _ = lin _
  rw [map_sum]
  exact map_sum (LinearMap.baseChangeHom ℂ (PowerSeries ℂ) V V) f _

variable {R : Type} [Fintype R] [DecidableEq R] (wt : R → I → ℤ) (l : I → ℤ) {M : ℕ}
  (P : (I → ℤ) → WeightRepresentation D.weightLattice (regularVar ^ M))
  (Q : (I → ℤ) → WeightRepresentation D.weightLattice (1 : ℂˣ)) (N : ℕ)

/-- The traces of words in the compressed letters at the formal point are the traces of the
coefficients of the classical series. -/
theorem coeff_trace_compressedLetter_colourSum (hD : D.IsFiniteType)
    (hg : Finset.univ.gcd D.d = 1) (hM : 0 < M) (ex : (I → ℤ) → (I → ℤ) → ℤ)
    (hex : ∀ μ ν, (ex μ ν : ℚ) = M * D.weightForm μ ν)
    {t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ} (ht : IsQuasitriangularTensor t) {d : I → ℂˣ}
    {τ : EnvelopingTrivialisation D d}
    {F Rm E : (PowerSeries (EnvelopingPower ℂ (D.lieAlgebra ℂ) 2))ˣ}
    {Φ : (PowerSeries (EnvelopingPower ℂ (D.lieAlgebra ℂ) 3))ˣ}
    (h : IsFormalData t τ F Rm E Φ) [Algebra RegularRing (PowerSeries ℂ)]
    (hφ : baseParameter (PowerSeries ℂ) regularVar = formalExp (1 / (2 * M) : ℂ))
    (hP : ∀ c (T : Type) [Field T] [CharZero T] [Algebra RegularRing T],
      (baseParameter T (regularVar ^ M) = 1 ∨
        ∀ n : ℕ, 0 < n → baseParameter T (regularVar ^ M) ^ n ≠ 1) →
      ∃ v φ, IsHighest ((P (colourWeight l wt c)).baseChange T) (colourWeight l wt c) v φ)
    (hQ : ∀ c, ∃ v φ, IsHighest (Q (colourWeight l wt c)) (colourWeight l wt c) v φ)
    {cA : tensor (piRep fun c => P (colourWeight l wt c)) (piRep fun c => P (colourWeight l wt c)) ⟶
      tensor (piRep fun c => P (colourWeight l wt c)) (piRep fun c => P (colourWeight l wt c))}
    (hcA : IsRMatrixBraiding (fun μ ν => regularVar ^ ex μ ν) cA)
    {cZA : tensor (piRep fun r => P (wt r)) (piRep fun r => P (wt r)) ⟶
      tensor (piRep fun r => P (wt r)) (piRep fun r => P (wt r))}
    (hcZA : IsRMatrixBraiding (fun μ ν => regularVar ^ ex μ ν) cZA)
    (w : List (TwistLetter N (ColourPair wt))) (ν : I → ℤ) (m : ℕ) :
    letI YQ := piRep fun c => Q (colourWeight l wt c)
    letI := LieRingModule.compLieHom YQ.space (serreAction YQ)
    letI : LieModule ℂ (D.lieAlgebra ℂ) YQ.space := LieModule.compLieHom YQ.space (serreAction YQ)
    haveI : FiniteDimensional ℂ YQ.space := YQ.finite
    letI π₀ : Module.End ℂ YQ.space :=
      (colourUnit Q (colourWeight l wt) ⟨(none, none), rfl⟩).toLinearMap
    letI πZ : Module.End ℂ YQ.space :=
      (∑ r, colourUnit Q (colourWeight l wt) (movingPair l wt ⟨(r, r), rfl⟩)).toLinearMap
    letI γ : ColourPair wt → Module.End ℂ YQ.space := fun u =>
      (colourUnit Q (colourWeight l wt) (movingPair l wt u)).toLinearMap
    ∃ hA : ∀ v ∈ letterSpace D π₀ πZ N ν,
        PowerSeries.coeff m (wordSeries (letterPlace γ) Φ E (w.flatMap letterWord)) v ∈
          letterSpace D π₀ πZ N ν,
      PowerSeries.coeff m (LinearMap.trace (PowerSeries ℂ) _ (singularMap
        ((w.map (compressedLetter
          (mapBaseChange (PowerSeries ℂ) (fixedIncl fun c => P (colourWeight l wt c)))
          (mapBaseChange (PowerSeries ℂ) (movingIncl fun c => P (colourWeight l wt c)))
          (mapBaseChange (PowerSeries ℂ) (fixedProj fun c => P (colourWeight l wt c)))
          (mapBaseChange (PowerSeries ℂ) (movingProj fun c => P (colourWeight l wt c)))
          (baseChangePair (PowerSeries ℂ) cA) (baseChangePair (PowerSeries ℂ) cZA)
          (fun u => mapBaseChange (PowerSeries ℂ) (colourUnit P wt u)) N)).prod :
            CategoryTheory.End _) ν)) =
        LinearMap.trace ℂ (letterSpace D π₀ πZ N ν) ((PowerSeries.coeff m
          (wordSeries (letterPlace γ) Φ E (w.flatMap letterWord))).restrict hA) := by
  classical
  let wC := colourWeight l wt
  let YQ := piRep fun c => Q (wC c)
  let := LieRingModule.compLieHom YQ.space (serreAction YQ)
  let : LieModule ℂ (D.lieAlgebra ℂ) YQ.space := LieModule.compLieHom YQ.space (serreAction YQ)
  have : FiniteDimensional ℂ YQ.space := YQ.finite
  have hzero : ∀ n : ℕ, 0 < n → baseParameter (PowerSeries ℂ) regularVar ^ n ≠ 1 := fun n hn =>
    hφ ▸ formalExp_pow_ne_one (one_div_ne_zero
      (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 hM.ne'))) n hn
  have hq : baseParameter (PowerSeries ℂ) (regularVar ^ M) = formalExp (1 / 2 : ℂ) := by
    rw [← zpow_natCast, baseParameter_regularVar_zpow_formalExp hM hφ (z := M) (w := 1) (by simp)]
    simp
  obtain ⟨b, hb, hext⟩ := exists_braidedCategory_specialisation hD hg hM ex hex (PowerSeries ℂ)
    hzero
  obtain ⟨e, he⟩ := exists_formalDeformation_iso_family (hD := hD) wC hM hφ P Q hP hQ τ
    (h.parameter_of_eq hq)
  have hcomm : ∀ (f : YQ ⟶ YQ) x,
      Commute f.toLinearMap (LieModule.toEnd ℂ (D.lieAlgebra ℂ) YQ.space x) := fun f x =>
    LinearMap.ext fun y => map_serreAction f x y
  set π₀ : Module.End ℂ YQ.space := (colourUnit Q wC ⟨(none, none), rfl⟩).toLinearMap
  set u₀ : R → (YQ ⟶ YQ) := fun r => colourUnit Q wC (movingPair l wt ⟨(r, r), rfl⟩)
  set πZ : Module.End ℂ YQ.space := (∑ r, u₀ r).toLinearMap
  set γ : ColourPair wt → Module.End ℂ YQ.space := fun u =>
    (colourUnit Q wC (movingPair l wt u)).toLinearMap
  have hi₀ : IsIdempotentElem π₀ := by
    have e : (fixedProj (fun c => Q (wC c)) ≫ fixedIncl fun c => Q (wC c)) ≫
        fixedProj (fun c => Q (wC c)) ≫ (fixedIncl fun c => Q (wC c)) =
        fixedProj (fun c => Q (wC c)) ≫ fixedIncl fun c => Q (wC c) := by
      rw [Category.assoc, reassoc_of% fixedIncl_fixedProj fun c => Q (wC c)]
    rw [fixedProj_comp_fixedIncl Q l wt] at e
    exact congrArg Hom.toLinearMap e
  have hiπ : IsIdempotentElem πZ := by
    have e : (movingProj (fun c => Q (wC c)) ≫ movingIncl fun c => Q (wC c)) ≫
        movingProj (fun c => Q (wC c)) ≫ (movingIncl fun c => Q (wC c)) =
        movingProj (fun c => Q (wC c)) ≫ movingIncl fun c => Q (wC c) := by
      rw [Category.assoc, reassoc_of% movingIncl_movingProj fun c => Q (wC c)]
    rw [movingProj_comp_movingIncl Q l wt] at e
    exact congrArg Hom.toLinearMap e
  have hπγ : ∀ u, Commute πZ (γ u) := fun u => by
    have h := congrArg Hom.toLinearMap (movingProj_comp_movingIncl_comm Q l wt u)
    rw [movingProj_comp_movingIncl] at h
    exact h.symm
  have hA := fun k => coeff_wordSeries_mem h.val_Φ h.val_E (letterSpace D π₀ πZ N ν)
    (w.flatMap letterWord) (c := letterPlace γ)
    (fun z hz => wordOperator_flatMap_mem (fun a => wordOperator_letterWord_mem_letterSpace ht hz
      (hcomm _) (hcomm _) (fun u => hcomm _) hπγ a) w) k
  refine ⟨hA m, ?_⟩
  have hc : baseChangePair (PowerSeries ℂ) cA = (b.braiding _ _).hom := hext _ _ cA hcA
  have hcZ : baseChangePair (PowerSeries ℂ) cZA = (b.braiding _ _).hom := hext _ _ cZA hcZA
  rw [trace_singularMap_compressedLetter τ hD (h.parameter_of_eq hq) e h.cocycle h.exchange
    h.invariant_E h.invariant_Φ h.preservesComul h.weightZero h.constantCoeff_E
    (g := fun u => mapBaseChange (PowerSeries ℂ) (colourUnit P wC (movingPair l wt u)))
    (π₀ := π₀) (πZ := πZ) (γ := γ)
    (c₂ := (b.braiding _ _).hom ≫ (b.braiding _ _).hom) ?_ ?_ ?_ ?_ ?_
    (c₀ := (b.braiding (formalDeformation YQ.space τ hD (h.parameter_of_eq hq))
      (formalDeformation YQ.space τ hD (h.parameter_of_eq hq))).hom) ?_ ?_
    (hcomm _) (hcomm _) (fun u => hcomm _) hi₀ hiπ ?_ ?_ (fun u => he _ (hcomm _)) w ν hA,
    PowerSeries.coeff_mk]
  · rw [← mapBaseChange_comp, fixedIncl_fixedProj, mapBaseChange_id]
  · rw [← mapBaseChange_comp, movingIncl_movingProj, mapBaseChange_id]
  · rw [hc]
    exact ((reassoc_of% BraidedCategory.braiding_naturality
      (C := WeightRepresentation D.weightLattice
      (baseParameter (PowerSeries ℂ) (regularVar ^ M))) _ _) _).trans
      ((congrArg (_ ≫ ·) (BraidedCategory.braiding_naturality _ _)).trans
        (Category.assoc _ _ _).symm)
  · rw [hc]
    exact (BraidedCategory.braiding_naturality _ _).trans (congrArg (· ≫ _) hcZ.symm)
  · intro u
    exact (mapBaseChange_comp _ _ _).symm.trans ((congrArg (mapBaseChange (PowerSeries ℂ))
      (movingIncl_comp_colourUnit P l wt u)).trans (mapBaseChange_comp _ _ _))
  · rw [hc]
    exact BraidedCategory.braiding_naturality _ _
  · exact h.comp_squareAction hD hg ht hq
      (κ := fun μ ν => baseParameter (PowerSeries ℂ) (regularVar ^ ex μ ν))
      (fun μ ν => baseParameter_regularVar_zpow_formalExp hM hφ (hex μ ν)) (hb _ _)
  · rw [← mapBaseChange_comp, fixedProj_comp_fixedIncl P l wt]
    exact he _ (hcomm _)
  · have e' : πZ = ∑ r, (u₀ r).toLinearMap :=
      map_sum (AddMonoidHom.mk' (fun f : YQ ⟶ YQ => f.toLinearMap) fun _ _ => rfl) u₀ _
    have hcongr : ∀ (A B : Module.End ℂ YQ.space) hA hB, A = B →
        formalDeformationHom YQ.space τ hD (h.parameter_of_eq hq) A hA =
          formalDeformationHom YQ.space τ hD (h.parameter_of_eq hq) B hB :=
      fun A B _ _ hAB => by subst hAB; rfl
    let φ := AddMonoidHom.mk' (fun f : (piRep fun c => P (wC c)) ⟶ piRep fun c => P (wC c) =>
      mapBaseChange (PowerSeries ℂ) f) (mapBaseChange_add _)
    have hs : (∑ r, formalDeformationHom YQ.space τ hD (h.parameter_of_eq hq) (u₀ r).toLinearMap
        (hcomm _)) ≫ e.hom = e.hom ≫ mapBaseChange (PowerSeries ℂ)
          (∑ r, colourUnit P wC (movingPair l wt ⟨(r, r), rfl⟩)) := by
      rw [show mapBaseChange (PowerSeries ℂ) _ = φ _ from rfl, map_sum, Preadditive.sum_comp,
        Preadditive.comp_sum]
      exact Finset.sum_congr rfl fun r _ => he _ (hcomm _)
    rw [hcongr _ _ _ (fun x => e' ▸ hcomm _ x) e',
      formalDeformationHom_sum τ hD (h.parameter_of_eq hq) _ (fun r => hcomm (u₀ r)), hs,
      ← mapBaseChange_comp, movingProj_comp_movingIncl P l wt]

end Canon.WeightRepresentation

end
