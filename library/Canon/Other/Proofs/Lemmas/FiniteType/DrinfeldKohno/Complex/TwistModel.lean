import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.ColourSumColouring
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.FormalData
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.FormalIso
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.PrefixScalar
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.SectorData

/-!
# The scalars of the full twists of a coloured sum of families

For families of simples at the weights of colours, one of them of a deep weight `l` at the first
place, the full twist of the prefixes acts at `v = exp (ℏ / (2 M))` on the coloured singular
vectors of weight `l + ν` by the exponential of `ℏ / 2` times the difference of the Casimir values.

## Main results

* `Canon.WeightRepresentation.isBig_tensorPower_baseChange`
* `Canon.WeightRepresentation.prefixTwist_colourSum_eq_exp`
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Canon.WeightRepresentation

open QuantumGroup SerreAlgebra FiniteType FormalQuantumGroup EnvelopingPower

universe u

/-- A weight big for the power of an extension to a field is big for the extension of the power to
every field, the weights being those of the family. -/
theorem isBig_tensorPower_baseChange {I : Type} {D : CartanDatum I} {A : Type u} [CommRing A]
    [IsDomain A] [IsPrincipalIdealRing A] {q : Aˣ} {Z : WeightRepresentation D.weightLattice q}
    {j : ℕ} {l : I → ℤ} {T : Type u} [Field T] [Algebra A T]
    (h : IsBig ((Z.baseChange T).tensorPower j) l) (K : Type u) [Field K] [Algebra A K] :
    IsBig ((Z.tensorPower j).baseChange K) l := by
  have key : ∀ μ, ((Z.tensorPower j).baseChange K).weightSpace μ ≠ ⊥ →
      ((Z.baseChange T).tensorPower j).weightSpace μ ≠ ⊥ := fun μ hμ e => hμ (by
    have := ((Z.tensorPower j).baseChange K).finite
    have := ((Z.tensorPower j).baseChange T).finite
    have hT : ((Z.tensorPower j).baseChange T).weightSpace μ = ⊥ :=
      eq_bot_iff.2 fun x hx => (Submodule.mem_bot T).2 (by
        have hx' := (baseChangePower T Z j).hom.map_mem μ x hx
        rw [e, Submodule.mem_bot] at hx'
        refine Eq.trans ?_ (map_zero (baseChangePower T Z j).inv.toLinearMap)
        rw [← hx']
        exact (LinearMap.congr_fun
          (congrArg Hom.toLinearMap (baseChangePower T Z j).hom_inv_id) x).symm)
    refine Submodule.finrank_eq_zero.1 (((Z.tensorPower j).finrank_baseChangeWeightSpace K μ).trans
      (((Z.tensorPower j).finrank_baseChangeWeightSpace T μ).symm.trans ?_))
    exact Submodule.finrank_eq_zero.2 hT)
  exact fun η μ h₁ h₂ => h η μ (key μ h₁) (key _ h₂)

variable {I : Type} [DecidableEq I] [Fintype I] {D : CartanDatum I}
  {t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ} {ℏ : ℂ} {M : ℕ} {eform : (I → ℤ) → (I → ℤ) → ℤ}
  [Algebra RegularRing ℂ] {R : Type} [Fintype R] [DecidableEq R] (wt : R → I → ℤ) (l : I → ℤ)
  (P : (I → ℤ) → WeightRepresentation D.weightLattice (regularVar ^ M))

/-- At `v = exp (ℏ / (2 M))` the full twist acts on the coloured singular vectors of the coloured
sum of families by the exponential of `ℏ / 2` times the difference of the Casimir values. -/
theorem prefixTwist_colourSum_eq_exp (hD : D.IsFiniteType) (hd : Finset.univ.gcd D.d = 1)
    (ht : IsStandardCasimir D t) (hM : 0 < M)
    (heform : ∀ μ ν, (eform μ ν : ℚ) = M * D.weightForm μ ν)
    (hψ : algebraMap RegularRing ℂ regularVar = Complex.exp (ℏ / (2 * M)))
    (hq : ∀ n : ℕ, 0 < n → baseParameter ℂ (regularVar ^ M) ^ n ≠ 1)
    (bA : BraidedCategory (WeightRepresentation D.weightLattice (regularVar ^ M)))
    (hbA : ∀ U U', IsRMatrixBraiding (fun μ ν => regularVar ^ eform μ ν) (bA.braiding U U').hom)
    (Q : (I → ℤ) → WeightRepresentation D.weightLattice (1 : ℂˣ))
    (hP : ∀ c (T : Type) [Field T] [CharZero T] [Algebra RegularRing T],
      (baseParameter T (regularVar ^ M) = 1 ∨
        ∀ n : ℕ, 0 < n → baseParameter T (regularVar ^ M) ^ n ≠ 1) →
      ∃ v φ, IsHighest ((P (colourWeight l wt c)).baseChange T) (colourWeight l wt c) v φ)
    (hQ : ∀ c, ∃ v φ, IsHighest (Q (colourWeight l wt c)) (colourWeight l wt c) v φ) {d : I → ℂˣ}
    {τ : EnvelopingTrivialisation D d}
    {F Rm E : (PowerSeries (EnvelopingPower ℂ (D.lieAlgebra ℂ) 2))ˣ}
    {Φ : (PowerSeries (EnvelopingPower ℂ (D.lieAlgebra ℂ) 3))ˣ}
    (h : KZ.IsFormalData t τ F Rm E Φ)
    {N : ℕ} (hbig : ∀ i ≤ N, IsBig (((piRep fun r => P (wt r)).baseChange ℂ).tensorPower i) l) :
    ∀ i ≤ N, ∀ (r : Fin i → R) (ν : I → ℤ), ∀ x ∈ singular (((P l).baseChange ℂ).tensor
        (((piRep fun r => P (wt r)).baseChange ℂ).tensorPower i)) (l + ν),
      (prefixTwist (baseChangePair ℂ (bA.braiding (piRep fun c => P (colourWeight l wt c))
            (piRep fun c => P (colourWeight l wt c))).hom) (i + 1) (i + 1)).toLinearMap
          ((prefixIncl (mapBaseChange ℂ (fixedIncl fun c => P (colourWeight l wt c)))
            (mapBaseChange ℂ (movingIncl fun c => P (colourWeight l wt c))) i).toLinearMap
          ((tensorLeftHom _ _ (prefixColour ((fun u => mapBaseChange ℂ (colourUnit P wt u)) ∘
            fun r => (⟨(r, r), rfl⟩ : ColourPair wt)) i r)).toLinearMap x)) =
        Complex.exp (ℏ / 2 * ((D.casimirValue (l + ν) - D.casimirValue l -
            ∑ a, D.casimirValue (wt (r a)) : ℚ) : ℂ)) •
          (prefixIncl (mapBaseChange ℂ (fixedIncl fun c => P (colourWeight l wt c)))
            (mapBaseChange ℂ (movingIncl fun c => P (colourWeight l wt c))) i).toLinearMap
          ((tensorLeftHom _ _ (prefixColour ((fun u => mapBaseChange ℂ (colourUnit P wt u)) ∘
            fun r => (⟨(r, r), rfl⟩ : ColourPair wt)) i r)).toLinearMap x) := by
  intro i hi r ν x hx
  have := hD.1
  -- the formal point
  have hc0 : (1 / (2 * M) : ℂ) ≠ 0 := by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    simp [this]
  let : Algebra RegularRing (PowerSeries ℂ) :=
    (regularHom (formalExp (1 / (2 * M) : ℂ)) (isUnit_geom_formalExp _)).toAlgebra
  have hinj : Function.Injective (algebraMap RegularRing (PowerSeries ℂ)) :=
    regularHom_formalExp_injective hc0
  have hφ : baseParameter (PowerSeries ℂ) regularVar = formalExp (1 / (2 * M) : ℂ) :=
    map_regularVar _ _
  have hv : ∀ n : ℕ, 0 < n → baseParameter (PowerSeries ℂ) regularVar ^ n ≠ 1 := fun n hn =>
    hφ ▸ formalExp_pow_ne_one hc0 n hn
  have hq0 : baseParameter (PowerSeries ℂ) (regularVar ^ M) = formalExp (1 / 2 : ℂ) := by
    rw [← zpow_natCast, baseParameter_regularVar_zpow_formalExp hM hφ (w := 1) (by simp)]
    simp
  obtain ⟨b, hb, hbAT⟩ :=
    exists_braidedCategory_specialisation hD hd hM eform heform (PowerSeries ℂ) hv
  -- the coloured sums and the comparison
  let Y := piRep fun c => P (colourWeight l wt c)
  let U := piRep fun c => Q (colourWeight l wt c)
  let := LieRingModule.compLieHom U.space (serreAction U)
  let : LieModule ℂ (D.lieAlgebra ℂ) U.space := LieModule.compLieHom U.space (serreAction U)
  have : FiniteDimensional ℂ U.space := U.finite
  obtain ⟨e, he⟩ := exists_formalDeformation_iso_family hD (colourWeight l wt) hM hφ P Q
    hP hQ τ (h.parameter_of_eq hq0)
  obtain ⟨top, coef, hcol, -⟩ := exists_isColouring_colourSum hD ht hQ
  let X := formalDeformation U.space τ hD (h.parameter_of_eq hq0)
  have hec : tensorHom e.hom e.hom ≫ baseChangePair (PowerSeries ℂ) (bA.braiding Y Y).hom =
      (b.braiding X X).hom ≫ tensorHom e.hom e.hom := by
    rw [show baseChangePair (PowerSeries ℂ) (bA.braiding Y Y).hom =
      (b.braiding (Y.baseChange _) (Y.baseChange _)).hom from hbAT Y Y _ (hbA Y Y)]
    exact BraidedCategory.braiding_naturality _ _
  have hc₀ := h.comp_squareAction (V := U.space) hD hd (ht.isQuasitriangularTensor hD) hq0
    (κ := fun μ ν => baseParameter (PowerSeries ℂ) (regularVar ^ eform μ ν))
    (fun μ ν => baseParameter_regularVar_zpow_formalExp hM hφ (heform μ ν)) (hb X X)
  -- the singular vectors at `ℏ`
  obtain ⟨vL, φL, hL⟩ := hP none ℂ (Or.inr hq)
  have : CharZero (FractionRing RegularRing) :=
    charZero_of_injective_ringHom
      ((algebraMap RegularRing (FractionRing RegularRing)).comp
        (algebraMap ℚ RegularRing)).injective
  obtain ⟨vK, φK, hLK⟩ := hP none (FractionRing RegularRing) (Or.inr fun n hn e' => by
    have e₁ : (regularVar ^ M : RegularRingˣ) ^ n = 1 :=
      Units.map_injective (f := (algebraMap RegularRing (FractionRing RegularRing)).toMonoidHom)
        (IsFractionRing.injective _ _) (by rw [map_pow, map_one]; exact e')
    refine hv (M * n) (Nat.mul_pos hM hn) ?_
    rw [pow_mul, baseParameter, ← map_pow, ← map_pow, e₁, map_one])
  have hν : singular (((P l).tensor ((piRep fun r => P (wt r)).tensorPower i)).baseChange ℂ)
      (l + ν) =
      (singular ((P l).tensor ((piRep fun r => P (wt r)).tensorPower i)) (l + ν)).baseChange ℂ :=
    singular_tensor_baseChange_eq hD (IsFractionRing.injective RegularRing _) hLK
      (isBig_tensorPower_baseChange (hbig i hi) _) ℂ hL
      (isBig_tensorPower_baseChange (hbig i hi) ℂ) ν
  refine (prefixTwist_apply_exp τ hD h.preservesComul h.weightZero h.constantCoeff_E
    (S := legUnit ![some 1, some 0] Rm) h.cocycle h.exchange h.invariant_E h.invariant_Φ ht
    (ht.isQuasitriangularTensor hD) h.isHexagonPair h.val_E hM hφ hinj hψ heform
    (h.parameter_of_eq hq0) hc₀ e hec
    (π := fun c => (colourUnit Q (colourWeight l wt) ⟨(c, c), rfl⟩).toLinearMap)
    (fun c y => LinearMap.ext fun z =>
      map_serreAction (colourUnit Q (colourWeight l wt) ⟨(c, c), rfl⟩) y z)
    (gY := fun c => colourUnit P (colourWeight l wt) ⟨(c, c), rfl⟩) (fun c => he _ _)
    (gZ := fun r => colourUnit P wt ⟨(r, r), rfl⟩) ?_ (fun r => ?_) (fun r => ?_)
    (w := colourWeight l wt) hcol.casimir r ν hν x hx).trans ?_
  · rw [colourUnit_self]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (piIncl_piProj_self _ none)).trans (Category.id_comp _))
  · exact movingIncl_comp_colourUnit P l wt ⟨(r, r), rfl⟩
  · rw [colourUnit_self, Category.assoc]
    exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (piIncl_piProj_self _ r)).trans (Category.id_comp _)))
  · refine congrArg (· • _) (congrArg Complex.exp ?_)
    simp only [Option.elim_none, Option.elim_some]
    push_cast
    ring

end Canon.WeightRepresentation

end
