import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.ClassicalPrefix
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.FormalPrefix
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.FormalTrace
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.PrefixTransfer
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.Specialisation
import Canon.Other.Proofs.Lemmas.QuantumGroup.PrefixColour

/-!
# The scalar of a full twist at a complex parameter

Let a family over the regular parameters go over, at the formal parameter, to the deformation of a
module, its endomorphism of two factors to the braiding carried by the nested twist and its colours
to extensions of projections of given Casimir values. Then at the formal parameter the full twist
acts on a singular vector of given colours by the formal exponential of half the difference of the
Casimir values. The exponent times `M` is an integer, so at `v = exp (ℏ / (2 M))` the full twist
acts by the exponential with `ℏ`, wherever the singular vectors are those of the family.

## Main results

* `Canon.WeightRepresentation.prefixTwist_apply_of_singular`
* `Canon.WeightRepresentation.prefixTwist_apply_exp`
-/

noncomputable section

open scoped TensorProduct
open CategoryTheory

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Canon.WeightRepresentation

open FormalQuantumGroup QuantumGroup FiniteType EnvelopingPower SerreAlgebra
open Canon.FormalQuantumGroup.Classical (serreGen)

variable {I : Type} [DecidableEq I] [Fintype I] {D : CartanDatum I} {V : Type} [AddCommGroup V]
  [Module ℂ V] [LieRingModule (D.lieAlgebra ℂ) V] [LieModule ℂ (D.lieAlgebra ℂ) V]
  [FiniteDimensional ℂ V] {d : I → ℂˣ} (τ : EnvelopingTrivialisation D d)
  (hD : D.IsFiniteType) {q : (PowerSeries ℂ)ˣ}
  (hq : ∀ i, q ^ D.d i = FormalQuantumGroup.q d i)
  {F : (PowerSeries (EnvelopingPower ℂ (D.lieAlgebra ℂ) 2))ˣ}
  (hs : PreservesComul d τ.series (HAdic.twistComul (envelopingComul ℂ
    (D.lieAlgebra ℂ)) F))
  (hF : ∀ (i : I) m, Commute
    (leg (0 : Fin 2) (serreGen D ℂ (.H i)) + leg 1 (serreGen D ℂ (.H i)))
    (PowerSeries.coeff m F.val))
  (hτ : ∀ i, PowerSeries.constantCoeff (τ.series (freeE i)) =
    UniversalEnvelopingAlgebra.ι ℂ (serreGen D ℂ (.E i)))
  {Φ : (PowerSeries (EnvelopingPower ℂ (D.lieAlgebra ℂ) 3))ˣ}
  {S E : (PowerSeries (EnvelopingPower ℂ (D.lieAlgebra ℂ) 2))ˣ}
  (hG : legUnit ![some 0, some 1, none] (legUnit ![some 1, some 0] F) *
      legUnit ![some 0, some 0, some 1] (legUnit ![some 1, some 0] F) =
    legUnit ![none, some 0, some 1] (legUnit ![some 1, some 0] F) *
      legUnit ![some 0, some 1, some 1] (legUnit ![some 1, some 0] F) * Φ)
  (hS : S * legUnit ![some 1, some 0] F =
    legUnit ![some 1, some 0] (legUnit ![some 1, some 0] F) * E)
  (hEinv : IsInvariantSeries E.val) (hΦinv : IsInvariantSeries Φ.val)
  {t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ} (ht : IsStandardCasimir D t)
  (hqt : IsQuasitriangularTensor t) (hEΦ : IsHexagonPair E Φ) (hE : E.val = halfExp t)
  {c₀ : (formalDeformation V τ hD hq).tensor (formalDeformation V τ hD hq) ⟶
    (formalDeformation V τ hD hq).tensor (formalDeformation V τ hD hq)}
  (hc₀ : c₀.toLinearMap ∘ₗ KZ.squareAction V (legUnit ![some 1, some 0] F).val =
    KZ.squareAction V (legUnit ![some 1, some 0] F).val ∘ₗ
      (TensorProduct.comm (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] V)
        (PowerSeries ℂ ⊗[ℂ] V)).toLinearMap ∘ₗ KZ.squareAction V E.val)

include hs hF hτ hG hS hEinv hΦinv ht hqt hEΦ hE hc₀

/-- At the formal parameter the full twist acts on a singular vector of given colours by the
formal exponential of half the difference of the Casimir values. -/
theorem prefixTwist_apply_of_singular {Y : WeightRepresentation D.weightLattice q}
    (e : formalDeformation V τ hD hq ≅ Y) {c : Y.tensor Y ⟶ Y.tensor Y}
    (hc : tensorHom e.hom e.hom ≫ c = c₀ ≫ tensorHom e.hom e.hom) {N : ℕ}
    {p : Fin N → Module.End ℂ V}
    (hp : ∀ a x, Commute (p a) (LieModule.toEnd ℂ (D.lieAlgebra ℂ) V x)) {g : Fin N → (Y ⟶ Y)}
    (hg : ∀ a, formalDeformationHom V τ hD hq (p a) (hp a) ≫ e.hom = e.hom ≫ g a)
    {κ : Fin N → ℚ}
    (hκ : ∀ a, actProduct (LieModule.toEnd ℂ (D.lieAlgebra ℂ) V) t * p a = (κ a : ℂ) • p a)
    {μ : I → ℤ} {z : (Y.tensorPower N).space} (hz : z ∈ singular (Y.tensorPower N) μ)
    (hfix : ∀ a : Fin N, (powerSingle (g a) N a a.isLt).toLinearMap z = z) :
    (prefixTwist c N N).toLinearMap z =
      (formalExp (((D.casimirValue μ - ∑ a, κ a) / 2 : ℚ) : ℂ) : PowerSeries ℂ) • z := by
  let P := tensorPowerIso e N
  let G := legUnit ![some 1, some 0] F
  let J := (twistedPowerEquiv V τ hD hq G N).trans
    ((LinearEquiv.ofLinearMap P.hom.toLinearMap P.inv.toLinearMap
      (congrArg Hom.toLinearMap P.inv_hom_id) (congrArg Hom.toLinearMap P.hom_inv_id)) :
      ((formalDeformation V τ hD hq).tensorPower N).space ≃ₗ[PowerSeries ℂ]
        (Y.tensorPower N).space)
  have hJ : ∀ (i : ℕ) (hi : i < N - 1) (y : PowerSeries ℂ ⊗[ℂ] (⨂[ℂ] _ : Fin N, V)),
      J (seriesEnd ℂ _ (PowerSeries.C (KZ.exchange V (⟨i, hi⟩ : Fin (N - 1))) *
          seriesAction V N (bracketedExchange Φ E N i).val) y) =
        (pairSeq c N i).toLinearMap (J y) := fun i hi y =>
    (congrArg (fun v => J (seriesEnd ℂ _ _ v)) (J.symm_apply_apply y)).symm.trans
      (LinearMap.congr_fun (seriesPower_exchange τ hD hq e hG hS hEinv hΦinv hc hc₀ ⟨i, hi⟩) (J y))
  obtain ⟨y, rfl⟩ := J.surjective z
  have hy : ∀ m, tensorCoeff ℂ _ m y ∈ classicalSingular D V N μ := by
    refine (twistedPowerEquiv_mem_singular_iff τ hD hq hs hF hτ y).1 ?_
    have h := (singularMap P.inv μ ⟨_, hz⟩).2
    rwa [singularMap_apply, show P.inv.toLinearMap (J y) = _ from
      LinearMap.congr_fun (congrArg Hom.toLinearMap P.hom_inv_id) _] at h
  have hcol : ∀ (a : Fin N) m,
      KZ.placeEnd V a (p a) (tensorCoeff ℂ _ m y) = tensorCoeff ℂ _ m y := fun a m => by
    have h : (PiTensorProduct.map (Pi.mulSingle a (p a) : Fin N → Module.End ℂ V)).baseChange
        (PowerSeries ℂ) y = y := by
      rw [← KZ.placeEnd_eq_map, ← seriesEnd_C]
      refine J.injective ((congrArg (fun v => J (seriesEnd ℂ _ _ v))
        (J.symm_apply_apply y)).symm.trans ?_)
      refine (LinearMap.congr_fun (seriesPower_place τ hD hq e (hp a) (hg a) a) (J y)).trans ?_
      rw [singleSeq, dif_pos a.isLt]
      exact hfix a
    rw [KZ.placeEnd_eq_map]
    exact (KZ.tensorCoeff_baseChange _ y m).symm.trans (congrArg (tensorCoeff ℂ _ m) h)
  have hall : ({a | (a : ℕ) < N} : Finset (Fin N)) = Finset.univ := by simp
  have key := KZ.prefixTwist_apply_of_coeff_highest (c := κ) (μ := μ) hD ht hqt hEΦ hE J hJ
    (le_refl N) (z := y) ?_ ?_ ?_
  · rwa [hall] at key
  · intro m i
    rw [hall]
    exact (mem_classicalSingular.1 (hy m)).1 i
  · intro m i
    rw [hall]
    exact (mem_classicalSingular.1 (hy m)).2 i
  · intro m a _
    rw [KZ.actProduct_placeLie]
    conv_lhs => rw [← hcol a m]
    rw [← Module.End.mul_apply, ← KZ.placeEnd_mul, hκ, map_smul, LinearMap.smul_apply, hcol]

omit [DecidableEq I] hs hF hτ hG hS hEinv hΦinv ht hqt hEΦ hE hc₀ in
/-- If `M` times the form is integral, so is `M` times the difference of Casimir values. -/
theorem exists_intCast_eq_mul_casimirValue {M : ℕ} {eform : (I → ℤ) → (I → ℤ) → ℤ}
    (heform : ∀ μ ν, (eform μ ν : ℚ) = M * D.weightForm μ ν) {m : ℕ} (μ ν : I → ℤ)
    (w : Fin m → I → ℤ) : ∃ z : ℤ, (z : ℚ) =
      M * (D.casimirValue μ - (D.casimirValue ν + ∑ j, D.casimirValue (w j))) := by
  let g : (I → ℤ) → ℤ := fun ρ => D.symmetriserGcd * eform ρ (ρ + fun _ => 2)
  have hg : ∀ ρ, (g ρ : ℚ) = M * D.casimirValue ρ := fun ρ => by
    simp only [g, CartanDatum.casimirValue, Int.cast_mul, Int.cast_natCast, heform]
    ring
  exact ⟨g μ - (g ν + ∑ j, g (w j)), by
    push_cast
    simp only [hg, Finset.mul_sum, mul_sub, mul_add]⟩

section Family

variable [Algebra RegularRing (PowerSeries ℂ)] [Algebra RegularRing ℂ]

omit hc₀ in
/-- At `v = exp (ℏ / (2 M))` the full twist acts on coloured singular vectors by the exponential of
`ℏ` times half the difference of the Casimir values. -/
theorem prefixTwist_apply_exp {M : ℕ} (hM : 0 < M)
    (hφ : baseParameter (PowerSeries ℂ) regularVar = formalExp (1 / (2 * M) : ℂ))
    (hinj : Function.Injective (algebraMap RegularRing (PowerSeries ℂ)))
    {ℏ : ℂ} (hψ : algebraMap RegularRing ℂ regularVar = Complex.exp (ℏ / (2 * M)))
    {eform : (I → ℤ) → (I → ℤ) → ℤ} (heform : ∀ μ ν, (eform μ ν : ℚ) = M * D.weightForm μ ν)
    (hqA : ∀ i, baseParameter (PowerSeries ℂ) (regularVar ^ M) ^ D.d i = FormalQuantumGroup.q d i)
    {c₀ : (formalDeformation V τ hD hqA).tensor (formalDeformation V τ hD hqA) ⟶
      (formalDeformation V τ hD hqA).tensor (formalDeformation V τ hD hqA)}
    (hc₀ : c₀.toLinearMap ∘ₗ KZ.squareAction V (legUnit ![some 1, some 0] F).val =
      KZ.squareAction V (legUnit ![some 1, some 0] F).val ∘ₗ
        (TensorProduct.comm (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] V)
          (PowerSeries ℂ ⊗[ℂ] V)).toLinearMap ∘ₗ KZ.squareAction V E.val)
    {Y L Z : WeightRepresentation D.weightLattice (regularVar ^ M)} {iL : L ⟶ Y} {iZ : Z ⟶ Y}
    {cY : Y.tensor Y ⟶ Y.tensor Y}
    (e : formalDeformation V τ hD hqA ≅ Y.baseChange (PowerSeries ℂ))
    (hcY : tensorHom e.hom e.hom ≫ baseChangePair (PowerSeries ℂ) cY =
      c₀ ≫ tensorHom e.hom e.hom)
    {R : Type} {π : Option R → Module.End ℂ V}
    (hπ : ∀ c x, Commute (π c) (LieModule.toEnd ℂ (D.lieAlgebra ℂ) V x))
    {gY : Option R → (Y ⟶ Y)}
    (hπg : ∀ c, formalDeformationHom V τ hD hqA (π c) (hπ c) ≫ e.hom =
      e.hom ≫ mapBaseChange (PowerSeries ℂ) (gY c))
    {gZ : R → (Z ⟶ Z)} (hL : iL ≫ gY none = iL)
    (hZ : ∀ r, iZ ≫ gY (some r) = gZ r ≫ iZ) (hgZ : ∀ r, gZ r ≫ gZ r = gZ r)
    {w : Option R → I → ℤ}
    (hcas : ∀ c, actProduct (LieModule.toEnd ℂ (D.lieAlgebra ℂ) V) t * π c =
      (D.casimirValue (w c) : ℂ) • π c)
    {m : ℕ} (r : Fin m → R) (μ : I → ℤ)
    (hν : singular ((L.tensor (Z.tensorPower m)).baseChange ℂ) (w none + μ) =
      (singular (L.tensor (Z.tensorPower m)) (w none + μ)).baseChange ℂ) :
    ∀ x ∈ singular ((L.baseChange ℂ).tensor ((Z.baseChange ℂ).tensorPower m)) (w none + μ),
      (prefixTwist (baseChangePair ℂ cY) (m + 1) (m + 1)).toLinearMap
          ((prefixIncl (mapBaseChange ℂ iL) (mapBaseChange ℂ iZ) m).toLinearMap
            ((tensorLeftHom (L.baseChange ℂ) _
              (prefixColour (fun a => mapBaseChange ℂ (gZ a)) m r)).toLinearMap x)) =
        Complex.exp (ℏ * (((D.casimirValue (w none + μ) - D.casimirValue (w none) -
          ∑ j, D.casimirValue (w (some (r j)))) / 2 : ℚ) : ℂ)) •
        (prefixIncl (mapBaseChange ℂ iL) (mapBaseChange ℂ iZ) m).toLinearMap
            ((tensorLeftHom (L.baseChange ℂ) _
              (prefixColour (fun a => mapBaseChange ℂ (gZ a)) m r)).toLinearMap x) := by
  obtain ⟨z, hz⟩ := exists_intCast_eq_mul_casimirValue heform (w none + μ) (w none)
    fun j => w (some (r j))
  intro x hx
  refine (prefixTwist_eq_smul_of_baseChange (PowerSeries ℂ) hinj ℂ iL iZ cY gZ r
    ((regularVar ^ z : RegularRingˣ) : RegularRing) (fun y hy => ?_) hν x hx).trans ?_
  · let h : (L.baseChange (PowerSeries ℂ)).tensor ((Z.baseChange (PowerSeries ℂ)).tensorPower m) ⟶
        (Y.baseChange (PowerSeries ℂ)).tensorPower (m + 1) :=
      (tensorLeftHom (L.baseChange (PowerSeries ℂ)) _
          (prefixColour (fun a => mapBaseChange (PowerSeries ℂ) (gZ a)) m r) :
        (L.baseChange (PowerSeries ℂ)).tensor _ ⟶ _) ≫
      prefixIncl (mapBaseChange (PowerSeries ℂ) iL) (mapBaseChange (PowerSeries ℂ) iZ) m
    let c : Fin (m + 1) → Option R := Fin.cons none fun j => some (r j)
    have hfix : ∀ a : Fin (m + 1),
        (powerSingle (mapBaseChange (PowerSeries ℂ) (gY (c a))) (m + 1) a a.isLt).toLinearMap
          (h.toLinearMap y) = h.toLinearMap y := fun a => by
      have := colouredIncl_comp_powerSingle
        (iL := mapBaseChange (PowerSeries ℂ) iL) (iZ := mapBaseChange (PowerSeries ℂ) iZ)
        (g₀ := mapBaseChange (PowerSeries ℂ) (gY none))
        (gY := fun s => mapBaseChange (PowerSeries ℂ) (gY (some s)))
        (gZ := fun s => mapBaseChange (PowerSeries ℂ) (gZ s))
        (by rw [← mapBaseChange_comp, hL]) (fun s => by
          rw [← mapBaseChange_comp, hZ, mapBaseChange_comp])
        (fun s => by rw [← mapBaseChange_comp, hgZ]) r a
      rw [show (Fin.cons (mapBaseChange (PowerSeries ℂ) (gY none)) (fun j =>
            mapBaseChange (PowerSeries ℂ) (gY (some (r j)))) : Fin (m + 1) → _) a =
          mapBaseChange (PowerSeries ℂ) (gY (c a)) by
            cases a using Fin.cases <;> rfl] at this
      exact LinearMap.congr_fun (congrArg Hom.toLinearMap this) y
    have key := prefixTwist_apply_of_singular τ hD hqA hs hF hτ hG hS hEinv hΦinv ht hqt hEΦ hE
      hc₀ e hcY (p := fun a => π (c a)) (fun a => hπ _) (g := fun a =>
        mapBaseChange (PowerSeries ℂ) (gY (c a))) (fun a => hπg _)
      (κ := fun a => D.casimirValue (w (c a))) (fun a => hcas _)
      (μ := w none + μ) (singularMap h _ ⟨y, hy⟩).2 hfix
    refine key.trans (congrArg (· • _) ?_)
    have h := congrArg Units.val (baseParameter_regularVar_zpow_formalExp hM hφ hz)
    simp only [baseParameter, Units.coe_map, MonoidHom.coe_coe] at h
    rw [h]
    simp [c, Fin.sum_univ_succ]
  · refine congrArg (· • _) ?_
    have h := congrArg Units.val (baseParameter_regularVar_zpow_exp hM hψ hz)
    simp only [baseParameter, Units.coe_map, MonoidHom.coe_coe, Units.val_mk0] at h
    rw [h, sub_sub]
    congr 1
    push_cast
    ring

end Family

end Canon.WeightRepresentation

end
