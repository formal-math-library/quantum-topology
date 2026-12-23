import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.FormalLink
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.Model
import Canon.Other.Proofs.Lemmas.QuantumGroup.DeformationUnique
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.Specialisation

/-!
# The formal deformation of a coloured sum

The formal deformation of a coloured sum of representations at parameter one is isomorphic to the
extension to formal series of the coloured sum of families with the same weight multiplicities,
by an isomorphism that carries the units to the units.

## Main definitions

* `Canon.WeightRepresentation.formalDeformationFunctor`: the deformation as a functor of the
  representation at parameter one.

## Main results

* `Canon.WeightRepresentation.exists_formalDeformation_iso_colourSum`
* `Canon.WeightRepresentation.exists_formalDeformation_iso_family`
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Canon

/-- Isomorphisms of the summands give an isomorphism of the sums that carries a morphism between
two summands to the corresponding one. -/
theorem exists_iso_of_split {C : Type*} [Category C] [Preadditive C] {ι : Type*} [Fintype ι]
    {A B : ι → C} (e : ∀ r, A r ≅ B r) {X Y : C} (i : ∀ r, A r ⟶ X) (p : ∀ r, X ⟶ A r)
    (j : ∀ r, B r ⟶ Y) (p' : ∀ r, Y ⟶ B r) (hi : ∀ r, i r ≫ p r = 𝟙 _)
    (hi' : ∀ r s, r ≠ s → i r ≫ p s = 0) (hp : ∑ r, p r ≫ i r = 𝟙 X)
    (hj : ∀ r, j r ≫ p' r = 𝟙 _) (hj' : ∀ r s, r ≠ s → j r ≫ p' s = 0)
    (hp' : ∑ r, p' r ≫ j r = 𝟙 Y) :
    ∃ E : X ≅ Y, ∀ (a b : ι) (t : A a ⟶ A b) (t' : B a ⟶ B b),
      t ≫ (e b).hom = (e a).hom ≫ t' →
        (p a ≫ t ≫ i b) ≫ E.hom = E.hom ≫ p' a ≫ t' ≫ j b := by
  classical
  have hA : ∀ r, i r ≫ ∑ s, p s ≫ (e s).hom ≫ j s = (e r).hom ≫ j r := fun r => by
    rw [Preadditive.comp_sum, Finset.sum_eq_single r
      (fun s _ h => by rw [reassoc_of% (hi' r s h.symm), Limits.zero_comp])
      (fun h => absurd (Finset.mem_univ r) h), reassoc_of% (hi r)]
  have hB : ∀ r, j r ≫ ∑ s, p' s ≫ (e s).inv ≫ i s = (e r).inv ≫ i r := fun r => by
    rw [Preadditive.comp_sum, Finset.sum_eq_single r
      (fun s _ h => by rw [reassoc_of% (hj' r s h.symm), Limits.zero_comp])
      (fun h => absurd (Finset.mem_univ r) h), reassoc_of% (hj r)]
  refine ⟨⟨∑ s, p s ≫ (e s).hom ≫ j s, ∑ s, p' s ≫ (e s).inv ≫ i s, ?_, ?_⟩,
    fun a b t t' h => ?_⟩
  · simp [Preadditive.sum_comp, Category.assoc, hB, hp]
  · simp [Preadditive.sum_comp, Category.assoc, hA, hp']
  · simp only [Category.assoc, hA, reassoc_of% h, Preadditive.sum_comp]
    rw [Finset.sum_eq_single a
      (fun s _ hs => by rw [reassoc_of% (hj' s a hs), Limits.zero_comp, Limits.comp_zero,
        Limits.comp_zero])
      (fun hn => absurd (Finset.mem_univ a) hn), reassoc_of% (hj a)]

namespace WeightRepresentation

open FormalQuantumGroup QuantumGroup SerreAlgebra

variable {I : Type} [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ}
  (τ : EnvelopingTrivialisation D d) (hD : D.IsFiniteType) {q : (PowerSeries ℂ)ˣ}
  (hq : ∀ i, q ^ D.d i = FormalQuantumGroup.q d i)

/-- A representation at parameter one extended to formal series and carried through a
trivialisation, as a functor. -/
def formalDeformationFunctor :
    WeightRepresentation D.weightLattice (1 : ℂˣ) ⥤ WeightRepresentation D.weightLattice q where
  obj U := τ.deform (U.baseChangeOne (PowerSeries ℂ)) hD hq
  map {U U'} f := (τ.deformFunctor hD hq).map
    (show U.baseChangeOne (PowerSeries ℂ) ⟶ U'.baseChangeOne (PowerSeries ℂ) from
      ⟨f.toLinearMap.baseChange (PowerSeries ℂ), (mapBaseChange (PowerSeries ℂ) f).map_mem,
        (mapBaseChange (PowerSeries ℂ) f).comm_E, (mapBaseChange (PowerSeries ℂ) f).comm_F⟩)
  map_id _ := hom_ext LinearMap.baseChange_id
  map_comp _ _ := hom_ext (LinearMap.baseChange_comp _ _)

instance : (formalDeformationFunctor τ hD hq).Additive where
  map_add {_ _ f g} := hom_ext (LinearMap.baseChange_add f.toLinearMap g.toLinearMap)

/-- The formal deformation of a coloured sum at parameter one, as a module, is the extension of
the coloured sum of families with the same weight multiplicities, units going to units. -/
theorem exists_formalDeformation_iso_colourSum {C : Type} [Fintype C] [DecidableEq C]
    (w : C → I → ℤ) {A : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] {qA : Aˣ}
    (P : (I → ℤ) → WeightRepresentation D.weightLattice qA)
    (Q : (I → ℤ) → WeightRepresentation D.weightLattice (1 : ℂˣ)) [Algebra A (PowerSeries ℂ)]
    (τ : EnvelopingTrivialisation D d)
    (hq : ∀ i, baseParameter (PowerSeries ℂ) qA ^ D.d i = FormalQuantumGroup.q d i)
    (hne : ∀ n : ℕ, 0 < n → baseParameter (PowerSeries ℂ) qA ^ n ≠ 1)
    (h1 : PowerSeries.constantCoeff (baseParameter (PowerSeries ℂ) qA : PowerSeries ℂ) = 1)
    (hrank : ∀ c μ, Module.finrank ℂ ((Q (w c)).weightSpace μ) =
      Module.finrank A ((P (w c)).weightSpace μ)) :
    letI U := piRep fun c => Q (w c)
    letI := LieRingModule.compLieHom U.space (serreAction U)
    letI : LieModule ℂ (D.lieAlgebra ℂ) U.space := LieModule.compLieHom U.space (serreAction U)
    ∃ e : formalDeformation U.space τ hD hq ≅
        (piRep fun c => P (w c)).baseChange (PowerSeries ℂ),
      ∀ (u : ColourPair w)
        (hu : ∀ x, Commute (colourUnit Q w u).toLinearMap
          (LieModule.toEnd ℂ (D.lieAlgebra ℂ) U.space x)),
        formalDeformationHom U.space τ hD hq (colourUnit Q w u).toLinearMap hu ≫ e.hom =
          e.hom ≫ mapBaseChange (PowerSeries ℂ) (colourUnit P w u) := by
  let U := piRep fun c => Q (w c)
  let := LieRingModule.compLieHom U.space (serreAction U)
  let : LieModule ℂ (D.lieAlgebra ℂ) U.space := LieModule.compLieHom U.space (serreAction U)
  let F := formalDeformationFunctor τ hD hq
  let T := PowerSeries ℂ
  have hε : ∀ x : Set.range w, Nonempty (F.obj (Q x.1) ≅ (P x.1).baseChange T) := by
    rintro ⟨_, c, rfl⟩
    refine nonempty_iso_of_finrank_eq_series hD hne h1 _ _ fun μ => ?_
    exact ((finrank_baseChangeOne_weightSpace (T := T) (Q (w c)) μ).trans (hrank c μ)).trans
      ((P (w c)).finrank_baseChangeWeightSpace T μ).symm
  let ε := fun x => (hε x).some
  have hnat : ∀ (x y : Set.range w) (h : x.1 = y.1),
      F.map (eqToHom (congrArg Q h)) ≫ (ε y).hom =
        (ε x).hom ≫ mapBaseChange T (eqToHom (congrArg P h)) := by
    rintro ⟨x, _⟩ ⟨y, _⟩ (rfl : x = y)
    simp [mapBaseChange_id]
  let M : ∀ {V W : WeightRepresentation D.weightLattice qA},
      (V ⟶ W) →+ (V.baseChange T ⟶ W.baseChange T) :=
    AddMonoidHom.mk' (mapBaseChange T) (mapBaseChange_add T)
  obtain ⟨E, hE⟩ := exists_iso_of_split (fun c => ε ⟨w c, c, rfl⟩)
    (fun c => F.map (piIncl (fun c => Q (w c)) c)) (fun c => F.map (piProj (fun c => Q (w c)) c))
    (fun c => M (piIncl (fun c => P (w c)) c)) (fun c => M (piProj (fun c => P (w c)) c))
    (fun c => by rw [← F.map_comp, piIncl_piProj_self, F.map_id])
    (fun r s h => by rw [← F.map_comp, piIncl_piProj_of_ne _ h, F.map_zero])
    (by simp only [← F.map_comp]; rw [← F.map_sum, sum_piProj_piIncl, F.map_id])
    (fun c => by
      change mapBaseChange T _ ≫ mapBaseChange T _ = _
      rw [← mapBaseChange_comp, piIncl_piProj_self, mapBaseChange_id])
    (fun r s h => by
      change mapBaseChange T _ ≫ mapBaseChange T _ = _
      rw [← mapBaseChange_comp, piIncl_piProj_of_ne _ h]
      exact map_zero M)
    (by
      change ∑ c, mapBaseChange T _ ≫ mapBaseChange T _ = _
      simp only [← mapBaseChange_comp]
      exact (map_sum M _ _).symm.trans (by rw [sum_piProj_piIncl]; exact mapBaseChange_id T _))
  obtain ⟨e₀, he₀⟩ := exists_iso_ofLieModule U hD
  refine ⟨F.mapIso e₀.symm ≪≫ E, fun u hu => ?_⟩
  have hfun : formalDeformationHom U.space τ hD hq (colourUnit Q w u).toLinearMap hu =
      F.map (e₀.inv ≫ colourUnit Q w u ≫ e₀.hom) := by
    refine hom_ext (congrArg (LinearMap.baseChange T) (LinearMap.ext fun x => ?_))
    have hinv : e₀.inv.toLinearMap x = x := by
      conv_lhs => rw [← he₀ x]
      exact LinearMap.congr_fun (congrArg Hom.toLinearMap e₀.hom_inv_id) x
    change (colourUnit Q w u).toLinearMap x =
      e₀.hom.toLinearMap ((colourUnit Q w u).toLinearMap (e₀.inv.toLinearMap x))
    rw [he₀, hinv]
  rw [hfun]
  change F.map _ ≫ F.map e₀.inv ≫ E.hom = (F.map e₀.inv ≫ E.hom) ≫ _
  rw [← F.map_comp_assoc]
  simp only [Category.assoc, e₀.hom_inv_id, F.map_comp]
  congr 1
  simp only [colourUnit, F.map_comp, mapBaseChange_comp]
  exact (congrArg (_ ≫ ·) ((congrArg (· ≫ E.hom) (F.map_id _)).trans (Category.id_comp _))).trans
    (hE u.1.1 u.1.2 _ _ (hnat ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ u.2))

/-- At the formal point `v = exp (ℏ / (2 M))` the formal deformation of a coloured sum of simples
at parameter one is the extension of the coloured sum of families that specialise to them at
`v = 1`. -/
theorem exists_formalDeformation_iso_family {C : Type} [Fintype C] [DecidableEq C]
    (w : C → I → ℤ) {M : ℕ} (hM : 0 < M) [Algebra RegularRing (PowerSeries ℂ)]
    (hφ : baseParameter (PowerSeries ℂ) regularVar = formalExp (1 / (2 * M) : ℂ))
    (P : (I → ℤ) → WeightRepresentation D.weightLattice (regularVar ^ M))
    (Q : (I → ℤ) → WeightRepresentation D.weightLattice (1 : ℂˣ))
    (hP : ∀ c (T : Type) [Field T] [CharZero T] [Algebra RegularRing T],
      (baseParameter T (regularVar ^ M) = 1 ∨
        ∀ n : ℕ, 0 < n → baseParameter T (regularVar ^ M) ^ n ≠ 1) →
      ∃ v φ, IsHighest ((P (w c)).baseChange T) (w c) v φ)
    (hQ : ∀ c, ∃ v φ, IsHighest (Q (w c)) (w c) v φ) (τ : EnvelopingTrivialisation D d)
    (hq : ∀ i, baseParameter (PowerSeries ℂ) (regularVar ^ M) ^ D.d i =
      FormalQuantumGroup.q d i) :
    letI U := piRep fun c => Q (w c)
    letI := LieRingModule.compLieHom U.space (serreAction U)
    letI : LieModule ℂ (D.lieAlgebra ℂ) U.space := LieModule.compLieHom U.space (serreAction U)
    ∃ e : formalDeformation U.space τ hD hq ≅
        (piRep fun c => P (w c)).baseChange (PowerSeries ℂ),
      ∀ (u : ColourPair w)
        (hu : ∀ x, Commute (colourUnit Q w u).toLinearMap
          (LieModule.toEnd ℂ (D.lieAlgebra ℂ) U.space x)),
        formalDeformationHom U.space τ hD hq (colourUnit Q w u).toLinearMap hu ≫ e.hom =
          e.hom ≫ mapBaseChange (PowerSeries ℂ) (colourUnit P w u) := by
  have hq0 : baseParameter (PowerSeries ℂ) (regularVar ^ M) = formalExp (1 / 2 : ℂ) := by
    rw [← zpow_natCast, baseParameter_regularVar_zpow_formalExp hM hφ (w := 1) (by simp)]
    simp
  refine exists_formalDeformation_iso_colourSum hD w P Q τ hq
    (hq0 ▸ fun n hn => formalExp_pow_ne_one (by norm_num) n hn)
    (by rw [hq0]; simp [formalExp, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_rescale]) fun c μ => ?_
  let := (regularHom (1 : ℂˣ) fun n => isUnit_geom_of_pow_ne_one (Or.inl rfl) n).toAlgebra
  have h1 : baseParameter ℂ (regularVar ^ M) = (1 : ℂˣ) := by
    rw [baseParameter, map_pow]
    exact (congrArg (· ^ M) (map_regularVar (1 : ℂˣ) _)).trans (one_pow M)
  obtain ⟨v, φ, h⟩ := hQ c
  exact h.finrank_weightSpace_eq h1 (hP c ℂ (Or.inl h1)) μ

end WeightRepresentation

end Canon

end
