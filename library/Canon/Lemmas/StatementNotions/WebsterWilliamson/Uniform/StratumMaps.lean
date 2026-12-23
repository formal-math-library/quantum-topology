import Canon.Lemmas.StatementNotions.WebsterWilliamson.ConstantPurity
import Canon.Lemmas.StatementNotions.WebsterWilliamson.RationalOrthogonality
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ConstantConstructible
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Constructible
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.RationalComplex
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.StratumWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.Complexes
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.StalkSystems
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.Torsion

/-!
# Maps to constant sheaves of larger weight

On a stratum, a map from a cohomology sheaf of an equivariant complex to a constant sheaf of larger
weight is torsion: both sheaves are uniform, and the maps of the stalks at the points over finite
fields are torsion.

## Main results

* `WebsterWilliamson.exists_smul_eq_zero_of_hasStratumWeights`: the maps on a stratum.
* `WebsterWilliamson.Charts.IsPerverse.eq_zero_of_hasStratumWeights`: maps of perverse complexes.
-/

open CategoryTheory DerivedCategory Limits TensorProduct

namespace WebsterWilliamson

open Charts QuotientStack

/-- The constant sheaf with values in a projective system of finite modules is uniform. -/
theorem uniformSystem_constantSystem {k : Type} [Field k] [Fintype k] {S : QuotientStack k}
    {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F] {R : Type} [CommRing R]
    {M : ℕᵒᵖ ⥤ ModuleCat.{0} R} [∀ m, Finite (M.obj m)] (θ : Aut M) :
    uniformSystem S F R (Weil.constantSystem S F θ) := fun p Z _ hZ ↦
  ⟨Set.univ, isOpen_univ, by simpa using hZ.1, fun m ↦
    (Weil.isLocallyConstantOn_constantSheaf (M.obj m) _).isConstantOver
      fun f ↦ Weil.isInverseImage_constantSheaf _ f⟩

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

instance {V : ModuleCat.{0} (IntegerRing E)} [Module.Finite (IntegerRing E) V] (m : ℕᵒᵖ) :
    Finite (((Weil.adicSystem ℓ).obj V).obj m) := by
  let A := IntegerRing E ⧸ Ideal.span {(ℓ : IntegerRing E)} ^ m.unop
  have : Finite A := finite_quotient_span_pow ℓ (IntegerRing E) m.unop
  exact (Module.finite_of_finite A : Finite (A ⊗[IntegerRing E] V))

/-- On a stratum, let a map from a cohomology sheaf of an equivariant complex to a constant sheaf
increase the weights. Then a power of `ℓ` kills it. -/
theorem exists_smul_eq_zero_of_hasStratumWeights
    {K L : Plus (WeilSheaf (braidStack w k) F (IntegerRing E))}
    (hK : constructibleComplex (braidStack w k) F (IntegerRing E) ℓ K) {J : Finset (Fin w.length)}
    {d a b : ℤ} (hab : a < b) (ha : HasStalkWeights ((Plus.homologyFunctor _ d).obj
      ((toSystem _ F _).mapDerivedPlus.obj K)) (Set.Iic a))
    (hb : HasStratumWeights ℓ J true L d (Set.Ici b))
    (g : (Plus.homologyFunctor _ d).obj (stratumPart J false K) ⟶
      (Plus.homologyFunctor _ d).obj (stratumPart J true L)) : ∃ N : ℕ, ℓ ^ N • g = 0 := by
  let T := toSystem (braidStack w k) F (IntegerRing E)
  obtain ⟨e⟩ := nonempty_stratumPart_toSystem_iso J false K
  obtain ⟨e'⟩ := nonempty_stratumPart_toSystem_iso J true L
  let i := ((T.mapDerivedPlusHomologyIso d).app _).symm ≪≫ (Plus.homologyFunctor _ d).mapIso e
  let i' := ((T.mapDerivedPlusHomologyIso d).app _).symm ≪≫ (Plus.homologyFunctor _ d).mapIso e'
  obtain ⟨⟨V, φ, _, _, u, u', m, hu, -⟩, hL⟩ := hasStratumWeights_iff.1 hb
  have hK' : Weil.latticeComplex _ F E (T.mapDerivedPlus.obj K) :=
    latticeComplex_toSystem _ F E ⟨K, hK⟩
  let f := i.inv ≫ T.map g ≫ i'.hom
  obtain ⟨N, hN⟩ := exists_smul_eq_zero_of_isUniform
    (uniformSystem_stratumPart (cohomologyProperty_uniformSystem hK') J d)
    (uniformSystem_stratumPart (prop_homologyFunctor_obj (P := uniformSystem _ F _) le_rfl
      (ObjectProperty.le_triangEnvelope _ _ (ObjectProperty.prop_map_obj _ _
        (uniformSystem_constantSystem ((Weil.adicSystem ℓ).mapIso φ))))) J 0)
    (braidStack.isAtlas_universalPoint w k) (ℓ := ℓ) (f ≫ u) fun P n φ hn ↦ by
      obtain ⟨N, hN⟩ := exists_smul_memberStalk_eq_zero f
        (Set.disjoint_left.2 fun _ h h' ↦ (h.trans_lt hab).not_ge h')
        ((hasStalkWeights_iff_stratumPart _ d).1 ha J) hL
        (isNearlyAdic_stratumPart J (isNearlyAdic_homology hK' d P)) hn φ
      exact ⟨N, fun m ↦ by rw [Functor.map_comp, ← Preadditive.nsmul_comp, hN, zero_comp]⟩
  refine ⟨N + m, T.map_injective ?_⟩
  have h₁ : (ℓ ^ N • (f ≫ u)) ≫ u' = 0 := by rw [hN, zero_comp]
  rw [Preadditive.nsmul_comp, Category.assoc, hu, Preadditive.comp_nsmul, Category.comp_id,
    ← mul_smul, ← pow_add] at h₁
  have h₂ : T.map g = i.hom ≫ f ≫ i'.inv := by simp [f]
  rw [T.map_nsmul, h₂, ← Preadditive.comp_nsmul, ← Preadditive.nsmul_comp, h₁, zero_comp, comp_zero,
    T.map_zero]

/-- There are no maps from a perverse complex to a perverse complex that has larger weights on the
strata. -/
theorem Charts.IsPerverse.eq_zero_of_hasStratumWeights [NeZero (ℓ : k)]
    {K L : RationalComplex (braidStack w k) F E} (hK : IsPerverse K) (hL : IsPerverse L) {a b : ℤ}
    (h : HasWeightLE a K) (h' : HasConstantWeightGE b L) (hab : a < b) (f : K ⟶ L) : f = 0 := by
  obtain ⟨X, hX, r⟩ := hasLattice_iff.1 h
  have h₀ : HasLattice (fun X ↦ constructibleComplex _ F _ ℓ X ∧ ∀ j, HasStalkWeights
    ((Plus.homologyFunctor _ j).obj ((toSystem _ F _).mapDerivedPlus.obj X)) (Set.Iic (a + j))) K :=
    hasLattice_iff.2 ⟨X, ⟨X.property, fun j ↦ (hX j).hasStalkWeights⟩, r⟩
  exact HasLattice.eq_zero_of_isTorsionBetween hK h₀ h₀ hL h' (fun _ _ _ _ _ hX _ hX' hY hY' ↦
    exists_isTorsionBetween_of_homology (fun J ↦ (hX.2 J _ (stratumDim_eq J)).1)
      (fun J ↦ (hY.2 J _ (stratumDim_eq J)).2) fun J f g ↦ by
        obtain ⟨N, hN⟩ := exists_smul_eq_zero_of_hasStratumWeights hX'.1 (by lia) (hX'.2 _)
          (hY' J _) g
        exact ⟨N, by rw [← Preadditive.comp_nsmul, hN, comp_zero]⟩) f

end WebsterWilliamson
