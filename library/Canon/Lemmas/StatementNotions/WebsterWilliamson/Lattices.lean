import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.Torsion
import Canon.StatementNotions.WebsterWilliamson.Charts.RationalComplex

/-!
# Lattices

A complex with coefficients in the algebraic closure of the `ℓ`-adic numbers is a direct summand of
a complex that has a lattice. There are no maps between two complexes, if a power of `ℓ` kills all
maps between the lattices.

## Main results

* `WebsterWilliamson.isZero_ofLattice_iff`: the complexes that vanish.
* `WebsterWilliamson.Charts.HasLattice.shift`: a lattice for a shifted complex.
* `WebsterWilliamson.Charts.HasLattice.eq_zero`,
  `WebsterWilliamson.Charts.HasLattice.eq_zero_of_isTorsionBetween`: maps that vanish.
-/

open CategoryTheory Limits Idempotents

noncomputable section

namespace WebsterWilliamson

open Charts

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  {P P' : ObjectProperty (DerivedCategory.Plus (WeilSheaf S F (IntegerRing E)))}
  {K L : RationalComplex S F E}

instance (P : ObjectProperty (DerivedCategory.Plus (WeilSheaf S F (IntegerRing E)))) :
    (HasLattice P : ObjectProperty (RationalComplex S F E)).IsStableUnderRetracts :=
  inferInstanceAs (ObjectProperty.retractClosure _).IsStableUnderRetracts

theorem hasLattice_iff : HasLattice P K ↔
    ∃ X : (constructibleComplex S F (IntegerRing E) ℓ).FullSubcategory, P X.obj ∧
      Nonempty (Retract K ((ofLattice S F E).obj X)) :=
  ⟨fun ⟨_, ⟨X, hX, ⟨e⟩⟩, ⟨r⟩⟩ ↦ ⟨X, hX, ⟨r.trans (.ofIso e.symm)⟩⟩,
    fun ⟨X, hX, r⟩ ↦ ⟨_, ⟨X, hX, ⟨Iso.refl _⟩⟩, r⟩⟩

theorem hasLattice_ofLattice {X : (constructibleComplex S F (IntegerRing E) ℓ).FullSubcategory}
    (hX : P X.obj) : HasLattice P ((ofLattice S F E).obj X) :=
  hasLattice_iff.2 ⟨X, hX, ⟨.refl _⟩⟩

/-- A complex with a lattice vanishes if and only if a power of `ℓ` kills the lattice. -/
theorem isZero_ofLattice_iff {X : (constructibleComplex S F (IntegerRing E) ℓ).FullSubcategory} :
    IsZero ((ofLattice S F E).obj X) ↔ ∃ m : ℕ, ℓ ^ m • 𝟙 X = 0 :=
  ScalarExtension.isZero_iff

/-- A complex with a shifted lattice is a shifted complex. -/
noncomputable def ofLatticeShiftIso
    {X Y : (constructibleComplex S F (IntegerRing E) ℓ).FullSubcategory} {a : ℤ}
    (e : X.obj ≅ Y.obj⟦a⟧) : (ofLattice S F E).obj X ≅ ((ofLattice S F E).obj Y)⟦a⟧ :=
  let A := constructibleComplex S F (IntegerRing E) ℓ
  (ofLattice S F E).mapIso (A.ι.preimageIso (e ≪≫ (A.ι.commShiftIso a).symm.app Y)) ≪≫
    ((ofLattice S F E).commShiftIso a).app Y

/-- A shifted complex has a shifted lattice. -/
theorem Charts.HasLattice.shift (h : HasLattice P K) (a : ℤ)
    (hP : ∀ L L', (L' ≅ L⟦a⟧) → P L → P' L') : HasLattice P' (K⟦a⟧) := by
  obtain ⟨X, hX, ⟨r⟩⟩ := hasLattice_iff.1 h
  exact hasLattice_iff.2 ⟨X⟦a⟧, hP _ _
    (((constructibleComplex S F (IntegerRing E) ℓ).ι.commShiftIso a).app X) hX,
      ⟨(r.map (shiftFunctor _ a)).trans (.ofIso (((ofLattice S F E).commShiftIso a).symm.app X))⟩⟩

/-- There are no maps between two complexes, if a power of `ℓ` kills all maps between lattices. -/
theorem Charts.HasLattice.eq_zero (h : HasLattice P K) (h' : HasLattice P' L) {a : ℤ}
    (hP : ∀ X Y, P X → P' Y → ∀ f : X ⟶ Y⟦a⟧, ∃ n : ℕ, ℓ ^ n • f = 0) (f : K ⟶ L⟦a⟧) : f = 0 := by
  obtain ⟨X, hX, ⟨r⟩⟩ := hasLattice_iff.1 h
  obtain ⟨Y, hY, ⟨s⟩⟩ := hasLattice_iff.1 h'
  let A := constructibleComplex S F (IntegerRing E) ℓ
  refine ScalarExtension.eq_zero_of_retract (Fact.out : ℓ.Prime).ne_zero r s (fun g ↦ ?_) f
  obtain ⟨n, hn⟩ := hP _ _ hX hY (A.ι.map g ≫ (A.ι.commShiftIso a).hom.app Y)
  refine ⟨n, A.ι.map_injective ((cancel_mono ((A.ι.commShiftIso a).hom.app Y)).1 ?_)⟩
  rw [Functor.map_nsmul, Preadditive.nsmul_comp, hn, Functor.map_zero, zero_comp]

/-- There are no maps between two complexes with several lattices, if powers of `ℓ` kill the maps
between endomorphisms of the first lattices that factor through the other ones. -/
theorem Charts.HasLattice.eq_zero_of_isTorsionBetween
    {P'' Q Q' : ObjectProperty (DerivedCategory.Plus (WeilSheaf S F (IntegerRing E)))}
    (hK : HasLattice P K) (hK' : HasLattice P' K) (hK'' : HasLattice P'' K) (hL : HasLattice Q L)
    (hL' : HasLattice Q' L) (h : ∀ X X' X'' Y Y', P X → P' X' → P'' X'' → Q Y → Q' Y' →
      ∃ m, IsTorsionBetween ℓ m X X' X'' Y Y') (f : K ⟶ L) : f = 0 := by
  obtain ⟨X, hX, ⟨r⟩⟩ := hasLattice_iff.1 hK
  obtain ⟨X', hX', ⟨r'⟩⟩ := hasLattice_iff.1 hK'
  obtain ⟨X'', hX'', ⟨r''⟩⟩ := hasLattice_iff.1 hK''
  obtain ⟨Y, hY, ⟨s⟩⟩ := hasLattice_iff.1 hL
  obtain ⟨Y', hY', ⟨s'⟩⟩ := hasLattice_iff.1 hL'
  obtain ⟨m, hm⟩ := h _ _ _ _ _ hX hX' hX'' hY hY'
  exact ScalarExtension.eq_zero_of_isTorsionBetween (Fact.out : ℓ.Prime).ne_zero
    (hm.of_map (constructibleComplex S F (IntegerRing E) ℓ).ι) r r' r'' s s' f

end WebsterWilliamson
