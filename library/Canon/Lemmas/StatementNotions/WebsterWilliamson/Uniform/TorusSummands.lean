import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.RationalComplex
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.FiniteStalks
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.LatticeEquivalence
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.StrataSupport
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.TorusPoint

/-!
# The constant sheaf at a point of a torus is not constructible along the torus

The torus is one stratum. A map from the constant sheaf at a point to a complex that is
constructible along the torus vanishes on the cohomology sheaves. So the constant sheaf is not a
direct summand of such a complex.

## Main definitions and results

* `WebsterWilliamson.Weil.pointSheaf k F E`: the constant sheaf at the point `1` of the torus.
* `WebsterWilliamson.Weil.not_isConstructibleAlongStrata_pointComplex`
* `WebsterWilliamson.Weil.not_hasLattice_pointSheaf`
-/

open CategoryTheory DerivedCategory Limits

namespace WebsterWilliamson.Weil

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F]
  {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  [FiniteDimensional ℚ_[ℓ] E]

/-- No power of `ℓ` is a sum of endomorphisms that factor through a lattice that is constructible
along the torus. -/
theorem not_isSummandUpTo_pointComplex {M : Plus (WeilSystem (strand k) F (IntegerRing E))}
    (hM : IsConstructibleAlongStrata M) (hM' : latticeComplex _ F E M) (a : ℤ) :
    ¬ IsSummandUpTo ℓ ((pointComplex k F E)⟦a⟧) M := fun h ↦ by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  obtain ⟨x, hx⟩ := strand.exists_mem (k := k) (F := F)
  let T := restriction F (strand.function k).openPart (IntegerRing E)
  let H := Plus.homologyFunctor (WeilSystem (strand k) F (IntegerRing E)) (-a)
  obtain ⟨m, hm⟩ := h H.mapAddHom.ker fun f g ↦ by
    have hf : H.map f = 0 := braidStack.homologyFunctor_map_eq_zero
      ((latticeComplex _ F E).le_shift a _ latticeComplex_pointComplex) (hM.isLocallyConstantOn hM')
      (fun J ↦ ⟨x, hx, fun a ↦ a.elim0⟩)
      (((shiftFunctor _ a).map_isZero isZero_restriction_pointComplex).of_iso
        ((T.mapDerivedPlus.commShiftIso a).app _)) _ f
    exact (H.map_comp f g).trans (by rw [hf, zero_comp])
  obtain ⟨i⟩ := nonempty_pointComplex_iso (k := k) (F := F) (E := E)
  obtain ⟨e⟩ := nonempty_homology_iso ⟨(shiftFunctor _ a).mapIso i⟩ rfl
  have hm' : ℓ ^ m • 𝟙 (H.obj ((pointComplex k F E)⟦a⟧)) = 0 := by
    rw [← H.map_id, ← H.map_nsmul]
    exact hm
  exact pow_smul_id_skyscraper_ne_zero m (nsmul_id_eq_zero_of_iso (G := 𝟭 _) e hm')

/-- The constant sheaf at a point is not constructible along the torus. -/
theorem not_isConstructibleAlongStrata_pointComplex (a : ℤ) :
    ¬ IsConstructibleAlongStrata ((pointComplex k F E)⟦a⟧) := fun h ↦
  not_isSummandUpTo_pointComplex h ((latticeComplex _ F E).le_shift a _ latticeComplex_pointComplex)
    a fun N hN ↦ ⟨0, by simpa using hN (𝟙 _) (𝟙 _)⟩

variable [NeZero (ℓ : k)]

variable (k F E) in
/-- The constant sheaf at the point `1` of the torus, in degree `-a`, with coefficients in the
algebraic closure. -/
noncomputable def pointSheaf (a : ℤ) : RationalComplex (strand k) F E :=
  (ofLattice _ F E).obj
    ⟨(pointComplex k F E)⟦a⟧, (latticeComplex _ F E).le_shift a _ latticeComplex_pointComplex⟩

theorem hasLattice_pointSheaf {P : ObjectProperty (Plus (WeilSystem (strand k) F (IntegerRing E)))}
    {a : ℤ} (hP : P ((pointComplex k F E)⟦a⟧)) : HasLattice P (pointSheaf k F E a) :=
  hasLattice_iff.2 ⟨_, hP, ⟨.refl _⟩⟩

/-- The constant sheaf at a point is not a direct summand of a complex with a lattice that is
constructible along the torus. -/
theorem not_hasLattice_pointSheaf (a : ℤ) :
    ¬ HasLattice IsConstructibleAlongStrata (pointSheaf k F E a) := fun h ↦
  have ⟨L, hL, ⟨r⟩⟩ := hasLattice_iff.1 h
  not_isSummandUpTo_pointComplex hL L.property a
    ((isSummandUpTo_of_retract r).map (latticeComplex _ F E).ι)

end WebsterWilliamson.Weil
