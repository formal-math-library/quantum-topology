import Canon.Lemmas.LanglandsStatement.SquareRootGerbe.Covectors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.GerbeReduction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.Proofs.NilpotentReduction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.Proofs.ReductionForms
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.ReductionResidues
import Canon.Lemmas.SatakeTheory.Parabolic.IsParabolic

/-!
# Nilpotent covectors

A covector of the gerbe of square roots of a line bundle on the stack of bundles is nilpotent if and
only if its residues are, that is, the values of its Higgs field at the points of the curve.  So the
parabolic subgroup of the reduction may be chosen such that it meets all loops up to arcs.

## Main results

* `SatakeTheory.CoarseFunctor.isNilpotent_of_hasNilpotentResidues`
* `SatakeTheory.CoarseFunctor.hasNilpotentResidues_of_isNilpotent`
* `SatakeTheory.CoarseFunctor.exists_reduction_of_isNilpotent`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands
open LanglandsStatement DerivedGeometry DerivedGeometry.ClassicalPrestack SatakeTheory.MainEquivalence
open LanglandsSpectral (TorsorMapAlong)
open scoped MonoidalCategory

attribute [local instance] CategoryTheory.Hom.monoid

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [Algebra.FinitePresentation k H]
  [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H) {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  {y : (squareRootGerbe L).obj} {ξ : Covector y}

section Residues

variable {η : Covector (X := bunStack X (hopfGroup k H)) y.point}
  (h : ∀ ⦃w : (squareRootGerbe L).obj⦄ (g : w ⟶ y)
    (D : tangentVectors ((bunStack X (hopfGroup k H)).p.map g.point).hom),
      η.toFun g.point D = ξ.toFun g D)
  (hy : IsField ((squareRootGerbe L).p.obj y))
  (hy' : letI := hy.toField; IsAlgClosed ((squareRootGerbe L).p.obj y))

include hG h hy'

/-- **A covector of the gerbe of square roots is nilpotent** if the covector of the stack of bundles
has nilpotent residues. -/
theorem isNilpotent_of_hasNilpotentResidues (hη : letI := hy.toField
    HasNilpotentResidues (F := (squareRootGerbe L).p.obj y) (E := BunPoint.torsor y.point) η) :
    IsNilpotent ξ := by
  let := hy.toField
  obtain ⟨Λ, _, _, _, ⟨P⟩⟩ := hG.exists_pinning
  obtain ⟨Z, z, -, hz⟩ := hη.exists_borelReduction hG P.toBorelTorus
  exact ⟨_, _, _, _, Parabolic.isParabolic_borel _,
    vanishesOnReduction_of_forall_deformationValue h z hz⟩

/-- **Nilpotent covectors** of the gerbe of square roots have nilpotent residues. -/
theorem hasNilpotentResidues_of_isNilpotent (hξ : IsNilpotent ξ) : letI := hy.toField
    HasNilpotentResidues (F := (squareRootGerbe L).p.obj y) (E := BunPoint.torsor y.point) η := by
  let := hy.toField
  obtain ⟨H', _, _, π, hπ, hξ⟩ := hξ
  have : Algebra.FiniteType k H' := .of_surjective (π : H →ₐ[k] H') hπ.1
  have : Algebra.Smooth k H' := smooth_of_finiteType_of_charZero k H'
  exact hasNilpotentResidues_of_frames hG hπ fun V hV s hs x hx =>
    exists_pointForm_eq_zero hy hy' h hξ hV hs hx

end Residues

include hG

/-- **A nilpotent covector vanishes on the deformations of a reduction** to a parabolic subgroup
such that every loop is a product of an arc and a loop of the subgroup. -/
theorem exists_reduction_of_isNilpotent (hy : IsField y.point.algebra)
    (hy' : letI := hy.toField; IsAlgClosed y.point.algebra) (hξ : IsNilpotent ξ)
    (d : discOver k y.point.algebra ⟶ X ⊗ testScheme y.point.algebra) :
    ∃ (η : Covector (X := bunStack X (hopfGroup k H)) (bunPoint _ y.point.torsor)) (H' : Type u)
      (_ : CommRing H') (_ : HopfAlgebra k H') (π : H →ₐc[k] H')
      (Z : SchemeTorsor (hopfGroup k H') (X ⊗ testScheme y.point.algebra))
      (z : TorsorMapAlong π Z y.point.torsor) (δ : discOver k y.point.algebra ⟶ Z.tot),
      (∀ ⦃v : (squareRootGerbe L).obj⦄ (g : v ⟶ y)
        (D : tangentVectors ((bunStack X (hopfGroup k H)).p.map g.point).hom),
          η.toFun g.point D = ξ.toFun g D) ∧ IsParabolic π ∧ δ ≫ Z.proj = d ∧
      (∀ g : puncturedDiscOver k y.point.algebra ⟶ hopfGroup k H,
        ∃ (b : puncturedDiscOver k y.point.algebra ⟶ hopfGroup k H')
          (a : discOver k y.point.algebra ⟶ hopfGroup k H),
          g * (b ≫ algHomEquivSpec (π : H →ₐ[k] H')) = puncturedDiscInclusion k _ ≫ a) ∧
      ∀ {N : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme (dual y.point.algebra))}
        {W : SchemeTorsor (hopfGroup k H') (X ⊗ testScheme (dual y.point.algebra))}
        (w : TorsorMapAlong π W N) (m : MapOver (X ◁ testHom (dualπ _)) Z W)
        (n : MapOver (X ◁ testHom (dualπ _)) y.point.torsor N),
        z.hom ≫ n.hom = m.hom ≫ w.hom → deformationValue η n = 0 := by
  obtain ⟨η, hη⟩ := exists_covector_point (x := y) hy ξ
  obtain ⟨⟨A, E⟩, R, hR, sq, hs⟩ := y
  dsimp only at hy hy' d η hη ⊢
  obtain ⟨F, _, _, rfl⟩ : ∃ (F : Type u) (_ : Field F) (_ : Algebra k F), A = CommAlgCat.of k F :=
    ⟨A, hy.toField, inferInstance, rfl⟩
  have : IsAlgClosed F := @IsAlgClosed.of_ringEquiv _ hy.toField F _ (RingEquiv.refl F) hy'
  have h₁ : HasNilpotentResidues (F := F) (E := E) η := by
    exact hasNilpotentResidues_of_isNilpotent hG hη hy hy' hξ
  obtain ⟨Λ, _, _, _, ⟨P⟩⟩ := hG.exists_pinning
  obtain ⟨Z, z, hloop, hz⟩ := h₁.exists_borelReduction hG P.toBorelTorus
  have : Algebra.FiniteType k (H ⧸ P.borel) :=
    .of_surjective (Ideal.Quotient.mkₐ k P.borel) Ideal.Quotient.mk_surjective
  obtain ⟨δ, hδ⟩ := exists_disc_frame Z d
  exact ⟨η, _, _, _, _, Z, z, δ, hη, Parabolic.isParabolic_borel _, hδ, hloop, hz⟩

/-- **Covectors are nilpotent if they are over a larger field**: it suffices that an extension
vanishes on the deformations of a reduction to a parabolic subgroup. -/
theorem isNilpotent_of_isExtension {b : (squareRootGerbe L).obj} (e : y ⟶ b)
    (hy : IsField y.point.algebra) (hy' : letI := hy.toField; IsAlgClosed y.point.algebra)
    (hb : IsField b.point.algebra) (hb' : letI := hb.toField; IsAlgClosed b.point.algebra)
    {η : Covector (X := bunStack X (hopfGroup k H)) (bunPoint _ y.point.torsor)}
    (hη : ∀ ⦃w : (squareRootGerbe L).obj⦄ (g : w ⟶ y)
      (D : tangentVectors ((bunStack X (hopfGroup k H)).p.map g.point).hom),
        η.toFun g.point D = ξ.toFun g D)
    {η' : Covector (X := bunStack X (hopfGroup k H)) (bunPoint _ b.point.torsor)}
    (h : η.IsExtension e.point η') {H' : Type u} [CommRing H'] [HopfAlgebra k H']
    {π : H →ₐc[k] H'} (hπ : IsParabolic π)
    {Z : SchemeTorsor (hopfGroup k H') (X ⊗ testScheme b.point.algebra)}
    {z : TorsorMapAlong π Z b.point.torsor}
    (hz : ∀ {N : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme (dual b.point.algebra))}
      {W : SchemeTorsor (hopfGroup k H') (X ⊗ testScheme (dual b.point.algebra))}
      (w : TorsorMapAlong π W N) (m : MapOver (X ◁ testHom (dualπ _)) Z W)
      (n : MapOver (X ◁ testHom (dualπ _)) b.point.torsor N),
      z.hom ≫ n.hom = m.hom ≫ w.hom → deformationValue η' n = 0) : IsNilpotent ξ := by
  refine isNilpotent_of_hasNilpotentResidues hG hη hy hy' ?_
  obtain ⟨⟨A, E⟩, R, hR, sq, hs⟩ := y
  obtain ⟨⟨A', E'⟩, R', hR', sq', hs'⟩ := b
  dsimp only at hy hy' hb hb' η η' Z z hz ⊢
  obtain ⟨F, _, _, rfl⟩ : ∃ (F : Type u) (_ : Field F) (_ : Algebra k F), A = CommAlgCat.of k F :=
    ⟨A, hy.toField, inferInstance, rfl⟩
  obtain ⟨F', _, _, rfl⟩ : ∃ (F : Type u) (_ : Field F) (_ : Algebra k F),
      A' = CommAlgCat.of k F := ⟨A', hb.toField, inferInstance, rfl⟩
  have : IsAlgClosed F' := @IsAlgClosed.of_ringEquiv _ hb.toField F' _ (RingEquiv.refl F') hb'
  have h₁ := hasNilpotentResidues_of_reduction (F := F') hG hπ (z := z) hz
  have h₂ := HasNilpotentResidues.of_isExtension (F := F) hG e.point.map e.point.torsor h h₁
  exact h₂

end SatakeTheory.CoarseFunctor

end
