import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Exists
import Canon.Lemmas.LanglandsStatement.RankOne.BasePoint
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.SmallerFields
import Canon.Lemmas.MainEquivalence.Groups.MaximalLevi
import Canon.Lemmas.MainEquivalence.LeviDatum.Conjugation
import Canon.Lemmas.MainEquivalence.LeviDatum.Dominant
import Canon.Lemmas.MainEquivalence.LeviDatum.Opposite
import Canon.Lemmas.MainEquivalence.Parabolic.Proofs.ConjugateStack
import Canon.Lemmas.MainEquivalence.Parabolic.StandardDatum
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ReducibleImages
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.StandardReductions
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.TuplePoint

/-!
# Sheaves at the reducible local systems

Let `𝒢` be a localizing subcategory of the sheaves on the stack of local systems of a reductive
group.  Suppose that it contains the edges of each standard maximal parabolic subgroup, and the
direct images of the colours of weight zero of its Levi subgroup.  Then it contains the direct
images from all reducible local systems over fields.

## Main results

* `SatakeTheory.MainEquivalence.pointImages_le_of_parabolic`: the local systems of a standard maximal
  parabolic subgroup.
* `SatakeTheory.MainEquivalence.pointImages_le_of_not_isIrreducible`: the theorem.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsTheory LanglandsSpectral ClassicalLanglands
  HopfAlgebra SatakeTheory.Parabolic PositiveGradedBialgebra SSet.ArrowRetraction
  SatakeTheory.CoarseFunctor _root_.MainEquivalence

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H Λ : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
  (hH : IsReductive k H) (hη : IsClassifyingStack k H η) {T : BorelTorus k H Λ}
  {𝒢 : ObjectProperty (StableHomotopy (isStableCategory_qcoh (localSystems X BG)))}
  [𝒢.IsLocalizing.{u}]
  (hE : ∀ (x : point k ⟶ schemeDeRham X) {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B]
    [HopfAlgebra k B] {l : Λ →+ ℤ} {π : H →ₐc[k] A} {ι : A →ₐc[k] B} {ρ : B →ₐc[k] A}
    {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ} {BM : Prestack k} {ηM : classifyingPoints k B ⟶ BM.obj}
    (D : ParabolicStack π ι ρ η ηM), IsLeviDatum T.torus l π ι ρ ζ → IsClassifyingStack k B ηM →
      ∀ α ∈ T.simpleRoots, 0 < l α → (∀ β ∈ T.simpleRoots, β ≠ α → l β = 0) → D.HasEdges X x ζ 𝒢)
  (hM : ∀ (x : point k ⟶ schemeDeRham X) {A B A' : Type u} [CommRing A] [HopfAlgebra k A]
    [CommRing B] [HopfAlgebra k B] [CommRing A'] [HopfAlgebra k A'] {l : Λ →+ ℤ} {π : H →ₐc[k] A}
    {ι : A →ₐc[k] B} {ρ : B →ₐc[k] A} {ζ ζ' : B →ₐc[k] AddMonoidAlgebra k ℤ} {π' : H →ₐc[k] A'}
    {ι' : A' →ₐc[k] B} {ρ' : B →ₐc[k] A'} {BM : Prestack k} {ηM : classifyingPoints k B ⟶ BM.obj}
    (D : ParabolicStack π ι ρ η ηM) (D' : ParabolicStack π' ι' ρ' η ηM),
      IsLeviDatum T.torus l π ι ρ ζ → IsLeviDatum T.torus (-l) π' ι' ρ' ζ' →
      ι'.comp π' = ι.comp π → IsClassifyingStack k B ηM → D.HasEdges X x ζ 𝒢 →
      D'.HasEdges X x ζ' 𝒢 → T.radicalCoroots l = l →
      ∀ α ∈ T.simpleRoots, 0 < l α → (∀ β ∈ T.simpleRoots, β ≠ α → l β = 0) →
        ∀ E, IsWeightColour X ηM ζ 0 E →
          ∀ R, (inverseImage (localSystemsMap X (D.ofLevi ≫ D.toWhole)) ⊣ R) → 𝒢 (R.obj E))

include hH hη hE hM

/-- A localizing subcategory with the edges and the direct images from the local systems of the Levi
subgroups **has the direct images from all local systems of a standard maximal parabolic
subgroup.** -/
theorem pointImages_le_of_parabolic {l : Λ →+ ℤ} (hlr : T.radicalCoroots l = l) {α : Λ}
    (hα : α ∈ T.simpleRoots) (h₀ : 0 < l α) (h : ∀ β ∈ T.simpleRoots, β ≠ α → l β = 0)
    {BP : Prestack k} {η' : classifyingPoints k (ParabolicFunctions T.torus l) ⟶ BP.obj}
    {p : BP ⟶ BG} (hη' : IsClassifyingStack k _ η') (hp : IsInducedClassifyingMap
      (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction T.torus) l)) η' η p)
    {z : DiscretePoint (localSystems X BP).proj} (hz : IsField z.R) :
    pointImages (localSystems X BG) ((Hom.points (localSystemsMap X p)).app _ z.pt) ≤ 𝒢 := by
  have := hH.1
  obtain ⟨q⟩ := Tori.nonempty_curvePoint (X := X)
  let x : point k ⟶ schemeDeRham X := BasePoint.baseSection k ≫ ClassicalPrestack.deRhamMap
    (ClassicalPrestack.ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map q))
  -- the parabolic subgroup and its opposite
  have hD := isLeviDatum_leviHom T.torus l
  obtain ⟨BM, ηM, hηM⟩ : ∃ (Z : Prestack k)
      (θ : classifyingPoints k (H ⧸ fixedIdeal (innerAction T.torus) l) ⟶ Z.obj),
        IsClassifyingStack k _ θ :=
    have ⟨W, θ, h⟩ := exists_isUniversalMapTo_isDerivedStack (classifyingPoints k _)
    ⟨⟨W, h.1⟩, θ, h⟩
  obtain ⟨i, hi⟩ := exists_inducedMap hηM hη'
    (inclusionHom (k := k) (attractorIdeal_le_fixedIdeal (innerAction T.torus) l))
  obtain ⟨r, hr⟩ := exists_inducedMap hη' hηM (leviHom (innerAction T.torus) l)
  let D : ParabolicStack _ _ _ η ηM := ⟨BP, η', hη', p, hp, i, hi, r, hr⟩
  obtain ⟨A', _, _, π', ι', ρ', ζ', hD', hι⟩ := hD.exists_neg
  obtain ⟨D'⟩ := nonempty_parabolicStack (π := π') (ι := ι') (ρ := ρ') hη hηM
  obtain ⟨g, s, hg, hs, hl⟩ := exists_isDominant_comp hH T (-l)
  obtain ⟨α', hα', h₀', h'⟩ := exists_simpleRoot hH hα h₀ h hs hl
  have h₁ := hE x D hD hηM α hα h₀ h
  have h₂ : D'.HasEdges X x ζ' 𝒢 :=
    hE x (D'.conjugate g) (hD'.comp_pointConjugationHom hg) hηM α' hα' h₀' h'
  exact pointImages_le_of_hasEdges hH hη hD hηM D x hD' hι D' _ h₁ h₂
    (hM x D D' hD hD' hι hηM h₁ h₂ hlr α hα h₀ h) ⟨z.R, hz, z.over⟩

/-- A localizing subcategory with the edges and the direct images from the local systems of the Levi
subgroups **has the direct images from all reducible local systems over fields.** -/
theorem pointImages_le_of_not_isIrreducible
    {f : Over.mk (nerveMap (localSystemAlgebras X H) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      (localSystems X BG).obj} (hf : IsLocalSystemDictionary η f)
    {A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    (hA : IsField A.toBunPoint.algebra) (hA' : ¬ A.IsIrreducible) :
    pointImages (localSystems X BG) (localSystemPoint f A).pt ≤ 𝒢 := by
  have := hH.1
  obtain ⟨α, hα, l, hlr, h₀, h, H'⟩ := exists_point_of_not_isIrreducible hH hη hf T hA'
  obtain ⟨BP, η', -, hη', -⟩ := exists_classifyingStack_point k (ParabolicFunctions T.torus l)
    (isEquivalence_toAnimated k)
  obtain ⟨p, hp⟩ := exists_inducedMap hη' hη (Bialgebra.Quotient.mkBialgHom (R := k)
    (attractorIdeal (innerAction T.torus) l))
  obtain ⟨z, hz, ⟨m⟩⟩ := H' hη' hp
  let z' : DiscretePoint (localSystems X BG).proj :=
    ⟨(Hom.points (localSystemsMap X p)).app _ z.pt, z.R, (congrArg
      (fun h => h.app (op ⦋0⦌) z.pt) (Hom.points_proj (localSystemsMap X p))).trans z.3⟩
  exact pointImages_le_of_hom (z' := z') hA hz m
    (pointImages_le_of_parabolic hH hη hE hM hlr hα h₀ h hη' hp hz)

end SatakeTheory.MainEquivalence

end
