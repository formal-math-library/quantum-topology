import Canon.Lemmas.MainEquivalence.Reducible.Proofs.AffineReductions
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.HeadedImages
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LeviGenerators
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ReducedPoints
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WeightGenerators

/-!
# Direct images from the local systems of a parabolic subgroup

Let `P` and `P'` be opposite parabolic subgroups of a reductive group `G` with the same Levi
subgroup `M`.  On a smooth projective curve let a localizing subcategory of the sheaves on the
`G`-local systems contain the edges of `P` and of `P'`, the direct images of the colours of `M` of
positive weight, and the direct images of the colours of `M` of weight zero from the `M`-local
systems.  Then it contains the direct images of all points of the `P`-local systems.

## Main results

* `SatakeTheory.MainEquivalence.pointImages_le_of_hasEdges`: the theorem.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack Limits Pretriangulated Triangulated LanglandsStatement LanglandsTheory
  LanglandsSpectral HopfAlgebra SatakeTheory.Parabolic SatakeTheory.CoarseFunctor
  _root_.MainEquivalence

open Triangulated.CompactThick (factorsFiniteSums)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H Λ : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  {l : Λ →+ ℤ} {π : H →ₐc[k] A} {ι : A →ₐc[k] B} {ρ : B →ₐc[k] A}
  {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ} {BG BM : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj} {ηM : classifyingPoints k B ⟶ BM.obj}
  (hH : IsReductive k H) (hη : IsClassifyingStack k H η) {T : BorelTorus k H Λ}
  (hD : IsLeviDatum T.torus l π ι ρ ζ) (hηM : IsClassifyingStack k B ηM)
  (D : ParabolicStack π ι ρ η ηM) (x : point k ⟶ schemeDeRham X)

include hH hD hηM

/-- Colours of the Levi subgroup with weights that generate are headed generators on the reduced
local systems of the parabolic subgroup. -/
theorem areHeadedGenerators_reducedSystems {I : Type u}
    {E : I → StableHomotopy (isStableCategory_qcoh (localSystems X BM))} {d : I → ℤ}
    (hE : ∀ i, IsWeightColour X ηM ζ (d i) (E i)) (hc : ∀ i, factorsFiniteSums.{u} _ (E i))
    (h₀ : ∀ Z, (∀ i, Subsingleton (E i ⟶ Z)) → IsZero Z) :
    AreHeadedGenerators (toReducedSystems x D.ofLevi)
      (fun i => (inverseImage (D.toLeviSystems X x)).obj (E i)) d := by
  obtain ⟨Γ, _, _, _, BΓ, θ, φ, f, hΓ, hθ, hf, haff⟩ :=
    exists_isAffineMorphism_reducedSystems hH hD hηM D x
  exact areHeadedGenerators_of_isWeightColour hH hD hηM D x hE hΓ hθ hf haff hc h₀

include hη in
/-- **Edges of two opposite parabolic subgroups**: a localizing subcategory with their edges and the
direct images of the colours of weight zero of the Levi subgroup has all direct images from the
local systems of the parabolic subgroup. -/
theorem pointImages_le_of_hasEdges {A' : Type u} [CommRing A'] [HopfAlgebra k A']
    {π' : H →ₐc[k] A'} {ι' : A' →ₐc[k] B} {ρ' : B →ₐc[k] A'} {ζ' : B →ₐc[k] AddMonoidAlgebra k ℤ}
    (hD' : IsLeviDatum T.torus (-l) π' ι' ρ' ζ') (hι : ι'.comp π' = ι.comp π)
    (D' : ParabolicStack π' ι' ρ' η ηM)
    (𝒢 : ObjectProperty (StableHomotopy (isStableCategory_qcoh (localSystems X BG))))
    [𝒢.IsLocalizing.{u}] (h : D.HasEdges X x ζ 𝒢) (h' : D'.HasEdges X x ζ' 𝒢)
    (h₀ : ∀ E, IsWeightColour X ηM ζ 0 E →
      ∀ R, (inverseImage (localSystemsMap X (D.ofLevi ≫ D.toWhole)) ⊣ R) → 𝒢 (R.obj E))
    {z : (localSystems X D.stack).points _⦋0⦌} (hz : IsFieldPoint _ z) :
    pointImages (localSystems X BG) ((Hom.points (localSystemsMap X D.toWhole)).app _ z) ≤ 𝒢 := by
  have := hD.finiteType
  have := hD.connectedSpace
  have hB := hD.isReductive hH
  have := hB.1
  obtain ⟨I, E, d, hE, hc, hE₀⟩ := exists_weightGenerators X hH hD hηM
  have g := areHeadedGenerators_reducedSystems hH hD hηM D x hE hc hE₀
  have g' := areHeadedGenerators_reducedSystems hH hD' hηM D' x (d := -d)
    (fun i => IsWeightColour.neg hD hD' hι (hE i)) hc hE₀
  obtain ⟨Q, ⟨a⟩, hQ⟩ := exists_push_toWholeSystems hH hD hη hηM D x
  obtain ⟨Q', ⟨a'⟩, hQ'⟩ := exists_push_toWholeSystems hH hD' hη hηM D' x
  obtain ⟨e⟩ := D.nonempty_inverseImage_toReducedSystems x hηM hD.comp_eq
  obtain ⟨e'⟩ := D'.nonempty_inverseImage_toReducedSystems x hηM hD'.comp_eq
  have hL : LocallySmall.{u} (StableHomotopy (isStableCategory_qcoh (localSystems X BM))) :=
    (StableHomotopy.hasCompactGenerators.{u} (hC := isStableCategory_qcoh _)
      (isPerfectArtinStack_localSystems hB hηM).2.1).1
  have hq := Tori.isInducedClassifyingMap_comp D.isInduced_ofLevi D.isInduced_toWhole
  have hq' := Tori.isInducedClassifyingMap_comp D'.isInduced_ofLevi D'.isInduced_toWhole
  have key (N) : 𝒢 (Q.obj N) := by
    refine g.prop_of_opposite g' (fun i => ⟨e'.app (E i) ≪≫ (e.app (E i)).symm⟩) ?_ a a' 𝒢
      (fun i hi => h _ _ (hE i) hi _ a) (fun i hi => h' _ _ (IsWeightColour.neg hD hD' hι (hE i))
        (neg_neg_of_pos hi) _ a') (fun i hi R b => ?_) N
    · rw [D.toReducedSystems_comp_toWholeSystems, D'.toReducedSystems_comp_toWholeSystems]
      exact nonempty_inverseImage_iso (areNaturallyEquivalentOver_localSystemsMap X
        (Tori.areNaturallyEquivalentOver_of_induced hηM hη hq (hι ▸ hq')))
    · rw [D.toReducedSystems_comp_toWholeSystems] at b
      exact 𝒢.prop_of_iso (R.mapIso (e.app (E i)).symm) (h₀ _ (hi ▸ hE i) R b)
  obtain ⟨K, hK, hz⟩ := hz
  obtain ⟨y, hy, ⟨m⟩⟩ := exists_reducedPoint D x ⟨z, K, hz⟩ hK
  let f := localSystemsMap X D.toWhole
  refine pointImages_le_of_hom (z := ⟨(Hom.points f).app _ z, K,
    (congrArg (fun h => h.app (op ⦋0⦌) z) (Hom.points_proj f)).trans hz⟩)
    (z' := ⟨(Hom.points (D.toWholeSystems X x)).app _ y.pt, y.R,
      (congrArg (fun h => h.app (op ⦋0⦌) y.pt) (Hom.points_proj (D.toWholeSystems X x))).trans
        y.over⟩) hK hy
    ((hoFunctor.map (Hom.points f)).toFunctor.map m) fun N hN => ?_
  obtain ⟨M, ⟨i⟩⟩ := g.exists_iso_of_pointImages a y hN
  exact 𝒢.prop_of_iso i.symm (key M)

end SatakeTheory.MainEquivalence

end
