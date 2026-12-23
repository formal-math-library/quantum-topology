import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.LinearlyReductive
import Canon.Lemmas.MainEquivalence.LeviWeights.LeviContraction
import Canon.Lemmas.MainEquivalence.LeviWeights.Proofs.SystemWeights
import Canon.Lemmas.MainEquivalence.Parabolic.LeviData
import Canon.Lemmas.MainEquivalence.Reducible.AffineHeads
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.HeadedGenerators
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LeviUnit
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ReducedPush

/-!
# Headed generators on the reduced local systems of a parabolic subgroup

Let `P` be the attractor of a one-parameter group `l` of a torus and `M` the subgroup of its fixed
points.  On a smooth projective curve let `F` be the stack of the `P`-local systems with a reduction
to `M` at a point `x`.  The inverse images of the colours of `M`, with their weights under `l`, are
headed generators of the sheaves on `F`.

There are no maps to smaller weights, as `l` contracts the `P`-local systems to those of `M`, and
`F` is affine over the `P`-local systems with functions of weights at most zero, of weight zero
only the constants.

## Main results

* `SatakeTheory.MainEquivalence.isAffineMorphism_ofLevi`: the map `BM → BP` is affine.
* `SatakeTheory.MainEquivalence.exists_unit_weightsLE`: weights on the `P`-local systems.
* `SatakeTheory.MainEquivalence.weightsLE_of_isWeightColour`: weights on `F`.
* `SatakeTheory.MainEquivalence.areHeadedGenerators_of_isWeightColour`: the generators.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack Limits Pretriangulated Triangulated LanglandsStatement
  LanglandsSpectral HopfAlgebra SatakeTheory.Parabolic
  SatakeTheory.CoarseFunctor _root_.MainEquivalence

open Triangulated.CompactThick (factorsFiniteSums)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H Λ : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  {l : Λ →+ ℤ} {π : H →ₐc[k] A} {ι : A →ₐc[k] B} {ρ : B →ₐc[k] A}
  {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ} {BG BM : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj} {ηM : classifyingPoints k B ⟶ BM.obj}
  (hH : IsReductive k H) {T : BorelTorus k H Λ} (hD : IsLeviDatum T.torus l π ι ρ ζ)
  (hηM : IsClassifyingStack k B ηM) (D : ParabolicStack π ι ρ η ηM)

include hH hD hηM

/-- The classifying stack of the Levi subgroup is affine over that of the parabolic subgroup. -/
theorem isAffineMorphism_ofLevi : IsAffineMorphism (Hom.points D.ofLevi) := by
  have : Algebra.FiniteType k A := .of_surjective (π : H →ₐ[k] A) hD.surjective
  have := hD.finiteType
  have := hD.connectedSpace
  have : Algebra.Smooth k A := smooth_of_charZero
  have : Algebra.Smooth k B := smooth_of_charZero
  obtain ⟨μ, hμ⟩ := (hD.isReductive hH).exists_isNormalizedIntegral
  exact isAffineMorphism_of_isNormalizedIntegral D.isClassifyingStack hηM
    (fun b => ⟨ρ b, congrArg (fun f : B →ₐc[k] B => f b) hD.comp_eq⟩) hμ D.isInduced_ofLevi

variable (x : point k ⟶ schemeDeRham X) {I : Type u}
  {E : I → StableHomotopy (isStableCategory_qcoh (localSystems X BM))} {d : I → ℤ}
  (hE : ∀ i, IsWeightColour X ηM ζ (d i) (E i))

include hE

/-- **Weights on the local systems of a parabolic subgroup**: the inverse images of the colours of
the Levi subgroup have no maps to smaller weights, and the cones of the units for the reductions
at `x` have smaller weights. -/
theorem exists_unit_weightsLE :
    let G := fun i => (inverseImage (localSystemsMap X D.toLevi)).obj (E i)
    (∀ i, weightsLE G d (d i) (G i)) ∧
      (∀ i j, d i = d j → ∀ (n : ℤ) (f : (G j)⟦n⟧ ⟶ G i),
        (inverseImage (localSystemsMap X D.ofLevi)).map f = 0 → f = 0) ∧
      ∃ (R : _) (a : inverseImage (fibreProduct.fst (CoarseFunctor.evaluationAt x D.stack)
        D.ofLevi) ⊣ R), ∀ i, (weightsLE G d (d i - 1)).trW (a.unit.app (G i)) := by
  have : Algebra.FiniteType k A := .of_surjective (π : H →ₐ[k] A) hD.surjective
  obtain ⟨c⟩ := hD.nonempty_groupContraction
  obtain ⟨W, hW, hWx, hW₁, hW₂⟩ := exists_systemWeights (X := X) hηM c D x
  obtain ⟨J, V, w, v, hv, R₀, a₀, h₀⟩ := exists_trW_unit_ofLevi hD hηM D
  obtain ⟨R, a, ha⟩ := trW_unit_fst (CoarseFunctor.evaluationAt x D.stack)
    (isAffineMorphism_ofLevi hH hD hηM D) a₀ h₀
  refine ⟨fun i => (weightsLE_iff _ _ _ _).2 fun j hj n f => hW₁ PUnit (fun _ => E i)
    (fun _ => d i) (d j) (E j) _ (fun _ => ⟨hj, hW _ _ (hE i)⟩) (hW _ _ (hE j))
      (localizing_mem _ PUnit.unit) n f, fun i j hij n f hf =>
        hW₂ (d j) _ _ (hW _ _ (hE j)) (hij ▸ hW _ _ (hE i)) n f hf, R, a, fun i => ?_⟩
  obtain ⟨Z, g, δ, hT, hZ⟩ := ha ((inverseImage (localSystemsMap X D.toLevi)).obj (E i))
  refine ⟨Z, g, δ, hT, (weightsLE_iff _ _ _ _).2 fun j hj n f => hW₁ J (fun m =>
    (productWith (pullbackClass (CoarseFunctor.evaluationAt x BM) (v m))).obj (E i))
      (fun m => d i + w m) (d j) (E j) Z (fun m => ⟨?_, hWx _ _ _ _ _ (hv m).2.2.1 (hv m).2.2.2
        (hW _ _ (hE i))⟩) (hW _ _ (hE j)) (localizing_le _ _ (fun m => ?_) _ hZ) n f⟩
  · have := (hv m).1
    omega
  · obtain ⟨c⟩ := Tori.nonempty_tensorClass_comp_sheafPullback_iso (localSystemsMap X D.toLevi)
      (pullbackClass (CoarseFunctor.evaluationAt x BM) (v m))
    rw [pullbackClass_pullbackClass, localSystemsMap_comp_evaluationAt,
      ← pullbackClass_pullbackClass] at c
    exact (localizing _).prop_of_iso (c.app (E i)) (localizing_mem _ m)

/-- **Weights on the reduced local systems of a parabolic subgroup**: the inverse images of the
colours of the Levi subgroup have no maps to smaller weights. -/
theorem weightsLE_of_isWeightColour (i : I) :
    weightsLE (fun i => (inverseImage (D.toLeviSystems X x)).obj (E i)) d (d i)
      ((inverseImage (D.toLeviSystems X x)).obj (E i)) := by
  obtain ⟨hw, -, R, a, hr⟩ := exists_unit_weightsLE hH hD hηM D x hE
  let r : reducedSystems x D.ofLevi ⟶ localSystems X D.stack := fibreProduct.fst _ _
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh _)
    (hD := isStableCategory_qcoh _) (preservesSmallColimits_underlyingPullback_field r)
  rw [show inverseImage (D.toLeviSystems X x) = inverseImage (localSystemsMap X D.toLevi) ⋙
    inverseImage r from sheafPullback_comp _ _]
  exact weightsLE_of_affine (r := inverseImage r) a hr hw i

variable {Γ : Type u} [CommRing Γ] [HopfAlgebra k Γ] [ConnectedSpace (PrimeSpectrum Γ)]
  {BΓ : Prestack k} {θ : classifyingPoints k Γ ⟶ BΓ.obj} {φ : Γ →ₐc[k] A} {f : D.stack ⟶ BΓ}
  (hΓ : IsReductive k Γ) (hθ : IsClassifyingStack k Γ θ)
  (hf : IsInducedClassifyingMap φ D.toStack θ f) (haff : IsAffineMorphism (Hom.points
    (fibreProduct.fst _ _ ≫ localSystemsMap X f : reducedSystems x D.ofLevi ⟶ _)))

include hΓ hθ hf haff

/-- **The inverse images of the colours of a Levi subgroup** are headed generators of the sheaves on
the reduced local systems of the parabolic subgroup, if these are affine over the local systems of a
reductive group. -/
theorem areHeadedGenerators_of_isWeightColour (hc : ∀ i, factorsFiniteSums.{u} _ (E i))
    (h₀ : ∀ Z, (∀ i, Subsingleton (E i ⟶ Z)) → IsZero Z) :
    AreHeadedGenerators (toReducedSystems x D.ofLevi)
      (fun i => (inverseImage (D.toLeviSystems X x)).obj (E i)) d := by
  have : Algebra.FiniteType k A := .of_surjective (π : H →ₐ[k] A) hD.surjective
  have := hD.finiteType
  have := hD.connectedSpace
  have := hΓ.1
  have hF := qcoh_perfect_of_isAffineMorphism_pathReplacement _
    ((isAffineMorphism_pathReplacement_iff _).2 haff) (isPerfectArtinStack_localSystems hΓ hθ)
  obtain ⟨hcF, h₀F⟩ := compactGenerators_of_levi D.isClassifyingStack hηM D.isInduced_toLevi
    hD.exists_restrictRep X hΓ hθ hf (fibreProduct.fst _ _) haff (hD.isReductive hH) hc h₀
  refine ⟨(StableHomotopy.hasCompactGenerators.{u} (hC := isStableCategory_qcoh _) hF.1).1, hcF,
    fun Z hZ => h₀F Z fun i => ?_, weightsLE_of_isWeightColour hH hD hηM D x hE, ?_⟩
  · have h (f : (inverseImage (D.toLeviSystems X x)).obj (E i) ⟶ Z) : f = 0 := by
      rw [← cancel_epi ((shiftFunctorZero _ ℤ).hom.app _), comp_zero]
      exact hZ i 0 _
    exact ⟨fun f g => (h f).trans (h g).symm⟩
  obtain ⟨hw, h₂, R, a, hr⟩ := exists_unit_weightsLE hH hD hηM D x hE
  let r : reducedSystems x D.ofLevi ⟶ localSystems X D.stack := fibreProduct.fst _ _
  have h₁ : toReducedSystems x D.ofLevi ≫ r = localSystemsMap X D.ofLevi :=
    fibreProduct.lift_fst _ _ _
  have hst : inverseImage r ⋙ inverseImage (toReducedSystems x D.ofLevi) =
      inverseImage (localSystemsMap X D.ofLevi) :=
    (sheafPullback_comp _ _).symm.trans (congrArg sheafPullback h₁)
  obtain ⟨e⟩ := D.nonempty_inverseImage_ofLevi X hηM hD.comp_eq
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh _)
    (hD := isStableCategory_qcoh _)
    (preservesSmallColimits_underlyingPullback_field (localSystemsMap X D.toLevi))
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh _)
    (hD := isStableCategory_qcoh _) (preservesSmallColimits_underlyingPullback_field r)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh _)
    (hD := isStableCategory_qcoh _)
    (preservesSmallColimits_underlyingPullback_field (toReducedSystems x D.ofLevi))
  rw [show inverseImage (D.toLeviSystems X x) = inverseImage (localSystemsMap X D.toLevi) ⋙
    inverseImage r from sheafPullback_comp _ _]
  exact fun _ b => isHead_of_affine (r := inverseImage r) a e (eqToIso hst) b hw h₂ hr

end SatakeTheory.MainEquivalence

end
