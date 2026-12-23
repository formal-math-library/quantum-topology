import Canon.Lemmas.MainEquivalence.Comparison.Proofs.PushedValues
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.TensoredValues
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.CoefficientMaps

/-!
# Values at local systems of a product of groups

Let a group be a product, and `u₂` a compact half-twisted crystal for the second factor, such as the
vacuum object.  The maps from the exterior product of the vacuum object of the first factor with
`u₂` to the values at exterior products of sheaves are the sums of products of maps from the two
objects.  If the left adjoint of the Langlands functor of the first factor is fully faithful, the
maps to the value at a sheaf are those from `u₂` to the value at its direct image.

## Main results

* `SatakeTheory.MainEquivalence.LanglandsDatum.FactorFunctors.nonempty_valueProducts`
* `SatakeTheory.MainEquivalence.LanglandsDatum.FactorFunctors.exists_pushedValues`
-/

universe u

open CategoryTheory AlgebraicGeometry SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement LanglandsSpectral HopfAlgebra SatakeTheory.CoarseFunctor

noncomputable section

namespace SatakeTheory.MainEquivalence.LanglandsDatum.FactorFunctors

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H Hd : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing Hd]
  [HopfAlgebra k Hd] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)}
  {H₁ Hd₁ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁]
  [CommRing Hd₁] [HopfAlgebra k Hd₁] {Λ₁ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁]
  [Module.Finite ℤ Λ₁] {P₁ : Pinning k H₁ Λ₁} {Pd₁ : Pinning k Hd₁ (Module.Dual ℤ Λ₁)}
  {H₂ Hd₂ : Type u} [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [CommRing Hd₂]
  [HopfAlgebra k Hd₂] {Λ₂ : Type u} [AddCommGroup Λ₂] [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂]
  {P₂ : Pinning k H₂ Λ₂} {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)}
  [ConnectedSpace (PrimeSpectrum H)] [ConnectedSpace (PrimeSpectrum Hd)]
  [ConnectedSpace (PrimeSpectrum H₁)] [ConnectedSpace (PrimeSpectrum Hd₁)]
  [ConnectedSpace (PrimeSpectrum H₂)] [ConnectedSpace (PrimeSpectrum Hd₂)]
  {π₁ : Hd₁ →ₐc[k] Hd} {π₂ : Hd₂ →ₐc[k] Hd} {D : LanglandsDatum X P Pd}
  {D₁ : LanglandsDatum X P₁ Pd₁} {D₂ : LanglandsDatum X P₂ Pd₂} (F : FactorFunctors π₁ π₂ D D₁ D₂)
  (hG : IsReductive k H) (hGd : IsReductive k Hd) (hG₁ : IsReductive k H₁)
  (hGd₁ : IsReductive k Hd₁) (hG₂ : IsReductive k H₂) (hGd₂ : IsReductive k Hd₂)
  {C : D.CompactFunctor} {C₂ : D₂.CompactFunctor} (i : F.κ₂ ⋙ C₂.functor ≅ C.functor ⋙ F.R₂)

include hG hGd hGd₁ hG₂ hGd₂ i

include hG₁ in
/-- **Products of values** of the Langlands functors of two groups. -/
theorem nonempty_valueProducts [Quasicategory (DGAlgebra k)]
    (hm : IsCoCartesianFamily (moduleFamilyProj k)) :
    Nonempty (_root_.MainEquivalence.ValueProducts k C₂.object D₁.vacuum C.object D₂.e D₁.e D.e
      (_root_.MainEquivalence.exteriorFunctor hm (hoPull (localSystemsMap X F.q₂))
        (hoPull (localSystemsMap X F.q₁)))) := by
  have : Algebra.Smooth k Hd := hGd.1
  have : Algebra.Smooth k Hd₂ := hGd₂.1
  have hY := isPerfectArtinStack_localSystems (X := X) hGd D.isClassifyingStack
  have hY₂ := isPerfectArtinStack_localSystems (X := X) hGd₂ D₂.isClassifyingStack
  obtain ⟨_, _, _⟩ := C.exists_commShift_linear hG hGd
  obtain ⟨_, _, _⟩ := C₂.exists_commShift_linear hG₂ hGd₂
  have := FurtherTheory.StableHomotopy.preservesCoproducts
    (hC := isStableCategory_halfTwisted D₂.L) (hD := isStableCategory_qcoh D₂.LS)
    (isCocomplete_halfTwisted D₂.L) C₂.preservesSmallColimits
  -- multiples of the vacuum object
  obtain ⟨Γ, ⟨b⟩, ⟨j⟩⟩ := exists_coefficient_iso hGd₂ D₂
  let w : hoPull (toPoint D₂.LS) ⋙ D₂.e ≅ F.w :=
    (b.comp D₂.adj).leftAdjointUniq (F.adjW.ofNatIsoRight j)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_halfTwisted D₂.L) (hD := isStableCategory_qcoh D₂.LS)
    D₂.preservesSmallColimits
  let : D₂.e.CommShift ℤ := D₂.adj.leftAdjointCommShift ℤ
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_qcoh (point k)) (hD := isStableCategory_qcoh D₂.LS)
    (preservesSmallColimits_underlyingPullback_field (toPoint D₂.LS))
  have := D₂.adj.left_adjoint_additive
  have := linear_leftAdjoint_of_hasLanglandsLaws hG₂ hGd₂ D₂.isClassifyingStack D₂.isDetLine
    D₂.isSatakeMap D₂.hasLanglandsLaws D₂.adj
  let : F.w.CommShift ℤ := .ofIso w ℤ
  have := Functor.additive_of_iso w
  have := Functor.linear_of_iso k w
  have := F.adjW.leftAdjoint_preservesColimits
  obtain ⟨v⟩ := nonempty_iso_vacuum hGd₂ D₂ F.adjW
  exact _root_.MainEquivalence.nonempty_valueProducts hm F.adj₁ F.adj₂ D.adj C.adj D₁.adj C₂.adj
    F.adj hY hY₂ (C.nonempty_comp_functor_iso hG hGd) (C₂.nonempty_comp_functor_iso hG₂ hGd₂) F.iso₁
    i F.iso v (isMapsFrom_coefficient hm hG₁ hGd₁ D₁.isClassifyingStack
      D₁.isDetLine D₁.isSatakeMap D₁.preservesSmallColimits
      D₁.hasLanglandsLaws D₁.adj)

omit [ConnectedSpace (PrimeSpectrum H₁)] in
/-- **The values at a sheaf on a product** are those of the second factor at its direct image, if
the left adjoint of the first factor is fully faithful. -/
theorem exists_pushedValues [IsIso D₁.adj.unit]
    (hπ : ∀ R : CommAlgCat.{u} k, Function.Bijective fun p : HopfAlgebra.Points k Hd R =>
      (pointsPrecomp π₁ R p, pointsPrecomp π₂ R p)) :
    ∃ Θ : ∀ (N : D.Sheaves) (m : ℤ), (C.object ⟶ (D.e.obj N)⟦m⟧) ≃ₗ[k]
        (C₂.object ⟶ (D₂.e.obj (F.R₂.obj N))⟦m⟧),
      ∀ {N N' : D.Sheaves} (f : N ⟶ N') (m : ℤ) (x : C.object ⟶ (D.e.obj N)⟦m⟧),
        Θ N' m (x ≫ (D.e.map f)⟦m⟧' ) = Θ N m x ≫ (D₂.e.map (F.R₂.map f))⟦m⟧' := by
  have : Algebra.Smooth k Hd := hGd.1
  have : Algebra.Smooth k Hd₂ := hGd₂.1
  obtain ⟨_, _, _⟩ := C.exists_commShift_linear hG hGd
  obtain ⟨_, _, _⟩ := C₂.exists_commShift_linear hG₂ hGd₂
  have := FurtherTheory.StableHomotopy.preservesCoproducts
    (hC := isStableCategory_halfTwisted D₂.L) (hD := isStableCategory_qcoh D₂.LS)
    (isCocomplete_halfTwisted D₂.L) C₂.preservesSmallColimits
  obtain ⟨t⟩ := C.nonempty_comp_functor_iso hG hGd
  exact _root_.MainEquivalence.exists_pushedValues F.adj₂
    (isPerfectArtinStack_localSystems (X := X) hGd D.isClassifyingStack)
    (isPerfectArtinStack_localSystems (X := X) hGd₂ D₂.isClassifyingStack) C.adj
    ⟨F.eq_pullbackClass_of_iso hGd₁ hGd₂ hπ i t ▸ t⟩ C₂.adj (C₂.nonempty_comp_functor_iso hG₂ hGd₂)

end SatakeTheory.MainEquivalence.LanglandsDatum.FactorFunctors

end
