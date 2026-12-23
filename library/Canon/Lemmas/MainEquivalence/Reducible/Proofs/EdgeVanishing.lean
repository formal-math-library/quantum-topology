import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.UnitBijective
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.AffineReductions
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LeviGenerators
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.UnitColour

/-!
# Edges without maps from the structure sheaf

Let `P` be the attractor of a one-parameter group of a reductive group `G` and `M` its Levi
subgroup.  The structure sheaf of the stack of local systems of `G` has no maps to the edges, the
direct images of the inverse images of colours of `M` of negative weight.  So the left adjoint `e`
of a functor from half-twisted crystals is bijective on the maps from the structure sheaf to the
edges if there are none between their images.  This can be seen on generators of the sheaves on
the local systems of `P` with a reduction to `M` at a point.

## Main results

* `CategoryTheory.Functor.homBijectiveFrom_of_eq_zero`: two objects without maps.
* `SatakeTheory.MainEquivalence.exists_isLocalizing_directImage`: generators.
* `SatakeTheory.MainEquivalence.directImage_eq_zero_of_isWeightColour`: edges.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack Limits Pretriangulated LanglandsStatement LanglandsSpectral HopfAlgebra
  _root_.MainEquivalence

open Triangulated.CompactThick (factorsFiniteSums)

/-- A functor is bijective on the maps between two objects if there are none, and none between
their images. -/
theorem CategoryTheory.Functor.homBijectiveFrom_of_eq_zero {C D : Type*} [Category* C]
    [Category* D] [Preadditive C] [HasZeroMorphisms D] [HasShift C ℤ] [HasShift D ℤ] {F : C ⥤ D}
    [F.CommShift ℤ] {X Y : C} (h : ∀ (n : ℤ) (f : X⟦n⟧ ⟶ Y), f = 0)
    (h' : ∀ (n : ℤ) (f : (F.obj X)⟦n⟧ ⟶ F.obj Y), f = 0) : F.homBijectiveFrom X Y := by
  intro n
  have h₁ : Subsingleton (X ⟶ Y⟦n⟧) :=
    ((shiftEquiv' C (-n) n (neg_add_cancel n)).toAdjunction.homEquiv X Y).subsingleton_congr.1
      ⟨fun f g => (h _ f).trans (h _ g).symm⟩
  have h₂ : Subsingleton (F.obj X ⟶ (F.obj Y)⟦n⟧) :=
    ((shiftEquiv' D (-n) n (neg_add_cancel n)).toAdjunction.homEquiv _ _).subsingleton_congr.1
      ⟨fun f g => (h' _ f).trans (h' _ g).symm⟩
  exact ⟨fun f g _ => h₁.elim f g, fun f => ⟨0, (cancel_mono ((F.commShiftIso n).hom.app Y)).1
    (h₂.elim _ _)⟩⟩

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H Λ : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B] {l : Λ →+ ℤ}
  {π : H →ₐc[k] A} {ι : A →ₐc[k] B} {ρ : B →ₐc[k] A} {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ}
  {BG BM : Prestack k} {η : classifyingPoints k H ⟶ BG.obj} {ηM : classifyingPoints k B ⟶ BM.obj}
  (hH : IsReductive k H) {T : BorelTorus k H Λ} (hD : IsLeviDatum T.torus l π ι ρ ζ)
  (hη : IsClassifyingStack k H η) (hηM : IsClassifyingStack k B ηM)
  (D : ParabolicStack π ι ρ η ηM) {x : point k ⟶ schemeDeRham X} {R : _}
  (a : inverseImage (D.toWholeSystems X x) ⊣ R)

include hH hD hηM a

/-- The structure sheaf has no maps to edges. -/
theorem directImage_eq_zero_of_isWeightColour {d : ℤ}
    {E : StableHomotopy (isStableCategory_qcoh (localSystems X BM))}
    (hE : IsWeightColour X ηM ζ d E) (hd : d < 0) (n : ℤ)
    (f : (CoarseFunctor.unitObject (localSystems X BG))⟦n⟧ ⟶
      R.obj ((inverseImage (D.toLeviSystems X x)).obj E)) : f = 0 := by
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map
    (hC := isStableCategory_qcoh (localSystems X BG)) (hD := isStableCategory_qcoh _)
    (preservesSmallColimits_underlyingPullback_field (D.toWholeSystems X x))
  let G (i : ULift.{u} Bool) : StableHomotopy (isStableCategory_qcoh (localSystems X BM)) :=
    i.down.rec E (hoObj (structureSheaf (localSystems X BM)))
  have hG := weightsLE_of_isWeightColour hH hD hηM D x (E := G) (d := fun i => i.down.rec d 0)
    (fun ⟨i⟩ => i.rec hE (isWeightColour_structureSheaf hηM ζ x)) ⟨false⟩
  let c : (inverseImage (D.toWholeSystems X x)).obj (CoarseFunctor.unitObject _) ≅
      (inverseImage (D.toLeviSystems X x)).obj (hoObj (structureSheaf (localSystems X BM))) :=
    eqToIso (congrArg hoObj ((underlyingPullback_structureSheaf (D.toWholeSystems X x)).trans
      (underlyingPullback_structureSheaf (D.toLeviSystems X x)).symm) :)
  refine (a.homEquiv _ _).symm.injective ?_
  rw [← cancel_epi (c.inv⟦n⟧' ≫ ((inverseImage (D.toWholeSystems X x)).commShiftIso n).inv.app _)]
  exact ((weightsLE_iff _ _ _ _).1 hG ⟨true⟩ hd n _).trans
    ((weightsLE_iff _ _ _ _).1 hG ⟨true⟩ hd n _).symm

include hη

/-- The sheaves on the local systems of the attractor with a reduction at a point to whose direct
images the vacuum object has no maps form a localizing subcategory. -/
theorem exists_isLocalizing_directImage {C : SSet.{u + 1}} {hC : IsStableCategory C}
    (hC' : SSet.IsCocomplete.{u} C) {c : C ⟶ QCoh (localSystems X BG)}
    (hc : SSet.PreservesSmallColimits.{u} c)
    {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤ StableHomotopy hC}
    (adj : e ⊣ StableHomotopy.map hC (isStableCategory_qcoh (localSystems X BG)) c) :
    ∃ 𝒬 : ObjectProperty (StableHomotopy (isStableCategory_qcoh (reducedSystems x D.ofLevi))),
      𝒬.IsLocalizing.{u} ∧ ∀ E, 𝒬 E ↔ ∀ (n : ℤ)
        (f : (e.obj (hoObj (structureSheaf (localSystems X BG))))⟦n⟧ ⟶ e.obj (R.obj E)), f = 0 := by
  have := hH.1
  have hY := isPerfectArtinStack_localSystems (X := X) hH hη
  obtain ⟨Q, ⟨a'⟩, hQ⟩ := exists_push_toWholeSystems hH hD hη hηM D x
  have hR (J : Type u) : PreservesColimitsOfShape (Discrete J) R :=
    have := hQ J
    preservesColimitsOfShape_of_natIso (a'.rightAdjointUniq a)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map
    (hC := isStableCategory_qcoh (localSystems X BG)) (hD := isStableCategory_qcoh _)
    (preservesSmallColimits_underlyingPullback_field (D.toWholeSystems X x))
  let := a.rightAdjointCommShift ℤ
  have := a.commShift_of_leftAdjoint ℤ
  have := a.isTriangulated_rightAdjoint
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := hC) hC'
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh (localSystems X BG)) hY.2.1.2.1
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := hC)
    (hD := isStableCategory_qcoh (localSystems X BG)) hc
  have := FurtherTheory.StableHomotopy.preservesCoproducts (hC := hC)
    (hD := isStableCategory_qcoh (localSystems X BG)) hC' hc
  let := adj.leftAdjointCommShift ℤ
  have := adj.commShift_of_rightAdjoint ℤ
  have := adj.isTriangulated_leftAdjoint
  have (J : Type u) : PreservesColimitsOfShape (Discrete J) e := adj.leftAdjoint_preservesColimits.1
  let G (_ : PUnit.{u + 1}) := e.obj (hoObj (structureSheaf (localSystems X BG)))
  have hG (i) : factorsFiniteSums.{u} _ (G i) :=
    Triangulated.factorsFiniteSums_obj adj (factorsFiniteSums_structureSheaf hY)
  let 𝒵 := weightsLE G 0 (-1)
  have h𝒵 (J : Type u) : 𝒵.IsClosedUnderColimitsOfShape (Discrete J) :=
    isClosedUnderColimitsOfShape_weightsLE hG _ J
  have : 𝒵.IsTriangulated := by unfold 𝒵 weightsLE; infer_instance
  have : 𝒵.IsClosedUnderIsomorphisms := by unfold 𝒵 weightsLE; infer_instance
  have : 𝒵.IsLocalizing.{u} := { isClosedUnderCoproducts := h𝒵 }
  exact ⟨_, 𝒵.isLocalizing_inverseImage (R ⋙ e), fun E => (weightsLE_iff G 0 (-1) _).trans
    ⟨fun h => h ⟨⟩ (by decide), fun h _ _ => h⟩⟩

end SatakeTheory.MainEquivalence
