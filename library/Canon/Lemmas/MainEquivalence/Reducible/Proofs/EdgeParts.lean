import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ColourWeights
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.HeadedParts
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ReducibleImages
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.TupleIntegrals

/-!
# Edges for colours

Let `F` be the stack of the local systems of a parabolic subgroup, reduced to the Levi subgroup at a
point.  Up to the direct images of the colours of negative weight, the direct image of a sheaf of
weights at most zero on `F` is that of its part of weight zero on the local systems of the Levi
subgroup.

## Main results

* `SatakeTheory.MainEquivalence.weightsLE_and_of_isWeightColour`: weights of compact colours.
* `SatakeTheory.MainEquivalence.trW_of_hasEdges`: edges for colours.
-/

noncomputable section

universe u

open CategoryTheory Limits Pretriangulated Triangulated AlgebraicGeometry SSet InfinityCat
  DerivedGeometry DerivedGeometry.Prestack LanglandsStatement SatakeTheory.CoarseFunctor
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
  (hH : HopfAlgebra.IsReductive k H) (hη : IsClassifyingStack k H η)
  (hηM : IsClassifyingStack k B ηM) {T : HopfAlgebra.BorelTorus k H Λ}
  (hD : IsLeviDatum T.torus l π ι ρ ζ) (D : ParabolicStack π ι ρ η ηM)
  (x : point k ⟶ schemeDeRham X)

include hH hD hηM

/-- Compact colours of the Levi subgroup have no maps to those of smaller weights, neither on the
reduced local systems of the parabolic subgroup nor on the local systems of the Levi subgroup. -/
theorem weightsLE_and_of_isWeightColour {I : Type u}
    {E : I → StableHomotopy (isStableCategory_qcoh (localSystems X BM))} {d : I → ℤ}
    (hE : ∀ i, IsWeightColour X ηM ζ (d i) (E i)) (hc : ∀ i, factorsFiniteSums.{u} _ (E i))
    (h₀ : ∀ Z, (∀ i, Subsingleton (E i ⟶ Z)) → IsZero Z) {b : ℤ}
    {E' : StableHomotopy (isStableCategory_qcoh (localSystems X BM))}
    (hE' : IsWeightColour X ηM ζ b E') (hc' : factorsFiniteSums.{u} _ E') :
    weightsLE (fun i => (inverseImage (D.toLeviSystems X x)).obj (E i)) d b
      ((inverseImage (D.toLeviSystems X x)).obj E') ∧ weightsLE E d b E' := by
  have g := areHeadedGenerators_reducedSystems hH hD hηM D x (I := Option I)
    (E := fun o => o.elim E' E) (d := fun o => o.elim b d) (by rintro (_ | i); exacts [hE', hE i])
    (by rintro (_ | i); exacts [hc', hc i]) fun Z hZ => h₀ Z fun i => hZ (some i)
  have h₁ : weightsLE (fun i => (inverseImage (D.toLeviSystems X x)).obj (E i)) d b
      ((inverseImage (D.toLeviSystems X x)).obj E') := (weightsLE_iff _ _ _ _).2 fun i hi =>
    (weightsLE_iff _ _ _ _).1 (g.weightsLE none) (some i) hi
  refine ⟨h₁, (weightsLE_iff _ _ _ _).2 fun i hi n f => ?_⟩
  have := hD.finiteType
  have := hD.connectedSpace
  have hB := hD.isReductive hH
  have : Algebra.Smooth k B := hB.1
  have : LocallySmall.{u} (StableHomotopy (isStableCategory_qcoh (localSystems X BM))) :=
    (StableHomotopy.hasCompactGenerators.{u} (hC := isStableCategory_qcoh _)
      (LanglandsSpectral.isPerfectArtinStack_localSystems hB hηM).2.1).1
  have ht := preservesSmallColimits_underlyingPullback_field (toReducedSystems (X := X) x D.ofLevi)
  have := g.isLeftAdjoint (isStableCategory_qcoh (localSystems X BM)) ht
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh _)
    (hD := isStableCategory_qcoh _) ht
  let t := inverseImage (toReducedSystems (X := X) x D.ofLevi)
  let p := inverseImage (D.toLeviSystems X x)
  obtain ⟨e⟩ := D.nonempty_inverseImage_toReducedSystems x hηM hD.comp_eq
  let adj := Adjunction.ofIsLeftAdjoint t
  let f' : t.obj ((p.obj (E i))⟦n⟧) ⟶ t.obj (p.obj E') :=
    (t.commShiftIso n).hom.app _ ≫ (e.hom.app (E i))⟦n⟧' ≫ f ≫ e.inv.app E'
  obtain ⟨a, ha⟩ := (g.isHead adj none (some i) hi.le n).2 (adj.homEquiv _ _ f')
  have ha₀ : a = 0 := (weightsLE_iff _ _ _ _).1 h₁ i hi n a
  have hf : f' = 0 := by
    refine ((adj.homEquiv _ _).symm_apply_eq.2 ha).symm.trans ?_
    beta_reduce
    rw [ha₀, zero_comp, adj.homEquiv_counit, Functor.map_zero, zero_comp]
    rfl
  have hf' : (e.hom.app (E i))⟦n⟧' ≫ f ≫ e.inv.app E' = 0 :=
    (cancel_epi ((t.commShiftIso n).hom.app (p.obj (E i)))).1 (hf.trans comp_zero.symm)
  have hf'' : f ≫ e.inv.app E' = 0 :=
    (cancel_epi ((e.hom.app (E i))⟦n⟧' )).1 (hf'.trans comp_zero.symm)
  exact (cancel_mono (e.inv.app E')).1 (hf''.trans zero_comp.symm)

include hη

/-- **Edges for colours**: up to the edges, a sheaf of weights at most zero is its part of weight
zero on the local systems of the Levi subgroup. -/
theorem trW_of_hasEdges
    (𝒢 : ObjectProperty (StableHomotopy (isStableCategory_qcoh (localSystems X BG))))
    [𝒢.IsLocalizing.{u}] (h𝒢 : D.HasEdges X x ζ 𝒢) {Y : _} (hY : D.weightsLE x ζ 0 Y) {E : _}
    {f : (inverseImage (toReducedSystems x D.ofLevi)).obj Y ⟶ E}
    (hf : (ObjectProperty.localizingClosure.{u} fun E : StableHomotopy (isStableCategory_qcoh
      (localSystems X BM)) => ∃ d < 0, IsWeightColour X ηM ζ d E).trW f) {Q : _}
    (a : inverseImage (D.toWholeSystems X x) ⊣ Q) {S : _}
    (b : inverseImage (toReducedSystems x D.ofLevi) ⊣ S) : 𝒢.trW (Q.map (b.homEquiv Y E f)) := by
  have := hD.finiteType
  have := hD.connectedSpace
  have hB := hD.isReductive hH
  have : Algebra.Smooth k B := hB.1
  obtain ⟨I, E₀, d, hE, hc, h₀⟩ := exists_weightGenerators X hH hD hηM
  have g := areHeadedGenerators_reducedSystems hH hD hηM D x hE hc h₀
  obtain ⟨e⟩ := D.nonempty_inverseImage_toReducedSystems x hηM hD.comp_eq
  let t := inverseImage (toReducedSystems (X := X) x D.ofLevi)
  let p := inverseImage (D.toLeviSystems X x)
  have hp := preservesSmallColimits_underlyingPullback_field (D.toLeviSystems X x)
  have hw {b : ℤ} {E' : StableHomotopy (isStableCategory_qcoh (localSystems X BM))} :=
    weightsLE_and_of_isWeightColour hH hηM hD D x hE hc h₀ (b := b) (E' := E')
  have hL : LocallySmall.{u} (StableHomotopy (isStableCategory_qcoh (localSystems X BM))) :=
    (StableHomotopy.hasCompactGenerators.{u} (hC := isStableCategory_qcoh _)
      (LanglandsSpectral.isPerfectArtinStack_localSystems hB hηM).2.1).1
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh (localSystems X BM)) (isCocomplete_qcoh _)
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh (reducedSystems (X := X) x D.ofLevi)) (isCocomplete_qcoh _)
  let 𝒲 := SatakeTheory.MainEquivalence.weightsLE (fun i => p.obj (E₀ i)) d 0
  have h𝒲 : 𝒲.IsLocalizing.{u} := by
    have : 𝒲.IsTriangulated := by
      unfold 𝒲 SatakeTheory.MainEquivalence.weightsLE
      infer_instance
    have : 𝒲.IsClosedUnderIsomorphisms := by
      unfold 𝒲 SatakeTheory.MainEquivalence.weightsLE
      infer_instance
    exact { isClosedUnderCoproducts := isClosedUnderColimitsOfShape_weightsLE g.compact 0 }
  obtain ⟨Q', ⟨a'⟩, hQ'⟩ := exists_push_toWholeSystems hH hD hη hηM D x
  have (J : Type u) : PreservesColimitsOfShape (Discrete J) Q :=
    preservesColimitsOfShape_of_natIso (a'.rightAdjointUniq a)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh _)
    (hD := isStableCategory_qcoh _) (preservesSmallColimits_underlyingPullback_field
      (toReducedSystems (X := X) x D.ofLevi))
  have hc' (i : I) : factorsFiniteSums.{u} _ (t.obj (p.obj (E₀ i))) :=
    ObjectProperty.prop_of_iso _ (e.app (E₀ i)).symm (hc i)
  have := b.right_adjoint_additive
  have (J : Type u) : PreservesColimitsOfShape (Discrete J) S :=
    preservesCoproducts_of_compact b (fun q : I × ℤ => (p.obj (E₀ q.1))⟦q.2⟧)
      (fun q n => ⟨(q.1, q.2 + n), ⟨(shiftFunctorAdd _ q.2 n).app _⟩⟩)
      (fun Z hZ => g.isZero Z fun i n => hZ (i, n))
      (fun q => ObjectProperty.le_shift _ q.2 _ (g.compact q.1))
      (fun q => ObjectProperty.prop_of_iso _ ((t.commShiftIso q.2).app (p.obj (E₀ q.1))).symm
        (ObjectProperty.le_shift _ q.2 _ (hc' q.1))) J
  refine g.trW_map hc' a 𝒢
    (fun i hi => h𝒢 _ _ (hE i) hi _ a) (hY 𝒲 h𝒲 ?_) ?_ b
  · rintro _ ⟨d', hd', E', hE', rfl⟩
    have := isLocalizing_inverseImage_map hp 𝒲
    exact hE'.prop_of_compact hB hηM (𝒲.inverseImage p) fun E₁ h₁ c₁ => (weightsLE_iff _ _ _ _).2
      fun i hi => (weightsLE_iff _ _ _ _).1 (hw h₁ c₁).1 i (hd'.trans_lt hi)
  · have hl : (localizing fun i : { i // d i < 0 } => t.obj (p.obj (E₀ i))).IsLocalizing.{u} :=
      { isClosedUnderCoproducts := fun J => inferInstance }
    refine ObjectProperty.trW_monotone (fun Z hZ => hZ _ hl ?_) _ hf
    rintro E' ⟨d', hd', hE'⟩
    refine hE'.prop_of_compact hB hηM _ fun E₁ h₁ c₁ => ?_
    have h := localizing_of_weightsLE hc (fun Z hZ => h₀ Z fun i =>
        ⟨fun f g => (cancel_epi ((shiftFunctorZero _ ℤ).hom.app (E₀ i))).1
          ((hZ i 0 _).trans (hZ i 0 _).symm)⟩)
      (fun i => (hw (hE i) (hc i)).2) (b := -1) (N := E₁) ((weightsLE_iff _ _ _ _).2 fun i hi =>
        (weightsLE_iff _ _ _ _).1 (hw h₁ c₁).2 i (by omega))
    exact localizing_le (fun i : { i // d i ≤ -1 } => E₀ i) _ (fun i => ObjectProperty.prop_of_iso _
      (e.app (E₀ i)) (localizing_mem (fun i : { i // d i < 0 } => t.obj (p.obj (E₀ i)))
        ⟨i, i.2.trans_lt (by omega)⟩)) _ h

end SatakeTheory.MainEquivalence

end
