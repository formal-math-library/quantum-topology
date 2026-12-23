import Canon.Lemmas.ClassicalLanglands.SquareRoot.FrameTensor
import Canon.Lemmas.InfinityCat.LeftAdjointImageTransfer
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.ModelLineBundle
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.ModelSegal

/-!
# The structure sheaf in the degrees of a family of derived categories

In a family of derived categories of quasi-coherent sheaves the unit of a fibre is the structure
sheaf in degree zero, and the derived tensor product of the structure sheaves in degrees `m` and
`n` is the structure sheaf in degree `m + n`.  So tensoring with the structure sheaf in degree
`-n`, the shift by `n`, has tensoring with it in degree `n` as inverse.

## Main results

* `AlgebraicGeometry.Scheme.IsDerivedQCohFamily.isSheafInDegree_of_isTransportUnit`: the unit.
* `AlgebraicGeometry.Scheme.IsFamilyPullback.isSheafInDegree_unit`: inverse images.
* `AlgebraicGeometry.Scheme.IsFamilyTensor.isSheafInDegree_unit`: the tensor product.
* `AlgebraicGeometry.Scheme.IsFamilyTensor.exists_edge_unit`: opposite degrees give the unit.
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme

open SatakeTheory.RankOne _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open _root_.AlgebraicGeometry.Scheme.Modules InfinityCat.RelativeLocalization

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)} {E : SSet.{u + 1}}
  {L : nerve (KFlatTuple P) ⟶ E} {q : E ⟶ operatorBase P} {X Y : P.FullSubcategory}

namespace IsDerivedQCohFamily

variable (h : IsDerivedQCohFamily P L q)

include h in
/-- **The unit of a fibre is the structure sheaf in degree zero.** -/
theorem isSheafInDegree_of_isTransportUnit {e : (familyValue q X : SSet.{u + 1}) _⦋0⦌}
    (he : IsTransportUnit.{u, u + 1} q (op X) e) :
    IsPlacedSheaf q L (SheafOfModules.unit X.obj.left.ringCatSheaf) 0 e := by
  obtain ⟨U, z, hU, rfl⟩ := he
  have := h.isCoCartesianFibration.1
  have := h.quasicategory_derivedQCoh X
  have := quasicategory_fibre q
    (nerveEquiv.symm ((op X, FinPtd.of 0) : _ × FinPtd.{u + 1}))
  let K₀ := lineComplex _ (Modules.isInvertible_unit X.obj.left)
  let η : KFlatTuple.tupleFunctor (P := P) X 0 ⋙ Functor.Fiber.fiberInclusion ⟶
      ((Functor.const _).obj K₀ ⋙ KFlatTuple.fibreFunctor X) ⋙ Functor.Fiber.fiberInclusion :=
    { app := fun K =>
        { base := 𝟙 X.obj
          index := FinPtd.fold.{u + 1} 0
          map := fun (j : Fin 1) =>
            have : IsEmpty {i : Fin 0 // FinPtd.fold.{u + 1} 0 i = some j} := ⟨fun a => a.1.elim0⟩
            ComplexMultilinearMap.toUnit (Over.Hom.left (𝟙 X.obj))
              fun i : {i : Fin 0 // FinPtd.fold.{u + 1} 0 i = some j} => (K i.1).obj }
      naturality := fun K K' φ => by
        obtain rfl : K = K' := Subsingleton.elim _ _
        obtain rfl : φ = 𝟙 K := funext fun i => i.elim0
        simp }
  have ht := h.areNaturallyEquivalent_transport (KFlatTuple.tupleFunctor X 0)
    ((Functor.const _).obj K₀ ⋙ KFlatTuple.fibreFunctor X) η (fun K =>
      KFlatTuple.isStronglyCocartesian_of_isUniversal (η.app K) fun (j : Fin 1) =>
        have : IsEmpty {i : Fin 0 // FinPtd.fold.{u + 1} 0 i = some j} := ⟨fun a => a.1.elim0⟩
        ComplexMultilinearMap.isUniversal_toUnit (Over.Hom.left (𝟙 X.obj))
          fun i : {i : Fin 0 // FinPtd.fold.{u + 1} 0 i = some j} => (K i.1).obj) hU
  let c : Fin 0 → (isKFlatQuasicoherent X.obj.left).FullSubcategory := fun i => i.elim0
  obtain ⟨a, ha⟩ := ht.exists_edge (nerveEquiv.symm c)
  let w := (nerveMap (KFlatTuple.tupleFunctor X 0) ≫ fibreLift h.comp_proj
    ((op X, FinPtd.of 0) : _ × FinPtd.{u + 1})).app (op ⦋0⦌) (nerveEquiv.symm c)
  obtain ⟨b, hb⟩ : ∃ b : SSet.Edge z w, InfinityCat.IsInvertibleEdge b := by
    have := (areNaturallyEquivalent_const_of_isEquivalence_toUnit.{u, u + 1}
      (h.isEquivalence_toUnit X) (SSet.const z) w).exists_edge
        (A := (Δ[0] : SSet.{u + 1})) (SSet.stdSimplex.obj₀Equiv.symm 0)
    rwa [const_app_zero, const_app_zero] at this
  obtain ⟨g, hg⟩ := exists_invertible_composite_edge (e := b.map U) (f := a)
    (IsInvertibleEdge.map hb U) ha
  exact h.isSheafInDegree_of_edge hg (h.isSheafInDegree_single (Modules.isInvertible_unit _) 0)

end IsDerivedQCohFamily

variable [X.obj.left.IsSeparated] [CompactSpace X.obj.left]

/-- **Derived inverse image keeps the structure sheaf in each degree.** -/
theorem IsFamilyPullback.isSheafInDegree_unit {f : Y ⟶ X}
    {F : (familyValue q X : SSet.{u + 1}) ⟶ familyValue q Y} (hF : IsFamilyPullback q f F)
    (h : IsDerivedQCohFamily P L q) {n : ℤ} {c : (familyValue q X : SSet.{u + 1}) _⦋0⦌}
    (hc : IsPlacedSheaf q L (SheafOfModules.unit X.obj.left.ringCatSheaf) n c) :
    IsPlacedSheaf q L (SheafOfModules.unit Y.obj.left.ringCatSheaf) n (F.app _ c) := by
  obtain ⟨K, hK, h₀, ⟨e⟩⟩ :=
    hF.isSheafInDegree_of_isInvertible h (Modules.isInvertible_unit _) hc
  exact ⟨K, hK, h₀, ⟨e ≪≫ Modules.pullbackUnitIso f.hom.left⟩⟩

variable {T : (familyValue q X : SSet.{u + 1}) ⊗ (familyValue q X : SSet.{u + 1}) ⟶ familyValue q X}

/-- **The tensor product of the structure sheaves in degrees `m` and `n` is the structure sheaf
in degree `m + n`.** -/
theorem IsFamilyTensor.isSheafInDegree_unit (hT : IsFamilyTensor q X T)
    (h : IsDerivedQCohFamily P L q) {m n : ℤ} {c d : (familyValue q X : SSet.{u + 1}) _⦋0⦌}
    (hc : IsPlacedSheaf q L (SheafOfModules.unit X.obj.left.ringCatSheaf) m c)
    (hd : IsPlacedSheaf q L (SheafOfModules.unit X.obj.left.ringCatSheaf) n d) :
    IsPlacedSheaf q L (SheafOfModules.unit X.obj.left.ringCatSheaf) (m + n)
      (T.app _ (c, d)) := by
  obtain ⟨K, hK, h₀, ⟨e⟩⟩ := hT.isSheafInDegree_of_isInvertible h
    (Modules.isInvertible_unit _) (Modules.isInvertible_unit _) hc hd
  exact ⟨K, hK, h₀, ⟨e ≪≫ tensorUnitIso (structureModule X.obj.left)⟩⟩

/-- **The structure sheaves in opposite degrees are inverse to each other.** -/
theorem IsFamilyTensor.exists_edge_unit (hT : IsFamilyTensor q X T)
    (h : IsDerivedQCohFamily P L q) {m n : ℤ} (hmn : m + n = 0)
    {c d e : (familyValue q X : SSet.{u + 1}) _⦋0⦌}
    (hc : IsPlacedSheaf q L (SheafOfModules.unit X.obj.left.ringCatSheaf) m c)
    (hd : IsPlacedSheaf q L (SheafOfModules.unit X.obj.left.ringCatSheaf) n d)
    (he : IsTransportUnit.{u, u + 1} q (op X) e) :
    ∃ a : SSet.Edge (T.app _ (c, d)) e, InfinityCat.IsInvertibleEdge a :=
  h.exists_edge_of_isSheafInDegree (Iso.refl _) (hmn ▸ hT.isSheafInDegree_unit h hc hd)
    (h.isSheafInDegree_of_isTransportUnit he)

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme

end
