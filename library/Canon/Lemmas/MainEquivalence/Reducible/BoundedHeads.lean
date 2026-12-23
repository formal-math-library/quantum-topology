import Canon.Lemmas.MainEquivalence.FieldPoints.HomBijective
import Canon.Lemmas.MainEquivalence.Reducible.OppositeWeights

/-!
# Heads of objects with bounded weights

Let `G i` be compact generators of a triangulated category with weights `d i`, and let `L` be an
exact functor with a right adjoint `R`.  Suppose that `L` is bijective on the maps from the shifts
of `G j` to `G i` if `d i ≤ d j`, as restriction from the local systems of a parabolic subgroup to
those of a Levi subgroup.  Then the maps `Y ⟶ R (L Y)` are heads for the objects `Y` with weights at
most `b`.  So up to a localizing subcategory that contains the `G i` of negative weight, an object
of weights at most zero is the value of `R` at the part of weight zero of `L Y`.

## Main results

* `SatakeTheory.MainEquivalence.isHead_unit_of_localizing`: units are heads.
* `SatakeTheory.MainEquivalence.trW_homEquiv_of_weights`: **the part of weight zero**.
-/

universe w v v' u u'

open CategoryTheory Limits Pretriangulated Triangulated Triangulated.CompactThick

namespace SatakeTheory.MainEquivalence

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ] [HasZeroObject C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasCoproducts.{w} C]
  {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [HasShift C' ℤ] [HasZeroObject C']
  [∀ n : ℤ, (shiftFunctor C' n).Additive] [Pretriangulated C'] [HasCoproducts.{w} C']
  {ι : Type w} {G : ι → C} {d : ι → ℤ} (hG : ∀ i, factorsFiniteSums.{w} C (G i))
  {L : C ⥤ C'} {R : C' ⥤ C} (adj : L ⊣ R) [L.CommShift ℤ] [L.IsTriangulated]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) L]
  (hL : ∀ i, factorsFiniteSums.{w} C' (L.obj (G i)))
  (hd : ∀ i j, d i ≤ d j → L.homBijectiveFrom (G j) (G i))

include hG hL hd

/-- **Units are heads** for the objects that are built from the generators of small weight. -/
theorem isHead_unit_of_localizing {b : ℤ} {Y : C}
    (hY : localizing (fun i : { i // d i ≤ b } => G i) Y) : IsHead G d b (adj.unit.app Y) := by
  intro j hj n
  have := isLocalizing_homBijectiveFrom L (hG j) (hL j)
  have h : L.homBijectiveFrom (G j) Y := localizing_le (fun i : { i // d i ≤ b } => G i) _
    (fun i => hd i j (i.2.trans hj)) Y hY
  have h' : Function.Bijective (L.map : ((G j)⟦n⟧ ⟶ Y) → _) :=
    L.map_bijective_of_iso (Iso.refl _) ((shiftFunctorCompIsoId C (-n) n (neg_add_cancel n)).app Y)
      (L.map_bijective_shift (h (-n)) n)
  refine Eq.mp (congrArg Function.Bijective (funext fun a => ?_))
    ((adj.homEquiv _ _).bijective.comp h')
  simp [Adjunction.homEquiv_unit]

variable [IsTriangulated C] [LocallySmall.{w} C]
  (h₀ : ∀ Z, (∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ Z), f = 0) → IsZero Z)
  (hd' : ∀ i, weightsLE G d (d i) (G i)) [R.CommShift ℤ] [R.IsTriangulated]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) R]

include h₀ hd'

/-- **The part of weight zero.**  Let a localizing subcategory `Q` contain the generators of
negative weight, let `Y` be built from those of weight at most zero, and let `L Y ⟶ A` have a cone
of negative weights.  Then `Y ⟶ R A` has its cone in `Q`. -/
theorem trW_homEquiv_of_weights (Q : ObjectProperty C) [Q.IsLocalizing.{w}]
    (hQ : ∀ i, d i < 0 → Q (G i)) {Y : C} (hY : localizing (fun i : { i // d i ≤ 0 } => G i) Y)
    {A : C'} {u : L.obj Y ⟶ A} (hu : (localizing fun i : { i // d i < 0 } => L.obj (G i)).trW u) :
    Q.trW (adj.homEquiv Y A u) := by
  have hs (i : ι) (hi : d i < 0) : Q (R.obj (L.obj (G i))) :=
    (prop_iff_of_head hG h₀ hd' Q (isHead_unit_of_localizing hG adj hL hd
      (localizing_mem (fun i' : { i' // d i' ≤ d i } => G i') ⟨i, le_rfl⟩))
        fun j hj => hQ j (hj.trans hi)).1 (hQ i hi)
  rw [Adjunction.homEquiv_unit]
  refine MorphismProperty.comp_mem _ _ _ ?_ ?_
  · obtain ⟨N, f, δ, hT⟩ := distinguished_cocone_triangle₁ (adj.unit.app Y)
    exact ObjectProperty.trW.mk' Q hT (prop_of_weightsLE hG h₀ hd' Q (fun i hi => hQ i (by omega))
      (weightsLE_of_head hT (isHead_unit_of_localizing hG adj hL hd hY)))
  · obtain ⟨Z, g, δ, hT, hZ⟩ := hu
    have := Q.isLocalizing_inverseImage R
    exact ObjectProperty.trW.mk Q (R.map_distinguished _ hT)
      (localizing_le (fun i : { i // d i < 0 } => L.obj (G i)) (Q.inverseImage R)
        (fun i => hs i i.2) Z hZ)

end SatakeTheory.MainEquivalence
