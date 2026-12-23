import Canon.Lemmas.MainEquivalence.Deformations.Proofs.CurveFunctionals
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.PointGysinProperties

/-!
# Functionals on values of bundles come from sections

Let `S` be a prestack that is contractible over all algebras, `X` a smooth projective curve and `z`
a point of `X`.  Maps from the value at `z` of a vector bundle `E` on `S × X_dR` to the sheaf `k[2]`
give classes of degree two with coefficients in the dual of `E`.  By duality a functional on these
classes is given by a section of `E`.

## Main results

* `SatakeTheory.MainEquivalence.IsPointGysin.exists_section`: the section, and its value at `z`.
-/

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.Prestack InfinityCat
  AlgebraicGeometry LanglandsSpectral LanglandsSpectral.RankOne LanglandsStatement
  Functor.LaxMonoidal
open SatakeTheory.CoarseFunctor hiding toColours

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- Maps out of a target, seen along a functor, in terms of an isomorphic target. -/
theorem comp_map_eq_of_iso {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {T T' R R' : C}
    {O E : D} (j : T ≅ T') {s : O ⟶ E} {γ : E ⟶ F.obj T} {c : O ⟶ F.obj R} {l : R ⟶ R'}
    {m : R' ⟶ T'} (h : s ≫ γ ≫ F.map j.hom = c ≫ F.map (l ≫ m)) {L : C} (e : T ⟶ L) :
    s ≫ γ ≫ F.map e = c ≫ F.map (l ≫ m ≫ j.inv ≫ e) := by
  rw [← Category.assoc l, F.map_comp, ← reassoc_of% h, ← F.map_comp, j.hom_inv_id_assoc]

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours linearColours linear_pullbackColourMap
  commShiftPullback isTriangulated_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {z : point k ⟶ tuplesDeRham X PUnit.{u + 1}}
  {G : sheafColours (tuplesDeRham X PUnit.{u + 1})} {ℓ : sheafColours (point k)} {τ : 𝟙_ _ ⟶ G}
  {χ : G ⟶ (constantColour _).obj ℓ} (hz : IsPointClass z τ χ)

include hz

/-- **Functionals come from sections.**  Over a contractible prestack, a functional on the maps of
degree two from the value of a vector bundle at a point of the curve, which only depends on the
classes that these maps give, is given by a section of the bundle and its value at the point. -/
theorem IsPointGysin.exists_section {S : Prestack k} (hS : IsPointwiseEquivalence (toPoint S))
    {E : ColoursQCoh hm (prod S (tuplesDeRham X PUnit.{u + 1}))}
    (hE : toSkeleton E ∈ bundleClasses (prod S (tuplesDeRham X PUnit.{u + 1})))
    {T L : ColoursQCoh hm S} (j : T ≅ pointCoefficients z ℓ E)
    {γ : E ⟶ (pullbackColourMap hm (prod.fst S _)).obj T}
    (hγ : IsPointGysin z τ χ (E := E) (γ ≫ (pullbackColourMap hm (prod.fst S _)).map j.hom))
    (hℓ : Nonempty (ℓ ≅ (toColours _).obj ((unitObject (point k))⟦(2 : ℤ)⟧)))
    (i : Nonempty (L ≅ (𝟙_ _)⟦(2 : ℤ)⟧)) (A : Module.Dual k (T ⟶ L))
    (hA : ∀ e, γ ≫ (pullbackColourMap hm (prod.fst S _)).map e = 0 → A e = 0) :
    ∃ s : 𝟙_ _ ⟶ E, (∀ e, s ≫ γ ≫ (pullbackColourMap hm (prod.fst S _)).map e = 0 → A e = 0) ∧
      ∃ a : Module.Dual k ((𝟙_ (ColoursQCoh hm S) ⊗ (pullbackColourMap hm (toPoint S)).obj ℓ) ⟶ L),
        Function.Injective a ∧ ∀ e, A e = a ((ε (pullbackColourMap hm (pointSection S z)) ≫
          (pullbackColourMap hm (pointSection S z)).map s) ▷ _ ≫ j.inv ≫ e) := by
  obtain ⟨ν, hν₀, hν⟩ := exists_curveFunctional X hS i
  let F := pullbackColourMap hm (prod.fst S (tuplesDeRham X PUnit.{u + 1}))
  obtain ⟨s, hs⟩ : ∃ s : 𝟙_ _ ⟶ E, ∀ e, A e = ν (s ≫ γ ≫ F.map e) := by
    obtain ⟨-, o, o', ⟨_⟩, ho, -⟩ := hE
    obtain ⟨e⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 ho
    have : ExactPairing E o' := exactPairingCongrLeft e.symm
    obtain ⟨A', rfl⟩ : A ∈ LinearMap.range
        (Linear.leftComp k (F.obj L) γ ∘ₗ F.mapLinearMap k).dualMap := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
      exact hA
    obtain ⟨s, hs⟩ := hν E o' A'
    exact ⟨s, fun e => hs _⟩
  refine ⟨s, fun e he => by rw [hs, he, map_zero], ν ∘ₗ Linear.leftComp k _ (pointClass hm S τ χ) ∘ₗ
    F.mapLinearMap k ∘ₗ Linear.leftComp k _ (λ_ _).inv, ?_, fun e => ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    exact (cancel_epi (λ_ _).inv).1 ((hz.eq_zero_of_comp_map hS i hℓ (hν₀ _ hx)).trans
      Limits.comp_zero.symm)
  · rw [hs]
    refine congrArg ν ?_
    have h : s ≫ γ ≫ F.map j.hom = pointClass hm S τ χ ≫ F.map ((λ_ _).inv ≫
        (ε (pullbackColourMap hm (pointSection S z)) ≫ (pullbackColourMap hm _).map s) ▷ _) :=
      (hγ.comp_section hz s).trans (Category.assoc _ _ _).symm
    exact comp_map_eq_of_iso j h e

end SatakeTheory.MainEquivalence
