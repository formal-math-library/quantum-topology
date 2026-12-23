import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.DeRhamOpens
import Canon.Lemmas.DerivedGeometry.PerfectExamples.ZeroStack
import Canon.Lemmas.DerivedGeometry.SchemeChartPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.CocontinuousPush
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SchemePoints

/-!
# The part of a crystal away from a closed subscheme

The cone of the map from the direct image of the restriction of a crystal to a closed subscheme is
zero on the subscheme and agrees with the crystal elsewhere.

## Main results

* `SatakeTheory.Transforms.isZero_of_isEmpty`: crystals on the empty scheme.
* `SatakeTheory.Transforms.isZero_pull_and_isIso_map`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Opposite Pretriangulated Simplicial SSet InfinityCat
  DerivedGeometry DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor
open AlgebraicGeometry (Spec Scheme IsSeparated IsClosedImmersion QuasiCompact LocallyOfFiniteType)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k]

/-- **Direct images along closed immersions** restrict to the given crystal. -/
theorem isIso_of_isUniversalArrowTo_of_mono {Z Q : Over (Spec (.of k))} {σ : Z ⟶ Q} [Mono σ]
    (hσ : HasDirectImages (schemeMap σ)) {P : Crystals (schemePoints Z)}
    {D : Crystals (schemePoints Q)} {δ : P ⟶ (Crystals.pull (schemeMap σ)).obj D}
    (hδ : (Crystals.pull (schemeMap σ)).IsUniversalArrowTo δ) : IsIso δ := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have : Mono (Prestack.Hom.points (deRhamMap (schemeMap σ))) :=
    mono_deRhamMap_ofFunctorMap _ (Scheme.injective_schemePoints_map σ)
  have := hσ.isRightAdjoint_pull
  let adj := Adjunction.ofIsRightAdjoint (Crystals.pull (schemeMap σ))
  have : IsIso adj.unit := isIso_unit_of_mono (hm := hm) hσ.isUniversallyLeftAdjointable
    (leftFibrations_points_deRhamMap _ hσ.leftFibrations) adj
  have hη := adj.isUniversalArrowTo_unit P
  obtain ⟨i, hi : adj.unit.app P ≫ (Crystals.pull (schemeMap σ)).map i = δ⟩ := (hη D).2 δ
  obtain ⟨j, hj : δ ≫ (Crystals.pull (schemeMap σ)).map j = adj.unit.app P⟩ := (hδ _).2 _
  have : IsIso i := ⟨⟨j, (hη _).1 (by simp [reassoc_of% hi, hj]),
    (hδ _).1 (by simp [reassoc_of% hj, hi])⟩⟩
  rw [← hi]
  exact IsIso.comp_isIso

section Empty

variable {E : Over (Spec (.of k))} [IsEmpty E.left]

omit [CharZero k] in
/-- Points of the de Rham prestack of the empty scheme lie over zero algebras. -/
theorem nonempty_hom_zeroLocus_deRham :
    Nonempty ((schemePoints E).deRham.obj ⟶ zeroLocus k) :=
  nonempty_hom_zeroLocus fun v => by
    have key (y : ((Scheme.schemePoints (.of k)).obj E).Elements) (B : CommAlgCat.{u} k)
        (hy : y.1 = (CommAlgCat.nilradicalReduction k).obj B) : Subsingleton B := by
      by_contra hB
      rw [not_subsingleton_iff_nontrivial] at hB
      have : Nontrivial (B ⧸ nilradical B) := Ideal.Quotient.nontrivial_iff.2 fun h =>
        not_isNilpotent_one (mem_nilradical.1 ((Ideal.eq_top_iff_one _).1 h))
      have : Nontrivial y.1 := by
        rw [hy]
        exact this
      exact IsEmpty.false (y.2.left (Classical.arbitrary (PrimeSpectrum y.1)))
    obtain ⟨⟨x, a⟩, hx⟩ := v
    exact key (x.obj 0) _ (congrArg (fun c : ComposableArrows (CommAlgCat.{u} k) 0 => c.obj 0) hx)

/-- **Crystals on the empty scheme** are zero. -/
theorem isZero_of_isEmpty (M : Crystals (schemePoints E)) : IsZero M := by
  obtain ⟨u₀⟩ := nonempty_hom_zeroLocus_deRham (E := E)
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  let Y : Prestack k := ⟨zeroLocus k, leftFibrations_zeroLocus k⟩
  let u : (schemePoints E).deRham ⟶ Y := ObjectProperty.homMk u₀
  have hY := Prestack.isStableCategory_qcoh Y
  have hE := Prestack.isStableCategory_qcoh (schemePoints E).deRham
  have := hY.quasicategory
  have h₀ : IsZero (unitObject Y) := isZero_hoObj
    (isZeroVertex_of_isStronglyInitial hY.exists_zero fun n σ _ => by
      have := trivialFibrations_toUnit_qcoh_zeroLocus k ∂Δ[n + 1].ι (.infer_property _)
      have sq : CommSq σ ∂Δ[n + 1].ι (CartesianMonoidalCategory.toUnit _)
        (CartesianMonoidalCategory.toUnit _) := ⟨CartesianMonoidalCategory.toUnit_unique _ _⟩
      exact ⟨sq.lift, sq.fac_left⟩)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := hY) (hD := hE)
    (Prestack.preservesSmallColimits_underlyingPullback_field u)
  have h₁ : IsZero (unitObject (schemePoints E).deRham) :=
    hoPull_obj_unitObject u ▸ (hoPull u).map_isZero h₀
  obtain ⟨i⟩ := nonempty_toColours_unitObject_iso (hm := hm) (Y := (schemePoints E).deRham)
  have h₂ : IsZero (𝟙_ (Crystals (schemePoints E))) :=
    ((Crystals.ofStable (schemePoints E)).map_isZero h₁).of_iso i.symm
  exact ((tensorLeft M).map_isZero h₂).of_iso (ρ_ M).symm

end Empty

/-- **Direct images along closed immersions** are zero away from the closed subscheme. -/
theorem isZero_pull_of_disjoint {A Z Q : Over (Spec (.of k))} {σ : Z ⟶ Q}
    (hσ : HasDirectImages (schemeMap σ)) {P : Crystals (schemePoints Z)}
    {D : Crystals (schemePoints Q)} (hD : IsDirectImage (schemeMap σ) P D) (a : A ⟶ Q)
    (ha : Disjoint (Set.range a.left) (Set.range σ.left)) :
    IsZero ((Crystals.pull (schemeMap a)).obj D) := by
  let E := pullback σ a
  have : IsEmpty E.left := ⟨fun z => Set.disjoint_left.1 ha ⟨(pullback.snd σ a).left z, rfl⟩
    ⟨(pullback.fst σ a).left z, by
      have := congrArg (fun g : E ⟶ Q => g.left z) (pullback.condition (f := σ) (g := a))
      simpa using this⟩⟩
  obtain ⟨η, hη⟩ := hD.baseChange hσ (isCartesian_schemeMap (IsPullback.of_hasPullback σ a))
  have h₀ := isZero_of_isEmpty ((Crystals.pull (schemeMap (pullback.fst σ a))).obj P)
  exact (IsZero.iff_id_eq_zero _).2 ((hη _).1 (h₀.eq_of_src _ _))

/-- **The part of a crystal away from a closed subscheme** is zero on it and agrees with the
crystal elsewhere. -/
theorem isZero_pull_and_isIso_map {Z Q : Over (Spec (.of k))} [IsSeparated Q.hom]
    [LocallyOfFiniteType Q.hom] [QuasiCompact Q.hom] {σ : Z ⟶ Q} [IsClosedImmersion σ.left]
    {P D C : Crystals (schemePoints Q)}
    {δ : (Crystals.pull (schemeMap σ)).obj P ⟶ (Crystals.pull (schemeMap σ)).obj D} {ε : D ⟶ P}
    {f : P ⟶ C} {d : C ⟶ D⟦(1 : ℤ)⟧} (hδ : (Crystals.pull (schemeMap σ)).IsUniversalArrowTo δ)
    (hε : δ ≫ (Crystals.pull (schemeMap σ)).map ε = 𝟙 _)
    (hT : Triangle.mk ε f d ∈ distTriang (Crystals (schemePoints Q))) :
    IsZero ((Crystals.pull (schemeMap σ)).obj C) ∧ ∀ {A : Over (Spec (.of k))} (a : A ⟶ Q),
      Disjoint (Set.range a.left) (Set.range σ.left) →
        IsIso ((Crystals.pull (schemeMap a)).map f) := by
  have : Mono σ := Over.mono_of_mono_left σ
  have hσ := hasDirectImages_schemeMap σ
  have := isIso_of_isUniversalArrowTo_of_mono hσ hδ
  have : IsIso (δ ≫ (Crystals.pull (schemeMap σ)).map ε) := hε ▸ inferInstance
  have := IsIso.of_isIso_comp_left δ ((Crystals.pull (schemeMap σ)).map ε)
  exact ⟨(Triangle.isZero₃_iff_isIso₁ _ ((Crystals.pull _).map_distinguished _ hT)).2 this,
    fun a ha => (Triangle.isZero₁_iff_isIso₂ _ ((Crystals.pull _).map_distinguished _ hT)).1
      (isZero_pull_of_disjoint hσ ⟨δ, hδ⟩ a ha)⟩

end SatakeTheory.Transforms
