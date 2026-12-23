import Canon.Lemmas.MainEquivalence.Commutators.Proofs.GysinOperators
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.ConnectiveClasses

/-!
# Classes on a square as integrals

Let `A` be a prestack with homology, and `H` the homology of the unit.  A class on `A × A` is a map
from `H` at the second point, applied to the universal map to `H` at the first one.  Let `A` be
determined at a point.  If the class does not vanish where the second point is this one, then the
map from `H` has a section that comes from the point.

## Main results

* `SatakeTheory.MainEquivalence.existsUnique_integral_of_isPullback`: classes as integrals.
* `SatakeTheory.MainEquivalence.exists_constantColour_comp_eq_id`: sections.
* `SatakeTheory.MainEquivalence.exists_split_integral`: both together.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory SSet InfinityCat DerivedGeometry LanglandsStatement
  DerivedGeometry.Prestack LanglandsSpectral SatakeTheory.Tori Functor.LaxMonoidal
open SatakeTheory.CoarseFunctor (hoPull unitObject hoPull_obj_unitObject toColoursPull)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {A : Prestack k}

section Square

variable {Y : Prestack k} {p q : Y ⟶ A} (hA : IsUniversallyLeftAdjointable (toPoint A))
  (sq : IsPullback (Hom.points p) (Hom.points q) A.proj A.proj)

include hA sq

/-- **Classes on a square** are integrals of maps from the homology. -/
theorem existsUnique_integral_of_isPullback {H ℓ : sheafColours (point k)}
    {h : 𝟙_ _ ⟶ (constantColour A).obj H} (hh : (constantColour A).IsUniversalArrowTo h)
    (D : 𝟙_ _ ⟶ (constantColour Y).obj ℓ) :
    ∃! x : (constantColour A).obj H ⟶ (constantColour A).obj ℓ,
      ε (colourPullback p) ≫ (colourPullback p).map h ≫ eqToHom
        ((colourPullback_constantColour _ H).trans (colourPullback_constantColour _ H).symm) ≫
          (colourPullback q).map x ≫ eqToHom (colourPullback_constantColour _ ℓ) = D := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have := quasicategory_moduleFamily k
  have w : p ≫ toPoint A = q ≫ toPoint A := toPoint_ext _ _
  obtain ⟨e, -, he⟩ := exists_colourPullback_square w
  have hq := isUniversalArrowTo_colourPullback_push w (fun ζ hζ =>
    (hA.isLeftAdjointableAt_field (𝟙 _)).isKeptUniversal_of_isPullback A.property sq w hζ) hh he
  refine (hq ((constantColour A).obj ℓ)).existsUnique (inv (ε (colourPullback p)) ≫ D ≫
    eqToHom (colourPullback_constantColour _ ℓ).symm) |>.imp fun x ⟨hx, hx'⟩ => ⟨?_, fun y hy => ?_⟩
  · rw [he] at hx
    simp only [Category.assoc] at hx
    rw [reassoc_of% hx]
    simp
  · refine hx' y ?_
    rw [he, ← hy]
    simp

end Square

variable {z : point k ⟶ A} (hz : IsDeterminedAt A fun _ : Unit => z)

include hz

/-- Endomorphisms of a shift of the unit are determined at the point. -/
theorem injective_map_of_isDeterminedAt {N : StableHomotopy (isStableCategory_qcoh A)} {n : ℤ}
    (e : N ≅ (unitObject A)⟦n⟧) : Function.Injective ((hoPull z).map : (N ⟶ N) → _) := by
  intro φ ψ h
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh A)
    (hD := isStableCategory_qcoh (point k)) (preservesSmallColimits_underlyingPullback_field z)
  let i : N⟦-n⟧ ≅ unitObject A := (shiftFunctor _ (-n)).mapIso e ≪≫
    (shiftFunctorCompIsoId _ n (-n) (add_neg_cancel n)).app _
  let f (φ : N ⟶ N) : unitObject A ⟶ unitObject A := i.inv ≫ φ⟦-n⟧' ≫ i.hom
  have h₁ (φ : N ⟶ N) : (hoPull z).map (f φ) =
      (hoPull z).map i.inv ≫ ((hoPull z).commShiftIso (-n)).hom.app N ≫ ((hoPull z).map φ)⟦-n⟧' ≫
        ((hoPull z).commShiftIso (-n)).inv.app N ≫ (hoPull z).map i.hom := by
    simp [f]
  exact (shiftFunctor _ (-n)).map_injective ((cancel_mono i.hom).1 ((cancel_epi i.inv).1
    (hz _ (connectiveHo_unitSheaf A) (f φ) (f ψ) fun _ => (h₁ φ).trans (h ▸ (h₁ ψ).symm))))

/-- Maps to a shift of the unit have sections if they do not vanish at the point. -/
theorem exists_comp_eq_id_of_isDeterminedAt {n : ℤ}
    {H : StableHomotopy (isStableCategory_qcoh (point k))}
    {y : (hoPull (toPoint A)).obj H ⟶ (hoPull (toPoint A)).obj ((unitObject (point k))⟦n⟧)}
    (hy : (hoPull z).map y ≠ 0) : ∃ c, (hoPull (toPoint A)).map c ≫ y = 𝟙 _ := by
  have hA : hoPull (toPoint A) ⋙ hoPull z = 𝟭 _ := by
    refine (sheafPullback_comp z (toPoint A)).symm.trans ?_
    rw [toPoint_ext (z ≫ toPoint A) (𝟙 _), sheafPullback_id]
    rfl
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh (point k))
    (hD := isStableCategory_qcoh A) (preservesSmallColimits_underlyingPullback_field (toPoint A))
  have e (B) : (hoPull z).obj ((hoPull (toPoint A)).obj B) = B := Functor.congr_obj hA B
  let y' : H ⟶ (unitObject (point k))⟦n⟧ := eqToHom (e H).symm ≫ (hoPull z).map y ≫ eqToHom (e _)
  have hy' : (hoPull z).map y = eqToHom (e H) ≫ y' ≫ eqToHom (e _).symm := by simp [y']
  have : IsSplitEpi y' := isSplitEpi_shift_point (n := n) (v := H) (y := y') fun h => hy (by
    rw [hy', show y' = 0 from h]
    simp)
  refine ⟨section_ y', injective_map_of_isDeterminedAt hz (((hoPull (toPoint A)).commShiftIso n).app
    _ ≪≫ (shiftFunctor _ n).mapIso (eqToIso (hoPull_obj_unitObject _))) ?_⟩
  have h : (hoPull z).map ((hoPull (toPoint A)).map (section_ y')) =
      eqToHom (e _) ≫ section_ y' ≫ eqToHom (e _).symm :=
    Functor.congr_hom hA (section_ y')
  rw [Functor.map_comp, h, hy']
  simp

attribute [local instance] additiveColours

variable {ℓ : sheafColours (point k)} {n : ℤ}
  (i : ℓ ≅ (toColours _).obj ((unitObject (point k))⟦n⟧))

include i

/-- **Maps from constant sheaves to a shift of the unit** have sections if they do not vanish at the
point. -/
theorem exists_constantColour_comp_eq_id {H : sheafColours (point k)}
    {x : (constantColour A).obj H ⟶ (constantColour A).obj ℓ} (hx : (colourPullback z).map x ≠ 0) :
    ∃ c, (constantColour A).map c ≫ x = 𝟙 _ := by
  have := quasicategory_dgAlgebra k
  let T (Y : Prestack k) := CoarseFunctor.toColours (isCoCartesianFamily_moduleFamilyProj k) Y
  let e := toColoursPull (isCoCartesianFamily_moduleFamilyProj k) (toPoint A)
  let j := (T (point k)).objObjPreimageIso H
  obtain ⟨y, hy⟩ := (T A).map_surjective (e.hom.app _ ≫ (constantColour A).map j.hom ≫ x ≫
    (constantColour A).map i.hom ≫ e.inv.app _)
  have h₀ : (hoPull z).map y ≠ 0 := fun h => hx (by
    have h₁ : (colourPullback z).map ((T A).map y) = 0 :=
      (colourPullback_map_toSheafColours z y).trans ((congrArg (toSheafColours _).map h).trans
        ((T (point k)).map_zero _ _))
    have h₂ : x = (constantColour A).map j.inv ≫ e.inv.app _ ≫ (T A).map y ≫ e.hom.app _ ≫
        (constantColour A).map i.inv := by
      simp [hy]
    rw [h₂]
    simp only [Functor.map_comp, h₁, zero_comp, comp_zero])
  obtain ⟨c, hc⟩ := exists_comp_eq_id_of_isDeterminedAt hz h₀
  have h₁ := e.hom.naturality c
  have h₂ := congrArg (T A).map hc
  rw [Functor.map_comp, hy] at h₂
  dsimp only [Functor.comp_map, Functor.comp_obj] at h₁
  rw [reassoc_of% h₁] at h₂
  refine ⟨i.hom ≫ (T _).map c ≫ j.hom, ?_⟩
  rw [← cancel_mono ((constantColour A).map i.hom ≫ e.inv.app _),
    ← cancel_epi (e.hom.app _ ≫ (constantColour A).map i.inv)]
  simpa using h₂.trans (CategoryTheory.Functor.map_id _ _)

/-- **Classes on a square as integrals**: if the class does not vanish where the second point is the
given one, then there is a homology class with integral one. -/
theorem exists_split_integral {Y V : Prestack k} {p q : Y ⟶ A}
    (hA : IsUniversallyLeftAdjointable (toPoint A))
    (sq : IsPullback (Hom.points p) (Hom.points q) A.proj A.proj) {f : V ⟶ Y}
    (hf : f ≫ q = toPoint V ≫ z) {D : 𝟙_ _ ⟶ (constantColour Y).obj ℓ}
    (hD : (colourPullback f).map D ≠ 0) :
    ∃ (H : sheafColours (point k)) (h : 𝟙_ _ ⟶ (constantColour A).obj H) (c : ℓ ⟶ H),
      (constantColour A).IsUniversalArrowTo h ∧
        ∃ x : (constantColour A).obj H ⟶ (constantColour A).obj ℓ,
          (constantColour A).map c ≫ x = 𝟙 _ ∧
            ε (colourPullback p) ≫ (colourPullback p).map h ≫ eqToHom
              ((colourPullback_constantColour _ H).trans (colourPullback_constantColour _ H).symm) ≫
                (colourPullback q).map x ≫ eqToHom (colourPullback_constantColour _ ℓ) = D := by
  have := quasicategory_dgAlgebra k
  have : (constantColour A).IsRightAdjoint :=
    isRightAdjoint_colourPullback (isCoCartesianFamily_moduleFamilyProj k) hA
  have hh := (Adjunction.ofIsRightAdjoint (constantColour A)).isUniversalArrowTo_unit (𝟙_ _)
  obtain ⟨x, rfl, -⟩ := existsUnique_integral_of_isPullback hA sq hh D
  obtain ⟨c, hc⟩ := exists_constantColour_comp_eq_id hz i (x := x) fun hx => hD (by
    obtain ⟨e, -, -⟩ := exists_colourPullback_square hf
    have := additive_colourPullback (toPoint V)
    have h := e.hom.naturality x
    rw [Functor.comp_map, Functor.comp_map, hx, Functor.map_zero, comp_zero] at h
    simp only [Functor.map_comp, (cancel_mono _).1 (h.trans zero_comp.symm), zero_comp, comp_zero])
  exact ⟨_, _, c, hh, x, hc, rfl⟩

end SatakeTheory.MainEquivalence

end
