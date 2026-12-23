import Canon.Lemmas.FurtherTheory.InfinityCat.AdjointGeneration
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.KeptTruncations
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.Proofs.SpreadTStructure
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.Proofs.TupleStrata

/-!
# Truncations of crystals and restriction to diagonals

The crystals on the tuples of points of a smooth proper curve have two t-structures: the usual one,
and the one whose connective part consists of the crystals that are connective on every stratum.
They have the same truncations of a crystal whose usual truncations to single degrees stay in these
degrees on all diagonals.  So an exact functor that keeps degrees for the t-structure by strata
commutes with the truncations of an object whose image is such a crystal.

## Main results

* `SatakeTheory.CoarseFunctor.exists_iso_truncGELE_of_diagonals`: the statement.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite SSet
  AlgebraicGeometry DerivedGeometry InfinityCat InfinityFoundations LanglandsStatement
  LanglandsSpectral SatakeTheory.Tori
open CategoryTheory.Triangulated (TStructure)
open DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The objects in degrees at least one are those that receive no maps from connective objects. -/
theorem ge_one_iff_subsingleton (t : TStructure C) (N : C) :
    t.ge 1 N ↔ ∀ M, t.le 0 M → Subsingleton (M ⟶ N) :=
  ⟨fun h _ hM => ⟨fun f g => (t.zero' f hM h).trans (t.zero' g hM h).symm⟩, fun h =>
    ((t.isGE_iff_orthogonal 0 1 rfl N).2 fun M _ hM => (h M hM.le).allEq _ _).ge⟩

/-- The connective part determines the objects in degrees at least one. -/
theorem ge_one_iff_of_same (t t' : TStructure C) (h : ∀ N, t.le 0 N ↔ t'.le 0 N) (N : C) :
    t.ge 1 N ↔ t'.ge 1 N := by
  simp only [ge_one_iff_subsingleton, h]

/-- The value of a homological functor at a shift is homological. -/
theorem isHomological_shiftFunctor_comp {A : Type*} [Category* A] [Abelian A] (H : C ⥤ A)
    [H.IsHomological] (n : ℤ) : (shiftFunctor C n ⋙ H).IsHomological :=
  let _ := Functor.ShiftSequence.tautological H ℤ
  .mk fun T hT => H.homologySequence_exact₂ T hT n

variable [IsTriangulated C] {k : Type u} [Field k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} {J : Type u} [Fintype J] [IsProper X.hom]
  [SmoothOfRelativeDimension 1 X.hom]

/-- **An exact functor that keeps degrees by strata** commutes with the truncations of an object if
the truncations of its image to single degrees, for the usual t-structure of crystals, stay in these
degrees on all diagonals. -/
theorem exists_iso_truncGELE_of_diagonals (T : TStructure C)
    (F : C ⥤ StableHomotopy (isStableCategory_qcoh (tuplesDeRham X J)))
    [F.CommShift ℤ] [F.IsTriangulated]
    (hle : ∀ M, T.le 0 M → strataConnective (𝟙 (tuplesDeRham X J)) (F.obj M))
    (hge : ∀ M, T.ge 1 M → ∀ N, strataConnective (𝟙 _) N → Subsingleton (N ⟶ F.obj M))
    {t : TStructure (StableHomotopy (isStableCategory_qcoh (tuplesDeRham X J)))}
    (ht : ∀ N, t.le 0 N ↔ connectiveHo _ N)
    {t' : ∀ r : Setoid J, TStructure (StableHomotopy
      (isStableCategory_qcoh (tuplesDeRham X (Quotient r))))}
    (ht' : ∀ r N, (t' r).le 0 N ↔ connectiveHo _ N) {Y : C}
    (hY : ∀ (m : ℤ) (r : Setoid J), (t' r).IsGE ((hoPull (tuplesDiagonal X
      (Quotient.mk r))).obj ((t.truncGELE m m).obj (F.obj Y))) m) (n : ℤ) :
    ∃ (e : F.obj ((T.truncLE n).obj Y) ≅ (t.truncLE n).obj (F.obj Y))
      (e' : F.obj ((T.truncGELE n n).obj Y) ≅ (t.truncGELE n n).obj (F.obj Y)),
      e.hom ≫ (t.truncLEι n).app _ = F.map ((T.truncLEι n).app Y) ∧
        F.map ((T.truncGEπ n).app _) ≫ e'.hom = e.hom ≫ (t.truncGEπ n).app _ := by
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  obtain ⟨s, hs, hs'⟩ := exists_tStructure_tuplesStrata X J
  refine exists_iso_truncGELE_of_same F T t s (fun M hM => (hs _).2 (hle M hM)) (fun M hM => ?_)
    (fun m => ?_) (fun m => ?_) n
  · have h₁ : T.ge 1 (M⟦(-1 : ℤ)⟧) := T.ge_shift 0 (-1) 1 (by simp) _ hM
    have h₂ := (ge_map_iff s F 1 _).1 ((ge_one_iff_subsingleton s _).2 fun N hN =>
      hge _ h₁ N ((hs N).1 hN))
    exact (s.ge 0).prop_of_iso (F.mapIso ((shiftFunctorCompIsoId C (-1 : ℤ) 1 (by simp)).app M)) h₂
  · refine ⟨(le_iff_le_zero s _ _).2 ((hs _).2 (strataConnective_of_connectiveHo ((ht _).1 ?_)))⟩
    exact (le_iff_le_zero t _ _).1 (t.isLE_truncLT_obj _ m (m - 1)).le
  · choose t₁ I h h₁ h₂ h₃ using fun r : Setoid J => exists_tStructure_tuples X (Quotient r)
    refine (s.isGE_shift_iff _ m (m - 1) 1 (by lia)).1 ⟨(hs' _).2 fun r N hN => ?_⟩
    obtain ⟨R, hR, ⟨_, _⟩, hR'⟩ :=
      exists_isTriangulated_sheafPullback (tuplesDiagonal X (Quotient.mk r : J → Quotient r))
    obtain ⟨t₂, I', h', h₁', h₂', h₃'⟩ := exists_tStructure_tuples X J
    have := (isStableCategory_qcoh (tuplesDeRham X J)).quasicategory
    have : HasCoproducts.{u} (StableHomotopy (isStableCategory_qcoh (tuplesDeRham X J))) :=
      DiscreteDiagram.hasCoproducts.{u, u + 1} (C := (QCoh (tuplesDeRham X J) : SSet.{u + 1}))
        (isCocomplete_qcoh _)
    have : (t.ge 0).IsClosedUnderColimitsOfShape (Discrete (ULift.{u} ℕ)) := by
      have : (t.ge 1).IsClosedUnderColimitsOfShape (Discrete (ULift.{u} ℕ)) :=
        have := fun i => (h₃' i).2
        isClosedUnderColimitsOfShape_of_isZero (F := h') fun Z => (ge_one_iff_of_same t t₂
          (fun N => (ht N).trans (h₁' N).symm) Z).trans (h₂' Z)
      rw [← t.shift_ge (-1) 1 0 (by lia)]
      exact inferInstanceAs
        (((t.ge 1).inverseImage (shiftFunctor _ (-1))).IsClosedUnderColimitsOfShape _)
    have hz (Z : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X J)))
        (hZ : ∀ n, t.ge n Z) : IsZero Z := isZero_tuples_of_forall_shift X J fun n N hN => by
      have := t.ge_shift (n + 1) n 1 rfl Z (hZ _)
      exact (ge_one_iff_subsingleton t _).1 this N ((ht N).2 hN)
    rw [← hR]
    refine (ge_one_iff_subsingleton (t₁ r) _).1 ((h₂ r _).2 fun i => ?_) N ((h₁ r N).2 hN)
    have := (h₃ r i).1
    have := (h₃ r i).2
    have := hR' (ULift.{u} ℕ)
    have := isHomological_shiftFunctor_comp (R ⋙ h r i) (m - 1)
    refine isZero_map_truncGE.{u} t hz (shiftFunctor _ (m - 1) ⋙ R ⋙ h r i) fun n hn => ?_
    refine (h₂ r _).1 ((ge_one_iff_of_same (t₁ r) (t' r)
      (fun N => (h₁ r N).trans (ht' r N).symm) _).2 ?_) i
    have h₄ : (t' r).IsGE (R.obj ((t.truncGELE n n).obj (F.obj Y))) n := hR ▸ hY n r
    have h₅ := (t' r).isGE_shift (R.obj ((t.truncGELE n n).obj (F.obj Y))) n (m - 1)
      (n - (m - 1)) (by lia)
    exact (t' r).ge_antitone (by lia : 1 ≤ n - (m - 1)) _ (((t' r).ge _).prop_of_iso
      ((R.commShiftIso (m - 1)).app _).symm h₅.ge)

end SatakeTheory.CoarseFunctor

end
