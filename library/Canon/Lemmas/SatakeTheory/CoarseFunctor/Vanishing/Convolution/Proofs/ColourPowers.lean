import Canon.Lemmas.LanglandsTheory.RanTuples.Spread.Sections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.CrystalClasses
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.CompactPowers
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.EntryMarks
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.RelabelledTuples
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.LabelSquares

/-!
# Exterior powers of colours

Let `B` be a prestack and consider the bundles near the entries of tuples of points of a complete
curve.  Exterior powers of compact crystals on the curve are compact.  So the exterior powers of the
product of a compact crystal with a dualisable sheaf at the point are products of compact crystals
with dualisable sheaves at the entries.

## Main results

* `SatakeTheory.CoarseFunctor.exists_exteriorPower_tuplesDeRham`: crystals.
* `SatakeTheory.CoarseFunctor.exists_tensorTuple_relabel_iso`: colours.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial DerivedGeometry DerivedGeometry.Prestack SSet
  InfinityCat LanglandsSpectral LanglandsSpectral.RankOne LanglandsStatement MonoidalCategory
  FurtherNotions SatakeTheory.Tori InfinityCat.Operators
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace CategoryTheory

/-- The class of the tensor product of a tuple. -/
theorem toSkeleton_tensorTuple {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    {n : ℕ} (A : Fin n → C) : toSkeleton (tensorTuple A) = ∏ j, toSkeleton (A j) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Fin.prod_univ_succ, ← ih]
    exact Skeleton.toSkeleton_tensorObj _ _

end CategoryTheory

namespace SatakeTheory.CoarseFunctor

/-- The value of a relabelled tuple with a bundle at an entry. -/
theorem SubsetFamily.map_relabel_entryValue {k : Type u} [Field k]
    {X : Over (Spec (CommRingCat.of k))} (W : Prestack k) {I J : Type u} [Finite I] [Nonempty I]
    [Finite J] [Nonempty J] (φ : J → I) (j : J) :
    (spreads X W).map (relabel φ) ≫ (tuplesSpreadIso X W J).hom ≫ entryValue X W j =
      (tuplesSpreadIso X W I).hom ≫ entryValue X W (φ j) := by
  rw [tuplesSpreadIso_hom_entryValue, tuplesSpreadIso_hom_entryValue]
  exact map_markValue _ (markedEntry X J j) (markedEntry_mem X J j) (markedEntry_mem X I (φ j))

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}

/-- **Exterior powers of compact crystals are compact.** -/
theorem exists_exteriorPower_tuplesDeRham [IsProper X.hom] [Smooth X.hom]
    {c : ColoursQCoh hm (tuplesDeRham X (Labels.{u} 0))} (hc : factorsFiniteSums.{u} _ c) (m : ℕ) :
    ∃ c' : ColoursQCoh hm (tuplesDeRham X (Labels.{u} m)), factorsFiniteSums.{u} _ c' ∧
      toSkeleton c' = ∏ j : Fin (m + 1),
        pullbackClass (tuplesDiagonal X fun _ : Labels.{u} 0 => (⟨j⟩ : Labels.{u} m))
          (toSkeleton c) := by
  induction m with
  | zero =>
    have h : (fun _ : Labels.{u} 0 => (⟨0⟩ : Labels.{u} 0)) = id :=
      funext fun i => congrArg ULift.up (Subsingleton.elim (α := Fin 1) _ _)
    have : IsIso (tuplesDiagonal X fun _ : Labels.{u} 0 => (⟨0⟩ : Labels.{u} 0)) := by
      rw [h, tuplesDiagonal_id]
      infer_instance
    exact ⟨_, factorsFiniteSums_pullback_of_isIso (tuplesDiagonal X fun _ => ⟨0⟩) hc,
      (RK1.toSkeleton_pullbackColourMap hm _ _).trans
        (by rw [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one])⟩
  | succ m ih =>
    obtain ⟨c', hc', h⟩ := ih
    let φ : Labels.{u} 0 → Labels.{u} (m + 1) := fun _ => ⟨0⟩
    let ψ : Labels.{u} m → Labels.{u} (m + 1) := fun j => ⟨j.down.succ⟩
    have hφ : Function.Bijective (Sum.elim φ ψ) := by
      refine ⟨?_, fun ⟨j⟩ => ?_⟩
      · rintro (i | i) (j | j) hij
        · exact congrArg (fun i => Sum.inl (ULift.up i)) (Subsingleton.elim (α := Fin 1) _ _)
        · exact ((Fin.succ_ne_zero j.down) (congrArg ULift.down hij).symm).elim
        · exact ((Fin.succ_ne_zero i.down) (congrArg ULift.down hij)).elim
        · exact congrArg Sum.inr (ULift.ext _ _ (Fin.succ_injective _ (congrArg ULift.down hij)))
      · induction j using Fin.cases with
        | zero => exact ⟨.inl ⟨0⟩, rfl⟩
        | succ j => exact ⟨.inr ⟨j⟩, rfl⟩
    obtain ⟨Y, q, hq⟩ := exists_isPerfectCover_tuplesDeRham X (Labels.{u} m)
    have := (hasCompactGenerators_tuplesDeRham (X := X) hm (Labels.{u} m)).1
    refine ⟨_, hq.factorsFiniteSums_exterior (isIso_prodLift_of_isPullback
      (isPullback_tuplesDiagonal_of_bijective X hφ)) hc hc', ?_⟩
    have h₁ (j : Fin (m + 1)) : pullbackClass (tuplesDiagonal X ψ)
        (pullbackClass (tuplesDiagonal X fun _ : Labels.{u} 0 => (⟨j⟩ : Labels.{u} m))
          (toSkeleton c)) = pullbackClass (tuplesDiagonal X
            fun _ : Labels.{u} 0 => (⟨j.succ⟩ : Labels.{u} (m + 1))) (toSkeleton c) := by
      rw [pullbackClass_pullbackClass, ← tuplesDiagonal_comp]
      rfl
    rw [Fin.prod_univ_succ, ← Finset.prod_congr rfl fun j _ => h₁ j, ← map_prod, ← h]
    refine (Skeleton.toSkeleton_tensorObj _ _).trans ((mul_comm _ _).trans ?_)
    exact congrArg₂ (· * ·) (RK1.toSkeleton_pullbackColourMap hm _ _)
      (RK1.toSkeleton_pullbackColourMap hm _ _)

variable {B : Prestack k}

/-- The class of an exterior power of a colour. -/
theorem toSkeleton_tensorTuple_relabel {c : SheafClasses (tuplesDeRham X (Labels.{u} 0))}
    {v : SheafClasses B} {a : ColoursQCoh hm ((spreads X B).obj (.tuples X (Labels.{u} 0)))}
    (ha : toSkeleton a = pullbackClass (tuplesSpreadIso X B (Labels.{u} 0)).hom
      (pullbackClass (spreadProj X B _) c * spreadClass X fun _ => v)) (m : ℕ) :
    toSkeleton (tensorTuple fun j : Fin (m + 1) => ((colourPullbacks hm).map ((spreads X B).map
      (SubsetFamily.relabel fun _ : Labels.{u} 0 => (⟨j⟩ : Labels.{u} m)))).obj a) =
        pullbackClass (tuplesSpreadIso X B (Labels.{u} m)).hom
          (pullbackClass (spreadProj X B _) (∏ j : Fin (m + 1), pullbackClass
            (tuplesDiagonal X fun _ : Labels.{u} 0 => (⟨j⟩ : Labels.{u} m)) c) *
              spreadClass X fun _ => v) := by
  have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  have h (j : Fin (m + 1)) : pullbackClass ((spreads X B).map
      (SubsetFamily.relabel fun _ : Labels.{u} 0 => (⟨j⟩ : Labels.{u} m))) (toSkeleton a) =
        pullbackClass (tuplesSpreadIso X B (Labels.{u} m)).hom (pullbackClass (spreadProj X B _)
          (pullbackClass (tuplesDiagonal X fun _ : Labels.{u} 0 => (⟨j⟩ : Labels.{u} m)) c) *
            pullbackClass (entryValue X B (⟨j⟩ : Labels.{u} m)) v) := by
    rw [ha, spreadClass, Fintype.prod_subsingleton _ ⟨0⟩]
    simp only [map_mul, pullbackClass_pullbackClass]
    rw [SubsetFamily.map_relabel_spreadProj, SubsetFamily.map_relabel_entryValue]
  have h' : spreadClass X (fun _ : Labels.{u} m => v) =
      ∏ j : Fin (m + 1), pullbackClass (entryValue X B (⟨j⟩ : Labels.{u} m)) v :=
    Fintype.prod_equiv Equiv.ulift _ _ fun _ => rfl
  rw [toSkeleton_tensorTuple, h', map_prod, ← Finset.prod_mul_distrib, map_prod]
  exact Finset.prod_congr rfl fun j _ => (RK1.toSkeleton_pullbackColourMap hm _ _).trans (h j)

variable (hm) in
/-- **Exterior powers of products** of a compact crystal with a dualisable sheaf at the point. -/
theorem exists_tensorTuple_relabel_iso [IsProper X.hom] [Smooth X.hom]
    {O : (QCoh (spreadPrestack X B (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    (hO : sheafClass O ∈ crystalClasses X B (Labels.{u} 0)) (m : ℕ) :
    ∃ O' : (QCoh (spreadPrestack X B (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌,
      sheafClass O' ∈ crystalClasses X B (Labels.{u} m) ∧
      Nonempty ((tensorTuple fun j : Fin (m + 1) => ((colourPullbacks hm).map ((spreads X B).map
        (SubsetFamily.relabel fun _ : Labels.{u} 0 => (⟨j⟩ : Labels.{u} m)))).obj
          (((colourPullbacks hm).map (tuplesSpreadIso X B _).hom).obj
            ((toColours hm _).obj (hoObj O)))) ≅
        ((colourPullbacks hm).map (tuplesSpreadIso X B _).hom).obj
          ((toColours hm _).obj (hoObj O'))) := by
  have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  obtain ⟨N, v, hN, hv, h⟩ := hO
  obtain ⟨v₀, rfl⟩ : ∃ v₀, (fun _ => v₀) = v :=
    ⟨v ⟨0⟩, funext fun i => congrArg v (Subsingleton.elim _ _)⟩
  obtain ⟨c, hc, hc'⟩ := exists_exteriorPower_tuplesDeRham (factorsFiniteSums_hoToColours hN) m
  obtain ⟨N', ⟨i⟩⟩ := exists_iso_colourAt (C := qcohMonoidal hm _) c
  obtain ⟨O', hO'⟩ := exists_sheafClass_eq (pullbackClass (spreadProj X B (Labels.{u} m))
    (sheafClass N') * spreadClass X fun _ => v₀)
  have hi : sheafClass N' = toSkeleton c := CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨i⟩
  refine ⟨O', ⟨N', _, isCardinalCompact_of_factorsFiniteSums (hm := hm)
    ((factorsFiniteSums.{u} _).prop_of_iso i.symm hc), fun _ => hv ⟨0⟩, hO'⟩,
    CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 ?_⟩
  refine (toSkeleton_tensorTuple_relabel ((RK1.toSkeleton_pullbackColourMap hm _ _).trans
    (congrArg _ h)) m).trans (Eq.trans ?_ (RK1.toSkeleton_pullbackColourMap hm _ _).symm)
  exact congrArg _ ((congrArg (fun c => pullbackClass (spreadProj X B (Labels.{u} m)) c * _)
    (hc'.symm.trans hi.symm)).trans hO'.symm)

end SatakeTheory.CoarseFunctor

end
