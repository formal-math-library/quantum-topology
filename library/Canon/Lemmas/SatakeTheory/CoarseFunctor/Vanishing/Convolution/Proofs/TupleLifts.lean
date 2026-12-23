import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.LiftedProducts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.FramedStructure
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.FramedTuples
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.TuplePowers

/-!
# Lifts of internal homomorphisms for products of sheaves near tuples

Let `x` be a point of a proper curve.  Sheaves on framed bundles near the sets of `x` and the
entries of tuples have pushforwards to all finite subsets that contain `x`.  If internal
homomorphisms lift for maps from these pushforwards, then they also lift for maps from their
products with tensor powers of pushforwards from one entry.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.FramedConvolution.tuplePush`: the pushforwards.
* `SatakeTheory.CoarseFunctor.FramedConvolution.tupleProducts`: lifts for products.
* `SatakeTheory.CoarseFunctor.FramedConvolution.naturalAlong_tupleProducts`: permutations of factors.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits InfinityCat DerivedGeometry LanglandsSpectral
  LanglandsSpectral.RankOne MonoidalCategory CartesianMonoidalCategory
open DerivedGeometry.Prestack (algebraPoints isStableCategory_qcoh)
open BraidRep (tensorPow)

noncomputable section

namespace SatakeTheory.CoarseFunctor.FramedConvolution

open FramedFamily

attribute [local instance] preadditiveColours monoidalPreadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours commShiftPullback
  isTriangulated_pullbackColourMap commShiftToColours isTriangulated_toColours
  Hom.monoid Hom.commMonoid

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom] {x : (algebraPoints X).sections} {W E : Prestack k} {e : E ⟶ W}
  {he : SSet.leftFibrations (Prestack.Hom.points e)}

/-- Sheaves near tuples have pushforwards. -/
theorem hasPush_tuples {J : Type u} [Finite J] [Nonempty J]
    (c : ColoursQCoh hm ((framedSpreads x e he).obj (tuples x J))) :
    HasPush (framedPullbacks hm e he) (toAll _) c (toColours hm _) :=
  hasPush e he _ (.toKind ((isAdjointable_point x).union
    (SubsetFamily.isAdjointable_tuples X _)) _) c

/-- The pushforward of a sheaf near tuples. -/
abbrev tuplePush {J : Type u} [Finite J] [Nonempty J]
    (c : ColoursQCoh hm ((framedSpreads x e he).obj (tuples x J))) :
    StableHomotopy (isStableCategory_qcoh ((framedSpreads x e he).obj (all x))) :=
  (hasPush_tuples c).push

/-- Shifts of pushforwards are pushforwards. -/
theorem nonempty_shift_tuplePush_iso {J : Type u} [Finite J] [Nonempty J]
    (c : ColoursQCoh hm ((framedSpreads x e he).obj (tuples x J))) (n : ℤ) :
    Nonempty ((tuplePush c)⟦n⟧ ≅ tuplePush (c⟦n⟧)) := by
  let hE := hasPush_tuples (hm := hm) (he := he) (x := x) (J := J)
  let A := pushAdjunction (F := framedPullbacks hm e he) (E' := toColours hm _) hE
  let _ := A.leftAdjointCommShift ℤ
  exact ⟨(((pushFunctor (F := framedPullbacks hm e he) hE).commShiftIso n).app c).symm⟩

/-- Further labels. -/
def addLabels (n m : ℕ) : ULift.{u} (Fin (n + 1)) ⊕ Fin m ≃ ULift.{u} (Fin (n + m + 1)) :=
  (Equiv.sumCongr Equiv.ulift (Equiv.refl _)).trans (finSumFinEquiv.trans
    ((finCongr (Nat.add_right_comm n 1 m)).trans Equiv.ulift.symm))

variable {C : Type*} [Category* C]
  {N : C ⥤ StableHomotopy (isStableCategory_qcoh ((framedSpreads x e he).obj (all x)))}
  {K : StableHomotopy (isStableCategory_qcoh ((framedSpreads x e he).obj (all x)))} {κ ι : Type*}
  {P : κ → StableHomotopy (isStableCategory_qcoh ((framedSpreads x e he).obj (all x)))} {n : κ → ℕ}
  {a : ∀ i, ColoursQCoh hm
    ((framedSpreads x e he).obj (tuples x (ULift.{u} (Fin (n i + 1)))))}
  (eP : ∀ i, P i ≅ tuplePush (a i))
  {A : ι → StableHomotopy (isStableCategory_qcoh ((framedSpreads x e he).obj (all x)))}
  {c : ι → ColoursQCoh hm ((framedSpreads x e he).obj (tuples x (ULift.{u} (Fin 1))))}
  (eA : ∀ i, A i ≅ tuplePush (c i))
  (H : HomLift (fun i : Σ n : ℕ, ColoursQCoh hm
    ((framedSpreads x e he).obj (tuples x (ULift.{u} (Fin (n + 1))))) => tuplePush i.2) N K)

/-- **Lifts for products with tensor powers**, from lifts for pushforwards from tuples. -/
def tupleProducts : HomLift (fun j : κ × ℕ × ι => P j.1 ⊗ tensorPow (A j.2.2) j.2.1) N K :=
  HomLift.products (F := framedPullbacks hm e he) (T := tuples x (ULift.{u} (Fin 1)))
    (B := fun n : ℕ => tuples x (ULift.{u} (Fin (n + 1)))) (b := fun _ => toAll _)
    (B' := fun j : κ × ℕ × ι => tuples x (ULift.{u} (Fin (n j.1 + 1)))) (b' := fun _ => toAll _)
    (a := fun j => a j.1) (d := toAll _) (c := fun j => c j.2.2) (n := fun j => j.2.1)
    (W := fun j => P j.1) (A := fun j => A j.2.2) (j := fun j => n j.1 + j.2.1)
    (q := fun j => relabel x (addLabels (n j.1) j.2.1 ∘ Sum.inl))
    (p := fun j i => relabel x (fun _ => addLabels (n j.1) j.2.1 (.inr i)))
    (fun _ => hasPush_tuples) (fun _ => hasPush_tuples _) (fun j => eP j.1)
    (fun _ => hasPush_tuples _) (fun j => eA j.2.2) (fun _ => existsUnique_comp_relabel x _ _)
    (fun _ => relabel_mul_prod x _ _) H

variable {H}

/-- The lifts for products are natural along permutations of the factors if those for pushforwards
are natural along permutations of the entries. -/
theorem naturalAlong_tupleProducts (hH : ∀ (n : ℕ) (a : ColoursQCoh hm
      ((framedSpreads x e he).obj (tuples x (ULift.{u} (Fin (n + 1))))))
      (φ : Equiv.Perm (ULift.{u} (Fin (n + 1))))
      (f : a ⟶ ((framedPullbacks hm e he).map (relabel x φ)).obj a),
    H.NaturalAlong ⟨n, a⟩ ((hasPush_tuples a).pushMap (hasPush_tuples a) (relabel x φ)
      (relabel_comp_toAll x φ.surjective) f)) (j : κ × ℕ × ι) (σ : Equiv.Perm (Fin j.2.1)) :
    (tupleProducts eP eA H).NaturalAlong j (P j.1 ◁ (permPow (A j.2.2) j.2.1 σ).hom) := by
  refine HomLift.naturalAlong_products (F := framedPullbacks hm e he)
    (T := tuples x (ULift.{u} (Fin 1)))
    (B := fun n : ℕ => tuples x (ULift.{u} (Fin (n + 1)))) (b := fun _ => toAll _)
    (B' := fun j : κ × ℕ × ι => tuples x (ULift.{u} (Fin (n j.1 + 1)))) (b' := fun _ => toAll _)
    (a := fun j => a j.1) (d := toAll _) (c := fun j => c j.2.2) (n := fun j => j.2.1)
    (W := fun j => P j.1) (A := fun j => A j.2.2) (j := fun j => n j.1 + j.2.1)
    (q := fun j => relabel x (addLabels (n j.1) j.2.1 ∘ Sum.inl))
    (p := fun j i => relabel x (fun _ => addLabels (n j.1) j.2.1 (.inr i)))
    (fun _ => hasPush_tuples) (fun _ => hasPush_tuples _) (fun j => eP j.1)
    (fun _ => hasPush_tuples _) (fun j => eA j.2.2) (fun _ => existsUnique_comp_relabel x _ _)
    (fun _ => relabel_mul_prod x _ _) j σ H fun a s w f hs hs' => ?_
  let ℓ := addLabels (n j.1) j.2.1
  obtain rfl : s = relabel x ((ℓ.symm.trans ((Equiv.refl _).sumCongr σ.symm)).trans ℓ) := by
    refine eq_relabel x fun i => ?_
    obtain ⟨i | i, rfl⟩ := ℓ.surjective i
    · exact (congrArg (· ≫ entry x _ i) hs).trans (congrArg (entry x _) (by simp [ℓ]))
    · exact (congrArg (· ≫ entry x _ ⟨0⟩) (hs' i)).trans (congrArg (entry x _) (by simp [ℓ]))
  exact hH _ a _ f

end SatakeTheory.CoarseFunctor.FramedConvolution

end
