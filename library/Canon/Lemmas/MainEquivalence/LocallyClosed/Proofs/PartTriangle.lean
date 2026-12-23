import Canon.Lemmas.MainEquivalence.LocallyClosed.Proofs.Crystals

/-!
# The part of a crystal over a closed locus

Let `S` be cut out in a prestack, with the complementary locus `O`.  Each crystal has a part that
vanishes over `O`, and the other term of the triangle vanishes over `S`.  Maps from crystals that
vanish over `O` only see this part.

## Main results

* `SatakeTheory.MainEquivalence.exists_partTriangle`: the triangle.
* `SatakeTheory.MainEquivalence.bijective_comp_of_zeroOver`: maps into the part.
-/

universe u

open CategoryTheory Limits Pretriangulated Triangulated DerivedGeometry
  DerivedGeometry.ClassicalPrestack LanglandsTheory
open DerivedGeometry.Prestack (underlyingPullback isStableCategory_qcoh)
open LanglandsTheory.Kashiwara (CutOut locusPoints locusPoints_of_hom)
open SatakeTheory.OneLabel (ZeroOver)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} {S O : Set X.obj}
  (h : CutOut X S O)

include h

/-- **The part of a crystal over a cut-out locus**: the other term of the triangle vanishes over the
locus. -/
theorem exists_partTriangle (M : StableHomotopy (isStableCategory_qcoh X.deRham)) :
    ∃ (N C : StableHomotopy (isStableCategory_qcoh X.deRham)) (t : N ⟶ M) (g : M ⟶ C)
      (d : C ⟶ N⟦(1 : ℤ)⟧), Triangle.mk t g d ∈ distTriang _ ∧ ZeroOver O N ∧ ZeroOver S C := by
  have := mono_dgPointsMap_restrictPointsι (X := X) (locusPoints O) locusPoints_of_hom
  obtain ⟨R, adj, _, _⟩ := exists_rightAdjoint_of_cutOut _ (cutOut_locusPoints h)
    (range_dgPointsMap_restrictPointsι (locusPoints O) locusPoints_of_hom)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh X.deRham)
    (hD := isStableCategory_qcoh (restrictPoints X (locusPoints O) locusPoints_of_hom).deRham)
    (F := underlyingPullback (deRhamMap (restrictPointsι X (locusPoints O) locusPoints_of_hom)))
    (Prestack.preservesSmallColimits_underlyingPullback_field _)
  obtain ⟨N, t, d, hT⟩ := distinguished_cocone_triangle₁ (adj.unit.app M)
  exact ⟨N, _, t, adj.unit.app M, d, hT, (isZero_locus_iff h.mem_open_of_hom).1
    ((Triangle.isZero₁_iff_isIso₂ _ ((StableHomotopy.map _ _ (underlyingPullback (deRhamMap
      (restrictPointsι X (locusPoints O) locusPoints_of_hom)))).map_distinguished _ hT)).2
      (inferInstanceAs (IsIso ((StableHomotopy.map _ _ _).map (adj.unit.app M))))),
    zeroOver_of_adjunction h adj _⟩

/-- **Maps from a crystal on a cut-out locus** see only the part over the locus. -/
theorem bijective_comp_of_zeroOver {N M C N' : StableHomotopy (isStableCategory_qcoh X.deRham)}
    {t : N ⟶ M} {g : M ⟶ C} {d : C ⟶ N⟦(1 : ℤ)⟧} (hT : Triangle.mk t g d ∈ distTriang _)
    (hC : ZeroOver S C) (hN' : ZeroOver O N') :
    Function.Bijective fun f : N' ⟶ N => f ≫ t := by
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh X.deRham)
    (hD := isStableCategory_qcoh (restrictPoints X (locusPoints S) locusPoints_of_hom).deRham)
    (F := underlyingPullback (deRhamMap (restrictPointsι X (locusPoints S) locusPoints_of_hom)))
    (Prestack.preservesSmallColimits_underlyingPullback_field _)
  let F := StableHomotopy.map (isStableCategory_qcoh X.deRham)
    (isStableCategory_qcoh (restrictPoints X (locusPoints S) locusPoints_of_hom).deRham)
    (underlyingPullback (deRhamMap (restrictPointsι X (locusPoints S) locusPoints_of_hom)))
  have hF : IsZero (F.obj C) := (isZero_locus_iff h.mem_of_hom).2 hC
  have h₀ (n : ℤ) (f : N' ⟶ C⟦n⟧) : f = 0 := (bijective_restrictClosed h hN').1
    ((((shiftFunctor _ n).map_isZero hF).of_iso ((F.commShiftIso n).app C)).eq_of_tgt _ _)
  refine ⟨fun f f' hf => sub_eq_zero.1 ?_, fun f => ?_⟩
  · obtain ⟨g', hg'⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hT) (f - f')
      ((Preadditive.sub_comp ..).trans (sub_eq_zero.2 hf))
    exact hg'.trans ((congrArg (· ≫ _) (h₀ (-1) g')).trans zero_comp)
  · obtain ⟨f', hf'⟩ := Triangle.coyoneda_exact₂ _ hT f ((cancel_mono
      ((shiftFunctorZero (StableHomotopy _) ℤ).inv.app C)).1 ((h₀ 0 _).trans zero_comp.symm))
    exact ⟨f', hf'.symm⟩

end SatakeTheory.MainEquivalence
