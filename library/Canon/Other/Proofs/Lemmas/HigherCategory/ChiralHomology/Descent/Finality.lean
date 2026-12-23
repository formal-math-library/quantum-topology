import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Descent.LandedFibration
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Descent.LandingCover
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Descent.OpenParts
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscsOverFibration
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscsOverFibre
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.MappingSimplexFinalUlift

/-!
# Discs in the members of a cover are final

Let a diagram of open subsets of `U` contain every finite set of points of `U` in a member, and
let the part of its index on the members containing a given set be weakly contractible. Then the
mapping simplex of the discs landing in the members is final over the discs in `U`: colimits over
the discs in `U` may be computed over it.

## Main results

* `Canon.DiscsAndOpens.isWeakEquivalence_mappingSimplex_landedDiscs`
* `Canon.DiscsAndOpens.precomp_iff_landedFamily`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Limits TopologicalSpace Set
open CartesianMonoidalCategory (fst snd)

universe u

namespace Canon.DiscsAndOpens

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : FramedSubmanifold n E} {U : Opens M.carrier}
  {J : Type} [SmallCategory J] (W : J ⥤ Opens M.carrier) (hW : ∀ j, W.obj j ≤ U)

/-- The points of a member among those of the open subset. -/
def memberPoints (j : J) : Set (M.restrictOpen U).carrier :=
  Subtype.val ⁻¹' M.openPoints (W.obj j)

theorem isOpen_memberPoints (j : J) : IsOpen (memberPoints (U := U) W j) := by
  obtain ⟨O, hO, hWO⟩ := M.exists_isOpen_openPoints (W.obj j)
  refine isOpen_induced_iff.2 ⟨O, hO, Set.ext fun p ↦ ?_⟩
  simp only [memberPoints, Set.mem_preimage, hWO, mem_inter_iff]
  exact (and_iff_right (M.openPoints_subset U p.2)).symm

/-- The points of `M` which correspond to a set of points of the open subset. -/
def ambientPoints (K : Set (M.restrictOpen U).carrier) : Set M.carrier :=
  {p | p.1 ∈ Subtype.val '' K}

theorem subset_memberPoints_iff {K : Set (M.restrictOpen U).carrier} {j : J} :
    K ⊆ memberPoints W j ↔ ambientPoints K ⊆ (W.obj j : Set M.carrier) := by
  constructor
  · rintro h p ⟨q, hq, e⟩
    obtain ⟨p', hp', e'⟩ := h hq
    rwa [← Subtype.ext (e'.trans e)]
  · intro h q hq
    obtain ⟨p, -, e⟩ := q.2
    exact ⟨p, h ⟨q, hq, e.symm⟩, e⟩

variable
  (hfin : ∀ P : Set M.carrier, P.Finite → P ⊆ U → ∃ j, P ⊆ W.obj j)
  (hcontr : ∀ P : Set M.carrier, (∃ j, P ⊆ (W.obj j : Set M.carrier)) →
    IsWeakEquivalence (terminal.from
      (CategoryTheory.nerve (ObjectProperty.FullSubcategory fun j ↦ P ⊆ W.obj j))))

include hfin in
/-- Finitely many points of the open subset lie in a member. -/
theorem exists_subset_memberPoints {P : Set (M.restrictOpen U).carrier} (hP : P.Finite) :
    ∃ j, P ⊆ memberPoints W j := by
  obtain ⟨j, hj⟩ := hfin (ambientPoints P)
    ((hP.image Subtype.val).preimage Subtype.val_injective.injOn) fun p ⟨q, _, e⟩ ↦ by
      obtain ⟨p', hp', e'⟩ := q.2
      rwa [← Subtype.ext (e'.trans e)]
  exact ⟨j, (subset_memberPoints_iff W).2 hj⟩

include hcontr in
/-- The part of the index on the members containing a set of points is weakly contractible. -/
theorem isWeakEquivalence_terminal_memberPoints {K : Set (M.restrictOpen U).carrier}
    (hK : ∃ j, K ⊆ memberPoints W j) :
    IsWeakEquivalence (terminal.from ((CategoryTheory.nerve J).fullSubcomplex_o fun t ↦
      K ⊆ memberPoints W (t.obj 0) : SSet.{0})) := by
  obtain ⟨j, hj⟩ := hK
  let Q : ObjectProperty J := fun j ↦ ambientPoints K ⊆ W.obj j
  have hQ : (fun t : (CategoryTheory.nerve J) _⦋0⦌ ↦ K ⊆ memberPoints W (t.obj 0)) =
      fun t ↦ Q (t.obj 0) :=
    funext fun t ↦ propext (subset_memberPoints_iff W)
  rw [hQ]
  let e : CategoryTheory.nerve Q.FullSubcategory ≅
      ((CategoryTheory.nerve J).fullSubcomplex_o fun t ↦ Q (t.obj 0) : SSet.{0}) :=
    { hom :=
        { app := fun m ↦ ↾fun x ↦ ⟨(nerveMap Q.ι).app m x, fun i ↦ (x.obj i).property⟩
          naturality := fun _ _ _ ↦ rfl }
      inv :=
        { app := fun _ ↦ ↾fun x ↦ Q.lift x.1 x.2
          naturality := fun _ _ _ ↦ rfl } }
  have : IsIso e.inv := e.isIso_inv
  have := (IsWeakEquivalence.of_isIso e.inv).comp
    (hcontr (ambientPoints K) ⟨j, (subset_memberPoints_iff W).1 hj⟩)
  rwa [terminal.comp_from] at this

include hfin hcontr in
/-- The discs landing in the members model the discs in the open subset over each family of
discs. -/
theorem isWeakEquivalence_mappingSimplex_landedDiscs
    (s : (Δ[0] : SSet.{0}) ⟶ (LittleDiscs.activePart n : SSet.{0})) :
    IsWeakEquivalence ((SSet.mappingSimplex fun t : (CategoryTheory.nerve J) _⦋0⦌ ↦
      (landedDiscs (hW (t.obj 0))).preimage
        (SSet.vertexFibre (discsOverForget (M.restrictOpen U)) s).ι).ι ≫ snd _ _) := by
  refine DiscCone.isWeakEquivalence_mappingSimplex_fibre s _
    (fun t ↦ memberPoints W (t.obj 0)) (fun t _ _ _ f ↦ f.LandsIn (W.obj (t.obj 0)))
    (fun _ _ _ _ ↦ Iff.rfl) (fun t _ σ ↦ mem_landedDiscs_iff (hW _) σ)
    (fun e _ hx ↦ image_mono (W.map e.hom).le hx) ?_
  let k := (DiscCone.fibreIndex s).card
  let V := fun t : (CategoryTheory.nerve J) _⦋0⦌ ↦ memberPoints (U := U) W (t.obj 0)
  have hV : IsWeakEquivalence (SSet.mappingSimplex.toUnion
      (fun t ↦ FramedEmbeddingFamily.landing (M.restrictOpen U) k (V t))
      (FramedEmbeddingFamily.landing (M.restrictOpen U) k univ)
      fun t ↦ FramedEmbeddingFamily.landing_mono (subset_univ _)) := by
    refine FramedEmbeddingFamily.isWeakEquivalence_toUnion_landing isOpen_univ
      (fun t ↦ isOpen_memberPoints W _) (fun _ ↦ subset_univ _)
      (fun e _ hx ↦ image_mono (W.map e.hom).le hx) (fun P hP _ ↦ ?_)
      fun K ⟨t, ht⟩ ↦ isWeakEquivalence_terminal_memberPoints W hcontr ⟨_, ht⟩
    obtain ⟨j, hj⟩ := exists_subset_memberPoints W hfin hP
    exact ⟨ComposableArrows.mk₀ j, hj⟩
  have : IsIso (FramedEmbeddingFamily.landing (M.restrictOpen U) k univ).ι := ⟨
    { app := fun _ ↦ ↾fun j ↦ ⟨j, fun _ _ _ ↦ trivial⟩
      naturality := fun _ _ _ ↦ rfl }, rfl, rfl⟩
  have e : SSet.mappingSimplex.toUnion
      (fun t ↦ FramedEmbeddingFamily.landing (M.restrictOpen U) k (V t))
      (FramedEmbeddingFamily.landing (M.restrictOpen U) k univ)
      (fun t ↦ FramedEmbeddingFamily.landing_mono (subset_univ _)) ≫
      (FramedEmbeddingFamily.landing (M.restrictOpen U) k univ).ι =
      (SSet.mappingSimplex fun t ↦ FramedEmbeddingFamily.landing (M.restrictOpen U) k (V t)).ι ≫
        snd (CategoryTheory.nerve J) _ := rfl
  have h := hV.comp (IsWeakEquivalence.of_isIso
    (FramedEmbeddingFamily.landing (M.restrictOpen U) k univ).ι)
  rw [e] at h
  exact h

include hfin hcontr in
/-- **Finality for descent.** Colimits over the discs in an open subset are computed over the
mapping simplex of the discs landing in the members of a cover. -/
theorem precomp_iff_landedFamily
    {X : SSet.{u}} [SSet.Quasicategory X]
    {k : SSet.uliftFunctor.{u, 0}.obj (discsOver (M.restrictOpen U)) ⊗ Δ[1] ⟶ X} {z : X _⦋0⦌}
    (hk : SSet.ι₁ ≫ k = SSet.const z) :
    SSet.IsColimitCylinder
        (((SSet.mappingSimplex (landedFamily W hW)).ι ≫ snd _ _) ▷ Δ[1] ≫ k) z ↔
      SSet.IsColimitCylinder k z :=
  SSet.IsColimitCylinder.precomp_iff_mappingSimplex_ulift (isRightFibration_discsOverForget _)
    (fun t : (CategoryTheory.nerve J) _⦋0⦌ ↦ landedDiscs (hW (t.obj 0)))
    (fun e ↦ landedDiscs_mono (W.map e.hom).le (hW _)) (fun _ ↦ isRightFibration_landedDiscs (hW _)
        (isRightFibration_discsOverForget _))
    (isWeakEquivalence_mappingSimplex_landedDiscs W hW hfin hcontr) hk

end Canon.DiscsAndOpens
