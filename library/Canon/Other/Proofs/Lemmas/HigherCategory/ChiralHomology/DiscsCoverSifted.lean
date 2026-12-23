import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Descent.Finality
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscsOverFibration
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.DiagonalCover

/-!
# Cofinality of the diagonal of discs passes to covers

Let a diagram of open subsets of `U` contain every finite set of points of `U` in a member and have
weakly contractible parts on the members containing a given set. Pairs of embeddings of discs with
a common member around them model all pairs, as two finite sets of centres lie in one member. So
if over each member the diagonal of the discs is cofinal over little discs, it is so over `U`.

## Main results

* `Canon.FramedEmbeddingFamily.isWeakEquivalence_snd_landing_prod`
* `Canon.DiscsAndOpens.isDiagonalEquivalence_of_cover`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Limits TopologicalSpace Set
open CartesianMonoidalCategory (fst snd)

namespace Canon

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace FramedEmbeddingFamily

variable {M : FramedSubmanifold n E} {k k' : ℕ} {T : SSet.{0}} {W : T _⦋0⦌ → Set M.carrier}

/-- **Pairs of embeddings in a cover.** Pairs of embeddings landing in one member model all
pairs. -/
theorem isWeakEquivalence_snd_landing_prod (hW : ∀ t, IsOpen (W t))
    (hmono : ∀ e : T _⦋1⦌, W (T.δ 1 e) ⊆ W (T.δ 0 e))
    (hfin : ∀ P : Set M.carrier, P.Finite → ∃ t, P ⊆ W t)
    (hcontr : ∀ K : Set M.carrier, (∃ t, K ⊆ W t) →
      IsWeakEquivalence (terminal.from (T.fullSubcomplex_o fun t ↦ K ⊆ W t : SSet.{0}))) :
    IsWeakEquivalence ((SSet.mappingSimplex (SSet.pairFamily (fun t ↦ landing M k (W t))
      fun t ↦ landing M k' (W t))).ι ≫ snd T (space M k ⊗ space M k')) := by
  refine (SSet.isWeakEquivalence_snd_pairFamily_iff (A := fun t ↦ centresIn M k (W t))
    (B := fun t ↦ centresIn M k' (W t)) (g₁ := 𝟙 _) (g₂ := 𝟙 _)
    (fun e ↦ landing_mono (hmono e)) (fun e ↦ landing_mono (hmono e))
    (fun e ↦ centresIn_mono (hmono e)) (fun e ↦ centresIn_mono (hmono e))
    (fun _ ↦ landing_le_centresIn) (fun _ ↦ landing_le_centresIn)
    (.of_isIso _) (.of_isIso _) (fun t ↦ isWeakEquivalence_landing_centresIn M k (hW t))
    fun t ↦ isWeakEquivalence_landing_centresIn M k' (hW t)).2 ?_
  let L := (centresIn M k univ).preimage (fst (space M k) (space M k')) ⊓
    (centresIn M k' univ).preimage (snd _ _)
  have : IsIso L.ι := ⟨SSet.Subcomplex.lift (𝟙 _)
    (fun _ _ _ ↦ ⟨fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩), rfl, rfl⟩
  have h := (isWeakEquivalence_toUnion_centresIn_prod (k := k) (k' := k') hW
    (fun _ ↦ subset_univ _) (fun P hP _ ↦ hfin P hP) hcontr).comp (IsWeakEquivalence.of_isIso L.ι)
  have e : SSet.mappingSimplex.toUnion (SSet.pairFamily (fun t ↦ centresIn M k (W t))
      fun t ↦ centresIn M k' (W t)) L (fun t _ _ hj ↦
        ⟨centresIn_mono (subset_univ _) _ hj.1, centresIn_mono (subset_univ _) _ hj.2⟩) ≫ L.ι =
      (SSet.mappingSimplex (SSet.pairFamily (fun t ↦ centresIn M k (W t))
        fun t ↦ centresIn M k' (W t))).ι ≫ snd T _ := rfl
  rw [e] at h
  exact h

end FramedEmbeddingFamily

namespace DiscsAndOpens

variable {M : FramedSubmanifold n E} {U : Opens M.carrier}

/-- The diagonal of the discs in an open subset is cofinal over little discs if this holds for
the members of a cover with finitely many points in one member and weakly contractible parts. -/
theorem isDiagonalEquivalence_of_cover {J : Type} [SmallCategory J] (W : J ⥤ Opens M.carrier)
    (hW : ∀ j, W.obj j ≤ U) (hfin : ∀ P : Set M.carrier, P.Finite → P ⊆ U → ∃ j, P ⊆ W.obj j)
    (hcontr : ∀ P : Set M.carrier, (∃ j, P ⊆ (W.obj j : Set M.carrier)) →
      IsWeakEquivalence (terminal.from
        (CategoryTheory.nerve (ObjectProperty.FullSubcategory fun j ↦ P ⊆ W.obj j))))
    (hD : ∀ j, SSet.IsDiagonalEquivalence (discsOverForget (M.restrictOpen (W.obj j)))) :
    SSet.IsDiagonalEquivalence (discsOverForget (M.restrictOpen U)) := by
  let F := fun t : (CategoryTheory.nerve J) _⦋0⦌ ↦ landedDiscs (hW (t.obj 0))
  have hp := fun V : Opens M.carrier ↦ isRightFibration_discsOverForget (M.restrictOpen V)
  refine SSet.IsDiagonalEquivalence.of_cover (F := F) (hp U)
    (fun e ↦ landedDiscs_mono (W.map e.hom).le (hW _))
    (fun t ↦ isRightFibration_landedDiscs (hW _) (hp _)) (fun t ↦ ?_)
    (isWeakEquivalence_mappingSimplex_landedDiscs W hW hfin hcontr) fun a b ↦ ?_
  · exact SSet.IsDiagonalEquivalence.of_iso (landedIso (hW (t.obj 0))).symm
      ((Iso.inv_comp_eq _).2 (landedIso_hom_discsOverForget _).symm) (hD (t.obj 0))
  let V := fun t : (CategoryTheory.nerve J) _⦋0⦌ ↦ memberPoints (U := U) W (t.obj 0)
  have hQ : ∀ t : (CategoryTheory.nerve J) _⦋0⦌, ∀ (X : SegalGamma) (l : ℕ)
      (j : FramedEmbeddingFamily (M.restrictOpen U) X.card l),
      DiscConeHom.LandsIn (W.obj (t.obj 0)) (.embedding j) ↔ ∀ i x p, j.toFun i x p ∈ V t :=
    fun _ _ _ _ ↦ Iff.rfl
  have hF := fun t (m : SimplexCategoryᵒᵖ) (σ : (discsOver (M.restrictOpen U)).obj m) ↦
    mem_landedDiscs_iff (hW ((t : (CategoryTheory.nerve J) _⦋0⦌).obj 0)) σ
  have hV : ∀ e : (CategoryTheory.nerve J) _⦋1⦌,
      V ((CategoryTheory.nerve J).δ 1 e) ⊆ V ((CategoryTheory.nerve J).δ 0 e) :=
    fun e _ hx ↦ image_mono (W.map e.hom).le hx
  have hmono : ∀ s e, SSet.fibreFamily F (discsOverForget (M.restrictOpen U)) s
      ((CategoryTheory.nerve J).δ 1 e) ≤ SSet.fibreFamily F (discsOverForget (M.restrictOpen U)) s
      ((CategoryTheory.nerve J).δ 0 e) :=
    fun _ e _ _ hx ↦ landedDiscs_mono (W.map e.hom).le (hW _) _ hx
  refine (SSet.isWeakEquivalence_snd_pairFamily_iff
    (fun e ↦ FramedEmbeddingFamily.landing_mono (hV e))
    (fun e ↦ FramedEmbeddingFamily.landing_mono (hV e)) (hmono a) (hmono b)
    (fun t ↦ DiscCone.landing_le_preimage_fibreUnit a (hQ t) (hF t))
    (fun t ↦ DiscCone.landing_le_preimage_fibreUnit b (hQ t) (hF t))
    (DiscCone.isWeakEquivalence_fibreUnit a) (DiscCone.isWeakEquivalence_fibreUnit b)
    (fun t ↦ DiscCone.isWeakEquivalence_fibreUnit_landing a (hQ t) (hF t))
    (fun t ↦ DiscCone.isWeakEquivalence_fibreUnit_landing b (hQ t) (hF t))).1 ?_
  refine FramedEmbeddingFamily.isWeakEquivalence_snd_landing_prod
    (fun t ↦ isOpen_memberPoints W _) hV (fun P hP ↦ ?_) fun K ⟨t, ht⟩ ↦
      isWeakEquivalence_terminal_memberPoints W hcontr ⟨_, ht⟩
  obtain ⟨j, hj⟩ := exists_subset_memberPoints W hfin hP
  exact ⟨ComposableArrows.mk₀ j, hj⟩

end DiscsAndOpens

end Canon
