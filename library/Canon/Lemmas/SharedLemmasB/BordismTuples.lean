import Canon.Bordism.Higher.Gamma
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# Tuples of disjoint bordisms and the ambient dimension

The simplices of the `Γ`-object of embedded bordisms come from bordisms in some `ℝ^r × ℝ^d`: an
`m`-tuple is a family of `m` disjoint simplices of one `PBordV r n d` with the same intervals.
For `m = 1` these families have no condition, and the space of `1`-tuples is the colimit of the
sequence of the spaces `PBordV r n d`.

## Main definitions

* `SharedLemmasB.ambientStep r n d`: the inclusion of `PBordV r n d` in `PBordV (r + 1) n d`.
* `SharedLemmasB.singleTuple r n d`: a bordism in `ℝ^r × ℝ^d` as a `1`-tuple.

## Main results

* `SharedLemmasB.exists_tuple_iff`: the tuples of bordisms in terms of `PBordV r n d`.
* `SharedLemmasB.nonempty_isColimit_singleTuple`: the space of `1`-tuples is the colimit.
-/

open CategoryTheory Limits Opposite HigherBord

namespace SharedLemmasB

variable {n d m : ℕ} {K : (Fin d → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- Intervals and sets belong to an `m`-tuple of disjoint bordisms exactly when, for some `r`, the
sets are the images of the total spaces of `m` disjoint simplices of `PBordV r n d` with these
intervals. -/
theorem exists_tuple_iff (I : ∀ i : Fin d, IntSimplex (K.unop i).len L.unop.len)
    (M : Fin m → Set (TotalInf d L.unop.len)) :
    (∃ p : (((PBordGamma n d).obj m).obj K).obj L,
        PBordGamma.intervals p = I ∧ PBordGamma.total p = M) ↔
      ∃ (r : ℕ) (σ : Fin m → ((PBordV r n d).obj K).obj L),
        (∀ β, (σ β).I = I ∧ Total.toInf '' (σ β).M = M β) ∧
          Pairwise fun β β' => Disjoint (σ β).M (σ β').M := by
  constructor
  · rintro ⟨p, rfl, rfl⟩
    obtain ⟨⟨r, h⟩, hdisj⟩ := p.2
    choose σ hσ using h
    refine ⟨r, σ, hσ, fun β β' hβ => Disjoint.of_image (f := Total.toInf) ?_⟩
    have h := hdisj hβ
    rwa [Function.onFun, ← (hσ β).2, ← (hσ β').2] at h
  · rintro ⟨r, σ, hσ, hdisj⟩
    refine ⟨⟨(I, M), ⟨r, fun β => ⟨σ β, hσ β⟩⟩, fun β β' hβ => ?_⟩, rfl, rfl⟩
    change Disjoint (M β) (M β')
    rw [← (hσ β).2, ← (hσ β').2]
    exact (Set.disjoint_image_iff Total.toInf_injective).2 (hdisj hβ)

/-- The bordisms in `ℝ^r × ℝ^d` as bordisms in `ℝ^(r+1) × ℝ^d`. -/
def ambientStep (r n d : ℕ) : PBordV r n d ⟶ PBordV (r + 1) n d where
  app K :=
    { app := fun L => TypeCat.ofHom PBordSimplex.stabilize
      naturality := fun L L' m => by
        ext σ : 3
        exact PBordSimplex.ext rfl rfl }
  naturality K K' g := by
    ext L σ : 4
    exact PBordSimplex.ext rfl (Set.ext fun x => and_right_comm)

/-- A bordism in `ℝ^r × ℝ^d` as a `1`-tuple of bordisms in `ℝ^∞ × ℝ^d`. -/
def singleTuple (r n d : ℕ) : PBordV r n d ⟶ (PBordGamma n d).obj (1 : ℕ) where
  app K :=
    { app := fun L => TypeCat.ofHom fun σ => ⟨(σ.I, fun _ => Total.toInf '' σ.M),
        ⟨r, fun _ => ⟨σ, rfl, rfl⟩⟩, fun β β' h => absurd (Subsingleton.elim β β') h⟩
      naturality := fun L L' m => by
        ext σ : 3
        exact Subtype.ext (Prod.ext rfl (funext fun _ =>
          Total.toInf_image_preimage_map m.unop.toOrderHom σ.M)) }
  naturality K K' g := by
    ext L σ : 4
    exact Subtype.ext (Prod.ext rfl (funext fun _ => Total.toInf_image_inter σ.M _))

/-- The `1`-tuple of a bordism does not change when the ambient space is enlarged. -/
theorem ambientStep_comp_singleTuple (r n d : ℕ) :
    ambientStep r n d ≫ singleTuple (r + 1) n d = singleTuple r n d := by
  ext K L σ : 6
  exact Subtype.ext (Prod.ext rfl (funext fun _ => PBordSimplex.toInf_image_stabilize σ))

/-- A bordism in `ℝ^r × ℝ^d` is determined by its `1`-tuple. -/
theorem injective_singleTuple (r : ℕ) :
    Function.Injective (((singleTuple r n d).app K).app L) := fun σ τ h => by
  have h' := congrArg Subtype.val h
  exact PBordSimplex.ext (congrArg Prod.fst h')
    (Set.image_injective.2 Total.toInf_injective (congrFun (congrArg Prod.snd h') 0))

/-- The space of `1`-tuples as a cocone beneath the sequence of the spaces `PBordV r n d`. -/
def singleCocone (n d : ℕ) : Cocone (Functor.ofSequence fun r => ambientStep r n d) where
  pt := (PBordGamma n d).obj (1 : ℕ)
  ι := NatTrans.ofSequence (fun r => singleTuple r n d) fun r => by
    rw [Functor.ofSequence_map_homOfLE_succ]
    exact (ambientStep_comp_singleTuple r n d).trans (Category.comp_id _).symm

/-- The space of `1`-tuples of bordisms is the colimit of the spaces `PBordV r n d` along the
inclusions `ℝ^r ⊂ ℝ^(r+1)`. -/
theorem nonempty_isColimit_singleTuple (n d : ℕ) : Nonempty (IsColimit (singleCocone n d)) := by
  refine ⟨evaluationJointlyReflectsColimits _ fun K =>
    evaluationJointlyReflectsColimits _ fun L =>
      Types.FilteredColimit.isColimitOf' _ _ (fun p => ?_) fun r σ τ h =>
        ⟨r, 𝟙 r, congrArg _ (injective_singleTuple r h)⟩⟩
  obtain ⟨⟨r, h⟩, -⟩ := p.2
  obtain ⟨σ, hI, hM⟩ := h 0
  refine ⟨r, σ, Subtype.ext (Prod.ext hI.symm (funext fun β => ?_))⟩
  rw [Subsingleton.elim β 0]
  exact hM.symm

end SharedLemmasB
