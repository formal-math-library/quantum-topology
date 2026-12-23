import Canon.Bridge.Proofs.InfinityCat.IndCompletion.FibrewiseStable
import Canon.Lemmas.FurtherTheory.InfinityCat.AdjointGeneration
import Canon.Lemmas.InfinityCat.PrLLimits.PullbackFree
import Canon.Lemmas.InfinityCat.StableSections.ZeroDetection
import Canon.Lemmas.MainEquivalence.SingularSupport.CompactNilpotence

/-!
# Nilpotent endomorphisms of compact coCartesian sections

In a family of stable infinity-categories with colimits, an endomorphism of some degree of a
compact coCartesian section is nilpotent if its values are.

## Main results

* `SatakeTheory.MainEquivalence.exists_shiftedPow_eq_zero_of_sections`: the statement.
-/

universe w

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  InfinityCat SSet
open Triangulated.CompactThick (factorsFiniteSums)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {S X Z : SSet.{w + 1}} [Quasicategory S] {p : X ⟶ S} {q : Z ⟶ S} {i : X ⟶ Z}
  (hi : IsFibrewiseIndCompletion.{w} p q i)
  (hst : ∀ s, IsStableCategory (InfinityCat.fibre p s : SSet.{w + 1}))
  (hsmall : ∀ s : S _⦋0⦌, ∃ (J : SSet.{w + 1}) (_ : ∀ n, Small.{w} (J.obj n))
    (φ : J ⟶ (InfinityCat.fibre p s : SSet.{w + 1})), InfinityCat.IsEquivalence φ)
  (hex : ∀ {s t : S _⦋0⦌} (f : Edge s t), ∃ F,
    IsAssociatedFunctor p f F ∧ SSet.IsRightExact F)
  (hS : IsStableCategory (coCartesianSections q (fst S Δ[0]) : SSet.{w + 1}))
  (hZ : ∀ s, IsStableCategory (InfinityCat.fibre q s : SSet.{w + 1}))

include hi hst hsmall hex

/-- **Endomorphisms of compact sections** are nilpotent if their values are. -/
theorem exists_shiftedPow_eq_zero_of_sections
    (ev : ∀ s, (coCartesianSections q (fst S Δ[0]) : SSet.{w + 1}) ⟶
      (InfinityCat.fibre q s : SSet.{w + 1}))
    (hev : ∀ s, ev s ≫ (InfinityCat.fibre q s).ι = coCartesianSectionsEval q (fst S Δ[0]) s)
    {x : StableHomotopy hS} (hx : factorsFiniteSums.{w} (StableHomotopy hS) x) {m : ℤ}
    (φ : ShiftedHom x x m)
    (h : ∀ s, ∃ n, (StableHomotopy.map hS (hZ s) (ev s)).map (shiftedPow φ n) = 0) :
    ∃ n, shiftedPow φ n = 0 := by
  have hg : fst S (Δ[0] : SSet.{w + 1}) = fst _ _ ≫ 𝟙 _ := (Category.comp_id _).symm
  have := hS.quasicategory
  have (s : S _⦋0⦌) := (hZ s).quasicategory
  have hc : SSet.IsCocomplete.{w} (coCartesianSections q (fst S Δ[0]) : SSet.{w + 1}) :=
    isCocomplete_of_hasColimitsOfShape fun L hL =>
      hi.hasColimitsOfShape_coCartesianSections hst hsmall hex hg hL
  have hG := fun {s t : S _⦋0⦌} (f : Edge s t) =>
    hi.exists_transport_preservesColimitsOfShape hst hsmall hex f
  have hE (s : S _⦋0⦌) : SSet.PreservesSmallColimits.{w} (ev s) := by
    refine (preservesSmallColimits_iff _).2 fun L hL h x hh => ?_
    refine (isColimitCocone_coCartesianSections_iff (M := 𝟙 _) hi.2.1 hg (fun s => ?_)
      (fun f => ?_) ev hev hh.1).1 hh s
    · obtain ⟨-, _, hp⟩ := hi.isStableCategory_isPresentable_fibre hst hsmall s
      exact hp.hasColimitsOfShape hL
    · obtain ⟨G, hG, hGc, -⟩ := hG f
      exact ⟨G, hG, hGc L hL⟩
  have := FurtherTheory.StableHomotopy.hasCoproducts.{w, w + 1} (hC := hS) hc
  have hT (s : S _⦋0⦌) := StableHomotopy.exists_isTriangulated_map (hC := hS) (hD := hZ s) (hE s)
  let (s : S _⦋0⦌) : (StableHomotopy.map hS (hZ s) (ev s)).CommShift ℤ := (hT s).choose
  have (s : S _⦋0⦌) : (StableHomotopy.map hS (hZ s) (ev s)).IsTriangulated := (hT s).choose_spec
  have (s : S _⦋0⦌) : PreservesColimitsOfShape (Discrete (ULift.{w} ℕ))
      (StableHomotopy.map hS (hZ s) (ev s)) :=
    FurtherTheory.StableHomotopy.preservesCoproducts hc (hE s) _
  refine exists_shiftedPow_eq_zero.{w} (F := fun s => StableHomotopy.map hS (hZ s) (ev s))
    (fun y hy => ?_) hx φ h
  obtain ⟨y, rfl⟩ : ∃ y', hoObj y' = y := ⟨y.as.as, rfl⟩
  refine (FurtherTheory.isZeroVertex_iff_isZero hS).1
    (isZeroVertex_coCartesianSections_of_values hi.2.1 (fun s => (hZ s).exists_zero)
      (isFibreZero_of_isCoCartesianEdge hi.2.1 fun f => by
        obtain ⟨G, hG, -, hG₀⟩ := hG f
        exact ⟨G, hG, hG₀⟩) (𝟙 _) hg fun s => ?_)
  exact ⟨s, (ev s).app _ y, (FurtherTheory.isZeroVertex_iff_isZero (hZ s)).2 (hy s),
    congrArg (fun φ : (coCartesianSections q (fst S Δ[0]) : SSet.{w + 1}) ⟶ Z => φ.app _ y) (hev s)⟩

end SatakeTheory.MainEquivalence

end
