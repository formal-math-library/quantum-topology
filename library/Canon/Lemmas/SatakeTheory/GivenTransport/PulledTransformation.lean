import Canon.Lemmas.SatakeTheory.GivenTransport.ChangedEnds
import Canon.Lemmas.SatakeTheory.GivenTransport.PullbackEquivalence
import Canon.Lemmas.SatakeTheory.GivenTransport.PullbackHomotopy

/-!
# Transformations of sections pulled back along a square that commutes up to homotopy

Let `J` and `h` be maps out of a space over the base and `g` and `j` maps to one with `J ≫ g` and
`h ≫ j` homotopic.  A transformation from sections `x` to the pullback of sections `N` along `g`
gives one from the pullback of `x` along `J` to that of the pullback of `N` along `j` along `h`.  It
has coCartesian and universal components where the given one has them.

## Main results

* `SatakeTheory.exists_pulledTransformation`
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral LanglandsTheory
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

variable {B E K K' X Y L : SSet.{w}} [Quasicategory B] {p : E ⟶ B ⊗ NFin.{w}} {k : K ⟶ B}
  {k' : K' ⟶ B} {a : X ⟶ B} {b : Y ⟶ B} {J : K' ⟶ K} (hJ : J ≫ k = k') {g : K ⟶ X}
  (hg : g ≫ a = k) {h : K' ⟶ Y} (hh : h ≫ b = k') {j : Y ⟶ X} (hj : j ≫ a = b)
  {r : K' ⊗ Δ[1] ⟶ X} (hr : r ≫ a = fst _ _ ≫ k') (r₀ : ι₀ ≫ r = J ≫ g) (r₁ : ι₁ ≫ r = h ≫ j)

include hr r₀ r₁ in
/-- **Transformations of sections pulled back** along a square that commutes up to homotopy. -/
theorem exists_pulledTransformation (hq : IsCoCartesianFamily p) {x : L ⟶ sectionsOn p k}
    {N : L ⟶ sectionsOn p a} {u : L ⊗ Δ[1] ⟶ sectionsOn p k} (u₀ : ι₀ ≫ u = x)
    (u₁ : ι₁ ≫ u = N ≫ sectionsPullback p g hg) {c : Δ[1] ⟶ NFin.{w}}
    (hu : u ≫ coCartesianSectionsProj p _ = snd _ _ ≫ c) :
    ∃ (θ : L ⊗ Δ[1] ⟶ sectionsOn p k') (θ₀ : ι₀ ≫ θ = x ≫ sectionsPullback p J hJ)
      (θ₁ : ι₁ ≫ θ = (N ≫ sectionsPullback p j hj) ≫ sectionsPullback p h hh),
      θ ≫ coCartesianSectionsProj p _ = snd _ _ ≫ c ∧
      ∀ l : L _⦋0⦌,
        (IsCoCartesianEdge (coCartesianSectionsProj p _) (MapEdge.component u u₀ u₁ l).edge →
          IsCoCartesianEdge (coCartesianSectionsProj p _) (MapEdge.component θ θ₀ θ₁ l).edge) ∧
        (MarkedPair.Descends p (lift k (SSet.const (NFin.pt 1))) J →
          MarkedPair.Descends p (lift a (SSet.const (NFin.pt 1))) j →
          ∀ {m n o : FinPtd.{w}} {φ : m ⟶ n} {ψ : n ⟶ o},
          IsUniversalOver (sectionsIndex p k) (sectionsIndex p a) (sectionsFunctor p g hg) φ ψ
            (x := HomotopyCategory.mk (x.app _ l)) (y := HomotopyCategory.mk (N.app _ l))
            (HomotopyCategory.homMk (MapEdge.component u u₀ u₁ l).toTruncated) →
          IsUniversalOver (sectionsIndex p k') (sectionsIndex p b) (sectionsFunctor p h hh) φ ψ
            (x := HomotopyCategory.mk ((x ≫ sectionsPullback p J hJ).app _ l))
            (y := HomotopyCategory.mk ((N ≫ sectionsPullback p j hj).app _ l))
            (HomotopyCategory.homMk (MapEdge.component θ θ₀ θ₁ l).toTruncated)) := by
  have hp := hq.1.1
  have := quasicategory_tensor_NFin B
  have : Quasicategory NFin.{w} := inferInstanceAs (Quasicategory (nerve FinPtd.{w}))
  have : Quasicategory (sectionsOn p k') := quasicategory_coCartesianSections_of_innerFibration p _
  have hi : InnerFibration (coCartesianSectionsProj p (k' ▷ NFin.{w})) :=
    (hq.isSymmetricMonoidal_sections k').isCoCartesianFibration.1
  obtain ⟨α, α₀, α₁, hα, hαi⟩ := exists_pullbackHomotopy r hr r₀ r₁ (by rw [Category.assoc, hg, hJ])
    (by rw [Category.assoc, hj, hh]) hp
  have a₀ : ι₀ ≫ u ≫ sectionsPullback p J hJ = x ≫ sectionsPullback p J hJ := by
    rw [← Category.assoc, u₀]
  have a₁ : ι₁ ≫ u ≫ sectionsPullback p J hJ =
      N ≫ sectionsPullback p (J ≫ g) (by rw [Category.assoc, hg, hJ]) := by
    rw [← Category.assoc, u₁, Category.assoc, sectionsPullback_comp]
  have b₀ : ι₀ ≫ N ▷ Δ[1] ≫ α =
      N ≫ sectionsPullback p (J ≫ g) (by rw [Category.assoc, hg, hJ]) := by
    rw [ι₀_comp_assoc, α₀]
  have b₁ : ι₁ ≫ N ▷ Δ[1] ≫ α = (N ≫ sectionsPullback p j hj) ≫ sectionsPullback p h hh := by
    rw [ι₁_comp_assoc, α₁]
    exact (N ≫= (sectionsPullback_comp p j hj h hh).symm).trans (Category.assoc _ _ _).symm
  obtain ⟨θ, θ₀, θ₁, hθ, hl⟩ := exists_changedEnd (q := coCartesianSectionsProj p (k' ▷ NFin.{w}))
    a₀ a₁ b₀ b₁ (c := c) (by rw [Category.assoc, sectionsPullback_proj, hu]) (by
      rw [Category.assoc, hα, whiskerRight_fst_assoc, ← sectionsPullback_proj p g hg,
        ← reassoc_of% u₁, hu, ι₁_snd_assoc, SSet.const_comp, SSet.comp_const])
  refine ⟨θ, θ₀, θ₁, hθ, fun l => ?_⟩
  obtain ⟨s⟩ := hl l
  have hb : (MapEdge.component (N ▷ Δ[1] ≫ α) b₀ b₁ l).edge =
      (MapEdge.component α α₀ α₁ (N.app _ l)).edge := by
    refine congrArg SSet.yonedaEquiv ?_
    rw [lift_whiskerRight_assoc, SSet.const_comp]
  have ha : (MapEdge.component (u ≫ sectionsPullback p J hJ) a₀ a₁ l).edge =
      (sectionsPullback p J hJ).app _ (MapEdge.component u u₀ u₁ l).edge :=
    SSet.yonedaEquiv_comp _ _
  refine ⟨fun hul => ?_, fun hJd hjd m n o φ ψ hul => ?_⟩
  · have h₂ := (isSymMonFunctor_sectionsPullback hq J hJ).2 _ hul
    rw [← ha, ← s.d₂] at h₂
    have h₀ : IsCoCartesianEdge (coCartesianSectionsProj p (k' ▷ NFin.{w}))
        (MapEdge.component α α₀ α₁ (N.app _ l)).edge := by
      exact isCoCartesianEdge_of_isInvertibleEdge hi _
        ((isInvertibleEdge_iff_isIso_homMk _).2 (hαi _))
    rw [← hb, ← s.d₀] at h₀
    rw [← s.d₁]
    exact IsCoCartesianEdge.long_of_triangle hi _ h₂ h₀
  · have : (sectionsFunctor p J hJ).IsEquivalence :=
      isEquivalence_hoFunctor_map (isEquivalence_sectionsPullback hq hJ hJd)
    have : (sectionsFunctor p j hj).IsEquivalence :=
      isEquivalence_hoFunctor_map (isEquivalence_sectionsPullback hq hj hjd)
    obtain ⟨τ, hτ, hτy⟩ := exists_pullbackIso hp α₀ α₁ hα hαi
    refine isUniversalOver_of_iso_square (isOperatorCategory_sectionsIndex hq a)
      (sectionsFunctor_index p J hJ) (sectionsFunctor_index p j hj) (sectionsFunctor_index p h hh)
      (sectionsFunctor_comp p g hg J hJ) (sectionsFunctor_comp p j hj h hh) τ hτ hul ?_ ?_
      (θ₁ := HomotopyCategory.homMk
        (MapEdge.component (u ≫ sectionsPullback p J hJ) a₀ a₁ l).toTruncated) ?_ ?_
    · rfl
    · rfl
    · exact homMk_heq_of_edge_eq (sectionsPullback p J hJ) _ _ ha.symm
    · refine heq_of_eq ((HomotopyCategory.homMk_comp_homMk s.toTruncated).symm.trans ?_)
      refine congrArg (_ ≫ ·) (Eq.trans ?_ (hτy _).symm)
      exact congrArg (fun e : Edge _ _ => HomotopyCategory.homMk e.toTruncated) (SSet.Edge.ext hb)

end SatakeTheory

end
