/-
Invariant states of points where only like lines meet.
-/
import Canon.Lemmas.RefinedNotions.InvariantStates.Proofs.Comparison

/-!
# Invariant states of like lines

If only like lines without walls meet a point, all of which arrive or all of which leave, the half
twists of neighbouring lines generate the symmetries of the sphere around it.  So they decide
whether a state is invariant.

## Main results

* `RefinedNotions.InvariantStates.isInvariant_iff_map_halfTurn`: a state is invariant exactly if the
  mapping cylinders of the half twists fix its vector.
-/

open BordismB.MarkedSurface BraidRep CategoryTheory DefectTQFT.RTDefect DGGPR
open Braid.BraidGroup (toPerm)
open DefectTQFT (RTTheory fillingVector)
open FarTopology.ConformalBlocks (SurfaceDecoration)

noncomputable section

namespace RefinedNotions.InvariantStates

variable {ι : Type 1} {C : ι → Type 1}
  [∀ i, Category.{0} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear ℂ (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct ℂ (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct ℂ fun a => θ (f a)}
  {d : SphereDrawing P E} {left right : ℕ} {back : ∀ b, Fin (d.marks b).length → ℕ}
  {hd : IsEquator d left right back} [LeftRigidCategory (regionProduct E d.regions).carrier]

/-- **Half twists of neighbours decide whether a state of like lines is invariant.** -/
theorem isInvariant_iff_map_halfTurn {r : ℂ}
    (Z : RTTheory ℂ (regionProduct E d.regions).twist r) (M₀ : CGP.UnitBall.Model)
    (δ : SurfaceDecoration (strandModel d)) {b : Bool}
    {y : {x : LineLabel P E // loopRegions x.region ⊆ d.regions}} (hy : y.1.size = 0)
    (hends : ∀ k, ends d k = (b, .inl y)) :
    ∃ g, (∀ f, ∃ W : DecoratedCobordism _ (strandSphere δ), IsBall M₀ g f W) ∧
      ∀ (x : PointLabel hd) (like : HasLikeWalls d.around d.sphere d.strand)
        (W : DecoratedCobordism _ (strandSphere δ)), IsBall M₀ g x.hom W →
          (x.IsInvariant like ↔ ∀ (i : Fin (size d.marks - 1))
            (M : DecoratedCobordism (strandSphere δ) (strandSphere δ)),
              M.IsMappingCylinder (halfTurn _ (by have := i.isLt; omega) (leftMark i).succ).1 →
                (Z.map M).hom (fillingVector Z.map Z.unit W) = fillingVector Z.map Z.unit W) := by
  have := hasFiniteBiproducts Z
  obtain ⟨V, hV, ⟨g, hg⟩, hA⟩ := exists_acts Z δ M₀
  have hline (b i) : ∃ y : {x : LineLabel P E // loopRegions x.region ⊆ d.regions},
      d.strand b i = .inl y ∧ y.1.size = 0 :=
    ⟨y, congrArg Prod.snd ((ends_place d ⟨b, i⟩).symm.trans (hends _)), hy⟩
  have hs (β : Braid.BraidGroup (size d.marks)) (k) : ends d (toPerm _ β k) = ends d k :=
    (hends _).trans (hends _).symm
  have hX (β : Braid.BraidGroup (size d.marks)) (k) :
      strandColour d k = strandColour d (toPerm _ β k) :=
    congrArg (endColour StrandLabel.obj) (hs β k).symm
  refine ⟨g, exists_isBall (hg _).1, fun x like W hW => ?_⟩
  rw [fillingVector_eq (hg _).2 hW, isInvariant_iff_ends hline x like]
  refine ⟨fun h i M hM => ?_, fun h β hβ Y z => ?_⟩
  · have hf := hA _ _ _ (.half (by have := i.isLt; omega) i)
    obtain ⟨W, -, hf, hM'⟩ := hf.map _ _ (hX _)
    rw [hM' M hM]
    exact congrArg (V _) (eq_of_colourUpper (endColour StrandLabel.obj) (s := ends d) fun Y y => by
      rw [Category.assoc, follows_comp_colourUpper (hs _) hf fun k => fullTurns_zero _ _,
        h _ (hs _) Y y])
  · clear hβ
    rw [← Category.assoc]
    generalize hu : bentState d x.hom ≫ colourUpper (fun k => z (ends d k)) = u
    induction β using Braid.BraidGroup.induction_σ with
    | one => rw [map_one]; exact Category.comp_id _
    | gen i =>
      have hf := hA _ _ _ (.half (by have := i.isLt; omega) i.rev)
      rw [Fin.rev_rev] at hf
      obtain ⟨W, -, hW, hM'⟩ := hf.map _ _ (hX _)
      obtain ⟨M, hM⟩ := exists_colouredCylinder (δ := δ) _ hf.apply (rowColour_pointPerm (hX _))
      have e := hV _ ((hM' M hM _).symm.trans (h i.rev M hM))
      rw [← hu, Category.assoc, ← follows_comp_colourUpper (hs _) hW fun k =>
        fullTurns_zero _ _, ← Category.assoc, e]
    | mul β γ h₁ h₂ =>
      rw [map_mul]
      change u ≫ (rep Y _ γ).hom ≫ (rep Y _ β).hom = u
      rw [← Category.assoc, h₂, h₁]
    | inv β h₁ =>
      have e : (rep Y _ β).hom ≫ (rep Y _ β⁻¹).hom = 𝟙 _ := by
        rw [map_inv]
        exact (rep Y _ β).hom_inv_id
      conv_lhs => rw [← h₁, Category.assoc, e, Category.comp_id]

end RefinedNotions.InvariantStates
