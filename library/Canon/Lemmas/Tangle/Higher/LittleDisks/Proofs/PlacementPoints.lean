import Canon.Lemmas.HigherCat.ContractibleDiagonal
import Canon.Lemmas.Tangle.Higher.LittleDisks.Proofs.Centres

/-!
# Placements of little disks and points with distinct colours

The centres of the disks of a placement, coloured by the numbers of the disks, are a configuration
of points with distinct colours.  At every multi-index this is a weak equivalence: walls and radii
are contractible choices.

## Main definitions

* `HigherTangle.placementPoints o`: the placements as configurations of coloured points.

## Main results

* `HigherTangle.isWeakEquivalence_placementPoints_app`.
-/

open CategoryTheory Opposite Simplicial InfinityCat HigherBord HigherCat MonoidalCategory
open AdditionalLemmas.PBordSegal (mk_eq_mk_of_smooth)
open TangleGeneral.DimensionZero

noncomputable section

namespace HigherTangle

variable {m l p : ℕ}

/-- The coloured centres of a placement. -/
theorem mem_restrict_toColoured_centres {K : Fin m → SimplexCategory} {w : DiskPlacement m l p K}
    {b : C(Canon.TopologicalSimplex l, Fin p) × (Curve m l × DeltaN.Cell K)} :
    b ∈ w.centres.toColoured.restrict.points ↔ ∃ i x, w.part i = some x ∧
      (.const _ i, ExtCurve.restrict ⟨fun s => ((x.2.disk s).centre).ofLp, x.2.2.2⟩, x.1) = b := by
  rw [ColouredSpread.mem_restrict]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨i, h, e⟩ := NumberedSpread.mem_toColoured.1 ha
    obtain ⟨x, hx, hxa⟩ := Option.map_eq_some_iff.1 h
    refine ⟨i, x, hx, ?_⟩
    rw [e, ← hxa]
    rfl
  · rintro ⟨i, x, hx, rfl⟩
    exact ⟨_, NumberedSpread.mk_mem_toColoured.2 (DiskPlacement.part_centres hx), rfl⟩

/-- The centres of the disks of placements, coloured by the numbers of the disks. -/
def placementPoints (o : (DiskOperators m)ᵒᵖ) :
    (placements m).obj o ⟶ (rainbow (Fin o.unop.2) m).toDiagram where
  app K :=
    { app := fun L => TypeCat.ofHom fun x =>
        ⟨x.2.centres.toColoured.restrict, x.2.centres.isRainbow_toColoured⟩
      naturality := fun L L' f => by
        ext x : 3
        refine Subtype.ext ?_
        refine (congrArg (fun σ => (NumberedSpread.toColoured σ).restrict)
          (x.2.centres_spatial f.unop.toOrderHom)).trans ?_
        exact (congrArg ColouredSpread.restrict
          (NumberedSpread.toColoured_spatial f.unop.toOrderHom x.2.centres)).trans
            (ColouredSpread.restrict_spatial f.unop.toOrderHom x.2.centres.toColoured) }
  naturality K K' g := by
    ext L x : 4
    refine Subtype.ext (Coloured.ext (Finset.ext fun b => ?_))
    refine mem_restrict_toColoured_centres.trans (Iff.trans ?_ Coloured.mem_reindex.symm)
    constructor
    · rintro ⟨i, y, hy, rfl⟩
      obtain ⟨z, hz, hzy⟩ := Option.bind_eq_some_iff.1 hy
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hzy
      exact ⟨z.1, mem_restrict_toColoured_centres.2 ⟨i, z, hz, rfl⟩, hc⟩
    · rintro ⟨c, hc, he⟩
      obtain ⟨i, z, hz, e⟩ := mem_restrict_toColoured_centres.1 hc
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      obtain ⟨e2, rfl⟩ := Prod.ext_iff.1 e2
      exact ⟨i, (b.2.2, z.2), Option.bind_eq_some_iff.2 ⟨z, hz, Option.map_eq_some_iff.2
        ⟨b.2.2, he, rfl⟩⟩, Prod.ext e1 (Prod.ext e2 rfl)⟩

section Equivalence

variable (o : (DiskOperators m)ᵒᵖ) (K : (Fin m → SimplexCategory)ᵒᵖ)

/-- The centres of the disks of placements. -/
def placementCentres : ((placements m).obj o).obj K ⟶ numberedSpread o.unop.2 K.unop where
  app L := TypeCat.ofHom fun x => x.2.centres
  naturality L L' f := by
    ext x : 3
    exact x.2.centres_spatial f.unop.toOrderHom

/-- The disks of contracted points, over the first vertex. -/
def centresPlacement : numberedSpread o.unop.2 K.unop ⟶ ((placements m).obj o).obj K where
  app L := TypeCat.ofHom fun σ => (SimplexCategory.const L.unop o.unop.1 0, σ.toPlacement)
  naturality L L' f := by
    ext σ : 3
    exact Prod.ext rfl (NumberedSpread.spatial_toPlacement f.unop.toOrderHom σ).symm

/-- The placements over the first vertex. -/
def overFirst : ((placements m).obj o).obj K ⟶ ((placements m).obj o).obj K where
  app L := TypeCat.ofHom fun x => (SimplexCategory.const L.unop o.unop.1 0, x.2)

/-- The contraction of the parameter of placements onto the first vertex. -/
theorem mk_overFirst : HomotopyClass.mk (overFirst o K) = HomotopyClass.mk (𝟙 _) := by
  refine HomotopyClass.mk_eq_of_homotopy (homotopyOfEnds
    { app := fun L => TypeCat.ofHom fun x => (SimplexCategory.Hom.mk
        ⟨fun k => if SSet.stdSimplex.asOrderHom x.2 k = 0 then 0 else x.1.1.toOrderHom k,
          fun a b hab => by
            have h₂ := (SSet.stdSimplex.asOrderHom x.2).monotone hab
            have h₁ := x.1.1.toOrderHom.monotone hab
            dsimp only
            split_ifs with ha hb hb
            · exact le_rfl
            · exact bot_le
            · exact absurd (le_antisymm (h₂.trans_eq hb) (Fin.zero_le _)) ha
            · exact h₁⟩, x.1.2)
      naturality := fun _ _ _ => rfl } ?_ ?_)
  · ext L x : 4
    refine Prod.ext ?_ rfl
    ext k : 3
    rfl
  · ext L x : 4
    refine Prod.ext ?_ rfl
    ext k : 3
    rfl

/-- The centres of the disks determine a placement up to contractible choices. -/
theorem isWeakEquivalence_placementCentres : IsWeakEquivalence (placementCentres o K) := by
  refine isWeakEquivalence_of_homotopyInverse _ (centresPlacement o K) ?_ ?_
  · let S : ((placements m).obj o).obj K ⟶ ((placements m).obj o).obj K :=
      { app := fun L => TypeCat.ofHom fun x => (x.1, x.2.centres.toPlacement)
        naturality := fun L L' f => by
          ext x : 3
          refine Prod.ext rfl ?_
          exact (congrArg NumberedSpread.toPlacement
            (x.2.centres_spatial f.unop.toOrderHom)).trans
              (NumberedSpread.spatial_toPlacement f.unop.toOrderHom x.2.centres).symm }
    have h : HomotopyClass.mk S = HomotopyClass.mk (𝟙 _) :=
      (mk_eq_mk_of_smooth (A := ((placements m).obj o).obj K) (B := ((placements m).obj o).obj K)
        (fun {L} x τ hτ => (x.1, x.2.shrink hτ))
        (fun θ x τ hτ => Prod.ext rfl (x.2.spatial_shrink hτ θ.unop.toOrderHom))
        (fun x => Prod.ext rfl x.2.shrink_zero) fun {L} x => Prod.ext rfl x.2.shrink_one).symm
    exact (congrArg (HomotopyClass.precomp S _) (mk_overFirst o K)).trans
      ((congrArg HomotopyClass.mk (Category.comp_id S)).trans h)
  · refine (mk_eq_mk_of_smooth (A := numberedSpread o.unop.2 K.unop)
      (B := numberedSpread o.unop.2 K.unop) (fun {L} σ τ hτ => NumberedSpread.contract hτ σ)
      (fun θ σ τ hτ => ?_) (fun σ => ?_) fun {L} σ => ?_).symm
    · exact NumberedSpread.spatial_contract hτ θ.unop.toOrderHom σ
    · exact NumberedSpread.contract_zero σ
    · exact (DiskPlacement.centres_toPlacement σ).symm

/-- **Placements of little disks are configurations of points with distinct colours**: at every
multi-index walls and radii are contractible choices. -/
theorem isWeakEquivalence_placementPoints_app : IsWeakEquivalence ((placementPoints o).app K) :=
  (isWeakEquivalence_placementCentres o K).comp
    (isWeakEquivalence_numberedRestrict o.unop.2 K.unop)

end Equivalence

end HigherTangle
