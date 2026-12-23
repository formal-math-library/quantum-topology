import Canon.Lemmas.Supplements.PresentableMorita.Duals.Parts

/-!
# The 2-morphisms of a simplicial infinity-category

A family of simplices indexed by `Δ[m]` is a point of the spaces of chains of 2-morphisms.  So a
family indexed by `Δ[1]` gives an arrow of their homotopy category, a cell.

## Main definitions

* `Supplements.chainAt x`, `Supplements.partCell x`: the point and the cell of a family.

## Main results

* `Supplements.isComposite_cell`: a family indexed by a triangle composes its sides.
-/

universe u

open CategoryTheory Simplicial Opposite
open HigherCat AdditionalLemmas
open AdditionalLemmas.SegalCompletion (constantFamily constantFamily_mem_core)
open SimplexCategory (δ σ mkOfLe mkOfLeComp)

noncomputable section

namespace Supplements

variable {Φ : SimplicialObject SSet.{u}} {j k l m n : ℕ}

/-- The point of the spaces of chains that a family of simplices gives. -/
def chainAt (x : Δ[m] ⟶ Φ _⦋k⦌) : ((chains Φ _⦋k⦌) _⦋m⦌) _⦋0⦌ :=
  ⟨constantFamily (SSet.yonedaEquiv x) (op ⦋0⦌), constantFamily_mem_core _ _⟩

/-- The faces of the point of a family. -/
theorem map_chainAt (θ : ⦋j⦌ ⟶ ⦋k⦌) (x : Δ[m] ⟶ Φ _⦋k⦌) :
    (((chains Φ).map θ.op).app (op ⦋m⦌)).app _ (chainAt x) = chainAt (part x (𝟙 _) θ) := by
  rw [part_right]
  refine Subtype.ext (InfinityTwo.homValue_ext fun d f y => ?_)
  exact NatTrans.naturality_apply (Φ.map θ.op) _ (SSet.yonedaEquiv x)

/-- The point of a part of a family. -/
theorem chainAt_map (θ : ⦋l⦌ ⟶ ⦋m⦌) (x : Δ[m] ⟶ Φ _⦋k⦌) :
    ((chains Φ _⦋k⦌).map θ.op).app _ (chainAt x) = chainAt (part x θ (𝟙 _)) := by
  rw [part_left]
  refine Subtype.ext (InfinityTwo.homValue_ext fun d f y => ?_)
  refine ((Φ _⦋k⦌).map_comp_apply θ.op (SSet.stdSimplex.objEquiv y).op _).trans ?_
  exact congrArg _ (SSet.yonedaEquiv_naturality θ x)

/-- The cell that a family indexed by an edge gives. -/
def partCell (x : Δ[1] ⟶ Φ _⦋k⦌) : HoArrow (chains Φ _⦋k⦌) :=
  HoArrow.ofEdge (chainAt x)

/-- The source of a cell. -/
theorem src_cell (x : Δ[1] ⟶ Φ _⦋k⦌) : (partCell x).src = chainAt (part x (δ 1) (𝟙 _)) :=
  (congrArg (fun θ => ((chains Φ _⦋k⦌).map (Quiver.Hom.op θ)).app _ (chainAt x))
    (by decide : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = δ 1)).trans (chainAt_map _ x)

/-- The target of a cell. -/
theorem tgt_cell (x : Δ[1] ⟶ Φ _⦋k⦌) : (partCell x).tgt = chainAt (part x (δ 0) (𝟙 _)) :=
  (congrArg (fun θ => ((chains Φ _⦋k⦌).map (Quiver.Hom.op θ)).app _ (chainAt x))
    (by decide : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = δ 0)).trans (chainAt_map _ x)

/-- The identity cell of a simplex. -/
theorem id_chainAt (p : Δ[0] ⟶ Φ _⦋k⦌) :
    HoArrow.id (chainAt p) = partCell (part p (σ 0) (𝟙 _)) :=
  (HoArrow.id_eq_ofEdge _).trans (congrArg HoArrow.ofEdge (chainAt_map _ p))

/-- The identity of the source of a cell. -/
theorem id_src {x y : Δ[1] ⟶ Φ _⦋k⦌} (h : part y (𝟙 _) (𝟙 _) = part x (σ 0 ≫ δ 1) (𝟙 _)) :
    HoArrow.id (partCell x).src = partCell y := by
  rw [src_cell, id_chainAt, part_part, Category.comp_id, ← h, part_id]

/-- The identity of the target of a cell. -/
theorem id_tgt {x y : Δ[1] ⟶ Φ _⦋k⦌} (h : part y (𝟙 _) (𝟙 _) = part x (σ 0 ≫ δ 0) (𝟙 _)) :
    HoArrow.id (partCell x).tgt = partCell y := by
  rw [tgt_cell, id_chainAt, part_part, Category.comp_id, ← h, part_id]

/-- The faces of a cell. -/
theorem cell_map {x : Δ[1] ⟶ Φ _⦋k⦌} {θ : ⦋j⦌ ⟶ ⦋k⦌} {y : Δ[1] ⟶ Φ _⦋j⦌}
    (h : part x (𝟙 _) θ = part y (𝟙 _) (𝟙 _)) :
    (partCell x).map ((chains Φ).map θ.op) = partCell y :=
  (HoArrow.map_ofEdge _ _).trans (congrArg HoArrow.ofEdge
    ((map_chainAt θ x).trans (congrArg chainAt (h.trans (part_id y)))))

/-- **Composites of cells.** -/
theorem isComposite_cell {x y w : Δ[1] ⟶ Φ _⦋k⦌} (z : Δ[2] ⟶ Φ _⦋k⦌)
    (hx : part z (δ 2) (𝟙 _) = part x (𝟙 _) (𝟙 _)) (hy : part z (δ 0) (𝟙 _) = part y (𝟙 _) (𝟙 _))
    (hw : part z (δ 1) (𝟙 _) = part w (𝟙 _) (𝟙 _)) :
    HoArrow.IsComposite (partCell x) (partCell y) (partCell w) := by
  have h := HoArrow.isComposite_of_triangle (chainAt z)
  rwa [SimplicialObject.δ, SimplicialObject.δ, SimplicialObject.δ, chainAt_map, chainAt_map,
    chainAt_map, hx, hy, hw, part_id, part_id, part_id] at h

/-- The edges of the point of a simplex. -/
theorem edgeOf_chainAt (ω : Δ[0] ⟶ Φ _⦋n⦌) (a b : Fin (n + 1)) :
    edgeOf (chains Φ) (chainAt ω) a b = chainAt (part ω (𝟙 _) (mkOfLe a (a ⊔ b) le_sup_left)) :=
  map_chainAt _ ω

/-- A cell that starts at a triangle of a simplex. -/
theorem src_eq_triangleOf {x : Δ[1] ⟶ Φ _⦋2⦌} {ω : Δ[0] ⟶ Φ _⦋n⦌} {a b c : Fin (n + 1)}
    (h : part x (δ 1) (𝟙 _) = part ω (𝟙 _)
      (mkOfLeComp a (a ⊔ b) (a ⊔ b ⊔ c) le_sup_left le_sup_left)) :
    (partCell x).src = triangleOf (chains Φ) (chainAt ω) a b c :=
  (src_cell x).trans ((congrArg chainAt h).trans (map_chainAt _ ω).symm)

/-- A cell that ends at a triangle of a simplex. -/
theorem tgt_eq_triangleOf {x : Δ[1] ⟶ Φ _⦋2⦌} {ω : Δ[0] ⟶ Φ _⦋n⦌} {a b c : Fin (n + 1)}
    (h : part x (δ 0) (𝟙 _) = part ω (𝟙 _)
      (mkOfLeComp a (a ⊔ b) (a ⊔ b ⊔ c) le_sup_left le_sup_left)) :
    (partCell x).tgt = triangleOf (chains Φ) (chainAt ω) a b c :=
  (tgt_cell x).trans ((congrArg chainAt h).trans (map_chainAt _ ω).symm)

/-- A cell that starts at an edge of a simplex. -/
theorem src_eq_edgeOf {x : Δ[1] ⟶ Φ _⦋1⦌} {ω : Δ[0] ⟶ Φ _⦋n⦌} {a b : Fin (n + 1)}
    (h : part x (δ 1) (𝟙 _) = part ω (𝟙 _) (mkOfLe a (a ⊔ b) le_sup_left)) :
    (partCell x).src = edgeOf (chains Φ) (chainAt ω) a b :=
  (src_cell x).trans ((congrArg chainAt h).trans (edgeOf_chainAt ω a b).symm)

/-- A cell that ends at an edge of a simplex. -/
theorem tgt_eq_edgeOf {x : Δ[1] ⟶ Φ _⦋1⦌} {ω : Δ[0] ⟶ Φ _⦋n⦌} {a b : Fin (n + 1)}
    (h : part x (δ 0) (𝟙 _) = part ω (𝟙 _) (mkOfLe a (a ⊔ b) le_sup_left)) :
    (partCell x).tgt = edgeOf (chains Φ) (chainAt ω) a b :=
  (tgt_cell x).trans ((congrArg chainAt h).trans (edgeOf_chainAt ω a b).symm)

/-- A face of a cell that is an identity. -/
theorem cell_map_eq_id {x : Δ[1] ⟶ Φ _⦋k⦌} {θ : ⦋1⦌ ⟶ ⦋k⦌} {ω : Δ[0] ⟶ Φ _⦋n⦌}
    {a b : Fin (n + 1)} (h : part x (𝟙 _) θ = part ω (σ 0) (mkOfLe a (a ⊔ b) le_sup_left)) :
    (partCell x).map ((chains Φ).map θ.op) = HoArrow.id (edgeOf (chains Φ) (chainAt ω) a b) := by
  rw [edgeOf_chainAt, id_chainAt, part_part, Category.comp_id, Category.id_comp]
  exact cell_map (h.trans (part_id _).symm)

end Supplements

end
