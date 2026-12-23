import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Rows.FibreSquares
import Canon.Lemmas.FusionFieldTheory.FixedPoints.EdgeLift
import Canon.Lemmas.RefinedNotions.TCPresentation.Proofs.CompleteSegal

/-!
# The rows of a bicategory are complete

For every simplicial set `K` the cores of the maps from `K` to the rows of a bicategory form a
complete Segal space: an arrow, a diagram of 2-cells, is invertible if and only if all these 2-cells
are isomorphisms, and then it is equivalent to a diagram of identities.

## Main results

* `RefinedNotions.isCompleteSegalSpace_chainNerve`
-/

open CategoryTheory Simplicial SSet Opposite MonoidalCategory HomotopicalAlgebra HigherCat
open SSet.modelCategoryQuillen Published2.DuskinNerve HigherCat.Bridge
open ComparisonTheorems.TCPresentation
open InfinityCat (homVertexEquiv homVertexEquiv_symm_ihom_map)

universe w v u

namespace RefinedNotions

/-- The points of the image of a Kan fibration form a union of path components. -/
theorem mem_range_of_π₀_mk_eq {E D : SSet.{u}} [D.KanComplex] (p : E ⟶ D) [Fibration p]
    {x y : D _⦋0⦌} (h : SSet.π₀.mk x = SSet.π₀.mk y) (hx : x ∈ Set.range (p.app (op ⦋0⦌))) :
    y ∈ Set.range (p.app (op ⦋0⦌)) := by
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ h
  obtain ⟨x, rfl⟩ := hx
  obtain ⟨a, -, ha⟩ := FusionFieldTheory.exists_edge_lift p e.edge x e.src_eq.symm
  exact ⟨E.δ 0 a, by rw [SSet.δ_naturality_apply, ha, e.tgt_eq]⟩

section

variable {C : Type u} [Category.{v} C]

/-- If the composites of three composable arrows in pairs are isomorphisms, so is the first. -/
theorem isIso_of_isIso_comp {x y z t : C} (f : x ⟶ y) (g : y ⟶ z) (h : z ⟶ t)
    (hfg : IsIso (f ≫ g)) (hgh : IsIso (g ≫ h)) : IsIso f := by
  have : IsSplitMono g := .mk' ⟨h ≫ inv (g ≫ h), by rw [← Category.assoc, IsIso.hom_inv_id]⟩
  have : IsSplitEpi g := .mk' ⟨inv (f ≫ g) ≫ f, by rw [Category.assoc, IsIso.inv_hom_id]⟩
  have : IsIso g := isIso_of_epi_of_isSplitMono _
  exact IsIso.of_isIso_comp_right f g

/-- The part of a chain between two of its places consists of isomorphisms if and only if the arrow
between these is one. -/
theorem isInvertibleChain_mkOfLe_iff {l : ℕ} (F : Fin (l + 1) ⥤ C) {i j : Fin (l + 1)} (h : i ≤ j) :
    IsInvertibleChain (q := 1)
      ((SimplexCategory.mkOfLe i j h).toOrderHom.monotone.functor ⋙ F) ↔
        IsIso (F.map (homOfLE h)) := by
  refine ⟨fun H => H (homOfLE (Fin.zero_le (1 : Fin 2))), fun H a b f => ?_⟩
  match a, b with
  | 0, 0 => exact inferInstanceAs (IsIso (F.map (𝟙 i)))
  | 1, 1 => exact inferInstanceAs (IsIso (F.map (𝟙 j)))
  | 0, 1 => exact H
  | 1, 0 => exact absurd (leOfHom f) (by decide)

end

variable {B : Type u} [Bicategory.{w, v} B] {K : SSet.{max u v w}}

/-- A diagram in a row is one of chains of invertible 2-cells if all its edges are. -/
theorem mem_range_coreMap_invertibleRow_iff {q : ℕ}
    {x : (InfinityCat.core ((ihom K).obj ((chainNerve B).obj (op ⦋q⦌))) : SSet.{max u v w}) _⦋0⦌} :
    x ∈ Set.range ((InfinityCat.coreMap ((ihom K).map (invertibleRow B q).ι)).app (op ⦋0⦌)) ↔
      ∀ e, ((homVertexEquiv K _).symm x.1).app _ e ∈ invertibleEdges B q := by
  constructor
  · rintro ⟨y, rfl⟩ e
    have h := congrArg (fun φ => φ.app _ e)
      (homVertexEquiv_symm_ihom_map (invertibleRow B q).ι y.1)
    exact edge_mem_invertibleRow_iff.1 (h.symm ▸ (((homVertexEquiv K _).symm y.1).app _ e).2)
  · intro h
    let y := Subcomplex.lift ((homVertexEquiv K _).symm x.1)
      (InfinityCat.range_le_edgeSubcomplex _ _ h)
    refine ⟨⟨homVertexEquiv K _ y, HigherCat.vertex_mem_core _ _⟩, Subtype.ext
      ((homVertexEquiv K _).symm.injective ?_)⟩
    exact (homVertexEquiv_symm_ihom_map (invertibleRow B q).ι _).trans
      ((congrArg (· ≫ _) ((homVertexEquiv K _).symm_apply_apply y)).trans (Subcomplex.lift_ι _ _))

/-- The edges of the restriction of a diagram in a row. -/
theorem homVertexEquiv_symm_coreMap_mem_iff {p q : ℕ} (g : ⦋p⦌ ⟶ ⦋q⦌)
    (x : (InfinityCat.core ((ihom K).obj ((chainNerve B).obj (op ⦋q⦌))) : SSet.{max u v w}) _⦋0⦌)
    {e : K _⦋1⦌} {a b : Chains B ⦋q⦌} {F : a ⟶ b}
    (hF : cellEdge F = ((homVertexEquiv K ((chainNerve B).obj (op ⦋q⦌))).symm x.1).app _ e) :
    ((homVertexEquiv K _).symm ((InfinityCat.coreMap ((ihom K).map
      ((chainNerve B).map g.op))).app (op ⦋0⦌) x).1).app _ e ∈ invertibleEdges B p ↔
        IsInvertibleChain (q := p) (g.toOrderHom.monotone.functor ⋙ F) := by
  have h := congrArg (fun φ => φ.app _ e)
    (homVertexEquiv_symm_ihom_map ((chainNerve B).map g.op) x.1)
  refine (Iff.of_eq (congrArg (· ∈ invertibleEdges B p) (h.trans ?_))).trans
    cellEdge_mem_invertibleEdges
  exact (congrArg (((chainNerve B).map g.op).app _) hF.symm).trans (chainNerve_map_cellEdge g F)

variable (B K)

/-- **The rows of a bicategory form complete Segal spaces.** -/
theorem isCompleteSegalSpace_chainNerve : IsCompleteSegalSpace (chainNerve B ⋙ coreMaps K) := by
  let X : SimplicialObject SSet.{max u v w} := chainNerve B ⋙ coreMaps K
  have kX (l : SimplexCategoryᵒᵖ) : SSet.KanComplex (X.obj l) :=
    InfinityCat.kanComplex_core ((ihom K).obj ((chainNerve B).obj l))
  have hS : IsSegalSpace X :=
    ⟨fun _ => kX _, fun p q => isHomotopyPullback_coreMap_chainNerve B p q K⟩
  have hσ : X.σ (n := 0) 0 = InfinityCat.coreMap ((ihom K).map
      ((chainNerve B).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op)) :=
    congrArg (fun f => X.map (Quiver.Hom.op f)) (SimplexCategory.isTerminalZero.hom_ext _ _)
  refine isCompleteSegalSpace_of_diag hS ?_ fun e he => ?_
  · rw [hσ]
    exact isHomotopyPullback_diag_coreMap_const B 1 K
  let j := InfinityCat.coreMap ((ihom K).map (invertibleRow B 1).ι)
  have : Fibration j := fibration_coreMap_invertibleRow B 1 K
  have : SSet.KanComplex (InfinityCat.core ((ihom K).obj (duskinNerve (Chains B ⦋1⦌))) :
    SSet.{max u v w}) := kX (op ⦋1⦌)
  -- identity arrows consist of invertible 2-cells
  have hj (x : (X _⦋0⦌) _⦋0⦌) : (X.σ 0).app (op ⦋0⦌) x ∈ Set.range (j.app (op ⦋0⦌)) := by
    rw [hσ]
    refine mem_range_coreMap_invertibleRow_iff.2 fun ε => ?_
    obtain ⟨a, b, F, hF⟩ : ∃ (a b : Chains B ⦋0⦌) (F : a ⟶ b), cellEdge F =
        ((homVertexEquiv K ((chainNerve B).obj (op ⦋0⦌))).symm x.1).app _ ε :=
      ⟨_, _, _, cellEdge_map _⟩
    exact (homVertexEquiv_symm_coreMap_mem_iff _ x hF).2 fun _ _ _ =>
      inferInstanceAs (IsIso (CategoryTheory.Functor.map (C := Fin 1) F (𝟙 0)))
  -- and so do all invertible arrows
  obtain ⟨t, h₁, h₂, h₃⟩ := exists_tetrahedron_of_isInvertible X hS e he
  have h₂ := mem_range_coreMap_invertibleRow_iff.1 (mem_range_of_π₀_mk_eq j h₂.symm (hj _))
  have h₃ := mem_range_coreMap_invertibleRow_iff.1 (mem_range_of_π₀_mk_eq j h₃.symm (hj _))
  obtain ⟨e', rfl⟩ := mem_range_of_π₀_mk_eq j h₁ (mem_range_coreMap_invertibleRow_iff.2 fun ε => by
    obtain ⟨a, b, F, hF⟩ : ∃ (a b : Chains B ⦋3⦌) (F : a ⟶ b), cellEdge F =
        ((homVertexEquiv K ((chainNerve B).obj (op ⦋3⦌))).symm t.1).app _ ε :=
      ⟨_, _, _, cellEdge_map _⟩
    have f₂ := (isInvertibleChain_mkOfLe_iff F _).1
      ((homVertexEquiv_symm_coreMap_mem_iff _ t hF).1 (h₂ ε))
    have f₃ := (isInvertibleChain_mkOfLe_iff F _).1
      ((homVertexEquiv_symm_coreMap_mem_iff _ t hF).1 (h₃ ε))
    refine (homVertexEquiv_symm_coreMap_mem_iff _ t hF).2 ((isInvertibleChain_mkOfLe_iff F _).2
      (isIso_of_isIso_comp _ (F.map (homOfLE (show (1 : Fin 4) ≤ 2 by decide)))
        (F.map (homOfLE (show (2 : Fin 4) ≤ 3 by decide))) ?_ ?_))
    · rwa [← F.map_comp]
    · rwa [← F.map_comp])
  -- these are connected with the identity of their source
  have hr : HigherCat.IsWeakEquivalence (j ≫ X.map (start 1).op) := by
    refine (congrArg HigherCat.IsWeakEquivalence ((congrArg InfinityCat.coreMap
      ((ihom K).map_comp _ _)).trans (InfinityCat.coreMap_comp _ _))).mp ?_
    exact isWeakEquivalence_of_rlp_monomorphisms
      (InfinityCat.rlp_coreMap _ (Canon.rlp_monomorphisms_ihom_map (rlp_start B 1) K))
  have hs : X.σ (n := 0) 0 ≫ X.map (start 1).op = 𝟙 _ :=
    (X.map_comp _ _).symm.trans ((congrArg (fun f => X.map (Quiver.Hom.op f))
      (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _))).trans (X.map_id _))
  obtain ⟨y, hy⟩ := hj ((X.map (start 1).op).app _ (j.app _ e'))
  have h : SSet.π₀.mk y = SSet.π₀.mk e' := hr.bijective_mapπ₀.1 (congrArg SSet.π₀.mk
    ((congrArg ((X.map (start 1).op).app _) hy).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hs (op ⦋0⦌)) _)))
  exact ⟨SSet.π₀.mk ((X.map (start 1).op).app _ (j.app _ e')), (congrArg SSet.π₀.mk hy.symm).trans
    (congrArg (SSet.mapπ₀ j) h)⟩

end RefinedNotions
