/-
The diagrams of edges in the space of algebras.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.DiagramEdges

/-!
# Diagrams of edges

An edge between two points of the space of algebras is a diagram over a cylinder between the
diagrams of the values of these points, whose 1-cells along the cylinder are equivalences over
identities.

## Main results

* `Supplements.exists_diagram_of_edge`: the diagram of an edge.
* `Supplements.exists_trans_of_edge`: the transformation of an edge.
-/

universe w u

noncomputable section

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Bicategory
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open InfinityCat HigherCat HigherCat.Bridge Published2.DuskinNerve
open ComparisonTheorems.TCPresentation

namespace Supplements

variable {k : Type w} [Field k] {Y T : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
  {ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1} (hι : IsAlgRowsEmbedding (rexProj k) ι) {i : T ⟶ Y}
  {K : Fin (1 + 1 + 1) → SimplexCategory}

/-- The start of an edge as a family over the interval. -/
theorem yonedaEquiv_symm_app_zero {X : SSet.{u}} {x y : X _⦋0⦌} (e : Edge x y) :
    (SSet.yonedaEquiv.symm e.edge).app _ (stdSimplex.obj₀Equiv.symm 0) = x :=
  (congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ => X.map f.op e.edge) SimplexCategory.δ_one_eq_const.symm).trans
    e.src_eq

/-- The end of an edge as a family over the interval. -/
theorem yonedaEquiv_symm_app_one {X : SSet.{u}} {x y : X _⦋0⦌} (e : Edge x y) :
    (SSet.yonedaEquiv.symm e.edge).app _ (stdSimplex.obj₀Equiv.symm 1) = y :=
  (congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ => X.map f.op e.edge) SimplexCategory.δ_zero_eq_const.symm).trans
    e.tgt_eq

/-- An edge that is degenerate is an identity. -/
theorem eq_mk₁_id_of_eq_σ {D : Type u} [Category.{0} D] {x y : D} {f : x ⟶ y}
    {v : (nerve D) _⦋0⦌} (h : ComposableArrows.mk₁ f = (nerve D).σ 0 v) :
    ComposableArrows.mk₁ f = ComposableArrows.mk₁ (𝟙 x) := by
  obtain ⟨z, rfl⟩ := ComposableArrows.mk₀_surjective v
  rw [nerve.σ₀_mk₀_eq] at h
  obtain rfl : x = z := congrArg (fun F => ComposableArrows.obj' F 0) h
  exact h

/-- The values of a family over a cylinder that lies over a constant one. -/
theorem app_eq_σ_of_comp_eq_fst {C V : SSet.{u}} {D : Type u} [Category.{0} D] {p : V ⟶ nerve D}
    {F : C ⊗ Δ[1] ⟶ V} {b : C ⟶ nerve D} (h : F ≫ p = fst _ _ ≫ b) {x : C _⦋0⦌}
    {t : (Δ[1] : SSet.{u}) _⦋1⦌} {v : V _⦋1⦌} (hv : F.app _ (C.σ 0 x, t) = v) :
    p.app _ v = (nerve D).σ 0 (b.app _ x) :=
  (congrArg (p.app _) hv).symm.trans ((congrArg (fun φ => φ.app (op ⦋1⦌) (C.σ 0 x, t)) h).trans
    (SSet.σ_naturality_apply b 0 x))

include hι

/-- An edge between points of the space of algebras is a diagram over a cylinder whose 1-cells along
the cylinder are equivalences over identities. -/
theorem exists_diagram_of_edge {y y' : ((T.obj (1 : ℕ)).obj (op K)) _⦋0⦌} (e : Edge y y') :
    ∃ Z : Diagram (MonoidalCategoryStruct.tensorObj (cellShape K) Δ[1])
        (Chains (RexOp.{w} k) (K 2)),
      Z.comap ι₀ = partDiagram ι i y ∧ Z.comap ι₁ = partDiagram ι i y' ∧
        ∀ x, IsUnitCell (Z.map (prodEdge (.id x) edge₁)) := by
  have hπ := RexOp.isSymmetricMonoidal_rowsProj k
  let G : Δ[1] ⟶ (Y.obj (1 : ℕ)).obj (op K) :=
    SSet.yonedaEquiv.symm e.edge ≫ (i.app (1 : ℕ)).app (op K)
  let h : cellShape K ⊗ Δ[1] ⟶ duskinNerve (Chains (RexOp.{w} k) (K 2)) :=
    (cellIncl.{w + 2} K).hom ▷ Δ[1] ≫ levelValue (G ≫ (ι.app (1 : ℕ)).app (op K))
  have hends (t : (Δ[1] : SSet.{w + 2}) _⦋0⦌) (y : ((T.obj (1 : ℕ)).obj (op K)) _⦋0⦌)
      (hy : (SSet.yonedaEquiv.symm e.edge).app _ t = y) :
      lift (𝟙 _) (SSet.const t) ≫ h = (cellIncl K).hom ≫ partValue ι i (K := K) y := by
    have h' : lift (𝟙 _) (SSet.const t) ≫ (cellIncl.{w + 2} K).hom ▷ Δ[1] =
        (cellIncl K).hom ≫ lift (𝟙 _) (SSet.const t) :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h').trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))
    refine (lift_const_comp_levelValue _ t).trans ?_
    rw [← hy]
    rfl
  refine ⟨Diagram.homEquiv.symm h, ?_, ?_, fun x => ?_⟩
  · exact (homEquiv_symm_comp ι₀ h).symm.trans
      (congrArg Diagram.homEquiv.symm (hends _ y (yonedaEquiv_symm_app_zero e)))
  · exact (homEquiv_symm_comp ι₁ h).symm.trans
      (congrArg Diagram.homEquiv.symm (hends _ y' (yonedaEquiv_symm_app_one e)))
  · have hx := homEquiv_app_cylinder (Diagram.homEquiv.symm h) x
    rw [Equiv.apply_symm_apply] at hx
    have hx' : h.app _ ((cellShape K).σ 0 x, stdSimplex.objMk₁ 1) =
        (levelValue (G ≫ (ι.app (1 : ℕ)).app (op K))).app _ ((chainDomain 1 1 K).σ 0
          ((cellIncl K).hom.app _ x), stdSimplex.objMk₁ 1) :=
      congrArg (fun z => (levelValue (G ≫ (ι.app (1 : ℕ)).app (op K))).app _
        (z, stdSimplex.objMk₁ 1)) (SSet.σ_naturality_apply (cellIncl K).hom 0 x)
    constructor
    · have := isEquivalenceEdge_levelValue hπ hι G ((cellIncl K).hom.app _ x) (stdSimplex.objMk₁ 1)
      rw [← hx', hx] at this
      exact this
    · have h₁ := rowsProj_app_cellEdge (RexOp.proj k) (op ((dropFunctor (1 + 1) 1).obj K))
        ((Diagram.homEquiv.symm h).map (prodEdge (.id x) edge₁))
      have h₂ := levelValue_comp_proj hπ hι G
      have h₃ := app_eq_σ_of_comp_eq_fst (t := stdSimplex.objMk₁ 1)
        (x := (cellIncl K).hom.app _ x) h₂ (hx'.symm.trans hx)
      exact eq_mk₁_id_of_eq_σ (h₁.symm.trans h₃)

/-- An edge between points of the space of algebras is a transformation between the diagrams of
their values by equivalences over identities. -/
theorem exists_trans_of_edge {y y' : ((T.obj (1 : ℕ)).obj (op K)) _⦋0⦌} (e : Edge y y') :
    ∃ σ : Diagrams.mk (partDiagram ι i y) ⟶ Diagrams.mk (partDiagram ι i y'),
      ∀ s, IsUnitCell (σ.app s) := by
  obtain ⟨Z, h₀, h₁, hZ⟩ := exists_diagram_of_edge hι e (i := i)
  obtain ⟨σ, hσ⟩ := exists_arrowDiagram_eq (W := curry Z) (x := ⟨partDiagram ι i y⟩)
    (y := ⟨partDiagram ι i y'⟩) (congrArg Diagrams.mk ((comap_ι₀_eq Z).symm.trans h₀))
    (congrArg Diagrams.mk ((comap_ι₁_eq Z).symm.trans h₁))
  refine ⟨σ, fun s => ?_⟩
  have key {W : Diagram Δ[1] (Diagrams (cellShape.{w + 2} K) (Chains (RexOp.{w} k) (K 2)))}
      (hW : W = arrowDiagram σ) (h : IsUnitCell ((W.map edge₁).app s)) : IsUnitCell (σ.app s) := by
    subst hW
    exact h
  exact key hσ (hZ s)

end Supplements
