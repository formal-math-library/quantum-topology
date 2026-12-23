/-
Edges of spaces of algebras from diagrams.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.PointEdges
import Canon.Lemmas.PrTensor.Proofs.AlgebraPoints.IdentityPart
import Canon.Lemmas.PrTensor.Proofs.AlgebraPoints.PointDiagrams
import Canon.Lemmas.PrTensor.Proofs.AlgebraPoints.UnitCells

/-!
# Edges of spaces of algebras from diagrams

A diagram over a cylinder whose 1-cells along the cylinder are equivalences over identities is the
diagram of an edge of a space of algebras.

## Main definitions and results

* `PrTensor.AlgebraPoints.exists_edge_of_diagram`: the edge, constant on the faces where the diagram
  is constant along the cylinder.
-/

universe v w w'

noncomputable section

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits Bicategory
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open InfinityCat HigherCat HigherCat.Bridge CobordismLow.DualLink Published2.DuskinNerve
open ComparisonTheorems.TCPresentation hiding IsUnitCell exists_edge_of_diagram

namespace PrTensor.AlgebraPoints

section Lift

variable {A A' X X' : SSet.{v}} {i : A ⟶ X} {i' : A' ⟶ X'}

/-- The identity includes all components. -/
theorem isComponentInclusion_id (A : SSet.{v}) : IsComponentInclusion (𝟙 A) :=
  ⟨fun _ => Function.injective_id, fun s _ _ => ⟨s, rfl⟩⟩

/-- An edge between points of a union of components lies in it. -/
theorem exists_edge_of_isComponentInclusion (hi : IsComponentInclusion i) {x y : A _⦋0⦌}
    (E : Edge (i.app _ x) (i.app _ y)) : ∃ E' : Edge x y, i.app _ E'.edge = E.edge := by
  obtain ⟨a, ha⟩ := hi.mem_range E.edge (SimplexCategory.δ 1) ⟨x, E.src_eq.symm⟩
  refine ⟨Edge.mk a (hi.injective _ ?_) (hi.injective _ ?_), ha⟩
  · exact (SSet.δ_naturality_apply i 1 a).trans ((congrArg (X.δ 1) ha).trans E.src_eq)
  · exact (SSet.δ_naturality_apply i 0 a).trans ((congrArg (X.δ 0) ha).trans E.tgt_eq)

end Lift

variable {B : Type v} [Bicategory.{w, w'} B]
  {P : Pseudofunctor B (LocallyDiscrete FinPtd.{max v w w'})}
  (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal ((rowsProj P).app l)) {n : ℕ}
  {Y : SegalGamma ⥤ NUpleSimplicialSpace.{max v w w'} (n + 1 + 1)} {ι : Y ⟶ rowsAmbient (rows B) n}
  (hι : IsAlgRowsEmbedding (rowsProj P) ι) {X : NUpleSimplicialSpace.{max v w w'} (n + 1 + 1)}
  {j : X ⟶ Y.obj (1 : ℕ)} (hj : ∀ K, IsComponentInclusion (j.app K))
  {K : Fin (n + 1 + 1) → SimplexCategory} {S : SSet.{max v w w'}} (e : S ≅ chainDomain n 1 K)

include hπ hι hj

/-- A diagram over a cylinder with trivial 1-cells is an edge between the points at its ends. -/
theorem exists_edge_of_diagram {y y' : (X.obj (op K)) _⦋0⦌}
    {Z : Diagram (MonoidalCategoryStruct.tensorObj S Δ[1]) (Chains B (chainLength K))}
    (h₀ : Z.comap ι₀ = pointDiagram (j ≫ ι.app (1 : ℕ)) e.hom y)
    (h₁ : Z.comap ι₁ = pointDiagram (j ≫ ι.app (1 : ℕ)) e.hom y')
    (hZ : ∀ x, IsUnitCell P (Z.map (prodEdge (.id x) edge₁))) :
    ∃ E : Edge y y', ∀ {K' : Fin (n + 1 + 1) → SimplexCategory} (w : K' ⟶ K)
        [IsIso ((dropFunctor (n + 1) 1).map w)], (X.map w.op).app _ y = (X.map w.op).app _ y' →
          (∃ Z' : Diagram (chainDomain n 1 K') (Chains B (chainLength K)),
            Z.comap ((chainDomainMap w ≫ e.inv) ▷ Δ[1]) = Z'.comap (fst _ _)) →
              SSet.yonedaEquiv.symm E.edge ≫ X.map w.op =
                SSet.const ((X.map w.op).app _ y) := by
  let h : chainDomain n 1 K ⊗ Δ[1] ⟶ duskinNerve (Chains B (chainLength K)) :=
    e.inv ▷ Δ[1] ≫ Diagram.homEquiv Z
  let i : Y ⟶ Y := 𝟙 Y
  have hi (K) : IsComponentInclusion ((i.app (1 : ℕ)).app K) := isComponentInclusion_id _
  have hy (y : (X.obj (op K)) _⦋0⦌) : e.inv ≫ Diagram.homEquiv
      (pointDiagram (j ≫ ι.app (1 : ℕ)) e.hom y) = partValue ι i ((j.app (op K)).app _ y) :=
    (congrArg (e.inv ≫ ·) (Equiv.apply_symm_apply _ _)).trans (e.inv_hom_id_assoc _)
  have h₀' : ι₀ ≫ h = partValue ι i ((j.app (op K)).app _ y) :=
    Eq.trans (congrArg (e.inv ≫ ·) (homEquiv_comap ι₀ Z).symm)
      ((congrArg (fun X => e.inv ≫ Diagram.homEquiv X) h₀).trans (hy y))
  have h₁' : ι₁ ≫ h = partValue ι i ((j.app (op K)).app _ y') :=
    Eq.trans (congrArg (e.inv ≫ ·) (homEquiv_comap ι₁ Z).symm)
      ((congrArg (fun X => e.inv ≫ Diagram.homEquiv X) h₁).trans (hy y'))
  have hx (x : (chainDomain n 1 K) _⦋0⦌) : h.app _ ((chainDomain n 1 K).σ 0 x,
      stdSimplex.objMk₁ 1) = cellEdge (Z.map (prodEdge (.id (e.inv.app _ x)) edge₁)) :=
    (congrArg (fun z => (Diagram.homEquiv Z).app _ (z, stdSimplex.objMk₁ 1))
      (SSet.σ_naturality_apply e.inv 0 x)).trans (homEquiv_app_cylinder Z _)
  obtain ⟨E₀, hE₀⟩ := exists_edge_of_homotopy hπ hι hi h₀' h₁'
    (fun x => ((app_eq_σ_of_eq_id ((congrArg _ (hx x)).trans
      ((rowsProj_app_cellEdge _ _ _).trans (hZ _).2))).trans
        (congrArg (fun v => NFin.σ 0 ((rowsProj P).app _ |>.app _ v))
          ((δ_cylinder h x).trans (congrArg (fun φ => φ.app _ x) h₀')))))
    fun x => by
      have := isEquivalenceEdge_of_hasInverse (hZ (e.inv.app _ x)).1
      rw [← hx x] at this
      exact this
  obtain ⟨E, hE⟩ := exists_edge_of_isComponentInclusion (hj (op K)) E₀
  refine ⟨E, fun {K'} w _ hw ⟨Z', hZ'⟩ => ?_⟩
  have := (hj (op K')).mono
  have hn (y : (X.obj (op K)) _⦋0⦌) : ((Y.obj (1 : ℕ)).map w.op).app _ ((j.app (op K)).app _ y) =
      (j.app (op K')).app _ ((X.map w.op).app _ y) :=
    (congrArg (fun f : X.obj (op K) ⟶ _ => f.app (op ⦋0⦌) y) (j.naturality w.op)).symm
  have hv : chainDomainMap w ▷ Δ[1] ≫ h = fst _ _ ≫ Diagram.homEquiv Z' := by
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ Diagram.homEquiv Z)
        (MonoidalCategory.comp_whiskerRight _ _ _).symm).trans ?_)
    exact (homEquiv_comap _ _).symm.trans ((congrArg _ hZ').trans (homEquiv_comap _ _))
  have key := hE₀ w _ ((hn y).trans ((congrArg _ hw).trans (hn y').symm)) hv
  refine (cancel_mono (j.app (op K'))).1 ((Category.assoc _ _ _).trans ?_)
  rw [j.naturality, ← Category.assoc, yonedaEquiv_symm_comp, hE, SSet.const_comp, ← hn]
  exact key

/-- A transformation between the diagrams of two points whose 1-cells are equivalences over
identities is an edge between the points, constant on the faces over which the transformation is an
identity. -/
theorem exists_edge_of_trans {y y' : (X.obj (op K)) _⦋0⦌}
    {D D' : Diagram S (Chains B (chainLength K))}
    (hD : D = pointDiagram (j ≫ ι.app (1 : ℕ)) e.hom y)
    (hD' : D' = pointDiagram (j ≫ ι.app (1 : ℕ)) e.hom y') {σ : Diagrams.mk D ⟶ Diagrams.mk D'}
    (hσ : ∀ s, IsUnitCell P (σ.app s)) :
    ∃ E : Edge y y', ∀ {K' : Fin (n + 1 + 1) → SimplexCategory} (w : K' ⟶ K)
        [IsIso ((dropFunctor (n + 1) 1).map w)], (X.map w.op).app _ y = (X.map w.op).app _ y' →
          (∃ h, Diagrams.restrictMap (chainDomainMap w ≫ e.inv) σ = eqToHom h) →
            SSet.yonedaEquiv.symm E.edge ≫ X.map w.op = SSet.const ((X.map w.op).app _ y) := by
  obtain ⟨Z, hZ, hZ'⟩ := exists_curry_eq_of_identity σ
  have h (i : Fin 2) := congrArg (fun W => (W.obj (stdSimplex.obj₀Equiv.symm i)).as) hZ
  obtain ⟨E, hE⟩ := exists_edge_of_diagram hπ hι hj e (Z := Z) (y := y) (y' := y')
    (((comap_ι₀_eq Z).trans (h 0)).trans hD) (((comap_ι₁_eq Z).trans (h 1)).trans hD')
    fun s => by
      have key {W : Diagram Δ[1] (Diagrams S (Chains B (chainLength K)))}
          (hW : W = arrowDiagram σ) : IsUnitCell P ((W.map edge₁).app s) := by
        subst hW
        exact hσ s
      exact key hZ
  exact ⟨E, fun w _ hw h => hE w hw ⟨_, hZ' _ h⟩⟩

end PrTensor.AlgebraPoints
