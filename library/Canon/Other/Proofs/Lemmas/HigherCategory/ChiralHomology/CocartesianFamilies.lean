import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.GeneratedFamilies
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.LevelInvariance

/-!
# Families of composite algebras with all edges equivalences

The families all whose edges at a point of the parameters are equivalences form a union of
components of the spaces of composite algebras, stable under transport. The generated families
are among them.

## Main definitions

* `Canon.IsCocartesianObject`

## Main results

* `Canon.isCocartesianObject_iff_of_π₀_eq`
* `Canon.IsCocartesianObject.map`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

namespace Canon

open MultiSimplex

variable {n : ℕ} {J : Type} [SmallCategory J] {F : J ⥤ (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {j : J}
  {v : MultiSimplex (n + 1)}

/-- A point of a space of composite algebras is cocartesian when at every vertex of the last
index all its edges are equivalences. -/
def IsCocartesianObject (x : ((moritaSpace F).obj (j, op v)).obj (op ⦋0⦌)) : Prop :=
  ∀ i, (x.1.atVertex i 0).PreservesCocartesian ⊤

/-- The ends of an edge are cocartesian together. -/
theorem isCocartesianObject_δ_iff (hF : ∀ c, SSet.Quasicategory ((F.obj j).obj c))
    (e : ((moritaSpace F).obj (j, op v)).obj (op ⦋1⦌)) :
    IsCocartesianObject (((moritaSpace F).obj (j, op v)).map (SimplexCategory.δ (1 : Fin 2)).op e) ↔
      IsCocartesianObject
        (((moritaSpace F).obj (j, op v)).map (SimplexCategory.δ (0 : Fin 2)).op e) := by
  let k := (firstIndices n).obj v
  let b := v (Fin.last n)
  let t : NerveSection (fst _ (Δ[1] : SSet.{0}) ≫
      fst (nerve (Over k)ᵒᵖ) (SSet.stdSimplex.obj b) ≫ nerveMap (Over.forget k).op) (F.obj j) :=
    e.1.pullback (toMoritaDomain v ⦋1⦌)
  have ht : ∀ a : ((nerve (Over k)ᵒᵖ ⊗ SSet.stdSimplex.obj b) ⊗ (Δ[1] : SSet.{0})) _⦋1⦌,
      (∃ x, a.1 = (nerve (Over k)ᵒᵖ ⊗ SSet.stdSimplex.obj b).map
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.app a)) := fun a ⟨x, hx⟩ ↦
    e.2.2.1 _ ⟨x.1, congrArg Prod.fst hx⟩ ⟨x.2, congrArg Prod.snd hx⟩
  have hR : ∀ s : NerveSection (nerveMap (Over.forget k).op) (SSet.pathDiagram (𝟙 (F.obj j))),
      (s.push (SSet.pathDiagramStart (𝟙 (F.obj j)))).PreservesCocartesian ⊤ ↔
        (s.push (SSet.pathDiagramEnd (𝟙 (F.obj j)))).PreservesCocartesian ⊤ :=
    NerveSection.iff_of_pathDiagram hF (fun s ↦ s.PreservesCocartesian ⊤)
      fun s hα ↦ NerveSection.isAlgebra_push_iff s hα _
  have key : ∀ (r : Fin 2),
      NerveSection.AtVertices (fun s ↦ s.PreservesCocartesian ⊤) b
          (t.atParam (SSet.stdSimplex.obj₀Equiv.symm r))
          (p := nerveMap (Over.forget k).op) ↔
        ∀ i, (e.1.atVertex i r).PreservesCocartesian ⊤ := fun r ↦ by
    refine ⟨fun h i ↦ h (SSet.stdSimplex.obj₀Equiv.symm i), fun h a ↦ ?_⟩
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective a
    exact h i
  have face : ∀ (d : Fin 2),
      IsCocartesianObject (((moritaSpace F).obj (j, op v)).map (SimplexCategory.δ d).op e) ↔
        ∀ i, (e.1.atVertex i ((SimplexCategory.δ d).toOrderHom 0)).PreservesCocartesian ⊤ :=
      fun d ↦ by
    refine forall_congr' fun i ↦ iff_of_eq
      (congrArg (fun s ↦ NerveSection.PreservesCocartesian s ⊤) ?_)
    refine (IsMoritaFamily.atVertex_transport e.1 (F.map (𝟙 j)) (𝟙 v) (SimplexCategory.δ d) i
      0).trans ?_
    rw [F.map_id, NerveSection.transport_id]
  rw [face 1, face 0, ← key, ← key]
  exact ⟨NerveSection.atVertices_invariant hR t ht _ _,
    NerveSection.atVertices_invariant hR t ht _ _⟩

/-- Points in one component are cocartesian together. -/
theorem isCocartesianObject_iff_of_π₀_eq (hF : ∀ c, SSet.Quasicategory ((F.obj j).obj c))
    {x y : ((moritaSpace F).obj (j, op v)).obj (op ⦋0⦌)}
    (h : SSet.π₀.mk (X := (moritaSpace F).obj (j, op v)) x = SSet.π₀.mk y) :
    IsCocartesianObject x ↔ IsCocartesianObject y := by
  let r : SSet.π₀ ((moritaSpace F).obj (j, op v)) → Prop :=
    SSet.π₀.lift IsCocartesianObject fun a b e ↦ by
      exact propext (((iff_of_eq (congrArg IsCocartesianObject e.src_eq)).symm.trans
        (isCocartesianObject_δ_iff hF e.edge)).trans
          (iff_of_eq (congrArg IsCocartesianObject e.tgt_eq)))
  exact iff_of_eq (congrArg r h)

/-- Cocartesian points are carried to cocartesian points. -/
theorem IsCocartesianObject.map {j' : J} {v' : MultiSimplex (n + 1)}
    {x : ((moritaSpace F).obj (j, op v)).obj (op ⦋0⦌)} (hx : IsCocartesianObject x)
    (f : j ⟶ j') (g : v' ⟶ v) :
    IsCocartesianObject (((moritaSpace F).map
      ((f, g.op) : ((j, op v) : J × _) ⟶ (j', op v'))).app (op ⦋0⦌) x) := fun i a _ _ ↦
  SSet.isEquivalenceEdge_mk'_app (hx ((g (Fin.last n)).toOrderHom i)
    (a ⋙ (Over.map ((firstIndices n).map g)).op)
    (isStronglyCocartesian_forget_op _ _) trivial) ((F.map f).app _)

namespace SymmetricMonoidalQuasicategory

variable {S : SymmetricMonoidalQuasicategory.{u}} {m : SegalGamma}

/-- Generated families are cocartesian. -/
theorem isCocartesianObject_generatedFamily
    (x : ((S.deloopedClassifying n).obj (m, op v)).obj (op ⦋0⦌)) :
    IsCocartesianObject (generatedFamily x) := fun i ↦ by
  show ((NerveSection.spread (F := (S.gridDiagram n).obj m) (𝟙 _) (deloopedValue x) :
    NerveSection (moritaProjection v ⦋0⦌) _).atVertex i 0).PreservesCocartesian ⊤
  rw [NerveSection.atVertex_spread]
  exact NerveSection.isAlgebra_spreadPoint _ _ _

end SymmetricMonoidalQuasicategory

end Canon
