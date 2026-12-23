import Canon.HigherFusion.FusionTwo.Classification.Superspace
import Canon.Lemmas.HigherCat.Equivariant
import Canon.StatementNotions.SupercohomologySpace

/-!
# Invariant cocycles on a group as maps of superspaces

An involution of the groupoid with one object and automorphism group `G` is a central element `ε`
of `G` whose square is the unit.  A supercohomology cocycle on the set `G` that is invariant under
right translations, and that changes by fermion parity alone when vertices are multiplied by `ε`,
gives a map of superspaces from the classifying space of `G` to the superspace of supercohomology.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherFusion HigherCat

namespace StatementNotions

open Supercocycle Supersimplex

variable {G : Type} [Group G] {θ : IdInvolution (SingleObj G)}

/-- The element of a group on the edge from the first vertex of a simplex of its classifying space
to a given vertex. -/
def vertexElement {n : SimplexCategoryᵒᵖ} (σ : θ.superspace.X.obj n)
    (i : Fin (n.unop.len + 1)) : G :=
  @id G (σ.map (homOfLE (Fin.zero_le i)))

/-- The elements at the vertices of the image of a simplex under a simplicial operator. -/
theorem vertexElement_map {m n : SimplexCategoryᵒᵖ} (φ : m ⟶ n)
    (σ : θ.superspace.X.obj m) (i : Fin (n.unop.len + 1)) :
    vertexElement (θ.superspace.X.map φ σ) i =
      vertexElement σ (φ.unop.toOrderHom i) * (vertexElement σ (φ.unop.toOrderHom 0))⁻¹ := by
  have h : σ.map (homOfLE (Fin.zero_le (φ.unop.toOrderHom i))) =
      σ.map (homOfLE (Fin.zero_le (φ.unop.toOrderHom 0))) ≫
        σ.map (homOfLE (φ.unop.toOrderHom.monotone (Fin.zero_le i))) := by
    rw [← σ.map_comp]
    rfl
  exact eq_mul_inv_of_mul_eq h.symm

/-- The elements at the vertices of the image of a simplex under fermion parity. -/
theorem vertexElement_smul {ε : G} (hθ : θ.app (SingleObj.star G) = ε) {n : SimplexCategoryᵒᵖ}
    (z : BZTwo.{0}.X.obj n) (σ : θ.superspace.X.obj n) (i : Fin (n.unop.len + 1)) :
    vertexElement (smulApp BZTwo.X θ.superspace.X z σ) i =
      (if potential z i = 0 then 1 else ε) * vertexElement σ i := by
  refine congrArg (fun g : G => g * vertexElement σ i) ?_
  have h (w : Parity.{0}) : @id G (θ.pow w (SingleObj.star G)) =
      if w.down.toAdd = 0 then 1 else ε := by
    unfold IdInvolution.pow
    exact if_congr ⟨fun h => h ▸ rfl, fun h => ULift.ext _ _ h⟩ rfl hθ
  exact h (z.map (homOfLE (Fin.zero_le i)))

/-- A cocycle on a group that is invariant under right translations, and under `ε` up to fermion
parity, as a map of superspaces. -/
noncomputable def groupClass {ε : G} (hθ : θ.app (SingleObj.star G) = ε) (x : Supersimplex G)
    (hx : ∀ g, pullback (· * g) x = x)
    (hx' : ∀ {κ : Type} (v : κ → G) (p : κ → ZMod 2),
      pullback (fun i => (if p i = 0 then 1 else ε) * v i) x = translate p (pullback v x)) :
    θ.superspace ⟶ supercohomologySpace where
  hom := {
    app := fun n => ↾fun σ => pullback (vertexElement σ) x
    naturality := fun m n φ => by
      ext σ
      refine Eq.trans ?_ (congrArg (pullback fun i => vertexElement σ (φ.unop.toOrderHom i))
        (hx (vertexElement σ (φ.unop.toOrderHom 0))⁻¹))
      exact congrArg (fun v => pullback v x) (funext (vertexElement_map φ σ)) }
  isModHom := (isModHom_iff_smulApp BZTwo.X _ _ _).2 fun n z σ =>
    (congrArg (fun v => pullback v x) (funext (vertexElement_smul hθ z σ))).trans
      (hx' (vertexElement σ) (potential z))

end StatementNotions
