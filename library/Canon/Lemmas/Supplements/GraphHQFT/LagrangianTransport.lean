/-
Subspaces of cohomology carried through coloured cobordisms depend only on the class of these.
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.SameMorphism
import Canon.Lemmas.SingularCohomology.Basic

/-!
# Subspaces of cohomology and classes of coloured cobordisms

A coloured cobordism carries a subspace of the first cohomology of its incoming surface to one of
its outgoing surface, and back.  Coloured cobordisms that represent the same morphism do this in
the same way, since every step between them is a homeomorphism of their manifolds that matches the
identifications of the ends.

## Main results

* `Supplements.GraphHQFT.exists_equiv_restriction`: coloured cobordisms of one class have
  isomorphic cohomology, compatibly with the restrictions to both ends.
* `Supplements.GraphHQFT.push_eq_of_sameMorphism`, `pull_eq_of_sameMorphism`: the subspaces
  carried forwards and backwards.
-/

open AlgebraicTopology TensorCat CategoryTheory FurtherTheory.GraphHQFT

universe w w' v' v u

noncomputable section

namespace Supplements.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- The identification of a coloured surface with an end of a coloured graph, as a continuous map
into the manifold of the graph. -/
def endMap {M : ColouredSurface S φ} {P : ColouredXGraph S φ} {o : Bool} (f : M.EndIso P o) :
    C(M.M, P.space.W) :=
  ⟨f.toFun, by
    refine Continuous.comp ?_ f.toDiffeomorph.continuous
    cases o
    exacts [P.space.isClosedEmbedding₀.continuous, P.space.isClosedEmbedding₁.continuous]⟩

/-- Restriction of first cohomology classes to a surface identified with an end. -/
abbrev endRes {M : ColouredSurface S φ} {P : ColouredXGraph S φ} {o : Bool} (f : M.EndIso P o) :
    singularCohomologyB ℝ P.space.W ℝ 1 →ₗ[ℝ] singularCohomologyB ℝ M.M ℝ 1 :=
  singularCohomologyB.map ℝ ℝ 1 (endMap f)

/-- If the identification of an end of `Q` is that of an end of `P` followed by a continuous map,
then restriction to the end of `Q` is the pull-back along this map followed by restriction to the
end of `P`. -/
theorem restriction_eq_comp {M : ColouredSurface S φ} {P Q : ColouredXGraph S φ} {o : Bool}
    (r : M.EndIso P o) (s : M.EndIso Q o) (j : C(P.space.W, Q.space.W))
    (h : ∀ m, s.toFun m = j (r.toFun m)) :
    endRes s = endRes r ∘ₗ singularCohomologyB.map ℝ ℝ 1 j :=
  (congrArg (singularCohomologyB.map ℝ ℝ 1)
    (ContinuousMap.ext h : endMap s = j.comp (endMap r))).trans
      (singularCohomologyB.map_comp ℝ ℝ 1 j (endMap r))

/-- **Coloured cobordisms that represent the same morphism** have isomorphic first cohomology,
compatibly with the restrictions to both ends. -/
theorem exists_equiv_restriction {M N : ColouredSurface S φ} {P Q : ColouredCobordism M N}
    (h : P.SameMorphism Q) :
    ∃ e : singularCohomologyB ℝ Q.space.W ℝ 1 ≃ₗ[ℝ] singularCohomologyB ℝ P.space.W ℝ 1,
      endRes Q.source = endRes P.source ∘ₗ e.toLinearMap ∧
      endRes Q.target = endRes P.target ∘ₗ e.toLinearMap := by
  have step : ∀ {P Q : ColouredCobordism M N} (j : P.space.W ≃ₜ Q.space.W)
      (_ : ∀ m, Q.source.toFun m = j (P.source.toFun m))
      (_ : ∀ m, Q.target.toFun m = j (P.target.toFun m)),
      ∃ e : singularCohomologyB ℝ Q.space.W ℝ 1 ≃ₗ[ℝ] singularCohomologyB ℝ P.space.W ℝ 1,
        endRes Q.source = endRes P.source ∘ₗ e.toLinearMap ∧
        endRes Q.target = endRes P.target ∘ₗ e.toLinearMap := fun {P Q} j h₀ h₁ => by
    have key : ∀ {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] (j : Y ≃ₜ Z),
        singularCohomologyB.map ℝ ℝ 1 (j : C(Y, Z)) ∘ₗ
          singularCohomologyB.map ℝ ℝ 1 (j.symm : C(Z, Y)) = LinearMap.id := fun j => by
      rw [← singularCohomologyB.map_comp, ← singularCohomologyB.map_id]
      exact congrArg _ (ContinuousMap.ext j.symm_apply_apply)
    exact ⟨.ofLinearMap (singularCohomologyB.map ℝ ℝ 1 (j : C(P.space.W, Q.space.W)))
      (singularCohomologyB.map ℝ ℝ 1 (j.symm : C(Q.space.W, P.space.W))) (key j) (key j.symm),
      restriction_eq_comp _ _ _ h₀, restriction_eq_comp _ _ _ h₁⟩
  induction h with
  | rel P Q h =>
    obtain ⟨f, h₀, h₁⟩ | ⟨Γ, J, h, s, t, rfl, h₀, h₁⟩ | ⟨κ, D, s, t, -, -, rfl, h₀, h₁⟩ := h
    · exact step f.toDiffeomorph.toHomeomorph h₀.1 h₁.1
    · exact step (.refl _) h₀.1 h₁.1
    · exact step (.refl _) h₀.1 h₁.1
  | refl P => exact ⟨.refl _ _, rfl, rfl⟩
  | symm P Q _ ih =>
    obtain ⟨e, h₀, h₁⟩ := ih
    refine ⟨e.symm, ?_, ?_⟩
    · rw [h₀]; ext; simp
    · rw [h₁]; ext; simp
  | trans P Q R _ _ ih ih' =>
    obtain ⟨e, h₀, h₁⟩ := ih
    obtain ⟨e', h₀', h₁'⟩ := ih'
    exact ⟨e'.trans e, by rw [h₀', h₀]; rfl, by rw [h₁', h₁]; rfl⟩

/-- A transport of subspaces along two linear maps does not change if both are composed with one
isomorphism. -/
theorem map_comap_comp_equiv {A B U V : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B]
    [Module ℝ B] [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] (e : A ≃ₗ[ℝ] B)
    (f : B →ₗ[ℝ] U) (g : B →ₗ[ℝ] V) (L : Submodule ℝ U) :
    (L.comap (f ∘ₗ e.toLinearMap)).map (g ∘ₗ e.toLinearMap) = (L.comap f).map g := by
  rw [Submodule.comap_comp, Submodule.map_comp,
    Submodule.map_comap_eq_of_surjective (f := e.toLinearMap) e.surjective]

/-- **The subspace carried through a coloured cobordism** from its incoming to its outgoing surface
depends only on the class of the cobordism. -/
theorem push_eq_of_sameMorphism {M N : ColouredSurface S φ} {P Q : ColouredCobordism M N}
    (h : P.SameMorphism Q) (L : Submodule ℝ (singularCohomologyB ℝ M.M ℝ 1)) :
    (L.comap (endRes P.source)).map (endRes P.target) =
      (L.comap (endRes Q.source)).map (endRes Q.target) := by
  obtain ⟨e, h₀, h₁⟩ := exists_equiv_restriction h
  rw [h₀, h₁, map_comap_comp_equiv]

/-- **The subspace carried back through a coloured cobordism** from its outgoing to its incoming
surface depends only on the class of the cobordism. -/
theorem pull_eq_of_sameMorphism {M N : ColouredSurface S φ} {P Q : ColouredCobordism M N}
    (h : P.SameMorphism Q) (L : Submodule ℝ (singularCohomologyB ℝ N.M ℝ 1)) :
    (L.comap (endRes P.target)).map (endRes P.source) =
      (L.comap (endRes Q.target)).map (endRes Q.source) := by
  obtain ⟨e, h₀, h₁⟩ := exists_equiv_restriction h
  rw [h₀, h₁, map_comap_comp_equiv]

end Supplements.GraphHQFT

end
