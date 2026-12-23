import Canon.Lemmas.LinearAlgebra.MultilinearQuotient
import Canon.Lemmas.Published5.StringNet.InsertionAssoc
import Canon.Lemmas.Published5.StringNet.InsertionClass
import Canon.Lemmas.Published5.StringNet.InsertionUnit
import Canon.Lemmas.Published5.StringNet.StackLaws

/-!
# The action of the string nets of annuli on those of a surface

## Main results

* `Published5.StringNet.Collars.insertSpace`: the action, multilinear in the string nets of the
  annuli.
* `Published5.StringNet.Collars.insertSpace_mk`: on graphs it is the insertion.
* `Published5.StringNet.Collars.insertSpace_identityGraph`,
  `Published5.StringNet.Collars.insertSpace_stackSpace`: it is an action.
-/

open CategoryTheory MonoidalCategory Set Function
open BordismPresentation.StringNet BordismPresentation.StringNets
open scoped Manifold

universe w s v u

namespace Published5.StringNet.Collars

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [RightRigidCategory C] [Linear k C] [PivotalCategoryB C] {S : Type s} [TopologicalSpace S]
  [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {A : Type}
  [Fintype A] (c : Collars σ A) {V W X : A → CircleValue C}

/-- Graphs on annuli inserted into string nets of a surface. -/
noncomputable def insertGraphs (F : ∀ a, AnnulusGraph (V a) (W a)) :
    SpaceWithLegs k σ c.interior (c.value V) →ₗ[k] SpaceWithLegs k σ c.interior (c.value W) :=
  Submodule.liftQ _ (Finsupp.linearCombination k fun Γ => SpaceWithLegs.mk k (collarInsertion Γ F))
    (Submodule.span_le.2 fun d hd => by
      obtain ⟨n, x, G, M, h, y, hd, hy, ha, h0, rfl⟩ := hd
      simpa using c.sum_insertion_left k F hd hy ha h0)

theorem insertGraphs_mk (F : ∀ a, AnnulusGraph (V a) (W a))
    (Γ : GraphWithLegs σ c.interior (c.value V)) :
    c.insertGraphs k F (SpaceWithLegs.mk k Γ) = SpaceWithLegs.mk k (collarInsertion Γ F) := by
  refine (Submodule.liftQ_apply _ _ _).trans ?_
  rw [Finsupp.linearCombination_single, one_smul]

theorem exists_insertSpace : ∃ g : MultilinearMap k (fun a => AnnulusSpace k (V a) (W a))
      (SpaceWithLegs k σ c.interior (c.value V) →ₗ[k] SpaceWithLegs k σ c.interior (c.value W)),
    ∀ F : ∀ a, AnnulusGraph (V a) (W a),
      (g fun a => SpaceWithLegs.mk k (F a)) = c.insertGraphs k F :=
  MultilinearMap.exists_of_relations _ _ fun F a r hr => by
    refine LinearMap.mem_ker.1 ((Submodule.span_le (p := LinearMap.ker _)).2 (fun d hd => ?_) hr)
    obtain ⟨n, x, G, M, h, y, hd, hy, ha, h0, rfl⟩ := hd
    refine LinearMap.mem_ker.2 (SpaceWithLegs.hom_ext fun Γ => ?_)
    simpa [insertGraphs_mk] using c.sum_insertion_right k Γ F a hd hy ha h0

/-- **The action of the string nets of annuli** on those of a surface, along its boundary circles.
It is linear in the string nets of each annulus. -/
noncomputable def insertSpace : MultilinearMap k (fun a => AnnulusSpace k (V a) (W a))
    (SpaceWithLegs k σ c.interior (c.value V) →ₗ[k] SpaceWithLegs k σ c.interior (c.value W)) :=
  (c.exists_insertSpace k).choose

theorem insertSpace_mk (F : ∀ a, AnnulusGraph (V a) (W a))
    (Γ : GraphWithLegs σ c.interior (c.value V)) :
    c.insertSpace k (fun a => SpaceWithLegs.mk k (F a)) (SpaceWithLegs.mk k Γ) =
      SpaceWithLegs.mk k (collarInsertion Γ F) := by
  rw [insertSpace, (c.exists_insertSpace k).choose_spec, insertGraphs_mk]

/-- Identity graphs act as the identity. -/
theorem insertSpace_identityGraph (hC : IsUnitCentral C) :
    c.insertSpace k (fun a => SpaceWithLegs.mk k (identityGraph (V a))) = .id :=
  SpaceWithLegs.hom_ext fun Γ => (c.insertSpace_mk k _ Γ).trans (c.mk_insertion_identity Γ hC)

/-- Stacks act as composites. -/
theorem insertSpace_stackSpace (hC : IsUnitCentral C) (F : ∀ a, AnnulusGraph (V a) (W a))
    (f : ∀ a, AnnulusSpace k (W a) (X a)) :
    c.insertSpace k (fun a => stackSpace k (SpaceWithLegs.mk k (F a)) (f a)) =
      c.insertSpace k f ∘ₗ c.insertGraphs k F := by
  have key : (c.insertSpace k).compLinearMap (fun a => stackSpace k (SpaceWithLegs.mk k (F a))) =
      (LinearMap.lcomp k _ (c.insertGraphs k F)).compMultilinearMap
        (c.insertSpace k (V := W) (W := X)) :=
    MultilinearMap.ext_of_generators fun F' => SpaceWithLegs.hom_ext fun Γ => by
      change c.insertSpace k
        (fun a => stackSpace k (SpaceWithLegs.mk k (F a)) (SpaceWithLegs.mk k (F' a)))
        (SpaceWithLegs.mk k Γ) = c.insertSpace k (fun a => SpaceWithLegs.mk k (F' a))
          (c.insertGraphs k F (SpaceWithLegs.mk k Γ))
      simp only [stackSpace_mk, insertGraphs_mk, insertSpace_mk]
      exact (c.mk_insertion_stack Γ F F' hC).symm
  exact DFunLike.congr_fun key f

end Published5.StringNet.Collars
