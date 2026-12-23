/-
String nets inserted at boundary circles, piecewise linear and topological.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.InsertedClass
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.OfficialInsertion
import Canon.Lemmas.Published5.StringNet.BoundaryClass
import Canon.Lemmas.Published5.StringNet.SingleGraph

/-!
# String nets inserted at boundary circles

The isomorphism of the piecewise-linear and the topological string-net spaces of a surface with
boundary circles carries insertions of string nets on annuli to insertions.

## Main results

* `Links5.StringNet.circlesEquiv_insertion`: the insertions correspond.
-/

open CategoryTheory MonoidalCategory Set TensorCat
open BordismPresentation.StringNet (SurfaceOrientation)
open Published5.StringNet
open scoped Manifold

noncomputable section

namespace Links5.StringNet

universe w s t v u

attribute [local instance] PivotalCategoryB.toOther

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsFusion k C]

/-- **Every string net on the plane annulus** is the class of a graph that shows a piecewise-linear
one. -/
theorem exists_shows_eq (V V' : Canon.StringNet.BoundaryValue Circle C)
    (x : Canon.StringNet.AnnulusSpace k V V') :
    ∃ (Φ : OutGraph (listed V) (listed V')) (G : _), Shows Φ G ∧
      Canon.StringNet.toSpace k Canon.SurfaceOrientation.plane Canon.StringNet.annulus
        (Canon.StringNet.annulusValue V V') G = x := by
  have hC := isUnitCentral_of_isFusion k C
  have h := (exists_isListed V).choose_spec
  have h' := (exists_isListed V').choose_spec
  obtain ⟨F, hF⟩ := surjective_mk k _ _ (annulusMap k hC h h' x)
  obtain ⟨G, hG⟩ := exists_shows h h' (outStack (strandGraph _) F)
  refine ⟨_, G, hG, (bijective_annulusMap k hC h h').injective ?_⟩
  rw [← hF, ← showEquiv_mk hC h h' hG, ← outStackMap_mk]
  simp [annulusMap, turnMap_outStackMap k hC, turnMap_mk, mk_turnedGraph_strandGraph k hC,
    mk_identityGraph_stackSpace k hC]

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {T : Type t}
  [TopologicalSpace T] [T2Space T] {o : Canon.SurfaceOrientation T} {A : Type} [Fintype A]
  {c : Collars σ A} {d : Canon.StringNet.DiscFamily o A} {f : S → T}

/-- **String nets inserted at the boundary circles**, official and topological. -/
theorem circlesEquiv_insertion (h : IsHoled c d f)
    (V W : A → Canon.StringNet.BoundaryValue Circle C)
    (G : Canon.StringNet.ColouredGraph o d.holed (d.circlesValue V))
    (F : ∀ a, Canon.StringNet.ColouredGraph Canon.SurfaceOrientation.plane Canon.StringNet.annulus
      (Canon.StringNet.annulusValue (V a) (W a)))
    (G' : Canon.StringNet.ColouredGraph o d.holed (d.circlesValue W))
    (hG' : G'.toGraphData = Canon.StringNet.collarInsertion d.collar (d.circlesEnd V)
      (d.circlesValue_colour V) (d.circlesEnd W) G F)
    (z : SpaceWithLegs k σ c.interior (c.value fun a => listed (V a)))
    (hz : circlesEquiv k (isUnitCentral_of_isFusion k C) h V z =
      Canon.StringNet.toSpace k o _ (d.circlesValue V) G) :
    circlesEquiv k (isUnitCentral_of_isFusion k C) h W (c.insertSpace k (fun a =>
      annulusEquiv k (isUnitCentral_of_isFusion k C) (exists_isListed (V a)).choose_spec
        (exists_isListed (W a)).choose_spec (Canon.StringNet.toSpace k _ _ _ (F a))) z) =
      Canon.StringNet.toSpace k o _ (d.circlesValue W) G' := by
  have hC := isUnitCentral_of_isFusion k C
  obtain rfl : G' = insertedGraph G F := Canon.StringNet.ColouredGraph.toGraphData_injective hG'
  choose Φ F' hF hF' using fun a => exists_shows_eq k (V a) (W a)
    (Canon.StringNet.toSpace k _ _ _ (F a))
  obtain ⟨L, hL⟩ := exists_insertedMap (k := k) (d := d) W F'
  have key : (circlesEquiv k hC h W).toLinearMap ∘ₗ c.insertSpace k (fun a =>
      SpaceWithLegs.mk k (turnedGraph (Φ a))) = L ∘ₗ (circlesEquiv k hC h V).toLinearMap := by
    refine SpaceWithLegs.hom_ext fun Γ => ?_
    obtain ⟨G₁, hG₁⟩ := h.exists_graph k hC (fun a => isListed_listed (V a)) Γ
    change circlesEquiv k hC h W (c.insertSpace k _ (SpaceWithLegs.mk k Γ)) =
      L (circlesEquiv k hC h V (SpaceWithLegs.mk k Γ))
    rw [c.insertSpace_mk k, circlesEquiv_mk k hC h hG₁, hL]
    exact (toSpace_insertedGraph k hC h hG₁ hF).symm
  have hΦ : ∀ a, annulusEquiv k hC (exists_isListed (V a)).choose_spec
      (exists_isListed (W a)).choose_spec (Canon.StringNet.toSpace k _ _ _ (F a)) =
        SpaceWithLegs.mk k (turnedGraph (Φ a)) := fun a => by
    rw [← hF' a, ← showEquiv_mk hC (exists_isListed (V a)).choose_spec
      (exists_isListed (W a)).choose_spec (hF a), ← turnMap_mk]
    exact congrArg (turnMap k) (LinearEquiv.symm_apply_apply _ _)
  rw [toSpace_insertedGraph_congr G k fun a => (hF' a).symm, ← hL, ← hz]
  simp only [hΦ]
  exact LinearMap.congr_fun key z

end Links5.StringNet

end
