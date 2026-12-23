/-
String nets on the annulus, piecewise linear and topological.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.ShowsStack
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.ShowsStrands
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.TurnStack
import Canon.Lemmas.Published5.StringNet.StackLaws
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.AnnulusIdentity

/-!
# The two string-net spaces of the annulus

The string nets of the annulus between two boundary values on the circle are defined twice: by
piecewise-linear graphs on a cylinder, whose legs run from one circle to the other, and by
topological graphs in the plane, whose legs all run out of the annulus. The legs at one circle are
turned at vertices coloured by coevaluations, and this is an isomorphism that carries stacks to
stacks and the straight strands to the straight strands.

## Main definitions and results

* `Links5.StringNet.annulusMap`, `Links5.StringNet.annulusEquiv`: the isomorphism.
* `Links5.StringNet.annulusMap_stackSpace`: stacks go to stacks.
* `Links5.StringNet.annulusMap_identityGraph`: straight strands go to straight strands.
-/

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets
open Published5.StringNet

noncomputable section

namespace Links5.StringNet

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] (k : Type w) [Field k] [Linear k C] {V W X : CircleValue C}

/-- The outward legs of string nets turned at the upper circle. -/
def turnMap : OutSpace k V W →ₗ[k] AnnulusSpace k V W :=
  Submodule.liftQ _ (Finsupp.linearCombination k fun G => SpaceWithLegs.mk k (turnedGraph G))
    (Submodule.span_le.2 fun c hc => by
      obtain ⟨n, x, G, M, h, y, hd, hy, ha, h0, rfl⟩ := hc
      simpa using sum_turnedGraph k hd hy ha h0)

theorem turnMap_mk (G : OutGraph V W) :
    turnMap k (SpaceWithLegs.mk k G) = SpaceWithLegs.mk k (turnedGraph G) := by
  refine (Submodule.liftQ_apply _ _ _).trans ?_
  rw [Finsupp.linearCombination_single, one_smul]

/-- String nets on the annulus below a fixed graph with outward legs. -/
def outStackGraph (G : OutGraph V W) : AnnulusSpace k W X →ₗ[k] OutSpace k V X :=
  Submodule.liftQ _ (Finsupp.linearCombination k fun N => SpaceWithLegs.mk k (outStack G N))
    (Submodule.span_le.2 fun c hc => by
      obtain ⟨n, x, N, M, h, y, hd, hy, ha, h0, rfl⟩ := hc
      simpa using sum_outStack_right k G hd hy ha h0)

theorem outStackGraph_mk (G : OutGraph V W) (N : AnnulusGraph W X) :
    outStackGraph k G (SpaceWithLegs.mk k N) = SpaceWithLegs.mk k (outStack G N) := by
  refine (Submodule.liftQ_apply _ _ _).trans ?_
  rw [Finsupp.linearCombination_single, one_smul]

/-- String nets on the annulus below string nets with outward legs. -/
def outStackMap : OutSpace k V W →ₗ[k] AnnulusSpace k W X →ₗ[k] OutSpace k V X :=
  Submodule.liftQ _ (Finsupp.linearCombination k fun G => outStackGraph k G)
    (Submodule.span_le.2 fun c hc => by
      obtain ⟨n, x, G, M, h, y, hd, hy, ha, h0, rfl⟩ := hc
      refine SpaceWithLegs.hom_ext fun N => ?_
      simpa [outStackGraph_mk] using sum_outStack_left k N hd hy ha h0)

theorem outStackMap_mk (G : OutGraph V W) (N : AnnulusGraph W X) :
    outStackMap k (SpaceWithLegs.mk k G) (SpaceWithLegs.mk k N) =
      SpaceWithLegs.mk k (outStack G N) := by
  refine (LinearMap.congr_fun (Submodule.liftQ_apply _ _ _) _).trans ?_
  rw [Finsupp.linearCombination_single, one_smul, outStackGraph_mk]

variable (hC : IsUnitCentral C)

include hC in
/-- Turns commute with stacks. -/
theorem turnMap_outStackMap (x : OutSpace k V W) (y : AnnulusSpace k W X) :
    turnMap k (outStackMap k x y) = stackSpace k (turnMap k x) y := by
  have key : (outStackMap k).compr₂ (turnMap k) =
      (stackSpace k (V := V) (W := W) (X := X)).comp (turnMap k) := by
    refine SpaceWithLegs.hom_ext fun G => SpaceWithLegs.hom_ext fun N => ?_
    rw [LinearMap.compr₂_apply, LinearMap.comp_apply, outStackMap_mk, turnMap_mk, turnMap_mk,
      stackSpace_mk, mk_turnedGraph_outStack k hC]
  exact LinearMap.congr_fun₂ key x y

attribute [local instance] PivotalCategoryB.toOther

variable {B B' B'' : Canon.StringNet.BoundaryValue Circle C}

include hC in
/-- String nets with outward legs on the cylinder are those of the plane annulus. -/
theorem exists_showEquiv (hB : IsListed B V) (hB' : IsListed B' W) :
    ∃ e : OutSpace k V W ≃ₗ[k] Canon.StringNet.AnnulusSpace k B B', ∀ Γ G, Shows Γ G →
      e (SpaceWithLegs.mk k Γ) = Canon.StringNet.toSpace k _ _ _ G := by
  obtain ⟨e, he⟩ := exists_outEquiv k hC V W
  obtain ⟨e', he'⟩ := exists_planeEquiv k hB hB'
  refine ⟨e.trans e', fun Γ G h => ?_⟩
  obtain ⟨G₀, h₀⟩ := exists_openOut Γ
  rw [LinearEquiv.trans_apply, he Γ G₀ h₀]
  have h₁ := occursOutside_image (φ := planeMap) h₀.2
  have h₂ := occursOutside_image (φ := planeMap) h₀.1
  rw [image_empty] at h₁ h₂
  exact he' _ _ (AgreeOutside.trans ⟨h₁, h₂⟩ h)

/-- This isomorphism. -/
def showEquiv (hB : IsListed B V) (hB' : IsListed B' W) :
    OutSpace k V W ≃ₗ[k] Canon.StringNet.AnnulusSpace k B B' :=
  (exists_showEquiv k hC hB hB').choose

variable {k} in
theorem showEquiv_mk (hB : IsListed B V) (hB' : IsListed B' W) {Γ : OutGraph V W}
    {G : Canon.StringNet.ColouredGraph Canon.SurfaceOrientation.plane Canon.StringNet.annulus
      (Canon.StringNet.annulusValue B B')} (h : Shows Γ G) :
    showEquiv k hC hB hB' (SpaceWithLegs.mk k Γ) = Canon.StringNet.toSpace k _ _ _ G :=
  (exists_showEquiv k hC hB hB').choose_spec Γ G h

/-- The stacks of the plane annulus. -/
theorem showEquiv_outStackMap (hB : IsListed B V) (hB' : IsListed B' W) (hB'' : IsListed B'' X)
    (x : OutSpace k V W) (y : OutSpace k W X) :
    showEquiv k hC hB hB'' (outStackMap k x (turnMap k y)) =
      Canon.StringNet.stackSpace k (showEquiv k hC hB hB' x) (showEquiv k hC hB' hB'' y) := by
  have key : ((outStackMap k).compl₂ (turnMap k)).compr₂ (showEquiv k hC hB hB'').toLinearMap =
      (Canon.StringNet.stackSpace k).compl₁₂ (showEquiv k hC hB hB').toLinearMap
        (showEquiv k hC hB' hB'').toLinearMap := by
    refine SpaceWithLegs.hom_ext fun Γ => SpaceWithLegs.hom_ext fun Φ => ?_
    obtain ⟨G, hG⟩ := exists_shows hB hB' Γ
    obtain ⟨F, hF⟩ := exists_shows hB' hB'' Φ
    obtain ⟨H, hH, e⟩ := exists_shows_stack k hB hB' hB'' hG hF
    change showEquiv k hC hB hB'' (outStackMap k (SpaceWithLegs.mk k Γ)
      (turnMap k (SpaceWithLegs.mk k Φ))) = Canon.StringNet.stackSpace k
        (showEquiv k hC hB hB' (SpaceWithLegs.mk k Γ))
          (showEquiv k hC hB' hB'' (SpaceWithLegs.mk k Φ))
    rw [turnMap_mk, outStackMap_mk, showEquiv_mk hC hB hB'' hH, e, showEquiv_mk hC hB hB' hG,
      showEquiv_mk hC hB' hB'' hF, Canon.StringNet.stackSpace_toSpace]
  exact LinearMap.congr_fun₂ key x y

/-- String nets of the plane annulus as piecewise-linear ones on the cylinder. -/
def annulusMap (hB : IsListed B V) (hB' : IsListed B' W) :
    Canon.StringNet.AnnulusSpace k B B' →ₗ[k] AnnulusSpace k V W :=
  turnMap k ∘ₗ (showEquiv k hC hB hB').symm.toLinearMap

theorem annulusMap_stackSpace (hB : IsListed B V) (hB' : IsListed B' W) (hB'' : IsListed B'' X)
    (f : Canon.StringNet.AnnulusSpace k B B') (g : Canon.StringNet.AnnulusSpace k B' B'') :
    annulusMap k hC hB hB'' (Canon.StringNet.stackSpace k f g) =
      stackSpace k (annulusMap k hC hB hB' f) (annulusMap k hC hB' hB'' g) := by
  obtain ⟨x, rfl⟩ := (showEquiv k hC hB hB').surjective f
  obtain ⟨y, rfl⟩ := (showEquiv k hC hB' hB'').surjective g
  simp [annulusMap, ← showEquiv_outStackMap, turnMap_outStackMap k hC]

theorem annulusMap_identityGraph (hB : IsListed B V) :
    annulusMap k hC hB hB (Canon.StringNet.toSpace k _ _ _ (Canon.StringNet.identityGraph B)) =
      SpaceWithLegs.mk k (identityGraph V) := by
  rw [← showEquiv_mk hC hB hB (shows_strandGraph hB)]
  simp [annulusMap, turnMap_mk, mk_turnedGraph_strandGraph k hC]

variable [MonoidalPreadditive C] [MonoidalLinear k C]

theorem bijective_annulusMap (hB : IsListed B V) (hB' : IsListed B' W) :
    Function.Bijective (annulusMap k hC hB hB') := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun f hf => ?_, fun f => ?_⟩
  · obtain ⟨x, rfl⟩ := (showEquiv k hC hB hB').surjective f
    have hx : turnMap k x = 0 := by simpa [annulusMap] using hf
    have := Canon.StringNet.stackSpace_identity_left k (showEquiv k hC hB hB' x)
    rw [← this, ← showEquiv_mk hC hB hB (shows_strandGraph hB), ← showEquiv_outStackMap, hx]
    simp
  · refine ⟨showEquiv k hC hB hB' (outStackMap k (SpaceWithLegs.mk k (strandGraph V)) f), ?_⟩
    simp [annulusMap, turnMap_outStackMap k hC, turnMap_mk, mk_turnedGraph_strandGraph k hC,
      mk_identityGraph_stackSpace k hC]

/-- **The two string-net spaces of the annulus.** -/
def annulusEquiv (hB : IsListed B V) (hB' : IsListed B' W) :
    Canon.StringNet.AnnulusSpace k B B' ≃ₗ[k] AnnulusSpace k V W :=
  .ofBijective (annulusMap k hC hB hB') (bijective_annulusMap k hC hB hB')

end Links5.StringNet

end
