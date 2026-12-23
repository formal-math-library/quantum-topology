/-
Lifted rims in the lifted cusp part of a level.
-/
import Canon.Bridge.Proofs.Manifold3.Lifted.ClosedRim
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.Cusps
import Canon.Lemmas.Manifold3.Pi1Injective
import Canon.Lemmas.Surface.CurveSystem
import Canon.Lemmas.Topology.DiscCone
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.CuspChart

/-!
# Lifted rims in the lifted cusp part

The components of the cusp part of a level are tori, annuli and rectangles, injective on fundamental
groups.  So what keeps a lifted component has no torsion, and a loop of the cusp part that lifts to
a loop is null-homotopic there.  A lifted rim in the cusp part of a surface without null rim circle
is therefore not compact.

## Main results

* `Manifold3.Hyperbolisation.IsTowerShape.not_isCompact_lifted_rim`: no such rim is compact.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Function Topology TopManifold Canon
open scoped Pointwise

namespace Manifold3.Hyperbolisation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {A C L P : Set E}

/-- An element of finite order that keeps a lifted cusp component is the identity. -/
theorem IsTowerShape.eq_one_of_isOfFinOrder (h : IsTowerLevel A C L P) (hs : IsTowerShape A C L)
    {W : Type} [TopologicalSpace W] {p : W → A} (hp : IsUniversalCover p) {w : W}
    (hw : (p w : E) ∈ C) {c : deckTransformations p}
    (hc : c • connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' C)) w =
      connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' C)) w) (hfin : IsOfFinOrder c) : c = 1 := by
  by_contra hne
  obtain ⟨I, -, ψ, τ, hinj, hadd, -⟩ := hs.exists_cusp_chart h hp hne hw hc
  let T : MulAction.stabilizer (deckTransformations p)
      (connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' C)) w) →* Multiplicative (ℤ × ℤ) :=
    MonoidHom.mk' (fun a => Multiplicative.ofAdd (τ a)) fun a b => by simp [hadd]
  obtain ⟨n, hn, hcn⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
  have h1 : T ⟨c, hc⟩ ^ n = 1 := by
    rw [← map_pow, show (⟨c, hc⟩ : MulAction.stabilizer (deckTransformations p) _) ^ n = 1 from
      Subtype.ext hcn, map_one]
  have h2 : n • τ ⟨c, hc⟩ = 0 := congrArg Multiplicative.toAdd h1
  have h3 : τ ⟨c, hc⟩ = 0 := (smul_eq_zero.1 h2).resolve_left hn.ne'
  have h4 : τ 1 = 0 := congrArg Multiplicative.toAdd (map_one T)
  exact hne (congrArg Subtype.val (hinj (h3.trans h4.symm)))

/-- **A lifted rim that stays in the cusp part is not compact**, if no rim circle is null-homotopic
in the boundary. -/
theorem IsTowerShape.not_isCompact_lifted_rim (h : IsTowerLevel A C L P) (hs : IsTowerShape A C L)
    (T : TwoSidedCut A) (hS : IsTopologicalManifold 2 T.surface)
    (hess : ∀ e : C(Circle, ↥(boundary 3 A)), IsEmbedding e → (∀ u, (e u : A) ∈ T.surface) →
      ¬ e.Nullhomotopic)
    {W : Type} [TopologicalSpace W] {p : W → A} (hp : IsUniversalCover p) {z : W}
    (hz : p z ∈ T.surface ∩ boundary 3 A)
    (hsub : connectedComponentIn (p ⁻¹' (T.surface ∩ boundary 3 A)) z ⊆
      p ⁻¹' (Subtype.val ⁻¹' C)) :
    ¬ IsCompact (connectedComponentIn (p ⁻¹' (T.surface ∩ boundary 3 A)) z) := by
  have := h.isManifold.locallyPathConnectedSpace
  have := locallyPathConnectedSpace_of_isLocalHomeomorph hp.isCoveringMap.isLocalHomeomorph
  have := hp.simplyConnectedSpace
  have hzR := mem_connectedComponentIn (F := p ⁻¹' (T.surface ∩ boundary 3 A)) hz
  have hzC : (p z : E) ∈ C := hsub hzR
  have hRQ := isPreconnected_connectedComponentIn.subset_connectedComponentIn hzR hsub
  refine TwoSidedCut.not_isCompact_component_rim hp hS hess hz (fun c hc hfin => ?_) fun l hl => ?_
  · refine hs.eq_one_of_isOfFinOrder h hp hzC ?_ hfin
    have hcz : c • z ∈ connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' C)) z :=
      hRQ (hc.le (smul_mem_smul_set hzR))
    rw [deckTransformations.smul_connectedComponentIn (A := Subtype.val ⁻¹' C) c hzC,
      ← connectedComponentIn_eq hcz]
  · obtain ⟨d, hd⟩ := Circle.exists_extension_closedBall_of_nullhomotopic
      (Surface.CurveSystem.nullhomotopic_of_simplyConnectedSpace l)
    obtain ⟨g, hg, hgC, hgd⟩ := hs.injective.exists_extension (p ∘ d)
      (hp.isCoveringMap.continuous.comp d.continuous) fun x hx => by
        rw [show x = Circle.toClosedBall (Circle.ofNormOne x hx) from Subtype.ext rfl,
          comp_apply, hd]
        exact hsub (hl _)
    have hgb : ∀ x, g x ∈ boundary 3 A := fun x => by
      obtain ⟨y, hy, hyx⟩ := h.cusp_subset (hgC (mem_range_self x))
      exact Subtype.ext hyx ▸ hy
    exact (Circle.nullhomotopic_iff_exists_extension_closedBall _).2
      ⟨⟨fun x => ⟨g x, hgb x⟩, hg.subtype_mk _⟩, fun u => Subtype.ext
        ((hgd _ (Circle.norm_coe u)).trans (congrArg p (hd u)))⟩

end Manifold3.Hyperbolisation
