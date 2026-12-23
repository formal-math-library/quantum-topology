/-
Cubulation of closed hyperbolic 3-manifold groups from separating limit curves.
-/
import Canon.Lemmas.Hyperbolic.VirtualProperties.Covers.GroupFacts
import Canon.Lemmas.Hyperbolic.VirtualProperties.WordHyperbolic.Closed
import Canon.Lemmas.SurfaceSubgroups.Walls.Cubulation
import Canon.Lemmas.SurfaceSubgroups.Walls.Jordan

/-!
# Separating limit curves cubulate

Let `S` be the structure of a closed hyperbolic 3-manifold `M`. If any two points at infinity lie
on different sides of the limit curve of a subgroup of the group of `S` that moves all geodesics
with both ends on the curve into a compact set, then the fundamental group of `M` acts freely and
cocompactly by cubical maps on a CAT(0) cube complex.

* `SurfaceSubgroups.Walls.exists_cubulation_fundamentalGroup`: the theorem.
-/

open Set Metric Filter Topology

universe u v w

namespace SurfaceSubgroups.Walls

open Hyperbolic UpperHalfSpace

/-- A cubical, free, cocompact action passes to an isomorphic group. -/
theorem exists_action_of_mulEquiv {G : Type u} {G' : Type v} [Group G] [Group G'] (e : G' ≃* G)
    {X : Type w} [TopologicalSpace X] {C : CubeComplex X} [MulAction G X]
    (hcub : C.IsCubicalAction G) [hfree : IsCancelSMul G X]
    [hcpt : CompactSpace (MulAction.orbitRel.Quotient G X)] :
    ∃ _ : MulAction G' X, C.IsCubicalAction G' ∧ IsCancelSMul G' X ∧
      CompactSpace (MulAction.orbitRel.Quotient G' X) := by
  letI : MulAction G' X := MulAction.compHom X e.toMonoidHom
  refine ⟨inferInstance, fun g n c => hcub (e g) n c,
    ⟨fun g h x he => e.injective (hfree.right_cancel' (e g) (e h) x he)⟩, ?_⟩
  let φ : MulAction.orbitRel.Quotient G X → MulAction.orbitRel.Quotient G' X :=
    Quotient.map' id fun a b hab => by
      obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 hab
      refine MulAction.orbitRel_apply.2 ⟨e.symm g, ?_⟩
      show e (e.symm g) • b = a
      rw [e.apply_symm_apply]
      exact hg
  have hφ : Function.Surjective φ := fun x => by
    obtain ⟨p, rfl⟩ := Quotient.mk''_surjective x
    exact ⟨Quotient.mk'' p, rfl⟩
  exact hφ.compactSpace (continuous_id.quotient_map' _)

/-- **Bergeron–Wise.** If any two points at infinity are separated by the limit curve of a
subgroup of the group of a closed hyperbolic 3-manifold that moves the geodesics spanned by the
curve into a compact set, then the fundamental group acts freely and cocompactly by cubical maps
on a CAT(0) cube complex. -/
theorem exists_cubulation_fundamentalGroup {M : Type} [TopologicalSpace M] [CompactSpace M]
    (S : CompleteStructure M)
    (hsep : ∀ p q : OnePoint ℂ, p ≠ q →
      ∃ H : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace), H ≤ S.Γ ∧
        Surface.IsSimpleClosedCurve (limitSet H) ∧ p ∉ limitSet H ∧ q ∉ limitSet H ∧
        connectedComponentIn (limitSet H)ᶜ p ≠ connectedComponentIn (limitSet H)ᶜ q ∧
        ∃ B : Set UpperHalfSpace, IsCompact B ∧ ∀ y,
          (∃ a ∈ limitSet H, ∃ b ∈ limitSet H,
            visualDist y (toIdealSphere a) (toIdealSphere b) = 1) → ∃ g ∈ H, g y ∈ B)
    (m : M) :
    ∃ (X : Type) (_ : TopologicalSpace X) (K : CubeComplex X)
      (_ : MulAction (FundamentalGroup M m) X),
      K.IsCATZero ∧ K.IsCubicalAction (FundamentalGroup M m) ∧
        IsCancelSMul (FundamentalGroup M m) X ∧
        CompactSpace (MulAction.orbitRel.Quotient (FundamentalGroup M m) X) := by
  obtain ⟨D, hD⟩ := S.exists_dist_orbit_le basePoint
  have hcov : ∀ x, ∃ g ∈ S.Γ, g x ∈ closedBall basePoint D := fun x => by
    obtain ⟨g, hg⟩ := hD x
    refine ⟨(g : UpperHalfSpace ≃ᵢ UpperHalfSpace)⁻¹, S.Γ.inv_mem g.2, ?_⟩
    rw [mem_closedBall, ← (g : UpperHalfSpace ≃ᵢ UpperHalfSpace).dist_eq,
      IsometryEquiv.apply_inv_self]
    exact hg
  have hdisc : ∀ R, {f : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      f ∈ S.Γ ∧ dist basePoint (f basePoint) ≤ R}.Finite := fun R =>
    ((S.finite_dist_orbit_le basePoint R).image Subtype.val).subset
      fun f hf => ⟨⟨f, hf.1⟩, hf.2, rfl⟩
  obtain ⟨W⟩ := exists_wallSystem (isCompact_closedBall basePoint D) hcov hdisc
    (fun ξ η hne => by
      obtain ⟨p, rfl⟩ := toIdealSphere.surjective ξ
      obtain ⟨q, rfl⟩ := toIdealSphere.surjective η
      obtain ⟨H, hH, hJ, hp, hq, hpq, B, hB, hgeo⟩ := hsep p q fun e => hne (congrArg _ e)
      obtain ⟨U, hU, hc, hc', hfr, hpU, hqU⟩ := exists_jordan_wall hJ hp hq hpq
      refine ⟨U, hU, isCocompactWall_of_geodesics hU hc hc' hH
        (fun g hg => by rw [hfr]; exact image_idealHomeo_limitSet hg) hB
        (fun y hy => hgeo y ?_), hpU, hqU⟩
      rw [hfr] at hy
      obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab⟩ := hy
      exact ⟨a, ha, b, hb, hab⟩)
  have htf : ∀ g : S.Γ, g ≠ 1 → ¬IsOfFinOrder g := fun g hg hfin => by
    obtain ⟨k, hk, hgk⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
    exact S.pow_ne_one hg hk.ne' hgk
  obtain ⟨X, _, C, _, hC, hcub, hfree, -, hcpt⟩ :=
    exists_cubulation W (isCompact_closedBall basePoint D) hcov hdisc htf
  obtain ⟨a, ha, hfree', hcpt'⟩ := exists_action_of_mulEquiv
    (S.nonempty_mulEquiv_fundamentalGroup m).some hcub
  exact ⟨X, inferInstance, C, a, hC, ha, hfree', hcpt'⟩

end SurfaceSubgroups.Walls
