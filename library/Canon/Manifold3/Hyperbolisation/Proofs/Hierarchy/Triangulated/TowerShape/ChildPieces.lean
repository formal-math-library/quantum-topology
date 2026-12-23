/-
The parts of the new cusp part from models of a cut cusp component.
-/
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerShape.ChildInjective
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerShape.CutPiece

/-!
# Parts of the cusp part after a cut, from models

If a component of the old cusp part cut along the rim has a model in which the rim and the old
frontier are a thin set, each new component over it is a part of that model, with the new sides and
the new frontier where the model has them.  It is injective in the old cusp part when its part of
the model is injective in the old component.

## Main definitions and results

* `Manifold3.Hyperbolisation.IsChildShape A' C L S y`: the shape of the new component at a point.
* `Manifold3.Hyperbolisation.rimPieces C S K`: the pieces of the rim in a part of the boundary.
* `Manifold3.Hyperbolisation.exists_child_of_model`: new components from a model.
* `Manifold3.Hyperbolisation.false_of_lift`: an arc of the rim has no ends on one lifted side.

This file contains an auxiliary definition and lemmas only.
-/

noncomputable section

open Set Function Topology Filter Geometry Geometry.SimplicialComplex TopManifold Canon
open scoped unitInterval

namespace Manifold3.Hyperbolisation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {A S C L P H : Set E}
  {A' : Set (E × ℝ)}

omit [NormedSpace ℝ E] in
/-- The new component at `y` is a torus, an annulus or a rectangle as along a hierarchy, and is
injective in the old cusp part. -/
def IsChildShape (A' : Set (E × ℝ)) (C L S : Set E) (y : E × ℝ) : Prop :=
  let C' := A' ∩ Prod.fst ⁻¹' C
  let L' := A' ∩ Prod.fst ⁻¹' newSides C L S
  let K := connectedComponentIn C' y
  ((Disjoint K (L' ∪ outerBoundary A' C') ∧ Nonempty (Circle × Circle ≃ₜ K)) ∨
    (∃ e : Circle × Icc (-1 : ℝ) 1 ≃ₜ K,
      ∀ z, ((e z : E × ℝ) ∈ L' ↔ |(z.2 : ℝ)| = 1) ∧
        ((e z : E × ℝ) ∈ outerBoundary A' C' ↔ |(z.2 : ℝ)| = 1)) ∨
    ∃ e : Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1 ≃ₜ K,
      ∀ z, ((e z : E × ℝ) ∈ L' ↔ |(z.1 : ℝ)| = 1) ∧
        ((e z : E × ℝ) ∈ outerBoundary A' C' ↔ |(z.1 : ℝ)| = 1 ∨ |(z.2 : ℝ)| = 1)) ∧
  ∀ f : C(K, C), (∀ w, (f w : E) = (w : E × ℝ).1) → ∀ z, Injective (FundamentalGroup.map f z)

omit [NormedSpace ℝ E] in
/-- The pieces of the rim in the cusps that meet a set. -/
def rimPieces (C S K : Set E) {A : Set E} : Set (Set A) :=
  {Γ | ∃ z ∈ (Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' C : Set A), (z : E) ∈ K ∧
    Γ = connectedComponentIn (Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' C) z}

/-- A cut map moved along a homeomorphism. -/
theorem IsCutMap.homeomorph_comp {N M K : Type*} [TopologicalSpace N] [TopologicalSpace M]
    [TopologicalSpace K] {g : N → M} {R : Set K} (φ : M ≃ₜ K) (hg : IsCutMap g (φ ⁻¹' R)) :
    IsCutMap (φ ∘ g) R where
  continuous := φ.continuous.comp hg.continuous
  surjective := φ.surjective.comp hg.surjective
  injOn x hx y hy h := hg.injOn hx hy (φ.injective h)
  pair r hr := by
    obtain ⟨a, b, hab, h⟩ := hg.pair (φ.symm r) (show φ (φ.symm r) ∈ R by simpa using hr)
    refine ⟨a, b, hab, ?_⟩
    rw [← h]
    ext x
    simp [φ.eq_symm_apply]

omit [NormedSpace ℝ E] in
/-- The new sides are the old ones and the pieces of the rim that miss them. -/
theorem mem_newSides_iff (hS : S ⊆ A) {z : A} :
    (z : E) ∈ newSides C L S ↔ (z : E) ∈ L ∨
      z ∈ (Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' C : Set A) ∧
        ∀ w ∈ connectedComponentIn (Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' C : Set A) z,
          (w : E) ∉ L := by
  refine or_congr Iff.rfl (and_congr_right fun hz => ?_)
  have himg : Subtype.val ''
      connectedComponentIn (Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' C : Set A) z =
      connectedComponentIn (S ∩ C) z := by
    refine Subset.antisymm ((isPreconnected_connectedComponentIn.image _
      continuous_subtype_val.continuousOn).subset_connectedComponentIn
      ⟨z, mem_connectedComponentIn hz, rfl⟩
      (image_subset_iff.2 (connectedComponentIn_subset _ _))) fun w hw => ?_
    have hwA : w ∈ A := hS (connectedComponentIn_subset _ _ hw).1
    refine ⟨⟨w, hwA⟩, ?_, rfl⟩
    have hsub : connectedComponentIn (S ∩ C) (z : E) ⊆ range (Subtype.val : A → E) := fun v hv =>
      ⟨⟨v, hS (connectedComponentIn_subset _ _ hv).1⟩, rfl⟩
    have hzc : (z : E) ∈ connectedComponentIn (S ∩ C) z := mem_connectedComponentIn hz
    refine (IsPreconnected.subset_connectedComponentIn (x := z) ?_ hzc
      (preimage_mono (f := (Subtype.val : A → E)) (connectedComponentIn_subset _ _)))
      (show (⟨w, hwA⟩ : A) ∈ Subtype.val ⁻¹' connectedComponentIn (S ∩ C) (z : E) from hw)
    refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    rw [image_preimage_eq_of_subset hsub]
    exact isPreconnected_connectedComponentIn
  rw [← himg, disjoint_left]
  exact ⟨fun h w hw => h ⟨w, hw, rfl⟩, fun h => by rintro _ ⟨w, hw, rfl⟩; exact h w hw⟩

omit [NormedSpace ℝ E] in
/-- A component is injective in the set on fundamental groups. -/
theorem injective_map_of_component {Q : Type*} [TopologicalSpace Q] {x : E} (g : C(Q, C))
    (g' : C(Q, connectedComponentIn C x)) (hg : ∀ q, (g q : E) = g' q) (z : Q)
    (hinj : Injective (FundamentalGroup.map g' z)) : Injective (FundamentalGroup.map g z) := by
  rw [fundamentalGroup_map_injective_iff] at hinj ⊢
  intro γ hγ
  induction γ using Path.Homotopic.Quotient.ind with | mk l => ?_
  obtain ⟨F⟩ := Path.Homotopic.Quotient.exact hγ
  refine hinj _ (Quotient.sound ⟨?_⟩)
  have hmem : ∀ v, (F v : E) ∈ connectedComponentIn C x := fun v => by
    have h0 : (F (0, 0) : E) ∈ connectedComponentIn C x := by
      rw [F.apply_zero]
      show (g (l 0) : E) ∈ _
      rw [hg]
      exact (g' (l 0)).2
    rw [connectedComponentIn_eq h0]
    exact (isPreconnected_range
      (continuous_subtype_val.comp F.continuous)).subset_connectedComponentIn
      ⟨(0, 0), rfl⟩ (range_subset_iff.2 fun w => (F w).2) ⟨v, rfl⟩
  exact
    { toFun := fun v => ⟨F v, hmem v⟩
      continuous_toFun := (continuous_subtype_val.comp F.continuous).subtype_mk _
      map_zero_left := fun t => Subtype.ext <| by
        show (F (0, t) : E) = g' (l t)
        rw [F.apply_zero]
        exact hg (l t)
      map_one_left := fun t => Subtype.ext <| by
        show (F (1, t) : E) = g' z
        rw [F.apply_one]
        exact hg z
      prop' := fun s t ht => Subtype.ext <| by
        show (F (s, t) : E) = g' (l t)
        rw [F.eq_fst s ht]
        exact hg (l t) }

omit [NormedSpace ℝ E] in
/-- **An arc of the rim has no lift with both ends on one lifted side.** -/
theorem false_of_lift {W M : Type} [TopologicalSpace W] {p : W → A}
    (hW : Canon.IsUniversalCover p) [TopologicalSpace M] [SimplyConnectedSpace M]
    [LocallyPathConnectedSpace M] (F : C(M, A)) (d : C(I, M)) (c : C(I, A))
    (hcd : ∀ t, F (d t) = c t)
    (hc : ∀ g : C(I, W), (∀ t, p (g t) = c t) →
      g 1 ∉ connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' L)) (g 0))
    {s : Set M} (hs : IsPreconnected s) (h0 : d 0 ∈ s) (h1 : d 1 ∈ s)
    (hsL : ∀ m ∈ s, (F m : E) ∈ L) : False := by
  obtain ⟨w, hw⟩ := hW.surjective (F (d 0))
  obtain ⟨G, ⟨-, hG⟩, -⟩ := hW.isCoveringMap.existsUnique_continuousMap_lifts F (d 0) w hw
  refine hc (G.comp d) (fun t => (congrFun hG (d t)).trans (hcd t)) ?_
  have hsub : G '' s ⊆ p ⁻¹' (Subtype.val ⁻¹' L) := by
    rintro _ ⟨m, hm, rfl⟩
    show (p (G m) : E) ∈ L
    rw [show p (G m) = F m from congrFun hG m]
    exact hsL m hm
  exact (hs.image G G.continuous.continuousOn).subset_connectedComponentIn (mem_image_of_mem G h0)
    hsub (mem_image_of_mem G h1)

variable (hl : IsTowerLevel A C L P) (hband : IsPolyhedralBand A S H) (h : IsBandCut A S A')
  (hn : IsNormalCut A C L S) {W : Type} [TopologicalSpace W] {p : W → A}
  (hW : Canon.IsUniversalCover p)
include hl hband hn hW

/-- The pieces of the rim in a component are arcs with their ends on the sides or circles off
them. -/
theorem rim_cases {z : A} (hz : z ∈ (Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' C : Set A)) :
    (∃ c : C(I, A), Injective c ∧
        range c = connectedComponentIn (Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' C) z ∧
        (∀ t, (c t : E) ∈ L ↔ t = 0 ∨ t = 1) ∧
        ∀ g : C(I, W), (∀ t, p (g t) = c t) →
          g 1 ∉ connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' L)) (g 0)) ∨
    ∃ e : C(Circle, A), IsEmbedding e ∧
        range e = connectedComponentIn (Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' C) z ∧
        (∀ u, (e u : E) ∉ L) ∧ ¬ e.Nullhomotopic := by
  have : CompactSpace A := isCompact_iff_compactSpace.1
    (GluingSpines.isCompact_of_isCompactPolyhedron hl.isCompactPolyhedron)
  have hSc : IsClosed S :=
    (GluingSpines.isCompact_of_isCompactPolyhedron hband.surface_isCompactPolyhedron).isClosed
  rcases hn.rim_piece_cases hl.cusp_subset
    (GluingSpines.isCompact_of_isCompactPolyhedron hl.cusp).isClosed
    (hSc.preimage continuous_subtype_val) hband.witness.1
    (hband.witness.1.isTopologicalManifold hl.isManifold) hW hz with
    hc | ⟨e, he, her, -, heL, hnull⟩
  exacts [Or.inl hc, Or.inr ⟨e, he, her, heL, hnull⟩]

omit [NormedSpace ℝ E] hl hn hband hW in
/-- A piece of the rim lies in the component it meets. -/
theorem rimPiece_subset {x : E} {Γ : Set A} (hΓ : Γ ∈ rimPieces C S (connectedComponentIn C x))
    {r : A} (hr : r ∈ Γ) :
    (r : E) ∈ connectedComponentIn C x ∧ (r : E) ∈ S ∧
      Γ = connectedComponentIn (Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' C) r := by
  obtain ⟨z, hz, hzK, rfl⟩ := hΓ
  refine ⟨?_, (connectedComponentIn_subset _ _ hr).1, connectedComponentIn_eq hr⟩
  rw [connectedComponentIn_eq hzK]
  exact (isPreconnected_connectedComponentIn.image _
    continuous_subtype_val.continuousOn).subset_connectedComponentIn
    ⟨z, mem_connectedComponentIn hz, rfl⟩
    (image_subset_iff.2 fun w hw => (connectedComponentIn_subset _ _ hw).2) ⟨r, hr, rfl⟩

omit [NormedSpace ℝ E] hl hband hn hW in
/-- Different pieces are disjoint. -/
theorem disjoint_rimPieces {K : Set E} {Γ Γ' : Set A} (hΓ : Γ ∈ rimPieces C S K)
    (hΓ' : Γ' ∈ rimPieces C S K) (hne : Γ ≠ Γ') : Disjoint Γ Γ' := by
  obtain ⟨z, -, -, rfl⟩ := hΓ
  obtain ⟨z', -, -, rfl⟩ := hΓ'
  exact disjoint_left.2 fun r hr hr' =>
    hne ((connectedComponentIn_eq hr).trans (connectedComponentIn_eq hr').symm)

variable (hfin : (L ∩ S).Finite)
include hfin

/-- There are finitely many pieces. -/
theorem finite_rimPieces (K : Set E) : (rimPieces C S K : Set (Set A)).Finite := by
  have : CompactSpace A := isCompact_iff_compactSpace.1
    (GluingSpines.isCompact_of_isCompactPolyhedron hl.isCompactPolyhedron)
  have hSc : IsClosed S :=
    (GluingSpines.isCompact_of_isCompactPolyhedron hband.surface_isCompactPolyhedron).isClosed
  refine (hn.finite_rim_pieces hl.cusp_subset
    (GluingSpines.isCompact_of_isCompactPolyhedron hl.cusp).isClosed
    (hSc.preimage continuous_subtype_val) hband.witness.1
    (hband.witness.1.isTopologicalManifold hl.isManifold) hfin hW).subset ?_
  rintro Γ ⟨z, hz, -, rfl⟩
  exact ⟨z, hz, rfl⟩

omit hfin

variable (hconn : IsConnected A)
include h hconn

/-- **A new component from a model** of the cut old component. -/
theorem exists_child_of_model {N κ : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ConnectedSpace N] [Finite κ] {B B₁ : Set N} (hB : IsThin B) {y : E × ℝ}
    (hy : y ∈ A' ∩ Prod.fst ⁻¹' C) {f : (Σ _ : κ, N) → ↥(connectedComponentIn C y.1)}
    (hf : IsCutMap f (Subtype.val ⁻¹' S))
    (hside : ∀ z, (f z : E) ∈ newSides C L S ↔ z.2 ∈ B₁)
    (hrim : ∀ z, ((f z : E) ∈ S ∨ (f z : E) ∈ outerBoundary A C) ↔ z.2 ∈ B)
    (hinj : ∀ k m, Injective (FundamentalGroup.map
      ⟨fun n => f ⟨k, n⟩, hf.continuous.comp continuous_sigmaMk⟩ m)) :
    (∃ e : N ≃ₜ ↥(connectedComponentIn (A' ∩ Prod.fst ⁻¹' C) y), ∀ m,
      ((e m : E × ℝ) ∈ A' ∩ Prod.fst ⁻¹' newSides C L S ↔ m ∈ B₁) ∧
        ((e m : E × ℝ) ∈ outerBoundary A' (A' ∩ Prod.fst ⁻¹' C) ↔ m ∈ B)) ∧
    ∀ g : C(connectedComponentIn (A' ∩ Prod.fst ⁻¹' C) y, C),
      (∀ w, (g w : E) = (w : E × ℝ).1) → ∀ z, Injective (FundamentalGroup.map g z) := by
  obtain ⟨k, e, he⟩ := h.exists_child_homeomorph hl hconn hband hn hW hB hy hf
    fun z hz => (hrim z).1 (Or.inl hz)
  have hmem : ∀ m, (e m : E × ℝ) ∈ A' ∩ Prod.fst ⁻¹' C := fun m =>
    connectedComponentIn_subset _ _ (e m).2
  refine ⟨⟨e, fun m => ⟨?_, ?_⟩⟩, fun g hg z => ?_⟩
  · rw [mem_inter_iff, mem_preimage, he, hside]
    exact and_iff_right (hmem m).1
  · rw [h.mem_outerBoundary_child_iff hl hband (hmem m), he]
    exact hrim ⟨k, m⟩
  obtain ⟨m, rfl⟩ := e.surjective z
  have hcomp : Injective (FundamentalGroup.map (g.comp (e : C(N, _))) m) :=
    injective_map_of_component (g.comp (e : C(N, _)))
      ⟨fun n => f ⟨k, n⟩, hf.continuous.comp continuous_sigmaMk⟩
      (fun n => (hg (e n)).trans (he n)) m (hinj k m)
  have hs := (FundamentalGroup.map_homeomorph_bijective e m).2
  intro a b hab
  obtain ⟨a, rfl⟩ := hs a
  obtain ⟨b, rfl⟩ := hs b
  refine congrArg _ (hcomp ?_)
  rw [FundamentalGroup.map_comp_apply, FundamentalGroup.map_comp_apply]
  exact hab

end Manifold3.Hyperbolisation
