/-
Strips beside a cut of a level of a tower.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.BallEuler
import Canon.Bridge.Proofs.Manifold3.Pattern.CuspStrips
import Canon.Lemmas.Manifold3.SurfaceSetting
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.CuspChart
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.CutHeight
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.PolyhedralBand
import Canon.Other.Proofs.Lemmas.Manifold.PL.TriangleCircleMap

/-!
# Strips beside a cut of a level

If the surface of a band in a level meets each lifted cusp component once, in lines between the
sides or off them, with the rest of its rim essential, then by the shape of the level a kept
component beside a piece is seen there as a normal cut asks: whole, or between two strips' borders.

## Main results

* `Manifold3.Hyperbolisation.IsTowerShape.exists_cuspPlane`: coordinates on a kept component.
* `Manifold3.Hyperbolisation.IsTowerShape.strips`: the condition on strips of a normal cut.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Function Topology Geometry Geometry.SimplicialComplex TopManifold Canon
open scoped Pointwise

namespace Manifold3.Hyperbolisation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {A C L P : Set E}

omit [NormedSpace ℝ E] in
/-- The closure of the boundary outside the cusp part, in the level. -/
theorem preimage_outerBoundary :
    (Subtype.val ⁻¹' outerBoundary A C : Set A) =
      closure (boundary 3 A \ Subtype.val ⁻¹' C) := by
  rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, image_sdiff_preimage]
  rfl

/-- **Coordinates on a kept lifted cusp component**, a plane or a strip. -/
theorem IsTowerShape.exists_cuspPlane (h : IsTowerLevel A C L P) (hs : IsTowerShape A C L)
    {W : Type} [TopologicalSpace W] {p : W → A} (hp : IsUniversalCover p)
    {g : deckTransformations p} (hg : g ≠ 1) {w : W} (hw : (p w : E) ∈ C)
    (hQ : g • connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' C)) w =
      connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' C)) w) :
    Nonempty (Pattern.CuspPlane p (connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' C)) w)
      (Subtype.val ⁻¹' L) (closure (boundary 3 A \ Subtype.val ⁻¹' C))) := by
  obtain ⟨I, hI, ψ, τ, hinj, hadd, hsurj, hsnd, hequiv, hedge⟩ :=
    hs.exists_cusp_chart h hp hg hw hQ
  let shift : MulAction.stabilizer (deckTransformations p)
      (connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' C)) w) → ℝ × ℝ := fun c => (((τ c).1 : ℝ), ((τ c).2 : ℝ))
  have happly : ∀ (f : ℝ × ℝ →ₗ[ℝ] ℝ) x, f x = x.1 * f (1, 0) + x.2 * f (0, 1) := fun f x => by
    conv_lhs => rw [show x = x.1 • ((1 : ℝ), (0 : ℝ)) + x.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  exact ⟨{
    levels := I
    levels_cases := hI
    chart := ψ
    shift := shift
    shift_injective := fun a b e => hinj <| Prod.ext
      (Int.cast_injective (congrArg Prod.fst e)) (Int.cast_injective (congrArg Prod.snd e))
    shift_mul := fun a b => by simp [shift, hadd]
    shift_snd := fun hne c => by simp [shift, hsnd hne c]
    smul_chart := hequiv
    exists_moved := fun hu f hf => by
      obtain ⟨c₁, hc₁⟩ := hsurj hu (1, 0)
      obtain ⟨c₂, hc₂⟩ := hsurj hu (0, 1)
      by_contra hcon
      push Not at hcon
      have h₁ := hcon c₁
      have h₂ := hcon c₂
      simp only [shift, hc₁, hc₂, Int.cast_one, Int.cast_zero] at h₁ h₂
      exact hf (LinearMap.ext fun x => by simp [happly f x, h₁, h₂])
    isCyclic_kept := fun f hf H hH => by
      have hzero : ∀ c : H, ((τ c.1).1 : ℝ) * f (1, 0) + ((τ c.1).2 : ℝ) * f (0, 1) = 0 := fun c =>
        (happly f (shift c.1)).symm.trans (hH c.1 c.2)
      have hhom : ∀ π : ℤ × ℤ →+ ℤ, (∀ a b : H, π (τ a.1) = π (τ b.1) → a = b) → IsCyclic H :=
        fun π hπ => isCyclic_of_injective (f := (MonoidHom.mk'
          (fun c : H => Multiplicative.ofAdd (π (τ c.1))) fun a b => by
            simp [hadd, ofAdd_add] : H →* Multiplicative ℤ)) fun a b e => hπ a b e
      have hext : ∀ {a b : H}, (τ a.1).1 = (τ b.1).1 → (τ a.1).2 = (τ b.1).2 → a = b :=
        fun h1 h2 => Subtype.ext (hinj (Prod.ext h1 h2))
      by_cases h10 : f (1, 0) = 0
      · have h01 : f (0, 1) ≠ 0 := fun h01 => hf (LinearMap.ext fun x => by
          simp [happly f x, h10, h01])
        have h2 : ∀ c : H, (τ c.1).2 = 0 := fun c => by
          have := hzero c
          rw [h10, mul_zero, zero_add] at this
          exact_mod_cast (mul_eq_zero.1 this).resolve_right h01
        exact hhom (AddMonoidHom.fst ℤ ℤ) fun a b e => hext e ((h2 a).trans (h2 b).symm)
      · refine hhom (AddMonoidHom.snd ℤ ℤ) fun a b e => hext ?_ e
        have e' : ((τ a.1).2 : ℝ) = (τ b.1).2 := by exact_mod_cast e
        have := hzero a
        rw [e'] at this
        exact_mod_cast mul_right_cancel₀ h10 (by linarith [hzero b] :
          ((τ a.1).1 : ℝ) * f (1, 0) = (τ b.1).1 * f (1, 0))
    mem_side := fun x => (hedge x).1
    mem_outer := fun x => by
      rw [← preimage_outerBoundary]
      exact (hedge x).2 }⟩

omit [NormedSpace ℝ E] in
/-- The sides after a cut, in the level. -/
theorem preimage_newSides {S : Set E} (hSA : S ⊆ A) :
    (Subtype.val ⁻¹' newSides C L S : Set A) = Subtype.val ⁻¹' L ∪
      {x ∈ Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' C | Disjoint
        (connectedComponentIn (Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' C) x) (Subtype.val ⁻¹' L)} := by
  refine congrArg ((Subtype.val ⁻¹' L : Set A) ∪ ·) (Set.ext fun x => ?_)
  refine and_congr_right fun hx => ?_
  rw [← preimage_inter, ← Pattern.image_connectedComponentIn_preimage IsEmbedding.subtypeVal
    (s := S ∩ C) (by rw [Subtype.range_coe]; exact inter_subset_left.trans hSA) hx,
    disjoint_image_left]

/-- A compact polyhedron in a level is locally path connected there. -/
private theorem locallyPathConnectedSpace_preimage {B : Set E} (hB : IsCompactPolyhedron B)
    (hBA : B ⊆ A) : LocallyPathConnectedSpace ↥(Subtype.val ⁻¹' B : Set A) := by
  classical
  obtain ⟨K, hK, rfl⟩ := hB
  have : LocallyPathConnectedSpace ↥K.space := by
    have := Canon.locallyPathConnectedSpace_biUnion_convexHull hK.toFinset
    rwa [show (⋃ t ∈ hK.toFinset, convexHull ℝ (t : Set E)) = K.space by
      simp only [Finite.mem_toFinset]; rfl] at this
  let e : ↥(Subtype.val ⁻¹' K.space : Set A) ≃ₜ K.space :=
    { toFun := fun a => ⟨a.1.1, a.2⟩
      invFun := fun z => ⟨⟨z, hBA z.2⟩, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact locallyPathConnectedSpace_of_isLocalHomeomorph e.isLocalHomeomorph

variable [FiniteDimensional ℝ E]

/-- **The condition on strips of a normal cut.**  If the surface leaves the cusp part only at sides,
meets each lifted component once, between sides or off them, and its rim is essential, then a
component that a nontrivial element keeps with a piece beside it lies in the closure of the piece
or is seen there between two new sides that are kept by what keeps both, a cyclic group. -/
theorem IsTowerShape.strips (h : IsTowerLevel A C L P) (hs : IsTowerShape A C L) {S H : Set E}
    (hb : IsPolyhedralBand A S H) (hfront : S ∩ C ∩ outerBoundary A C ⊆ L)
    (honce : ∀ (W : Type) [TopologicalSpace W] (p : W → A), IsUniversalCover p →
      ∀ u v : W, IsPreconnected (connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)) u ∩
        connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' C)) v))
    (hspan : ∀ (W : Type) [TopologicalSpace W] (p : W → A), IsUniversalCover p →
      ∀ w ∈ p ⁻¹' (Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' C),
        Disjoint (connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' C)) w)
            (p ⁻¹' (Subtype.val ⁻¹' L ∪ closure (boundary 3 A \ Subtype.val ⁻¹' C))) ∨
          ∃ a b, connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' C)) w ∩
                p ⁻¹' (Subtype.val ⁻¹' L) = {a, b} ∧
            connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' L)) a ≠
              connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' L)) b)
    (hess : ∀ e : C(Circle, ↥(boundary 3 A)), IsEmbedding e → (∀ u, ((e u : A) : E) ∈ S) →
      ¬ e.Nullhomotopic) :
    ∀ (W : Type) [TopologicalSpace W] (p : W → A), IsUniversalCover p →
    ∀ g : deckTransformations p, g ≠ 1 → ∀ v w : W, (p v : E) ∉ S → (p w : E) ∈ C →
      w ∈ closure (connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)ᶜ) v) →
      g • connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)ᶜ) v =
        connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)ᶜ) v →
      g • connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' C)) w =
        connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' C)) w →
      let Q := connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' C)) w
      let R := connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)ᶜ) v
      let s := Q ∩ closure R ∩ p ⁻¹' (Subtype.val ⁻¹' newSides C L S)
      (s = ∅ ∧ Q ⊆ closure R) ∨
        ∃ a ∈ s, ∃ b ∈ s, connectedComponentIn s a ≠ connectedComponentIn s b ∧
          s = connectedComponentIn s a ∪ connectedComponentIn s b ∧
          MulAction.stabilizer (deckTransformations p) R ⊓
              MulAction.stabilizer (deckTransformations p) Q ≤
            MulAction.stabilizer (deckTransformations p) (connectedComponentIn s a) ⊓
              MulAction.stabilizer (deckTransformations p) (connectedComponentIn s b) ∧
          IsCyclic ↥(MulAction.stabilizer (deckTransformations p) R ⊓
              MulAction.stabilizer (deckTransformations p) Q) := by
  intro W _ p hp g hg v w hv hw hcl hgR hgQ
  have hAc := GluingSpines.isCompact_of_isCompactPolyhedron h.isCompactPolyhedron
  have hSA : S ⊆ A := hb.surface_subset.trans hb.subset
  have hCA : C ⊆ A := h.cusp_subset.trans (by rintro _ ⟨a, -, rfl⟩; exact a.2)
  have hSc := GluingSpines.isCompact_of_isCompactPolyhedron hb.surface_isCompactPolyhedron
  have hCc := GluingSpines.isCompact_of_isCompactPolyhedron h.cusp
  have : CompactSpace A := isCompact_iff_compactSpace.1 hAc
  have := h.isManifold.locallyPathConnectedSpace
  have := locallyPathConnectedSpace_of_isLocalHomeomorph hp.isCoveringMap.isLocalHomeomorph
  have := hp.simplyConnectedSpace
  have : PathConnectedSpace A := hp.surjective.pathConnectedSpace hp.isCoveringMap.continuous
  obtain ⟨c, hc, hc0, -⟩ := hb.exists_collar
  let D : TwoSidedCut A :=
    ⟨Subtype.val ⁻¹' S, c, (hSc.isClosed.preimage continuous_subtype_val).isCompact, hc, hc0⟩
  obtain ⟨χ⟩ := hs.exists_cuspPlane h hp hg hw hgQ
  have hmeets : Pattern.MeetsCusp D p (Subtype.val ⁻¹' C) (Subtype.val ⁻¹' L) :=
    { isManifold := h.isManifold
      surface := hb.witness.1.isTopologicalManifold h.isManifold
      isClosed_cusp := hCc.isClosed.preimage continuous_subtype_val
      cusp_subset := fun x hx => by
        obtain ⟨y, hy, hyx⟩ := h.cusp_subset hx
        exact Subtype.ext hyx ▸ hy
      side_subset := preimage_mono h.sides_subset
      locallyConnected_cusp := by
        have := locallyPathConnectedSpace_preimage h.cusp hCA
        infer_instance
      locallyPathConnected := locallyPathConnectedSpace_preimage
        (CommonTriangulation.isCompactPolyhedron_inter hb.surface_isCompactPolyhedron h.cusp)
        (inter_subset_left.trans hSA)
      rim_frontier := by
        rw [← preimage_outerBoundary]
        exact fun x hx => hfront ⟨hx.1, hx.2⟩
      once := honce W p hp
      span := fun z hz => (hspan W p hp z hz).imp_left fun hd =>
        hd.mono_right (preimage_mono subset_union_left)
      rim_essential := hess }
  rw [preimage_newSides hSA]
  exact hmeets.strips χ hp hg hv hw hcl hgR hgQ

end Manifold3.Hyperbolisation

end
