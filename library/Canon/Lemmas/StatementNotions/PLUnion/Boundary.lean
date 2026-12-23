/-
The boundary of two manifolds glued along a part of their boundaries.
-/
import Canon.Lemmas.StatementNotions.PLBoundaryConditions.Boundary
import Canon.Lemmas.StatementNotions.PLTopology.GluingOfCover
import Canon.Lemmas.StatementNotions.PLUnion.Sets
import Canon.StatementNotions.PLUnion

/-!
# The boundary of a glued manifold

If `W` is `M` and `M'` glued along `Y`, then the boundary of `W` consists of the rests of the
boundaries of `M` and of `M'`.

## Main results

* `PLBlob.GluedAlong.mem_range_incl`: the boundary points of the glued manifold.
-/

open Set Topology PLTopology

noncomputable section

namespace PLBlob

variable {k : ℕ} {M M' W : Manifold (k + 1)} {Y : Manifold k}

/-- The rest of the boundary, in a space in which the manifold is embedded. -/
theorem BoundaryPart.image_rest_eq (p : BoundaryPart M Y) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {Q : Set V} {u : M → Q} (hu : IsPL u)
    (hui : Function.Injective u) : Subtype.val '' range (u ∘ M.incl ∘ p.restIncl) =
      closure (boundarySet (k + 1) (Subtype.val '' range u) \
        Subtype.val '' range (u ∘ M.incl ∘ p.incl)) := by
  have hf : IsClosedEmbedding fun b : M.boundary => (u (M.incl b)).1 :=
    (continuous_subtype_val.comp (hu.comp M.isPL_incl).continuous).isClosedEmbedding
      (Subtype.val_injective.comp (hui.comp M.incl_injective))
  have h1 : boundarySet (k + 1) (Subtype.val '' range u) =
      range fun b : M.boundary => (u (M.incl b)).1 := by
    ext z
    constructor
    · intro hz
      obtain ⟨-, ⟨x, rfl⟩, rfl⟩ := boundarySet_subset _ hz
      exact ⟨⟨x.1, (mem_rimSet_image (k := k + 1) hu hui).1 hz⟩, rfl⟩
    · rintro ⟨b, rfl⟩
      exact (mem_rimSet_image (k := k + 1) hu hui (x := M.incl b)).2 b.2
  have h2 (T : Type) (g : T → M.boundary) : Subtype.val '' range (u ∘ M.incl ∘ g) =
      (fun b : M.boundary => (u (M.incl b)).1) '' range g := by
    rw [← range_comp, ← range_comp]
    rfl
  rw [h1, h2, h2, p.range_restIncl, ← hf.closure_image_eq,
    image_compl_eq_range_sdiff_image hf.injective]

namespace GluedAlong

variable (G : GluedAlong M M' Y W)

/-- The same manifolds, glued in the other order. -/
def symm : GluedAlong M' M Y W where
  left := G.right
  right := G.left
  inl := G.inr
  inr := G.inl
  isPL_inl := G.isPL_inr
  isPL_inr := G.isPL_inl
  inl_injective := G.inr_injective
  inr_injective := G.inl_injective
  mem_or_mem w := (G.mem_or_mem w).symm
  inl_eq_inr_iff x x' := eq_comm.trans ((G.inl_eq_inr_iff x' x).trans (by simp only [and_comm]))

/-- The two manifolds cover the glued one. -/
theorem isCover : IsCover G.inl G.inr G.left.incl G.right.incl :=
  ⟨G.isPL_inl, G.isPL_inr, G.inl_injective, G.inr_injective, G.mem_or_mem, G.left.isPL_incl,
    G.right.isPL_incl, G.left.incl_injective, G.right.incl_injective, G.inl_eq_inr_iff⟩

theorem image_seam_eq : Subtype.val '' range (G.inl ∘ M.incl ∘ G.left.incl) =
    Subtype.val '' range G.inl ∩ Subtype.val '' range G.inr := by
  ext z
  constructor
  · rintro ⟨-, ⟨y, rfl⟩, rfl⟩
    exact ⟨⟨_, mem_range_self _, rfl⟩, _, ⟨_, (G.isCover.apply_eq y).symm⟩, rfl⟩
  · rintro ⟨⟨-, ⟨x, rfl⟩, rfl⟩, -, ⟨x', rfl⟩, h⟩
    obtain ⟨y, rfl, -⟩ := (G.inl_eq_inr_iff x x').1 (Subtype.ext h.symm)
    exact ⟨_, ⟨y, rfl⟩, rfl⟩

/-- The rest of the boundary of a piece, in the glued manifold. -/
theorem image_rest_eq : Subtype.val '' range (G.inl ∘ M.incl ∘ G.left.restIncl) =
    closure (boundarySet (k + 1) (Subtype.val '' range G.inl) \
      (Subtype.val '' range G.inl ∩ Subtype.val '' range G.inr)) :=
  G.image_seam_eq ▸ G.left.image_rest_eq G.isPL_inl G.inl_injective

theorem inter_subset : Subtype.val '' range G.inl ∩ Subtype.val '' range G.inr ⊆
    boundarySet (k + 1) (Subtype.val '' range G.inl) := by
  rw [← image_seam_eq]
  rintro - ⟨-, ⟨y, rfl⟩, rfl⟩
  exact (mem_rimSet_image (k := k + 1) G.isPL_inl G.inl_injective).2 (G.left.incl y).2

/-- The boundary points of a glued manifold. -/
theorem mem_range_incl {w : W} : w ∈ range W.incl ↔
    w ∈ range (G.inl ∘ M.incl ∘ G.left.restIncl) ∨
      w ∈ range (G.inr ∘ M'.incl ∘ G.right.restIncl) := by
  have hW : W.carrier = Subtype.val '' range G.inl ∪ Subtype.val '' range G.inr := by
    have : range G.inl ∪ range G.inr = univ := eq_univ_of_forall G.mem_or_mem
    rw [← image_union, this, image_univ, Subtype.range_coe]
  have hc {X : Manifold (k + 1)} {i : X → W} (hi : IsPL i) :
      IsCompact (Subtype.val '' range i) :=
    (isCompact_range hi.continuous).image continuous_subtype_val
  have hi {X : Manifold k} (i : X → W) :
      w.1 ∈ Subtype.val '' range i ↔ w ∈ range i := Subtype.val_injective.mem_set_image
  have h := isLocallyCube_union_rest (k := k) (fun _ => isLocallyCube_image G.isPL_inl
    G.inl_injective) (hc G.isPL_inl) (fun _ => isLocallyCube_image G.isPL_inr G.inr_injective)
    (hc G.isPL_inr) (G.image_seam_eq ▸ fun _ => isLocallyCube_image
      (G.isPL_inl.comp (M.isPL_incl.comp G.left.isPL_incl))
      (G.inl_injective.comp (M.incl_injective.comp G.left.incl_injective)))
    G.inter_subset (inter_comm _ _ ▸ G.symm.inter_subset)
    (fun _ => isLocallyCube_image (G.isPL_inl.comp (M.isPL_incl.comp G.left.isPL_restIncl))
      (G.inl_injective.comp (M.incl_injective.comp G.left.restIncl_injective)))
    (fun _ => isLocallyCube_image (G.isPL_inr.comp (M'.isPL_incl.comp G.right.isPL_restIncl))
      (G.inr_injective.comp (M'.incl_injective.comp G.right.restIncl_injective)))
    G.image_rest_eq (inter_comm (Subtype.val '' range G.inr) _ ▸ G.symm.image_rest_eq)
    (x := w.1) (hW ▸ w.2)
  rw [← hW] at h
  rw [Manifold.mem_range_incl, ← hi, ← hi]
  exact h.2

end GluedAlong

end PLBlob

end
