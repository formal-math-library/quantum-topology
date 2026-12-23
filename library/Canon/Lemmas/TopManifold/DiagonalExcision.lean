/-
Excision for the classes of the diagonal of a manifold with boundary.
-/
import Canon.Lemmas.RelativeCohomology.Excision
import Canon.Lemmas.TopManifold.BoundaryCollar
import Canon.TopManifold.Orientation

/-!
# Excision at the diagonal of a manifold with boundary

Let `W` be a manifold with boundary and `M` its interior.  The cohomology of `M × W` relative to
the pairs of different points is that of `M × M`: the points of `M × ∂W` are pairs of different
points and can be cut out.

* `TopManifold.bijective_map_offDiagonal`.
-/

universe v w

open AlgebraicTopology

namespace TopManifold

/-- **Excision at the diagonal.**  For the interior `M` of a manifold `W` the inclusion of `M × M`
in `M × W` is bijective on the cohomology relative to the pairs of different points. -/
theorem bijective_map_offDiagonal {W : Type} [TopologicalSpace W] {d : ℕ} [NeZero d]
    (hW : IsTopologicalManifold d W) (R : Type w) [CommRing R] (A : Type v) [AddCommGroup A]
    [Module R A] (n : ℕ)
    (hm : Set.MapsTo (ContinuousMap.prodMap (ContinuousMap.id (manifoldInterior d W))
        (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldInterior d W, W)))
      (Set.diagonal (manifoldInterior d W))ᶜ {p | (p.1 : W) ≠ p.2}) :
    Function.Bijective (relativeCohomology.map R A n _ hm) := by
  have : T2Space W := hW.2.1
  have hB : IsClosed (boundary d W) :=
    isClosed_boundary_of_forall_exists_chart fun x => hW.exists_halfSpace_chart x
  have hV : IsOpen {p : manifoldInterior d W × W | (p.1 : W) ≠ p.2} :=
    isOpen_ne_fun (continuous_subtype_val.comp continuous_fst) continuous_snd
  let ι : C(manifoldInterior d W × manifoldInterior d W, manifoldInterior d W × W) :=
    ContinuousMap.prodMap (ContinuousMap.id (manifoldInterior d W))
      (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldInterior d W, W))
  have hι : Topology.IsEmbedding ι :=
    Topology.IsEmbedding.id.prodMap Topology.IsEmbedding.subtypeVal
  have hr : IsOpen (Set.range ι) := by
    have h : Set.range ι = Prod.snd ⁻¹' (boundary d W)ᶜ := by
      ext p
      constructor
      · rintro ⟨q, rfl⟩
        exact q.2.2
      · exact fun hp => ⟨(p.1, ⟨p.2, hp⟩), rfl⟩
    rw [h]
    exact hB.isOpen_compl.preimage continuous_snd
  have hD : (Set.diagonal (manifoldInterior d W))ᶜ = ι ⁻¹' {p | (p.1 : W) ≠ p.2} := by
    ext p
    exact not_congr Subtype.ext_iff
  revert hm
  rw [hD]
  intro hm
  refine relativeCohomology.bijective_map_excision R A ι hι _ ?_ n hm
  rw [hr.interior_eq, hV.interior_eq, Set.eq_univ_iff_forall]
  intro p
  by_cases h : (p.1 : W) = p.2
  · exact Or.inl ⟨(p.1, p.1), Prod.ext rfl h⟩
  · exact Or.inr h

end TopManifold
