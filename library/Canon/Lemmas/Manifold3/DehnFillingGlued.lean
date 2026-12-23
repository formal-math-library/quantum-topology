/-
Dehn fillings are the glued spaces of the source.
-/
import Canon.Lemmas.Manifold3.DehnFillingExists
import Canon.Lemmas.Manifold3.DehnFillingManifold

/-!
# Dehn fillings as glued spaces

* `Manifold3.isDehnFilling_iff_exists_gluedSpace`: a space is a Dehn filling of `N` exactly when it
  is homeomorphic to the quotient of the disjoint union of `N` and solid tori in which the boundary
  of each solid torus is identified with a boundary torus of `N`, the meridian with the slope.
* `Manifold3.IsDehnFilling.nonempty_homeomorph_gluedSpace`: every choice of these identifications
  gives a space homeomorphic to the filling.
-/

open Set Metric Topology

namespace Manifold3

open SolidTorusExtension

variable {ι : Type*} [Finite ι] {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]
  {T : ι → Set N} {c : ι → Circle → N}

/-- Gluing maps that attach solid tori to `N` along tori `T i` parametrise these tori: there are
closed embeddings `φ i` of `S¹ × S¹` onto the `T i`, with the slopes `c i` as first circles, such
that the boundary point `(u, v)` of the `i`-th solid torus and the point `φ i (u, v)` of `N` are the
same point of the glued space. -/
theorem IsDehnFillingGluing.exists_parametrisation {j : N → M}
    {g : ι → closedBall (0 : ℂ) 1 × Circle → M} (h : IsDehnFillingGluing j g T c) :
    ∃ φ : ι → Circle × Circle → N, (∀ i, IsClosedEmbedding (φ i)) ∧ (∀ i, range (φ i) = T i) ∧
      (∀ i u, φ i (u, 1) = c i u) ∧ ∀ i p, j (φ i p) = g i (torusToSolidTorus p) := by
  have hr : ∀ i, range (g i ∘ torusToSolidTorus) = j '' T i := fun i => by
    rw [range_comp, range_torusToSolidTorus, h.2.2.2.2.2.1 i]
  choose a ha using fun i => exists_homeomorph_of_range_eq_image
    ((h.2.1 i).isEmbedding.comp isEmbedding_torusToSolidTorus) h.1.isEmbedding (hr i)
  refine ⟨fun i p => a i p, fun i => (h.isClosed_torus i).isClosedEmbedding_subtypeVal.comp
    (a i).isClosedEmbedding, fun i => ?_, fun i u => ?_, ha⟩
  · exact ((a i).surjective.range_comp Subtype.val).trans Subtype.range_coe
  · exact h.1.injective ((ha i (u, 1)).trans (h.2.2.2.2.2.2 i u))

/-- Independence of the parametrisations: let `φ i` be closed embeddings of `S¹ × S¹` onto the tori
`T i` along which `N` is filled, with the slopes `c i` as first circles. Then every Dehn filling is
homeomorphic to the disjoint union of `N` and solid tori `D² × S¹` with each boundary point
`(u, v)` of the `i`-th solid torus identified with `φ i (u, v)`. -/
theorem IsDehnFilling.nonempty_homeomorph_gluedSpace (h : IsDehnFilling N T c M)
    {φ : ι → Circle × Circle → N} (hφ : ∀ i, IsClosedEmbedding (φ i)) (hT : ∀ i, range (φ i) = T i)
    (hc : ∀ i u, φ i (u, 1) = c i u) :
    Nonempty (GluedSpace (fun x : Σ _ : ι, Circle × Circle => φ x.1 x.2)
      (fun x => (⟨x.1, torusToSolidTorus x.2⟩ : Σ _ : ι, closedBall (0 : ℂ) 1 × Circle)) ≃ₜ M) := by
  obtain rfl : (fun i => range (φ i)) = T := funext hT
  obtain rfl : (fun i u => φ i (u, 1)) = c := funext fun i => funext (hc i)
  obtain ⟨-, -, j, g, hg⟩ := h
  obtain ⟨e, -⟩ :=
    (isDehnFillingGluing_gluedSpace_sigma hφ fun i k => hg.disjoint_torus).exists_homeomorph hg
  exact ⟨e⟩

/-- A Dehn filling is a quotient of a disjoint union: a space `M` is obtained from `N` by Dehn
filling along the `T i` with the slopes `c i` if and only if `N` is a 3-manifold, the `T i` are
components of its boundary, and there are homeomorphisms `φ i` of the torus `S¹ × S¹` onto the
`T i`, pairwise disjoint and with `φ i (u, 1) = c i u`, such that `M` is homeomorphic to the
disjoint union of `N` and solid tori `D² × S¹` with each boundary point `(u, v)` of the `i`-th
solid torus identified with `φ i (u, v)`. -/
theorem isDehnFilling_iff_exists_gluedSpace :
    IsDehnFilling N T c M ↔ TopManifold.IsTopologicalManifold 3 N ∧
      (∀ i, ∃ x ∈ TopManifold.boundary 3 N,
        T i = connectedComponentIn (TopManifold.boundary 3 N) x) ∧
      (∀ i k, i ≠ k → Disjoint (T i) (T k)) ∧
      ∃ φ : ι → Circle × Circle → N, (∀ i, IsClosedEmbedding (φ i)) ∧ (∀ i, range (φ i) = T i) ∧
        (∀ i u, φ i (u, 1) = c i u) ∧
        Nonempty (GluedSpace (fun x : Σ _ : ι, Circle × Circle => φ x.1 x.2)
          (fun x => (⟨x.1, torusToSolidTorus x.2⟩ :
            Σ _ : ι, closedBall (0 : ℂ) 1 × Circle)) ≃ₜ M) := by
  constructor
  · intro h
    obtain ⟨hN, hT, j, g, hg⟩ := id h
    obtain ⟨φ, hφ, hr, hc, -⟩ := hg.exists_parametrisation
    exact ⟨hN, hT, fun i k => hg.disjoint_torus, φ, hφ, hr, hc,
      h.nonempty_homeomorph_gluedSpace hφ hr hc⟩
  · rintro ⟨hN, hT, hd, φ, hφ, hr, hc, ⟨e⟩⟩
    obtain rfl : (fun i => range (φ i)) = T := funext hr
    obtain rfl : (fun i u => φ i (u, 1)) = c := funext fun i => funext (hc i)
    exact IsDehnFilling.of_homeomorph_right e
      ((isDehnFillingGluing_gluedSpace_sigma hφ hd).isDehnFilling hN hT)

end Manifold3
