/-
Gluings of two manifolds with torus ends along some of their ends.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Basic

/-!
# Gluings along tori

A gluing puts some ends of one manifold onto some ends of another, reversing their coordinates:
the two open pieces meet exactly in these ends.

## Main definitions

* `SeibergWitten.TorsionSide.TorusGluing`
* `SeibergWitten.TorsionSide.TorusGluing.IsLinear`: seams are automorphisms of the torus.

## Main results

* `SeibergWitten.TorsionSide.TorusGluing.isAdmissible_of_comp`
* `SeibergWitten.TorsionSide.TorusGluing.exists_homeomorph_overlap`: the overlap is a disjoint
  union of thickened tori.
-/

open scoped Manifold ContDiff
open Set SingularHomology

noncomputable section

namespace SeibergWitten.TorsionSide

/-- A way in which `M` is glued from `E₁` and `E₂` along tori. -/
structure TorusGluing (E₁ E₂ M : TorusManifold) where
  /-- The embedding of the first factor. -/
  incl₁ : C(E₁.carrier, M.carrier)
  /-- The embedding of the second factor. -/
  incl₂ : C(E₂.carrier, M.carrier)
  /-- The first is open. -/
  isOpenEmbedding_incl₁ : Topology.IsOpenEmbedding incl₁
  /-- The second is open. -/
  isOpenEmbedding_incl₂ : Topology.IsOpenEmbedding incl₂
  /-- The first is smooth, as is its inverse. -/
  isLocalDiffeomorph_incl₁ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ incl₁
  /-- The second is smooth, as is its inverse. -/
  isLocalDiffeomorph_incl₂ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ incl₂
  /-- The first preserves orientation. -/
  preserves_incl₁ : E₁.orientation.Preserves M.orientation incl₁
  /-- The second preserves orientation. -/
  preserves_incl₂ : E₂.orientation.Preserves M.orientation incl₂
  /-- The number of seams. -/
  numSeams : ℕ
  /-- The glued ends of the first factor. -/
  slot₁ : Fin numSeams ↪ Fin E₁.numEnds
  /-- The glued ends of the second factor. -/
  slot₂ : Fin numSeams ↪ Fin E₂.numEnds
  /-- The identifications of the tori. -/
  seamMap : Fin numSeams →
    Torus ≃ₘ^∞⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ Torus
  /-- Glued ends are identified with the coordinate reversed. -/
  incl_seam : ∀ k q t, incl₁ (E₁.torusEnd (slot₁ k) (q, t)) =
    incl₂ (E₂.torusEnd (slot₂ k) (seamMap k q, -t))
  /-- The two pieces cover. -/
  range_union : range incl₁ ∪ range incl₂ = univ
  /-- They meet in the glued ends. -/
  range_inter : range incl₁ ∩ range incl₂ = ⋃ k, incl₁ '' range (E₁.torusEnd (slot₁ k))
  /-- The other ends are those of `M`. -/
  endEquiv : {i // i ∉ range slot₁} ⊕ {i // i ∉ range slot₂} ≃ Fin M.numEnds
  /-- Those of the first factor go to ends of `M`. -/
  incl₁_torusEnd : ∀ i p, incl₁ (E₁.torusEnd i.1 p) = M.torusEnd (endEquiv (Sum.inl i)) p
  /-- Those of the second factor go to ends of `M`. -/
  incl₂_torusEnd : ∀ i p, incl₂ (E₂.torusEnd i.1 p) = M.torusEnd (endEquiv (Sum.inr i)) p

namespace TorusGluing

variable {E₁ E₂ M : TorusManifold} (f : TorusGluing E₁ E₂ M)

/-- A gluing is linear when its tori are identified by automorphisms of the torus. -/
def IsLinear : Prop :=
  ∀ k a b, f.seamMap k (a * b) = f.seamMap k a * f.seamMap k b

/-- The map on homology of the first factor. -/
abbrev inclH₁ : E₁.H →+ M.H :=
  TorusManifold.mapH f.incl₁

/-- The map on homology of the second factor. -/
abbrev inclH₂ : E₂.H →+ M.H :=
  TorusManifold.mapH f.incl₂

/-- **Admissibility and gluing.** -/
theorem isAdmissible_of_comp (α : M.H →+ ℤ) (h₁ : E₁.IsAdmissible (α.comp f.inclH₁))
    (h₂ : E₂.IsAdmissible (α.comp f.inclH₂)) : M.IsAdmissible α := by
  refine ⟨fun h0 => h₁.1 (by rw [h0, AddMonoidHom.zero_comp]), fun j => ?_⟩
  obtain ⟨i | i, rfl⟩ := f.endEquiv.surjective j
  · obtain ⟨c, hc⟩ := h₁.2 i.1
    refine ⟨c, ?_⟩
    rwa [AddMonoidHom.comp_apply, inclH₁, TorusManifold.mapH_classMap,
      ← integralH1.map_comp_apply,
      show f.incl₁.comp (E₁.torus i.1) = M.torus (f.endEquiv (Sum.inl i)) from
        ContinuousMap.ext fun _ => f.incl₁_torusEnd i _] at hc
  · obtain ⟨c, hc⟩ := h₂.2 i.1
    refine ⟨c, ?_⟩
    rwa [AddMonoidHom.comp_apply, inclH₂, TorusManifold.mapH_classMap,
      ← integralH1.map_comp_apply,
      show f.incl₂.comp (E₂.torus i.1) = M.torus (f.endEquiv (Sum.inr i)) from
        ContinuousMap.ext fun _ => f.incl₂_torusEnd i _] at hc

/-- The overlap of the two open pieces is a disjoint union of thickened tori. -/
theorem exists_homeomorph_overlap :
    ∃ e : (Σ _ : Fin f.numSeams, Torus × ℝ) ≃ₜ ↥(range f.incl₁ ∩ range f.incl₂),
      ∀ k p, (e ⟨k, p⟩ : M.carrier) = f.incl₁ (E₁.torusEnd (f.slot₁ k) p) := by
  let g : (Σ _ : Fin f.numSeams, Torus × ℝ) → M.carrier :=
    fun x => f.incl₁ (E₁.torusEnd (f.slot₁ x.1) x.2)
  have hg : Topology.IsOpenEmbedding g := by
    refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_sigma fun k =>
      f.incl₁.continuous.comp (E₁.torusEnd (f.slot₁ k)).continuous) ?_
      (isOpenMap_sigma.2 fun k => (f.isOpenEmbedding_incl₁.comp
        (E₁.isOpenEmbedding_torusEnd (f.slot₁ k))).isOpenMap)
    rintro ⟨k, p⟩ ⟨l, p'⟩ h
    have h' := f.isOpenEmbedding_incl₁.injective h
    obtain rfl : k = l := by
      by_contra hkl
      exact disjoint_left.1 (E₁.disjoint_torusEnd fun e => hkl (f.slot₁.injective e))
        ⟨p, rfl⟩ ⟨p', h'.symm⟩
    obtain rfl : p = p' := (E₁.isOpenEmbedding_torusEnd (f.slot₁ k)).injective h'
    rfl
  refine ⟨hg.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr ?_), fun k p => rfl⟩
  rw [f.range_inter]
  ext x
  constructor
  · rintro ⟨⟨k, p⟩, rfl⟩
    exact mem_iUnion.2 ⟨k, _, mem_range_self p, rfl⟩
  · intro hx
    obtain ⟨k, _, ⟨p, rfl⟩, rfl⟩ := mem_iUnion.1 hx
    exact ⟨⟨k, p⟩, rfl⟩

end TorusGluing

end SeibergWitten.TorsionSide

end
