/-
Loops outside a tube carried into an ambient manifold.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LocalModels.CompactPiece
import Canon.Other.Proofs.Lemmas.Manifold.SolidTorusRecognition.TubeSide
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Homotopy

/-!
# Loops outside a carried tube

Let the exterior of a tube in a manifold have a fundamental group with an abelian subgroup of
finite index.  For each compact set there is a larger one such that, whenever a neighbourhood of
the larger one is carried into another manifold, the tube goes to a tube and the loops outside it
in the carried set have images in finitely generated virtually abelian subgroups of the fundamental
group of the new exterior (`Geometrisation.exists_compact_tube_loops`): the homotopies avoiding
the core are pushed off the open tube by the retraction.
-/

noncomputable section

open Set Function Topology
open Canon (SolidTorus IsTube tubeCore knotExterior knotExteriorToCompl)

namespace Geometrisation

/-- **Loops outside a carried tube.** -/
theorem exists_compact_tube_loops (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H] [T2Space H]
    [SecondCountableTopology H] [ChartedSpace E H] {τ : SolidTorus → H} (hτ : IsTube τ)
    (hconn : IsPathConnected (tubeCore τ)ᶜ) {z : knotExterior τ}
    (A : Subgroup (FundamentalGroup (knotExterior τ) z)) [A.FiniteIndex]
    (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) {K : Set H} (hK : IsCompact K) :
    ∃ W, IsCompact W ∧ K ⊆ W ∧ range τ ⊆ W ∧
      ∀ {M : Type} [TopologicalSpace M] (Φ : OpenPartialHomeomorph H M), W ⊆ Φ.source →
        IsTube (Φ ∘ τ) ∧ ∀ u : knotExterior (Φ ∘ τ), (u : M) ∈ Φ '' K →
          ∃ F : Subgroup (FundamentalGroup (knotExterior (Φ ∘ τ)) u), F.FG ∧
            (∀ δ : Path u u, (∀ t, (δ t : M) ∈ Φ '' K) →
              FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ) ∈ F) ∧
            ∃ B : Subgroup F, B.FiniteIndex ∧ ∀ a ∈ B, ∀ b ∈ B, a * b = b * a := by
  have : LocallyCompactSpace H := ChartedSpace.locallyCompactSpace E H
  have hcore : IsClosed (tubeCore τ) :=
    (isCompact_range (hτ.isEmbedding.continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed
  let X : TopologicalSpace.Opens H := ⟨(tubeCore τ)ᶜ, hcore.isOpen_compl⟩
  have : PathConnectedSpace X := isPathConnected_iff_pathConnectedSpace.1 hconn
  have : LocallyCompactSpace X := X.isOpen.locallyCompactSpace
  obtain ⟨r, hra, -⟩ := hτ.exists_exteriorRetraction
  -- the abelian subgroup of finite index of the complement of the core
  let j : C(knotExterior τ, X) := ⟨knotExteriorToCompl τ, map_continuous _⟩
  have hj : Bijective (FundamentalGroup.map j z) := hτ.bijective_map_knotExteriorToCompl z
  have : (A.map (FundamentalGroup.map j z)).FiniteIndex :=
    ⟨by rw [Subgroup.index_map_of_bijective hj]; exact Subgroup.FiniteIndex.index_ne_zero⟩
  have hY : IsClosed (knotExterior τ) := hτ.isClosed_knotExterior
  have hin : K ∩ knotExterior τ ⊆ range (Subtype.val : X → H) := fun y hy =>
    ⟨knotExteriorToCompl τ ⟨y, hy.2⟩, rfl⟩
  obtain ⟨W, hW, hKW, hloops⟩ := _root_.LocalModels.exists_compact_virtuallyAbelian E
    (A.map (FundamentalGroup.map j z))
    (by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rw [← map_mul, ← map_mul, hA a ha b hb])
    (K := (Subtype.val : X → H) ⁻¹' (K ∩ knotExterior τ)) (Subtype.isCompact_iff.2 (by
      rw [image_preimage_eq_of_subset hin]
      exact hK.inter_right hY))
  let W' : Set H := K ∪ range τ ∪ (fun y : X => ((r y : knotExterior τ) : H)) '' W
  refine ⟨W', (hK.union (isCompact_range hτ.isEmbedding.continuous)).union
    (hW.image (continuous_subtype_val.comp r.continuous)),
    subset_union_left.trans subset_union_left, subset_union_right.trans subset_union_left,
    fun {M} _ Φ hΦ => ?_⟩
  obtain ⟨f, hf, hfs, hτf⟩ := hτ.exists_extension_subset Φ.open_source
    ((subset_union_right.trans subset_union_left).trans hΦ)
  have hτ' : IsTube (Φ ∘ τ) := ⟨Φ ∘ f,
    .of_continuous_injective_isOpenMap
      (Φ.continuousOn.comp_continuous hf.continuous fun q => hfs (mem_range_self q))
      (fun q q' h => hf.injective (Φ.injOn (hfs (mem_range_self q)) (hfs (mem_range_self q')) h))
      (fun V hV => by
        rw [image_comp]
        exact Φ.isOpen_image_of_subset_source (hf.isOpenMap V hV)
          ((image_subset_range f V).trans hfs)),
    fun p => congrArg Φ (hτf p)⟩
  refine ⟨hτ', fun u hu => ?_⟩
  have hmem : ∀ y ∈ Φ.source, (y ∈ knotExterior τ ↔ Φ y ∈ knotExterior (Φ ∘ τ)) := fun y hy => by
    simp only [Canon.tubeExterior, mem_compl_iff, iUnion_const, not_iff_not]
    refine ⟨fun ⟨p, hp, hpy⟩ => ⟨p, hp, congrArg Φ hpy⟩, fun ⟨p, hp, hpy⟩ => ⟨p, hp,
      Φ.injOn (hτf p ▸ hfs (mem_range_self _)) hy hpy⟩⟩
  have hsrc : ∀ y : W, ((r y : knotExterior τ) : H) ∈ Φ.source := fun y =>
    hΦ (Or.inr ⟨y, y.2, rfl⟩)
  let F' : C(W, knotExterior (Φ ∘ τ)) :=
    ⟨fun y => ⟨Φ (r y : knotExterior τ), (hmem _ (hsrc y)).1 (r y).2⟩,
      (Φ.continuousOn.comp_continuous
        (continuous_subtype_val.comp (r.continuous.comp continuous_subtype_val)) hsrc).subtype_mk _⟩
  obtain ⟨k, hk, hku⟩ := hu
  have hks : k ∈ Φ.source := hΦ (Or.inl (Or.inl hk))
  have hkY : k ∈ knotExterior τ := (hmem k hks).2 (hku ▸ u.2)
  let q : W := ⟨knotExteriorToCompl τ ⟨k, hkY⟩, hKW ⟨hk, hkY⟩⟩
  have hFq : F' q = u := Subtype.ext ((congrArg (fun y : knotExterior τ => Φ y)
    (hra ⟨k, hkY⟩)).trans hku)
  subst hFq
  obtain ⟨F, hF, hFmem, B, hB, hBc⟩ := hloops F' q ⟨hk, hkY⟩
  refine ⟨F, hF, fun δ hδ => ?_, B, hB, hBc⟩
  choose a ha haδ using hδ
  have has : ∀ t, a t ∈ Φ.source := fun t => hΦ (Or.inl (Or.inl (ha t)))
  have haY : ∀ t, a t ∈ knotExterior τ := fun t => (hmem _ (has t)).2 (haδ t ▸ (δ t).2)
  have heq : ∀ t, a t = Φ.symm (δ t : M) := fun t => by rw [← haδ t, Φ.left_inv (has t)]
  have hac : Continuous a := by
    rw [funext heq]
    exact Φ.continuousOn_symm.comp_continuous (continuous_subtype_val.comp δ.continuous)
      fun t => haδ t ▸ Φ.map_source (has t)
  have hq' : Φ.symm (F' q : M) = k := by
    rw [show (F' q : M) = Φ k from congrArg (fun y : knotExterior τ => Φ y) (hra ⟨k, hkY⟩),
      Φ.left_inv hks]
  let δ' : Path q q :=
    { toFun := fun t => ⟨knotExteriorToCompl τ ⟨a t, haY t⟩, hKW ⟨ha t, haY t⟩⟩
      continuous_toFun := ((map_continuous (knotExteriorToCompl τ)).comp
        (hac.subtype_mk _)).subtype_mk _
      source' := Subtype.ext (congrArg (knotExteriorToCompl τ) (Subtype.ext
        ((heq 0).trans (by rw [δ.source, hq']))))
      target' := Subtype.ext (congrArg (knotExteriorToCompl τ) (Subtype.ext
        ((heq 1).trans (by rw [δ.target, hq'])))) }
  have hmap : δ'.map F'.continuous = δ := Path.ext (funext fun t => Subtype.ext
    ((congrArg (fun y : knotExterior τ => Φ y) (hra ⟨a t, haY t⟩)).trans (haδ t)))
  exact hmap ▸ hFmem δ' fun t => ⟨ha t, haY t⟩

end Geometrisation
