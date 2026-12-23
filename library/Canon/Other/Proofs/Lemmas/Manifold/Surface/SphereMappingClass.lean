import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.Tube
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.PlaneSupported
import Canon.Other.Proofs.Manifold.Surface.MappingClassGroup
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Connected.PathConnected

/-!
# The mapping class group of the sphere is trivial

A surface that is a plane plus one point has only isotopically trivial orientation preserving
diffeomorphisms: the disc theorem makes such a map the identity near the point, and Smale's
theorem removes what is left. The sphere is such a surface.

## Main results

* `Canon.MappingClassGroup.subsingleton_of_plane_add_point`: the criterion;
* `Canon.MappingClassGroup.subsingleton_sphere`: the group of the sphere is trivial.
-/

noncomputable section

open Set Function Filter Module Topology
open scoped Manifold ContDiff

namespace Canon

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] [CompactSpace F] [ConnectedSpace F]

/-- On a closed surface made of an embedded plane and one further point every orientation
preserving diffeomorphism is smoothly isotopic to the identity. -/
theorem MappingClassGroup.subsingleton_of_plane_add_point (o : ManifoldOrientation (𝓡 2) F)
    {e : EuclideanSpace ℝ (Fin 2) → F} (he : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ e)
    (hinj : Injective e) {P : F} (hr : range e = {P}ᶜ) :
    Subsingleton (MappingClassGroup o (∅ : Set F)) := by
  refine subsingleton_of_forall_eq 1 fun x => ?_
  obtain ⟨f, rfl⟩ := MappingClassGroup.mk_surjective o ∅ x
  rw [MappingClassGroup.mk_eq_one_iff]
  obtain ⟨φ, hφd, hφ⟩ : ∃ φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F, ⇑φ = (f : F ≃ₜ F) ∧
      IsOrientationPreserving o o φ :=
    ⟨⟨(f : F ≃ₜ F).toEquiv, f.2.1.1, f.2.1.2⟩, rfl, f.2.2.1⟩
  obtain ⟨c, hc, hemb, hbij, hc0⟩ := exists_modelSpace_embedding (E := EuclideanSpace ℝ (Fin 2)) P
  have hcl : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ c 0 :=
    isLocalDiffeomorphAt_of_injOn isOpen_univ hc.contMDiffOn hemb.injective.injOn
      (fun q _ => hbij q) (mem_univ _)
  let p : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) := (Module.finBasis ℝ _).orientation
  obtain ⟨o', ho', hco⟩ : ∃ o' : ManifoldOrientation (𝓡 2) F,
      IsOrientationPreserving o' o' φ ∧
      PreservesOrientationAt (ManifoldOrientation.ofVectorSpace p) o' c 0 := by
    rcases preservesOrientationAt_or_neg (o := ManifoldOrientation.ofVectorSpace p) (o' := o)
      (bijective_differential hcl (by simp)) with h | h
    · exact ⟨o, hφ, h⟩
    · exact ⟨-o, fun y => preservesOrientationAt_neg_neg_iff.2 (hφ y), h⟩
  have hφc : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (φ ∘ c) 0 :=
    hcl.comp (g := φ) (hg := φ.isLocalDiffeomorph _)
  obtain ⟨g, hg, hgerm⟩ := exists_isCompactlyIsotopicToId_germs (le_refl 2) (ι := Unit)
    (j := fun _ => φ ∘ c) (j' := fun _ => c) (fun _ => hφc) (fun _ => hcl)
    (fun _ => PreservesOrientationAt.comp (ho' (c 0)) hco (φ.contMDiff.mdifferentiableAt (by simp))
      (hc.mdifferentiableAt (by simp)))
    (fun _ => hco) (fun _ _ _ => rfl) fun _ _ _ => rfl
  obtain ⟨gd, hgd⟩ := hg.isIsotopicToIdIn_univ.exists_diffeomorph
  -- near the extra point nothing moves, so the support is a compact part of the plane
  obtain ⟨W, hWsub, hWo, hW⟩ := mem_nhds_iff.1 (hgerm ())
  have hcW : IsOpen (c '' W) := hemb.isOpenMap W hWo
  have hPW : P ∈ c '' W := ⟨0, hW, hc0⟩
  have hfix : ∀ y ∈ c '' W, g (φ y) = y := by
    rintro y ⟨q, hq, rfl⟩
    exact hWsub hq
  have hC : IsCompact (e ⁻¹' (c '' W)ᶜ) := by
    refine (IsOpenEmbedding.of_continuous_injective_isOpenMap he.contMDiff.continuous hinj
      he.isOpenMap).isInducing.isCompact_preimage' hcW.isClosed_compl.isCompact ?_
    rw [hr]
    exact fun y hy h => hy (mem_singleton_iff.1 h ▸ hPW)
  have hk := isIsotopicToIdIn_of_supported_plane he hinj hC (φ.trans gd) fun y hy => by
    show gd (φ y) = y
    rw [hgd]
    refine hfix y (not_not.1 fun hn => hy ?_)
    obtain ⟨q, rfl⟩ : y ∈ range e := by
      rw [hr]
      exact fun h => hn (mem_singleton_iff.1 h ▸ hPW)
    exact ⟨q, hn, rfl⟩
  obtain ⟨g', hg', hg'g, -⟩ := hg.isIsotopicToIdIn_univ.exists_inverse
  have hf := hg'.comp (hk.mono (subset_univ _))
  rw [show g' ∘ ⇑(φ.trans gd) = (f : F ≃ₜ F) from funext fun y => by
    show g' (gd (φ y)) = _
    rw [hgd, hg'g, hφd]] at hf
  obtain ⟨Φ, hΦ, hΦ', hΦ0, hΦ1, -⟩ := hf
  exact ⟨fun q => Φ q.1 q.2, fun q => (Φ q.1).symm q.2, hΦ, hΦ',
    fun t y => (Φ t).symm_apply_apply y, fun t y => (Φ t).apply_symm_apply y,
    fun _ _ h => absurd h (notMem_empty _), hΦ0, fun y => congrFun hΦ1 y⟩

/-- The mapping class group of the sphere is trivial. -/
theorem MappingClassGroup.subsingleton_sphere
    (o : ManifoldOrientation (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    Subsingleton (MappingClassGroup o
      (∅ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Subtype.connectedSpace (isConnected_sphere (by
      rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num) 0 zero_le_one)
  let x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  let σ := chartAt (EuclideanSpace ℝ (Fin 2)) x
  have htgt : σ.target = univ := stereographic'_target _
  have hmem : ∀ q, q ∈ σ.symm.source := fun q => by rw [σ.symm_source, htgt]; trivial
  let Φ : PartialDiffeomorph (𝓡 2) (𝓡 2) (EuclideanSpace ℝ (Fin 2))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞ :=
    { toPartialEquiv := σ.symm.toPartialEquiv
      open_source := σ.symm.open_source
      open_target := σ.symm.open_target
      contMDiffOn_toFun := contMDiffOn_chart_symm
      contMDiffOn_invFun := contMDiffOn_chart }
  refine MappingClassGroup.subsingleton_of_plane_add_point o (e := σ.symm)
    (fun q => ⟨Φ, hmem q, fun _ _ => rfl⟩) ?_ (P := -x) ?_
  · exact fun a b h => σ.symm.injOn (hmem a) (hmem b) h
  · rw [← image_univ, ← htgt, σ.symm_image_target_eq_source]
    exact stereographic'_source _

end Canon
