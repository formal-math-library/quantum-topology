/-
Fundamental chains of a compact manifold, and independence of the orientation.
-/
import Canon.Lemmas.Export.LocalDegreeSign
import Canon.Lemmas.SingularHomology.RelativeChainClass
import Canon.Lemmas.TopManifold.CollarInterior
import Canon.Lemmas.TopManifold.DoubleOrientation
import Canon.Lemmas.TopManifold.RelativeFundamentalClass
import Canon.Lemmas.TopManifold.RelativeFundamentalClassExists
import Canon.Manifold3.GromovNorm.Proofs.CompactTransfer.Chains
import Canon.Manifold3.GromovNorm.Proofs.CompactTransfer.Detection
import Canon.Manifold3.GromovNorm.Proofs.SmallBoundary.Finite
import Canon.TopManifold.SmallBoundaryVolume

/-!
# Fundamental chains and orientations

A chain of maps whose boundary lies in `∂M` is fundamental exactly when its classes at the
interior points are the local orientations.  On a compact manifold with connected interior two
relative fundamental classes are equal or opposite, and equal for one orientation, so the
simplicial volume with small boundary does not depend on the orientation and is invariant under
homeomorphisms.

## Main results

* `Manifold3.Additivity.exists_fundamental_chain`: a fundamental chain of maps.
* `Manifold3.Additivity.smallBoundaryVolume_congr`: independence of orientation and invariance
  under homeomorphisms.
-/

open AlgebraicTopology CategoryTheory Set Topology TopManifold SingularSubdivision
open Manifold3.GromovThurston

noncomputable section

universe u

namespace Manifold3.Additivity

variable {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]

/-- The local orientation at an interior point, seen in the local homology of `M`. -/
def localImage (μ : ROrientation ℤ (n + 1) ↥(manifoldBoundary (n + 1) M)ᶜ)
    (x : ↥(manifoldBoundary (n + 1) M)ᶜ) : homologyAlong ℤ ({(x : M)} : Set M) (n + 1) :=
  (relativeHomology.map ℤ
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(manifoldBoundary (n + 1) M)ᶜ, M))
    (subset_univ ({x}ᶜ : Set ↥(manifoldBoundary (n + 1) M)ᶜ))
    (subset_univ ({(x : M)}ᶜ : Set M)) (mapsTo_univ _ _)
    (mapsTo_val_compl_singleton x) (n + 1)).hom (μ.toFun x).val

/-- The class at a point of a chain with boundary away from it is the image of its class. -/
theorem map_id_relativeClass {B B' : Set M} (h : MapsTo (ContinuousMap.id M) B B')
    (z : SChain M (n + 1)) (hz : ∀ τ ∈ (sbdry M n z).support, range τ ⊆ B) :
    (relativeHomology.map ℤ (ContinuousMap.id M) (subset_univ B) (subset_univ B')
      (mapsTo_univ _ _) h (n + 1)).hom (relativeClass B z) = relativeClass B' z := by
  rw [map_relativeClass (ContinuousMap.id M) h z hz, push_id]

/-- A chain is fundamental exactly when its local classes are the local orientations. -/
theorem isRelativeFundamentalClass_relativeClass_iff
    (μ : ROrientation ℤ (n + 1) ↥(manifoldBoundary (n + 1) M)ᶜ) (z : SChain M (n + 1))
    (hz : ∀ τ ∈ (sbdry M n z).support, range τ ⊆ manifoldBoundary (n + 1) M) :
    IsRelativeFundamentalClass μ (relativeClass (manifoldBoundary (n + 1) M) z) ↔
      ∀ x : ↥(manifoldBoundary (n + 1) M)ᶜ,
        relativeClass ({(x : M)}ᶜ : Set M) z = localImage μ x :=
  forall_congr' fun x => by
    rw [← map_id_relativeClass (mapsTo_id_compl_singleton_val x) z hz]
    rfl

/-- Every class modulo a subset is the class of a chain of maps. -/
theorem exists_relativeClass_eq {B : Set M}
    (γ : relativeHomology ℤ (univ : Set M) B (subset_univ _) (n + 1)) :
    ∃ z : SChain M (n + 1), (∀ τ ∈ (sbdry M n z).support, range τ ⊆ B) ∧
      relativeClass B z = γ := by
  obtain ⟨c, hc, rfl⟩ := relativeHomology.exists_cycleClass_toRelativeChainComplex
    (subset_univ B) ℤ γ
  refine ⟨ofSubspaceChain (n + 1) c,
    fun τ hτ => SmallBoundary.range_subset_of_mem_support_sbdry hc hτ, ?_⟩
  rw [relativeClass, SmallBoundary.univChain_ofSubspaceChain]

/-- A compact oriented manifold has a fundamental chain of maps. -/
theorem exists_fundamental_chain [CompactSpace M] (hM : IsTopologicalManifold (n + 1) M)
    (μ : ROrientation ℤ (n + 1) ↥(manifoldBoundary (n + 1) M)ᶜ) :
    ∃ z : SChain M (n + 1),
      (∀ τ ∈ (sbdry M n z).support, range τ ⊆ manifoldBoundary (n + 1) M) ∧
      IsRelativeFundamentalClass μ (relativeClass (manifoldBoundary (n + 1) M) z) := by
  obtain ⟨γ, hγ⟩ := exists_isRelativeFundamentalClass hM μ
  obtain ⟨z, hz, rfl⟩ := exists_relativeClass_eq γ
  exact ⟨z, hz, hγ⟩

/-- An interior point of a manifold has a chart of the interior in Euclidean space. -/
theorem exists_chart_interior (hM : IsTopologicalManifold (n + 1) M)
    (x : ↥(manifoldBoundary (n + 1) M)ᶜ) :
    ∃ e : OpenPartialHomeomorph ↥(manifoldBoundary (n + 1) M)ᶜ
      (EuclideanSpace ℝ (Fin (n + 1))), x ∈ e.source := by
  rcases hM.2.2 (x : M) with ⟨Φ, h⟩ | ⟨hn, Φ, h, h0⟩
  · refine ⟨Φ.subtypeRestr (s := ⟨(manifoldBoundary (n + 1) M)ᶜ,
      (isClosed_boundary_of_forall_exists_chart fun x =>
        hM.exists_halfSpace_chart x).isOpen_compl⟩) ⟨x⟩, ?_⟩
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact h
  · exact absurd ⟨Φ, h, h0⟩ x.2

variable [CompactSpace M] (hM : IsTopologicalManifold (n + 1) M)
include hM

/-- **Uniqueness of the fundamental class up to sign**, for a connected manifold. -/
theorem eq_or_eq_neg_of_isRelativeFundamentalClass [ConnectedSpace M]
    {μ ν : ROrientation ℤ (n + 1) ↥(manifoldBoundary (n + 1) M)ᶜ}
    {γ δ : relativeHomology ℤ (univ : Set M) (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1)}
    (hγ : IsRelativeFundamentalClass μ γ) (hδ : IsRelativeFundamentalClass ν δ) :
    δ = γ ∨ δ = -γ := by
  have := hM.t2Space
  have hconn : IsPreconnected (manifoldBoundary (n + 1) M)ᶜ := isPreconnected_compl_boundary hM
  obtain ⟨G, -, hG, -⟩ := exists_push_off_boundary (n := n + 1) hM
  obtain ⟨y⟩ := (inferInstance : Nonempty M)
  let x : ↥(manifoldBoundary (n + 1) M)ᶜ := ⟨G (y, 1), hG y⟩
  rcases Export.localOrientation_eq_or_eq_neg (exists_chart_interior hM x) (μ.toFun x)
    (ν.toFun x).span_eq_top with h | h
  · refine Or.inl (sub_eq_zero.1 (relativeHomology_eq_zero_of_local hM hconn x.2 _ ?_))
    refine (map_sub _ _ _).trans (sub_eq_zero.2 ?_)
    exact ((hδ x).trans (congrArg _ h)).trans (hγ x).symm
  · refine Or.inr (add_eq_zero_iff_eq_neg.1
      (relativeHomology_eq_zero_of_local hM hconn x.2 _ ?_))
    refine (map_add _ _ _).trans (add_eq_zero_iff_eq_neg.2 ?_)
    exact ((hδ x).trans ((congrArg _ h).trans (map_neg _ _))).trans (congrArg Neg.neg (hγ x).symm)

/-- Two fundamental classes for one orientation of a connected manifold are equal. -/
theorem eq_of_isRelativeFundamentalClass [ConnectedSpace M]
    {μ : ROrientation ℤ (n + 1) ↥(manifoldBoundary (n + 1) M)ᶜ}
    {γ δ : relativeHomology ℤ (univ : Set M) (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1)}
    (hγ : IsRelativeFundamentalClass μ γ) (hδ : IsRelativeFundamentalClass μ δ) : δ = γ := by
  have := hM.t2Space
  have hconn : IsPreconnected (manifoldBoundary (n + 1) M)ᶜ := isPreconnected_compl_boundary hM
  obtain ⟨G, -, hG, -⟩ := exists_push_off_boundary (n := n + 1) hM
  obtain ⟨y⟩ := (inferInstance : Nonempty M)
  refine sub_eq_zero.1 (relativeHomology_eq_zero_of_local hM hconn (hG y) _ ?_)
  exact (map_sub _ _ _).trans (sub_eq_zero.2 ((hδ ⟨_, hG y⟩).trans (hγ ⟨_, hG y⟩).symm))

omit [CompactSpace M] hM in
/-- The negative of a cycle modulo a subset, and its class. -/
theorem isCycleModulo_neg (R : Type*) [CommRing R] {B : Set M} {k : ℕ}
    {c : (singularChainComplexB R (univ : Set M)).X k}
    (hc : IsCycleModulo R univ B (subset_univ _) k c) :
    IsCycleModulo R univ B (subset_univ _) k (-c) ∧
      relativeHomology.ofChain R univ B (subset_univ _) k (-c) =
        -relativeHomology.ofChain R univ B (subset_univ _) k c := by
  constructor
  · unfold IsCycleModulo
    rw [map_neg]
    exact IsCycle.neg R k hc
  · unfold relativeHomology.ofChain
    rw [map_neg]
    exact cycleClass_neg R k _ hc

omit [CompactSpace M] in
/-- A homeomorphism does not increase the simplicial volume with small boundary, whatever the
orientations. -/
theorem smallBoundaryVolume_le_of_homeomorph [ConnectedSpace M] [CompactSpace N] (e : M ≃ₜ N)
    (hN : IsTopologicalManifold (n + 1) N)
    (μ : ROrientation ℤ (n + 1) ↥(manifoldBoundary (n + 1) M)ᶜ)
    (ν : ROrientation ℤ (n + 1) ↥(manifoldBoundary (n + 1) N)ᶜ) :
    smallBoundaryVolume ν ≤ smallBoundaryVolume μ := by
  have := hM.t2Space
  have := hN.t2Space
  have : ConnectedSpace N := e.surjective.connectedSpace e.continuous
  let f : C(M, N) := ⟨e, e.continuous⟩
  have hf : MapsTo f (manifoldBoundary (n + 1) M) (manifoldBoundary (n + 1) N) := fun x hx =>
    (image_boundary (n := n + 1) e).subset ⟨x, hx, rfl⟩
  have hfi : ∀ x, f x ∈ manifoldBoundary (n + 1) N → x ∈ manifoldBoundary (n + 1) M := by
    intro x hx
    obtain ⟨x', hx', he⟩ := (image_boundary (n := n + 1) e).superset hx
    exact e.injective he ▸ hx'
  have hMc : IsClosed (manifoldBoundary (n + 1) M) :=
    isClosed_boundary_of_forall_exists_chart fun x => hM.exists_halfSpace_chart x
  have hNc : IsClosed (manifoldBoundary (n + 1) N) :=
    isClosed_boundary_of_forall_exists_chart fun x => hN.exists_halfSpace_chart x
  refine iSup₂_le fun ε hε => le_iSup₂_of_le ε hε (le_iInf₂ ?_)
  rintro c ⟨hc, ⟨c₀, hc₀, hμ, hcls⟩, hd⟩
  -- the image of the class is fundamental for some orientation
  set γ := relativeHomology.ofChain ℤ (univ : Set M) (manifoldBoundary (n + 1) M)
    (subset_univ _) (n + 1) c₀ with hγ
  set δ := relativeHomology.ofChain ℤ (univ : Set N) (manifoldBoundary (n + 1) N)
    (subset_univ _) (n + 1) (pushUniv ℤ f (n + 1) c₀) with hδdef
  have hδ : δ = (relativeHomology.map ℤ f (subset_univ _) (subset_univ _) (mapsTo_univ _ _) hf
      (n + 1)).hom γ := ofChain_pushUniv f hf hc₀
  have hgen : ∀ y : ↥(manifoldBoundary (n + 1) N)ᶜ, Submodule.span ℤ
      {(relativeHomology.map ℤ (ContinuousMap.id N) (subset_univ _)
        (subset_univ ({(y : N)}ᶜ : Set N)) (mapsTo_univ _ _) (mapsTo_id_compl_singleton_val y)
        (n + 1)).hom δ} = ⊤ := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := e.surjective y
    have hx : x ∉ manifoldBoundary (n + 1) M := fun h => hy (hf h)
    have hm : MapsTo f ({x}ᶜ : Set M) ({f x}ᶜ : Set N) := fun v hv hv' =>
      hv (e.injective hv')
    have hb := homologyAlong.bijective_map_singleton_of_isOpenEmbedding ℤ f e.isOpenEmbedding x
      isClosed_singleton hm (n + 1)
    have hl : Submodule.span ℤ {localImage μ ⟨x, hx⟩} = ⊤ :=
      (TopManifold.span_singleton_apply_eq_top_iff _
        (relativeHomology.bijective_map_val_compl_singleton ℤ hMc ⟨x, hx⟩ isClosed_singleton
          (n + 1)) _).2 (μ.toFun ⟨x, hx⟩).span_eq_top
    have hl' := (TopManifold.span_singleton_apply_eq_top_iff _ hb (localImage μ ⟨x, hx⟩)).2 hl
    have h1 := congrArg (fun φ => φ.hom γ) (relativeHomology.map_comp_map_eq ℤ
      (ContinuousMap.id M) f f (ContinuousMap.id N) rfl (subset_univ _)
      (subset_univ ({x}ᶜ : Set M)) (subset_univ (manifoldBoundary (n + 1) N))
      (subset_univ ({f x}ᶜ : Set N)) (mapsTo_univ _ _) (mapsTo_id_compl_singleton_val ⟨x, hx⟩)
      (mapsTo_univ _ _) hm (mapsTo_univ _ _) hf (mapsTo_univ _ _)
      (mapsTo_id_compl_singleton_val ⟨f x, hy⟩) (n + 1))
    rw [show localImage μ ⟨x, hx⟩ = _ from (hμ ⟨x, hx⟩).symm] at hl'
    rw [hδ]
    exact (congrArg (fun a => Submodule.span ℤ
      ({a} : Set (relativeHomology ℤ (univ : Set N) ({f x}ᶜ : Set N) (subset_univ _) (n + 1))) = ⊤)
      h1.symm).mpr hl'
  obtain ⟨ν', hν'⟩ := exists_rOrientation_of_span_map_eq_top hNc δ hgen
  have hδ' : IsRelativeFundamentalClass ν' δ := fun y => (hν' y).symm
  obtain ⟨γν, hγν⟩ := exists_isRelativeFundamentalClass hN ν
  -- the image chain, or its negative
  have hpc := isCycleModulo_pushUniv f hf hc
  have hpc₀ := isCycleModulo_pushUniv f hf hc₀
  have hnorm : ∀ (k : ℕ) (a : (singularChainComplexB ℝ (univ : Set M)).X k),
      relativeChainNorm univ ∅ k (pushUniv ℝ f k a) ≤ relativeChainNorm univ ∅ k a :=
    fun k a => relativeChainNorm_pushUniv_le f (mapsTo_empty _ _) a
  have hcc : singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set N) (n + 1)
      (pushUniv ℤ f (n + 1) c₀) = pushUniv ℝ f (n + 1)
        (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set M) (n + 1) c₀) :=
    singularChainComplexB.changeCoeff_map (Int.castRingHom ℝ)
      (restrictPair f (mapsTo_univ f univ)) c₀
  have hcls' : relativeHomology.ofChain ℝ univ (manifoldBoundary (n + 1) N) (subset_univ _)
      (n + 1) (pushUniv ℝ f (n + 1) c) = relativeHomology.ofChain ℝ univ
        (manifoldBoundary (n + 1) N) (subset_univ _) (n + 1)
        (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set N) (n + 1)
          (pushUniv ℤ f (n + 1) c₀)) := by
    rw [hcc, ofChain_pushUniv f hf hc, hcls,
      ofChain_pushUniv f hf (isCycleModulo_changeCoeff (Int.castRingHom ℝ) hc₀)]
  have hd' : relativeChainNorm univ ∅ n (((singularChainComplexB ℝ (univ : Set N)).d (n + 1) n).hom
      (pushUniv ℝ f (n + 1) c)) ≤ ε := by
    refine le_trans (le_of_eq ?_) ((hnorm n _).trans hd)
    exact congrArg (relativeChainNorm univ ∅ n) (congrArg (fun φ => φ.hom c)
      ((singularChainMap ℝ (restrictPair f (mapsTo_univ f univ))).comm (n + 1) n))
  have hneg : ∀ (k : ℕ) (a : (singularChainComplexB ℝ (univ : Set N)).X k),
      relativeChainNorm univ ∅ k (-a) = relativeChainNorm univ ∅ k a := fun k a => by
    rw [← neg_one_smul ℝ a, relativeChainNorm_smul, abs_neg, abs_one, one_mul]
  rcases eq_or_eq_neg_of_isRelativeFundamentalClass hN hδ' hγν with h | h
  · exact iInf₂_le_of_le (pushUniv ℝ f (n + 1) c) ⟨hpc, ⟨_, hpc₀, (by rw [← hδdef, ← h]; exact hγν),
      hcls'⟩, hd'⟩ (ENNReal.ofReal_le_ofReal (hnorm _ c))
  · obtain ⟨hn, hne⟩ := isCycleModulo_neg ℝ hpc
    obtain ⟨hn₀, hne₀⟩ := isCycleModulo_neg ℤ hpc₀
    refine iInf₂_le_of_le (-pushUniv ℝ f (n + 1) c) ⟨hn, ⟨_, hn₀, ?_, ?_⟩, ?_⟩
      (ENNReal.ofReal_le_ofReal ((hneg _ _).trans_le (hnorm _ c)))
    · rw [hne₀, ← hδdef, ← h]
      exact hγν
    · rw [hne, hcls', map_neg, (isCycleModulo_neg ℝ
        (isCycleModulo_changeCoeff (Int.castRingHom ℝ) hpc₀)).2]
    · rw [map_neg, hneg]
      exact hd'

/-- **The simplicial volume with small boundary of a connected manifold** is invariant under
homeomorphisms and does not depend on the orientation. -/
theorem smallBoundaryVolume_congr [ConnectedSpace M] [CompactSpace N] (e : M ≃ₜ N)
    (hN : IsTopologicalManifold (n + 1) N)
    (μ : ROrientation ℤ (n + 1) ↥(manifoldBoundary (n + 1) M)ᶜ)
    (ν : ROrientation ℤ (n + 1) ↥(manifoldBoundary (n + 1) N)ᶜ) :
    smallBoundaryVolume μ = smallBoundaryVolume ν := by
  have : ConnectedSpace N := e.surjective.connectedSpace e.continuous
  exact le_antisymm (smallBoundaryVolume_le_of_homeomorph hN e.symm hM ν μ)
    (smallBoundaryVolume_le_of_homeomorph hM e hN μ ν)

end Manifold3.Additivity
