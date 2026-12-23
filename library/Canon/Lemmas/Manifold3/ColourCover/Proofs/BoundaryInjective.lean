/-
A boundary torus beside another boundary component is injective on fundamental groups.
-/
import Canon.Lemmas.Topology.PathAvoidBall
import Canon.Manifold3.TorusDecomposition.Proofs.BoundaryInjective
import Canon.Manifold3.TorusDecomposition.Proofs.Setup
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic

/-!
# Boundary tori of a manifold with two boundary components

In a compact irreducible 3-manifold a compressible boundary torus, pushed into the interior, lies
in a solid torus or in a ball of the interior.  Either is an open set of the interior in which a
compact set with connected complement carries the pushed torus, and then the collar below that
torus and this open set fill the manifold, so that the boundary is that one torus.

## Main results

* `NormalSurfaces.TorusUniqueness.isPi1Injective_boundaryTorus_of_notMem`;
* `NormalSurfaces.TorusUniqueness.isToralPiece_of_two_components`.
-/

noncomputable section

open Set Metric Topology Function

namespace NormalSurfaces.TorusUniqueness

/-- If an open set of the interior holds the level of a collar over a component of the boundary
in a compact set whose complement in it is connected, there is no other boundary point. -/
theorem mem_of_level_subset_image {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] (C : Canon.CollarPush 3 M) {B : Set (Canon.manifoldBoundary 3 M)}
    (hB : IsClopen B) (hBc : IsPreconnected B) (hBn : B.Nonempty) {E : Type*} [TopologicalSpace E]
    {φ : E → M} (hφ : IsOpenEmbedding φ) (hφi : range φ ⊆ Canon.manifoldInterior 3 M) {K : Set E}
    (hK : IsCompact K) (hKc : IsPreconnected Kᶜ)
    (hS : C.collar '' {p | p.1 ∈ B ∧ (p.2 : ℝ) = 1 / 4} ⊆ φ '' K)
    (y : Canon.manifoldBoundary 3 M) : y ∈ B := by
  let L : Set M := C.collar '' {p | p.1 ∈ B ∧ (p.2 : ℝ) < 1 / 4}
  let L' : Set M := C.collar '' {p | p.1 ∈ B ∧ (p.2 : ℝ) ≤ 1 / 4}
  have hLo : IsOpen L := C.isOpenEmbedding.isOpenMap _ ((hB.isOpen.preimage continuous_fst).inter
    (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const))
  have hL'c : IsClosed L' :=
    (TorusFamily.isCompact_collarBelow C hB.isClosed (by norm_num)).isClosed
  have hLc : IsPreconnected L := by
    refine IsPreconnected.image ?_ _ C.isOpenEmbedding.continuous.continuousOn
    rw [show {p : Canon.manifoldBoundary 3 M × Ico (0 : ℝ) 1 | p.1 ∈ B ∧ (p.2 : ℝ) < 1 / 4} =
      B ×ˢ (Subtype.val ⁻¹' Iio (1 / 4 : ℝ)) from rfl]
    refine hBc.prod (IsInducing.subtypeVal.isPreconnected_image.1 ?_)
    rw [Subtype.image_preimage_coe, Ico_inter_Iio]
    exact isPreconnected_Ico
  have hLL' : L ⊆ L' := image_mono fun p hp => ⟨hp.1, hp.2.le⟩
  have hL'S : ∀ z ∈ L', z ∈ L ∨ z ∈ φ '' K := by
    rintro _ ⟨p, hp, rfl⟩
    exact hp.2.lt_or_eq.imp (fun h => ⟨p, ⟨hp.1, h⟩, rfl⟩)
      fun h => hS ⟨p, ⟨hp.1, h⟩, rfl⟩
  have hbd : ∀ z : Canon.manifoldBoundary 3 M, (z : M) ∉ range φ := fun z h => z.2 (hφi h)
  let U : Set E := φ ⁻¹' L
  let V : Set E := (φ ⁻¹' L')ᶜ
  have hUV : Kᶜ ⊆ U ∪ V := fun v hv => by
    by_cases h : φ v ∈ L'
    · exact .inl ((hL'S _ h).resolve_right fun ⟨w, hw, e⟩ => hv (hφ.injective e ▸ hw))
    · exact .inr h
  rcases hKc.subset_or_subset (hLo.preimage hφ.continuous)
      (hL'c.preimage hφ.continuous).isOpen_compl
      (disjoint_left.2 fun v hv hv' => hv' (hLL' hv)) hUV with hsub | hsub
  · -- the far side is in the compact set, so it and the lower levels fill the manifold
    have hVK : V ⊆ K := fun v hv => by_contra fun h => hv (hLL' (hsub h))
    have hcl : IsClosed (L' ∪ φ '' K) := hL'c.union (hK.image hφ.continuous).isClosed
    have heq : L' ∪ φ '' K = L ∪ range φ := by
      refine subset_antisymm (union_subset (fun z hz => (hL'S z hz).imp id
        fun h => image_subset_range _ _ h) ((image_subset_range _ _).trans subset_union_right))
        (union_subset (hLL'.trans subset_union_left) ?_)
      rintro _ ⟨v, rfl⟩
      by_cases h : φ v ∈ L'
      · exact .inl h
      · exact .inr ⟨v, hVK h, rfl⟩
    obtain ⟨b, hb⟩ := hBn
    have huniv := IsClopen.eq_univ ⟨hcl, heq ▸ hLo.union hφ.isOpen_range⟩
      ⟨_, .inl ⟨(b, ⟨0, by simp⟩), ⟨hb, by norm_num⟩, C.collar_zero b⟩⟩
    rcases (heq.symm.trans huniv).superset (mem_univ (y : M)) with ⟨p, hp, hpy⟩ | h
    · rw [← C.collar_zero y] at hpy
      have hp1 : p.1 = y := congrArg Prod.fst (C.isOpenEmbedding.injective hpy)
      exact hp1 ▸ hp.1
    · exact absurd h (hbd y)
  · -- the lower levels would be in the open set, and they reach the boundary
    exfalso
    have hUK : U ⊆ K := fun v hv => by_contra fun h => hsub h (hLL' hv)
    obtain ⟨b, hb⟩ := hBn
    have hcont : Continuous fun t : Ico (0 : ℝ) 1 => C.collar (b, t) :=
      C.isOpenEmbedding.continuous.comp (by fun_prop)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hφ.isOpen_range.preimage hcont)
      ⟨1 / 4, by norm_num, by norm_num⟩
      (image_subset_range _ _ (hS ⟨(b, ⟨1 / 4, by norm_num, by norm_num⟩), ⟨hb, rfl⟩, rfl⟩))
    have hδ : 0 < min ε (1 / 4) := lt_min hε (by norm_num)
    have hδ' : min ε (1 / 4) ≤ 1 / 4 := min_le_right _ _
    let t : Ico (0 : ℝ) 1 := ⟨1 / 4 - min ε (1 / 4) / 2, by linarith, by linarith⟩
    have hto : C.collar (b, t) ∈ range φ := hball (by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      constructor <;> simp only [t] <;> linarith [min_le_left ε (1 / 4)])
    have hLφ : L ⊆ range φ := hLc.subset_left_of_subset_union hφ.isOpen_range
      ((hK.image hφ.continuous).isClosed.isOpen_compl.inter hLo)
      (disjoint_left.2 fun z ⟨v, hv⟩ hz => hz.1 ⟨v, hUK (hv ▸ hz.2 : φ v ∈ L), hv⟩)
      (fun z hz => (em (z ∈ φ '' K)).imp (fun h => image_subset_range _ _ h) fun h => ⟨h, hz⟩)
      ⟨C.collar (b, t), ⟨(b, t), ⟨hb, by simp only [t]; linarith⟩, rfl⟩, hto⟩
    exact hbd b (hLφ ⟨(b, ⟨0, by simp⟩), ⟨hb, by norm_num⟩, C.collar_zero b⟩)

/-- A torus component of the boundary of a compact irreducible 3-manifold is injective on
fundamental groups when there is another boundary point. -/
theorem isPi1Injective_boundaryTorus_of_notMem {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] (hirr : Canon.IsIrreducible M) {x y : M}
    (hx : x ∈ Canon.manifoldBoundary 3 M) (hy : y ∈ Canon.manifoldBoundary 3 M)
    (hT : Nonempty (connectedComponentIn (Canon.manifoldBoundary 3 M) x ≃ₜ Circle × Circle))
    (hyx : y ∉ connectedComponentIn (Canon.manifoldBoundary 3 M) x) :
    Canon.IsPi1Injective (connectedComponentIn (Canon.manifoldBoundary 3 M) x) := by
  have hMt := hirr.1
  have := hMt.secondCountable
  let _ := hMt.atlas
  have hbm : Canon.IsTopologicalManifoldWithBoundary 2 (Canon.manifoldBoundary 3 M) :=
    Canon.isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      hMt.manifoldInterior_boundary_eq_univ
  have := hbm.locallyPathConnectedSpace
  let B : Set (Canon.manifoldBoundary 3 M) := connectedComponent ⟨x, hx⟩
  have hB : IsClopen B := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have hTB : connectedComponentIn (Canon.manifoldBoundary 3 M) x = Subtype.val '' B :=
    connectedComponentIn_eq_image hx
  obtain ⟨k⟩ := hT
  let g : Canon.Torus ≃ₜ B := k.symm.trans ((IsEmbedding.subtypeVal.homeomorphImage B).trans
    (Homeomorph.setCongr hTB.symm)).symm
  let jB : C(Canon.Torus, M) := ⟨fun p => ((g p).1 : M), by fun_prop⟩
  have hrange : range jB = connectedComponentIn (Canon.manifoldBoundary 3 M) x := by
    rw [hTB]
    refine subset_antisymm (range_subset_iff.2 fun p => ⟨_, (g p).2, rfl⟩) ?_
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨g.symm ⟨b, hb⟩, by simp [jB]⟩
  suffices hinj : ∀ x₀, Injective (FundamentalGroup.map jB x₀) by
    rw [← hrange]
    exact Canon.isPi1Injective_range
      (IsEmbedding.subtypeVal.comp (IsEmbedding.subtypeVal.comp g.isEmbedding)) fun a l hl =>
        Path.Homotopic.Quotient.eq.1 ((Canon.fundamentalGroup_map_injective_iff _ _).1 (hinj a) _
          (Path.Homotopic.Quotient.eq.2 hl))
  intro x₀
  by_contra hx₀
  obtain ⟨C⟩ := hMt.nonempty_collarPush
  obtain ⟨ψ, hψ, hψv, -⟩ := TorusFamily.exists_pushIn C (s := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨D, eB, heB, -, -⟩ :=
    TorusFamily.exists_endCut C (ε := 1 / 4) (by norm_num) le_rfl hψ hψv hB
  obtain ⟨cs⟩ := TorusFamily.nonempty_chartedSpace_manifoldInterior (P := M)
  have := cs
  have hXirr := hirr.isIrreducible_manifoldInterior.toManifold3
  let e : Canon.Torus × ℝ → Canon.manifoldInterior 3 M := fun p =>
    D.collar (eB (g p.1), p.2)
  have he : IsOpenEmbedding e := D.isOpenEmbedding.comp
    (((g.trans eB).prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding)
  have he0 : ∀ p, e (p, 0) = ψ (jB p) := fun p => (D.collar_zero _).trans (heB (g p))
  have hnot : ¬ Injective (FundamentalGroup.map
      (⟨fun x => e (x, 0), by fun_prop⟩ : C(Canon.Torus, Canon.manifoldInterior 3 M)) x₀) := by
    rw [show (⟨fun x => e (x, 0), by fun_prop⟩ : C(Canon.Torus, Canon.manifoldInterior 3 M)) =
      ψ.comp jB from ContinuousMap.ext he0]
    exact fun h => hx₀ (Canon.fundamentalGroup_map_injective_of_comp (g := ψ) h)
  -- every point of the level lies in the pushed torus
  have hlevel : ∀ z ∈ C.collar '' {p | p.1 ∈ B ∧ (p.2 : ℝ) = 1 / 4},
      ∃ q, (e (q, 0) : M) = z := by
    rintro _ ⟨⟨b, t⟩, ⟨hb, ht⟩, rfl⟩
    refine ⟨g.symm ⟨b, hb⟩, ?_⟩
    rw [he0, hψv, show jB (g.symm ⟨b, hb⟩) = (b : M) by simp [jB],
      C.push_boundary (by norm_num) (by norm_num)]
    exact congrArg (fun s => C.collar (b, s)) (Subtype.ext (by rw [ht]))
  have hBn : B.Nonempty := ⟨_, mem_connectedComponent⟩
  have hyB : (⟨y, hy⟩ : Canon.manifoldBoundary 3 M) ∉ B := fun h =>
    hyx (hTB ▸ ⟨_, h, rfl⟩)
  let ι : Canon.manifoldInterior 3 M → M := Subtype.val
  have hι : IsOpenEmbedding ι := Canon.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal
  rcases CompressedTorus.exists_tube_or_ball hXirr he x₀ hnot with ⟨σ, hσ, hσb⟩ | ⟨b, hb, hbT⟩
  · obtain ⟨F, hF, hσF⟩ := id hσ
    refine hyB (mem_of_level_subset_image C hB isPreconnected_connectedComponent hBn
      (hι.comp hF) (range_subset_iff.2 fun z => (F z).2)
      (K := univ ×ˢ closedBall (0 : ℂ) 1) (isCompact_univ.prod (isCompact_closedBall _ _)) ?_ ?_ _)
    · rw [compl_prod_eq_union, compl_univ, empty_prod, empty_union]
      have : ConnectedSpace Circle := Circle.connectedSpace
      exact isPreconnected_univ.prod ((isPathConnected_compl_closedBall
        (by rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num)
        zero_le_one).isConnected.isPreconnected)
    · intro z hz
      obtain ⟨q, rfl⟩ := hlevel z hz
      obtain ⟨s, -, hs⟩ := hσb.superset (mem_range_self q)
      exact ⟨(s.1, (s.2 : ℂ)), ⟨trivial, s.2.2⟩, congrArg ι ((hσF s).symm.trans hs)⟩
  · refine hyB (mem_of_level_subset_image C hB isPreconnected_connectedComponent hBn
      (hι.comp hb) (range_subset_iff.2 fun z => (b z).2)
      (K := closedBall 0 1) (isCompact_closedBall _ _) ?_ ?_ _)
    · exact (isPathConnected_compl_closedBall
        (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
        zero_le_one).isConnected.isPreconnected
    · intro z hz
      obtain ⟨q, rfl⟩ := hlevel z hz
      obtain ⟨v, hv, hv'⟩ := hbT (mem_range_self q)
      exact ⟨v, hv, congrArg ι hv'⟩

/-- A set is injective on fundamental groups when each of its components is. -/
theorem isPi1Injective_of_components {M : Type*} [TopologicalSpace M] {S : Set M}
    (h : ∀ x ∈ S, Canon.IsPi1Injective (connectedComponentIn S x)) : Canon.IsPi1Injective S := by
  intro x
  rw [Canon.fundamentalGroup_map_injective_iff]
  intro q hq
  induction q using Path.Homotopic.Quotient.ind with | mk γ =>
  have hsub : ∀ t, (γ t : M) ∈ connectedComponentIn S x := fun t =>
    (isPreconnected_range (continuous_subtype_val.comp γ.continuous)).subset_connectedComponentIn
      ⟨0, congrArg Subtype.val γ.source⟩ (range_subset_iff.2 fun t => (γ t).2) ⟨t, rfl⟩
  let x' : connectedComponentIn S x := ⟨x, mem_connectedComponentIn x.2⟩
  let l : Path x' x' :=
    ⟨⟨fun t => ⟨γ t, hsub t⟩, (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩,
      Subtype.ext (congrArg Subtype.val γ.source :), Subtype.ext (congrArg Subtype.val γ.target :)⟩
  let i : C(connectedComponentIn S x, S) :=
    ⟨Set.inclusion (connectedComponentIn_subset S x), continuous_inclusion _⟩
  have hl := Path.Homotopic.Quotient.eq.1 ((Canon.fundamentalGroup_map_injective_iff _ _).1
    (h x x.2 x') (.mk l) (Path.Homotopic.Quotient.eq.2 (Path.Homotopic.Quotient.exact hq)))
  exact Path.Homotopic.Quotient.eq.2 (hl.map i)

/-- A compact orientable irreducible 3-manifold with two boundary components, all tori, is a toral
piece: its boundary is injective on fundamental groups. -/
theorem isToralPiece_of_two_components {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] (hor : Canon.IsOrientableManifold 3 M) (hirr : Canon.IsIrreducible M)
    (hbd : ∀ x ∈ Canon.manifoldBoundary 3 M,
      Nonempty (connectedComponentIn (Canon.manifoldBoundary 3 M) x ≃ₜ Circle × Circle))
    {a b : M} (ha : a ∈ Canon.manifoldBoundary 3 M) (hb : b ∈ Canon.manifoldBoundary 3 M)
    (hab : b ∉ connectedComponentIn (Canon.manifoldBoundary 3 M) a) : IsToralPiece M := by
  refine ⟨inferInstance, inferInstance, hor, hirr, ⟨a, ha⟩, hbd,
    isPi1Injective_of_components fun x hx => ?_⟩
  by_cases hxa : a ∈ connectedComponentIn (Canon.manifoldBoundary 3 M) x
  · refine isPi1Injective_boundaryTorus_of_notMem hirr hx hb (hbd x hx) fun h => hab ?_
    rwa [← connectedComponentIn_eq hxa]
  · exact isPi1Injective_boundaryTorus_of_notMem hirr hx ha (hbd x hx) hxa

end NormalSurfaces.TorusUniqueness

end
