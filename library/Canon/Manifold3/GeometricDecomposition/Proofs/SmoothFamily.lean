/-
Topological families of tori moved to smooth ones.
-/
import Canon.Bridge.Proofs.Manifold3.Incompressible
import Canon.Lemmas.Knot.AmbientIsotopic
import Canon.Lemmas.Manifold3.TwoSidedBasic
import Canon.Manifold3.GeometricDecomposition.Proofs.Reduction
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.BandFamily

/-!
# Geometric families of tori made smooth

The tori of a geometric family are only two-sided in the topological sense.  Each has a collar in
the interior inside its own open set, and the straightening of handles moves it there, by an
isotopy with compact support, to the middle of a smooth collar.  So an ambient isotopy that fixes
the boundary carries the family onto the tori of a family of smooth bands, and the property of
being geometric, minimality included, moves along.

## Main results

* `Manifold3.GeometricDecompositionReduction.IsGeometricFamily.image`,
  `Manifold3.GeometricDecompositionReduction.minimal_image`: transport along a homeomorphism.
* `Manifold3.GeometricDecompositionSmoothing.exists_bandFamily`: the tori as the middles of smooth
  bands after an isotopy.
-/

noncomputable section

open Set Topology Function
open scoped Manifold ContDiff

namespace Manifold3

namespace GeometricDecompositionReduction

universe u v

variable {M : Type u} [TopologicalSpace M] {N : Type v} [TopologicalSpace N] {𝒯 : Set (Set M)}

/-- A homeomorphism carries geometric families to geometric families. -/
theorem IsGeometricFamily.image (h : IsGeometricFamily 𝒯) (e : M ≃ₜ N) :
    IsGeometricFamily (Set.image e '' 𝒯) := by
  have hp := h.pieceFamily (ι := PUnit.{u + 1}) (N := fun _ => N) (f := fun _ => e.symm)
    (fun _ => e.symm.isOpenEmbedding) (fun _ => by rw [e.symm.range_coe]; exact isClosed_univ)
    PUnit.unit
  convert hp using 1
  ext S
  refine ⟨?_, fun hS => ⟨_, hS, ?_⟩⟩
  · rintro ⟨T, hT, rfl⟩
    show e.symm '' (e '' T) ∈ 𝒯
    rwa [← image_comp, e.symm_comp_self, image_id]
  · rw [← image_comp, e.self_comp_symm, image_id]

/-- A homeomorphism carries minimal geometric families to minimal geometric families. -/
theorem minimal_image (h : Minimal IsGeometricFamily 𝒯) (e : M ≃ₜ N) :
    Minimal IsGeometricFamily (Set.image e '' 𝒯) := by
  refine ⟨h.1.image e, fun 𝒮 h𝒮 hsub => ?_⟩
  have hle := h.2 (h𝒮.image e.symm) (by
    rintro _ ⟨S, hS, rfl⟩
    obtain ⟨T, hT, rfl⟩ := hsub hS
    rwa [← image_comp, e.symm_comp_self, image_id])
  rintro _ ⟨T, hT, rfl⟩
  obtain ⟨S, hS, rfl⟩ := hle hT
  rwa [← image_comp, e.self_comp_symm, image_id]

end GeometricDecompositionReduction

namespace GeometricDecompositionSmoothing

/-- The end of an isotopy of the identity carries a set to an ambient isotopic one. -/
theorem ambientIsotopic_image {M : Type*} [TopologicalSpace M] {Z : Set M} {h : M ≃ₜ M}
    (hh : Canon.IsIsotopicToIdRel Z h) (A : Set M) : Knot.AmbientIsotopic A (h '' A) := by
  obtain ⟨F, hF, hF0, hF1, -⟩ := hh
  have hFs : ∀ p, (F.symm p).1 = p.1 := fun p => by conv_rhs => rw [← F.apply_symm_apply p, hF]
  let G : unitInterval → M ≃ₜ M := fun t =>
    { toFun := fun x => (F (t, x)).2
      invFun := fun x => (F.symm (t, x)).2
      left_inv := fun x => by
        show (F.symm (t, (F (t, x)).2)).2 = x
        rw [show (t, (F (t, x)).2) = F (t, x) from Prod.ext (hF (t, x)).symm rfl,
          F.symm_apply_apply]
      right_inv := fun x => by
        show (F (t, (F.symm (t, x)).2)).2 = x
        rw [show (t, (F.symm (t, x)).2) = F.symm (t, x) from Prod.ext (hFs (t, x)).symm rfl,
          F.apply_symm_apply]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨G, continuous_snd.comp F.continuous, Homeomorph.ext fun x =>
    congrArg Prod.snd (hF0 x), ?_⟩
  exact congrArg (· '' A) (funext fun x => congrArg Prod.snd (hF1 x))

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]

omit [T2Space M] in
/-- A two-sided torus has a collar in the interior inside any open set about it. -/
theorem exists_collar {T : Set M} (φ : T ≃ₜ Circle × Circle) (h2 : IsTwoSided T) {U : Set M}
    (hU : IsOpen U) (hTU : T ⊆ U) :
    ∃ d : (Circle × Circle) × ℝ → M, IsOpenEmbedding d ∧ range d ⊆ U ∩ (𝓡∂ 3).interior M ∧
      range (fun k => d (k, 0)) = T := by
  have : CompactSpace T := φ.symm.compactSpace
  have hT : IsCompact T := isCompact_iff_compactSpace.2 this
  obtain ⟨b, hb, h0, hn, -⟩ := isTwoSided_iff.1 h2
  obtain ⟨c, hc, hc0⟩ := exists_isOpenEmbedding_real_of_bicollarNhd hT hb h0 hn
  obtain ⟨u, v, -, hv, hu, h0v, huv⟩ := generalized_tube_lemma (isCompact_univ (X := T))
    (isCompact_singleton (x := (0 : ℝ))) (hU.preimage hc.continuous) (by
      rintro ⟨x, t⟩ ⟨-, rfl⟩
      show c (x, 0) ∈ U
      rw [hc0]
      exact hTU x.2)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
  let s : ℝ → ℝ := fun t => ε / 2 * Real.arctan t
  have hs : IsOpenEmbedding s :=
    (Homeomorph.mulLeft₀ (ε / 2) (by positivity)).isOpenEmbedding.comp
      ⟨Real.arctan_strictMono.isEmbedding_of_ordConnected
        (by rw [Real.range_arctan]; exact ordConnected_Ioo),
        by rw [Real.range_arctan]; exact isOpen_Ioo⟩
  let d : (Circle × Circle) × ℝ → M := fun p => c (φ.symm p.1, s p.2)
  have hd : IsOpenEmbedding d := hc.comp (φ.symm.isOpenEmbedding.prodMap hs)
  have hdU : range d ⊆ U := range_subset_iff.2 fun p => huv ⟨hu (mem_univ _), hball (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_mul,
      abs_of_pos (half_pos hε)]
    calc ε / 2 * |Real.arctan p.2| < ε / 2 * 2 := by
          refine mul_lt_mul_of_pos_left ?_ (half_pos hε)
          have := Real.neg_pi_div_two_lt_arctan p.2
          have := Real.arctan_lt_pi_div_two p.2
          have := Real.pi_le_four
          rw [abs_lt]
          constructor <;> linarith
      _ = ε := by ring)⟩
  obtain ⟨X, _, _, _, _, κ, -, hκo, hκr⟩ := Canon.exists_interiorManifold_of_equiv
    (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ) (E' := EuclideanSpace ℝ (Fin 3))
    (ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod]))
  have hdi : range d ⊆ (𝓡∂ 3).interior M := range_subset_iff.2 fun p => by
    obtain ⟨z, rfl⟩ : p ∈ range κ := by
      rw [hκr, ModelWithCorners.interior_eq_univ]
      exact mem_univ p
    rw [← ModelWithCorners.compl_boundary, ← TopManifold.boundary_eq_modelBoundary, mem_compl_iff,
      show d (κ z) = (d ∘ κ) z from rfl,
      TopManifold.mem_boundary_iff_of_isOpenEmbedding (hd.comp hκo),
      TopManifold.boundary_eq_empty_of_chartedSpace]
    exact notMem_empty z
  refine ⟨d, hd, subset_inter hdU hdi, ?_⟩
  have hd0 : (fun k => d (k, 0)) = Subtype.val ∘ φ.symm := funext fun k => by
    show c (φ.symm k, ε / 2 * Real.arctan 0) = φ.symm k
    rw [Real.arctan_zero, mul_zero, hc0]
  rw [hd0, φ.symm.surjective.range_comp, Subtype.range_coe]

variable [IsManifold (𝓡∂ 3) ∞ M]

/-- A collar in the interior becomes smooth after an isotopy supported in it. -/
theorem exists_isotopic_smooth_collar {d : (Circle × Circle) × ℝ → M} (hd : IsOpenEmbedding d)
    (hdi : range d ⊆ (𝓡∂ 3).interior M) :
    ∃ (h : M ≃ₜ M) (e : (Circle × Circle) × ℝ → M), Canon.IsIsotopicToIdRel (range d)ᶜ h ∧
      IsOpenEmbedding e ∧
      (∀ p, IsLocalDiffeomorphAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ e p) ∧
      range e ⊆ range d ∧ ∀ k, e (k, 0) = h (d (k, 0)) := by
  obtain ⟨N, _, _, _, _, κ, hκd, hκo, hκr⟩ := Canon.exists_interiorManifold_of_equiv
    (𝓡∂ 3) M (E' := EuclideanSpace ℝ (Fin 3)) (ContinuousLinearEquiv.refl ℝ _)
  choose dN hdN using fun p => (hκr.superset (hdi ⟨p, rfl⟩) : d p ∈ range κ)
  have hdNo : IsOpenEmbedding dN :=
    IsOpenEmbedding.of_comp dN hκo (by rwa [show κ ∘ dN = d from funext hdN])
  obtain ⟨Ψ, e, K, hK, hKd, hiso, -, he, hed, heK, he0⟩ :=
    NormalSurfaces.TorusUniqueness.exists_isotopic_smooth_collar hdNo
  obtain ⟨h, hh, hhκ, -⟩ := hiso.exists_extend hκo hK subset_rfl
  have hKd' : κ '' K ⊆ range d := image_subset_iff.2 fun z hz => by
    obtain ⟨p, rfl⟩ := hKd hz
    exact ⟨p, (hdN p).symm⟩
  refine ⟨h, κ ∘ e, hh.mono fun y hy => .inl fun hy' => hy (hKd' hy'), hκo.comp he,
    fun p => (hed p).comp (K := 𝓡∂ 3) (P := M) (hκd _), range_subset_iff.2 fun p =>
      hKd' (mem_image_of_mem κ (heK ⟨p, rfl⟩)), fun k => ?_⟩
  rw [comp_apply, he0, ← hdN, hhκ]

omit [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- Isotopies supported in disjoint sets make one isotopy. -/
theorem exists_isIsotopicToIdRel_of_pairwise_disjoint {ι : Type*} (t : Finset ι) (U : ι → Set M)
    (hU : Pairwise (Disjoint on U)) (ψ : ι → M ≃ₜ M)
    (hψ : ∀ i, Canon.IsIsotopicToIdRel (U i)ᶜ (ψ i)) :
    ∃ h : M ≃ₜ M, Canon.IsIsotopicToIdRel (⋃ i ∈ t, U i)ᶜ h ∧
      ∀ i ∈ t, EqOn h (ψ i) (U i) := by
  classical
  have hfix : ∀ (A : Set M) (f : M ≃ₜ M), Canon.IsIsotopicToIdRel A f → ∀ x ∈ A, f x = x := by
    rintro A f ⟨F, -, -, hF1, hFA⟩ x hx
    exact congrArg Prod.snd ((hF1 x).symm.trans (hFA 1 x hx))
  induction t using Finset.induction_on with
  | empty => exact ⟨Homeomorph.refl M, Canon.isIsotopicToIdRel_refl _, by simp⟩
  | @insert a t hat ih =>
    obtain ⟨h, hh, heq⟩ := ih
    have hne : ∀ i ∈ t, ∀ x ∈ U i, x ∉ U a := fun i hi x hx hxa =>
      disjoint_left.1 (hU fun hia : i = a => hat (hia ▸ hi)) hx hxa
    refine ⟨(ψ a).trans h, ((hψ a).mono ?_).trans (hh.mono ?_), fun i hi x hx => ?_⟩
    · exact compl_subset_compl.2 (subset_biUnion_of_mem (Finset.mem_insert_self a t))
    · exact compl_subset_compl.2 (biUnion_subset_biUnion_left fun i hi =>
        Finset.mem_insert_of_mem hi)
    show h (ψ a x) = ψ i x
    rcases Finset.mem_insert.1 hi with rfl | hit
    · refine hfix _ _ hh _ fun hmem => ?_
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hmem
      by_cases hψx : ψ i x ∈ U i
      · exact hne j hj _ hxj hψx
      · exact hψx (((ψ i).injective (hfix _ _ (hψ i) _ hψx)).symm ▸ hx)
    · rw [hfix _ _ (hψ a) x (hne i hit x hx)]
      exact heq i hit hx

/-- **A geometric family made smooth.** The end of an isotopy of the identity that fixes the
boundary carries finitely many disjoint two-sided incompressible tori onto the tori of a family
of smooth bands. -/
theorem exists_bandFamily {𝒯 : Set (Set M)} (hfin : 𝒯.Finite) (hdis : 𝒯.PairwiseDisjoint id)
    (htori : ∀ T ∈ 𝒯, Nonempty (T ≃ₜ Circle × Circle) ∧ IsTwoSided T ∧ IsIncompressible T) :
    ∃ (h : M ≃ₜ M) (S : NormalSurfaces.TorusUniqueness.BandFamily M),
      Canon.IsIsotopicToIdRel ((𝓡∂ 3).boundary M) h ∧ S.tori = Set.image h '' 𝒯 := by
  classical
  have : Finite 𝒯 := hfin.to_subtype
  obtain ⟨m, ⟨σ⟩⟩ := Finite.exists_equiv_fin 𝒯
  let T : Fin m → Set M := fun i => σ.symm i
  have hT : ∀ i, T i ∈ 𝒯 := fun i => (σ.symm i).2
  let φ : ∀ i, T i ≃ₜ Circle × Circle := fun i => (htori _ (hT i)).1.some
  have hc : ∀ i, IsCompact (T i) := fun i =>
    have := (φ i).symm.compactSpace
    isCompact_iff_compactSpace.2 this
  have hnhds : Pairwise (Disjoint on fun i => 𝓝ˢ (T i)) := fun i j hij =>
    (SeparatedNhds.of_isCompact_isCompact (hc i) (hc j)
      (hdis (hT i) (hT j) fun h => hij (σ.symm.injective (Subtype.ext h)))).disjoint_nhdsSet
  obtain ⟨W, hW, hWdis⟩ := hnhds.exists_mem_filter_of_disjoint
  choose U hU hTU hUW using fun i => mem_nhdsSet_iff_exists.1 (hW i)
  have hUdis : Pairwise (Disjoint on U) := fun i j hij => (hWdis hij).mono (hUW i) (hUW j)
  choose d hd hdU hd0 using fun i => exists_collar (φ i) (htori _ (hT i)).2.1 (hU i) (hTU i)
  choose ψ e hψ he hed hed' he0 using fun i =>
    exists_isotopic_smooth_collar (hd i) ((hdU i).trans inter_subset_right)
  have hsub : ∀ i, range (d i) ⊆ U i := fun i => (hdU i).trans inter_subset_left
  obtain ⟨h, hh, heq⟩ := exists_isIsotopicToIdRel_of_pairwise_disjoint Finset.univ
    (fun i => range (d i)) (fun i j hij => (hUdis hij).mono (hsub i) (hsub j)) ψ hψ
  have hmid : ∀ i, range (fun k => e i (k, 0)) = h '' T i := fun i => by
    rw [← hd0 i, ← range_comp]
    exact congrArg range (funext fun k =>
      (he0 i k).trans (heq i (Finset.mem_univ i) ⟨(k, 0), rfl⟩).symm)
  let S : NormalSurfaces.TorusUniqueness.BandFamily M :=
    { n := m
      band := e
      isOpenEmbedding := he
      isLocalDiffeomorphAt := hed
      pairwise_disjoint := fun i j hij =>
        (hUdis hij).mono ((hed' i).trans (hsub i)) ((hed' j).trans (hsub j))
      range_subset_interior := fun i => (hed' i).trans ((hdU i).trans inter_subset_right)
      isPi1Injective := fun i => by
        have hconn : IsConnected (T i) :=
          isConnected_iff_connectedSpace.2 ((φ i).symm.surjective.connectedSpace (φ i).symm.continuous)
        obtain ⟨-, h2, hinc⟩ := htori _ (hT i)
        rw [hmid]
        exact (hinc.toOther h2 hconn).isPi1Injective.image h }
  refine ⟨h, S, hh.mono fun x hx hmem => ?_, ?_⟩
  · obtain ⟨i, -, hxi⟩ := mem_iUnion₂.1 hmem
    have hint := (hdU i hxi).2
    rw [← ModelWithCorners.compl_boundary] at hint
    exact hint hx
  · show range (fun i => range fun k => e i (k, 0)) = _
    rw [funext hmid, range_comp' (Set.image h) T]
    refine congrArg (Set.image h '' ·) (Subset.antisymm (range_subset_iff.2 hT) fun R hR =>
      ⟨σ ⟨R, hR⟩, ?_⟩)
    exact congrArg Subtype.val (σ.symm_apply_apply _)

end GeometricDecompositionSmoothing

end Manifold3

end
