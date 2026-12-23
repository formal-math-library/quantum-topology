/-
Generic paths of structures on the symmetric product of the surface of a balanced diagram meet.
-/
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Taming
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath
import Canon.Lemmas.HeegaardFloer.GenericPathIntersection
import Canon.Lemmas.Sutured.FloerDataExists
import Canon.Lemmas.Sutured.PathClamp
import Canon.Sutured.Floer

/-!
# Generic paths on a balanced diagram

The surface of a balanced diagram is not compact, but nearly symmetric structures are the complex
structure outside a compact part of the symmetric product.  So their paths form a Baire space, the
constant path at the complex structure has a neighbourhood of paths inside any given
neighbourhood of that structure, and two properties that hold for generic paths hold for some
common path.

## Main results

* `HeegaardFloer.eventually_forall_mem_of_mem_nhds`: near a constant path all members of a path
  are near its value.
* `Sutured.SurfaceFloerData.baireSpace_nearlySymmetricPaths`: the Baire property.
* `Sutured.SurfaceFloerData.HoldsForGenericPath.mono`: monotonicity.
* `Sutured.SurfaceFloerData.HoldsForGenericPath.exists_and`: a common path.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis FloerAnalysis.PathSpace

noncomputable section

namespace HeegaardFloer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The constant path at a field of endomorphisms. -/
abbrev constantPath (F : EndomorphismField 𝓘(ℝ, E) X) : Family E X :=
  fun _ => F

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The derivatives of the coefficients of the constant path at a member of a path are those of
the path, without the direction of the parameter. -/
theorem coeffDeriv_const_apply {J : Family E X}
    (hJ : ∀ x, ContDiffOn ℝ ∞ (coefficients J x) (chartDomain E x)) (x₀ : X) (k : ℕ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {p : ℝ × E} (hp : p ∈ chartDomain E x₀) :
    coeffDeriv (constantPath (J s)) x₀ k p =
      (coeffDeriv J x₀ k (s, p.2)).compContinuousLinearMap fun _ =>
        (ContinuousLinearMap.inr ℝ ℝ E).comp (ContinuousLinearMap.snd ℝ ℝ E) := by
  let pr : ℝ × E →L[ℝ] ℝ × E :=
    (ContinuousLinearMap.inr ℝ ℝ E).comp (ContinuousLinearMap.snd ℝ ℝ E)
  let A : ℝ × E →ᴬ[ℝ] ℝ × E := pr.toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (ℝ × E) (s, (0 : E))
  have hA : ∀ q : ℝ × E, A q = (s, q.2) := fun q => by simp [A, pr]
  have hAl : A.contLinear = pr := by simp [A]
  have hu : UniqueDiffOn ℝ (chartDomain E x₀) :=
    (uniqueDiffOn_Icc zero_lt_one).prod (isOpen_extChartAt_target x₀).uniqueDiffOn
  have hsub : chartDomain E x₀ ⊆ A ⁻¹' chartDomain E x₀ := fun q hq => by
    rw [mem_preimage, hA]
    exact ⟨hs, hq.2⟩
  have h := ((((hJ x₀).of_le (m := (k : ℕ∞ω)) (by exact_mod_cast le_top)).ftaylorSeriesWithin
    hu).comp_continuousAffineMap A).mono hsub
  have h2 := (h.eq_iteratedFDerivWithin_of_uniqueDiffOn le_rfl hu hp).symm
  simp only [Function.comp_def, hA, hAl] at h2
  exact h2

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- Near a constant path the members `J_s`, `0 ≤ s ≤ 1`, of a smooth path all lie in a given
neighbourhood of its value. -/
theorem eventually_forall_mem_of_mem_nhds {Q : Set (Family E X)}
    (hQ : ∀ J ∈ Q, ∀ x, ContDiffOn ℝ ∞ (coefficients J x) (chartDomain E x))
    {F : EndomorphismField 𝓘(ℝ, E) X} (hF : (constantPath F) ∈ Q)
    {U : Set (EndomorphismField 𝓘(ℝ, E) X)} (hU : U ∈ 𝓝 F) :
    ∀ᶠ J in 𝓝[Q] (constantPath F), ∀ s ∈ Icc (0 : ℝ) 1, J s ∈ U := by
  suffices h : Tendsto (fun a : Family E X × ℝ => constantPath (a.1 a.2))
      (𝓝[Q] (constantPath F) ×ˢ 𝓟 (Icc (0 : ℝ) 1)) (𝓝 (constantPath F)) by
    obtain ⟨V, hV, hVU⟩ :=
      (@mem_nhds_induced _ _ (smoothPathTopology 𝓘(ℝ, E)) constantPath F U).1 hU
    exact (eventually_prod_principal_iff.1 (h.eventually hV)).mono fun J hJ s hs => hVU (hJ s hs)
  refine tendsto_nhds_iff.2 fun x₀ k K hK hKs => tendstoUniformlyOn_deriv_iff.2 fun ε hε => ?_
  set K' : Set (ℝ × E) := Icc (0 : ℝ) 1 ×ˢ (Prod.snd '' K) with hK'
  have hK's : K' ⊆ chartDomain E x₀ :=
    prod_mono Subset.rfl (image_subset_iff.2 fun q hq => (hKs hq).2)
  have hev := tendstoUniformlyOn_deriv_iff.1
    (tendsto_nhds_iff.1 (tendsto_id'.2 (nhdsWithin_le_nhds (a := constantPath F) (s := Q))) x₀ k K'
      (isCompact_Icc.prod (hK.image continuous_snd)) hK's) ε hε
  refine eventually_prod_principal_iff.2 ?_
  filter_upwards [hev, self_mem_nhdsWithin] with J hJ hJQ s hs p hp
  have hnorm : ‖(ContinuousLinearMap.inr ℝ ℝ E).comp (ContinuousLinearMap.snd ℝ ℝ E)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
      simp [Prod.norm_def]
  have e0 := coeffDeriv_const_apply (J := (constantPath F)) (hQ _ hF) x₀ k hs (hKs hp)
  rw [show coeffDeriv (constantPath (J s)) x₀ k p = _ from
      coeffDeriv_const_apply (hQ J hJQ) x₀ k hs (hKs hp), e0]
  refine lt_of_le_of_lt ?_ (hJ (s, p.2) ⟨hs, p, hp, rfl⟩)
  refine (le_of_eq (dist_eq_norm (E := ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × E)
    (E →L[ℝ] E)) _ _)).trans (le_trans ?_ (le_of_eq (dist_eq_norm (E := ContinuousMultilinearMap ℝ
      (fun _ : Fin k => ℝ × E) (E →L[ℝ] E)) _ _).symm))
  refine le_trans (le_of_eq ?_) ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (coeffDeriv (constantPath F) x₀ k (s, p.2) - coeffDeriv J x₀ k (s, p.2))
    fun _ => (ContinuousLinearMap.inr ℝ ℝ E).comp (ContinuousLinearMap.snd ℝ ℝ E)).trans ?_)
  · congr 1
  · exact mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => hnorm)

end HeegaardFloer

namespace Sutured.SurfaceFloerData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface]
  {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}

/-- The paths of the data are the nearly symmetric paths. -/
theorem nearlySymmetricPaths_structures :
    nearlySymmetricPaths SymmetricProductSpace.mk T.nearDiagonal T.metric T.structures =
      {J : Family (Fin D.size → ℂ) D.SymProduct |
        IsNearlySymmetricPathFor SymmetricProductSpace.mk T.nearDiagonal T.metric J} :=
  HeegaardFloer.HoldsForGenericPath.nearlySymmetricPaths_eq_setOf T.exists_isNearlySymmetric

/-- Off the open set of the data only tuples in a compact part of the surface remain. -/
theorem isCompact_compl_nearDiagonal :
    IsCompact ((SymmetricProductSpace.mk : (Fin D.size → D.Surface) → _) ⁻¹' T.nearDiagonal)ᶜ := by
  obtain ⟨J, hJ⟩ := T.exists_isNearlySymmetric
  obtain ⟨K, hK, hKV⟩ := T.exists_compact
  refine (isCompact_univ_pi fun _ : Fin D.size => hK).of_isClosed_subset
    (hJ.1.2.2.1.preimage SymmetricProductSpace.mk.continuous).isClosed_compl fun p hp k _ => ?_
  by_contra hk
  exact hp (hKV p ⟨k, hk⟩)

variable (T) in
/-- The paths of the data form a Baire space. -/
theorem baireSpace_nearlySymmetricPaths :
    BaireSpace (nearlySymmetricPaths SymmetricProductSpace.mk T.nearDiagonal T.metric
      T.structures) := by
  have := D.secondCountableTopology_surface
  have : LindelofSpace (SymmetricProductSpace D.Surface D.size) :=
    isLindelof_univ_iff.1 ((SymmetricProductSpace.mk_surjective (S := D.Surface)
      (d := D.size)).range_eq ▸ isLindelof_range SymmetricProductSpace.mk.continuous)
  obtain ⟨J, hJ⟩ := T.exists_isNearlySymmetric
  rw [nearlySymmetricPaths_structures]
  exact baireSpace_isNearlySymmetricPathFor_of_isCompact isCompact_compl_nearDiagonal
    hJ.1.2.2.2.1

/-- A weaker property holds for a generic path too. -/
theorem HoldsForGenericPath.mono {P Q : T.Path → Prop} (h : T.HoldsForGenericPath P)
    (hPQ : ∀ J, P J → Q J) : T.HoldsForGenericPath Q := by
  obtain ⟨U, hU, hj, G, hG, hd, hP⟩ := h
  exact ⟨U, hU, hj, G, hG, hd, fun J hJ =>
    let ⟨p, hp, hPp⟩ := hP J hJ
    ⟨p, hp, hPQ p hPp⟩⟩

/-- A property of all paths holds for a generic path. -/
theorem holdsForGenericPath_of_forall {P : T.Path → Prop} (h : ∀ J, P J) :
    T.HoldsForGenericPath P :=
  ⟨univ, isOpen_univ, mem_univ _, univ, IsGδ.univ, dense_univ, fun J _ => by
    obtain ⟨p, hp, -⟩ := T.existsUnique_path_eqOn (J := J.1)
      ⟨J.2.1, fun s hs => (J.2.2 s hs).1⟩
    exact ⟨p, hp, h p⟩⟩

/-- Two properties that hold for a generic path hold together for some path. -/
theorem HoldsForGenericPath.exists_and {P Q : T.Path → Prop} (hP : T.HoldsForGenericPath P)
    (hQ : T.HoldsForGenericPath Q) : ∃ J, P J ∧ Q J := by
  obtain ⟨U, hU, hj, G, hG, hGd, hP⟩ := hP
  obtain ⟨U', hU', hj', G', hG', hG'd, hQ⟩ := hQ
  obtain ⟨F, hF⟩ := id T.exists_isNearlySymmetric
  have := T.baireSpace_nearlySymmetricPaths
  let N := nearlySymmetricPaths SymmetricProductSpace.mk T.nearDiagonal T.metric T.structures
  let c : Family (Fin D.size → ℂ) D.SymProduct := constantPath (complexStructure D.SymProduct)
  have hN : N = {J : Family (Fin D.size → ℂ) D.SymProduct |
      IsNearlySymmetricPathFor SymmetricProductSpace.mk T.nearDiagonal T.metric J} :=
    nearlySymmetricPaths_structures
  have hc : c ∈ N := hN.symm.subset
    (ComplexStructurePath.isNearlySymmetricPathFor_smul_I hF.1.2.2.2.1 T.metric)
  have hsmooth : ∀ J ∈ N, ∀ x,
      ContDiffOn ℝ ∞ (coefficients J x) (chartDomain (Fin D.size → ℂ) x) := fun J hJ =>
    (mem_smoothPaths_iff.2 ⟨(hN.subset hJ).1, (hN.subset hJ).2.1⟩).1
  obtain ⟨W, hWO, hW, hcW⟩ := mem_nhdsWithin.1
    (eventually_forall_mem_of_mem_nhds hsmooth (F := complexStructure D.SymProduct) hc
      ((hU.inter hU').mem_nhds ⟨hj, hj'⟩))
  have hsub : ∀ J : N, J.1 ∈ W → ∀ s ∈ Icc (0 : ℝ) 1, J.1 s ∈ U ∧ J.1 s ∈ U' :=
    fun J hJ => hcW ⟨hJ, J.2⟩
  have hWsub : IsOpen (Subtype.val ⁻¹' W : Set N) := hWO.preimage (continuous_subtype_val (p := fun J => J ∈ N))
  let B := (Subtype.val ⁻¹' W : Set N)
  have : BaireSpace B := hWsub.baireSpace
  let toU : B → nearlySymmetricPaths SymmetricProductSpace.mk T.nearDiagonal T.metric
      (T.structures ∩ U) := fun J =>
    ⟨J.1.1, J.1.2.1, fun s hs => ⟨J.1.2.2 s hs, (hsub J.1 J.2 s hs).1⟩⟩
  let toU' : B → nearlySymmetricPaths SymmetricProductSpace.mk T.nearDiagonal T.metric
      (T.structures ∩ U') := fun J =>
    ⟨J.1.1, J.1.2.1, fun s hs => ⟨J.1.2.2 s hs, (hsub J.1 J.2 s hs).2⟩⟩
  have hval : Continuous fun J : B => (J.1.1 : Family (Fin D.size → ℂ) D.SymProduct) :=
    continuous_subtype_val.comp continuous_subtype_val
  have key : ∀ {V : Set (EndomorphismField 𝓘(ℝ, Fin D.size → ℂ) D.SymProduct)}
      (f : B → nearlySymmetricPaths SymmetricProductSpace.mk T.nearDiagonal T.metric
        (T.structures ∩ V)), (∀ J, (f J).1 = J.1.1) → ∀ {H}, Dense H → Dense (f ⁻¹' H) := by
    intro V f hf H hH
    have hfc : Continuous f :=
      IsInducing.subtypeVal.continuous_iff.2 (hval.congr fun J => (hf J).symm)
    refine hH.preimage fun O hO => ?_
    obtain ⟨O₂, hO₂, rfl⟩ := isOpen_induced_iff.1 hO
    obtain ⟨O₁, hO₁, rfl⟩ := isOpen_induced_iff.1 hO₂
    refine isOpen_induced_iff.2 ⟨W ∩ O₁, hWO.inter hO₁, Set.ext fun J => ⟨fun hJ => ?_, ?_⟩⟩
    · exact ⟨⟨⟨J.1, J.2.1, fun s hs => (J.2.2 s hs).1⟩, hJ.1⟩, hJ.2, Subtype.ext (hf _)⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨(hf b).symm ▸ b.2, (hf b).symm ▸ hb⟩
  have hcont : Continuous toU := hval.subtype_mk _
  have hcont' : Continuous toU' := hval.subtype_mk _
  have : Nonempty B := ⟨⟨⟨c, hc⟩, hW⟩⟩
  obtain ⟨J, hJ, hJ'⟩ := ((key toU (fun _ => rfl) hGd).inter_of_Gδ (hG.preimage hcont)
    (hG'.preimage hcont') (key toU' (fun _ => rfl) hG'd)).nonempty
  obtain ⟨p, hp, hPp⟩ := hP _ hJ
  obtain ⟨p', hp', hQp⟩ := hQ _ hJ'
  have : p = p' := (T.existsUnique_path_eqOn (J := J.1.1)
    ⟨J.1.2.1, J.1.2.2⟩).unique hp hp'
  exact ⟨p, hPp, this ▸ hQp⟩

end Sutured.SurfaceFloerData
