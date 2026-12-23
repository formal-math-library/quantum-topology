import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.DevelopingMap
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.EndTube
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Deformation families from holonomy families

For parameters near zero the developing map is a local homeomorphism: on a compact set that
meets every orbit outside the deep horoballs its derivative stays invertible, in the deep
horoballs it is the model, and equivariance carries this everywhere.

## Main results

* `Canon.DeformedEnd.IsHolonomyFamily.exists_isDeformationFamily`
-/

noncomputable section

open Set Topology Metric
open scoped MatrixGroups ContDiff

namespace Canon.DeformedEnd

open UpperHalfSpace3 LatticeCusp CoreCover EquivariantForm

variable {ι V : Type*} [Fintype ι] {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  {g : ι → SL(2, ℂ)} {h : ι → ℝ} {m l : ι → Γ} {τ : ι → ℂ} {χ : Γ × V → Space → ℝ}
  {c : V → UpperHalfSpace3} {r : ℝ} {U : Set (ι → ℂ)}
  {ρ : (ι → ℂ) → Γ →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  {b : (ι → ℂ) → Γ × V → SL(2, ℂ)} {k : (ι → ℂ) → ι → SL(2, ℂ)} {T : (ι → ℂ) → ι → ℂ}

/-- A compact set meets every orbit that does not enter a horoball beyond twice its height. -/
theorem exists_isCompact_double (hD : IsCuspData Γ g h m l τ) :
    ∃ K : Set UpperHalfSpace3, IsCompact K ∧
      ∀ p, ∃ γ : Γ, γ • p ∈ K ∨ ∃ i, 2 * h i < ((g i)⁻¹ • γ • p).height := by
  obtain ⟨K, hK, hKcov⟩ := hD.exists_isCompact
  set S : ι → Set UpperHalfSpace3 := fun i => (fun x : (ℝ × ℝ) × ℝ =>
    g i • (⟨(x.1.1 : ℂ) + x.1.2 * τ i, max x.2 (h i),
      lt_max_of_lt_right (hD.height_pos i)⟩ : UpperHalfSpace3)) ''
        ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ Icc (h i) (2 * h i))
  refine ⟨K ∪ ⋃ i, S i, hK.union (isCompact_iUnion fun i =>
    ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).image
      ((continuous_const_smul _).comp (continuous_mk (by fun_prop) (by fun_prop) _))), fun p => ?_⟩
  obtain ⟨γ, hγ | ⟨i, hi⟩⟩ := hKcov p
  · exact ⟨γ, .inl (.inl hγ)⟩
  by_cases hd : 2 * h i < ((g i)⁻¹ • γ • p).height
  · exact ⟨γ, .inr ⟨i, hd⟩⟩
  obtain ⟨a, e, hae⟩ := hD.exists_lattice_smul_mem i ((hD.height_pos i).trans hi) rfl
  refine ⟨m i ^ a * l i ^ e * γ, .inl (.inr (mem_iUnion.2 ⟨i, ?_⟩))⟩
  rw [mul_smul]
  obtain ⟨x, hx, hxe⟩ := hae
  refine ⟨(x, _), ⟨hx, hi.le, not_lt.1 hd⟩, Eq.trans ?_ hxe⟩
  exact congrArg (g i • ·) (UpperHalfSpace3.ext rfl (max_eq_left hi.le))

/-- A holonomy family near the inclusion belongs to a deformation family with the same cusps. -/
theorem IsHolonomyFamily.exists_isDeformationFamily (hS : IsHolonomyFamily g m l τ U ρ b k T)
    (hD : IsCuspData Γ g h m l τ) (hχ : IsPartition g h c r χ)
    (hΓ : IsUniformizingGroup Γ (MulAction.orbitRel.Quotient Γ UpperHalfSpace3)) :
    ∃ U' ⊆ U, ∃ F : (ι → ℂ) → HyperbolicDevelopingPair Γ,
      IsDeformationFamily g τ (fun i => 2 * h i) U' F k T ∧ ∀ u ∈ U', (F u).holonomy = ρ u := by
  classical
  set D := developing g h τ χ ρ b k T
  set f : (ι → ℂ) × Space → Space := fun z => (D z.1 (euclideanChart.symm z.2)).toEuclidean
  have hopen : IsOpen (U ×ˢ upperHalf) :=
    hS.isOpen.prod (isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3)).continuous)
  have hf : ContDiffOn ℝ 1 f (U ×ˢ upperHalf) := contDiffOn_developing hD hS hχ
  have hf0 : ∀ v ∈ upperHalf, f (0, v) = v := fun v hv => by
    show (D 0 _).toEuclidean = v
    rw [show D 0 = id from developing_zero hD hS hχ, id_eq]
    exact euclideanChart.right_inv
      (by simpa [euclideanChart, range_toEuclidean, upperHalf] using hv)
  set G : (ι → ℂ) × Space → Space →L[ℝ] Space := fun z =>
    (fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ (ι → ℂ) Space)
  have hG : ∀ z ∈ U ×ˢ upperHalf, HasStrictFDerivAt (fun v => f (z.1, v)) (G z) z.2 := fun z hz =>
    ((hf.contDiffAt (hopen.mem_nhds hz)).hasStrictFDerivAt one_ne_zero).comp z.2
      ((hasStrictFDerivAt_const z.1 z.2).prodMk (hasStrictFDerivAt_id z.2))
  -- the derivative stays invertible near the compact set
  obtain ⟨K, hK, hKcov⟩ := exists_isCompact_double hD
  set W : Set ((ι → ℂ) × Space) :=
    U ×ˢ upperHalf ∩ G ⁻¹' range ((↑) : (Space ≃L[ℝ] Space) → Space →L[ℝ] Space)
  have hW : IsOpen W :=
    ((hf.continuousOn_fderiv_of_isOpen hopen le_rfl).clm_comp continuousOn_const
      ).isOpen_inter_preimage hopen ContinuousLinearEquiv.isOpen
  have hsub : ({0} : Set (ι → ℂ)) ×ˢ (UpperHalfSpace3.toEuclidean '' K) ⊆ W := by
    rintro ⟨u, v⟩ ⟨rfl, p, hp, rfl⟩
    have hmem : ((0 : ι → ℂ), p.toEuclidean) ∈ U ×ˢ upperHalf := ⟨hS.zero_mem, p.height_pos⟩
    refine ⟨hmem, ContinuousLinearEquiv.refl ℝ Space, ?_⟩
    refine ((hG _ hmem).hasFDerivAt.congr_of_eventuallyEq ?_).unique (hasFDerivAt_id _) |>.symm
    filter_upwards [(isOpen_lt continuous_const
      (EuclideanSpace.proj (2 : Fin 3)).continuous).mem_nhds p.height_pos] with v hv
    exact (hf0 v hv).symm
  obtain ⟨U₁, O, hU₁, -, h0, hKO, hUO⟩ :=
    generalized_tube_lemma isCompact_singleton (hK.image continuous_toEuclidean) hW hsub
  set U' := U ∩ U₁ ∩ ⋂ i, (U ∩ (fun u => (T u i).im) ⁻¹' {0}ᶜ)
  have hU' : IsOpen U' := (hS.isOpen.inter hU₁).inter <| isOpen_iInter_of_finite fun i =>
    (Complex.continuous_im.comp_continuousOn (hS.contDiffOn_modulus i).continuousOn
      ).isOpen_inter_preimage hS.isOpen isOpen_compl_singleton
  have hUU : U' ⊆ U := inter_subset_left.trans inter_subset_left
  have him : ∀ u ∈ U', ∀ i, (T u i).im ≠ 0 := fun u hu i => (mem_iInter.1 hu.2 i).2
  have hzero : (0 : ι → ℂ) ∈ U' := ⟨⟨hS.zero_mem, h0 rfl⟩, mem_iInter.2 fun i => ⟨hS.zero_mem, by
    show (T 0 i).im ≠ 0
    rw [hS.modulus_zero]
    exact hD.tau_im_ne_zero i⟩⟩
  have hlocal : ∀ u ∈ U', IsLocalHomeomorph (D u) := fun u hu => by
    refine IsLocalHomeomorph.mk _ fun p => ?_
    obtain ⟨γ, hγ⟩ := hKcov p
    -- a chart of the developing map at the translate of the point
    obtain ⟨e, he, hee⟩ : ∃ e : OpenPartialHomeomorph UpperHalfSpace3 UpperHalfSpace3,
        γ • p ∈ e.source ∧ EqOn (D u) e e.source := by
      rcases hγ with hγ | ⟨i, hi⟩
      · obtain ⟨hz, E, hE⟩ := hUO (show (u, (γ • p).toEuclidean) ∈ U₁ ×ˢ O from
          ⟨hu.1.2, hKO ⟨_, hγ, rfl⟩⟩)
        have h1 := hG _ hz
        rw [← hE] at h1
        refine ⟨(euclideanChart.trans (h1.toOpenPartialHomeomorph _)).trans euclideanChart.symm,
          ⟨⟨by simp [euclideanChart], h1.mem_toOpenPartialHomeomorph_source⟩, ?_⟩,
          fun q hq => ?_⟩
        · show f (u, (γ • p).toEuclidean) ∈ euclideanChart.target
          simp only [f, euclideanChart_symm_toEuclidean]
          exact euclideanChart.map_source (by simp [euclideanChart])
        · show D u q = euclideanChart.symm (f (u, q.toEuclidean))
          simp only [f, euclideanChart_symm_toEuclidean]
      · obtain ⟨e, he, hee⟩ := (((Homeomorph.smul (k u i)).isLocalHomeomorph.comp
          (isLocalHomeomorph_endModel (hD.tau_im_ne_zero i) (him u hu i) (u i))).comp
          (Homeomorph.smul (g i)⁻¹).isLocalHomeomorph) (γ • p)
        refine ⟨e.restrOpen {q | 2 * h i < ((g i)⁻¹ • q).height}
          (isOpen_lt continuous_const (continuous_height.comp (continuous_const_smul _))),
          ⟨he, hi⟩, fun q hq => ?_⟩
        show D u q = e q
        rw [← congrFun hee q]
        conv_lhs => rw [← smul_inv_smul (g i) q]
        exact developing_eq hD hS (hUU hu) hq.2
    refine ⟨((γ.1.toHomeomorph).toOpenPartialHomeomorph.trans e).transHomeomorph
      (ρ u γ).symm.toHomeomorph, ⟨trivial, he⟩, fun q hq => ?_⟩
    show D u q = (ρ u γ).symm (e (γ • q))
    rw [← hee (show γ • q ∈ e.source from hq.2)]
    show _ = (ρ u γ).symm (developing g h τ χ ρ b k T u (γ • q))
    rw [developing_smul hD hS hχ (hUU hu), IsometryEquiv.symm_apply_apply]
  let F : (ι → ℂ) → HyperbolicDevelopingPair Γ := fun u =>
    if hu : u ∈ U' then
      { developingMap := D u
        holonomy := ρ u
        isUniformizingGroup := hΓ
        isLocalHomeomorph := hlocal u hu
        map_smul := developing_smul hD hS hχ (hUU hu) }
    else
      { developingMap := id
        holonomy := Γ.subtype
        isUniformizingGroup := hΓ
        isLocalHomeomorph := (Homeomorph.refl _).isLocalHomeomorph
        map_smul := fun _ _ => rfl }
  have hF : ∀ u ∈ U', (F u).developingMap = D u ∧ (F u).holonomy = ρ u := fun u hu => by
    simp only [F, dif_pos hu, and_self]
  refine ⟨U', hUU, F, ?_, fun u hu => (hF u hu).2⟩
  exact
    { isOpen := hU'
      zero_mem := hzero
      developingMap_zero := (hF 0 hzero).1.trans (developing_zero hD hS hχ)
      continuousOn := by
        rw [isInducing_toEuclidean.continuousOn_iff]
        refine (hf.continuousOn.comp
          (continuous_fst.prodMk (continuous_toEuclidean.comp continuous_snd)).continuousOn
          fun z hz => ⟨hUU hz.1, z.2.height_pos⟩).congr fun z hz => ?_
        simp [f, (hF z.1 hz.1).1, euclideanChart_symm_toEuclidean]
      continuousOn_conjugator := fun i a b => (hS.contDiffOn_conjugator i a b).continuousOn.mono hUU
      continuousOn_modulus := continuousOn_pi.2 fun i =>
        (hS.contDiffOn_modulus i).continuousOn.mono hUU
      modulus_zero := hS.modulus_zero
      modulus_im_ne_zero := him
      developingMap_eq := fun u hu i p hp => by
        rw [(hF u hu).1]
        exact developing_eq hD hS (hUU hu) hp }

end Canon.DeformedEnd

end
