import Canon.Lemmas.MicrolocalSheaf.Assembly.ChartPullBack
import Canon.Lemmas.MicrolocalSheaf.Assembly.KernelClasses

/-!
# The equivalence of classes of a chart fragment

For a chart fragment `a` on `M` and a time function on the parameters, linear in linear
coordinates, inverse image along the graph of the time function is an equivalence between the
classes of the lift and of the slice of an admissible set of covectors. Over the chart this is
the statement on the model space; off the support of the profile the fragment is the identity and
the statement is propagation along the line.

## Main statements

* `MicrolocalSheaf.ChartFragment.isEquivalenceOn_timeGraph`.
-/

universe w w' u

open CategoryTheory TopologicalSpace Set TopCat.Sheaf.Microlocal
open scoped Manifold ContDiff

noncomputable section

namespace MicrolocalSheaf

variable (k : Type u) [Field k]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} k)]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {P : Type u} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold I' ∞ P]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [I'.Boundaryless] [IsManifold I' ∞ P]
  [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The constant family moves no set of covectors. -/
theorem familySlice_snd (σ : P → ℝ)
    (B : Set (Manifold.CotangentBundle (𝓘(ℝ, E).prod I') (M × P))) :
    familySlice (Prod.snd : ℝ × Manifold.CotangentBundle 𝓘(ℝ, E) M → _) σ B = B := by
  have h0 : ∀ q : Manifold.CotangentBundle (𝓘(ℝ, E).prod I') (M × P),
      timeCovariable (Prod.snd : ℝ × Manifold.CotangentBundle 𝓘(ℝ, E) M → _)
        (σ q.proj.2, basePart q) = 0 := fun q ↦ by
    simp [timeCovariable, mfderiv_const]
    exact map_zero _
  have key : ∀ q : Manifold.CotangentBundle (𝓘(ℝ, E).prod I') (M × P),
      (covector (basePart q)).coprod (parameterPart q + timeCovariable
        (Prod.snd : ℝ × Manifold.CotangentBundle 𝓘(ℝ, E) M → _) (σ q.proj.2, basePart q) •
          timeDifferential I' σ q.proj.2) = (q.2 : E × E' →L[ℝ] ℝ) := fun q ↦ by
    rw [h0, zero_smul, add_zero]
    exact ContinuousLinearMap.coprod_comp_inl_inr _
  ext Q
  constructor
  · rintro ⟨q, hq, h₁, h₂⟩
    convert hq
    exact cotangent_ext h₁ (h₂.trans (key q))
  · exact fun hQ ↦ ⟨Q, hQ, rfl, (key Q).symm⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [I'.Boundaryless] [IsManifold I' ∞ P]
  [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Pull back along an embedding of the base keeps a set of covectors admissible. -/
theorem IsAdmissible.restrictCovectors {E₀ : Type*} [NormedAddCommGroup E₀]
    [InnerProductSpace ℝ E₀] {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace E₀ M₀]
    {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
    {I'' : ModelWithCorners ℝ E'' H''} {P' : Type*} [TopologicalSpace P'] [ChartedSpace H'' P']
    {ι : M₀ → M} {π : P' → P} (hι : IsSmoothOpenEmbedding 𝓘(ℝ, E₀) 𝓘(ℝ, E) ι)
    (hπ : MDifferentiable I'' I' π)
    {B : Set (Manifold.CotangentBundle (𝓘(ℝ, E).prod I') (M × P))} (hB : IsAdmissible B) :
    IsAdmissible (MicrolocalSheaf.restrictCovectors (𝓘(ℝ, E₀).prod I'') (𝓘(ℝ, E).prod I')
      (Prod.map ι π) B) := by
  rintro r ⟨q, hq, h₁, h₂⟩ h0
  obtain ⟨⟨q', rfl, e₁, e₂⟩, -, -⟩ :=
    parts_of_restrict (hι.contMDiff.mdifferentiable one_ne_zero) hπ ⟨q, rfl, h₁, h₂⟩
  refine hB q hq (ContinuousLinearMap.ext fun v ↦ ?_)
  obtain ⟨u, rfl⟩ := hι.surjective_mfderiv (basePart r).proj v
  exact (DFunLike.congr_fun e₂ u).symm.trans (DFunLike.congr_fun h0 u)

/-- The inclusion of the product of an open subset of the base with the parameters. -/
abbrev baseInclusion (U : Opens M) (Q : Type u) [TopologicalSpace Q] :
    TopCat.of (U × Q) ⟶ TopCat.of (M × Q) :=
  TopCat.ofHom ⟨Prod.map (Subtype.val : U → M) id, by fun_prop⟩

variable {E₀ : Type u} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {P₀ : Type u} [NormedAddCommGroup P₀] [NormedSpace ℝ P₀] [FiniteDimensional ℝ P₀]

/-- The equivalence of a chart fragment along the graph of a time function, from the equivalence
on the model space and from propagation along the line. -/
theorem ChartFragment.isEquivalenceOn_timeGraph [T2Space M]
    (hmodel : ∀ a : ChartFragment ℝ E₀ E₀, a.chart = OpenPartialHomeomorph.refl E₀ →
      (∀ x w, a.profile (0, x, w) = 0) → ∀ (σ : P₀ →L[ℝ] ℝ)
        (B : Set (Manifold.CotangentBundle (𝓘(ℝ, E₀).prod 𝓘(ℝ, P₀)) (E₀ × P₀))),
        IsAdmissible B → (derivedPullback k (timeGraph (M := E₀) (σ : C(P₀, ℝ)))).IsEquivalenceOn
          (microClass (𝓘(ℝ, E₀).prod (𝓘(ℝ, P₀).prod 𝓘(ℝ, ℝ))) (familyLift a.toMap B))
          (microClass (𝓘(ℝ, E₀).prod 𝓘(ℝ, P₀)) (familySlice a.toMap σ B)))
    (hprop : ∀ (U : Opens M) (σ : C(P, ℝ)), ContMDiff I' 𝓘(ℝ, ℝ) ∞ σ →
      ∀ B : Set (Manifold.CotangentBundle (𝓘(ℝ, E).prod I') (U × P)),
        (derivedPullback k (timeGraph (M := U) σ)).IsEquivalenceOn
          (microClass (𝓘(ℝ, E).prod (I'.prod 𝓘(ℝ, ℝ)))
            (familyLift (Prod.snd : ℝ × Manifold.CotangentBundle 𝓘(ℝ, E) U → _) B))
          (microClass (𝓘(ℝ, E).prod I') B))
    (L : E₀ ≃ₗᵢ[ℝ] E) (d : P ≃ₘ⟮I', 𝓘(ℝ, P₀)⟯ P₀)
    (a : ChartFragment ℝ E M) (h0 : ∀ x w, a.profile (0, x, w) = 0) (σ₀ : P₀ →L[ℝ] ℝ)
    (σ : C(P, ℝ)) (hσ : ∀ p, σ p = σ₀ (d p))
    {B : Set (Manifold.CotangentBundle (𝓘(ℝ, E).prod I') (M × P))} (hB : IsAdmissible B) :
    (derivedPullback k (timeGraph (M := M) σ)).IsEquivalenceOn
      (microClass (𝓘(ℝ, E).prod (I'.prod 𝓘(ℝ, ℝ))) (familyLift a.toMap B))
      (microClass (𝓘(ℝ, E).prod I') (familySlice a.toMap σ B)) := by
  have hσ' : ⇑σ = σ₀ ∘ d := funext hσ
  have hσs : ContMDiff I' 𝓘(ℝ, ℝ) ∞ σ := by
    rw [hσ']
    exact σ₀.contDiff.contMDiff.comp d.contMDiff
  have hι := a.isSmoothOpenEmbedding_chartInclusion L
  have hπ : IsSmoothOpenEmbedding 𝓘(ℝ, P₀) I' d.symm :=
    .of_inverse (d.symm.contMDiff.of_le (by simp)) (d.contMDiff.of_le (by simp))
      d.apply_symm_apply d.symm_apply_apply
  have hπd : MDifferentiable 𝓘(ℝ, P₀) I' d.symm := hπ.contMDiff.mdifferentiable one_ne_zero
  have hid : MDifferentiable I' I' (id : P → P) := mdifferentiable_id
  have hjU := hι.prodMap (hπ.prodMap (IsSmoothOpenEmbedding.refl (I := 𝓘(ℝ, ℝ)) (M := ℝ)))
  have hjV : ∀ U : Opens M, IsSmoothOpenEmbedding (𝓘(ℝ, E).prod (I'.prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, E).prod (I'.prod 𝓘(ℝ, ℝ))) (baseInclusion U (P × ℝ)) := fun U ↦
    (IsSmoothOpenEmbedding.subtypeVal U).prodMap .refl
  have hiV : ∀ U : Opens M, IsSmoothOpenEmbedding (𝓘(ℝ, E).prod I') (𝓘(ℝ, E).prod I')
      (baseInclusion U P) := fun U ↦ (IsSmoothOpenEmbedding.subtypeVal U).prodMap .refl
  -- the three patches
  let U₁ : Opens M := ⟨a.chart.source, a.chart.open_source⟩
  let PU : SlicePatch (timeGraph (M := M) σ) :=
    { source := TopCat.of (E₀ × P₀)
      target := TopCat.of (E₀ × (P₀ × ℝ))
      incl := TopCat.ofHom ⟨Prod.map (a.chartInclusion L) d.symm,
        (hι.prodMap hπ).contMDiff.continuous⟩
      incl' := TopCat.ofHom ⟨Prod.map (a.chartInclusion L) (Prod.map d.symm id),
        hjU.contMDiff.continuous⟩
      slice := timeGraph (M := E₀) (σ₀ : C(P₀, ℝ))
      isOpenEmbedding_incl := (hι.prodMap hπ).isOpenEmbedding
      isOpenEmbedding_incl' := hjU.isOpenEmbedding
      comm := by
        refine TopCat.hom_ext (ContinuousMap.ext fun z ↦ ?_)
        exact congrArg (fun t ↦ (a.chartInclusion L z.1, d.symm z.2, t))
          ((hσ (d.symm z.2)).trans (congrArg σ₀ (d.apply_symm_apply z.2)))
      preimage_range := by
        rintro z ⟨y, hy⟩
        exact ⟨(y.1, y.2.1), (congrArg (fun v ↦ (v.1, v.2.1)) hy :)⟩ }
  let patch : Opens M → SlicePatch (timeGraph (M := M) σ) := fun U ↦
    { source := TopCat.of (U × P)
      target := TopCat.of (U × (P × ℝ))
      incl := baseInclusion U P
      incl' := baseInclusion U (P × ℝ)
      slice := timeGraph (M := U) σ
      isOpenEmbedding_incl := (hiV U).isOpenEmbedding
      isOpenEmbedding_incl' := (hjV U).isOpenEmbedding
      comm := rfl
      preimage_range := by
        rintro z ⟨y, hy⟩
        exact ⟨(y.1, y.2.1), (congrArg (fun v ↦ (v.1, v.2.1)) hy :)⟩ }
  have hUr : PU.carrier = U₁.carrier ×ˢ univ := by
    show range (Prod.map (a.chartInclusion L) (Prod.map d.symm (id : ℝ → ℝ))) = _
    rw [range_prodMap, range_prodMap, a.range_chartInclusion, (show range d.symm = univ from d.symm.toEquiv.surjective.range_eq),
      range_id, univ_prod_univ]
  have hWr : ∀ U : Opens M, (patch U).carrier = U.carrier ×ˢ univ := fun U ↦ by
    show range (Prod.map (Subtype.val : U → M) (id : P × ℝ → P × ℝ)) = _
    rw [range_prodMap, Subtype.range_coe, range_id]
    rfl
  have hcov : PU.carrier ∪ (patch a.fixedSet).carrier = univ := by
    rw [hUr, hWr, ← union_prod, show U₁.carrier ∪ a.fixedSet.carrier = univ from
      a.source_union_fixedSet, univ_prod_univ]
  have hcov₀ : range PU.incl ∪ range (patch a.fixedSet).incl = univ := by
    refine eq_univ_of_forall fun z ↦ ?_
    rcases (hcov.symm ▸ mem_univ (z.1, z.2, (0 : ℝ)) :
        (z.1, z.2, (0 : ℝ)) ∈ PU.carrier ∪ (patch a.fixedSet).carrier) with ⟨y, hy⟩ | ⟨y, hy⟩
    exacts [.inl ⟨(y.1, y.2.1), (congrArg (fun v ↦ (v.1, v.2.1)) hy :)⟩,
      .inr ⟨(y.1, y.2.1), (congrArg (fun v ↦ (v.1, v.2.1)) hy :)⟩]
  -- the sets of covectors on the patches
  have hi := a.intertwines_modelFragment L
  have hf : ∀ U ≤ a.fixedSet, _ := fun U hU ↦ a.intertwines_fixed (U := U) hU
  let B₀ := restrictCovectors (𝓘(ℝ, E₀).prod 𝓘(ℝ, P₀)) (𝓘(ℝ, E).prod I')
    (Prod.map (a.chartInclusion L) d.symm) B
  let BU : ∀ U : Opens M, Set (Manifold.CotangentBundle (𝓘(ℝ, E).prod I') (U × P)) := fun U ↦
    restrictCovectors (𝓘(ℝ, E).prod I') (𝓘(ℝ, E).prod I') (Prod.map (Subtype.val : U → M) id) B
  have eUl : restrictCovectors (𝓘(ℝ, E₀).prod (𝓘(ℝ, P₀).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, E).prod (I'.prod 𝓘(ℝ, ℝ))) PU.incl' (familyLift a.toMap B) =
      familyLift (a.modelFragment L).toMap B₀ := restrictCovectors_familyLift hi hι hπd hB
  have eUs : restrictCovectors (𝓘(ℝ, E₀).prod 𝓘(ℝ, P₀)) (𝓘(ℝ, E).prod I') PU.incl
      (familySlice a.toMap σ B) = familySlice (a.modelFragment L).toMap σ₀ B₀ := by
    refine (restrictCovectors_familySlice hi hι hπd (hσs.mdifferentiable (by simp)) hB).trans ?_
    rw [show ⇑σ ∘ d.symm = σ₀ from funext fun y ↦ by simp [hσ]]
  have eWl : ∀ U ≤ a.fixedSet, restrictCovectors (𝓘(ℝ, E).prod (I'.prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, E).prod (I'.prod 𝓘(ℝ, ℝ))) (patch U).incl' (familyLift a.toMap B) =
      familyLift (Prod.snd : ℝ × Manifold.CotangentBundle 𝓘(ℝ, E) U → _) (BU U) := fun U hU ↦ by
    refine Eq.trans ?_ (restrictCovectors_familyLift (hf U hU) (.subtypeVal U) hid hB)
    rw [Prod.map_id]
    rfl
  have eWs : ∀ U ≤ a.fixedSet, restrictCovectors (𝓘(ℝ, E).prod I') (𝓘(ℝ, E).prod I')
      (patch U).incl (familySlice a.toMap σ B) = BU U := fun U hU ↦
    (restrictCovectors_familySlice (hf U hU) (.subtypeVal U) hid
      (hσs.mdifferentiable (by simp)) hB).trans (familySlice_snd _ _)
  refine isEquivalenceOn_of_cover PU (patch a.fixedSet) (patch (U₁ ⊓ a.fixedSet)) ?_ hcov
    (hmodel (a.modelFragment L) rfl (a.modelFragment_profile_eq_zero L h0) σ₀ B₀
      (hB.restrictCovectors hι hπd))
    (hprop _ σ hσs (BU a.fixedSet))
    (fun X Y hX hY ↦ (hprop _ σ hσs (BU (U₁ ⊓ a.fixedSet))).isHomBijective X Y hX hY)
    (fun G ↦ ?_) (fun F ↦ ?_) (fun G hG ↦ ?_) (fun G hG ↦ ?_)
  · rw [hUr, hWr, hWr, ← inter_prod]
    rfl
  · rw [← eUl, ← eWl _ le_rfl]
    exact microClass_iff_of_cover hjU (hjV _) hcov _ G
  · rw [← eUs, ← eWs _ le_rfl]
    exact microClass_iff_of_cover (hι.prodMap hπ) (hiV _) hcov₀ _ F
  · rw [← eUl] at hG
    rw [← eWl _ inf_le_right]
    refine microClass_of_range_subset hjU (hjV _) ?_ _ hG
    show (patch (U₁ ⊓ a.fixedSet)).carrier ⊆ PU.carrier
    rw [hUr, hWr]
    exact prod_mono inter_subset_left subset_rfl
  · rw [← eWl _ le_rfl] at hG
    rw [← eWl _ inf_le_right]
    refine microClass_of_range_subset (hjV _) (hjV _) ?_ _ hG
    show (patch (U₁ ⊓ a.fixedSet)).carrier ⊆ (patch a.fixedSet).carrier
    rw [hWr, hWr]
    exact prod_mono inter_subset_right subset_rfl

end MicrolocalSheaf
