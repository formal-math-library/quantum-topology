/-
The quantisations of a fragment on the model space between classes of objects.
-/
import Canon.Lemmas.MicrolocalSheaf.Assembly.Classes
import Canon.Lemmas.MicrolocalSheaf.Geometry.HamiltonianFragmentation
import Canon.Lemmas.MicrolocalSheaf.Transform.BoundedStalks
import Canon.Lemmas.MicrolocalSheaf.Transform.Relation

/-!
# Quantisations and classes of objects

For a fragment on `E` and a linear time `σ` on the parameters the quantisation of the profile read
at the time `σ` carries the class of an admissible set of covectors of `E × P` to the class of its
image by the fragment at the time `σ`, and the quantisation of the inverse carries it back.

## Main statements

* `MicrolocalSheaf.Transform.microClass_quantization_of_model`,
  `MicrolocalSheaf.Transform.microClass_inverseQuantization_of_model`.
-/

universe w u

open CategoryTheory TopologicalSpace Set TopCat.Sheaf.Microlocal
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace MicrolocalSheaf

section ModelSpaces

variable {k : Type u} [Ring k] {V W : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- On a product of model spaces the product model gives the same micro-support. -/
theorem microSupport_modelProd
    [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of (V × W)))]
    (F : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of (V × W)))) :
    microSupport (𝓘(ℝ, V).prod 𝓘(ℝ, W)) F = microSupport 𝓘(ℝ, V × W) F := by
  congr 1 <;> first
    | exact modelWithCornersSelf_prod.symm
    | exact chartedSpaceSelf_prod
    | exact proof_irrel_heq _ _

/-- The same with the line as a further factor. -/
theorem microSupport_modelProd_prod
    [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of (V × W × ℝ)))]
    (F : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of (V × W × ℝ)))) :
    microSupport (𝓘(ℝ, V).prod (𝓘(ℝ, W).prod 𝓘(ℝ, ℝ))) F = microSupport 𝓘(ℝ, V × W × ℝ) F := by
  rw [← microSupport_modelProd (V := V) (W := W × ℝ)]
  congr 1 <;> first
    | exact congrArg (ModelWithCorners.prod 𝓘(ℝ, V)) modelWithCornersSelf_prod.symm
    | exact congrArg (fun c => @prodChartedSpace V _ V _ (chartedSpaceSelf V) (W × ℝ) _ (W × ℝ) _ c)
        chartedSpaceSelf_prod
    | exact proof_irrel_heq _ _

end ModelSpaces

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The coordinates of a covector of the model space. -/
theorem cotangentCoord_refl (q : Manifold.CotangentBundle 𝓘(ℝ, E) E) :
    cotangentCoord (.refl E) q = (q.proj, (InnerProductSpace.toDual ℝ E).symm (covector q)) := by
  refine Prod.ext rfl (ext_inner_right ℝ fun b => ?_)
  rw [inner_cotangentCoord_snd]
  simp [chartSymmDeriv]

/-- The covector of the model space with given coordinates. -/
theorem covector_cotangentCoordInv_refl (v : E × E) :
    covector (cotangentCoordInv (OpenPartialHomeomorph.refl E) v) =
      (InnerProductSpace.toDual ℝ E v.2 : E →L[ℝ] ℝ) := by
  ext b
  rw [covector_cotangentCoordInv]
  simp [chartDeriv]

variable {a : ChartFragment ℝ E E} (ha : a.chart = .refl E)
include ha

/-- A fragment on the model space in the coordinates of the model space. -/
theorem ChartFragment.toMap_of_refl (t : ℝ) (q : Manifold.CotangentBundle 𝓘(ℝ, E) E) :
    a.toMap (t, q) = cotangentCoordInv (.refl E)
      (fragment a.profile (t, q.proj, (InnerProductSpace.toDual ℝ E).symm (covector q))) := by
  rw [ChartFragment.toMap, ha, chartMap_of_mem (by simp), cotangentCoord_refl]

/-- The time covariable of a fragment on the model space. -/
theorem ChartFragment.timeCovariable_of_refl (t : ℝ) {q : Manifold.CotangentBundle 𝓘(ℝ, E) E}
    (hq : q ∈ puncturedCotangent 𝓘(ℝ, E)) :
    timeCovariable a.toMap (t, q) =
      covariable a.profile (t, q.proj, (InnerProductSpace.toDual ℝ E).symm (covector q)) 1 := by
  rw [ChartFragment.timeCovariable_toMap a hq (by simp [ha]), ha, cotangentCoord_refl]

end Coordinates

/-- The image of an admissible set by a fragment at a time is admissible. -/
theorem ChartFragment.isAdmissible_familySlice {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (a : ChartFragment ℝ E E) {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {P : Type*} [TopologicalSpace P] [ChartedSpace H' P]
    (σ : P → ℝ) {B : Set (Manifold.CotangentBundle (𝓘(ℝ, E).prod I') (E × P))}
    (hB : IsAdmissible B) : IsAdmissible (familySlice a.toMap σ B) := by
  rintro Q ⟨q, hq, h₁, h₂⟩
  have e : basePart Q = a.toMap (σ q.proj.2, basePart q) := by
    refine cotangent_ext (congrArg Prod.fst h₁) ?_
    change (Q.2 : E × E' →L[ℝ] ℝ).comp (.inl ℝ E E') = _
    rw [h₂]
    exact ContinuousLinearMap.coprod_comp_inl _ _
  rw [e]
  exact a.isCotangentFamily_toMap.mapsTo _ (mem_univ _) _ (hB q hq)

namespace Transform

variable {R : Type u} [Ring R]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
  {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {a : ChartFragment ℝ E E} (ha : a.chart = .refl E)

omit [FiniteDimensional ℝ P] in
/-- A covector given by its parts vanishes when both do. -/
theorem pairCovector_eq_zero_iff {x : E} {p : P} {ξ : E} {π : P →L[ℝ] ℝ} :
    (pairCovector x p ξ π).2 = 0 ↔ ξ = 0 ∧ π = 0 := by
  refine ⟨fun h => ?_, fun ⟨h₁, h₂⟩ => ?_⟩
  · have h' : ∀ dx dp, ((pairCovector x p ξ π).2 : E × P →L[ℝ] ℝ) (dx, dp) = 0 := fun dx dp =>
      DFunLike.congr_fun h (dx, dp)
    refine ⟨inner_self_eq_zero (𝕜 := ℝ).1 ?_, ContinuousLinearMap.ext fun dp => ?_⟩
    · simpa [pairCovector_apply] using h' ξ 0
    · simpa [pairCovector_apply] using h' 0 dp
  · subst h₁ h₂
    refine ContinuousLinearMap.ext fun v => ?_
    exact (pairCovector_apply x p 0 0 v.1 v.2).trans (by simp)

section AnyModel

variable {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ P H'} [I'.Boundaryless]
  [ChartedSpace H' P] [IsManifold I' 1 P]
  (hI : ∀ G : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} R) (base E P)),
    microSupport (𝓘(ℝ, E).prod I') G = microSupport 𝓘(ℝ, E × P) G)
  {B : Set (Manifold.CotangentBundle (𝓘(ℝ, E).prod I') (E × P))} (hB : IsAdmissible B)
  {σ : P →L[ℝ] ℝ} (hσ : ∀ p, timeDifferential I' σ p = σ)
  {ψ : C(P × E × E, ℝ)} (hψ : ∀ v, ψ v = a.profile (σ v.1, v.2))

omit [FiniteDimensional ℝ P] [I'.Boundaryless] [IsManifold I' 1 P] in
/-- The part along the space of a covector given by its parts. -/
theorem covector_basePart_pairCovector (x : E) (p : P) (ξ : E) (π : P →L[ℝ] ℝ) :
    covector (basePart (I' := I') (M := E) (P := P) (pairCovector x p ξ π)) =
      (InnerProductSpace.toDual ℝ E ξ : E →L[ℝ] ℝ) :=
  ContinuousLinearMap.coprod_comp_inl _ _

omit [FiniteDimensional ℝ P] [I'.Boundaryless] [IsManifold I' 1 P] in
/-- The part along the parameters of a covector given by its parts. -/
theorem parameterPart_pairCovector (x : E) (p : P) (ξ : E) (π : P →L[ℝ] ℝ) :
    parameterPart (I' := I') (M := E) (P := P) (pairCovector x p ξ π) = π :=
  ContinuousLinearMap.coprod_comp_inr _ _

include hI hB in
/-- Objects with covectors in an admissible set are admissible. -/
theorem isAdmissibleObject_of_subset {F : DPlus R (base E P)}
    (hF : microSupport (𝓘(ℝ, E).prod I') (DerivedCategory.Plus.ι.obj F) ⊆ B ∪ {q | q.2 = 0}) :
    IsAdmissibleObject F := fun x p π hq => by
  rcases hF ((hI _).symm ▸ hq) with h | h
  · exact absurd ((covector_basePart_pairCovector (I' := I') x p 0 π).trans (by simp; rfl)) (hB _ h)
  · exact (pairCovector_eq_zero_iff.1 h).2

include ha hI hB hσ hψ

/-- The covectors of a quantisation at the time `σ` are those of the fragment at that time. -/
theorem microSupport_quantization_subset {F : DPlus R (base E P)}
    (hF : microSupport (𝓘(ℝ, E).prod I') (DerivedCategory.Plus.ι.obj F) ⊆ B ∪ {q | q.2 = 0}) :
    microSupport (𝓘(ℝ, E).prod I') (DerivedCategory.Plus.ι.obj ((quantization R ψ).obj F)) ⊆
      familySlice a.toMap σ B ∪ {q | q.2 = 0} := by
  intro Q hQ
  rw [hI] at hQ
  obtain ⟨y, p, η, π', rfl⟩ : ∃ y p η π', Q = pairCovector y p η π' :=
    ⟨_, _, _, _, eq_pairCovector Q⟩
  by_cases hne : η ≠ 0 ∨ π' ≠ 0
  · obtain ⟨x, ξ, π, hξ, hmem, hfr, hπ⟩ := exists_mem_microSupport_of_quantization
      (a.isSmallProfile.reparam σ) hψ (isAdmissibleObject_of_subset hI hB hF) hne hQ
    refine Or.inl ?_
    rcases hF ((hI _).symm ▸ hmem) with h | h
    · have hb := covector_basePart_pairCovector (I' := I') x p ξ π
      have hp := parameterPart_pairCovector (I' := I') x p ξ π
      rw [a.isSmallProfile.fragment_reparam σ hξ] at hfr
      rw [a.isSmallProfile.covariable_reparam σ hξ] at hπ
      refine ⟨_, h, ?_, ?_⟩
      · rw [a.toMap_of_refl ha, hb, LinearIsometryEquiv.symm_apply_apply]
        show (y, p) = ((fragment a.profile (σ p, x, ξ)).1, p)
        rw [← hfr]
      · rw [a.toMap_of_refl ha, hb, covector_cotangentCoordInv_refl, hp,
          a.timeCovariable_of_refl ha _ (hB _ h), hb, LinearIsometryEquiv.symm_apply_apply]
        show (InnerProductSpace.toDual ℝ E η : E →L[ℝ] ℝ).coprod π' =
          (InnerProductSpace.toDual ℝ E (fragment a.profile (σ p, x, ξ)).2 : E →L[ℝ] ℝ).coprod
            (π + covariable a.profile (σ p, x, ξ) 1 • timeDifferential I' σ p)
        rw [← hfr, hπ, hσ]
        congr 2
        ext dp
        rw [ContinuousLinearMap.comp_apply, ← mul_one (σ dp), ← smul_eq_mul, map_smul]
        simp [mul_comm]
    · exact absurd (pairCovector_eq_zero_iff.1 h).1 hξ
  · push Not at hne
    exact Or.inr (pairCovector_eq_zero_iff.2 hne)

/-- The quantisation of the inverse moves the covectors back. -/
theorem microSupport_inverseQuantization_subset {F : DPlus R (base E P)}
    (hF : microSupport (𝓘(ℝ, E).prod I') (DerivedCategory.Plus.ι.obj F) ⊆
      familySlice a.toMap σ B ∪ {q | q.2 = 0}) :
    microSupport (𝓘(ℝ, E).prod I')
      (DerivedCategory.Plus.ι.obj ((inverseQuantization R ψ).obj F)) ⊆ B ∪ {q | q.2 = 0} := by
  have hB' := a.isAdmissible_familySlice σ hB
  intro Q hQ
  rw [hI] at hQ
  obtain ⟨y, p, η, π', rfl⟩ : ∃ y p η π', Q = pairCovector y p η π' :=
    ⟨_, _, _, _, eq_pairCovector Q⟩
  by_cases hne : η ≠ 0 ∨ π' ≠ 0
  · have hχ := a.isSmallProfile.reparam σ
    obtain ⟨x, ξ, π, hξ, hmem, hfr, hπ⟩ := exists_mem_microSupport_of_inverseQuantization
      hχ hψ (isAdmissibleObject_of_subset hI hB' hF) hne hQ
    rcases hF ((hI _).symm ▸ hmem) with ⟨q, hq, h₁, h₂⟩ | h
    · obtain ⟨y₀, p₀, η₀, π₀, rfl⟩ : ∃ y₀ p₀ η₀ π₀, q = pairCovector y₀ p₀ η₀ π₀ :=
        ⟨_, _, _, _, eq_pairCovector q⟩
      have hb := covector_basePart_pairCovector (I' := I') y₀ p₀ η₀ π₀
      have hp := parameterPart_pairCovector (I' := I') y₀ p₀ η₀ π₀
      have hη₀ : η₀ ≠ 0 := fun h0 => hB _ hq (hb.trans (by simp [h0]; rfl))
      obtain rfl : p = p₀ := congrArg Prod.snd h₁
      rw [a.toMap_of_refl ha, hb, covector_cotangentCoordInv_refl, hp,
        a.timeCovariable_of_refl ha _ (hB _ hq), hb, LinearIsometryEquiv.symm_apply_apply] at h₂
      rw [a.toMap_of_refl ha, hb, LinearIsometryEquiv.symm_apply_apply] at h₁
      change (InnerProductSpace.toDual ℝ E ξ : E →L[ℝ] ℝ).coprod π =
        (InnerProductSpace.toDual ℝ E (fragment a.profile (σ p, y₀, η₀)).2 : E →L[ℝ] ℝ).coprod
          (π₀ + covariable a.profile (σ p, y₀, η₀) 1 • timeDifferential I' σ p) at h₂
      have hx : x = (fragment a.profile (σ p, y₀, η₀)).1 := congrArg Prod.fst h₁
      have hξ' : ξ = (fragment a.profile (σ p, y₀, η₀)).2 := by
        refine (InnerProductSpace.toDual ℝ E).injective ?_
        simpa using congrArg (fun φ : E × P →L[ℝ] ℝ => φ.comp (.inl ℝ E P)) h₂
      have hπ₀ : π = π₀ + covariable a.profile (σ p, y₀, η₀) 1 • σ := by
        simpa [hσ] using congrArg (fun φ : E × P →L[ℝ] ℝ => φ.comp (.inr ℝ E P)) h₂
      rw [hx, hξ', Prod.mk.eta, ← a.isSmallProfile.fragment_reparam σ hη₀,
        hχ.fragmentInv_fragment (q := (p, y₀, η₀)) hη₀] at hfr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hfr
      have hπ' : π' = π₀ := by
        rw [hπ, hπ₀, a.isSmallProfile.covariable_reparam σ hη₀]
        ext dp
        have : covariable a.profile (σ p, y, η) (σ dp) =
            σ dp * covariable a.profile (σ p, y, η) 1 := by
          conv_lhs => rw [← mul_one (σ dp), ← smul_eq_mul, map_smul, smul_eq_mul]
        simp [this]
        ring
      exact Or.inl (hπ' ▸ hq)
    · exact absurd (pairCovector_eq_zero_iff.1 h).1 hξ
  · push Not at hne
    exact Or.inr (pairCovector_eq_zero_iff.2 hne)

/-- The quantisation at the time `σ` maps a class to that of the moved covectors. -/
theorem microClass_quantization_of_model {F : DPlus R (base E P)}
    (hF : microClass (𝓘(ℝ, E).prod I') B (DerivedCategory.Plus.ι.obj F)) :
    microClass (𝓘(ℝ, E).prod I') (familySlice a.toMap σ B)
      (DerivedCategory.Plus.ι.obj ((quantization R ψ).obj F)) :=
  ⟨hasBoundedStalks_quantization (profile_le_one (a.isSmallProfile.reparam σ) hψ) hF.1,
    microSupport_quantization_subset ha hI hB hσ hψ hF.2⟩

/-- The quantisation of the inverse maps the class of the moved covectors back. -/
theorem microClass_inverseQuantization_of_model {F : DPlus R (base E P)}
    (hF : microClass (𝓘(ℝ, E).prod I') (familySlice a.toMap σ B)
      (DerivedCategory.Plus.ι.obj F)) :
    microClass (𝓘(ℝ, E).prod I') B
      (DerivedCategory.Plus.ι.obj ((inverseQuantization R ψ).obj F)) :=
  ⟨hasBoundedStalks_inverseQuantization (profile_le_one (a.isSmallProfile.reparam σ) hψ) hF.1,
    microSupport_inverseQuantization_subset ha hI hB hσ hψ hF.2⟩

end AnyModel

omit [FiniteDimensional ℝ P] in
/-- A linear time is its own differential. -/
theorem timeDifferential_linear (σ : P →L[ℝ] ℝ) (p : P) : timeDifferential 𝓘(ℝ, P) σ p = σ :=
  mfderiv_eq_fderiv.trans σ.fderiv

end Transform

end MicrolocalSheaf
