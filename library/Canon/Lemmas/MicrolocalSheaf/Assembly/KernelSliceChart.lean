import Canon.Lemmas.MicrolocalSheaf.Assembly.FragmentInduction
import Canon.Lemmas.MicrolocalSheaf.Assembly.KernelEmbedding
import Canon.Lemmas.MicrolocalSheaf.Assembly.TimeChange

/-!
# The slice of a kernel over a coordinate domain of parameters

Over an open set of parameters diffeomorphic to the model space and an interval of times, inverse
image along the slice at the initial time is an equivalence from the class of the lift by a
composition of fragments trivial at that time to the class of the conormal of the diagonal.

## Main statements

* `MicrolocalSheaf.isEquivalenceOn_kernelSlice_of_diffeomorph`.
-/

universe w w' u

open CategoryTheory TopologicalSpace Set TopCat.Sheaf.Microlocal
open scoped Manifold ContDiff

noncomputable section

namespace MicrolocalSheaf

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] in
/-- The parts of a conormal covector of the diagonal. -/
theorem parts_of_mem_conormalDiagonal {W : Opens M}
    {r : Manifold.CotangentBundle (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (M × W)}
    {q : Manifold.CotangentBundle 𝓘(ℝ, E) M} {y : W} (h₁ : r.proj = (q.proj, y))
    (h₂ : (r.2 : E × E →L[ℝ] ℝ) = (covector q).coprod (-covector q)) :
    basePart r = q ∧ parameterPart r = -covector q := by
  refine ⟨cotangent_ext (congrArg Prod.fst h₁) ?_, ?_⟩
  · exact (congrArg (ContinuousLinearMap.comp · (.inl ℝ E E)) h₂).trans
      (ContinuousLinearMap.coprod_comp_inl _ _)
  · exact (congrArg (ContinuousLinearMap.comp · (.inr ℝ E E)) h₂).trans
      (ContinuousLinearMap.coprod_comp_inr _ _)

omit [T2Space M] in
/-- The lift of the conormal of the diagonal pulls back along a change of time to the lift by the
family after the change. -/
theorem restrictCovectors_kernelLift_timeChange {W : Opens M} {T : Opens ℝ}
    (φ : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ T)
    {A A' : ℝ × Manifold.CotangentBundle 𝓘(ℝ, E) M → Manifold.CotangentBundle 𝓘(ℝ, E) M}
    (hA : IsCotangentFamily A univ)
    (h : ∀ s, ∀ q ∈ puncturedCotangent 𝓘(ℝ, E), A' (s, q) = A ((φ s : ℝ), q)) :
    restrictCovectors (𝓘(ℝ, E).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, E).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)))
        (Prod.map (id : M → M) (Prod.map (id : W → W) φ)) (kernelLift A W T) =
      familyLift A' (conormalDiagonal W) := by
  have hψ : ContDiff ℝ ∞ fun s ↦ (φ s : ℝ) :=
    contMDiff_iff_contDiff.1 (contMDiff_subtype_val.comp φ.contMDiff)
  have hφd : ∀ s : ℝ, (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ s : ℝ →L[ℝ] ℝ) =
      deriv (fun r ↦ (φ r : ℝ)) s • ContinuousLinearMap.id ℝ ℝ := fun s ↦ by
    have h₁ := (hasMFDerivAt_subtypeVal (I := 𝓘(ℝ, ℝ)) T (φ s)).comp s
      ((φ.contMDiff.mdifferentiable (by simp)) s).hasMFDerivAt
    have h₂ : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ s : ℝ →L[ℝ] ℝ) = fderiv ℝ (fun r ↦ (φ r : ℝ)) s :=
      ((ContinuousLinearMap.id_comp _).symm.trans h₁.mfderiv.symm).trans mfderiv_eq_fderiv
    rw [h₂]
    ext
    simp
  have hd : ∀ z : M × (W × ℝ), (mfderiv (𝓘(ℝ, E).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, E).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) (Prod.map (id : M → M) (Prod.map (id : W → W) φ)) z :
        E × E × ℝ →L[ℝ] E × E × ℝ) = (ContinuousLinearMap.id ℝ E).prodMap
          ((ContinuousLinearMap.id ℝ E).prodMap (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ z.2.2 : ℝ →L[ℝ] ℝ)) :=
    fun z ↦ ((hasMFDerivAt_id (I := 𝓘(ℝ, E)) z.1).prodMap
      ((hasMFDerivAt_id (I := 𝓘(ℝ, E)) z.2.1).prodMap
        ((φ.contMDiff.mdifferentiable (by simp)) z.2.2).hasMFDerivAt)).mfderiv.trans
      (by rw [mfderiv_id, (hasMFDerivAt_id (I := 𝓘(ℝ, E)) z.2.1).prodMap
        ((φ.contMDiff.mdifferentiable (by simp)) z.2.2).hasMFDerivAt |>.mfderiv, mfderiv_id]; rfl)
  have hmul : ∀ a b : ℝ, (a • ContinuousLinearMap.id ℝ ℝ).comp (b • ContinuousLinearMap.id ℝ ℝ) =
      (b * a) • ContinuousLinearMap.id ℝ ℝ := fun a b ↦ by
    ext
    simp [mul_comm]
  have key : ∀ (s : ℝ) (q : Manifold.CotangentBundle 𝓘(ℝ, E) M), q ∈ puncturedCotangent 𝓘(ℝ, E) →
      ∀ z : M × (W × ℝ), z.2.2 = s →
      ((covector (A (φ s, q))).coprod ((-covector q).coprod
        (timeCovariable A (φ s, q) • ContinuousLinearMap.id ℝ ℝ))).comp
          (mfderiv (𝓘(ℝ, E).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, E).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)))
            (Prod.map (id : M → M) (Prod.map (id : W → W) φ)) z : E × E × ℝ →L[ℝ] E × E × ℝ) =
      (covector (A' (s, q))).coprod ((-covector q).coprod
        (timeCovariable A' (s, q) • ContinuousLinearMap.id ℝ ℝ)) := by
    rintro _ q hq z rfl
    rw [hd, hφd, h _ q hq, timeCovariable_comp_time hψ hA hq fun r ↦ h r q hq]
    refine (coprod_comp_prodMap _ _ _ _).trans (congrArg₂ _ (ContinuousLinearMap.comp_id _) ?_)
    refine (coprod_comp_prodMap _ _ _ _).trans (congrArg₂ _ (ContinuousLinearMap.comp_id _) ?_)
    exact hmul _ _
  ext R
  constructor
  · rintro ⟨Q, ⟨q, hq, y, t, hy, h₁, h₂⟩, hR₁, hR₂⟩
    have ht : t = φ R.proj.2.2 := (congrArg (fun z ↦ z.2.2) h₁).symm.trans
      (congrArg (fun z ↦ z.2.2) hR₁)
    subst ht
    let r : Manifold.CotangentBundle (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (M × W) :=
      ⟨(q.proj, y), (covector q).coprod (-covector q)⟩
    obtain ⟨hb, hp⟩ := parts_of_mem_conormalDiagonal (r := r) (q := q) (y := y) rfl rfl
    have hr : r ∈ conormalDiagonal W := ⟨q, hq, y, hy, rfl, rfl⟩
    refine ⟨r, hr, R.proj.2.2, ?_, ?_⟩
    · rw [hb, h _ q hq]
      refine Prod.ext ((congrArg Prod.fst hR₁).symm.trans (congrArg Prod.fst h₁)) (Prod.ext ?_ rfl)
      exact (congrArg (fun z ↦ z.2.1) hR₁).symm.trans (congrArg (fun z ↦ z.2.1) h₁)
    · rw [hb, hp, hR₂, h₂]
      exact key _ q hq R.proj rfl
  · rintro ⟨r, ⟨q, hq, y, hy, hr₁, hr₂⟩, s, h₁, h₂⟩
    obtain ⟨hb, hp⟩ := parts_of_mem_conormalDiagonal hr₁ hr₂
    rw [hb] at h₁ h₂
    rw [hp] at h₂
    let Q : Manifold.CotangentBundle (𝓘(ℝ, E).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) (M × (W × T)) :=
      ⟨((A ((φ s : ℝ), q)).proj, y, φ s), (covector (A ((φ s : ℝ), q))).coprod
        ((-covector q).coprod (timeCovariable A ((φ s : ℝ), q) • ContinuousLinearMap.id ℝ ℝ))⟩
    refine ⟨Q, ⟨q, hq, y, φ s, hy, rfl, rfl⟩, ?_, ?_⟩
    · show ((A ((φ s : ℝ), q)).proj, y, φ s) = Prod.map id (Prod.map id φ) R.proj
      rw [h₁, h _ q hq, hr₁]
      rfl
    · rw [h₂]
      exact (key s q hq R.proj (congrArg (fun z ↦ z.2.2) h₁)).symm

variable (k : Type u) [Field k]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} k)]
  {E₀ : Type u} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]

/-- Over a domain of parameters diffeomorphic to the model space, inverse image along the slice at
the initial time is an equivalence of classes. -/
theorem isEquivalenceOn_kernelSlice_of_diffeomorph
    (hmodel : ∀ a : ChartFragment ℝ E₀ E₀, a.chart = OpenPartialHomeomorph.refl E₀ →
      (∀ x w, a.profile (0, x, w) = 0) → ∀ (σ : E₀ × ℝ →L[ℝ] ℝ)
        (B : Set (Manifold.CotangentBundle (𝓘(ℝ, E₀).prod 𝓘(ℝ, E₀ × ℝ)) (E₀ × (E₀ × ℝ)))),
        IsAdmissible B →
        (derivedPullback k (timeGraph (M := E₀) (σ : C(E₀ × ℝ, ℝ)))).IsEquivalenceOn
          (microClass (𝓘(ℝ, E₀).prod (𝓘(ℝ, E₀ × ℝ).prod 𝓘(ℝ, ℝ))) (familyLift a.toMap B))
          (microClass (𝓘(ℝ, E₀).prod 𝓘(ℝ, E₀ × ℝ)) (familySlice a.toMap σ B)))
    {W : Opens M}
    (hprop : ∀ (U : Opens M) (σ : C(W × ℝ, ℝ)),
      ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ σ →
      ∀ B : Set (Manifold.CotangentBundle (𝓘(ℝ, E).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) (U × (W × ℝ))),
        (derivedPullback k (timeGraph (M := U) σ)).IsEquivalenceOn
          (microClass (𝓘(ℝ, E).prod ((𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)))
            (familyLift (Prod.snd : ℝ × Manifold.CotangentBundle 𝓘(ℝ, E) U → _) B))
          (microClass (𝓘(ℝ, E).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) B))
    (hbase : (derivedPullback k (timeGraph (M := M) (0 : C(W, ℝ)))).IsEquivalenceOn
      (microClass (𝓘(ℝ, E).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)))
        (familyLift (Prod.snd : ℝ × Manifold.CotangentBundle 𝓘(ℝ, E) M → _) (conormalDiagonal W)))
      (microClass (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (conormalDiagonal W)))
    (L : E₀ ≃ₗᵢ[ℝ] E) (d : W ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E₀)⟯ E₀)
    {T : Opens ℝ} (φ : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ T) {c : T} (hφ : φ 0 = c)
    (l : List (ChartFragment ℝ E M)) (h0 : ∀ f ∈ l, ∀ x w, f.profile ((c : ℝ), x, w) = 0) :
    (derivedPullback k (kernelSlice W c)).IsEquivalenceOn
      (microClass (𝓘(ℝ, E).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) (kernelLift (composeFragments l) W T))
      (microClass (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (conormalDiagonal W)) := by
  have hψ : ContDiff ℝ ∞ fun s ↦ (φ s : ℝ) :=
    contMDiff_iff_contDiff.1 (contMDiff_subtype_val.comp φ.contMDiff)
  let l' := l.map (ChartFragment.changeTime hψ)
  have h0' : ∀ f ∈ l', ∀ x w, f.profile (0, x, w) = 0 := by
    intro f hf x w
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hf
    show a.profile ((φ 0 : ℝ), x, w) = 0
    rw [hφ]
    exact h0 a ha x w
  let g : TopCat.of (M × (W × ℝ)) ⟶ TopCat.of (M × (W × T)) :=
    TopCat.ofHom ⟨Prod.map (id : M → M) (Prod.map (id : W → W) φ),
      continuous_id.prodMap (continuous_id.prodMap φ.continuous)⟩
  have hg : IsSmoothOpenEmbedding (𝓘(ℝ, E).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, E).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) g :=
    IsSmoothOpenEmbedding.refl.prodMap (IsSmoothOpenEmbedding.refl.prodMap
      (.of_inverse (φ.contMDiff.of_le (by simp)) (φ.symm.contMDiff.of_le (by simp))
        φ.symm_apply_apply φ.apply_symm_apply))
  have hgs : Function.Surjective g :=
    Function.surjective_id.prodMap (Function.surjective_id.prodMap φ.toEquiv.surjective)
  have h₁ := hg.isEquivalenceOn (k := k) hgs (kernelLift (composeFragments l) W T)
  rw [show restrictCovectors _ _ g (kernelLift (composeFragments l) W T) =
      familyLift (composeFragments l') (conormalDiagonal W) from
    restrictCovectors_kernelLift_timeChange φ (isCotangentFamily_composeFragments l)
      fun s q hq ↦ composeFragments_changeTime hψ l hq] at h₁
  refine (h₁.comp (isEquivalenceOn_composeFragments k hmodel hprop L d
    (isAdmissible_conormalDiagonal W) hbase l' h0')).congr
      (derivedPullbackCompIso _ _ ≪≫ NatIso.mapDerived (eqToIso (congrArg _ ?_)))
  refine TopCat.hom_ext (ContinuousMap.ext fun z ↦ ?_)
  exact congrArg (fun t ↦ (z.1, z.2, t)) hφ

end MicrolocalSheaf
