import Canon.Lemmas.MicrolocalSheaf.Assembly.KernelSliceChart
import Canon.Lemmas.MicrolocalSheaf.Assembly.PropagationTimeGraph
import Canon.Lemmas.MicrolocalSheaf.Movie.Basic
import Canon.Lemmas.MicrolocalSheaf.Transform.ModelEquivalence

/-!
# The slices of the movie of a composition of fragments

At a time where all the fragments are trivial, inverse image along the slice is an equivalence from
the class of the movie of a set of covectors by the composition of the fragments to the class of
the set. This is the equivalence for the lift over a space of parameters with one point.

## Main results

* `MicrolocalSheaf.isEquivalenceOn_movieSlice_composeFragments`.
-/

universe w w' u

open CategoryTheory TopologicalSpace Set TopCat.Sheaf.Microlocal
open scoped Manifold ContDiff

noncomputable section

namespace MicrolocalSheaf

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M]

/-- The map from `M` to its product with a point. -/
abbrev pointProduct (M : Type u) [TopologicalSpace M] :
    TopCat.of M ⟶ TopCat.of (M × PUnit.{u + 1}) :=
  TopCat.ofHom ⟨fun x ↦ (x, PUnit.unit), by fun_prop⟩

/-- The map that forgets a point and changes the time. -/
abbrev pointTime (M : Type u) [TopologicalSpace M] {T : Opens ℝ}
    (φ : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ T) :
    TopCat.of (M × (PUnit.{u + 1} × ℝ)) ⟶ TopCat.of (M × T) :=
  TopCat.ofHom ⟨fun z ↦ (z.1, φ z.2.2), by fun_prop⟩

/-- The map from `M` to its product with a point is a smooth open embedding. -/
theorem isSmoothOpenEmbedding_pointProduct :
    IsSmoothOpenEmbedding 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, PUnit.{u + 1})) (pointProduct M) :=
  .of_inverse (h := Prod.fst) (contMDiff_id.prodMk contMDiff_const) contMDiff_fst (fun _ ↦ rfl)
    fun _ ↦ rfl

/-- The map that forgets a point and changes the time is a smooth open embedding. -/
theorem isSmoothOpenEmbedding_pointTime {T : Opens ℝ} (φ : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ T) :
    IsSmoothOpenEmbedding (𝓘(ℝ, E).prod (𝓘(ℝ, PUnit.{u + 1}).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))
      (pointTime M φ) :=
  .of_inverse (h := fun z ↦ (z.1, PUnit.unit, φ.symm z.2))
    (contMDiff_fst.prodMk ((φ.contMDiff.of_le (by simp)).comp (contMDiff_snd.comp contMDiff_snd)))
    (contMDiff_fst.prodMk (contMDiff_const.prodMk
      ((φ.symm.contMDiff.of_le (by simp)).comp contMDiff_snd)))
    (fun z ↦ Prod.ext rfl (Prod.ext rfl (φ.symm_apply_apply _)))
    fun z ↦ Prod.ext rfl (φ.apply_symm_apply _)

/-- The covectors of `M` times a point with base part in `B` pull back to `B`. -/
theorem restrictCovectors_pointProduct (B : Set (Manifold.CotangentBundle 𝓘(ℝ, E) M)) :
    restrictCovectors 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, PUnit.{u + 1})) (pointProduct M)
      (basePart ⁻¹' B) = B := by
  have hd : ∀ x : M, (mfderiv 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, PUnit.{u + 1})) (pointProduct M) x :
      E →L[ℝ] E × PUnit.{u + 1}) = .inl ℝ E PUnit.{u + 1} := fun x ↦
    ((hasMFDerivAt_id (I := 𝓘(ℝ, E)) x).prodMk (hasMFDerivAt_const PUnit.unit x)).mfderiv
  ext p
  constructor
  · rintro ⟨q, hq, h₁, h₂⟩
    rw [hd] at h₂
    have : p = basePart q := cotangent_ext (congrArg Prod.fst h₁).symm h₂
    exact this ▸ hq
  · intro hp
    let q : Manifold.CotangentBundle (𝓘(ℝ, E).prod 𝓘(ℝ, PUnit.{u + 1})) (M × PUnit.{u + 1}) :=
      ⟨(p.proj, PUnit.unit), (covector p).coprod 0⟩
    have hq : basePart q = p := cotangent_ext rfl (ContinuousLinearMap.coprod_comp_inl _ _)
    refine ⟨q, ?_, rfl, ?_⟩
    · rwa [mem_preimage, hq]
    · rw [hd]
      exact (ContinuousLinearMap.coprod_comp_inl _ _).symm

/-- The differential of a change of time is the multiplication by its derivative. -/
theorem hasMFDerivAt_timeChange {T : Opens ℝ} (φ : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ T) (s : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ s
      (deriv (fun r ↦ (φ r : ℝ)) s • ContinuousLinearMap.id ℝ ℝ) := by
  have h := ((φ.contMDiff.mdifferentiable (by simp)) s).hasMFDerivAt
  have h₁ := (hasMFDerivAt_subtypeVal (I := 𝓘(ℝ, ℝ)) T (φ s)).comp s h
  have h₂ : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ s : ℝ →L[ℝ] ℝ) = fderiv ℝ (fun r ↦ (φ r : ℝ)) s :=
    ((ContinuousLinearMap.id_comp _).symm.trans h₁.mfderiv.symm).trans mfderiv_eq_fderiv
  have h₃ : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ s : ℝ →L[ℝ] ℝ) =
      deriv (fun r ↦ (φ r : ℝ)) s • ContinuousLinearMap.id ℝ ℝ := by
    rw [h₂]
    ext
    simp
  exact h₃ ▸ h

/-- The movie of `B` pulls back along a change of time to the lift by the family after the
change. -/
theorem restrictCovectors_movie [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] {T : Opens ℝ}
    (φ : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ T)
    {A A' : ℝ × Manifold.CotangentBundle 𝓘(ℝ, E) M → Manifold.CotangentBundle 𝓘(ℝ, E) M}
    (hA : IsCotangentFamily A univ)
    (h : ∀ s, ∀ q ∈ puncturedCotangent 𝓘(ℝ, E), A' (s, q) = A ((φ s : ℝ), q))
    {B : Set (Manifold.CotangentBundle 𝓘(ℝ, E) M)} (hB : B ⊆ puncturedCotangent 𝓘(ℝ, E)) :
    restrictCovectors (𝓘(ℝ, E).prod (𝓘(ℝ, PUnit.{u + 1}).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))
      (pointTime M φ) (movie A T B) = familyLift A' (basePart ⁻¹' B) := by
  have hψ : ContDiff ℝ ∞ fun s ↦ (φ s : ℝ) :=
    contMDiff_iff_contDiff.1 (contMDiff_subtype_val.comp φ.contMDiff)
  have key : ∀ q ∈ B, ∀ (z : M × (PUnit.{u + 1} × ℝ)) (π : PUnit.{u + 1} →L[ℝ] ℝ),
      ((covector (A (φ z.2.2, q))).coprod
        (timeCovariable A (φ z.2.2, q) • ContinuousLinearMap.id ℝ ℝ)).comp
          (mfderiv (𝓘(ℝ, E).prod (𝓘(ℝ, PUnit.{u + 1}).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))
            (pointTime M φ) z : E × PUnit.{u + 1} × ℝ →L[ℝ] E × ℝ) =
      (covector (A' (z.2.2, q))).coprod
        (π.coprod (timeCovariable A' (z.2.2, q) • ContinuousLinearMap.id ℝ ℝ)) := by
    intro q hq z π
    have hd := ((hasMFDerivAt_fst (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, PUnit.{u + 1}).prod 𝓘(ℝ, ℝ)) z).prodMk
      ((hasMFDerivAt_timeChange φ z.2.2).comp z ((hasMFDerivAt_snd z.2).comp z
        (hasMFDerivAt_snd z)))).mfderiv
    have hlin : ∀ (α : E →L[ℝ] ℝ) (τ δ : ℝ), (α.coprod (τ • ContinuousLinearMap.id ℝ ℝ)).comp
        ((ContinuousLinearMap.fst ℝ E (PUnit.{u + 1} × ℝ)).prod
          ((δ • ContinuousLinearMap.id ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ PUnit.{u + 1} ℝ).comp
            (ContinuousLinearMap.snd ℝ E (PUnit.{u + 1} × ℝ))))) =
        α.coprod (π.coprod ((δ * τ) • ContinuousLinearMap.id ℝ ℝ)) := fun α τ δ ↦ by
      rw [Subsingleton.elim π 0]
      ext <;> simp [mul_comm]
    rw [h _ q (hB hq), timeCovariable_comp_time hψ hA (hB hq) fun r ↦ h r q (hB hq)]
    exact (congrArg (ContinuousLinearMap.comp _) hd).trans (hlin _ _ _)
  ext R
  constructor
  · rintro ⟨Q, ⟨q, hq, t, h₁, h₂⟩, hR₁, hR₂⟩
    have ht : t = φ R.proj.2.2 := (congrArg Prod.snd h₁).symm.trans (congrArg Prod.snd hR₁)
    subst ht
    let r : Manifold.CotangentBundle (𝓘(ℝ, E).prod 𝓘(ℝ, PUnit.{u + 1})) (M × PUnit.{u + 1}) :=
      ⟨(q.proj, PUnit.unit), (covector q).coprod 0⟩
    have hr : basePart r = q := cotangent_ext rfl (ContinuousLinearMap.coprod_comp_inl _ _)
    refine ⟨r, by rwa [mem_preimage, hr], R.proj.2.2, ?_, ?_⟩
    · rw [hr, h _ q (hB hq)]
      exact Prod.ext ((congrArg Prod.fst hR₁).symm.trans (congrArg Prod.fst h₁)) rfl
    · rw [hr, hR₂, h₂]
      exact key q hq R.proj _
  · rintro ⟨r, hr, s, h₁, h₂⟩
    have hs : R.proj.2.2 = s := congrArg (fun z ↦ z.2.2) h₁
    subst hs
    let Q : Manifold.CotangentBundle (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) (M × T) :=
      ⟨((A ((φ R.proj.2.2 : ℝ), basePart r)).proj, φ R.proj.2.2),
        (covector (A ((φ R.proj.2.2 : ℝ), basePart r))).coprod
          (timeCovariable A ((φ R.proj.2.2 : ℝ), basePart r) • ContinuousLinearMap.id ℝ ℝ)⟩
    exact ⟨Q, ⟨basePart r, hr, φ R.proj.2.2, rfl, rfl⟩,
      Prod.ext ((congrArg Bundle.TotalSpace.proj (h _ _ (hB hr))).symm.trans
        (congrArg Prod.fst h₁).symm) rfl, h₂.trans (key _ hr R.proj _).symm⟩

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SecondCountableTopology M]
  (k : Type u) [Field k]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} k)]

/-- For fragments that are trivial at time zero, inverse image along the slice of the product with
a point is an equivalence of classes. -/
theorem isEquivalenceOn_pointSlice (l : List (ChartFragment ℝ E M))
    (h0 : ∀ f ∈ l, ∀ x w, f.profile (0, x, w) = 0)
    {B : Set (Manifold.CotangentBundle 𝓘(ℝ, E) M)} (hB : B ⊆ puncturedCotangent 𝓘(ℝ, E)) :
    (derivedPullback k (timeGraph (M := M) (0 : C(PUnit.{u + 1}, ℝ)))).IsEquivalenceOn
      (microClass (𝓘(ℝ, E).prod (𝓘(ℝ, PUnit.{u + 1}).prod 𝓘(ℝ, ℝ)))
        (familyLift (composeFragments l) (basePart ⁻¹' B)))
      (microClass (𝓘(ℝ, E).prod 𝓘(ℝ, PUnit.{u + 1})) (basePart ⁻¹' B)) :=
  isEquivalenceOn_composeFragments k
    (fun _ ha ha0 σ _ hB ↦ Transform.isEquivalenceOn_timeGraph_fragment
      (R := k) (E := E) (P := PUnit.{u + 1} × ℝ) ha ha0 σ hB)
    (fun _ σ _ B ↦ isEquivalenceOn_timeGraph_snd k σ B) (LinearIsometryEquiv.refl ℝ E)
    (Diffeomorph.refl 𝓘(ℝ, PUnit.{u + 1}) PUnit.{u + 1} ∞) (C := basePart ⁻¹' B)
    (fun _ hq ↦ hB hq) (isEquivalenceOn_timeGraph_snd k 0 _) l h0

/-- At a time where all the fragments are trivial, inverse image along the slice is an equivalence
from the class of the movie of a set of covectors by the composition of the fragments to the class
of the set. -/
theorem isEquivalenceOn_movieSlice_composeFragments {T : Opens ℝ} {a b : ℝ}
    (hT : (T : Set ℝ) = Ioo a b) (c : T) (l : List (ChartFragment ℝ E M))
    (h0 : ∀ f ∈ l, ∀ x w, f.profile ((c : ℝ), x, w) = 0)
    {B : Set (Manifold.CotangentBundle 𝓘(ℝ, E) M)} (hB : B ⊆ puncturedCotangent 𝓘(ℝ, E)) :
    (derivedPullback k (movieSlice M c)).IsEquivalenceOn
      (microClass (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) (movie (composeFragments l) T B))
      (microClass 𝓘(ℝ, E) B) := by
  obtain ⟨φ, hφ⟩ := exists_timeDiffeomorph hT c
  have hψ : ContDiff ℝ ∞ fun s ↦ (φ s : ℝ) :=
    contMDiff_iff_contDiff.1 (contMDiff_subtype_val.comp φ.contMDiff)
  have h₁ := (isSmoothOpenEmbedding_pointTime (E := E) (M := M) φ).isEquivalenceOn (k := k)
    (fun z ↦ ⟨(z.1, PUnit.unit, φ.symm z.2), Prod.ext rfl (φ.apply_symm_apply _)⟩)
    (movie (composeFragments l) T B)
  rw [restrictCovectors_movie φ (isCotangentFamily_composeFragments l)
    (fun s q hq ↦ composeFragments_changeTime hψ l hq) hB] at h₁
  have h₂ := isEquivalenceOn_pointSlice k (l.map (ChartFragment.changeTime hψ)) (fun f hf x w ↦ by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hf
    show a.profile ((φ 0 : ℝ), x, w) = 0
    rw [hφ]
    exact h0 a ha x w) hB
  have h₃ := (isSmoothOpenEmbedding_pointProduct (E := E) (M := M)).isEquivalenceOn (k := k)
    (fun z ↦ ⟨z.1, rfl⟩) (basePart ⁻¹' B)
  rw [restrictCovectors_pointProduct] at h₃
  refine (h₁.comp ((h₂.comp h₃).congr (derivedPullbackCompIso _ _))).congr
    (derivedPullbackCompIso _ _ ≪≫ NatIso.mapDerived (eqToIso (congrArg _ ?_)))
  exact TopCat.hom_ext (ContinuousMap.ext fun x ↦ congrArg (Prod.mk x) hφ)

end MicrolocalSheaf
