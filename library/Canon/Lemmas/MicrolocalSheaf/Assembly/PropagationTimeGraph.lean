import Canon.Lemmas.MicrolocalSheaf.Assembly.FragmentPatch
import Canon.Lemmas.MicrolocalSheaf.Manifold.LineEquivalence

/-!
# Propagation for products of the base with the parameters

Inverse image along the graph of a time function on `M × P` is an equivalence from the class of
the lift by the constant family: propagation on `(M × P) × ℝ`, read through the associativity of
products.

## Main statements

* `MicrolocalSheaf.isEquivalenceOn_timeGraph_snd`.
-/

universe w w' u

open CategoryTheory TopologicalSpace Set TopCat.Sheaf.Microlocal
open scoped Manifold ContDiff

noncomputable section

namespace MicrolocalSheaf

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {P : Type u} [TopologicalSpace P] [ChartedSpace H' P]

/-- The associativity of the product with the line. -/
abbrev lineAssoc (M P : Type u) [TopologicalSpace M] [TopologicalSpace P] :
    TopCat.of ((M × P) × ℝ) ⟶ TopCat.of (M × (P × ℝ)) :=
  TopCat.ofHom ⟨fun z => (z.1.1, z.1.2, z.2), by fun_prop⟩

/-- The associativity of the product with the line is a smooth open embedding. -/
theorem isSmoothOpenEmbedding_lineAssoc :
    IsSmoothOpenEmbedding ((𝓘(ℝ, E).prod I').prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, E).prod (I'.prod 𝓘(ℝ, ℝ)))
      (lineAssoc M P) :=
  .of_inverse (h := fun z => ((z.1, z.2.1), z.2.2))
    ((contMDiff_fst.comp contMDiff_fst).prodMk
      ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd))
    ((contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_snd))
    (fun _ => rfl) fun _ => rfl

/-- The differential of the associativity of products is that associativity. -/
theorem mfderiv_lineAssoc_apply (z : (M × P) × ℝ) (v : (E × E') × ℝ) :
    (mfderiv ((𝓘(ℝ, E).prod I').prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, E).prod (I'.prod 𝓘(ℝ, ℝ)))
      (lineAssoc M P) z : (E × E') × ℝ →L[ℝ] E × (E' × ℝ)) v = (v.1.1, v.1.2, v.2) := by
  have h₁ : HasMFDerivAt ((𝓘(ℝ, E).prod I').prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E)
      (fun z : (M × P) × ℝ => z.1.1) z _ := (hasMFDerivAt_fst z.1).comp z (hasMFDerivAt_fst z)
  have h₂ : HasMFDerivAt ((𝓘(ℝ, E).prod I').prod 𝓘(ℝ, ℝ)) I'
      (fun z : (M × P) × ℝ => z.1.2) z _ := (hasMFDerivAt_snd z.1).comp z (hasMFDerivAt_fst z)
  erw [(h₁.prodMk (h₂.prodMk (hasMFDerivAt_snd z))).mfderiv]
  rfl

/-- Read through associativity the lift by the constant family is the lift to the line. -/
theorem restrictCovectors_lineAssoc
    (B : Set (Manifold.CotangentBundle (𝓘(ℝ, E).prod I') (M × P))) :
    restrictCovectors ((𝓘(ℝ, E).prod I').prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, E).prod (I'.prod 𝓘(ℝ, ℝ)))
      (lineAssoc M P) (familyLift (Prod.snd : ℝ × Manifold.CotangentBundle 𝓘(ℝ, E) M → _) B) =
        lineLift B := by
  have h0 : ∀ z : ℝ × Manifold.CotangentBundle 𝓘(ℝ, E) M,
      timeCovariable (Prod.snd : ℝ × Manifold.CotangentBundle 𝓘(ℝ, E) M → _) z = 0 := fun z ↦ by
    simp [timeCovariable, mfderiv_const]
    exact map_zero _
  have key : ∀ (α : E →L[ℝ] ℝ) (π : E' →L[ℝ] ℝ) (v : (E × E') × ℝ),
      (α.coprod (π.coprod ((0 : ℝ) • ContinuousLinearMap.id ℝ ℝ))) (v.1.1, v.1.2, v.2) =
        (α.coprod π) v.1 := fun α π v => by simp
  ext p
  constructor
  · rintro ⟨Q, ⟨q, hq, t, h₁, h₂⟩, hQ, hp⟩
    have hp' : ∀ v, (p.2 : (E × E') × ℝ →L[ℝ] ℝ) v = (q.2 : E × E' →L[ℝ] ℝ) v.1 := fun v => by
      refine (DFunLike.congr_fun hp v).trans ?_
      show (Q.2 : E × E' × ℝ →L[ℝ] ℝ) ((mfderiv ((𝓘(ℝ, E).prod I').prod 𝓘(ℝ, ℝ))
        (𝓘(ℝ, E).prod (I'.prod 𝓘(ℝ, ℝ))) (lineAssoc M P) p.proj :
          (E × E') × ℝ →L[ℝ] E × (E' × ℝ)) v) = _
      refine (congrArg (fun w : E × E' × ℝ => (Q.2 : E × E' × ℝ →L[ℝ] ℝ) w)
        (mfderiv_lineAssoc_apply p.proj v)).trans ?_
      rw [h₂, h0]
      refine (key _ _ v).trans ?_
      exact DFunLike.congr_fun (ContinuousLinearMap.coprod_comp_inl_inr _) v.1
    refine ⟨(hp' (0, 1)).trans (q.2 : E × E' →L[ℝ] ℝ).map_zero, ?_⟩
    convert hq
    refine cotangent_ext ?_ (ContinuousLinearMap.ext fun w => hp' (w, 0))
    have h := hQ.symm.trans h₁
    simp only [Prod.ext_iff] at h
    exact Prod.ext h.1 h.2.1
  · rintro ⟨hτ, hB⟩
    let q := lineBasePart p
    refine ⟨⟨lineAssoc M P p.proj, (covector (basePart q)).coprod ((parameterPart q).coprod
      (timeCovariable (Prod.snd : ℝ × Manifold.CotangentBundle 𝓘(ℝ, E) M → _)
        (p.proj.2, basePart q) • ContinuousLinearMap.id ℝ ℝ))⟩,
      ⟨q, hB, p.proj.2, rfl, rfl⟩, rfl, ContinuousLinearMap.ext fun v => ?_⟩
    show _ = (covector (basePart q)).coprod ((parameterPart q).coprod _)
      ((mfderiv ((𝓘(ℝ, E).prod I').prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, E).prod (I'.prod 𝓘(ℝ, ℝ)))
        (lineAssoc M P) p.proj : (E × E') × ℝ →L[ℝ] E × (E' × ℝ)) v)
    refine Eq.trans ?_ (congrArg (fun w : E × E' × ℝ => ((covector (basePart q)).coprod
      ((parameterPart q).coprod _)) w) (mfderiv_lineAssoc_apply p.proj v)).symm
    rw [h0]
    refine Eq.trans ?_ (key _ _ v).symm
    refine Eq.trans ?_ (DFunLike.congr_fun (ContinuousLinearMap.coprod_comp_inl_inr _) v.1).symm
    have key' : ∀ (η : (E × E') × ℝ →L[ℝ] ℝ) (w : (E × E') × ℝ), η (0, 1) = 0 →
        η w = η (w.1, 0) := fun η w h => by
      conv_lhs => rw [show w = (w.1, 0) + w.2 • ((0 : E × E'), (1 : ℝ)) by simp, map_add, map_smul,
        h, smul_zero, add_zero]
    exact key' p.2 v hτ

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SecondCountableTopology M]
  [FiniteDimensional ℝ E'] [I'.Boundaryless] [IsManifold I' ∞ P] [T2Space P]
  [SecondCountableTopology P]
  (k : Type u) [Ring k] [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} k)]

/-- Inverse image along the graph of a time function on `M × P` is an equivalence from the class
of the lift by the constant family. -/
theorem isEquivalenceOn_timeGraph_snd (σ : C(P, ℝ))
    (B : Set (Manifold.CotangentBundle (𝓘(ℝ, E).prod I') (M × P))) :
    (derivedPullback k (timeGraph (M := M) σ)).IsEquivalenceOn
      (microClass (𝓘(ℝ, E).prod (I'.prod 𝓘(ℝ, ℝ)))
        (familyLift (Prod.snd : ℝ × Manifold.CotangentBundle 𝓘(ℝ, E) M → _) B))
      (microClass (𝓘(ℝ, E).prod I') B) := by
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I' 1 P := IsManifold.of_le (n := ∞) (by simp)
  have : LocallyCompactSpace E' := inferInstance
  have : LocallyCompactSpace H' := I'.locallyCompactSpace
  have : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace H' P
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  have h₁ := (isSmoothOpenEmbedding_lineAssoc (E := E) (M := M) (I' := I') (P := P)).isEquivalenceOn
    (k := k) (fun z => ⟨((z.1, z.2.1), z.2.2), rfl⟩)
    (familyLift (Prod.snd : ℝ × Manifold.CotangentBundle 𝓘(ℝ, E) M → _) B)
  rw [restrictCovectors_lineAssoc] at h₁
  exact (h₁.comp (isEquivalenceOn_lineGraph (k := k)
    (⟨fun z => σ z.2, by fun_prop⟩ : C(M × P, ℝ)) B)).congr (derivedPullbackCompIso _ _)

end MicrolocalSheaf
