/-
Diffeomorphisms that depend on a parameter and turn one transverse field to another.
-/
import Canon.Lemmas.Manifold.TransverseCarry

/-!
# Turning one transverse field to another

Let `S` and `T` be vector fields along a closed submanifold such that no vector between them is
tangent to the submanifold.  A diffeomorphism that fixes the submanifold carries `S` to `T`.  If the
fields depend smoothly on a parameter, then so does the diffeomorphism, and it is the identity where
the fields agree.

## Main result

* `Manifold.exists_diffeomorph_turning`
-/

open Set Topology
open scoped ContDiff

noncomputable section

namespace Manifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {M : Type*} [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M] {i : M → X}
  [T2Space X] [SigmaCompactSpace X]

/-- **Turning one transverse field to another**, with a parameter: no vector between the fields `S`
and `T` is tangent to the closed submanifold `i`, so diffeomorphisms that fix the submanifold carry
`S` to `T`.  They are the identity for the parameters for which the fields agree. -/
theorem exists_diffeomorph_turning (hi : IsEmbeddedSubmanifold 𝓘(ℝ, F) 𝓘(ℝ, E) i)
    (hc : IsClosed (range i)) {S T : ℝ × X → E}
    (hS : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E).tangent ∞
      fun q => (⟨q.2, S q⟩ : TangentBundle 𝓘(ℝ, E) X))
    (hT : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E).tangent ∞
      fun q => (⟨q.2, T q⟩ : TangentBundle 𝓘(ℝ, E) X))
    (h : ∀ t m w, (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) i m w : E) ∉ segment ℝ (S (t, i m)) (T (t, i m))) :
    ∃ ψ : ℝ → X ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ X,
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun q : ℝ × X => ψ q.1 q.2) ∧
      IsProperMap (fun q : ℝ × X => (q.1, ψ q.1 q.2)) ∧ (∀ t m, ψ t (i m) = i m) ∧
      (∀ t m, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (ψ t) (i m) (S (t, i m)) : E) = T (t, i m)) ∧
      ∀ t, (∀ x, S (t, x) = T (t, x)) → ψ t = Diffeomorph.refl _ _ _ := by
  have hX : IsManifold (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞ (ℝ × X) := inferInstance
  have hM : IsManifold (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) ∞ (ℝ × M) := inferInstance
  have key := @exists_isotopy_carrying (ℝ × E) (ℝ × F) _ _ _ _ _ _ (ℝ × X) _
    (prodChartedSpace ℝ ℝ E X)
  rw [modelWithCornersSelf_prod] at key
  have key' := @key hX (ℝ × M) _ (prodChartedSpace ℝ ℝ F M)
  rw [modelWithCornersSelf_prod] at key'
  let χ : ℝ → ℝ := Real.smoothTransition
  have hχ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E))) 𝓘(ℝ, ℝ) ∞
      fun q : ℝ × ℝ × X => χ q.1 :=
    Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst
  let U : ℝ × ℝ × X → E := fun q => (1 - χ q.1) • S q.2 + χ q.1 • T q.2
  have hU : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E))) 𝓘(ℝ, E).tangent ∞
      fun q : ℝ × ℝ × X => (⟨q.2.2, U q⟩ : TangentBundle 𝓘(ℝ, E) X) := fun q =>
    contMDiffAt_add_along
      (contMDiffAt_smul_along ((contMDiff_const.sub hχ) q) ((hS.comp contMDiff_snd) q))
      (contMDiffAt_smul_along (hχ q) ((hT.comp contMDiff_snd) q))
  have hi' : IsEmbeddedSubmanifold (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E))
      (Prod.map (id : ℝ → ℝ) i) :=
    { isEmbedding := IsEmbedding.id.prodMap hi.isEmbedding
      contMDiff := contMDiff_id.prodMap hi.contMDiff
      injective_mfderiv := fun m => by
        rw [mfderiv_prodMap mdifferentiableAt_id (hi.contMDiff.mdifferentiable (by simp) _),
          mfderiv_id]
        exact Function.injective_id.prodMap (hi.injective_mfderiv m.2) }
  obtain ⟨φ, hv, hφi, hφU, hφx⟩ : ∃ φ : (ℝ × X) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod 𝓘(ℝ, E), 𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)⟯
      (ℝ × X), (∀ q, (φ q).1 = q.1) ∧ (∀ t m, φ (t, i m) = (t, i m)) ∧
      (∀ t m, (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) φ (t, i m)
        ((0 : ℝ), S (t, i m)) : ℝ × E) = (0, T (t, i m))) ∧ ∀ q, S q = T q → φ q = q := by
    obtain ⟨ψ, h0, -, -, hψi, hψU, hψx, hψp⟩ := @key' hM (Prod.map id i)
      (fun q => ((0 : ℝ), U q)) inferInstance inferInstance hi' (by
        rw [range_prodMap, range_id]
        exact isClosed_univ.prod hc) (by
        have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E))) 𝓘(ℝ, ℝ).tangent ∞
            (fun q : ℝ × ℝ × X => (⟨q.2.1, (0 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
          (contMDiff_modelSpace_constField 𝓘(ℝ, ℝ) 0).comp (contMDiff_fst.comp contMDiff_snd)
        exact (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ)) (M := ℝ) (I' := 𝓘(ℝ, E))
          (M' := X)).comp (h1.prodMk hU)) (by
        rintro r ⟨t, m⟩ w hw
        rw [mfderiv_prodMap mdifferentiableAt_id (hi.contMDiff.mdifferentiable (by simp) _)] at hw
        refine h t m w.2 ?_
        rw [segment_eq_image]
        exact ⟨χ r, ⟨Real.smoothTransition.nonneg r, Real.smoothTransition.le_one r⟩,
          (congrArg Prod.snd hw).symm⟩) 0
    refine ⟨ψ 1, fun q => hψp Prod.fst contMDiff_fst (fun q => ?_) 1 q, fun t m => hψi 1 (t, m),
      fun t m => ?_, fun q hq => hψx q (fun r => ?_) 1⟩
    · have h1 := (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) q.2).mfderiv
      exact congrArg (fun L : ℝ × E →L[ℝ] ℝ => L (0, U q)) h1
    · have h1 := hψU 1 (t, m)
      simpa [U, χ] using h1
    · simp only [U, hq, ← add_smul, sub_add_cancel]
  have hv' : ∀ q, (φ.symm q).1 = q.1 := fun q => by rw [← hv, φ.apply_symm_apply]
  have hφt : ∀ t x, (t, (φ (t, x)).2) = φ (t, x) := fun t x => Prod.ext (hv (t, x)).symm rfl
  have hφt' : ∀ t x, (t, (φ.symm (t, x)).2) = φ.symm (t, x) := fun t x =>
    Prod.ext (hv' (t, x)).symm rfl
  let ψ : ℝ → X ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ X := fun t =>
    { toFun := fun x => (φ (t, x)).2
      invFun := fun x => (φ.symm (t, x)).2
      left_inv := fun x => by
        change (φ.symm (t, (φ (t, x)).2)).2 = x
        rw [hφt, φ.symm_apply_apply]
      right_inv := fun x => by
        change (φ (t, (φ.symm (t, x)).2)).2 = x
        rw [hφt', φ.apply_symm_apply]
      contMDiff_toFun :=
        contMDiff_snd.comp (φ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
      contMDiff_invFun :=
        contMDiff_snd.comp (φ.symm.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)) }
  refine ⟨ψ, contMDiff_snd.comp φ.contMDiff, ?_, fun t m => congrArg Prod.snd (hφi t m),
    fun t m => ?_, fun t ht => Diffeomorph.ext fun x => congrArg Prod.snd (hφx (t, x) (ht x))⟩
  · exact (funext fun q : ℝ × X => hφt q.1 q.2) ▸ φ.toHomeomorph.isProperMap
  · have h1 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (ψ t) (i m) _ :=
      (hasMFDerivAt_snd _).comp (i m) (HasMFDerivAt.comp (i m) (g := φ)
        (φ.contMDiff.mdifferentiable (by simp) (t, i m)).hasMFDerivAt
        ((hasMFDerivAt_const t (i m)).prodMk (hasMFDerivAt_id (i m))))
    exact (congrArg (fun L : E →L[ℝ] E => L (S (t, i m))) h1.mfderiv).trans
      (congrArg Prod.snd (hφU t m))

end Manifold
