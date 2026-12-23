import Canon.Lemmas.StatementNotions.WebsterWilliamson.SmallSite.SchemeCharts

/-!
# The Galois automorphisms of a base change

Let `X` be a scheme over a field `k`, and let `F` be an extension field of `k`. An automorphism of
`F` over `k` gives an automorphism of the base change of `X` to `F`.

## Main definitions

* `WebsterWilliamson.SmallSite.baseChangeAut X F σ`: the automorphism.

## Main results

* `WebsterWilliamson.SmallSite.baseChangeAut_comp`
-/

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

namespace WebsterWilliamson.SmallSite

variable {k : Type} [Field k] (X : Over (Spec (.of k))) (F : Type) [Field F] [Algebra k F]

/-- The automorphism of the base change of `X` that belongs to an automorphism of `F`. -/
def baseChangeAut (σ : F ≃ₐ[k] F) : baseChange X F ⟶ baseChange X F :=
  pullback.map _ _ _ _ (𝟙 _) (Spec.map (CommRingCat.ofHom σ.toAlgHom.toRingHom)) (𝟙 _) (by simp)
    (by
      rw [Category.comp_id, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) σ.toAlgHom.comp_algebraMap.symm)

variable {X F} (σ τ : F ≃ₐ[k] F)

theorem baseChangeAut_fst : baseChangeAut X F σ ≫ pullback.fst _ _ = pullback.fst _ _ :=
  (pullback.lift_fst _ _ _).trans (Category.comp_id _)

theorem baseChangeAut_snd : baseChangeAut X F σ ≫ pullback.snd _ _ =
    pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom σ.toAlgHom.toRingHom) :=
  pullback.lift_snd _ _ _

theorem baseChangeAut_comp :
    baseChangeAut X F σ ≫ baseChangeAut X F τ = baseChangeAut X F (σ * τ) := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, baseChangeAut_fst, baseChangeAut_fst, baseChangeAut_fst]
  · rw [Category.assoc, baseChangeAut_snd, ← Category.assoc, baseChangeAut_snd, Category.assoc,
      ← Spec.map_comp, baseChangeAut_snd]
    rfl

theorem baseChangeAut_one : baseChangeAut X F (1 : F ≃ₐ[k] F) = 𝟙 _ := by
  refine pullback.hom_ext ?_ ?_
  · rw [baseChangeAut_fst, Category.id_comp]
  · rw [baseChangeAut_snd, Category.id_comp]
    exact (congrArg (pullback.snd _ _ ≫ ·) (Spec.map_id (.of F))).trans (Category.comp_id _)

/-- The automorphism of the base change of `X` that belongs to an automorphism of `F`, as an
isomorphism. -/
@[simps]
def baseChangeIso : baseChange X F ≅ baseChange X F where
  hom := baseChangeAut X F σ
  inv := baseChangeAut X F σ.symm
  hom_inv_id := (baseChangeAut_comp σ σ.symm).trans
    ((congrArg (baseChangeAut X F) (mul_inv_cancel σ)).trans baseChangeAut_one)
  inv_hom_id := (baseChangeAut_comp σ.symm σ).trans
    ((congrArg (baseChangeAut X F) (inv_mul_cancel σ)).trans baseChangeAut_one)

end WebsterWilliamson.SmallSite
