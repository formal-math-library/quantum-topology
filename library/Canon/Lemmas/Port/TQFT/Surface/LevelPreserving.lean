import Canon.Lemmas.Port.Manifold.Orientation.Local
import Canon.Lemmas.Port.Notions.Manifold.ProductOrientation
import Canon.Lemmas.Port.Notions.Manifold.StandardOrientation
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Level-preserving maps of products with the line

A map `M × ℝ → N × ℝ` carrying levels to levels in an increasing way preserves the product
orientations exactly when its restriction to the level through the point preserves orientation.

## Main results

* `preservesOrientation_triangular_iff`: the linear statement;
* `preservesOrientationAt_levelPreserving_iff`: the statement for manifolds.
-/

open Module Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Port

section Linear

variable {E E' : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup E'] [Module ℝ E'] [FiniteDimensional ℝ E']

/-- A linear map `E × ℝ → E' × ℝ` which is `A` on `E` and stretches the line by `C > 0` modulo
`E'` preserves product orientations exactly when `A` preserves orientation. -/
theorem preservesOrientation_triangular_iff (hE : finrank ℝ E = finrank ℝ E')
    {M : E × ℝ →ₗ[ℝ] E' × ℝ} {A : E →ₗ[ℝ] E'} {C : ℝ} (hC : 0 < C)
    (hA : ∀ v, M (v, 0) = (A v, 0)) (hM : (M (0, 1)).2 = C)
    {o : Orientation ℝ E (Fin (finrank ℝ E))} {o' : Orientation ℝ E' (Fin (finrank ℝ E'))} :
    PreservesOrientation M (prodOrientation o realOrientation)
        (prodOrientation o' realOrientation) ↔ PreservesOrientation A o o' := by
  classical
  constructor
  · intro h
    have hinj : Injective A := fun v w hvw => congrArg Prod.fst
      (h.bijective.1 (show M (v, 0) = M (w, 0) by rw [hA, hA, hvw]))
    have hbij : Bijective A :=
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hE).1 hinj⟩
    refine (preservesOrientation_or_neg hbij o o').resolve_right fun hneg => h.not_neg ?_
    rw [← prodOrientation_neg_left]
    exact key hbij hneg
  · intro h
    exact key h.bijective h
where
  key {o₁ : Orientation ℝ E' (Fin (finrank ℝ E'))} (hbij : Bijective A)
      (h : PreservesOrientation A o o₁) :
      PreservesOrientation M (prodOrientation o realOrientation)
        (prodOrientation o₁ realOrientation) := by
    classical
    let e := LinearEquiv.ofBijective A hbij
    let S : E × ℝ →ₗ[ℝ] E × ℝ := (e.symm.toLinearMap.prodMap LinearMap.id) ∘ₗ M
    have hS : M = (A.prodMap LinearMap.id) ∘ₗ S := LinearMap.ext fun p => Prod.ext
      ((e.apply_symm_apply (M p).1).symm) rfl
    have hdet : LinearMap.det S = C := by
      let b := (finBasis ℝ E).prod (Basis.singleton (Fin 1) ℝ)
      rw [← LinearMap.det_toMatrix b]
      have hm : LinearMap.toMatrix b b S = Matrix.fromBlocks 1
          (Matrix.of fun i _ => (finBasis ℝ E).repr (S (0, 1)).1 i) 0 (C • 1) := by
        ext (i | i) (j | j)
        · have : e.symm (A (finBasis ℝ E j)) = finBasis ℝ E j := e.symm_apply_apply _
          simp [b, S, LinearMap.toMatrix_apply, hA, this, Matrix.one_apply, Finsupp.single_apply,
            eq_comm]
        · simp [b, S, LinearMap.toMatrix_apply]
        · simp [b, S, LinearMap.toMatrix_apply, hA]
        · simp [b, S, LinearMap.toMatrix_apply, hM, Subsingleton.elim i j]
      rw [hm, Matrix.det_fromBlocks_zero₂₁]
      simp
    rw [hS]
    exact ((preservesOrientation_self_iff_det_pos _ _).2 (hdet ▸ hC)).comp
      (h.prodMap (preservesOrientation_id realOrientation))

end Linear

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]

/-- A map of products with the line which near a point acts on the second coordinate by an
increasing function preserves product orientations there exactly when it does so on the level. -/
theorem preservesOrientationAt_levelPreserving_iff (hE : finrank ℝ E = finrank ℝ E')
    {o : ManifoldOrientation I M} {o' : ManifoldOrientation J N} {G : M × ℝ → N × ℝ}
    {x : M} {s : ℝ} {χ : ℝ → ℝ} (hG : MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ)) G (x, s))
    (hsnd : ∀ᶠ p in 𝓝 (x, s), (G p).2 = χ p.2) (hχ : 0 < deriv χ s) :
    PreservesOrientationAt (o.prod ManifoldOrientation.real) (o'.prod ManifoldOrientation.real) G
        (x, s) ↔ PreservesOrientationAt o o' (fun y => (G (y, s)).1) x := by
  set D : E × ℝ →L[ℝ] E' × ℝ := differential (I.prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ)) G (x, s)
  set D' : E →L[ℝ] E' := differential I J (fun y => (G (y, s)).1) x
  have hi : MDifferentiableAt I (I.prod 𝓘(ℝ, ℝ)) (fun y : M => (y, s)) x :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hiv : ∀ v : E, differential I (I.prod 𝓘(ℝ, ℝ)) (fun y : M => (y, s)) x v = (v, 0) := by
    intro v
    have h : HasMFDerivAt I (I.prod 𝓘(ℝ, ℝ)) (fun y : M => (y, s)) x _ :=
      (hasMFDerivAt_id x).prodMk (hasMFDerivAt_const s x)
    exact (DFunLike.congr_fun h.mfderiv v).trans rfl
  have h₁ : ∀ v, D' v = (D (v, 0)).1 := fun v => by
    rw [← hiv v]
    have hfst : MDifferentiableAt (J.prod 𝓘(ℝ, ℝ)) J (Prod.fst : N × ℝ → N) (G (x, s)) :=
      mdifferentiableAt_fst
    refine (DFunLike.congr_fun (mfderiv_comp x hfst (hG.comp x hi)) v).trans ?_
    rw [mfderiv_fst]
    exact congrArg Prod.fst (DFunLike.congr_fun (mfderiv_comp x hG hi) v)
  have h₂ : ∀ p, (D p).2 = p.2 * deriv χ s := fun p => by
    have hsnd' : MDifferentiableAt (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (Prod.snd : N × ℝ → ℝ) (G (x, s)) :=
      mdifferentiableAt_snd
    have ha := DFunLike.congr_fun (mfderiv_comp (x, s) hsnd' hG) p
    rw [mfderiv_snd] at ha
    refine ha.symm.trans ?_
    have hev : (Prod.snd ∘ G) =ᶠ[𝓝 (x, s)] χ ∘ Prod.snd := hsnd
    rw [hev.mfderiv_eq]
    have hχ' : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) χ (Prod.snd (x, s)) :=
      (differentiableAt_of_deriv_ne_zero hχ.ne').mdifferentiableAt
    refine (DFunLike.congr_fun (mfderiv_comp (x, s) hχ' mdifferentiableAt_snd) p).trans ?_
    rw [mfderiv_snd]
    show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) χ s p.2 = _
    rw [mfderiv_eq_fderiv]
    exact (DFunLike.congr_fun
      (differentiableAt_of_deriv_ne_zero hχ.ne').hasDerivAt.hasFDerivAt.fderiv p.2).trans rfl
  exact preservesOrientation_triangular_iff hE hχ (A := D'.toLinearMap)
    (fun v => Prod.ext (h₁ v).symm ((h₂ (v, 0)).trans (zero_mul _)))
    ((h₂ (0, 1)).trans (one_mul _))

end Port
