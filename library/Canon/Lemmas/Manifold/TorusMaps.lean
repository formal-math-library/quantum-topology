/-
Smooth maps of the two-torus in real parameters.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.LocalDiffeomorphFibres

/-!
# Smooth maps of the two-torus

The plane covers the torus by `(a, b) ↦ (exp (i a), exp (i b))`, so a smooth map of the plane with
both periods `2π` is a smooth map of the torus.  The torus is compact, so its smooth embeddings in
a vector space are the injective smooth maps with injective differentials.

## Main results

* `Manifold.isImmersion_torus_iff`, `Manifold.isSmoothEmbedding_torus_iff`: the criteria for
  immersions and embeddings.
* `Manifold.exists_torusFamily`: periodic families as families of maps of the torus.
* `Manifold.isSmoothEmbedding_of_torusCover`: the criterion in real parameters.
-/

open Set Real
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The immersions of the two-torus in a vector space are the smooth maps with injective
differentials. -/
theorem isImmersion_torus_iff [FiniteDimensional ℝ E] {φ : Circle × Circle → E} :
    IsImmersion ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, E) ∞ φ ↔
      ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, E) ∞ φ ∧
        ∀ x, Function.Injective (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, E) φ x) := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) (Circle × Circle) :=
    inferInstanceAs (ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace ℝ (Fin 1))) (Circle × Circle))
  have e := modelWithCornersSelf_prod (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 1))
    (F := EuclideanSpace ℝ (Fin 1))
  have : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ∞
      (Circle × Circle) := by
    rw [e]
    exact inferInstanceAs (IsManifold ((𝓡 1).prod (𝓡 1)) ∞ (Circle × Circle))
  have h := isImmersion_iff_injective_mfderiv
    (E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) (E'' := E) (n := ∞) (by simp)
    (f := φ)
  rwa [e] at h

/-- The smooth embeddings of the two-torus in a vector space are the injective smooth maps with
injective differentials. -/
theorem isSmoothEmbedding_torus_iff [FiniteDimensional ℝ E] {φ : Circle × Circle → E} :
    IsSmoothEmbedding ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, E) ∞ φ ↔
      ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, E) ∞ φ ∧ Function.Injective φ ∧
        ∀ x, Function.Injective (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, E) φ x) := by
  rw [isSmoothEmbedding_iff, isImmersion_torus_iff]
  exact ⟨fun h => ⟨h.1.1, h.2.injective, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩,
    (h.1.continuous.isClosedEmbedding h.2.1).isEmbedding⟩⟩

/-- The covering of the torus by the plane. -/
def torusCover (x : ℝ × ℝ) : Circle × Circle := (Circle.exp x.1, Circle.exp x.2)

theorem torusCover_surjective : Function.Surjective torusCover := fun x =>
  ⟨(_, _), Prod.ext (Circle.exp_arg x.1) (Circle.exp_arg x.2)⟩

/-- The covering of the torus by the plane is a local diffeomorphism. -/
theorem isLocalDiffeomorph_torusCover :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) ∞ torusCover := by
  have h := (isLocalDiffeomorph_circleExp (n := ∞)).prodMap (isLocalDiffeomorph_circleExp (n := ∞))
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact h

/-- The covering of the product of the line of times with the torus is a local diffeomorphism. -/
theorem isLocalDiffeomorph_torusCover_time :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × (ℝ × ℝ)) (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) ∞
      (Prod.map (id : ℝ → ℝ) torusCover) := by
  have h := IsLocalDiffeomorph.prodMap (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph
    isLocalDiffeomorph_torusCover
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact h

/-- A smooth family of maps of the plane with both periods `2π` comes from a smooth family of maps
of the torus. -/
theorem exists_torusFamily {G : ℝ → ℝ × ℝ → E} (hG : ContDiff ℝ ∞ (Function.uncurry G))
    (h₁ : ∀ t a b, G t (a + 2 * π, b) = G t (a, b))
    (h₂ : ∀ t a b, G t (a, b + 2 * π) = G t (a, b)) :
    ∃ Φ : ℝ → Circle × Circle → E,
      ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) 𝓘(ℝ, E) ∞ (Function.uncurry Φ) ∧
        ∀ t x, Φ t (torusCover x) = G t x := by
  have hG' : ∀ t x y, torusCover x = torusCover y → G t x = G t y := by
    rintro t ⟨a, b⟩ ⟨c, d⟩ h
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h)
    obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h)
    rw [show a = c + k * (2 * π) from hk, show b = d + l * (2 * π) from hl]
    exact ((show Function.Periodic (fun s => G t (s, d + l * (2 * π))) (2 * π) from
      fun s => h₁ t s _).int_mul k c).trans
        ((show Function.Periodic (fun s => G t (c, s)) (2 * π) from fun s => h₂ t c s).int_mul l d)
  refine ⟨fun t x => G t (Function.surjInv torusCover_surjective x), ?_,
    fun t x => hG' t _ _ (Function.surjInv_eq torusCover_surjective _)⟩
  refine isLocalDiffeomorph_torusCover_time.contMDiff_of_comp
    (Function.surjective_id.prodMap torusCover_surjective) ?_
  rw [show Function.uncurry (fun t x => G t (Function.surjInv torusCover_surjective x)) ∘
      Prod.map id torusCover = Function.uncurry G from
    funext fun x => hG' x.1 _ _ (Function.surjInv_eq torusCover_surjective _)]
  exact hG.contMDiff

section

variable {φ : Circle × Circle → E} {G : ℝ × ℝ → E} (hφ : ∀ x, φ (torusCover x) = G x)
  (hG : ContDiff ℝ ∞ G)

include hφ hG

/-- A map of the torus that is smooth in real parameters is smooth. -/
theorem contMDiff_of_torusCover : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, E) ∞ φ :=
  isLocalDiffeomorph_torusCover.contMDiff_of_comp torusCover_surjective
    (by rw [show φ ∘ torusCover = G from funext hφ]; exact hG.contMDiff)

/-- The differential of a map of the torus in real parameters. -/
theorem mfderiv_torusCover_apply (x v : ℝ × ℝ) :
    mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, E) φ (torusCover x)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) torusCover x v) = fderiv ℝ G x v := by
  have h := mfderiv_comp x
    ((contMDiff_of_torusCover hφ hG).mdifferentiableAt (x := torusCover x) (by simp))
    ((isLocalDiffeomorph_torusCover x).mdifferentiableAt (by simp))
  rw [show φ ∘ torusCover = G from funext hφ, mfderiv_eq_fderiv] at h
  exact (DFunLike.congr_fun h v).symm

omit hφ hG in
/-- Every tangent vector of the torus is one in real parameters. -/
theorem mfderiv_torusCover_surjective (x : ℝ × ℝ) :
    Function.Surjective (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) torusCover x) :=
  ((isLocalDiffeomorph_torusCover x).mfderivToContinuousLinearEquiv (by simp)).surjective

/-- A map of the torus is an immersion if it is one in real parameters. -/
theorem isImmersion_of_torusCover [FiniteDimensional ℝ E]
    (hd : ∀ x, Function.Injective (fderiv ℝ G x)) :
    IsImmersion ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, E) ∞ φ := by
  refine isImmersion_torus_iff.2 ⟨contMDiff_of_torusCover hφ hG, fun x => ?_⟩
  obtain ⟨x, rfl⟩ := torusCover_surjective x
  intro v w hvw
  obtain ⟨v, rfl⟩ := mfderiv_torusCover_surjective x v
  obtain ⟨w, rfl⟩ := mfderiv_torusCover_surjective x w
  exact congrArg _ (hd x ((mfderiv_torusCover_apply hφ hG x v).symm.trans
    (hvw.trans (mfderiv_torusCover_apply hφ hG x w))))

/-- **Criterion in real parameters.** A map of the torus is a smooth embedding if in real
parameters it is smooth, injective up to the periods and an immersion. -/
theorem isSmoothEmbedding_of_torusCover [FiniteDimensional ℝ E]
    (hi : ∀ x y, G x = G y → torusCover x = torusCover y)
    (hd : ∀ x, Function.Injective (fderiv ℝ G x)) :
    IsSmoothEmbedding ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, E) ∞ φ := by
  refine ⟨isImmersion_of_torusCover hφ hG hd,
    ((contMDiff_of_torusCover hφ hG).continuous.isClosedEmbedding fun x y h => ?_).isEmbedding⟩
  obtain ⟨x, rfl⟩ := torusCover_surjective x
  obtain ⟨y, rfl⟩ := torusCover_surjective y
  exact hi x y (by rwa [hφ, hφ] at h)

end

end Manifold
