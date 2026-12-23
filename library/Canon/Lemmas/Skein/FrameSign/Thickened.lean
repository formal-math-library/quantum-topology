/-
The parallelization of a thickened surface given by an immersion of the surface in three-space.
-/
import Canon.Lemmas.Skein.FrameSign.Band

/-!
# The parallelization of a thickened surface

Let `j` be a map of a surface `S` to three-space and `N` a field of vectors of three-space along
`S`.  They give a map `Skein.FrameSign.thickenedParallelization I j N` from the tangent bundle of
the thickened surface `S × ℝ` to `ℝ³`: the tangent vector `(w, a)` at the point `(x, s)` is sent
to `dj_x w + a • N x`.  When `j` is an immersion and `N` is transverse to it, this is an
isomorphism on every tangent space, a parallelization of `S × ℝ` which does not depend on the
height.

## Main definitions and results

* `Skein.FrameSign.thickenedParallelization`: the map on the tangent bundle of `S × ℝ`.
* `Skein.FrameSign.isParallelization_thickenedParallelization`: for an immersion `j` and a
  continuous transverse field `N` it is a parallelization of `S × ℝ`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

namespace FrameSign

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The parallelization of the thickened surface `S × ℝ` given by a map `j` of the surface `S`
to three-space and a field `N` of vectors of three-space along `S`: the tangent vector `(w, a)`
at the point `(x, s)` is sent to `dj_x w + a • N x`.  It does not depend on the height `s`. -/
def thickenedParallelization (j N : S → EuclideanSpace ℝ (Fin 3)) :
    TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) → Fin 3 → ℝ := fun ξ =>
  WithLp.ofLp (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j ξ.1.1 (ξ.2 : E × ℝ).1) +
    (ξ.2 : E × ℝ).2 • WithLp.ofLp (N ξ.1.1)

variable {I} {j N : S → EuclideanSpace ℝ (Fin 3)}

/-- The value of the parallelization of the thickened surface on the tangent vector `(w, a)` at
the point `(x, s)`. -/
@[simp]
theorem thickenedParallelization_apply (x : S) (s : ℝ) (w : E) (a : ℝ) :
    thickenedParallelization I j N ⟨(x, s), (w, a)⟩ =
      WithLp.ofLp (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x w) + a • WithLp.ofLp (N x) :=
  rfl

variable [IsManifold I ∞ S]

/-- The parallelization of the thickened surface given by an immersion `j` of the surface in
three-space and a continuous field `N` of vectors transverse to it is a parallelization: it is
continuous on the tangent bundle of `S × ℝ`, and linear and injective on every tangent space. -/
theorem isParallelization_thickenedParallelization
    (hj : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ j) (hN : Continuous N)
    (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (htr : ∀ x, N x ∉ Set.range (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x)) :
    IsParallelization (I.prod 𝓘(ℝ, ℝ)) (thickenedParallelization I j N) where
  continuous := by
    -- the differential of a continuously differentiable map to a normed space is continuous
    have key : ∀ {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : S × ℝ → A},
        ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, A) 1 f →
        Continuous fun ξ : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) =>
          (mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, A) f ξ.1 ξ.2 : A) := fun {A} _ _ f hf =>
      (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, A)).continuous).comp
        (hf.continuous_tangentMap le_rfl)
    have h1 : Continuous fun ξ : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) =>
        WithLp.ofLp (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j ξ.1.1 (ξ.2 : E × ℝ).1) := by
      have h := key (f := j ∘ Prod.fst) ((hj.comp contMDiff_fst).of_le (by simp))
      refine ((PiLp.continuous_ofLp 2 _).comp h).congr fun ξ => ?_
      have hd : mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (j ∘ Prod.fst) ξ.1 =
          (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j ξ.1.1).comp
            (mfderiv (I.prod 𝓘(ℝ, ℝ)) I Prod.fst ξ.1) :=
        mfderiv_comp ξ.1 ((hj ξ.1.1).mdifferentiableAt (by simp)) mdifferentiableAt_fst
      change WithLp.ofLp (mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (j ∘ Prod.fst) ξ.1 ξ.2) = _
      rw [hd, mfderiv_fst]
      rfl
    have h2 : Continuous fun ξ : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) => (ξ.2 : E × ℝ).2 := by
      have h := key (f := (Prod.snd : S × ℝ → ℝ)) contMDiff_snd
      refine h.congr fun ξ => ?_
      rw [mfderiv_snd]
      rfl
    have h3 : Continuous fun ξ : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) =>
        WithLp.ofLp (N ξ.1.1) :=
      (PiLp.continuous_ofLp 2 _).comp
        (hN.comp (continuous_fst.comp (FiberBundle.continuous_proj _ _)))
    exact h1.add (h2.smul h3)
  map_add := fun x (v w : E × ℝ) => by
    let D : E →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x.1
    change WithLp.ofLp (D (v + w).1) + (v + w).2 • WithLp.ofLp (N x.1) =
      (WithLp.ofLp (D v.1) + v.2 • WithLp.ofLp (N x.1)) +
        (WithLp.ofLp (D w.1) + w.2 • WithLp.ofLp (N x.1))
    rw [Prod.fst_add, Prod.snd_add, map_add, WithLp.ofLp_add, add_smul]
    abel
  map_smul := fun x c (v : E × ℝ) => by
    let D : E →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x.1
    change WithLp.ofLp (D (c • v).1) + (c • v).2 • WithLp.ofLp (N x.1) =
      c • (WithLp.ofLp (D v.1) + v.2 • WithLp.ofLp (N x.1))
    rw [Prod.smul_fst, Prod.smul_snd, map_smul, WithLp.ofLp_smul, smul_add, smul_eq_mul,
      mul_smul]
  injective := fun x (v : E × ℝ) hv => by
    let D : E →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x.1
    have hv' : D v.1 + v.2 • N x.1 = 0 := by
      apply (WithLp.ofLp_injective 2).eq_iff.1
      rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_zero]
      exact hv
    by_cases ha : v.2 = 0
    · rw [ha, zero_smul, add_zero] at hv'
      have hw : v.1 = 0 := hinj x.1 (hv'.trans (map_zero D).symm)
      exact Prod.ext hw ha
    · refine (htr x.1 ⟨-(v.2)⁻¹ • v.1, ?_⟩).elim
      change D (-(v.2)⁻¹ • v.1) = N x.1
      rw [map_smul, eq_neg_of_add_eq_zero_left hv', smul_neg, neg_smul, neg_neg, smul_smul,
        inv_mul_cancel₀ ha, one_smul]

end FrameSign

end Skein
