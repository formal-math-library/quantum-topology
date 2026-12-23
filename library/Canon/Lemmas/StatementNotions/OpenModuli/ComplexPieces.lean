/-
Complex structures on surfaces that are glued from pieces.
-/
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.StatementNotions.OpenModuli.EmbeddingFamilies
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Families of complex structures on glued surfaces

Families of complex structures on pieces of a surface that agree on the overlaps form a family of
complex structures on the surface.

## Main results

* `StatementNotions.OpenModuli.contMDiffAt_endomorphism_iff`
* `StatementNotions.OpenModuli.IsComplexFamily.exists_pullback`
* `StatementNotions.OpenModuli.exists_isComplexFamily`
-/

open Set Filter Topology Function Manifold ContinuousLinearMap
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

variable {n : ℕ} {P W : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
  [IsManifold (𝓡∂ 2) ∞ P] [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 2) W]
  [IsManifold (𝓡∂ 2) ∞ W]

/-- A field of endomorphisms on the image of a piece is smooth where it is so on the piece. -/
theorem contMDiffAt_endomorphism_iff {i : ExtendedSimplex n → P → W} (hi : IsEmbeddingFamily i)
    {J : ExtendedSimplex n → ∀ x : P, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}
    {J' : ExtendedSimplex n → ∀ w : W, TangentSpace (𝓡∂ 2) w →L[ℝ] TangentSpace (𝓡∂ 2) w}
    (h : ∀ b x v, mfderiv (𝓡∂ 2) (𝓡∂ 2) (i b) x (J b x v) =
      J' b (i b x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (i b) x v)) (b : ExtendedSimplex n) (x : P) :
    ContMDiffAt ((𝓡 n).prod (𝓡∂ 2)) ((𝓡∂ 2).prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
        (fun p : ExtendedSimplex n × W => Bundle.TotalSpace.mk'
          (E := fun x : W => TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x)
          (Plane →L[ℝ] Plane) p.2 (J' p.1 p.2)) (b, i b x) ↔
      ContMDiffAt ((𝓡 n).prod (𝓡∂ 2)) ((𝓡∂ 2).prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
        (fun p : ExtendedSimplex n × P => Bundle.TotalSpace.mk'
          (E := fun x : P => TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x)
          (Plane →L[ℝ] Plane) p.2 (J p.1 p.2)) (b, x) := by
  refine ((hi.isLocalDiffeomorph (b, x)).contMDiffAt_comp_iff (f := fun p : ExtendedSimplex n × W =>
    Bundle.TotalSpace.mk' (E := fun x : W => TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x)
      (Plane →L[ℝ] Plane) p.2 (J' p.1 p.2))).symm.trans ?_
  rw [contMDiffAt_hom_bundle, contMDiffAt_hom_bundle]
  have hA : ContMDiffAt ((𝓡 n).prod (𝓡∂ 2)) 𝓘(ℝ, Plane →L[ℝ] Plane) ∞
      (inTangentCoordinates (𝓡∂ 2) (𝓡∂ 2) (fun p : ExtendedSimplex n × P => p.2)
        (fun p => i p.1 p.2) (fun p => mfderiv (𝓡∂ 2) (𝓡∂ 2) (i p.1) p.2) (b, x)) (b, x) :=
    ContMDiffAt.mfderiv (fun (p : ExtendedSimplex n × P) => i p.1) (fun p => p.2)
      (hi.contMDiff_uncurry.comp
        ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd)).contMDiffAt
      contMDiffAt_snd (by simp)
  set A := inTangentCoordinates (𝓡∂ 2) (𝓡∂ 2) (fun p : ExtendedSimplex n × P => p.2)
    (fun p => i p.1 p.2) (fun p => mfderiv (𝓡∂ 2) (𝓡∂ 2) (i p.1) p.2) (b, x) with hAdef
  have hx : ∀ᶠ p in 𝓝 (b, x), p.2 ∈ (trivializationAt Plane (TangentSpace (𝓡∂ 2)) x).baseSet :=
    continuousAt_snd.eventually_mem ((trivializationAt Plane _ x).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' x))
  have hw : ∀ᶠ p in 𝓝 (b, x),
      i p.1 p.2 ∈ (trivializationAt Plane (TangentSpace (𝓡∂ 2)) (i b x)).baseSet :=
    (hi.contMDiff_uncurry.continuous.continuousAt (x := (b, x))).eventually_mem
      ((trivializationAt Plane _ (i b x)).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' (i b x)))
  have hAeq : ∀ p : ExtendedSimplex n × P, ∀ h1 h2, A p =
      ((trivializationAt Plane (TangentSpace (𝓡∂ 2)) (i b x)).continuousLinearEquivAt ℝ
        (i p.1 p.2) h2 : _ →L[ℝ] Plane) ∘L mfderiv (𝓡∂ 2) (𝓡∂ 2) (i p.1) p.2 ∘L
          ((trivializationAt Plane (TangentSpace (𝓡∂ 2)) x).continuousLinearEquivAt ℝ p.2
            h1).symm := fun p h1 h2 => inCoordinates_eq h1 h2
  have hinv : ∀ p : ExtendedSimplex n × P,
      p.2 ∈ (trivializationAt Plane (TangentSpace (𝓡∂ 2)) x).baseSet →
      i p.1 p.2 ∈ (trivializationAt Plane (TangentSpace (𝓡∂ 2)) (i b x)).baseSet →
      (A p).IsInvertible := fun p h1 h2 => by
    rw [hAeq p h1 h2]
    exact isInvertible_equiv.comp (IsInvertible.comp
      ⟨(hi.isLocalDiffeomorph_apply p.1 p.2).mfderivToContinuousLinearEquiv (by simp),
        IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe _ _⟩ isInvertible_equiv)
  have hA' := ((hinv (b, x) hx.self_of_nhds hw.self_of_nhds).contDiffAt_map_inverse
    (n := ∞)).contMDiffAt.comp (b, x) hA
  have key : ∀ᶠ p in 𝓝 (b, x), (A p).IsInvertible ∧
      (inCoordinates Plane (TangentSpace (𝓡∂ 2)) Plane (TangentSpace (𝓡∂ 2)) (i b x) (i p.1 p.2)
        (i b x) (i p.1 p.2) (J' p.1 (i p.1 p.2))) ∘L A p = A p ∘L inCoordinates Plane
          (TangentSpace (𝓡∂ 2)) Plane (TangentSpace (𝓡∂ 2)) x p.2 x p.2 (J p.1 p.2) := by
    filter_upwards [hx, hw] with p h1 h2
    refine ⟨hinv p h1 h2, ?_⟩
    rw [hAeq p h1 h2, inCoordinates_eq h2 h2, inCoordinates_eq h1 h1]
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [coe_comp, comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
    rw [h]
  refine and_congr (iff_of_true (hi.contMDiff_uncurry (b, x)) contMDiffAt_snd) ⟨fun hB => ?_,
    fun hB => ?_⟩
  · refine ((hA'.clm_comp hB).clm_comp hA).congr_of_eventuallyEq ?_
    filter_upwards [key] with p ⟨⟨e, he⟩, hp⟩
    refine Eq.trans ?_ ((congrArg ((A p).inverse ∘L ·) hp).symm.trans
      (ContinuousLinearMap.comp_assoc _ _ _).symm)
    rw [← he, inverse_equiv]
    exact ContinuousLinearMap.ext fun v => (e.symm_apply_apply _).symm
  · refine ((hA.clm_comp hB).clm_comp hA').congr_of_eventuallyEq ?_
    filter_upwards [key] with p ⟨⟨e, he⟩, hp⟩
    refine Eq.trans ?_ (congrArg (· ∘L (A p).inverse) hp)
    rw [← he, inverse_equiv]
    exact ContinuousLinearMap.ext fun v => (congrArg _ (e.apply_symm_apply v)).symm

/-- A field of endomorphisms is smooth on the image of a piece if it is so on the piece. -/
theorem contMDiffAt_endomorphism {i : ExtendedSimplex n → P → W} (hi : IsEmbeddingFamily i)
    {J : ExtendedSimplex n → ∀ x : P, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}
    (hJ : IsComplexFamily J)
    {J' : ExtendedSimplex n → ∀ w : W, TangentSpace (𝓡∂ 2) w →L[ℝ] TangentSpace (𝓡∂ 2) w}
    (h : ∀ b x v, mfderiv (𝓡∂ 2) (𝓡∂ 2) (i b) x (J b x v) =
      J' b (i b x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (i b) x v)) (b : ExtendedSimplex n) (x : P) :
    ContMDiffAt ((𝓡 n).prod (𝓡∂ 2)) ((𝓡∂ 2).prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      (fun p : ExtendedSimplex n × W => Bundle.TotalSpace.mk'
        (E := fun x : W => TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x)
        (Plane →L[ℝ] Plane) p.2 (J' p.1 p.2)) (b, i b x) :=
  (contMDiffAt_endomorphism_iff hi h b x).2 (hJ.contMDiff (b, x))

/-- Pullback of complex structures along a family of embeddings. -/
theorem IsComplexFamily.exists_pullback {i : ExtendedSimplex n → P → W} (hi : IsEmbeddingFamily i)
    {J' : ExtendedSimplex n → ∀ w : W, TangentSpace (𝓡∂ 2) w →L[ℝ] TangentSpace (𝓡∂ 2) w}
    (hJ' : IsComplexFamily J') :
    ∃ J : ExtendedSimplex n → ∀ x : P, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x,
      IsComplexFamily J ∧ ∀ b x v, mfderiv (𝓡∂ 2) (𝓡∂ 2) (i b) x (J b x v) =
        J' b (i b x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (i b) x v) := by
  let D : ∀ b x, TangentSpace (𝓡∂ 2) x ≃L[ℝ] TangentSpace (𝓡∂ 2) (i b x) := fun b x =>
    (hi.isLocalDiffeomorph_apply b x).mfderivToContinuousLinearEquiv (by simp)
  let J : ExtendedSimplex n → ∀ x : P, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x :=
    fun b x => ((D b x).symm : _ →L[ℝ] _) ∘L J' b (i b x) ∘L (D b x : _ →L[ℝ] _)
  have h : ∀ b x v, mfderiv (𝓡∂ 2) (𝓡∂ 2) (i b) x (J b x v) =
      J' b (i b x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (i b) x v) := fun b x v => (D b x).apply_symm_apply _
  refine ⟨J, ⟨fun b x v => ?_, fun p =>
    (contMDiffAt_endomorphism_iff hi h p.1 p.2).1 (hJ'.contMDiff _)⟩, h⟩
  show (D b x).symm (J' b (i b x) (D b x ((D b x).symm (J' b (i b x) (D b x v))))) = -v
  rw [ContinuousLinearEquiv.apply_symm_apply, hJ'.comp_self, map_neg,
    ContinuousLinearEquiv.symm_apply_apply]

/-- Families of complex structures on pieces of a surface that agree on the overlaps are the
restrictions of one family. -/
theorem exists_isComplexFamily {A : Type} {P : A → Type} [∀ a, TopologicalSpace (P a)]
    [∀ a, ChartedSpace (EuclideanHalfSpace 2) (P a)] [∀ a, IsManifold (𝓡∂ 2) ∞ (P a)]
    {i : ∀ a, ExtendedSimplex n → P a → W} (hi : ∀ a, IsEmbeddingFamily (i a))
    {J : ∀ a, ExtendedSimplex n → ∀ x : P a, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}
    (hJ : ∀ a, IsComplexFamily (J a)) (hs : ∀ b w, ∃ a x, i a b x = w)
    (h : ∀ b a a' x x', i a b x = i a' b x' → ∀ v v',
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) (i a b) x v : Plane) = mfderiv (𝓡∂ 2) (𝓡∂ 2) (i a' b) x' v' →
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) (i a b) x (J a b x v) : Plane) =
        mfderiv (𝓡∂ 2) (𝓡∂ 2) (i a' b) x' (J a' b x' v')) :
    ∃ J' : ExtendedSimplex n → ∀ w : W, TangentSpace (𝓡∂ 2) w →L[ℝ] TangentSpace (𝓡∂ 2) w,
      IsComplexFamily J' ∧ ∀ a b x v, mfderiv (𝓡∂ 2) (𝓡∂ 2) (i a b) x (J a b x v) =
        J' b (i a b x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (i a b) x v) := by
  choose a x hx using hs
  let D : ∀ b w, TangentSpace (𝓡∂ 2) (x b w) ≃L[ℝ] Plane := fun b w =>
    ((hi (a b w)).isLocalDiffeomorph_apply b (x b w)).mfderivToContinuousLinearEquiv (by simp)
  let J' : ExtendedSimplex n → ∀ w : W, TangentSpace (𝓡∂ 2) w →L[ℝ] TangentSpace (𝓡∂ 2) w :=
    fun b w => show Plane →L[ℝ] Plane from
      (D b w : _ →L[ℝ] Plane) ∘L J (a b w) b (x b w) ∘L ((D b w).symm : Plane →L[ℝ] _)
  have key : ∀ a b x v, mfderiv (𝓡∂ 2) (𝓡∂ 2) (i a b) x (J a b x v) =
      J' b (i a b x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (i a b) x v) := fun a' b x' v =>
    h b a' _ x' _ (hx b (i a' b x')).symm v _ ((D b (i a' b x')).apply_symm_apply _).symm
  refine ⟨J', ⟨fun b w v => ?_, fun ⟨b, w⟩ => ?_⟩, key⟩
  · show D b w (J (a b w) b (x b w) ((D b w).symm (D b w (J (a b w) b (x b w)
      ((D b w).symm v))))) = -v
    rw [ContinuousLinearEquiv.symm_apply_apply, (hJ _).comp_self, map_neg]
    exact congrArg Neg.neg ((D b w).apply_symm_apply v)
  · have h1 := contMDiffAt_endomorphism (hi (a b w)) (hJ (a b w)) (key (a b w)) b (x b w)
    rwa [hx b w] at h1

end StatementNotions.OpenModuli

end
