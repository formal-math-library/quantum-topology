/-
Intersection numbers are unchanged by diffeomorphisms of all three manifolds.
-/
import Canon.Lemmas.LinearAlgebra.Orientation.Prod
import Canon.Lemmas.Manifold.Intersection
import Canon.Manifold.Orientation
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Transport of intersection numbers along diffeomorphisms

Let `f : A → N` and `g : B → N` be maps between manifolds.  Diffeomorphisms of `A`, `B` and `N`
with other manifolds carry these maps to maps `f'` and `g'`, which are transverse when `f` and `g`
are; when the diffeomorphisms preserve orientation, they have the same intersection number.
Differentiability of `f` and `g` plays no role.

## Main results

* `Manifold.transverse_iff_of_diffeomorph`
* `Manifold.intersectionNumber_eq_of_diffeomorph`
-/

open scoped Manifold ContDiff
open Function Module

noncomputable section

namespace Manifold

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
  {EA' : Type*} [NormedAddCommGroup EA'] [NormedSpace ℝ EA']
  {HA' : Type*} [TopologicalSpace HA'] {IA' : ModelWithCorners ℝ EA' HA'}
  {A' : Type*} [TopologicalSpace A'] [ChartedSpace HA' A']
  {EN' : Type*} [NormedAddCommGroup EN'] [NormedSpace ℝ EN']
  {HN' : Type*} [TopologicalSpace HN'] {IN' : ModelWithCorners ℝ EN' HN'}
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace HN' N']

/-- The chain rule for a diffeomorphism after an arbitrary map. -/
theorem mfderiv_diffeomorph_comp (h : N ≃ₘ⟮IN, IN'⟯ N') (f : A → N) (a : A) :
    mfderiv IA IN' (h ∘ f) a = (mfderiv IN IN' h (f a)).comp (mfderiv IA IN f a) := by
  have hd : MDifferentiable IN IN' h := h.contMDiff.mdifferentiable (by simp)
  by_cases hf : MDifferentiableAt IA IN f a
  · exact mfderiv_comp a (hd _) hf
  · have hf' : ¬MDifferentiableAt IA IN' (h ∘ f) a := fun hc => hf <| by
      have := (h.symm.contMDiff.mdifferentiable (by simp) ((h ∘ f) a)).comp a hc
      rwa [show h.symm ∘ (h ∘ f) = f from funext fun x => h.symm_apply_apply (f x)] at this
    rw [mfderiv_zero_of_not_mdifferentiableAt hf, mfderiv_zero_of_not_mdifferentiableAt hf']
    exact (ContinuousLinearMap.comp_zero _).symm

/-- The chain rule for an arbitrary map after a diffeomorphism. -/
theorem mfderiv_comp_diffeomorph (h : A' ≃ₘ⟮IA', IA⟯ A) (f : A → N) (a : A') :
    mfderiv IA' IN (f ∘ h) a = (mfderiv IA IN f (h a)).comp (mfderiv IA' IA h a) := by
  have hd : MDifferentiable IA' IA h := h.contMDiff.mdifferentiable (by simp)
  by_cases hf : MDifferentiableAt IA IN f (h a)
  · exact mfderiv_comp a hf (hd _)
  · have hf' : ¬MDifferentiableAt IA' IN (f ∘ h) a := fun hc => hf <| by
      have := MDifferentiableAt.comp (h a) (f := h.symm) (g := f ∘ h) (I := IA)
        (by rwa [h.symm_apply_apply]) (h.symm.contMDiff.mdifferentiable (by simp) (h a))
      rwa [show (f ∘ h) ∘ h.symm = f from funext fun x => congrArg f (h.apply_symm_apply x)] at this
    rw [mfderiv_zero_of_not_mdifferentiableAt hf, mfderiv_zero_of_not_mdifferentiableAt hf']
    exact (ContinuousLinearMap.zero_comp _).symm

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EB' : Type*} [NormedAddCommGroup EB'] [NormedSpace ℝ EB']
  {HB' : Type*} [TopologicalSpace HB'] {IB' : ModelWithCorners ℝ EB' HB'}
  {B' : Type*} [TopologicalSpace B'] [ChartedSpace HB' B']
  {hA : A' ≃ₘ⟮IA', IA⟯ A} {hB : B' ≃ₘ⟮IB', IB⟯ B} {hN : N' ≃ₘ⟮IN', IN⟯ N}
  {f : A → N} {g : B → N} {f' : A' → N'} {g' : B' → N'}

/-- The sum of the differentials of two maps, carried along by diffeomorphisms of the three
manifolds. -/
theorem sumDeriv_of_diffeomorph (hf : hN ∘ f' = f ∘ hA) (hg : hN ∘ g' = g ∘ hB) {a : A'} {b : B'}
    (he : f' a = g' b) :
    sumDeriv IA IB IN f g (hA a) (hB b) ∘ₗ
        LinearMap.prodMap (show EA' →ₗ[ℝ] EA from (mfderiv IA' IA hA a).toLinearMap)
          (show EB' →ₗ[ℝ] EB from (mfderiv IB' IB hB b).toLinearMap) =
      (show EN' →ₗ[ℝ] EN from (mfderiv IN' IN hN (f' a)).toLinearMap) ∘ₗ
        sumDeriv IA' IB' IN' f' g' a b := by
  have h1 : (mfderiv IN' IN hN (f' a)).comp (mfderiv IA' IN' f' a) =
      (mfderiv IA IN f (hA a)).comp (mfderiv IA' IA hA a) := by
    rw [← mfderiv_diffeomorph_comp, ← mfderiv_comp_diffeomorph, hf]
  have h2 : (mfderiv IN' IN hN (g' b)).comp (mfderiv IB' IN' g' b) =
      (mfderiv IB IN g (hB b)).comp (mfderiv IB' IB hB b) := by
    rw [← mfderiv_diffeomorph_comp, ← mfderiv_comp_diffeomorph, hg]
  rw [← he] at h2
  refine LinearMap.ext fun p => ?_
  refine Eq.trans ?_ (map_add (show EN' →ₗ[ℝ] EN from (mfderiv IN' IN hN (f' a)).toLinearMap)
    (show EN' from mfderiv IA' IN' f' a p.1) (show EN' from mfderiv IB' IN' g' b p.2)).symm
  exact congrArg₂ (fun x y : EN => x + y) (DFunLike.congr_fun h1 p.1).symm
    (DFunLike.congr_fun h2 p.2).symm

/-- The differential of a diffeomorphism is bijective. -/
theorem bijective_mfderiv_diffeomorph (h : N ≃ₘ⟮IN, IN'⟯ N') (x : N) :
    Bijective (show EN →ₗ[ℝ] EN' from (mfderiv IN IN' h x).toLinearMap) :=
  ((h.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).bijective

/-- **Transversality is unchanged by diffeomorphisms** of the three manifolds. -/
theorem transverse_iff_of_diffeomorph (hf : hN ∘ f' = f ∘ hA) (hg : hN ∘ g' = g ∘ hB) :
    Transverse IA' IB' IN' f' g' ↔ Transverse IA IB IN f g := by
  have key : ∀ a b, (f' a = g' b → Surjective (sumDeriv IA' IB' IN' f' g' a b)) ↔
      (f (hA a) = g (hB b) → Surjective (sumDeriv IA IB IN f g (hA a) (hB b))) := by
    intro a b
    have e : f' a = g' b ↔ f (hA a) = g (hB b) := by
      rw [← hN.injective.eq_iff]
      exact Eq.congr (congrFun hf a) (congrFun hg b)
    refine ⟨fun h he => ?_, fun h he => ?_⟩
    · have hs := h (e.2 he)
      have := congrArg DFunLike.coe (sumDeriv_of_diffeomorph hf hg (e.2 he))
      rw [LinearMap.coe_comp, LinearMap.coe_comp] at this
      refine Surjective.of_comp (g := LinearMap.prodMap
        (show EA' →ₗ[ℝ] EA from (mfderiv IA' IA hA a).toLinearMap)
        (show EB' →ₗ[ℝ] EB from (mfderiv IB' IB hB b).toLinearMap)) ?_
      rw [this]
      exact (bijective_mfderiv_diffeomorph hN (f' a)).surjective.comp hs
    · have hs := h (e.1 he)
      have := congrArg DFunLike.coe (sumDeriv_of_diffeomorph hf hg he)
      rw [LinearMap.coe_comp, LinearMap.coe_comp] at this
      refine (Surjective.of_comp_iff' (bijective_mfderiv_diffeomorph hN (f' a)) _).1 ?_
      rw [← this]
      exact hs.comp (Surjective.prodMap (bijective_mfderiv_diffeomorph hA a).surjective
        (bijective_mfderiv_diffeomorph hB b).surjective)
  refine ⟨fun h a b => ?_, fun h a b => (key a b).2 (h _ _)⟩
  have := (key (hA.symm a) (hB.symm b)).1 (h _ _)
  rwa [hA.apply_symm_apply, hB.apply_symm_apply] at this

variable [FiniteDimensional ℝ EA] [IsManifold IA 1 A] [FiniteDimensional ℝ EB] [IsManifold IB 1 B]
  [IsManifold IN 1 N] [FiniteDimensional ℝ EA'] [IsManifold IA' 1 A'] [FiniteDimensional ℝ EB']
  [IsManifold IB' 1 B'] [IsManifold IN' 1 N']
  {oA : Orientation IA A} {oB : Orientation IB B} {oN : Orientation IN N}
  {oA' : Orientation IA' A'} {oB' : Orientation IB' B'} {oN' : Orientation IN' N'}

/-- The sign of a pair of points is unchanged by diffeomorphisms that preserve orientation. -/
theorem intersectionSign_eq_of_diffeomorph (hf : hN ∘ f' = f ∘ hA) (hg : hN ∘ g' = g ∘ hB)
    (pA : oA'.Preserves oA hA) (pB : oB'.Preserves oB hB) (pN : oN'.Preserves oN hN)
    (a : A') (b : B') :
    intersectionSign oA' oB' oN' f' g' a b = intersectionSign oA oB oN f g (hA a) (hB b) := by
  classical
  have e : f' a = g' b ↔ f (hA a) = g (hB b) := by
    rw [← hN.injective.eq_iff]
    exact Eq.congr (congrFun hf a) (congrFun hg b)
  by_cases he : f' a = g' b
  swap
  · rw [intersectionSign_of_ne he, intersectionSign_of_ne (mt e.2 he)]
  obtain ⟨DA, hDA, eA⟩ : ∃ D : EA' ≃ₗ[ℝ] EA, _ ∧ _ := pA a
  obtain ⟨DB, hDB, eB⟩ : ∃ D : EB' ≃ₗ[ℝ] EB, _ ∧ _ := pB b
  obtain ⟨DN, hDN, eN⟩ : ∃ D : EN' ≃ₗ[ℝ] EN, _ ∧ _ := pN (f' a)
  let φ' := sumDeriv IA' IB' IN' f' g' a b
  let φ := sumDeriv IA IB IN f g (hA a) (hB b)
  have hcomp : φ ∘ₗ (DA.prodCongr DB).toLinearMap = DN.toLinearMap ∘ₗ φ' := by
    refine LinearMap.ext fun p => ?_
    refine (congrArg φ (show (DA p.1, DB p.2) = ((show EA from mfderiv IA' IA hA a p.1),
      (show EB from mfderiv IB' IB hB b p.2)) from Prod.ext (hDA p.1) (hDB p.2))).trans ?_
    exact (DFunLike.congr_fun (sumDeriv_of_diffeomorph hf hg he) p).trans (hDN (φ' p)).symm
  have hiff : Bijective φ ↔ Bijective φ' := by
    rw [← Bijective.of_comp_iff φ (DA.prodCongr DB).bijective,
      ← Bijective.of_comp_iff' DN.bijective φ']
    exact iff_of_eq (congrArg Bijective (congrArg DFunLike.coe hcomp))
  by_cases hb : Bijective φ'
  swap
  · rw [intersectionSign_of_not_bijective hb, intersectionSign_of_not_bijective (mt hiff.1 hb)]
  have hb' := hiff.2 hb
  have hL : (DA.prodCongr DB).trans (LinearEquiv.ofBijective φ hb') =
      (LinearEquiv.ofBijective φ' hb).trans DN := LinearEquiv.toLinearMap_injective hcomp
  unfold intersectionSign
  rw [dif_pos ⟨he, hb⟩, dif_pos ⟨e.1 he, hb'⟩]
  refine if_congr ?_ rfl rfl
  let a₁ : _root_.Orientation ℝ EA' (Fin (finrank ℝ EA')) := oA'.toFun a
  let b₁ : _root_.Orientation ℝ EB' (Fin (finrank ℝ EB')) := oB'.toFun b
  let n₁ : _root_.Orientation ℝ EN' (Fin (finrank ℝ EN')) := oN'.toFun (f' a)
  let n : N → _root_.Orientation ℝ EN (Fin (finrank ℝ EN)) := oN.toFun
  have eA' : oA.toFun (hA a) = _root_.Orientation.congr DA a₁ := eA.symm
  have eB' : oB.toFun (hB b) = _root_.Orientation.congr DB b₁ := eB.symm
  have eN' : n (f (hA a)) = _root_.Orientation.congr DN n₁ :=
    (congrArg n (congrFun hf a)).symm.trans eN.symm
  change _root_.Orientation.congr (LinearEquiv.ofBijective φ' hb)
      (_root_.Orientation.prod a₁ b₁) = n₁ ↔
    _root_.Orientation.congr (LinearEquiv.ofBijective φ hb')
      (_root_.Orientation.prod (oA.toFun (hA a)) (oB.toFun (hB b))) = n (f (hA a))
  rw [eN', eA', eB', ← _root_.Orientation.congr_prodCongr_prod,
    ← _root_.Orientation.congr_trans_apply, hL, _root_.Orientation.congr_trans_apply]
  exact (_root_.Orientation.congr DN).injective.eq_iff.symm

/-- **The intersection number is unchanged by diffeomorphisms** that preserve orientation. -/
theorem intersectionNumber_eq_of_diffeomorph (hf : hN ∘ f' = f ∘ hA) (hg : hN ∘ g' = g ∘ hB)
    (pA : oA'.Preserves oA hA) (pB : oB'.Preserves oB hB) (pN : oN'.Preserves oN hN) :
    intersectionNumber oA' oB' oN' f' g' = intersectionNumber oA oB oN f g :=
  finsum_eq_of_bijective (Prod.map hA hB) (hA.bijective.prodMap hB.bijective) fun p =>
    intersectionSign_eq_of_diffeomorph hf hg pA pB pN p.1 p.2

end Manifold
