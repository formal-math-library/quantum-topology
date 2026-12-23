/-
Signs of meetings computed in coordinates, and pairs of meetings of opposite signs.
-/
import Canon.Lemmas.Manifold.Intersection
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.LinearAlgebra.Orientation.Congr

/-!
# Signs of meetings in coordinates

If two maps read near a pair of points, through orientation-preserving coordinates on the sources
and on the target, as `F` and `G`, the sign of the pair is the sign of the corresponding pair of
`F` and `G`.  In vector spaces, two pairs at which the determinants of the sums of the
differentials, read through one identification of the spaces, have opposite signs have signs
adding up to zero.

With the models of the finger move and of the Whitney move this gives the pairs that these moves
add or remove the signs `1` and `-1`.

## Main results

* `TopologicalFour.intersectionSign_eq_of_coordinates`: the sign is read in coordinates.
* `TopologicalFour.intersectionSign_add_eq_zero_of_det`: pairs of opposite signs.
-/

open Module Filter Manifold
open scoped Manifold Topology

noncomputable section

namespace TopologicalFour

section Coordinates

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN 1 N]
  {EA' : Type*} [NormedAddCommGroup EA'] [NormedSpace ℝ EA'] [FiniteDimensional ℝ EA']
  {HA' : Type*} [TopologicalSpace HA'] {IA' : ModelWithCorners ℝ EA' HA'}
  {A' : Type*} [TopologicalSpace A'] [ChartedSpace HA' A'] [IsManifold IA' 1 A']
  {EB' : Type*} [NormedAddCommGroup EB'] [NormedSpace ℝ EB'] [FiniteDimensional ℝ EB']
  {HB' : Type*} [TopologicalSpace HB'] {IB' : ModelWithCorners ℝ EB' HB'}
  {B' : Type*} [TopologicalSpace B'] [ChartedSpace HB' B'] [IsManifold IB' 1 B']
  {EN' : Type*} [NormedAddCommGroup EN'] [NormedSpace ℝ EN'] [FiniteDimensional ℝ EN']
  {HN' : Type*} [TopologicalSpace HN'] {IN' : ModelWithCorners ℝ EN' HN'}
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace HN' N'] [IsManifold IN' 1 N']
  {oA : Manifold.Orientation IA A} {oB : Manifold.Orientation IB B}
  {oN : Manifold.Orientation IN N} {oA' : Manifold.Orientation IA' A'}
  {oB' : Manifold.Orientation IB' B'} {oN' : Manifold.Orientation IN' N'}

omit [FiniteDimensional ℝ EN] [FiniteDimensional ℝ EN'] in
/-- **The sign of a meeting is read in coordinates.**  If `φ ∘ α = q ∘ F` and `g ∘ β = q ∘ G`
near the meeting `F p = G p'`, where `α`, `β` and `q` preserve orientation there, the pair
`(α p, β p')` has for `φ` and `g` the sign of the pair `(p, p')` for `F` and `G`. -/
theorem intersectionSign_eq_of_coordinates {φ : A → N} {g : B → N} {α : A' → A} {β : B' → B}
    {q : N' → N} {F : A' → N'} {G : B' → N'} {p : A'} {p' : B'}
    (hφ : φ ∘ α =ᶠ[𝓝 p] q ∘ F) (hg : g ∘ β =ᶠ[𝓝 p'] q ∘ G) (hFG : F p = G p')
    (hα : oA'.PreservesAt oA α p) (hβ : oB'.PreservesAt oB β p')
    (hq : oN'.PreservesAt oN q (F p)) (hαd : MDifferentiableAt IA' IA α p)
    (hβd : MDifferentiableAt IB' IB β p') (hqd : MDifferentiableAt IN' IN q (F p))
    (hφd : MDifferentiableAt IA IN φ (α p)) (hgd : MDifferentiableAt IB IN g (β p'))
    (hFd : MDifferentiableAt IA' IN' F p) (hGd : MDifferentiableAt IB' IN' G p') :
    intersectionSign oA oB oN φ g (α p) (β p') = intersectionSign oA' oB' oN' F G p p' := by
  classical
  obtain ⟨a, ha, hao⟩ := hα
  obtain ⟨b, hb, hbo⟩ := hβ
  obtain ⟨c, hc, hco⟩ := hq
  let a₀ : EA' ≃ₗ[ℝ] EA := a
  let b₀ : EB' ≃ₗ[ℝ] EB := b
  let c₀ : EN' ≃ₗ[ℝ] EN := c
  have e1 : φ (α p) = q (F p) := hφ.self_of_nhds
  have e2 : g (β p') = q (G p') := hg.self_of_nhds
  have key : ∀ u v, sumDeriv IA IB IN φ g (α p) (β p') (a₀.prodCongr b₀ (u, v)) =
      c₀ (sumDeriv IA' IB' IN' F G p p' (u, v)) := fun u v => by
    have h1 : mfderiv IA' IN (φ ∘ α) p = mfderiv IA' IN (q ∘ F) p := hφ.mfderiv_eq
    rw [mfderiv_comp p hφd hαd, mfderiv_comp p hqd hFd] at h1
    have h2 : mfderiv IB' IN (g ∘ β) p' = mfderiv IB' IN (q ∘ G) p' := hg.mfderiv_eq
    rw [mfderiv_comp p' hgd hβd, mfderiv_comp p' (hFG ▸ hqd) hGd] at h2
    have hu : mfderiv IA IN φ (α p) (a₀ u) = (c₀ (mfderiv IA' IN' F p u) : EN) :=
      (congrArg (mfderiv IA IN φ (α p)) (ha u)).trans
        ((congrArg (fun T : EA' →L[ℝ] EN => T u) h1).trans (hc _).symm)
    have hv : mfderiv IB IN g (β p') (b₀ v) = (c₀ (mfderiv IB' IN' G p' v) : EN) :=
      (congrArg (mfderiv IB IN g (β p')) (hb v)).trans
        ((congrArg (fun T : EB' →L[ℝ] EN => T v) h2).trans (by rw [← hFG]; exact (hc _).symm))
    rw [LinearEquiv.prodCongr_apply, sumDeriv_apply, sumDeriv_apply, map_add]
    exact congrArg₂ (fun x y : EN => x + y) hu hv
  set S := sumDeriv IA IB IN φ g (α p) (β p')
  set S' := sumDeriv IA' IB' IN' F G p p'
  have hcomp : (S : EA × EB → EN) ∘ a₀.prodCongr b₀ = c₀ ∘ S' :=
    funext fun w => key w.1 w.2
  have hiff : Function.Bijective S ↔ Function.Bijective S' := by
    rw [← (a₀.prodCongr b₀).bijective.of_comp_iff (S : EA × EB → EN), hcomp,
      Function.Bijective.of_comp_iff' c₀.bijective]
  have hmeet : φ (α p) = g (β p') := by rw [e1, e2, hFG]
  by_cases hS : Function.Bijective S'
  · unfold intersectionSign
    rw [dif_pos ⟨hmeet, hiff.2 hS⟩, dif_pos ⟨hFG, hS⟩]
    let dA : _root_.Orientation ℝ EA' (Fin (finrank ℝ EA')) := oA'.toFun p
    let dB : _root_.Orientation ℝ EB' (Fin (finrank ℝ EB')) := oB'.toFun p'
    let dN : _root_.Orientation ℝ EN' (Fin (finrank ℝ EN')) := oN'.toFun (F p)
    change (if _root_.Orientation.congr (LinearEquiv.ofBijective _ (hiff.2 hS))
        (_root_.Orientation.prod (show _root_.Orientation ℝ EA (Fin (finrank ℝ EA)) from
            oA.toFun (α p))
          (show _root_.Orientation ℝ EB (Fin (finrank ℝ EB)) from oB.toFun (β p'))) =
        (show _root_.Orientation ℝ EN (Fin (finrank ℝ EN)) from oN.toFun (φ (α p)))
          then (1 : ℤ) else -1) =
      if _root_.Orientation.congr (LinearEquiv.ofBijective _ hS)
        (_root_.Orientation.prod dA dB) = dN then (1 : ℤ) else -1
    have hA : (show _root_.Orientation ℝ EA (Fin (finrank ℝ EA)) from oA.toFun (α p)) =
        _root_.Orientation.congr a₀ dA := hao.symm
    have hB : (show _root_.Orientation ℝ EB (Fin (finrank ℝ EB)) from oB.toFun (β p')) =
        _root_.Orientation.congr b₀ dB := hbo.symm
    have hN : (show _root_.Orientation ℝ EN (Fin (finrank ℝ EN)) from oN.toFun (φ (α p))) =
        _root_.Orientation.congr c₀ dN := by
      rw [e1]
      exact hco.symm
    have heq : (a₀.prodCongr b₀).trans (LinearEquiv.ofBijective _ (hiff.2 hS)) =
        (LinearEquiv.ofBijective _ hS).trans c₀ := LinearEquiv.ext fun w => key w.1 w.2
    rw [hA, hB, hN, ← _root_.Orientation.congr_prodCongr_prod,
      ← _root_.Orientation.congr_trans_apply, heq, _root_.Orientation.congr_trans_apply]
    exact if_congr (_root_.Orientation.congr c₀).injective.eq_iff rfl rfl
  · rw [intersectionSign_of_not_bijective hS,
      intersectionSign_of_not_bijective fun h => hS (hiff.1 h)]

end Coordinates

section VectorSpaces

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]

/-- **Pairs of opposite signs.**  If at two meetings the determinants of the sums of the
differentials, read through one identification `e`, have opposite signs, the two signs are
nonzero and add up to zero. -/
theorem intersectionSign_add_eq_zero_of_det (o₁ : _root_.Orientation ℝ EA (Fin (finrank ℝ EA)))
    (o₂ : _root_.Orientation ℝ EB (Fin (finrank ℝ EB)))
    (o₃ : _root_.Orientation ℝ EN (Fin (finrank ℝ EN))) {F : EA → EN} {G : EB → EN}
    {p r : EA} {p' r' : EB} (hp : F p = G p') (hr : F r = G r')
    (hFp : DifferentiableAt ℝ F p) (hFr : DifferentiableAt ℝ F r)
    (hGp : DifferentiableAt ℝ G p') (hGr : DifferentiableAt ℝ G r') (e : EN ≃ₗ[ℝ] EA × EB)
    (h : LinearMap.det (((fderiv ℝ F p).coprod (fderiv ℝ G p')).toLinearMap ∘ₗ e.toLinearMap) *
      LinearMap.det (((fderiv ℝ F r).coprod (fderiv ℝ G r')).toLinearMap ∘ₗ e.toLinearMap) < 0) :
    intersectionSign (Manifold.Orientation.ofModel 𝓘(ℝ, EA) o₁)
          (Manifold.Orientation.ofModel 𝓘(ℝ, EB) o₂)
          (Manifold.Orientation.ofModel 𝓘(ℝ, EN) o₃) F G p p' ≠ 0 ∧
      intersectionSign (Manifold.Orientation.ofModel 𝓘(ℝ, EA) o₁)
          (Manifold.Orientation.ofModel 𝓘(ℝ, EB) o₂)
          (Manifold.Orientation.ofModel 𝓘(ℝ, EN) o₃) F G p p' +
        intersectionSign (Manifold.Orientation.ofModel 𝓘(ℝ, EA) o₁)
          (Manifold.Orientation.ofModel 𝓘(ℝ, EB) o₂)
          (Manifold.Orientation.ofModel 𝓘(ℝ, EN) o₃) F G r r' = 0 := by
  classical
  set S := sumDeriv 𝓘(ℝ, EA) 𝓘(ℝ, EB) 𝓘(ℝ, EN) F G p p' with hS
  set T := sumDeriv 𝓘(ℝ, EA) 𝓘(ℝ, EB) 𝓘(ℝ, EN) F G r r' with hT
  have eS : S = ((fderiv ℝ F p).coprod (fderiv ℝ G p')).toLinearMap :=
    (sumDeriv_model hFp.hasFDerivAt hGp.hasFDerivAt).trans (by ext <;> simp)
  have eT : T = ((fderiv ℝ F r).coprod (fderiv ℝ G r')).toLinearMap :=
    (sumDeriv_model hFr.hasFDerivAt hGr.hasFDerivAt).trans (by ext <;> simp)
  rw [← eS, ← eT] at h
  have hbij : ∀ L : EA × EB →ₗ[ℝ] EN, LinearMap.det (L ∘ₗ e.toLinearMap) ≠ 0 →
      Function.Bijective L := fun L hL =>
    (e.bijective.of_comp_iff L).1 ((Module.End.isUnit_iff _).1
      ((LinearMap.isUnit_iff_isUnit_det _).2 (Ne.isUnit hL)))
  have hS' : Function.Bijective S := hbij S fun h0 => by rw [h0, zero_mul] at h; exact h.false
  have hT' : Function.Bijective T := hbij T fun h0 => by rw [h0, mul_zero] at h; exact h.false
  refine ⟨intersectionSign_ne_zero_iff.2 ⟨hp, hS'⟩, ?_⟩
  let sS : (EA × EB) ≃ₗ[ℝ] EN := LinearEquiv.ofBijective S hS'
  let sT : (EA × EB) ≃ₗ[ℝ] EN := LinearEquiv.ofBijective T hT'
  let k : EN ≃ₗ[ℝ] EN := sS.symm.trans sT
  have hk : LinearMap.det (k : EN →ₗ[ℝ] EN) < 0 := by
    have hfac : T ∘ₗ e.toLinearMap = k.toLinearMap ∘ₗ (S ∘ₗ e.toLinearMap) :=
      LinearMap.ext fun w => congrArg sT (sS.symm_apply_apply (e w)).symm
    rw [hfac, LinearMap.det_comp, ← mul_left_comm] at h
    exact neg_of_mul_neg_left h (mul_self_nonneg _)
  have hflip : _root_.Orientation.congr sT (_root_.Orientation.prod o₁ o₂) =
      -_root_.Orientation.congr sS (_root_.Orientation.prod o₁ o₂) := by
    have he : sT = sS.trans k := LinearEquiv.ext fun w => congrArg sT (sS.symm_apply_apply w).symm
    rw [he, _root_.Orientation.congr_trans_apply]
    generalize _root_.Orientation.congr sS (_root_.Orientation.prod o₁ o₂) = o
    change _root_.Orientation.reindex ℝ EN (finCongr k.finrank_eq) (_root_.Orientation.map _ k o) = -o
    rw [show finCongr k.finrank_eq = Equiv.refl _ from finCongr_refl _,
      _root_.Orientation.reindex_refl]
    exact (_root_.Orientation.map_eq_neg_iff_det_neg o k (Fintype.card_fin _)).2 hk
  unfold intersectionSign
  rw [dif_pos ⟨hp, hS'⟩, dif_pos ⟨hr, hT'⟩]
  change (if _root_.Orientation.congr sS (_root_.Orientation.prod o₁ o₂) = o₃ then (1 : ℤ) else -1) +
    (if _root_.Orientation.congr sT (_root_.Orientation.prod o₁ o₂) = o₃ then (1 : ℤ) else -1) = 0
  rw [hflip, ite_orientation_neg_left, add_neg_cancel]

end VectorSpaces

end TopologicalFour
