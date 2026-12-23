/-
Permutations of a manifold that make a crossing with a prescribed sign.
-/
import Canon.Lemmas.FurtherTheory.IntersectionNumber

/-!
# Crossings with a prescribed sign

Let `f : A → N` and `g : B → N` be maps of manifolds of complementary dimensions with injective
differentials at `a` and `b`, and let `f a` and `g b` be different points.  A permutation of `N`
that exchanges a small neighbourhood of `f a` with one of `g b` moves `f` to a map that crosses `g`
at `g b`.  Both signs occur.

## Main results

* `Manifold.exists_perm_hasMFDerivAt`: a permutation with a prescribed differential at a point.
* `Manifold.exists_perm_intersectionSign_eq`: a permutation that makes a crossing with a prescribed
  sign.
-/

open scoped Manifold Topology
open Module Set Function

namespace Manifold

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [IN.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

/-- Two different points of a manifold are exchanged by a permutation with a prescribed
differential at the first one: it exchanges two small neighbourhoods. -/
theorem exists_perm_hasMFDerivAt [T2Space N] {p q : N} (hpq : p ≠ q) (L : EN ≃L[ℝ] EN) :
    ∃ φ : Equiv.Perm N, φ p = q ∧ HasMFDerivAt IN IN φ p (L : EN →L[ℝ] EN) := by
  classical
  let cp := extChartAt IN p
  let cq := extChartAt IN q
  let u : EN → EN := fun v => cq q + L (v - cp p)
  let w : EN → EN := fun v => cp p + L.symm (v - cq q)
  have hwu : ∀ v, w (u v) = v := fun v => by simp [u, w]
  have hup : u (cp p) = cq q := by simp [u]
  have huc : Continuous u := by fun_prop
  let T : N → N := fun x => cq.symm (u (cp x))
  let S : N → N := fun y => cp.symm (w (cq y))
  have hT : T p = q := (congrArg cq.symm hup).trans (extChartAt_to_inv q)
  obtain ⟨P, Q, hP, hQ, hpP, hqQ, hPQ⟩ := t2_separation hpq
  let V : Set N := {x | x ∈ P ∧ x ∈ cp.source ∧ u (cp x) ∈ cq.target ∧ T x ∈ Q}
  -- the permutation exchanges `V` and its image
  have hST : ∀ x ∈ V, S (T x) = x := by
    rintro x ⟨-, hx, hu, -⟩
    change cp.symm (w (cq (cq.symm (u (cp x))))) = x
    rw [cq.right_inv hu, hwu, cp.left_inv hx]
  have hVT : ∀ x ∈ V, T x ∉ V := fun x hx h => hPQ.le_bot ⟨h.1, hx.2.2.2⟩
  let φ : N → N := fun x => if x ∈ V then T x else if x ∈ T '' V then S x else x
  have h₁ : ∀ x ∈ V, φ x = T x := fun x hx => if_pos hx
  have h₂ : ∀ x ∈ V, φ (T x) = x := fun x hx => by
    change ite _ _ _ = x
    rw [if_neg (hVT x hx), if_pos (mem_image_of_mem T hx), hST x hx]
  have hφ : Involutive φ := by
    intro x
    by_cases hx : x ∈ V
    · rw [h₁ x hx, h₂ x hx]
    · by_cases hx' : x ∈ T '' V
      · obtain ⟨y, hy, rfl⟩ := hx'
        rw [h₂ y hy, h₁ y hy]
      · have h : φ x = x := by
          change ite _ _ _ = x
          rw [if_neg hx, if_neg hx']
        rw [h, h]
  -- near `p` it is affine in the charts
  have hucp : ContinuousAt (fun x => u (cp x)) p :=
    huc.continuousAt.comp (continuousAt_extChartAt p)
  have hTc : ContinuousAt T p := by
    refine ContinuousAt.comp (g := cq.symm) (f := fun x => u (cp x)) ?_ hucp
    rw [hup]
    exact continuousAt_extChartAt_symm q
  have hV : V ∈ 𝓝 p := by
    filter_upwards [hP.mem_nhds hpP, extChartAt_source_mem_nhds (I := IN) p,
      hucp.eventually_mem (hup ▸ extChartAt_target_mem_nhds q),
      hTc.eventually_mem (hT ▸ hQ.mem_nhds hqQ)] with x h₁ h₂ h₃ h₄
    exact ⟨h₁, h₂, h₃, h₄⟩
  have hTd : HasMFDerivAt IN IN T p (L : EN →L[ℝ] EN) := by
    refine ⟨hTc, ?_⟩
    have h : HasFDerivAt u (L : EN →L[ℝ] EN) (cp p) := by
      simpa [u] using ((L : EN →L[ℝ] EN).hasFDerivAt.comp (cp p)
        ((hasFDerivAt_id (𝕜 := ℝ) (cp p)).sub_const (cp p))).const_add (cq q)
    refine (h.congr_of_eventuallyEq ?_).hasFDerivWithinAt
    filter_upwards [extChartAt_target_mem_nhds (I := IN) p,
      huc.continuousAt.eventually_mem (hup ▸ extChartAt_target_mem_nhds q)] with v hv hv'
    rw [writtenInExtChartAt, hT]
    change cq (cq.symm (u (cp (cp.symm v)))) = u v
    rw [cp.right_inv hv, cq.right_inv hv']
  refine ⟨hφ.toPerm φ, (h₁ p (mem_of_mem_nhds hV)).trans hT, hTd.congr_of_eventuallyEq ?_⟩
  filter_upwards [hV] with x hx using h₁ x hx

variable [FiniteDimensional ℝ EA] [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EN]
  [IsManifold IA 1 A] [IsManifold IB 1 B] [IsManifold IN 1 N]

/-- Some permutation moves a map to one that crosses another map with a prescribed sign. -/
theorem exists_perm_intersectionSign_eq [T2Space N] [Nontrivial EA] [Nontrivial EB]
    (oA : Orientation IA A) (oB : Orientation IB B) (oN : Orientation IN N)
    (hdim : finrank ℝ EA + finrank ℝ EB = finrank ℝ EN) {f : A → N} {g : B → N} {a : A} {b : B}
    (hab : f a ≠ g b) (hfd : MDifferentiableAt IA IN f a) (hf : Injective (mfderiv IA IN f a))
    (hg : Injective (mfderiv IB IN g b)) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    ∃ φ : Equiv.Perm N, φ (f a) = g b ∧ intersectionSign oA oB oN (φ ∘ f) g a b = ε := by
  let C : EA →L[ℝ] EN := mfderiv IA IN f a
  let D : EB →L[ℝ] EN := mfderiv IB IN g b
  have hC : Injective C.toLinearMap := hf
  have hD : Injective D.toLinearMap := hg
  -- every injective linear map is the differential at `a` after some permutation
  have key : ∀ K : EA →ₗ[ℝ] EN, Injective K → ∃ φ : Equiv.Perm N, φ (f a) = g b ∧
      ∀ v : EA, (show EN from mfderiv IA IN (φ ∘ f) a v) = K v := by
    intro K hK
    obtain ⟨L, hL⟩ := Submodule.exists_linearEquiv_restrict_eq
      ((LinearEquiv.ofInjective C.toLinearMap hC).symm.trans (LinearEquiv.ofInjective K hK))
    have hLC : ∀ v : EA, L (C v) = K v := fun v => by
      have h := hL (LinearEquiv.ofInjective C.toLinearMap hC v)
      rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at h
      exact h.symm
    obtain ⟨φ, hφ, hφL⟩ := exists_perm_hasMFDerivAt (IN := IN) hab L.toContinuousLinearEquiv
    refine ⟨φ, hφ, fun v => ?_⟩
    rw [(hφL.comp a hfd.hasMFDerivAt).mfderiv]
    exact hLC v
  -- a complement of the image of the other differential
  obtain ⟨W, hW⟩ := (LinearMap.range D.toLinearMap).exists_isCompl
  have hWdim : finrank ℝ EA = finrank ℝ W := by
    have h := Submodule.finrank_add_eq_of_isCompl hW
    rw [LinearMap.finrank_range_of_inj hD] at h
    omega
  let e := LinearEquiv.ofFinrankEq EA W hWdim
  let K : EA →ₗ[ℝ] EN := W.subtype ∘ₗ e.toLinearMap
  have hK : Injective K := W.subtype_injective.comp e.injective
  obtain ⟨φ, hφ, hφK⟩ := key K hK
  have hs : intersectionSign oA oB oN (φ ∘ f) g a b ≠ 0 := by
    have hsum : sumDeriv IA IB IN (φ ∘ f) g a b = K.coprod D.toLinearMap :=
      LinearMap.ext fun v => congrArg (· + D v.2) (hφK v.1)
    have hKr : LinearMap.range K = W :=
      (LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range e)).trans W.range_subtype
    have hsurj : Surjective (sumDeriv IA IB IN (φ ∘ f) g a b) := by
      rw [hsum, ← LinearMap.range_eq_top, LinearMap.range_coprod, hKr, sup_comm]
      exact hW.sup_eq_top
    have hinj : Injective (sumDeriv IA IB IN (φ ∘ f) g a b) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [finrank_prod, hdim])).2 hsurj
    exact intersectionSign_ne_zero_iff.2 ⟨hφ, hinj, hsurj⟩
  by_cases h : intersectionSign oA oB oN (φ ∘ f) g a b = ε
  · exact ⟨φ, hφ, h⟩
  have hneg : -intersectionSign oA oB oN (φ ∘ f) g a b = ε := by
    rcases intersectionSign_mem oA oB oN (φ ∘ f) g a b with h' | h' | h' <;>
      rcases hε with rfl | rfl <;> simp_all
  -- otherwise reverse one vector of a basis
  have : Nontrivial EN := hD.nontrivial
  have nA : Nonempty (Fin (finrank ℝ EA)) := ⟨⟨0, finrank_pos⟩⟩
  have nB : Nonempty (Fin (finrank ℝ EB)) := ⟨⟨0, finrank_pos⟩⟩
  have nN : Nonempty (Fin (finrank ℝ EN)) := ⟨⟨0, finrank_pos⟩⟩
  let bA := (finBasis ℝ EA).adjustToOrientation
    (show _root_.Orientation ℝ EA (Fin (finrank ℝ EA)) from oA.toFun a)
  let bB := (finBasis ℝ EB).adjustToOrientation
    (show _root_.Orientation ℝ EB (Fin (finrank ℝ EB)) from oB.toFun b)
  let bN := (finBasis ℝ EN).adjustToOrientation
    (show _root_.Orientation ℝ EN (Fin (finrank ℝ EN)) from oN.toFun (g b))
  let i : Fin (finrank ℝ EA) := ⟨0, finrank_pos⟩
  let bA' := bA.unitsSMul (update 1 i (-1))
  let R : EA ≃ₗ[ℝ] EA := bA.equiv bA' (Equiv.refl _)
  obtain ⟨φ', hφ', hφK'⟩ := key (K ∘ₗ R.toLinearMap) (hK.comp R.injective)
  have hA : bA.orientation = oA.toFun a := Basis.orientation_adjustToOrientation _ _
  have hB : bB.orientation = oB.toFun b := Basis.orientation_adjustToOrientation _ _
  have hN : bN.orientation = oN.toFun (g b) := Basis.orientation_adjustToOrientation _ _
  have hA' : bA'.orientation = (-oA).toFun a :=
    (Basis.orientation_neg_single bA i).trans (congrArg _ hA)
  have hfam : FurtherTheory.imageFamily IA IB IN hdim (φ' ∘ f) g a b bA bB =
      FurtherTheory.imageFamily IA IB IN hdim (φ ∘ f) g a b bA' bB := by
    have h : (fun i => (show EN from mfderiv IA IN (φ' ∘ f) a (bA i))) =
        fun i => (show EN from mfderiv IA IN (φ ∘ f) a (bA' i)) := by
      funext j
      refine (hφK' (bA j)).trans (Eq.trans ?_ (hφK (bA' j)).symm)
      exact congrArg K (bA.equiv_apply j bA' (Equiv.refl _))
    unfold FurtherTheory.imageFamily
    rw [h]
  refine ⟨φ', hφ', ?_⟩
  have hφ₁ : (φ ∘ f) a = g b := hφ
  have hφ₁' : (φ' ∘ f) a = g b := hφ'
  rw [FurtherTheory.intersectionSign_eq_sign_det oA oB oN hdim hφ₁' hA hB (hφ₁' ▸ hN), hfam,
    ← FurtherTheory.intersectionSign_eq_sign_det (-oA) oB oN hdim hφ₁ hA' hB (hφ₁ ▸ hN),
    intersectionSign_neg_left, hneg]

end Manifold
