/-
Flattened simplices and periods of simplices of class `C^r` on the closed standard simplex.
-/
import Canon.Lemmas.Manifold.DeRhamPeriods.ClassChains
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Flattening simplices

The map `t ↦ (tᵢ² / ∑ tⱼ²)` sends the standard simplex onto itself, commutes with faces and is
defined by a smooth formula on the hyperplane `∑ tⱼ = 1`, where it takes values in the simplex.
So a simplex which is of class `C^r` on the closed standard simplex, with derivatives one-sided
along its faces, becomes one with an extension of class `C^r` to an open set.  The straight
homotopy to the flattened simplex stays in the image of the simplex, so a relative class has the
same value on a relative cycle and on its flattening.  The flattening is a diffeomorphism of the open simplex with positive
Jacobian, so it does not change integrals of forms.

## Main definitions

* `Manifold.DeRhamPeriods.flatten k`: the map of the standard simplex.
* `Manifold.DeRhamPeriods.flattenChain X k`: the flattening of chains.
* `Manifold.DeRhamPeriods.IsClassWithinSimplex I r σ`: class `C^r` on the closed simplex.

## Main results

* `Manifold.DeRhamPeriods.evalChain_flattenChain`: relative classes do not see the flattening.
* `Manifold.DeRhamPeriods.flatten_mem_smoothMapsOfClass`: the flattened simplex is of class `C^r`.
* `Manifold.DeRhamPeriods.integral_flatten`: its integrals are those of the simplex.
-/

open Set Finsupp SingularSubdivision AlgebraicTopology MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

universe u

noncomputable section

namespace Manifold.DeRhamPeriods

open LocalCohomology

/-- The squares of the coordinates, scaled to sum one. -/
def flattenVec {k : ℕ} (t : Fin (k + 1) → ℝ) : Fin (k + 1) → ℝ := fun i =>
  t i ^ 2 / ∑ j, t j ^ 2

/-- The sum of the squares of a non-zero vector is positive. -/
theorem sum_sq_pos {k : ℕ} {t : Fin (k + 1) → ℝ} (ht : ∑ j, t j ≠ 0) : 0 < ∑ j, t j ^ 2 := by
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  exact Finset.sum_pos' (fun i _ => sq_nonneg (t i)) ⟨j, Finset.mem_univ j, by positivity⟩

/-- The flattening takes values in the simplex. -/
theorem flattenVec_mem {k : ℕ} {t : Fin (k + 1) → ℝ} (ht : ∑ j, t j ≠ 0) :
    flattenVec t ∈ stdSimplex ℝ (Fin (k + 1)) := by
  refine ⟨fun i => div_nonneg (sq_nonneg _) (sum_sq_pos ht).le, ?_⟩
  simp only [flattenVec, ← Finset.sum_div]
  exact div_self (sum_sq_pos ht).ne'

/-- The flattening is smooth off the hyperplane `∑ tⱼ = 0`. -/
theorem contDiffOn_flattenVec (k : ℕ) :
    ContDiffOn ℝ ∞ (flattenVec (k := k)) {t | ∑ j, t j ≠ 0} := by
  have h : ContDiff ℝ ∞ fun t : Fin (k + 1) → ℝ => ∑ j, t j ^ 2 :=
    ContDiff.sum fun j _ => (contDiff_apply ℝ ℝ j).pow 2
  exact contDiffOn_pi.2 fun i => ((contDiff_apply ℝ ℝ i).pow 2).contDiffOn.div h.contDiffOn
    fun t ht => (sum_sq_pos ht).ne'

/-- The flattening of the standard simplex. -/
def flatten (k : ℕ) : C(Splx k, Splx k) :=
  ⟨fun t => ⟨flattenVec t.1, flattenVec_mem (t.2.2.trans_ne one_ne_zero)⟩,
    ((contDiffOn_flattenVec k).continuousOn.comp_continuous continuous_subtype_val
      fun t => t.2.2.trans_ne one_ne_zero).subtype_mk _⟩

/-- A coordinate of a face. -/
theorem face_apply {k : ℕ} (i : Fin (k + 2)) (t : Splx k) :
    face k i t i = 0 ∧ ∀ a, face k i t (i.succAbove a) = t a := by
  classical
  refine ⟨?_, fun a => ?_⟩
  · show FunOnFinite.linearMap ℝ ℝ i.succAbove t.1 i = 0
    rw [FunOnFinite.linearMap_apply_apply]
    exact Finset.sum_eq_zero fun b hb =>
      absurd (Finset.mem_filter.1 hb).2 (Fin.succAbove_ne i b)
  · show FunOnFinite.linearMap ℝ ℝ i.succAbove t.1 (i.succAbove a) = t a
    rw [FunOnFinite.linearMap_apply_apply, Finset.sum_eq_single a]
    · rfl
    · exact fun b hb hba =>
        absurd (Fin.succAbove_right_injective (Finset.mem_filter.1 hb).2) hba
    · simp

/-- The flattening commutes with faces. -/
theorem flatten_face {k : ℕ} (i : Fin (k + 2)) :
    (flatten (k + 1)).comp (face k i) = (face k i).comp (flatten k) := by
  refine ContinuousMap.ext fun t => Subtype.ext (funext fun l => ?_)
  obtain ⟨h₁, h₂⟩ := face_apply i t
  obtain ⟨h₁', h₂'⟩ := face_apply i (flatten k t)
  show (face k i t) l ^ 2 / ∑ j, (face k i t) j ^ 2 = face k i (flatten k t) l
  rw [Fin.sum_univ_succAbove _ i, h₁]
  simp only [h₂, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨a, rfl⟩
  · rw [h₁, h₁']
    simp
  · rw [h₂, h₂']
    rfl

section Chains

variable {X : Type u} [TopologicalSpace X]

/-- The weight of the second half of a doubled simplex lies between zero and one. -/
theorem secondWeight_mem_unitInterval {k : ℕ} (x : Splx (k + 1 + k)) :
    secondWeight k x ∈ Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg fun l _ => mul_nonneg (x.2.1 l) ?_, ?_⟩
  · cases (finSumFinEquiv (m := k + 1) (n := k + 1)).symm l <;> simp
  · calc secondWeight k x ≤ ∑ l, x l := Finset.sum_le_sum fun l _ => by
          refine mul_le_of_le_one_right (x.2.1 l) ?_
          cases (finSumFinEquiv (m := k + 1) (n := k + 1)).symm l <;> simp
      _ = 1 := x.2.2

/-- The straight homotopy from the identity to the flattening, on the doubled simplex. -/
def flattenPrism (k : ℕ) : C(Splx (k + 1 + k), Splx k) :=
  ⟨fun x => ⟨(1 - secondWeight k x) • (collapse k x).1 +
      secondWeight k x • (flatten k (collapse k x)).1,
    convex_stdSimplex ℝ _ (collapse k x).2 (flatten k (collapse k x)).2
      (sub_nonneg.2 (secondWeight_mem_unitInterval x).2) (secondWeight_mem_unitInterval x).1
      (sub_add_cancel _ _)⟩, by
    have hw : Continuous fun x : Splx (k + 1 + k) => secondWeight k x :=
      continuous_finsetSum _ fun l _ =>
        ((continuous_apply l).comp continuous_subtype_val).mul continuous_const
    exact (((continuous_const.sub hw).smul
      (continuous_subtype_val.comp (collapse k).continuous)).add
        (hw.smul (continuous_subtype_val.comp
          ((flatten k).continuous.comp (collapse k).continuous)))).subtype_mk _⟩

/-- The homotopy is natural in faces. -/
theorem flattenPrism_doubledFace {k : ℕ} (i : Fin (k + 2)) :
    (flattenPrism (k + 1)).comp (doubledFace k i) = (face k i).comp (flattenPrism k) := by
  refine ContinuousMap.ext fun x => Subtype.ext (funext fun l => ?_)
  show (1 - secondWeight (k + 1) (doubledFace k i x)) * collapse (k + 1) (doubledFace k i x) l +
    secondWeight (k + 1) (doubledFace k i x) *
      flatten (k + 1) (collapse (k + 1) (doubledFace k i x)) l = face k i (flattenPrism k x) l
  rw [secondWeight_doubledFace, collapse_doubledFace,
    show flatten (k + 1) (face k i (collapse k x)) = face k i (flatten k (collapse k x)) from
      DFunLike.congr_fun (flatten_face i) _]
  obtain ⟨h₁, h₂⟩ := face_apply i (collapse k x)
  obtain ⟨h₁', h₂'⟩ := face_apply i (flatten k (collapse k x))
  obtain ⟨h₁'', h₂''⟩ := face_apply i (flattenPrism k x)
  rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨a, rfl⟩
  · rw [h₁, h₁', h₁'', mul_zero, mul_zero, add_zero]
  · rw [h₂, h₂', h₂'']
    rfl

/-- The homotopy starts at the identity. -/
theorem flattenPrism_inl (k : ℕ) :
    (flattenPrism k).comp (SingularSubdivision.affine (doubledVertex k ∘ Sum.inl)) =
      ContinuousMap.id _ := by
  refine ContinuousMap.ext fun t => Subtype.ext ?_
  show (1 - secondWeight k _) • (collapse k _).1 + secondWeight k _ • (flatten k _).1 = t.1
  rw [collapse_affine, secondWeight_affine]
  simp only [Function.comp_apply, secondWeight_doubledVertex, Sum.elim_inl, mul_zero,
    Finset.sum_const_zero, sub_zero, one_smul, zero_smul, add_zero]
  exact congrArg Subtype.val (affine_vertices t)

/-- The homotopy ends at the flattening. -/
theorem flattenPrism_inr (k : ℕ) :
    (flattenPrism k).comp (SingularSubdivision.affine (doubledVertex k ∘ Sum.inr)) = flatten k := by
  refine ContinuousMap.ext fun t => Subtype.ext ?_
  show (1 - secondWeight k _) • (collapse k _).1 + secondWeight k _ • (flatten k _).1 = _
  have ht : ∑ i, t i = 1 := t.2.2
  rw [collapse_affine, secondWeight_affine]
  simp only [Function.comp_apply, secondWeight_doubledVertex, Sum.elim_inr, mul_one, ht, sub_self,
    zero_smul, one_smul, zero_add]
  exact congrArg (fun s => (flatten k s).1) (affine_vertices t)

variable (X) in
/-- The chain of flattened simplices. -/
def flattenChain (k : ℕ) : SChain X k →ₗ[ℤ] SChain X k :=
  lmapDomain ℤ ℤ fun σ => σ.comp (flatten k)

/-- A flattened simplex. -/
theorem flattenChain_single {k : ℕ} (σ : C(Splx k, X)) (a : ℤ) :
    flattenChain X k (single σ a) = single (σ.comp (flatten k)) a := by
  simp [flattenChain, lmapDomain_apply, mapDomain_single]

/-- The flattening is a chain map. -/
theorem sbdry_flattenChain {k : ℕ} (c : SChain X (k + 1)) :
    sbdry X k (flattenChain X (k + 1) c) = flattenChain X k (sbdry X k c) := by
  suffices h : sbdry X k ∘ₗ flattenChain X (k + 1) = flattenChain X k ∘ₗ sbdry X k from
    LinearMap.congr_fun h c
  refine schain_hom_ext fun σ => ?_
  simp only [LinearMap.comp_apply, flattenChain_single, sbdry_single, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => congrArg (_ • ·) ?_
  rw [ContinuousMap.comp_assoc, flatten_face, ← ContinuousMap.comp_assoc]

/-- The flattening keeps the chains carried by a set. -/
theorem flattenChain_mem_chainsIn {S : Set X} {k : ℕ} {c : SChain X k} (hc : c ∈ chainsIn S k) :
    flattenChain X k c ∈ chainsIn S k := by
  classical
  intro τ hτ
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 (mapDomain_support hτ)
  exact (SingularSubdivision.range_comp_subset (hc hσ) _)

/-- The flattening keeps relative cycles. -/
theorem IsRelCycle.flattenChain {R : Set X} {k : ℕ} {z : SChain X k} (hz : IsRelCycle R k z) :
    IsRelCycle R k (flattenChain X k z) := by
  cases k with
  | zero => exact trivial
  | succ k =>
    show sbdry X k (DeRhamPeriods.flattenChain X (k + 1) z) ∈ chainsIn R k
    rw [sbdry_flattenChain]
    exact flattenChain_mem_chainsIn hz

variable (X) in
/-- The prism of the straight homotopy to the flattening. -/
def flattenHomotopy (k : ℕ) : SChain X k →ₗ[ℤ] SChain X (k + 1) :=
  prismChain (fun n (σ : C(Splx n, X)) => σ.comp (flattenPrism n)) k

/-- The prism keeps the chains carried by a set. -/
theorem flattenHomotopy_mem_chainsIn {S : Set X} {k : ℕ} {c : SChain X k}
    (hc : c ∈ chainsIn S k) : flattenHomotopy X k c ∈ chainsIn S (k + 1) := by
  classical
  rw [flattenHomotopy, prismChain, linearCombination_apply]
  refine Submodule.sum_mem _ fun σ hσ => Submodule.smul_mem _ _ ?_
  intro τ hτ
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support hτ)
  exact SingularSubdivision.range_comp_subset
    (SingularSubdivision.range_comp_subset (hc hσ) _) _

/-- **A chain is homotopic to its flattening**, within its simplices. -/
theorem sbdry_flattenHomotopy {k : ℕ} (c : SChain X (k + 1)) :
    sbdry X (k + 1) (flattenHomotopy X (k + 1) c) + flattenHomotopy X k (sbdry X k c) =
      flattenChain X (k + 1) c - c := by
  have hm : moveChain (fun n (σ : C(Splx n, X)) => σ.comp (flattenPrism n)) (k + 1) =
      flattenChain X (k + 1) := by
    refine schain_hom_ext fun σ => ?_
    simp only [moveChain, linearCombination_single, one_smul, flattenChain_single]
    rw [ContinuousMap.comp_assoc, flattenPrism_inr]
  rw [← hm]
  refine sbdry_prismChain k fun σ _ => ⟨?_, fun i => ?_⟩
  · rw [ContinuousMap.comp_assoc, flattenPrism_inl, ContinuousMap.comp_id]
  · rw [ContinuousMap.comp_assoc, flattenPrism_doubledFace, ← ContinuousMap.comp_assoc]

/-- The flattening fixes chains of points. -/
theorem flattenChain_zero (c : SChain X 0) : flattenChain X 0 c = c := by
  suffices h : flattenChain X 0 = LinearMap.id from LinearMap.congr_fun h c
  refine schain_hom_ext fun σ => ?_
  rw [flattenChain_single, LinearMap.id_apply]
  exact congrArg (fun τ => single τ (1 : ℤ))
    (ContinuousMap.ext fun t => congrArg σ (Subsingleton.elim _ _))

/-- **A relative class has the same value on a relative cycle and on its flattening.** -/
theorem evalChain_flattenChain {𝕜 A : Type*} [CommRing 𝕜] [AddCommGroup A] [Module 𝕜 A] {R : Set X}
    {k : ℕ} {z : SChain X k} (hz : IsRelCycle R k z)
    (h₁ : ((chainEquiv (TopCat.of X) k).symm z : singularChain X k) ∈ relativeCycles X R k)
    (h₂ : ((chainEquiv (TopCat.of X) k).symm (flattenChain X k z) : singularChain X k) ∈
      relativeCycles X R k)
    (ξ : relativeCohomology 𝕜 X A R k) :
    relativeCohomology.evalChain 𝕜 A ((chainEquiv (TopCat.of X) k).symm (flattenChain X k z))
        h₂ ξ =
      relativeCohomology.evalChain 𝕜 A ((chainEquiv (TopCat.of X) k).symm z) h₁ ξ := by
  cases k with
  | zero => simp only [flattenChain_zero]
  | succ k =>
    obtain ⟨⟨φ, hφ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
    obtain ⟨hφc, hφd⟩ := mem_relativeCocycles_iff.1 hφ
    refine (relativeCohomology.evalChain_mk _ _ ⟨φ, hφ⟩).trans
      (Eq.trans ?_ (relativeCohomology.evalChain_mk _ _ ⟨φ, hφ⟩).symm)
    set w := (chainEquiv (TopCat.of X) (k + 2)).symm (flattenHomotopy X (k + 1) z)
    have hB : (chainEquiv (TopCat.of X) (k + 1)).symm
        (sbdry X (k + 1) (flattenHomotopy X (k + 1) z)) =
        (singularChainBoundary X (k + 2) w : singularChain X (k + 1)) := by
      refine (chainEquiv (TopCat.of X) (k + 1)).injective ?_
      rw [chainEquiv_singularChainBoundary, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply]
    have hzero : Finsupp.linearCombination ℤ φ (singularChainBoundary X (k + 2) w) = 0 := by
      have e₁ := linearCombination_singularCoboundaryTo (R := 𝕜) (A := A) (n := k + 2) (η := φ) w
      rw [show singularCoboundaryTo 𝕜 X A (k + 2) φ = singularCoboundary 𝕜 X A (k + 1) φ from rfl,
        hφd] at e₁
      exact e₁.symm.trans (by simp)
    rw [← sub_add_cancel (flattenChain X (k + 1) z) z, ← sbdry_flattenHomotopy, map_add, map_add,
      map_add, map_add, hB]
    erw [hzero, linearCombination_eq_zero_of_mem_relativeCochains hφc
      (mem_singularChainsIn_iff_chainsIn.2
        (by simpa using flattenHomotopy_mem_chainsIn (S := R) hz))]
    rw [zero_add, zero_add]

end Chains

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ}

variable {r : WithTop ℕ∞}

variable (I r) in
/-- The simplex is of class `C^r` on the closed standard simplex, with derivatives within it. -/
def IsClassWithinSimplex (σ : C(Splx k, M)) : Prop :=
  ∃ g : (Fin (k + 1) → ℝ) → M,
    ContMDiffOn 𝓘(ℝ, Fin (k + 1) → ℝ) I r g (stdSimplex ℝ (Fin (k + 1))) ∧ ∀ t : Splx k, g t = σ t

/-- **The flattening of a simplex of class `C^r` on the closed simplex is of class `C^r`.** -/
theorem flatten_mem_smoothMapsOfClass (hr : r ≤ ∞) {σ : C(Splx k, M)}
    (hσ : IsClassWithinSimplex I r σ) : σ.comp (flatten k) ∈ smoothMapsOfClass I M r k := by
  obtain ⟨g, hg, hgσ⟩ := hσ
  refine ⟨{t | ∑ j, t j ≠ 0}, g ∘ flattenVec,
    isOpen_ne.preimage (continuous_finsetSum _ fun j _ => continuous_apply j),
    fun t ht => ht.2.trans_ne one_ne_zero, ?_, fun t => hgσ (flatten k t)⟩
  exact hg.comp ((contDiffOn_flattenVec k).of_le hr).contMDiffOn fun t ht => flattenVec_mem ht

/-- The chains of simplices of class `C^r` on the closed simplex flatten to chains of class
`C^r`. -/
theorem flattenChain_mem_supported (hr : r ≤ ∞) {c : SChain M k}
    (hc : ∀ σ ∈ c.support, IsClassWithinSimplex I r σ) :
    flattenChain M k c ∈ supported ℤ ℤ (smoothMapsOfClass I M r k) := by
  classical
  intro τ hτ
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 (mapDomain_support hτ)
  exact flatten_mem_smoothMapsOfClass hr (hc σ hσ)

/-- The flattening in affine coordinates. -/
def flattenCoord (k : ℕ) (x : Fin k → ℝ) : Fin k → ℝ :=
  Fin.tail (flattenVec (Fin.cons (1 - ∑ j, x j) x))

/-- The affine coordinates of the flattening have the sum of the tail. -/
theorem sum_cons_one_sub (x : Fin k → ℝ) :
    ∑ j, (Fin.cons (1 - ∑ j, x j) x : Fin (k + 1) → ℝ) j = 1 := by
  simp [Fin.sum_univ_succ]

/-- The flattening in affine coordinates is the flattening. -/
theorem cons_flattenCoord (x : Fin k → ℝ) :
    (Fin.cons (1 - ∑ j, flattenCoord k x j) (flattenCoord k x) : Fin (k + 1) → ℝ) =
      flattenVec (Fin.cons (1 - ∑ j, x j) x) := by
  have h := (flattenVec_mem ((sum_cons_one_sub x).trans_ne one_ne_zero)).2
  rw [Fin.sum_univ_succ] at h
  funext i
  induction i using Fin.cases with
  | zero => rw [Fin.cons_zero]; exact (eq_sub_of_add_eq h).symm
  | succ j => rw [Fin.cons_succ]; rfl

/-- The flattening in affine coordinates takes values in the affine simplex. -/
theorem flattenCoord_mem (x : Fin k → ℝ) : flattenCoord k x ∈ affineSimplex k := by
  obtain ⟨h₀, h₁⟩ := flattenVec_mem ((sum_cons_one_sub x).trans_ne one_ne_zero)
  refine ⟨fun j => h₀ j.succ, ?_⟩
  have := congrFun (cons_flattenCoord x) 0
  rw [Fin.cons_zero] at this
  linarith [h₀ 0]

/-- The flattening in affine coordinates is smooth. -/
theorem contDiff_flattenCoord (k : ℕ) : ContDiff ℝ ∞ (flattenCoord k) := by
  refine contDiff_pi.2 fun j => contDiff_iff_contDiffAt.2 fun x => ?_
  refine ContDiffAt.comp (g := fun t : Fin (k + 1) → ℝ => flattenVec t j.succ) x ?_
    (AffineSimplex.contDiff_cons k).contDiffAt
  refine (contDiffOn_pi.1 (contDiffOn_flattenVec k) j.succ).contDiffAt ?_
  exact (isOpen_ne.preimage (continuous_finsetSum _ fun l _ => continuous_apply l)).mem_nhds
    ((sum_cons_one_sub x).trans_ne one_ne_zero)

/-- The open affine simplex. -/
def openAffineSimplex (k : ℕ) : Set (Fin k → ℝ) :=
  {x | ∀ i : Fin (k + 1), 0 < (Fin.cons (1 - ∑ j, x j) x : Fin (k + 1) → ℝ) i}

/-- The open affine simplex is open. -/
theorem isOpen_openAffineSimplex (k : ℕ) : IsOpen (openAffineSimplex k) := by
  rw [openAffineSimplex, ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
    ((continuous_apply i).comp (AffineSimplex.contDiff_cons k).continuous)

/-- The open affine simplex is convex. -/
theorem convex_openAffineSimplex (k : ℕ) : Convex ℝ (openAffineSimplex k) := by
  intro x hx y hy a b ha hb hab i
  have h : (Fin.cons (1 - ∑ j, (a • x + b • y) j) (a • x + b • y) : Fin (k + 1) → ℝ) i =
      a * (Fin.cons (1 - ∑ j, x j) x : Fin (k + 1) → ℝ) i +
        b * (Fin.cons (1 - ∑ j, y j) y : Fin (k + 1) → ℝ) i := by
    induction i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      linear_combination (1 : ℝ) * hab.symm
    | succ j => simp
  rw [h]
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_add] at hab
    simp [hab, hy i]
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx i)) (mul_nonneg hb (hy i).le)

/-- The open affine simplex lies in the affine simplex. -/
theorem openAffineSimplex_subset (k : ℕ) : openAffineSimplex k ⊆ affineSimplex k := fun x hx =>
  ⟨fun j => by simpa using (hx j.succ).le, by simpa using (hx 0).le⟩

/-- The barycentre lies in the open affine simplex. -/
theorem barycentre_mem (k : ℕ) : (fun _ => 1 / (k + 1 : ℝ)) ∈ openAffineSimplex k := by
  intro i
  induction i using Fin.cases with
  | zero =>
    simp only [Fin.cons_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_one_div, sub_pos, div_lt_one (by positivity)]
    linarith
  | succ j =>
    rw [Fin.cons_succ]
    positivity

/-- The open affine simplex is almost all of the affine simplex. -/
theorem openAffineSimplex_ae_eq (k : ℕ) :
    (affineSimplex k : Set (Fin k → ℝ)) =ᵐ[volume] openAffineSimplex k := by
  have hsub : affineSimplex k \ openAffineSimplex k ⊆ frontier (openAffineSimplex k) := by
    rintro x ⟨hx, hxO⟩
    rw [(isOpen_openAffineSimplex k).frontier_eq]
    refine ⟨?_, hxO⟩
    set b : Fin k → ℝ := fun _ => 1 / (k + 1 : ℝ)
    have hlim : Filter.Tendsto (fun t : ℝ => (1 - t) • x + t • b) (𝓝[>] 0) (𝓝 x) := by
      have h : Continuous fun t : ℝ => (1 - t) • x + t • b := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht i
    have hi := barycentre_mem k i
    induction i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum] at hi ⊢
      nlinarith [hx.2, mul_pos ht.1 hi, mul_nonneg (sub_nonneg.2 ht.2.le) (sub_nonneg.2 hx.2)]
    | succ j =>
      simp only [Fin.cons_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      nlinarith [mul_pos ht.1 hi, mul_nonneg (sub_nonneg.2 ht.2.le) (hx.1 j)]
  refine ae_eq_set.2 ⟨measure_mono_null hsub
    (Convex.addHaar_frontier volume (convex_openAffineSimplex k)), ?_⟩
  rw [sdiff_eq_empty.2 (openAffineSimplex_subset k), measure_empty]

/-- The square roots of the coordinates, scaled to sum one: the inverse of the flattening on the
open simplex. -/
def unflattenCoord (k : ℕ) (y : Fin k → ℝ) : Fin k → ℝ := fun j =>
  √(y j) / ∑ i, √((Fin.cons (1 - ∑ l, y l) y : Fin (k + 1) → ℝ) i)

/-- The barycentric coordinates of the inverse of the flattening. -/
theorem cons_unflattenCoord {y : Fin k → ℝ} (hy : y ∈ openAffineSimplex k) (i : Fin (k + 1)) :
    (Fin.cons (1 - ∑ j, unflattenCoord k y j) (unflattenCoord k y) : Fin (k + 1) → ℝ) i =
      √((Fin.cons (1 - ∑ l, y l) y : Fin (k + 1) → ℝ) i) /
        ∑ m, √((Fin.cons (1 - ∑ l, y l) y : Fin (k + 1) → ℝ) m) := by
  induction i using Fin.cases with
  | zero =>
    have hd : 0 < ∑ m, √((Fin.cons (1 - ∑ l, y l) y : Fin (k + 1) → ℝ) m) :=
      Finset.sum_pos (fun m _ => Real.sqrt_pos.2 (hy m)) Finset.univ_nonempty
    rw [Fin.cons_zero, Fin.cons_zero, eq_div_iff hd.ne', sub_mul, one_mul]
    simp only [unflattenCoord, ← Finset.sum_div, div_mul_cancel₀ _ hd.ne']
    rw [Fin.sum_univ_succ]
    simp
  | succ j =>
    rw [Fin.cons_succ, Fin.cons_succ]
    rfl

/-- The flattening maps the open simplex into itself, and its inverse undoes it. -/
theorem flattenCoord_openAffineSimplex {x : Fin k → ℝ} (hx : x ∈ openAffineSimplex k) :
    flattenCoord k x ∈ openAffineSimplex k ∧ unflattenCoord k (flattenCoord k x) = x := by
  set t : Fin (k + 1) → ℝ := Fin.cons (1 - ∑ j, x j) x with ht
  have hS : 0 < ∑ j, t j ^ 2 := sum_sq_pos ((sum_cons_one_sub x).trans_ne one_ne_zero)
  refine ⟨fun i => ?_, funext fun j => ?_⟩
  · rw [cons_flattenCoord]
    exact div_pos (pow_pos (hx i) 2) hS
  · have hs : ∀ i, √(flattenVec t i) = t i / √(∑ j, t j ^ 2) := fun i => by
      rw [flattenVec, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (hx i).le]
    show √(flattenVec t j.succ) / ∑ i, √((Fin.cons _ (flattenCoord k x) : Fin (k + 1) → ℝ) i) = x j
    simp only [cons_flattenCoord, ← ht, hs, ← Finset.sum_div]
    rw [show ∑ i, t i = 1 from sum_cons_one_sub x,
      div_div_div_cancel_right₀ (Real.sqrt_pos.2 hS).ne', div_one]
    exact Fin.cons_succ _ _ j

/-- The inverse maps the open simplex into itself, and the flattening undoes it. -/
theorem unflattenCoord_openAffineSimplex {y : Fin k → ℝ} (hy : y ∈ openAffineSimplex k) :
    unflattenCoord k y ∈ openAffineSimplex k ∧ flattenCoord k (unflattenCoord k y) = y := by
  set t : Fin (k + 1) → ℝ := Fin.cons (1 - ∑ j, y j) y with ht
  have hd : 0 < ∑ m, √(t m) :=
    Finset.sum_pos (fun m _ => Real.sqrt_pos.2 (hy m)) Finset.univ_nonempty
  refine ⟨fun i => ?_, funext fun j => ?_⟩
  · rw [cons_unflattenCoord hy]
    exact div_pos (Real.sqrt_pos.2 (hy i)) hd
  · have hp : ∀ i, (√(t i) / ∑ m, √(t m)) ^ 2 = t i / (∑ m, √(t m)) ^ 2 := fun i => by
      rw [div_pow, Real.sq_sqrt (hy i).le]
    show _ ^ 2 / ∑ i, (Fin.cons _ (unflattenCoord k y) : Fin (k + 1) → ℝ) i ^ 2 = y j
    simp only [cons_unflattenCoord hy, ← ht, hp, ← Finset.sum_div]
    rw [show ∑ i, t i = 1 from sum_cons_one_sub y,
      div_div_div_cancel_right₀ (by positivity), div_one]
    exact Fin.cons_succ _ _ j

/-- The Jacobian of the flattening is positive on the open simplex. -/
theorem det_fderiv_flattenCoord_pos {x : Fin k → ℝ} (hx : x ∈ openAffineSimplex k) :
    0 < (fderiv ℝ (flattenCoord k) x).det := by
  have hne : ∀ z ∈ openAffineSimplex k, (fderiv ℝ (flattenCoord k) z).det ≠ 0 := by
    intro z hz
    obtain ⟨hw, -⟩ := flattenCoord_openAffineSimplex hz
    have hρ : DifferentiableAt ℝ (unflattenCoord k) (flattenCoord k z) := by
      refine differentiableAt_pi.2 fun j => ?_
      have hc : ∀ i, DifferentiableAt ℝ
          (fun y : Fin k → ℝ => √((Fin.cons (1 - ∑ l, y l) y : Fin (k + 1) → ℝ) i))
          (flattenCoord k z) := fun i =>
        ((contDiff_pi.1 (AffineSimplex.contDiff_cons k) i).differentiable (by simp) _).sqrt
          (hw i).ne'
      simp only [unflattenCoord, div_eq_mul_inv]
      refine DifferentiableAt.fun_mul ?_ ((DifferentiableAt.fun_sum fun i _ => hc i).inv
        (Finset.sum_pos (fun i _ => Real.sqrt_pos.2 (hw i)) Finset.univ_nonempty).ne')
      simpa using hc j.succ
    have he : (fun y => unflattenCoord k (flattenCoord k y)) =ᶠ[𝓝 z] id := by
      filter_upwards [(isOpen_openAffineSimplex k).mem_nhds hz] with y hy
      exact (flattenCoord_openAffineSimplex hy).2
    have h := ((hρ.hasFDerivAt.comp z
      ((contDiff_flattenCoord k).differentiable (by simp) z).hasFDerivAt).congr_of_eventuallyEq
        he.symm).unique (hasFDerivAt_id z)
    have hdet := congrArg (fun L : (Fin k → ℝ) →L[ℝ] Fin k → ℝ => L.det) h
    intro h0
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp] at hdet
    rw [ContinuousLinearMap.det] at h0
    simp [h0, ContinuousLinearMap.det] at hdet
  have hcont : ContinuousOn (fun z => (fderiv ℝ (flattenCoord k) z).det) (openAffineSimplex k) :=
    ((ContinuousLinearMap.continuous_det).comp
      ((contDiff_flattenCoord k).continuous_fderiv (by simp))).continuousOn
  have hb : 0 < (fderiv ℝ (flattenCoord k) fun _ => 1 / (k + 1 : ℝ)).det := by
    set c : ℝ := 1 / (k + 1)
    have hc : 0 < c := by positivity
    have hz : (Fin.cons (1 - ∑ _j : Fin k, c) (fun _ => c) : Fin (k + 1) → ℝ) = fun _ => c := by
      funext i
      induction i using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, c]
        field_simp
        ring
      | succ j => rfl
    have hd : HasFDerivAt (flattenCoord k) ((2 : ℝ) • ContinuousLinearMap.id ℝ (Fin k → ℝ))
        fun _ => c := by
      set π : Fin k → (Fin k → ℝ) →L[ℝ] ℝ := fun l => ContinuousLinearMap.proj l
      set L : Fin (k + 1) → (Fin k → ℝ) →L[ℝ] ℝ := Fin.cons (-∑ l, π l) π
      have hL : ∀ i, HasFDerivAt
          (fun y : Fin k → ℝ => (Fin.cons (1 - ∑ l, y l) y : Fin (k + 1) → ℝ) i) (L i)
          fun _ => c := by
        intro i
        induction i using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero, L]
          exact (HasFDerivAt.fun_sum fun l _ => (π l).hasFDerivAt).const_sub 1
        | succ j => exact (π j).hasFDerivAt
      have hL0 : ∑ i, L i = 0 := by simp [L, Fin.sum_univ_succ]
      refine hasFDerivAt_pi'' fun j => ?_
      have hS := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (hL i).pow 2
      have h1 := ((hL j.succ).pow 2).fun_mul ((hasFDerivAt_inv
        (x := ∑ i, (Fin.cons (1 - ∑ _l : Fin k, c) (fun _ => c) : Fin (k + 1) → ℝ) i ^ 2) (by
          rw [hz]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          positivity)).comp (fun _ => c) hS)
      refine (h1.congr_fderiv ?_).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => ?_)
      · have hS0 : ∑ i, (2 • (fun _ : Fin (k + 1) => c) i ^ (2 - 1)) • L i = 0 := by
          rw [← Finset.smul_sum, hL0, smul_zero]
        beta_reduce
        rw [hz, hS0, ContinuousLinearMap.comp_zero, smul_zero, zero_add]
        simp only [Function.comp_apply]
        rw [hz]
        ext v
        simp [L, π, c]
        field_simp
      · simp [flattenCoord, flattenVec, Fin.tail, div_eq_mul_inv]
    rw [hd.fderiv, ContinuousLinearMap.det]
    simp
  by_contra hneg
  obtain ⟨z, hz, h0⟩ := (convex_openAffineSimplex k).isPreconnected.intermediate_value hx
    (barycentre_mem k) hcont ⟨not_lt.1 hneg, hb.le⟩
  exact hne z hz h0

/-- **The integral over a flattened simplex is the integral over the simplex**, read by any map
which agrees with it on the affine simplex. -/
theorem integral_flatten (hr : r ≠ 0) {σ : C(Splx k, M)} (hσ : IsClassWithinSimplex I r σ)
    {f : (Fin k → ℝ) → M}
    (hf : ∀ x (hx : x ∈ affineSimplex k), f x = σ (affineSimplex.toStdSimplex ⟨x, hx⟩))
    (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    formIntegral I η (single (σ.comp (flatten k)) 1) =
      ∫ x in affineSimplex k, η (f x) fun j =>
        mfderivWithin 𝓘(ℝ, Fin k → ℝ) I f (affineSimplex k) x (Pi.single j (1 : ℝ)) := by
  obtain ⟨g, hg, hgσ⟩ := hσ
  have hfg : ∀ x ∈ affineSimplex k,
      f x = (g ∘ fun x => (Fin.cons (1 - ∑ j, x j) x : Fin (k + 1) → ℝ)) x := fun x hx =>
    (hf x hx).trans (hgσ (affineSimplex.toStdSimplex ⟨x, hx⟩)).symm
  have hfd : ∀ x ∈ affineSimplex k,
      MDifferentiableWithinAt 𝓘(ℝ, Fin k → ℝ) I f (affineSimplex k) x := fun x hx =>
    (((hg.mdifferentiableOn hr).comp ((AffineSimplex.contDiff_cons k).contMDiff.mdifferentiable
      (by simp)).mdifferentiableOn fun y hy => (affineSimplex.toStdSimplex ⟨y, hy⟩).2) x hx).congr
        hfg (hfg x hx)
  rw [formIntegral_single η 1 (f := f ∘ flattenCoord k) fun x hx => by
    rw [Function.comp_apply, hf _ (flattenCoord_mem x)]
    exact congrArg σ (Subtype.ext (cons_flattenCoord x)), one_smul]
  set G : (Fin k → ℝ) → ℝ := fun y => η (f y) fun j =>
    mfderivWithin 𝓘(ℝ, Fin k → ℝ) I f (affineSimplex k) y (Pi.single j (1 : ℝ))
  have hint : ∀ x ∈ affineSimplex k, (η ((f ∘ flattenCoord k) x) fun j =>
      mfderivWithin 𝓘(ℝ, Fin k → ℝ) I (f ∘ flattenCoord k) (affineSimplex k) x
        (Pi.single j (1 : ℝ))) = (fderiv ℝ (flattenCoord k) x).det * G (flattenCoord k x) := by
    intro x hx
    set D : (Fin k → ℝ) →L[ℝ] E :=
      mfderivWithin 𝓘(ℝ, Fin k → ℝ) I f (affineSimplex k) (flattenCoord k x)
    have hφ : MDifferentiableAt 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin k → ℝ) (flattenCoord k) x :=
      ((contDiff_flattenCoord k).differentiable (by simp) x).mdifferentiableAt
    have h1 : mfderivWithin 𝓘(ℝ, Fin k → ℝ) I (f ∘ flattenCoord k) (affineSimplex k) x =
        D.comp (fderiv ℝ (flattenCoord k) x) := by
      refine (mfderivWithin_comp x (hfd _ (flattenCoord_mem x)) hφ.mdifferentiableWithinAt
        (fun y _ => flattenCoord_mem y) (AffineSimplex.uniqueMDiffWithinAt hx)).trans ?_
      exact congrArg D.comp ((mfderivWithin_eq_mfderiv (AffineSimplex.uniqueMDiffWithinAt hx)
        hφ).trans mfderiv_eq_fderiv)
    have h2 : (fun j => mfderivWithin 𝓘(ℝ, Fin k → ℝ) I (f ∘ flattenCoord k) (affineSimplex k) x
        (Pi.single j (1 : ℝ)) : Fin k → E) =
        fun j => D (fderiv ℝ (flattenCoord k) x (Pi.single j (1 : ℝ))) :=
      funext fun j => congrArg (fun L : (Fin k → ℝ) →L[ℝ] E => L (Pi.single j (1 : ℝ))) h1
    refine (congrArg (show E [⋀^Fin k]→L[ℝ] ℝ from η (f (flattenCoord k x))) h2).trans ?_
    set α : (Fin k → ℝ) [⋀^Fin k]→ₗ[ℝ] ℝ :=
      (show E [⋀^Fin k]→L[ℝ] ℝ from η (f (flattenCoord k x))).toAlternatingMap.compLinearMap
        D.toLinearMap
    show α (fun j => fderiv ℝ (flattenCoord k) x (Pi.single j 1)) =
      _ * α fun j => Pi.single j 1
    have he : ∀ v, α v = α (Pi.basisFun ℝ (Fin k)) * (Pi.basisFun ℝ (Fin k)).det v := fun v => by
      conv_lhs => rw [AlternatingMap.eq_smul_basis_det (Pi.basisFun ℝ (Fin k)) α]
      rfl
    have hb : (fun j => Pi.single j (1 : ℝ) : Fin k → Fin k → ℝ) = Pi.basisFun ℝ (Fin k) :=
      funext fun j => (Pi.basisFun_apply ℝ (Fin k) j).symm
    rw [hb, he, show (fun j => fderiv ℝ (flattenCoord k) x (Pi.single j 1)) =
      ⇑(fderiv ℝ (flattenCoord k) x : (Fin k → ℝ) →ₗ[ℝ] Fin k → ℝ) ∘ Pi.basisFun ℝ (Fin k) from
      funext fun j => by simp, Module.Basis.det_comp, Module.Basis.det_self, mul_one,
      ContinuousLinearMap.det]
    ring
  have himage : flattenCoord k '' openAffineSimplex k = openAffineSimplex k :=
    Subset.antisymm (image_subset_iff.2 fun x hx => (flattenCoord_openAffineSimplex hx).1)
      fun y hy => ⟨_, (unflattenCoord_openAffineSimplex hy).1,
        (unflattenCoord_openAffineSimplex hy).2⟩
  have hinj : InjOn (flattenCoord k) (openAffineSimplex k) := fun x hx y hy h => by
    rw [← (flattenCoord_openAffineSimplex hx).2, h, (flattenCoord_openAffineSimplex hy).2]
  have hchange := integral_image_eq_integral_abs_det_fderiv_smul volume
    (isOpen_openAffineSimplex k).measurableSet
    (fun x _ =>
      ((contDiff_flattenCoord k).differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt)
    hinj G
  rw [himage] at hchange
  calc _ = ∫ x in openAffineSimplex k, (fderiv ℝ (flattenCoord k) x).det * G (flattenCoord k x) :=
        (setIntegral_congr_fun (AffineSimplex.isClosed k).measurableSet hint).trans
          (setIntegral_congr_set (openAffineSimplex_ae_eq k))
    _ = ∫ x in openAffineSimplex k, G x :=
        Eq.trans (setIntegral_congr_fun (isOpen_openAffineSimplex k).measurableSet fun x hx => by
          rw [abs_of_pos (det_fderiv_flattenCoord_pos hx), smul_eq_mul]) hchange.symm
    _ = ∫ x in affineSimplex k, G x := (setIntegral_congr_set (openAffineSimplex_ae_eq k)).symm

end Manifold.DeRhamPeriods
