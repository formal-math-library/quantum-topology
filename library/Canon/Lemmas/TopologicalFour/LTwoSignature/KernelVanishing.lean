/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalFour.LTwoSignature.Folner
import Canon.Lemmas.TopologicalFour.LTwoSignature.Strebel
import Canon.Lemmas.TopologicalFour.LTwoSignature.GroupTrace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Mul

/-!
# Kernels on `ℓ²` of matrices over the group algebra

For a group with Følner sets, a matrix over `ℂ[Γ]` which kills no nonzero finitely supported
vector kills no nonzero square-summable one (Lück, *L²-invariants*, 6.37). The same holds on the
vectors supported in some of the summands, which covers rectangular matrices.

The dimension `t` of the kernel is estimated on a Følner set `F`: `t * #F` is at most the
dimension of the restrictions to `F` of the kernel, and these are determined by their images,
which live near the boundary of `F`.

## Main results

* `TopologicalFour.LTwo.eq_zero_of_regularOperator_eq_zero`.
* `TopologicalFour.LTwo.eq_zero_of_augmentation`: with Strebel's lemma, injectivity of the
  augmented matrix suffices.
-/

namespace TopologicalFour.LTwo

open GroupVonNeumann Finset
open scoped InnerProductSpace

variable {Γ : Type*} [Group Γ] {n : ℕ}

/-- The coordinates of the image of a vector under the operator of a matrix. -/
theorem regularOperator_apply (A : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ Γ))
    (v : GroupL2 (Γ × Fin n)) (k : Γ) (j : Fin n) :
    regularOperator A v (k, j) = ∑ i, (A i j).coeff.sum fun h c => c * v (k * h⁻¹, i) := by
  have hshift : ∀ (h : Γ) (i l : Fin n),
      shift h i l v (k, j) = if l = j then v (k * h⁻¹, i) else 0 := by
    intro h i l
    change restrictProj {p : Γ × Fin n | p.2 = i} v (k * h⁻¹, (Equiv.swap i l).symm j) = _
    rw [Equiv.symm_swap]
    split_ifs with hl
    · subst hl
      rw [Equiv.swap_apply_right]
      exact restrictProj_apply_of_mem v rfl
    · refine restrictProj_apply_of_notMem v fun hmem => hl ?_
      exact (Equiv.swap i l).injective (by rw [Equiv.swap_apply_right]; exact hmem.symm)
  simp only [regularOperator, _root_.sum_apply, lp.coeFn_sum, Finset.sum_apply, Finsupp.sum,
    smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hshift, mul_ite, mul_zero]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single j (fun l _ hl => by simp [hl]) (by simp)]
  simp

omit [Group Γ] in
open Classical in
/-- The sum of the squared norms of the projections of the basis vectors of a finite set `D` to
`V` is at most the dimension of the cut of `V` to `D`. -/
theorem sum_norm_sq_le_finrank (V : Submodule ℂ (GroupL2 (Γ × Fin n)))
    [V.HasOrthogonalProjection] (D : Finset (Γ × Fin n))
    [FiniteDimensional ℂ (V.map (restrictProj (D : Set (Γ × Fin n))).toLinearMap)] :
    ∑ p ∈ D, ‖V.starProjection (delta p)‖ ^ 2 ≤
      Module.finrank ℂ (V.map (restrictProj (D : Set (Γ × Fin n))).toLinearMap) := by
  set K := V.map (restrictProj (D : Set (Γ × Fin n))).toLinearMap
  let b := stdOrthonormalBasis ℂ K
  have hle : ∀ p ∈ D, ‖V.starProjection (delta p)‖ ^ 2 ≤ ‖K.starProjection (delta p)‖ ^ 2 := by
    intro p hp
    set u := V.starProjection (delta p)
    set w := restrictProj (D : Set (Γ × Fin n)) u
    have hw : w ∈ K := Submodule.mem_map_of_mem (V.starProjection_apply_mem _)
    have hwu : ‖w‖ ≤ ‖u‖ := (norm_restrictLin_le _ u).trans_eq (one_mul _)
    have h : ‖u‖ ^ 2 = ‖⟪K.starProjection (delta p), w⟫_ℂ‖ := by
      rw [K.inner_starProjection_left_eq_right, K.starProjection_eq_self_iff.2 hw,
        inner_delta_left, restrictProj_apply_of_mem u (mem_coe.2 hp), ← inner_delta_left p u]
      have hu : ⟪delta p, u⟫_ℂ = ⟪u, u⟫_ℂ := by
        rw [V.inner_starProjection_left_eq_right,
          V.starProjection_eq_self_iff.2 (V.starProjection_apply_mem _)]
      rw [hu, inner_self_eq_norm_sq_to_K]
      simp
    nlinarith [(h.trans_le (norm_inner_le_norm _ _)).trans
      (mul_le_mul_of_nonneg_left hwu (norm_nonneg _)), norm_nonneg u,
      norm_nonneg (K.starProjection (delta p))]
  calc ∑ p ∈ D, ‖V.starProjection (delta p)‖ ^ 2
      ≤ ∑ p ∈ D, ∑ i, ‖⟪(delta p : GroupL2 (Γ × Fin n)), (b i : GroupL2 (Γ × Fin n))⟫_ℂ‖ ^ 2 := by
        refine sum_le_sum fun p hp => (hle p hp).trans_eq ?_
        rw [Submodule.starProjection_apply, Submodule.norm_coe,
          ← b.sum_sq_norm_inner_right]
        exact sum_congr rfl fun i _ => by
          rw [Submodule.coe_inner, ← Submodule.starProjection_apply,
            ← K.inner_starProjection_left_eq_right, K.starProjection_eq_self_iff.2 (b i).2,
            norm_inner_symm]
    _ ≤ Module.finrank ℂ K := by
        rw [sum_comm]
        refine (sum_le_sum fun i _ => orthonormal_delta.sum_inner_products_le _).trans_eq ?_
        simp [Submodule.norm_coe, b.orthonormal.1]

open Classical in
/-- The boundary of `F` for the supports `S`: the points `g * h` with `g` in `F` and `h` in `S`
that another element of `S` reaches from outside `F`. -/
theorem eq_zero_or_mem_boundary (A : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ Γ)) {S F : Finset Γ}
    (hS : ∀ i j, (A i j).coeff.support ⊆ S) {u : GroupL2 (Γ × Fin n)}
    (hu : regularOperator A u = 0) (k : Γ) (j : Fin n) :
    regularOperator A (restrictProj {p : Γ × Fin n | p.1 ∈ F} u) (k, j) = 0 ∨
      k ∈ (S ×ˢ S).biUnion fun hh =>
        (F.filter fun g => g * hh.1 * hh.2⁻¹ ∉ F).image fun g => g * hh.1 := by
  refine or_iff_not_imp_right.2 fun hk => ?_
  rw [regularOperator_apply]
  by_cases hin : ∃ h ∈ S, k * h⁻¹ ∈ F
  · obtain ⟨h, hhS, hhF⟩ := hin
    have := regularOperator_apply A u k j
    rw [hu, lp.coeFn_zero, Pi.zero_apply] at this
    refine (this.trans (sum_congr rfl fun i _ => Finsupp.sum_congr fun h' hh' => ?_)).symm
    rw [restrictProj_apply_of_mem u]
    change k * h'⁻¹ ∈ F
    by_contra hn
    refine hk (mem_biUnion.2 ⟨(h, h'), mem_product.2 ⟨hhS, hS i j hh'⟩, mem_image.2
      ⟨k * h⁻¹, mem_filter.2 ⟨hhF, ?_⟩, by simp⟩⟩)
    simpa using hn
  · push Not at hin
    refine sum_eq_zero fun i _ => Finset.sum_eq_zero fun h hh => ?_
    simp only [restrictProj_apply_of_notMem u
      (S := {p : Γ × Fin n | p.1 ∈ F}) (i := (k * h⁻¹, i)) (hin h (hS i j hh)), mul_zero]

/-- A vector of the summands of `I` with finite support which the matrix kills is zero, if it
kills no row of group algebra elements there. -/
theorem eq_zero_of_finite_support (A : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ Γ)) (I : Set (Fin n))
    (hA : ∀ x : Fin n → MonoidAlgebra ℂ Γ, (∀ i ∉ I, x i = 0) → Matrix.vecMul x A = 0 → x = 0)
    {F : Finset Γ} {w : GroupL2 (Γ × Fin n)} (hwF : ∀ g i, g ∉ F → w (g, i) = 0)
    (hwI : ∀ g i, i ∉ I → w (g, i) = 0) (hAw : regularOperator A w = 0) : w = 0 := by
  classical
  let x : Fin n → MonoidAlgebra ℂ Γ := fun i => ∑ g ∈ F, MonoidAlgebra.single g (w (g, i))
  have hx : ∀ i g, (x i).coeff g = w (g, i) := fun i g => by
    simp only [x, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, sum_ite_eq']
    split_ifs with hg
    · rfl
    · exact (hwF g i hg).symm
  have hx0 : x = 0 := by
    refine hA x (fun i hi => MonoidAlgebra.coeff_injective (Finsupp.ext fun g => ?_)) ?_
    · rw [hx, hwI g i hi]
      rfl
    · refine funext fun j => MonoidAlgebra.coeff_injective (Finsupp.ext fun k => ?_)
      have := regularOperator_apply A w k j
      rw [hAw, lp.coeFn_zero, Pi.zero_apply] at this
      simp only [Matrix.vecMul, dotProduct, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
        MonoidAlgebra.coeff_mul_apply_right, hx, Pi.zero_apply, MonoidAlgebra.coeff_zero,
        Finsupp.coe_zero]
      refine Eq.trans ?_ this.symm
      exact sum_congr rfl fun i _ => sum_congr rfl fun h _ => mul_comm _ _
  ext ⟨g, i⟩
  rw [← hx, hx0]
  rfl

open Classical in
/-- A Følner set, inverted, has a small boundary. -/
theorem exists_card_boundary_le (hΓ : HasFolnerSets Γ) (S : Finset Γ) (N : ℕ) :
    ∃ F : Finset Γ, F.Nonempty ∧ N * ((S ×ˢ S).biUnion fun hh =>
      (F.filter fun g => g * hh.1 * hh.2⁻¹ ∉ F).image fun g => g * hh.1).card ≤
        (S ×ˢ S).card * F.card := by
  obtain ⟨F', hF', hbad⟩ := hΓ ((S ×ˢ S).image fun hh => hh.2 * hh.1⁻¹) N
  refine ⟨F'.image fun g => g⁻¹, hF'.image _, ?_⟩
  refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
  rw [mul_sum, card_image_of_injective _ inv_injective]
  refine (sum_le_sum fun hh hhS => ?_).trans_eq (by rw [sum_const, smul_eq_mul])
  refine (Nat.mul_le_mul_left _ card_image_le).trans ?_
  refine le_of_eq_of_le ?_ (hbad _ (mem_image.2 ⟨hh, hhS, rfl⟩))
  rw [filter_image, card_image_of_injective _ inv_injective]
  congr 2
  refine filter_congr fun g _ => ?_
  simp [mem_image, inv_eq_iff_eq_inv, mul_assoc]

/-- The projections of the translates of a basis vector to an invariant subspace are equally
long. -/
theorem norm_starProjection_delta (V : Submodule ℂ (GroupL2 (Γ × Fin n)))
    [V.HasOrthogonalProjection] (hinv : ∀ g, ∀ w ∈ V, translate g w ∈ V) (g : Γ) (i : Fin n) :
    ‖V.starProjection (delta (g, i))‖ = ‖V.starProjection (delta ((1 : Γ), i))‖ := by
  have hmap : V.map ((translate (n := n) g).toLinearEquiv :
      GroupL2 (Γ × Fin n) →ₗ[ℂ] GroupL2 (Γ × Fin n)) = V := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun w hw => hinv g w hw) fun w hw => ?_
    refine ⟨translate g⁻¹ w, hinv _ w hw, ?_⟩
    ext ⟨k, j⟩
    exact (translate_apply g k j _).trans ((translate_apply g⁻¹ _ j w).trans (by simp))
  have hdelta : (translate g).symm (delta (g, i)) = delta ((1 : Γ), i) := by
    rw [LinearIsometryEquiv.symm_apply_eq]
    ext ⟨k, j⟩
    rw [translate_apply]
    by_cases h : (k, j) = (g, i)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rw [inv_mul_cancel, delta_apply_self, delta_apply_self]
    · rw [delta_apply_ne h, delta_apply_ne]
      exact fun h' => h (by
        obtain ⟨h1, rfl⟩ := Prod.mk.inj h'
        rw [inv_mul_eq_one.1 h1])
  have h := V.starProjection_map_apply (translate g) (delta (g, i))
  simp only [hmap, hdelta] at h
  rw [h, LinearIsometryEquiv.norm_map]

open Classical in
/-- **Vanishing of kernels.** Over a group with Følner sets, a matrix over `ℂ[Γ]` which kills no
nonzero finitely supported vector in the summands of `I` kills no nonzero square-summable one
there. -/
theorem eq_zero_of_regularOperator_eq_zero (hΓ : HasFolnerSets Γ)
    (A : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ Γ)) (I : Set (Fin n))
    (hA : ∀ x : Fin n → MonoidAlgebra ℂ Γ, (∀ i ∉ I, x i = 0) → Matrix.vecMul x A = 0 → x = 0)
    {v : GroupL2 (Γ × Fin n)} (hv : ∀ p : Γ × Fin n, p.2 ∉ I → v p = 0)
    (hAv : regularOperator A v = 0) : v = 0 := by
  set P : GroupL2 (Γ × Fin n) →L[ℂ] GroupL2 (Γ × Fin n) :=
    restrictProj {p : Γ × Fin n | p.2 ∉ I} with hP
  set V : Submodule ℂ (GroupL2 (Γ × Fin n)) :=
    LinearMap.ker P.toLinearMap ⊓ LinearMap.ker (regularOperator A).toLinearMap with hV
  have : CompleteSpace V :=
    (P.isClosed_ker.inter (regularOperator A).isClosed_ker).completeSpace_coe
  have hmem : ∀ w, w ∈ V ↔ (∀ p : Γ × Fin n, p.2 ∉ I → w p = 0) ∧ regularOperator A w = 0 := by
    intro w
    refine Iff.and ⟨fun h p hp => ?_, fun h => ?_⟩ Iff.rfl
    · rw [← restrictProj_apply_of_mem w (S := {p : Γ × Fin n | p.2 ∉ I}) hp]
      exact congrArg (fun z : GroupL2 (Γ × Fin n) => z p) (show P w = 0 from h)
    · change P w = 0
      ext p
      rw [hP, restrictProj_apply, lp.coeFn_zero, Pi.zero_apply]
      exact Set.indicator_apply_eq_zero.2 (h p)
  have hinv : ∀ g, ∀ w ∈ V, translate g w ∈ V := by
    intro g w hw
    rw [hmem] at hw ⊢
    exact ⟨fun p hp => (translate_apply g p.1 p.2 w).trans (hw.1 _ hp),
      by rw [regularOperator_translate, hw.2, map_zero]⟩
  set t := ∑ i, ‖V.starProjection (delta ((1 : Γ), i))‖ ^ 2
  suffices ht : t = 0 by
    ext ⟨g, i⟩
    have h0 : V.starProjection (delta (g, i)) = 0 := norm_eq_zero.1 <|
      (norm_starProjection_delta V hinv g i).trans <|
      pow_eq_zero_iff two_ne_zero |>.1
        ((sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 ht i (mem_univ i))
    rw [← inner_delta_left (g, i), ← V.starProjection_eq_self_iff.2 ((hmem v).2 ⟨hv, hAv⟩),
      ← V.inner_starProjection_left_eq_right, h0, inner_zero_left]
    rfl
  let S : Finset Γ := univ.biUnion fun ij : Fin n × Fin n => (A ij.1 ij.2).coeff.support
  suffices hb : ∀ N : ℕ, (N : ℝ) * t ≤ n * ((S ×ˢ S).card : ℝ) by
    by_contra hne
    have hpos : 0 < t := lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hne)
    obtain ⟨N, hN⟩ := exists_nat_gt ((n : ℝ) * ((S ×ˢ S).card : ℝ) / t)
    exact ((div_lt_iff₀ hpos).1 hN).not_ge (hb N)
  intro N
  obtain ⟨F, hF, hE⟩ := exists_card_boundary_le hΓ S N
  set E : Finset Γ := (S ×ˢ S).biUnion fun hh =>
    (F.filter fun g => g * hh.1 * hh.2⁻¹ ∉ F).image fun g => g * hh.1
  let D := F ×ˢ (univ : Finset (Fin n))
  have hD : (D : Set (Γ × Fin n)) = {p | p.1 ∈ F} := by ext p; simp [D]
  set K := V.map (restrictProj (D : Set (Γ × Fin n))).toLinearMap
  let Φ : K →ₗ[ℂ] (E × Fin n → ℂ) :=
    LinearMap.pi fun q => ((innerSL ℂ (delta ((q.1 : Γ), q.2))).toLinearMap).comp
      ((regularOperator A).toLinearMap.comp K.subtype)
  have hΦ : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).2 fun ⟨w, hw⟩ h0 => Subtype.ext ?_
    obtain ⟨u, hu, huw⟩ := Submodule.mem_map.1 hw
    obtain ⟨huI, huA⟩ := (hmem u).1 hu
    have hwu : w = restrictProj {p : Γ × Fin n | p.1 ∈ F} u := by rw [← huw, hD]; rfl
    change w = 0
    refine eq_zero_of_finite_support A I hA (F := F) (fun g i hg => ?_) (fun g i hi => ?_) ?_
    · rw [hwu]
      exact restrictProj_apply_of_notMem u hg
    · rw [hwu, restrictProj_apply]
      exact Set.indicator_apply_eq_zero.2 fun _ => huI (g, i) hi
    · ext ⟨k, j⟩
      rcases eq_zero_or_mem_boundary A (S := S) (F := F)
        (fun i j => subset_biUnion_of_mem (fun ij : Fin n × Fin n => (A ij.1 ij.2).coeff.support)
          (mem_univ (i, j))) huA k j with h | h
      · rw [hwu]; exact h
      · have h' : innerSL ℂ (delta (k, j)) (regularOperator A w) = 0 :=
          congrFun h0 (⟨k, h⟩, j)
        rw [innerSL_apply_apply, inner_delta_left] at h'
        exact h'
  have : FiniteDimensional ℂ K := Module.Finite.of_injective Φ hΦ
  have hrank : Module.finrank ℂ K ≤ E.card * n := by
    simpa using LinearMap.finrank_le_finrank_of_injective hΦ
  have hsum : (F.card : ℝ) * t ≤ (E.card : ℝ) * n := by
    refine le_of_eq_of_le ?_ ((sum_norm_sq_le_finrank V D).trans (by exact_mod_cast hrank))
    simp only [D, sum_product, norm_starProjection_delta V hinv, sum_const, nsmul_eq_mul]
    rfl
  have hEreal : (N : ℝ) * E.card ≤ ((S ×ˢ S).card : ℝ) * F.card := by exact_mod_cast hE
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 hF.card_pos : (0 : ℝ) < F.card)
  calc (F.card : ℝ) * (N * t) = N * (F.card * t) := by ring
    _ ≤ N * (E.card * n) := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg N)
    _ = N * E.card * n := by ring
    _ ≤ (S ×ˢ S).card * F.card * n := mul_le_mul_of_nonneg_right hEreal (Nat.cast_nonneg n)
    _ = F.card * (n * (S ×ˢ S).card) := by ring

open Classical in
/-- A row supported in `I` only meets the rows of the matrix in `I`. -/
theorem vecMul_submatrix_of_support {R : Type*} [Semiring R] {I : Set (Fin n)} (y : Fin n → R)
    (M : Matrix (Fin n) (Fin n) R) (hy : ∀ i ∉ I, y i = 0) :
    Matrix.vecMul (fun i : I => y i) (M.submatrix Subtype.val id) = Matrix.vecMul y M := by
  refine funext fun j => ?_
  simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id_eq]
  rw [← sum_subtype (univ.filter (· ∈ I)) (by simp) fun i => y i * M i j]
  exact sum_subset (filter_subset _ _) fun i _ hi => by simp [hy i (by simpa using hi)]

open Classical in
/-- Over a group with Følner sets and Strebel's property, a matrix whose augmentation kills no
nonzero row in the summands of `I` kills no nonzero square-summable vector there. -/
theorem eq_zero_of_augmentation (hΓ : HasFolnerSets Γ) (hS : AugmentationInjective ℂ Γ)
    (A : Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ Γ)) (I : Set (Fin n))
    (hA : ∀ c : Fin n → ℂ, (∀ i ∉ I, c i = 0) →
      Matrix.vecMul c (A.map (MonoidAlgebra.lift ℂ ℂ Γ 1)) = 0 → c = 0)
    {v : GroupL2 (Γ × Fin n)} (hv : ∀ p : Γ × Fin n, p.2 ∉ I → v p = 0)
    (hAv : regularOperator A v = 0) : v = 0 := by
  refine eq_zero_of_regularOperator_eq_zero hΓ A I (fun x hx hxA => ?_) hv hAv
  have h0 := hS.eq_zero_of_vecMul (A.submatrix (Subtype.val : I → Fin n) id) (fun c hc => ?_)
    (x := fun i => x i) ((vecMul_submatrix_of_support x A hx).trans hxA)
  · funext i
    by_cases hi : i ∈ I
    · exact congrFun h0 ⟨i, hi⟩
    · exact hx i hi
  · let d : Fin n → ℂ := fun i => if hi : i ∈ I then c ⟨i, hi⟩ else 0
    have hd : ∀ i ∉ I, d i = 0 := fun i hi => dif_neg hi
    have hdc : (fun i : I => d i) = c := funext fun i => dif_pos i.2
    have := hA d hd (by
      rw [← vecMul_submatrix_of_support d _ hd, hdc, Matrix.submatrix_map]; exact hc)
    rw [← hdc, this]
    rfl

end TopologicalFour.LTwo
