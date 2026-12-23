/-
The unfolded complex of a flow on a manifold with boundary is equivalent to the “to” complex.
-/
import Canon.Lemmas.MonopoleFloer.Complex.Equivalence
import Canon.Lemmas.MonopoleFloer.Complex.Supported
import Canon.Lemmas.MonopoleFloer.Complex.Unfolding

/-!
# Cancelling the second generators

In an unfolded complex the two generators of a boundary unstable class cancel each other.  What
remains is the “to” complex of the counts.

## Main results

* `MonopoleFloer.isEquivalenceBelow_of_retraction`: a deformation retract in low degrees is an
  equivalence there.
* `MonopoleFloer.IsUnfolding.exists_isEquivalenceBelow`: in low degrees the unfolded complex and the
  “to” complex are equivalent.
-/

open Finsupp

namespace MonopoleFloer

variable {R : Type*} [CommRing R] {G G' A K : Type*}

/-- The image of a generator has the entries of the matrix, if finitely many of them are not
zero. -/
theorem matrixEndomorphism_single_apply {k : G → G → R} {x : G}
    (h : (Function.support (k x)).Finite) (y : G) :
    matrixEndomorphism k (single x 1) y = k x y := by
  classical
  have h0 : (Function.support fun y => single y (k x y)) ⊆ h.toFinset := fun z hz => by
    rw [Set.Finite.coe_toFinset]
    exact fun h0 => hz (by simp [h0])
  rw [matrixEndomorphism, linearCombination_single, one_smul, finsum_eq_sum_of_support_subset _ h0,
    finsetSum_apply]
  simp only [single_apply, Finset.sum_ite_eq', Set.Finite.mem_toFinset, Function.mem_support]
  exact ite_eq_left_iff.2 fun h1 => (not_not.1 h1).symm

/-- A deformation retract in low degrees is an equivalence there in both directions. -/
theorem isEquivalenceBelow_of_retraction {N : ℤ} {deg : G → ℤ} {δ V : Module.End R (G →₀ R)}
    {deg' : G' → ℤ} {δ' V' : Module.End R (G' →₀ R)} (h : IsGradedComplex deg' δ' V')
    (hδ : HasDegree deg deg (-1) δ) {f : (G →₀ R) →ₗ[R] (G' →₀ R)} {g : (G' →₀ R) →ₗ[R] (G →₀ R)}
    {s : Module.End R (G' →₀ R)} (hf : HasDegree deg deg' 0 f) (hg : HasDegree deg' deg 0 g)
    (hs : ∀ w, s w ∈ supported R R {z | deg' z ≤ N})
    (hfδ : ∀ x ∈ supported R R {x | deg x ≤ N}, f (δ x) = δ' (f x))
    (hgδ : ∀ w ∈ supported R R {z | deg' z ≤ N}, g (δ' w) = δ (g w))
    (hgf : ∀ x ∈ supported R R {x | deg x ≤ N}, g (f x) = x)
    (hfg : ∀ w ∈ supported R R {z | deg' z ≤ N}, f (g w) = w - δ' (s w) - s (δ' w))
    (hV : ∀ x ∈ supported R R {x | deg x ≤ N}, V x = g (V' (f x))) :
    IsEquivalenceBelow N deg δ V deg' δ' V' f ∧ IsEquivalenceBelow N deg' δ' V' deg δ V g ∧
      ∀ x ∈ supported R R {x | deg x ≤ N}, δ (δ x) = 0 ∧ V (δ x) = δ (V x) := by
  have hle {x : G →₀ R} (hx : x ∈ supported R R {x | deg x < N}) :
      x ∈ supported R R {x | deg x ≤ N} := supported_mono (fun a (ha : deg a < N) => ha.le) hx
  have hle' {w : G' →₀ R} (hw : w ∈ supported R R {z | deg' z < N}) :
      w ∈ supported R R {z | deg' z ≤ N} := supported_mono (fun a (ha : deg' a < N) => ha.le) hw
  have hf0 {x : G →₀ R} (hx : x ∈ supported R R {x | deg x ≤ N}) :
      f x ∈ supported R R {z | deg' z ≤ N} :=
    hf.apply_mem (fun a (ha : deg a ≤ N) b hb => show deg' b ≤ N by omega) hx
  have hδ0 {x : G →₀ R} (hx : x ∈ supported R R {x | deg x ≤ N}) :
      δ x ∈ supported R R {x | deg x ≤ N} :=
    hδ.apply_mem (fun a (ha : deg a ≤ N) b hb => show deg b ≤ N by omega) hx
  have hV0 {w : G' →₀ R} (hw : w ∈ supported R R {z | deg' z ≤ N}) :
      V' w ∈ supported R R {z | deg' z ≤ N} :=
    h.hasDegree_action.apply_mem (fun a (ha : deg' a ≤ N) b hb => show deg' b ≤ N by omega) hw
  have hc (w : G' →₀ R) : V' (δ' w) = δ' (V' w) := LinearMap.congr_fun h.commute w
  have hδδ {x : G →₀ R} (hx : x ∈ supported R R {x | deg x ≤ N}) : δ (δ x) = 0 := by
    rw [← hgf _ (hδ0 (hδ0 hx)), hfδ _ (hδ0 hx), hfδ x hx, h.differential_apply_differential,
      map_zero]
  have hVδ {x : G →₀ R} (hx : x ∈ supported R R {x | deg x ≤ N}) : V (δ x) = δ (V x) := by
    rw [hV _ (hδ0 hx), hfδ x hx, hc, hgδ _ (hV0 (hf0 hx)), ← hV x hx]
  refine ⟨⟨hf, hfδ, fun x hx h0 hr => ?_, fun y hy h0 => ?_, fun x hx h0 => ?_⟩,
    ⟨hg, hgδ, fun w hw h0 hr => ?_, fun x hx h0 => ?_, fun w hw h0 => ?_⟩,
    fun x hx => ⟨hδδ hx, hVδ hx⟩⟩
  · obtain ⟨w, hw⟩ := hr
    obtain ⟨w', hw', h1⟩ := h.hasDegree_differential.exists_apply_eq (s := Set.Iio N)
      (hw ▸ hf.apply_mem (fun a (ha : deg a < N) b hb => show deg' b < N by omega) hx)
    refine ⟨g w', ?_⟩
    rw [← hgδ w' (supported_mono (fun a (ha : deg' a + -1 < N) => show deg' a ≤ N by omega) hw'),
      h1, hw, hgf x (hle hx)]
  · refine ⟨g y, hg.apply_mem (fun a (ha : deg' a < N) b hb => show deg b < N by omega) hy, ?_, ?_⟩
    · rw [← hgδ y (hle' hy), h0, map_zero]
    · rw [hfg y (hle' hy), h0, map_zero, sub_zero, sub_sub_cancel_left]
      exact neg_mem ⟨s y, rfl⟩
  · rw [hV x (hle hx), hfg _ (hV0 (hf0 (hle hx))), ← hc, ← hfδ x (hle hx), h0, map_zero, map_zero,
      map_zero, sub_zero, sub_sub_cancel_left]
    exact neg_mem ⟨_, rfl⟩
  · obtain ⟨x, hx⟩ := hr
    obtain ⟨x', hx', h1⟩ := hδ.exists_apply_eq (s := Set.Iio N)
      (hx ▸ hg.apply_mem (fun a (ha : deg' a < N) b hb => show deg b < N by omega) hw)
    refine ⟨f x' + s w, ?_⟩
    have h2 := hfg w (hle' hw)
    rw [h0, map_zero, sub_zero] at h2
    rw [map_add, ← hfδ x' (supported_mono (fun a (ha : deg a + -1 < N) =>
      show deg a ≤ N by omega) hx'), h1, hx, h2, sub_add_cancel]
  · refine ⟨f x, hf.apply_mem (fun a (ha : deg a < N) b hb => show deg' b < N by omega) hx, ?_, ?_⟩
    · rw [← hfδ x (hle hx), h0, map_zero]
    · rw [hgf x (hle hx), sub_self]
      exact zero_mem _
  · have h2 := hfg w (hle' hw)
    rw [h0, map_zero, sub_zero] at h2
    rw [hV (g w) (hg.apply_mem (fun a (ha : deg' a < N) b hb => show deg b ≤ N by omega) hw), h2,
      map_sub, map_sub, sub_sub_cancel, hc, hgδ _ (hV0 (hs w))]
    exact ⟨_, rfl⟩

/-- The “to” differential lowers the degree by one. -/
theorem IsGradedCount.degree_of_checkMatrix_ne_zero {O S U : Set A} {deg : A → ℤ}
    {n nb : A → A → R} (h : IsGradedCount O S U deg 1 n nb) {x y : ↥(O ∪ S)}
    (h0 : checkMatrix O S U n nb x y ≠ 0) : deg y = deg x - 1 := by
  unfold checkMatrix at h0
  split_ifs at h0 with hx hy
  · exact h.interior x y (Or.inl hx) y.2 h0
  · by_cases h1 : nb x y = 0
    · rw [h1, zero_sub, neg_ne_zero] at h0
      obtain ⟨c, hc, h2⟩ := exists_ne_zero_of_finsum_mem_ne_zero h0
      have h3 := h.unstable x c (x.2.resolve_left hx) hc (left_ne_zero_of_mul h2)
      have h4 := h.interior c y (Or.inr hc) y.2 (right_ne_zero_of_mul h2)
      omega
    · exact h.stable x y (x.2.resolve_left hx) hy h1
  · rw [zero_sub, neg_ne_zero] at h0
    obtain ⟨c, hc, h2⟩ := exists_ne_zero_of_finsum_mem_ne_zero h0
    have h3 := h.unstable x c (x.2.resolve_left hx) hc (left_ne_zero_of_mul h2)
    have h4 := h.interior c y (Or.inr hc) y.2 (right_ne_zero_of_mul h2)
    omega

/-- The map of the “to” complex lowers the degree by two. -/
theorem IsGradedCount.degree_of_checkMapMatrix_ne_zero {O S U : Set A} {deg : A → ℤ}
    {n nb m mb : A → A → R} (hn : IsGradedCount O S U deg 1 n nb)
    (hm : IsGradedCount O S U deg 2 m mb) {x y : ↥(O ∪ S)}
    (h0 : checkMapMatrix O S U n nb m mb x y ≠ 0) : deg y = deg x - 2 := by
  have h1 (hx : (x : A) ∈ S) (h1 : ∑ᶠ c ∈ U, (nb x c * m c y + mb x c * n c y) ≠ 0) :
      deg y = deg x - 2 := by
    obtain ⟨c, hc, h2⟩ := exists_ne_zero_of_finsum_mem_ne_zero h1
    by_cases h3 : nb x c * m c y = 0
    · rw [h3, zero_add] at h2
      have h4 := hm.unstable x c hx hc (left_ne_zero_of_mul h2)
      have h5 := hn.interior c y (Or.inr hc) y.2 (right_ne_zero_of_mul h2)
      omega
    · have h4 := hn.unstable x c hx hc (left_ne_zero_of_mul h3)
      have h5 := hm.interior c y (Or.inr hc) y.2 (right_ne_zero_of_mul h3)
      omega
  unfold checkMapMatrix at h0
  split_ifs at h0 with hx hy
  · exact hm.interior x y (Or.inl hx) y.2 h0
  · by_cases h2 : mb x y = 0
    · exact h1 (x.2.resolve_left hx) (by rwa [h2, zero_sub, neg_ne_zero] at h0)
    · exact hm.stable x y (x.2.resolve_left hx) hy h2
  · exact h1 (x.2.resolve_left hx) (by rwa [zero_sub, neg_ne_zero] at h0)

/-- The “to” differential is what remains of the unfolded one when the second generators are
cancelled. -/
theorem IsUnfolding.checkMatrix_eq {N : ℤ} {O S U Q : Set A} {deg : A → ℤ}
    {n nb m mb : A → A → R} {deg' : K → ℤ} {k v : K → K → R} {i j : A → K}
    (h : IsUnfolding N O S U Q deg n nb m mb deg' k v i j) (hOS : Disjoint O S)
    (hOU : Disjoint O U) (hSU : Disjoint S U) (hn : IsGradedCount O S U deg 1 n nb)
    {x y : ↥(O ∪ S)} (hx : deg x ≤ N) (hy : deg y ≤ N) : checkMatrix O S U n nb x y =
      k (i x) (i y) - ∑ c ∈ h.finite.toFinset, k (i x) (j c) * k (i c) (i y) := by
  have hx' : (x : A) ∈ {x ∈ O ∪ S | deg x ≤ N} ∪ Q := Or.inl ⟨x.2, hx⟩
  unfold checkMatrix
  rw [h.differential_left x y hx' ⟨y.2, hy⟩]
  obtain hO | hS := x.2
  · rw [if_pos hO, if_neg (hOS.notMem_of_mem_left hO), Finset.sum_eq_zero, sub_zero]
    intro c hc
    rw [h.differential_right x c hx' (h.finite.mem_toFinset.1 hc),
      if_neg (hOS.notMem_of_mem_left hO), if_neg fun h0 : (x : A) = c =>
        hOU.notMem_of_mem_left hO (h0 ▸ h.subset (h.finite.mem_toFinset.1 hc)), zero_mul]
  · rw [if_neg (hOS.notMem_of_mem_right hS), if_pos hS]
    refine congrArg _ ((finsum_mem_eq_sum_of_inter_support_eq _ ?_).trans
      (Finset.sum_congr rfl fun c hc => ?_))
    · rw [Set.Finite.coe_toFinset]
      refine Set.Subset.antisymm (fun c hc => ⟨h.mem_of_le y c y.2 hc.1 ?_, hc.2⟩)
        (Set.inter_subset_inter_left _ h.subset)
      have := hn.interior c y (Or.inr hc.1) y.2 (right_ne_zero_of_mul hc.2)
      omega
    · rw [Set.Finite.mem_toFinset] at hc
      rw [h.differential_right x c hx' hc, if_pos hS, h.differential_left c y (Or.inr hc) ⟨y.2, hy⟩,
        if_neg (hSU.notMem_of_mem_right (h.subset hc))]

/-- The map of the “to” complex is what remains of the unfolded one when the second generators are
cancelled. -/
theorem IsUnfolding.checkMapMatrix_eq {N : ℤ} {O S U Q : Set A} {deg : A → ℤ}
    {n nb m mb : A → A → R} {deg' : K → ℤ} {k v : K → K → R} {i j : A → K}
    (h : IsUnfolding N O S U Q deg n nb m mb deg' k v i j) (hOS : Disjoint O S)
    (hOU : Disjoint O U) (hSU : Disjoint S U) (hn : IsGradedCount O S U deg 1 n nb)
    (hm : IsGradedCount O S U deg 2 m mb) {x y : ↥(O ∪ S)} (hx : deg x ≤ N) (hy : deg y ≤ N) :
    checkMapMatrix O S U n nb m mb x y = v (i x) (i y) - ∑ c ∈ h.finite.toFinset,
      (k (i x) (j c) * v (i c) (i y) + v (i x) (j c) * k (i c) (i y)) := by
  have hx' : (x : A) ∈ {x ∈ O ∪ S | deg x ≤ N} ∪ Q := Or.inl ⟨x.2, hx⟩
  unfold checkMapMatrix
  rw [h.action_left x y hx' ⟨y.2, hy⟩]
  obtain hO | hS := x.2
  · rw [if_pos hO, if_neg (hOS.notMem_of_mem_left hO), Finset.sum_eq_zero, sub_zero]
    intro c hc
    rw [h.differential_right x c hx' (h.finite.mem_toFinset.1 hc),
      if_neg (hOS.notMem_of_mem_left hO), if_neg fun h0 : (x : A) = c =>
        hOU.notMem_of_mem_left hO (h0 ▸ h.subset (h.finite.mem_toFinset.1 hc)),
      h.action_right x c hx' (h.finite.mem_toFinset.1 hc), if_neg (hOS.notMem_of_mem_left hO),
      zero_mul, zero_mul, add_zero]
  · rw [if_neg (hOS.notMem_of_mem_right hS), if_pos hS]
    refine congrArg _ ((finsum_mem_eq_sum_of_inter_support_eq _ ?_).trans
      (Finset.sum_congr rfl fun c hc => ?_))
    · rw [Set.Finite.coe_toFinset]
      refine Set.Subset.antisymm (fun c hc => ⟨h.mem_of_le y c y.2 hc.1 ?_, hc.2⟩)
        (Set.inter_subset_inter_left _ h.subset)
      by_cases h1 : nb x c * m c y = 0
      · have := hn.interior c y (Or.inr hc.1) y.2 (right_ne_zero_of_mul (a := mb x c) fun h2 =>
          hc.2 (show nb x c * m c y + mb x c * n c y = 0 by rw [h1, h2, add_zero]))
        omega
      · have := hm.interior c y (Or.inr hc.1) y.2 (right_ne_zero_of_mul h1)
        omega
    · rw [Set.Finite.mem_toFinset] at hc
      rw [h.differential_right x c hx' hc, if_pos hS, h.differential_left c y (Or.inr hc) ⟨y.2, hy⟩,
        if_neg (hSU.notMem_of_mem_right (h.subset hc)), h.action_right x c hx' hc, if_pos hS,
        h.action_left c y (Or.inr hc) ⟨y.2, hy⟩, if_neg (hSU.notMem_of_mem_right (h.subset hc))]

/-- In low degrees the unfolded complex and the “to” complex of the counts are equivalent, and
there the “to” complex is a complex with an action. -/
theorem IsUnfolding.exists_isEquivalenceBelow {N : ℤ} {O S U Q : Set A} {deg : A → ℤ}
    {n nb m mb : A → A → R} {deg' : K → ℤ} {k v : K → K → R} {i j : A → K}
    (h : IsUnfolding N O S U Q deg n nb m mb deg' k v i j)
    (hOS : Disjoint O S) (hOU : Disjoint O U) (hSU : Disjoint S U)
    (hfin : ∀ M, {x ∈ O ∪ S | deg x ≤ M}.Finite) (hn : IsGradedCount O S U deg 1 n nb)
    (hm : IsGradedCount O S U deg 2 m mb) (hk : ∀ z, (Function.support (k z)).Finite)
    (hv : ∀ z, (Function.support (v z)).Finite)
    (hK : IsGradedComplex deg' (matrixEndomorphism k) (matrixEndomorphism v)) :
    let δ := matrixEndomorphism (checkMatrix O S U n nb)
    let V := matrixEndomorphism (checkMapMatrix O S U n nb m mb)
    let deg₀ := fun x : ↥(O ∪ S) => deg x
    (∃ f, IsEquivalenceBelow N deg₀ δ V deg' (matrixEndomorphism k) (matrixEndomorphism v) f) ∧
      (∃ g, IsEquivalenceBelow N deg' (matrixEndomorphism k) (matrixEndomorphism v) deg₀ δ V g) ∧
      ∀ x ∈ supported R R {x : ↥(O ∪ S) | deg x ≤ N}, δ (δ x) = 0 ∧ V (δ x) = δ (V x) := by
  classical
  intro δ V deg₀
  set δ' := matrixEndomorphism k
  set V' := matrixEndomorphism v
  have hX : {x : ↥(O ∪ S) | deg x ≤ N}.Finite :=
    ((hfin N).preimage Subtype.val_injective.injOn).subset fun x hx => ⟨x.2, hx⟩
  let P : (K →₀ R) →ₗ[R] (↥(O ∪ S) →₀ R) :=
    ∑ x ∈ hX.toFinset, (lapply (i x)).smulRight (single x 1)
  let J : Module.End R (K →₀ R) :=
    ∑ c ∈ h.finite.toFinset, (lapply (j c)).smulRight (single (i c) 1)
  let I : (↥(O ∪ S) →₀ R) →ₗ[R] (K →₀ R) :=
    linearCombination R fun x => if deg x ≤ N then single (i x) 1 else 0
  have hP (w y) : P w y = if deg y ≤ N then w (i y) else 0 := by
    simp [P, single_apply]
  have hJ (w) : J w = ∑ c ∈ h.finite.toFinset, w (j c) • single (i c) 1 := by
    simp [J]
  have hI {x : ↥(O ∪ S)} (hx : deg x ≤ N) : I (single x 1) = single (i x) 1 := by
    simp [I, hx]
  have hδe (z w) : δ' (single z 1) w = k z w := matrixEndomorphism_single_apply (hk z) w
  have hVe (z w) : V' (single z 1) w = v z w := matrixEndomorphism_single_apply (hv z) w
  have hQ {c} (hc : c ∈ Q) : c ∈ {x ∈ O ∪ S | deg x ≤ N} ∪ Q := Or.inr hc
  have hx0 {x : ↥(O ∪ S)} (hx : deg x ≤ N) : (x : A) ∈ {x ∈ O ∪ S | deg x ≤ N} ∪ Q :=
    Or.inl ⟨x.2, hx⟩
  have hQS {c} (hc : c ∈ Q) : c ∉ S := fun h0 => hSU.le_bot ⟨h0, h.subset hc⟩
  have hQO {c} (hc : c ∈ Q) : c ∉ O := fun h0 => hOU.le_bot ⟨h0, h.subset hc⟩
  -- the homotopy vanishes on the first generators
  have hJi {x : A} (hx : x ∈ {x ∈ O ∪ S | deg x ≤ N} ∪ Q) : J (single (i x) 1) = 0 := by
    rw [hJ]
    exact Finset.sum_eq_zero fun c hc => by
      rw [single_eq_of_ne (h.ne x c hx (h.finite.mem_toFinset.1 hc)).symm, zero_smul]
  have hJJ (w) : J (J w) = 0 := by
    rw [hJ w, map_sum]
    exact Finset.sum_eq_zero fun c hc => by
      rw [map_smul, hJi (hQ (h.finite.mem_toFinset.1 hc)), smul_zero]
  have hJI (x) : J (I x) = 0 := by
    refine LinearMap.congr_fun (f := J ∘ₗ I) (g := 0) (lhom_ext' fun x => LinearMap.ext_ring ?_) x
    by_cases hx : deg x ≤ N
    · simpa [hI hx] using hJi (hx0 hx)
    · simp [I, hx]
  have hJδ {c} (hc : c ∈ Q) : J (δ' (single (i c) 1)) = single (i c) 1 := by
    rw [hJ, Finset.sum_eq_single c]
    · rw [hδe, h.differential_right c c (hQ hc) hc, if_neg (hQS hc), if_pos rfl, one_smul]
    · intro b hb hbc
      rw [hδe, h.differential_right c b (hQ hc) (h.finite.mem_toFinset.1 hb), if_neg (hQS hc),
        if_neg hbc.symm, zero_smul]
    · exact fun h0 => absurd (h.finite.mem_toFinset.2 hc) h0
  have hJδJ (w) : J (δ' (J w)) = J w := by
    rw [hJ w, map_sum, map_sum]
    exact Finset.sum_congr rfl fun c hc => by
      rw [map_smul, map_smul, hJδ (h.finite.mem_toFinset.1 hc)]
  have hJVJ (w) : J (V' (J w)) = 0 := by
    rw [hJ w, map_sum, map_sum]
    refine Finset.sum_eq_zero fun c hc => ?_
    rw [map_smul, map_smul, hJ]
    refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun b hb => ?_)
    rw [hVe, h.action_right c b (hQ (h.finite.mem_toFinset.1 hc)) (h.finite.mem_toFinset.1 hb),
      if_neg (hQS (h.finite.mem_toFinset.1 hc)), zero_smul]
  have hPc {c} (hc : c ∈ Q) : P (single (i c) 1) = 0 := by
    ext y
    rw [hP, Finsupp.zero_apply]
    refine ite_eq_right_iff.2 fun hy => single_eq_of_ne fun h0 => ?_
    have h1 := h.injOn_left (hx0 hy) (hQ hc) h0
    exact y.2.elim (fun h2 => hQO hc (h1 ▸ h2)) fun h2 => hQS hc (h1 ▸ h2)
  have hPJ (w) : P (J w) = 0 := by
    rw [hJ w, map_sum]
    exact Finset.sum_eq_zero fun c hc => by
      rw [map_smul, hPc (h.finite.mem_toFinset.1 hc), smul_zero]
  have hPx {x : ↥(O ∪ S)} (hx : deg x ≤ N) : P (single (i x) 1) = single x 1 := by
    ext y
    rw [hP, single_apply, single_apply]
    by_cases hy : deg y ≤ N
    · rw [if_pos hy]
      exact if_congr ⟨fun h0 => Subtype.ext (h.injOn_left (hx0 hx) (hx0 hy) h0),
        fun h0 => congrArg (fun x : ↥(O ∪ S) => i x) h0⟩ rfl rfl
    · rw [if_neg hy, if_neg fun h0 : x = y => hy (h0 ▸ hx)]
  have hPI (x) (hx : x ∈ supported R R {x : ↥(O ∪ S) | deg x ≤ N}) : P (I x) = x :=
    eqOn_supported (f := P ∘ₗ I) (g := LinearMap.id) (fun x (hx : deg x ≤ N) => by
      rw [LinearMap.comp_apply, hI hx, hPx hx, LinearMap.id_apply]) hx
  have hIP {w} (hw : w ∈ supported R R (i '' ({x ∈ O ∪ S | deg x ≤ N} ∪ Q))) :
      I (P w) - J (δ' (I (P w))) = w - J (δ' w) := by
    refine eqOn_supported (f := (LinearMap.id - J ∘ₗ δ') ∘ₗ I ∘ₗ P)
      (g := LinearMap.id - J ∘ₗ δ') ?_ hw
    rintro _ ⟨x, hx | hx, rfl⟩
    · simp only [LinearMap.comp_apply]
      rw [hPx (x := ⟨x, hx.1⟩) hx.2, hI (x := ⟨x, hx.1⟩) hx.2]
    · simp [hPc hx, hJδ hx]
  have hJ0 (w) : J w ∈ supported R R {z | deg' z ≤ N} := by
    rw [hJ]
    refine Submodule.sum_mem _ fun c hc => Submodule.smul_mem _ _ (single_mem_supported R 1 ?_)
    have hc' := h.finite.mem_toFinset.1 hc
    exact (h.degree_left c (hQ hc')).trans_le (h.lt_of_mem c hc').le
  have hδ'0 {w} (hw : w ∈ supported R R {z | deg' z ≤ N}) :
      δ' w ∈ supported R R {z | deg' z ≤ N} :=
    hK.hasDegree_differential.apply_mem (fun a (ha : deg' a ≤ N) b hb =>
      show deg' b ≤ N by omega) hw
  have hJc (w) {c} (hc : c ∈ Q) : J w (i c) = w (j c) := by
    rw [hJ, finsetSum_apply, Finset.sum_eq_single c]
    · simp
    · intro b hb hbc
      rw [Finsupp.smul_apply, single_eq_of_ne fun h0 => hbc (h.injOn_left
        (hQ (h.finite.mem_toFinset.1 hb)) (hQ hc) h0.symm), smul_zero]
    · exact fun h0 => absurd (h.finite.mem_toFinset.2 hc) h0
  have hker {w} (hw : w ∈ supported R R {z | deg' z ≤ N}) :
      w - δ' (J w) ∈ supported R R (i '' ({x ∈ O ∪ S | deg x ≤ N} ∪ Q)) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ | ⟨c, hc, rfl⟩ := h.exists_eq z (Submodule.sub_mem _ hw (hδ'0 (hJ0 w)) hz)
    · exact ⟨x, hx, rfl⟩
    · refine absurd ?_ (mem_support_iff.1 hz)
      rw [Finsupp.sub_apply, ← hJc _ hc, ← hJc _ hc, hJδJ, sub_self]
  let f := I - J ∘ₗ δ' ∘ₗ I
  let g := P - P ∘ₗ δ' ∘ₗ J
  have hf (x) : f x = I x - J (δ' (I x)) := rfl
  have hg (w) : g w = P w - P (δ' (J w)) := rfl
  have hfg (w) (hw : w ∈ supported R R {z | deg' z ≤ N}) : f (g w) = w - δ' (J w) - J (δ' w) := by
    rw [hg, ← map_sub, hf, hIP (hker hw), map_sub δ', hK.differential_apply_differential, sub_zero]
  have hgf (x) (hx : x ∈ supported R R {x : ↥(O ∪ S) | deg x ≤ N}) : g (f x) = x := by
    rw [hf, hg, map_sub, map_sub, hPI x hx, hPJ, hJI, hJJ, sub_self, map_zero, map_zero, sub_zero,
      sub_zero]
  have hJf (x) : J (δ' (f x)) = 0 := by
    rw [hf, map_sub, map_sub, hJδJ, sub_self]
  have hgJ (w) : g (δ' (J w)) = 0 := by
    rw [hg, hJδJ, sub_self]
  have hδ1 (x y : ↥(O ∪ S)) : δ (single x 1) y = checkMatrix O S U n nb x y :=
    matrixEndomorphism_single_apply ((((hfin (deg x)).preimage Subtype.val_injective.injOn)).subset
      fun y hy => ⟨y.2, by have := hn.degree_of_checkMatrix_ne_zero hy; omega⟩) y
  have hV1 (x y : ↥(O ∪ S)) : V (single x 1) y = checkMapMatrix O S U n nb m mb x y :=
    matrixEndomorphism_single_apply ((((hfin (deg x)).preimage Subtype.val_injective.injOn)).subset
      fun y hy => ⟨y.2, by have := hn.degree_of_checkMapMatrix_ne_zero hm hy; omega⟩) y
  have hD (x) (hx : x ∈ supported R R {x : ↥(O ∪ S) | deg x ≤ N}) : δ x = g (δ' (f x)) := by
    refine eqOn_supported (f := δ) (g := g ∘ₗ δ' ∘ₗ f) (fun x (hx : deg x ≤ N) => ?_) hx
    ext y
    rw [hδ1, LinearMap.comp_apply, LinearMap.comp_apply, hg, hJf, map_zero, map_zero, sub_zero, hf,
      hI hx, hP]
    split_ifs with hy
    · rw [h.checkMatrix_eq hOS hOU hSU hn hx hy, map_sub, Finsupp.sub_apply, hJ, map_sum,
        finsetSum_apply, hδe]
      refine congrArg _ (Finset.sum_congr rfl fun c hc => ?_)
      rw [map_smul, Finsupp.smul_apply, hδe, hδe, smul_eq_mul]
    · exact not_not.1 fun h0 => hy (by have := hn.degree_of_checkMatrix_ne_zero h0; omega)
  have hV (x) (hx : x ∈ supported R R {x : ↥(O ∪ S) | deg x ≤ N}) : V x = g (V' (f x)) := by
    refine eqOn_supported (f := V) (g := g ∘ₗ V' ∘ₗ f) (fun x (hx : deg x ≤ N) => ?_) hx
    ext y
    rw [hV1, LinearMap.comp_apply, LinearMap.comp_apply, hg, hf, map_sub V', map_sub J, hJVJ,
      sub_zero, hI hx, Finsupp.sub_apply, hP, hP]
    split_ifs with hy
    · rw [h.checkMapMatrix_eq hOS hOU hSU hn hm hx hy, Finsupp.sub_apply, hJ, hJ, map_sum,
        map_sum, finsetSum_apply, finsetSum_apply, hVe, Finset.sum_add_distrib, sub_sub]
      refine congrArg _ (congrArg₂ _ (Finset.sum_congr rfl fun c hc => ?_)
        (Finset.sum_congr rfl fun c hc => ?_))
      · rw [map_smul, Finsupp.smul_apply, hδe, hVe, smul_eq_mul]
      · rw [map_smul, Finsupp.smul_apply, hδe, hVe, smul_eq_mul]
    · rw [sub_zero]
      exact not_not.1 fun h0 => hy (by have := hn.degree_of_checkMapMatrix_ne_zero hm h0; omega)
  have hδ0 : HasDegree deg₀ deg₀ (-1) δ := fun x y hy =>
    hn.degree_of_checkMatrix_ne_zero (hδ1 x y ▸ mem_support_iff.1 hy)
  have hJ1 : HasDegree deg' deg' 1 J := fun z => by
    rw [hJ]
    refine Submodule.sum_mem _ fun c hc => ?_
    have hc' := h.finite.mem_toFinset.1 hc
    by_cases hz : z = j c
    · refine Submodule.smul_mem _ _ (single_mem_supported R 1 ?_)
      have := h.degree_left c (hQ hc')
      have := h.degree_right c hc'
      exact show deg' (i c) = deg' z + 1 by rw [hz]; omega
    · rw [single_eq_of_ne (Ne.symm hz), zero_smul]
      exact Submodule.zero_mem _
  have hf0 : HasDegree deg₀ deg' 0 f := fun x => by
    have hx : I (single x 1) ∈ supported R R {z | deg' z = deg x + 0} := by
      by_cases hx : deg x ≤ N
      · rw [hI hx]
        exact single_mem_supported R 1 (by rw [add_zero]; exact h.degree_left x (hx0 hx))
      · simp [I, hx]
    exact Submodule.sub_mem _ hx (hJ1.apply_mem (fun a ha b hb => show deg' b = deg x + 0 from
      hb.trans (by rw [show deg' a = deg x + 0 + -1 from ha]; omega))
      (hK.hasDegree_differential.apply_mem (fun a ha b hb => show deg' b = deg x + 0 + -1 from
      hb.trans (by rw [show deg' a = deg x + 0 from ha])) hx))
  have hg0 : HasDegree deg' deg₀ 0 g := by
    have hP0 : HasDegree deg' deg₀ 0 P := fun z y hy => by
      have h1 := mem_support_iff.1 hy
      rw [hP] at h1
      have hy : deg y ≤ N := not_not.1 fun h2 => h1 (if_neg h2)
      rw [if_pos hy, single_apply] at h1
      have h2 : z = i y := not_not.1 fun h2 => h1 (if_neg h2)
      exact show deg y = deg' z + 0 by rw [h2, add_zero, h.degree_left y (hx0 hy)]
    exact fun z => Submodule.sub_mem _ (hP0 z) (hP0.apply_mem (fun a ha b hb =>
      show deg b = deg' z + 0 from hb.trans (by rw [show deg' a = deg' z + 1 + -1 from ha]; omega))
      (hK.hasDegree_differential.apply_mem (fun a ha b hb => show deg' b = deg' z + 1 + -1 from
      hb.trans (by rw [show deg' a = deg' z + 1 from ha])) (hJ1 z)))
  have hf1 {x} (hx : x ∈ supported R R {x : ↥(O ∪ S) | deg x ≤ N}) :
      f x ∈ supported R R {z | deg' z ≤ N} :=
    hf0.apply_mem (fun a (ha : deg a ≤ N) b hb => show deg' b ≤ N by
      simp only [deg₀] at hb; omega) hx
  have h1 := isEquivalenceBelow_of_retraction hK hδ0 hf0 hg0 hJ0 (V := V) ?_ ?_ hgf hfg hV
  · exact ⟨⟨f, h1.1⟩, ⟨g, h1.2.1⟩, h1.2.2⟩
  · intro x hx
    rw [hD x hx, hfg _ (hδ'0 (hf1 hx)), hJf, hK.differential_apply_differential, map_zero, map_zero,
      sub_zero, sub_zero]
  · intro w hw
    rw [hD _ (hg0.apply_mem (fun a (ha : deg' a ≤ N) b hb => show deg b ≤ N by
      simp only [deg₀] at hb; omega) hw), hfg w hw, map_sub, map_sub, map_sub, map_sub, hgJ,
      hK.differential_apply_differential, map_zero, sub_zero, sub_zero]

end MonopoleFloer
