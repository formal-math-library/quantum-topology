import Canon.Other.Proofs.Lemmas.Analysis.ZeroDegree.Pairing
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# The degree of a map with compact zero set

For a smooth map `F` of an open subset `U` of `ι → ℝ` to `ι → ℝ` with compact set of zeros, the
count with signs of the solutions of `F x = y` near the zeros is the same for all small regular
values `y`. This integer is the degree of `F` at zero. It is the sum of the signs of the Jacobian
at the zeros when these are regular, is additive, depends only on `F` near its zeros, and does not
change in a homotopy with compact set of zeros.

## Main definitions

* `Canon.HasZeroDegree`, `Canon.zeroDegree`

## Main results

* `Canon.zeroDegree_eq_finsum`
* `Canon.zeroDegree_eq_of_homotopy`
* `Canon.zeroDegree_union`, `Canon.zeroDegree_mono`
* `Canon.zeroDegree_comp`
-/

noncomputable section

open MeasureTheory Set Filter Function Topology Metric
open scoped ContDiff

namespace Canon

variable {ι : Type*} [Fintype ι]

/-- The number `k` counts with signs the solutions near the zeros of `F` in `U` of `F x = y`, for
all small regular values `y`. -/
def HasZeroDegree (F : (ι → ℝ) → ι → ℝ) (U : Set (ι → ℝ)) (k : ℤ) : Prop :=
  ∀ K ⊆ U, IsCompact K → U ∩ F ⁻¹' {0} ⊆ interior K →
    ∀ᶠ y in 𝓝 0, (∀ x ∈ K, F x = y → (fderiv ℝ F x).det ≠ 0) → signedCount F K y = k

/-- The degree at zero of a map on an open set with compact set of zeros, and `0` if there is
none. -/
def zeroDegree (F : (ι → ℝ) → ι → ℝ) (U : Set (ι → ℝ)) : ℤ :=
  open scoped Classical in if h : ∃ k, HasZeroDegree F U k then h.choose else 0

variable {F G : (ι → ℝ) → ι → ℝ} {U V K : Set (ι → ℝ)}

/-- A nonempty open set holds a regular value. -/
theorem exists_regular_mem (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) {O : Set (ι → ℝ)}
    (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ y ∈ O, ∀ x ∈ U, F x = y → (fderiv ℝ F x).det ≠ 0 := by
  have h0 : volume (F '' {x | x ∈ U ∧ (fderiv ℝ F x).det = 0}) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun x hx => ((hF.differentiableOn (by simp)).differentiableAt
        (hU.mem_nhds hx.1)).hasFDerivAt.hasFDerivWithinAt) fun x hx => hx.2
  obtain ⟨y, hy, hy'⟩ := not_subset.1
    fun h : O ⊆ F '' {x | x ∈ U ∧ (fderiv ℝ F x).det = 0} =>
      (hO.measure_pos volume hne).ne' (measure_mono_null h h0)
  exact ⟨y, hy, fun x hx hxy hJ => hy' ⟨x, ⟨hx, hJ⟩, hxy⟩⟩

/-- There are regular values arbitrarily near zero. -/
theorem frequently_regular (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) :
    ∃ᶠ y in 𝓝 0, ∀ x ∈ U, F x = y → (fderiv ℝ F x).det ≠ 0 :=
  frequently_iff.2 fun {_} hO =>
    let ⟨y, hy, hreg⟩ := exists_regular_mem hU hF isOpen_interior
      ⟨0, mem_interior_iff_mem_nhds.2 hO⟩
    ⟨y, interior_subset hy, hreg⟩

/-- The values on the boundary of a compact neighbourhood of the zeros are away from zero. -/
theorem exists_pos_forall_norm_le (hF : ContinuousOn F K) (hK : IsCompact K)
    (hz : K ∩ F ⁻¹' {0} ⊆ interior K) :
    ∃ r > 0, ∀ x ∈ K, ‖F x‖ ≤ 2 * r → x ∈ interior K := by
  obtain ⟨m, hm, hmF⟩ := (hK.diff isOpen_interior).exists_forall_le' (f := fun x => ‖F x‖) (a := 0)
    (hF.norm.mono sdiff_subset) fun x hx => norm_pos_iff.2 fun h => hx.2 (hz ⟨hx.1, h⟩)
  refine ⟨m / 3, by positivity, fun x hx hle => by_contra fun hn => ?_⟩
  have := hmF x ⟨hx, hn⟩
  linarith

/-- On a compact set the pairing with the small test functions and the count with signs of the
small regular values are given by one integer. -/
private theorem exists_forall_pairing (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) (hK : IsCompact K)
    (hKU : K ⊆ U) {r : ℝ} (hr : 0 < r) (hb : ∀ x ∈ K, ‖F x‖ ≤ 2 * r → x ∈ interior K) :
    ∃ k : ℤ, (∀ η : (ι → ℝ) → ℝ, ContDiff ℝ ∞ η → tsupport η ⊆ closedBall 0 r →
        jacobianPairing F K η = k * ∫ a, η a) ∧
      ∀ y ∈ ball 0 r, (∀ x ∈ K, F x = y → (fderiv ℝ F x).det ≠ 0) → signedCount F K y = k := by
  have hbump : ∀ y ∈ ball 0 r, (∀ x ∈ K, F x = y → (fderiv ℝ F x).det ≠ 0) →
      ∃ σ : (ι → ℝ) → ℝ, ContDiff ℝ ∞ σ ∧ tsupport σ ⊆ closedBall 0 r ∧ 0 < ∫ a, σ a ∧
        jacobianPairing F K σ = signedCount F K y * ∫ a, σ a := fun y hy hreg => by
    obtain ⟨O, hO, hpair⟩ := exists_jacobianPairing_eq_signedCount hU hF hK hKU (y := y)
      fun x hx h => ⟨hb x hx (by rw [h]; linarith [mem_ball_zero_iff.1 hy]), hreg x hx h⟩
    obtain ⟨σ, hσs, hσc, hσd, hσr, hσ1⟩ := exists_contDiff_tsupport_subset (n := ⊤)
      (inter_mem hO (isOpen_ball.mem_nhds hy))
    exact ⟨σ, hσd, hσs.trans (inter_subset_right.trans ball_subset_closedBall),
      Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hσd.continuous hσc
        (fun a => (hσr ⟨a, rfl⟩).1) (x := y) (by simp [hσ1]),
      hpair σ hσd.continuous (hσs.trans inter_subset_left)⟩
  obtain ⟨y₀, hy₀, hreg⟩ := exists_regular_mem hU hF isOpen_ball
    ⟨0, mem_ball_self (ε := r) hr⟩
  obtain ⟨σ, hσd, hσs, hσpos, hσ⟩ := hbump y₀ hy₀ fun x hx => hreg x (hKU hx)
  have h : ∀ η : (ι → ℝ) → ℝ, ContDiff ℝ ∞ η → tsupport η ⊆ closedBall 0 r →
      jacobianPairing F K η = signedCount F K y₀ * ∫ a, η a := fun η hη hηs => by
    have := jacobianPairing_mul_integral hU hF hK hKU hb hη hηs hσd hσs
    rw [hσ] at this
    exact mul_right_cancel₀ hσpos.ne' (this.trans (by ring))
  refine ⟨_, h, fun y hy hyreg => ?_⟩
  obtain ⟨τ, hτd, hτs, hτpos, hτ⟩ := hbump y hy hyreg
  exact_mod_cast mul_right_cancel₀ hτpos.ne' (hτ.symm.trans (h τ hτd hτs))

/-- A map with compact set of zeros has a degree at zero. -/
theorem exists_hasZeroDegree (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
    (hc : IsCompact (U ∩ F ⁻¹' {0})) : ∃ k, HasZeroDegree F U k := by
  obtain ⟨K₀, hK₀, hZ₀, hK₀U⟩ := exists_compact_between hc hU inter_subset_left
  obtain ⟨r, hr, hb⟩ := exists_pos_forall_norm_le (hF.continuousOn.mono hK₀U) hK₀
    fun x hx => hZ₀ ⟨hK₀U hx.1, hx.2⟩
  obtain ⟨k, -, hk⟩ := exists_forall_pairing hU hF hK₀ hK₀U hr hb
  refine ⟨k, fun K hKU hK hZ => ?_⟩
  have hL : IsCompact ((K ∪ K₀) \ (interior K ∩ interior K₀)) :=
    (hK.union hK₀).diff (isOpen_interior.inter isOpen_interior)
  have h0 : (0 : ι → ℝ) ∉ F '' ((K ∪ K₀) \ (interior K ∩ interior K₀)) := fun ⟨x, hx, h⟩ =>
    have hxU : x ∈ U ∩ F ⁻¹' {0} := ⟨union_subset hKU hK₀U hx.1, h⟩
    hx.2 ⟨hZ hxU, hZ₀ hxU⟩
  filter_upwards [(hL.image_of_continuousOn (hF.continuousOn.mono
    (sdiff_subset.trans (union_subset hKU hK₀U)))).isClosed.isOpen_compl.mem_nhds h0,
    ball_mem_nhds 0 hr] with y hy hyr hreg
  have heq : K ∩ F ⁻¹' {y} = K₀ ∩ F ⁻¹' {y} := by
    have hboth : ∀ x ∈ K ∪ K₀, F x = y → x ∈ interior K ∧ x ∈ interior K₀ := fun x hx h =>
      by_contra fun hn => hy ⟨x, ⟨hx, hn⟩, h⟩
    ext x
    exact ⟨fun h => ⟨interior_subset (hboth x (.inl h.1) h.2).2, h.2⟩,
      fun h => ⟨interior_subset (hboth x (.inr h.1) h.2).1, h.2⟩⟩
  rw [signedCount, heq]
  exact hk y hyr fun x hx h => hreg x (show x ∈ K ∩ F ⁻¹' {y} from heq ▸ ⟨hx, h⟩).1 h

/-- The degree at zero is unique. -/
theorem HasZeroDegree.unique (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
    (hc : IsCompact (U ∩ F ⁻¹' {0})) {k l : ℤ} (hk : HasZeroDegree F U k)
    (hl : HasZeroDegree F U l) : k = l := by
  obtain ⟨K, hK, hZ, hKU⟩ := exists_compact_between hc hU inter_subset_left
  obtain ⟨y, hy, hk, hl⟩ := ((frequently_regular hU hF).and_eventually
    ((hk K hKU hK hZ).and (hl K hKU hK hZ))).exists
  rw [← hk fun x hx => hy x (hKU hx), hl fun x hx => hy x (hKU hx)]

/-- A map with compact set of zeros has `zeroDegree` as its degree at zero. -/
theorem hasZeroDegree_zeroDegree (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
    (hc : IsCompact (U ∩ F ⁻¹' {0})) : HasZeroDegree F U (zeroDegree F U) := by
  rw [zeroDegree, dif_pos (exists_hasZeroDegree hU hF hc)]
  exact Exists.choose_spec _

/-- A number with the property of the degree is the degree. -/
theorem HasZeroDegree.zeroDegree_eq (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
    (hc : IsCompact (U ∩ F ⁻¹' {0})) {k : ℤ} (hk : HasZeroDegree F U k) : zeroDegree F U = k :=
  (hasZeroDegree_zeroDegree hU hF hc).unique hU hF hc hk

/-- The pairing with the small test functions is the degree times the integral. -/
theorem jacobianPairing_eq_zeroDegree_mul (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hZ : U ∩ F ⁻¹' {0} ⊆ interior K) {r : ℝ} (hr : 0 < r)
    (hb : ∀ x ∈ K, ‖F x‖ ≤ 2 * r → x ∈ interior K) {η : (ι → ℝ) → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηs : tsupport η ⊆ closedBall 0 r) :
    jacobianPairing F K η = zeroDegree F U * ∫ a, η a := by
  have hc : IsCompact (U ∩ F ⁻¹' {0}) := by
    rw [show U ∩ F ⁻¹' {0} = K ∩ F ⁻¹' {0} from
      Subset.antisymm (fun x hx => ⟨interior_subset (hZ hx), hx.2⟩) (inter_subset_inter_left _ hKU)]
    exact hK.of_isClosed_subset
      ((hF.continuousOn.mono hKU).preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton)
      inter_subset_left
  obtain ⟨k, hk, hcount⟩ := exists_forall_pairing hU hF hK hKU hr hb
  obtain ⟨y, hy, hyr, hd⟩ := ((frequently_regular hU hF).and_eventually
    ((eventually_mem_set.2 (ball_mem_nhds 0 hr)).and
      (hasZeroDegree_zeroDegree hU hF hc K hKU hK hZ))).exists
  rw [hk η hη hηs, ← hd fun x hx => hy x (hKU hx), hcount y hyr fun x hx => hy x (hKU hx)]

/-- When the zeros are regular the degree is the sum of the signs of the Jacobian at them. -/
theorem zeroDegree_eq_finsum (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
    (hc : IsCompact (U ∩ F ⁻¹' {0}))
    (hreg : ∀ x ∈ U, F x = 0 → (fderiv ℝ F x).det ≠ 0) :
    zeroDegree F U = ∑ᶠ x ∈ U ∩ F ⁻¹' {0}, (SignType.sign (fderiv ℝ F x).det : ℤ) := by
  obtain ⟨K, hK, hZ, hKU⟩ := exists_compact_between hc hU inter_subset_left
  obtain ⟨r, hr, hb⟩ := exists_pos_forall_norm_le (hF.continuousOn.mono hKU) hK
    fun x hx => hZ ⟨hKU hx.1, hx.2⟩
  obtain ⟨O, hO, hpair⟩ := exists_jacobianPairing_eq_signedCount hU hF hK hKU (y := 0)
    fun x hx h => ⟨hZ ⟨hKU hx, h⟩, hreg x (hKU hx) h⟩
  obtain ⟨σ, hσs, hσc, hσd, hσr, hσ1⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (inter_mem hO (closedBall_mem_nhds 0 hr))
  have hσpos : 0 < ∫ a, σ a := Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    hσd.continuous hσc (fun a => (hσr ⟨a, rfl⟩).1) (x := 0) (by simp [hσ1])
  have h := (jacobianPairing_eq_zeroDegree_mul hU hF hK hKU hZ hr hb hσd
    (hσs.trans inter_subset_right)).symm.trans (hpair σ hσd.continuous
      (hσs.trans inter_subset_left))
  rw [show U ∩ F ⁻¹' {0} = K ∩ F ⁻¹' {0} from
    Subset.antisymm (fun x hx => ⟨interior_subset (hZ hx), hx.2⟩) (inter_subset_inter_left _ hKU)]
  exact_mod_cast mul_right_cancel₀ hσpos.ne' h

/-- A map without zeros has degree zero. -/
theorem zeroDegree_eq_zero (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
    (h : ∀ x ∈ U, F x ≠ 0) : zeroDegree F U = 0 := by
  have he : U ∩ F ⁻¹' {0} = ∅ := Set.eq_empty_of_forall_notMem fun x hx => h x hx.1 hx.2
  rw [zeroDegree_eq_finsum hU hF (he ▸ isCompact_empty) fun x hx hx0 => absurd hx0 (h x hx), he,
    finsum_mem_empty]

omit [Fintype ι] in
/-- The degree depends only on the values on the open set. -/
theorem zeroDegree_congr (hU : IsOpen U) (h : EqOn F G U) : zeroDegree F U = zeroDegree G U := by
  have hd : ∀ x ∈ U, fderiv ℝ F x = fderiv ℝ G x := fun x hx =>
    (eventuallyEq_of_mem (hU.mem_nhds hx) h).fderiv_eq
  have hiff : ∀ k, HasZeroDegree F U k ↔ HasZeroDegree G U k := fun k => by
    refine forall₂_congr fun K hKU => ?_
    have hpre : ∀ y, K ∩ F ⁻¹' {y} = K ∩ G ⁻¹' {y} := fun y => Set.ext fun x =>
      and_congr_right fun hx => by simp [h (hKU hx)]
    have hcount : ∀ y, signedCount F K y = signedCount G K y := fun y => by
      rw [signedCount, signedCount, hpre]
      exact finsum_mem_congr rfl fun x hx => by rw [hd x (hKU hx.1)]
    refine imp_congr_right fun _ => imp_congr ?_ (eventually_congr (.of_forall fun y =>
      imp_congr (forall₂_congr fun x hx => by rw [h (hKU hx), hd x (hKU hx)]) (by rw [hcount])))
    rw [show U ∩ F ⁻¹' {0} = U ∩ G ⁻¹' {0} from Set.ext fun x =>
      and_congr_right fun hx => by simp [h hx]]
  unfold zeroDegree
  rw [show HasZeroDegree F U = HasZeroDegree G U from funext fun k => propext (hiff k)]

/-- The degree depends only on the map near its zeros. -/
theorem zeroDegree_mono (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
    (hc : IsCompact (U ∩ F ⁻¹' {0})) (hV : IsOpen V) (hVU : V ⊆ U) (hz : U ∩ F ⁻¹' {0} ⊆ V) :
    zeroDegree F U = zeroDegree F V := by
  have he : V ∩ F ⁻¹' {0} = U ∩ F ⁻¹' {0} :=
    Subset.antisymm (inter_subset_inter_left _ hVU) fun x hx => ⟨hz hx, hx.2⟩
  obtain ⟨K, hK, hZ, hKV⟩ := exists_compact_between hc hV hz
  obtain ⟨y, hy, hu, hv⟩ := ((frequently_regular hU hF).and_eventually
    ((hasZeroDegree_zeroDegree hU hF hc K (hKV.trans hVU) hK hZ).and
      (hasZeroDegree_zeroDegree hV (hF.mono hVU) (he.symm ▸ hc) K hKV hK (he.symm ▸ hZ)))).exists
  have hreg : ∀ x ∈ K, F x = y → (fderiv ℝ F x).det ≠ 0 := fun x hx => hy x (hVU (hKV hx))
  rw [← hu hreg, hv hreg]

/-- The degree is additive. -/
theorem zeroDegree_union (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hF : ContDiffOn ℝ 2 F (U ∪ V)) (hc : IsCompact ((U ∪ V) ∩ F ⁻¹' {0})) :
    zeroDegree F (U ∪ V) = zeroDegree F U + zeroDegree F V := by
  have hsplit : ∀ {A B : Set (ι → ℝ)}, IsOpen B → Disjoint A B →
      IsCompact ((A ∪ B) ∩ F ⁻¹' {0}) → IsCompact (A ∩ F ⁻¹' {0}) := fun {A B} hB hd h => by
    rw [show A ∩ F ⁻¹' {0} = ((A ∪ B) ∩ F ⁻¹' {0}) \ B from Set.ext fun x =>
      ⟨fun hx => ⟨⟨.inl hx.1, hx.2⟩, disjoint_left.1 hd hx.1⟩,
        fun hx => ⟨hx.1.1.resolve_right hx.2, hx.1.2⟩⟩]
    exact h.diff hB
  have hcU := hsplit hV hUV hc
  have hcV := hsplit hU hUV.symm (by rwa [union_comm])
  obtain ⟨K, hK, hZK, hKU⟩ := exists_compact_between hcU hU inter_subset_left
  obtain ⟨L, hL, hZL, hLV⟩ := exists_compact_between hcV hV inter_subset_left
  have hKL : K ∪ L ⊆ U ∪ V := union_subset_union hKU hLV
  have hZ : (U ∪ V) ∩ F ⁻¹' {0} ⊆ interior (K ∪ L) := by
    rintro x ⟨hx | hx, h0⟩
    · exact interior_mono subset_union_left (hZK ⟨hx, h0⟩)
    · exact interior_mono subset_union_right (hZL ⟨hx, h0⟩)
  obtain ⟨y, hy, hu, hv, hw⟩ := ((frequently_regular (hU.union hV) hF).and_eventually
    ((hasZeroDegree_zeroDegree hU (hF.mono subset_union_left) hcU K hKU hK hZK).and
      ((hasZeroDegree_zeroDegree hV (hF.mono subset_union_right) hcV L hLV hL hZL).and
        (hasZeroDegree_zeroDegree (hU.union hV) hF hc _ hKL (hK.union hL) hZ)))).exists
  have hfin : ∀ {A : Set (ι → ℝ)}, IsCompact A → A ⊆ U ∪ V → (A ∩ F ⁻¹' {y}).Finite :=
    fun hA hAs => finite_inter_preimage_of_regular (hU.union hV) hF hA hAs fun x hx => hy x (hAs hx)
  rw [← hw fun x hx => hy x (hKL hx), ← hu fun x hx => hy x (.inl (hKU hx)),
    ← hv fun x hx => hy x (.inr (hLV hx)), signedCount, union_inter_distrib_right,
    finsum_mem_union ((hUV.mono hKU hLV).mono inter_subset_left inter_subset_left)
      (hfin hK (hKU.trans subset_union_left)) (hfin hL (hLV.trans subset_union_right))]
  rfl

/-- The degree is the sum of the degrees on disjoint open sets that hold the zeros. -/
theorem zeroDegree_eq_sum {α : Type*} (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
    (hc : IsCompact (U ∩ F ⁻¹' {0})) (s : Finset α) {W : α → Set (ι → ℝ)}
    (hW : ∀ a ∈ s, IsOpen (W a)) (hWU : ∀ a ∈ s, W a ⊆ U)
    (hd : (s : Set α).PairwiseDisjoint W) (hz : U ∩ F ⁻¹' {0} ⊆ ⋃ a ∈ s, W a) :
    zeroDegree F U = ∑ a ∈ s, zeroDegree F (W a) := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty =>
    rw [Finset.sum_empty, zeroDegree_eq_zero hU hF fun x hx h => by simpa using hz ⟨hx, h⟩]
  | insert a s ha ih =>
    set R := ⋃ b ∈ s, W b with hR
    have hRo : IsOpen R := isOpen_biUnion fun b hb => hW b (Finset.mem_insert_of_mem hb)
    have hWR : Disjoint (W a) R := disjoint_iUnion₂_right.2 fun b hb =>
      hd (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb) fun e => ha (e ▸ hb)
    rw [Finset.set_biUnion_insert, ← hR] at hz
    have hsub : W a ∪ R ⊆ U := union_subset (hWU a (Finset.mem_insert_self a s))
      (iUnion₂_subset fun b hb => hWU b (Finset.mem_insert_of_mem hb))
    have hc' : IsCompact ((W a ∪ R) ∩ F ⁻¹' {0}) := by
      rwa [Subset.antisymm (inter_subset_inter_left _ hsub) fun x hx => ⟨hz hx, hx.2⟩]
    have hcR : IsCompact (R ∩ F ⁻¹' {0}) := by
      rw [show R ∩ F ⁻¹' {0} = ((W a ∪ R) ∩ F ⁻¹' {0}) \ W a from Set.ext fun x =>
        ⟨fun hx => ⟨⟨.inr hx.1, hx.2⟩, disjoint_right.1 hWR hx.1⟩,
          fun hx => ⟨hx.1.1.resolve_left hx.2, hx.1.2⟩⟩]
      exact hc'.diff (hW a (Finset.mem_insert_self a s))
    rw [zeroDegree_mono hU hF hc ((hW a (Finset.mem_insert_self a s)).union hRo) hsub hz,
      zeroDegree_union (hW a (Finset.mem_insert_self a s)) hRo hWR (hF.mono hsub) hc',
      Finset.sum_insert ha,
      ih hRo (hF.mono (subset_union_right.trans hsub)) hcR
        (fun b hb => hW b (Finset.mem_insert_of_mem hb)) (fun b hb => subset_biUnion_of_mem hb)
        (hd.subset (by simp)) inter_subset_left]

/-- The degree does not change in a homotopy with compact set of zeros. -/
theorem zeroDegree_eq_of_homotopy {H : ℝ → (ι → ℝ) → ι → ℝ} {𝒰 : Set (ℝ × (ι → ℝ))}
    (h𝒰 : IsOpen 𝒰) (hH : ContDiffOn ℝ 2 (uncurry H) 𝒰)
    (hc : IsCompact {p | p ∈ 𝒰 ∧ p.1 ∈ Icc (0 : ℝ) 1 ∧ H p.1 p.2 = 0}) :
    zeroDegree (H 0) (Prod.mk 0 ⁻¹' 𝒰) = zeroDegree (H 1) (Prod.mk 1 ⁻¹' 𝒰) := by
  set Z := {p | p ∈ 𝒰 ∧ p.1 ∈ Icc (0 : ℝ) 1 ∧ H p.1 p.2 = 0}
  have hV : ∀ t : ℝ, IsOpen (Prod.mk t ⁻¹' 𝒰) := fun t =>
    h𝒰.preimage (continuous_const.prodMk continuous_id)
  have hHt : ∀ t : ℝ, ContDiffOn ℝ 2 (H t) (Prod.mk t ⁻¹' 𝒰) := fun t =>
    hH.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun x hx => hx
  have hHd : ∀ t x, (t, x) ∈ 𝒰 → fderiv ℝ (H t) x =
      (fderiv ℝ (uncurry H) (t, x)).comp (.inr ℝ ℝ (ι → ℝ)) := fun t x hp =>
    (((hH.differentiableOn (by simp)).differentiableAt (h𝒰.mem_nhds hp)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right t x)).fderiv
  have hzero : ∀ t ∈ Icc (0 : ℝ) 1, IsCompact (Prod.mk t ⁻¹' 𝒰 ∩ H t ⁻¹' {0}) := fun t ht => by
    rw [show Prod.mk t ⁻¹' 𝒰 ∩ H t ⁻¹' {0} = Prod.snd '' (Z ∩ {t} ×ˢ univ) from Set.ext fun x =>
      ⟨fun hx => ⟨(t, x), ⟨⟨hx.1, ht, hx.2⟩, rfl, trivial⟩, rfl⟩,
        fun ⟨⟨s, x'⟩, ⟨⟨h1, _, h3⟩, (hs : s = t), _⟩, he⟩ => by subst hs; subst he; exact ⟨h1, h3⟩⟩]
    exact (hc.inter_right (isClosed_singleton.prod isClosed_univ)).image continuous_snd
  set d : ℝ → ℤ := fun t => zeroDegree (H t) (Prod.mk t ⁻¹' 𝒰) with hd
  suffices hloc : ∀ t₀ ∈ Icc (0 : ℝ) 1, ∀ᶠ t in 𝓝[Icc 0 1] t₀, d t = d t₀ from
    isPreconnected_Icc.constant (f := d) (fun t₀ ht₀ =>
      continuousWithinAt_const.congr_of_eventuallyEq (hloc t₀ ht₀) rfl)
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  intro t₀ ht₀
  obtain ⟨K, hK, hZK, hKU⟩ := exists_compact_between (hzero t₀ ht₀) (hV t₀) inter_subset_left
  obtain ⟨r, hr, hb⟩ := exists_pos_forall_norm_le ((hHt t₀).continuousOn.mono hKU) hK
    fun x hx => hZK ⟨hKU hx.1, hx.2⟩
  have hlt : IsOpen {p | p ∈ 𝒰 ∧ r < ‖H p.1 p.2‖} :=
    hH.continuousOn.norm.isOpen_inter_preimage h𝒰 isOpen_Ioi
  obtain ⟨e, he, hne⟩ : ∃ e > 0, ∀ t ∈ Icc (t₀ - e) (t₀ + e), (∀ x ∈ K, (t, x) ∈ 𝒰) ∧
      (∀ x ∈ K, ‖H t x‖ ≤ 2 * (r / 2) → x ∈ interior K) ∧
      (t ∈ Icc (0 : ℝ) 1 → ∀ x, (t, x) ∈ 𝒰 → H t x = 0 → x ∈ interior K) := by
    have h1 : ∀ᶠ t in 𝓝 t₀, ∀ x ∈ K, (t, x) ∈ 𝒰 :=
      hK.eventually_forall_of_forall_eventually fun x hx => h𝒰.mem_nhds (hKU hx)
    have h2 : ∀ᶠ t in 𝓝 t₀, ∀ x ∈ K \ interior K, r < ‖H t x‖ :=
      (hK.diff isOpen_interior).eventually_forall_of_forall_eventually fun x hx =>
        (show ∀ᶠ p : ℝ × (ι → ℝ) in 𝓝 (t₀, x), p ∈ 𝒰 ∧ r < ‖H p.1 p.2‖ from hlt.mem_nhds
          ⟨hKU hx.1, not_le.1 fun hle => hx.2 (hb x hx.1 (hle.trans (by linarith)))⟩).mono
          fun p hp => hp.2
    have h3 : ∀ᶠ t in 𝓝 t₀, t ∉ Prod.fst '' (Z \ univ ×ˢ interior K) :=
      ((hc.diff (isOpen_univ.prod isOpen_interior)).image continuous_fst).isClosed.isOpen_compl
        |>.mem_nhds fun ⟨⟨s, x⟩, ⟨⟨hx, _, h0⟩, hn⟩, (hs : s = t₀)⟩ => by
          subst hs; exact hn ⟨trivial, hZK ⟨hx, h0⟩⟩
    obtain ⟨e, he, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (h1.and (h2.and h3))
    refine ⟨e, he, fun t ht => ?_⟩
    obtain ⟨ha, hb', hz⟩ := hsub (Real.closedBall_eq_Icc ▸ ht)
    exact ⟨ha, fun x hx hle => by_contra fun hn => not_le.2 (hb' x ⟨hx, hn⟩) (by linarith),
      fun ht01 x hx h0 => by_contra fun hn =>
        hz ⟨(t, x), ⟨⟨hx, ht01, h0⟩, fun h => hn h.2⟩, rfl⟩⟩
  obtain ⟨σ, hσs, hσc, hσd, hσr, hσ1⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (closedBall_mem_nhds (0 : ι → ℝ) (half_pos hr))
  have hσpos : 0 < ∫ a, σ a := Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    hσd.continuous hσc (fun a => (hσr ⟨a, rfl⟩).1) (x := 0) (by simp [hσ1])
  have hval : ∀ t ∈ Icc (t₀ - e) (t₀ + e) ∩ Icc (0 : ℝ) 1,
      (d t : ℝ) = jacobianPairing (H t) K σ / ∫ a, σ a := fun t ⟨ht, ht01⟩ => by
    rw [eq_div_iff hσpos.ne']
    exact (jacobianPairing_eq_zeroDegree_mul (hV t) (hHt t) hK (hne t ht).1
      (fun x hx => (hne t ht).2.2 ht01 x hx.1 hx.2) (half_pos hr) (hne t ht).2.1 hσd hσs).symm
  have hcont : ContinuousOn (fun t => jacobianPairing (H t) K σ) (Icc (t₀ - e) (t₀ + e)) := by
    set g : ℝ × (ι → ℝ) → ℝ :=
      fun p => ((fderiv ℝ (uncurry H) p).comp (.inr ℝ ℝ (ι → ℝ))).det * σ (H p.1 p.2) with hg
    have hgc : ContinuousOn g (Icc (t₀ - e) (t₀ + e) ×ˢ K) := by
      refine ((ContinuousLinearMap.continuous_det.comp_continuousOn
        ((hH.continuousOn_fderiv_of_isOpen h𝒰 (by simp)).clm_comp continuousOn_const)).mul
          (hσd.continuous.comp_continuousOn hH.continuousOn)).mono ?_
      exact fun p hp => (hne p.1 hp.1).1 p.2 hp.2
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hgc
    refine ContinuousOn.congr (f := fun t => ∫ x in K, g (t, x)) ?_ fun t ht => ?_
    · exact MeasureTheory.continuousOn_of_dominated (bound := fun _ => M)
        (fun s hs => (hgc.comp (continuousOn_const.prodMk continuousOn_id)
          fun x hx => ⟨hs, hx⟩).aestronglyMeasurable hK.measurableSet)
        (fun s hs => (ae_restrict_iff' hK.measurableSet).2
          (.of_forall fun x hx => hM (s, x) ⟨hs, hx⟩))
        (integrableOn_const hK.measure_lt_top.ne) ((ae_restrict_iff' hK.measurableSet).2
          (.of_forall fun x hx => hgc.comp (continuousOn_id.prodMk continuousOn_const)
            fun s hs => ⟨hs, hx⟩))
    · exact setIntegral_congr_fun hK.measurableSet fun x hx => by
        simp only [hg, ← hHd t x ((hne t ht).1 x hx)]
  have ht₀' : t₀ ∈ Icc (t₀ - e) (t₀ + e) := ⟨by linarith, by linarith⟩
  have hk : ContinuousWithinAt (fun t => (d t : ℝ))
      (Icc (t₀ - e) (t₀ + e) ∩ Icc 0 1) t₀ :=
    (((hcont.mono inter_subset_left).div_const _).congr hval) t₀ ⟨ht₀', ht₀⟩
  rw [ContinuousWithinAt, nhdsWithin_inter_of_mem
    (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)))] at hk
  filter_upwards [hk.eventually (ball_mem_nhds _ one_pos)] with t ht
  rw [Real.dist_eq] at ht
  exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 (by exact_mod_cast ht))

/-- The degree does not change in a homotopy on a fixed open set with compact set of zeros. -/
theorem zeroDegree_eq_of_homotopy_of_prod {H : ℝ → (ι → ℝ) → ι → ℝ} {T : Set ℝ} (hT : IsOpen T)
    (h01 : Icc 0 1 ⊆ T) (hU : IsOpen U) (hH : ContDiffOn ℝ 2 (uncurry H) (T ×ˢ U))
    (hc : IsCompact {p : ℝ × (ι → ℝ) | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ U ∧ H p.1 p.2 = 0}) :
    zeroDegree (H 0) U = zeroDegree (H 1) U := by
  have h := zeroDegree_eq_of_homotopy (hT.prod hU) hH (by
    convert hc using 1
    ext p
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1.2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h01 h1, h2⟩, h1, h3⟩⟩)
  rwa [mk_preimage_prod_right (h01 (left_mem_Icc.2 zero_le_one)),
    mk_preimage_prod_right (h01 (right_mem_Icc.2 zero_le_one))] at h

/-- A change of coordinates multiplies the degree by the sign of its Jacobian. -/
theorem zeroDegree_comp (e : OpenPartialHomeomorph (ι → ℝ) (ι → ℝ))
    (he : ContDiffOn ℝ 2 e e.source) {s : SignType} (hs : s ≠ 0)
    (hdet : ∀ x ∈ e.source, SignType.sign (fderiv ℝ e x).det = s)
    (hF : ContDiffOn ℝ 2 F e.target) (hc : IsCompact (e.target ∩ F ⁻¹' {0})) :
    zeroDegree (F ∘ e) e.source = s * zeroDegree F e.target := by
  have hcomp : ∀ x ∈ e.source,
      (fderiv ℝ (F ∘ e) x).det = (fderiv ℝ F (e x)).det * (fderiv ℝ e x).det := fun x hx => by
    rw [fderiv_comp x
      ((hF.differentiableOn (by simp)).differentiableAt (e.open_target.mem_nhds (e.map_source hx)))
      ((he.differentiableOn (by simp)).differentiableAt (e.open_source.mem_nhds hx))]
    exact LinearMap.det_comp _ _
  obtain ⟨K, hK, hZ, hKU⟩ := exists_compact_between hc e.open_target inter_subset_left
  have hc' : IsCompact (e.source ∩ (F ∘ e) ⁻¹' {0}) := by
    rw [show e.source ∩ (F ∘ e) ⁻¹' {0} = e.symm '' (e.target ∩ F ⁻¹' {0}) from Set.ext fun x =>
      ⟨fun hx => ⟨e x, ⟨e.map_source hx.1, hx.2⟩, e.left_inv hx.1⟩, fun ⟨z, hz, hzx⟩ =>
        hzx ▸ ⟨e.map_target hz.1, (congrArg F (e.right_inv hz.1)).trans hz.2⟩⟩]
    exact hc.image_of_continuousOn (e.continuousOn_symm.mono inter_subset_left)
  have hK' : IsCompact (e.symm '' K) := hK.image_of_continuousOn (e.continuousOn_symm.mono hKU)
  have hKs : e.symm '' K ⊆ e.source := image_subset_iff.2 fun x hx => e.map_target (hKU hx)
  have hZ' : e.source ∩ (F ∘ e) ⁻¹' {0} ⊆ interior (e.symm '' K) := fun x hx => by
    refine interior_maximal ?_ (e.symm.isOpen_image_of_subset_source isOpen_interior
      (interior_subset.trans hKU)) ⟨e x, hZ ⟨e.map_source hx.1, hx.2⟩, e.left_inv hx.1⟩
    exact image_mono interior_subset
  obtain ⟨y, hy, h1, h2⟩ := ((frequently_regular e.open_target hF).and_eventually
    ((hasZeroDegree_zeroDegree e.open_source (hF.comp he e.mapsTo) hc' _ hKs hK' hZ').and
      (hasZeroDegree_zeroDegree e.open_target hF hc K hKU hK hZ))).exists
  have hfin := finite_inter_preimage_of_regular e.open_target hF hK hKU (y := y) fun x hx =>
    hy x (hKU hx)
  rw [← h1 fun x hx h => by
      rw [hcomp x (hKs hx)]
      refine mul_ne_zero (hy _ (e.map_source (hKs hx)) h) fun h0 => hs ?_
      rw [← hdet x (hKs hx), h0, sign_zero],
    ← h2 fun x hx => hy x (hKU hx), signedCount, signedCount,
    show e.symm '' K ∩ (F ∘ e) ⁻¹' {y} = e.symm '' (K ∩ F ⁻¹' {y}) from Set.ext fun x =>
      ⟨fun ⟨⟨z, hz, hzx⟩, hxy⟩ => ⟨z, ⟨hz, by
          subst hzx; simpa [e.right_inv (hKU hz)] using hxy⟩, hzx⟩,
        fun ⟨z, ⟨hz, hzy⟩, hzx⟩ => ⟨⟨z, hz, hzx⟩, by
          subst hzx; simpa [e.right_inv (hKU hz)] using hzy⟩⟩,
    finsum_mem_image (e.symm.injOn.mono (inter_subset_left.trans hKU)),
    finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [hfin.mem_toFinset] at hz
  rw [hcomp _ (e.map_target (hKU hz.1)), e.right_inv (hKU hz.1), sign_mul,
    hdet _ (e.map_target (hKU hz.1))]
  push_cast
  ring

/-- Composition with a linear automorphism of the values multiplies the degree by the sign of its
determinant. -/
theorem zeroDegree_linear_comp (L : (ι → ℝ) ≃L[ℝ] ι → ℝ) (hU : IsOpen U)
    (hF : ContDiffOn ℝ 2 F U) (hc : IsCompact (U ∩ F ⁻¹' {0})) :
    zeroDegree (L ∘ F) U =
      SignType.sign (L : (ι → ℝ) →L[ℝ] ι → ℝ).det * zeroDegree F U := by
  have hLF : ContDiffOn ℝ 2 (L ∘ F) U := L.contDiff.comp_contDiffOn hF
  have hz : U ∩ (L ∘ F) ⁻¹' {0} = U ∩ F ⁻¹' {0} := by ext x; simp
  have hdet : ∀ x ∈ U,
      (fderiv ℝ (L ∘ F) x).det = (L : (ι → ℝ) →L[ℝ] ι → ℝ).det * (fderiv ℝ F x).det :=
        fun x hx => by
    rw [L.comp_fderiv]
    exact LinearMap.det_comp _ _
  have hL : (L : (ι → ℝ) →L[ℝ] ι → ℝ).det ≠ 0 := L.toLinearEquiv.isUnit_det'.ne_zero
  obtain ⟨K, hK, hZ, hKU⟩ := exists_compact_between hc hU inter_subset_left
  obtain ⟨y, hy, h1, h2⟩ := ((frequently_regular hU hF).and_eventually
    (((L.continuous.tendsto' 0 0 (map_zero L)).eventually
      (hasZeroDegree_zeroDegree hU hLF (hz ▸ hc) K hKU hK (hz ▸ hZ))).and
      (hasZeroDegree_zeroDegree hU hF hc K hKU hK hZ))).exists
  have hfin := finite_inter_preimage_of_regular hU hF hK hKU (y := y) fun x hx => hy x (hKU hx)
  rw [← h1 fun x hx h => by
      rw [hdet x (hKU hx)]; exact mul_ne_zero hL (hy x (hKU hx) (L.injective h)),
    ← h2 fun x hx => hy x (hKU hx), signedCount, signedCount,
    show K ∩ (L ∘ F) ⁻¹' {L y} = K ∩ F ⁻¹' {y} by ext x; simp,
    finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [hfin.mem_toFinset] at hx
  rw [hdet x (hKU hx.1), sign_mul, SignType.coe_mul]

end Canon

end
