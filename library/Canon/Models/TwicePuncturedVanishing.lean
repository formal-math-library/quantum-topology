import Canon.Models.EulerCharContractible
import Canon.Models.MayerVietorisR
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

noncomputable section

open CategoryTheory Limits Set Topology AlgebraicTopology SmallChains

namespace EulerCharModels

variable (R : Type) [CommRing R]

section Convex

/-- A subset `s ⊆ ℂ` that is contractible whenever it is nonempty has `H_{k+1}(s; R) = 0` for
every `k`. -/
theorem cyclesBoundR_of_nonempty_contractible {s : Set ℂ}
    (h : s.Nonempty → ContractibleSpace s) (k : ℕ) : CyclesBoundR R s k := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · have : TotallyDisconnectedSpace ↥(∅ : Set ℂ) :=
      ⟨fun _ _ _ => Set.subsingleton_of_subsingleton⟩
    exact cyclesBoundR_iff.2 (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{0} R) (k + 1) (ModuleCat.of R R) (TopCat.of ↥(∅ : Set ℂ)) k.succ_ne_zero)
  · have := h hne
    exact cyclesBoundR_of_contractible R s k

/-- A star-convex subset `s ⊆ ℂ` has `H_{k+1}(s; R) = 0` for every `k`. -/
theorem cyclesBoundR_of_starConvex {s : Set ℂ} {x : ℂ} (h : StarConvex ℝ x s) (k : ℕ) :
    CyclesBoundR R s k :=
  cyclesBoundR_of_nonempty_contractible R h.contractibleSpace k

/-- A convex subset `s ⊆ ℂ`, empty or not, has `H_{k+1}(s; R) = 0` for every `k`. -/
theorem cyclesBoundR_of_convex {s : Set ℂ} (h : Convex ℝ s) (k : ℕ) : CyclesBoundR R s k :=
  cyclesBoundR_of_nonempty_contractible R h.contractibleSpace k

/-- The slit set `{z ∈ C | s (z - c) ∉ (-∞, 0]}`: the set `C` cut along the ray from `c` in
direction `-s⁻¹`. -/
def slitSet (C : Set ℂ) (c s : ℂ) : Set ℂ := {z | z ∈ C ∧ s * (z - c) ∈ Complex.slitPlane}

/-- For `C` convex, `s * s = 1`, `ε > 0` and `c + s ε ∈ C`, the slit set `slitSet C c s` is
star-convex about `c + s ε`. -/
theorem starConvex_slitSet {C : Set ℂ} (hC : Convex ℝ C) {c s : ℂ} (hs : s * s = 1) {ε : ℝ}
    (hε : 0 < ε) (hp : c + s * ε ∈ C) : StarConvex ℝ (c + s * ε) (slitSet C c s) := by
  intro y hy a b ha hb hab
  refine ⟨hC hp hy.1 ha hb hab, ?_⟩
  have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
  have key : s * (a • (c + s * ε) + b • y - c) = a • (ε : ℂ) + b • (s * (y - c)) := by
    simp only [Complex.real_smul]
    linear_combination (s * c) * hab' + (a * ε : ℂ) * hs
  rw [key]
  exact Complex.starConvex_ofReal_slitPlane hε hy.2 ha hb hab

/-- A slit set of an open set is open. -/
theorem isOpen_slitSet {C : Set ℂ} (hC : IsOpen C) (c s : ℂ) : IsOpen (slitSet C c s) :=
  hC.inter (Complex.isOpen_slitPlane.preimage (by fun_prop))

/-- `w` or `-w` lies in the slit plane iff `w ≠ 0`. -/
theorem mem_slitPlane_or_neg_iff (w : ℂ) :
    w ∈ Complex.slitPlane ∨ -1 * w ∈ Complex.slitPlane ↔ w ≠ 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with h | h
    · exact Complex.slitPlane_ne_zero h
    · exact fun hw => Complex.slitPlane_ne_zero h (by rw [hw, mul_zero])
  · rw [neg_one_mul]
    exact Complex.mem_slitPlane_or_neg_mem_slitPlane h

/-- Both `w` and `-w` lie in the slit plane iff `w` is not real. -/
theorem mem_slitPlane_and_neg_iff (w : ℂ) :
    w ∈ Complex.slitPlane ∧ -1 * w ∈ Complex.slitPlane ↔ w.im ≠ 0 := by
  rw [neg_one_mul, Complex.mem_slitPlane_iff, Complex.mem_slitPlane_iff, Complex.neg_re,
    Complex.neg_im, neg_ne_zero]
  constructor
  · rintro ⟨h1 | h1, h2 | h2⟩
    · linarith
    all_goals assumption
  · intro h
    exact ⟨Or.inr h, Or.inr h⟩

/-- `H_{k+2}(C ∖ {c}; R) = 0` for a convex open set `C ⊆ ℂ` and a point `c ∈ C`: every
singular `(k + 2)`-cycle of `C ∖ {c}` with coefficients in `R` bounds. -/
theorem cyclesBoundR_convex_diff_point {C : Set ℂ} (hC : Convex ℝ C) (ho : IsOpen C) {c : ℂ}
    (hc : c ∈ C) (k : ℕ) : CyclesBoundR R ↥(C \ {c}) (k + 1) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 ho c hc
  have hmem (s : ℂ) (hs : ‖s‖ = 1) : c + s * ((r / 2 : ℝ) : ℂ) ∈ C := by
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, hs, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have hA := cyclesBoundR_of_starConvex R (starConvex_slitSet hC (one_mul 1) (half_pos hr)
    (hmem 1 norm_one)) (k + 1)
  have hB := cyclesBoundR_of_starConvex R (starConvex_slitSet hC (by norm_num) (half_pos hr)
    (hmem (-1) (by rw [norm_neg, norm_one]))) (k + 1)
  have hu : C \ {c} = slitSet C c 1 ∪ slitSet C c (-1) := by
    ext z
    simp only [slitSet, mem_sdiff, mem_singleton_iff, mem_union, mem_ofPred_eq, one_mul,
      ← and_or_left, mem_slitPlane_or_neg_iff, sub_ne_zero]
  have hi : slitSet C c 1 ∩ slitSet C c (-1) = C ∩ {z | c.im < z.im} ∪ C ∩ {z | z.im < c.im} := by
    ext z
    simp only [slitSet, mem_inter_iff, mem_union, mem_ofPred_eq, one_mul, ← and_or_left]
    rw [and_and_and_comm, and_self, mem_slitPlane_and_neg_iff, Complex.sub_im, ne_eq,
      sub_eq_zero, ← ne_eq, ne_comm, ne_iff_lt_or_gt, or_comm]
  have hd : C ∩ {z | c.im < z.im} ∩ (C ∩ {z | z.im < c.im}) = ∅ :=
    eq_empty_of_forall_notMem fun z hz =>
    lt_asymm (show c.im < z.im from hz.1.2) (show z.im < c.im from hz.2.2)
  refine (cyclesBoundR_union_succ (isOpen_slitSet ho c 1) (isOpen_slitSet ho c (-1)) hA hB
    ?_).of_homeomorph (Homeomorph.setCongr hu)
  exact (cyclesBoundR_union_disjoint
    (ho.inter (isOpen_lt continuous_const Complex.continuous_im))
    (ho.inter (isOpen_lt Complex.continuous_im continuous_const)) hd
    (cyclesBoundR_of_convex R (hC.inter (convex_halfSpace_im_gt _)) k)
    (cyclesBoundR_of_convex R (hC.inter (convex_halfSpace_im_lt _)) k)
    ).of_homeomorph (Homeomorph.setCongr hi)

end Convex

section TwicePunctured

/-- The twice-punctured plane `ℂ ∖ {-1, 1}`, as a set. -/
def twicePuncturedSet : Set ℂ := {z | z ≠ -1 ∧ z ≠ 1}

/-- `H_{k+2}(ℂ ∖ {-1, 1}; R) = 0`: every singular `(k + 2)`-cycle of the twice-punctured plane
with coefficients in `R` bounds. -/
theorem cyclesBoundR_twicePuncturedSet (k : ℕ) : CyclesBoundR R ↥twicePuncturedSet (k + 1) := by
  have hU := cyclesBoundR_convex_diff_point R (convex_halfSpace_re_lt (1 / 2))
    (isOpen_lt Complex.continuous_re continuous_const) (c := -1)
    (show (-1 : ℂ).re < 1 / 2 by norm_num) k
  have hV := cyclesBoundR_convex_diff_point R (convex_halfSpace_re_gt (-1 / 2))
    (isOpen_lt continuous_const Complex.continuous_re) (c := 1)
    (show -1 / 2 < (1 : ℂ).re by norm_num) k
  have hi : ({z : ℂ | z.re < 1 / 2} \ {-1}) ∩ ({z : ℂ | -1 / 2 < z.re} \ {1}) =
      {z : ℂ | z.re < 1 / 2} ∩ {z : ℂ | -1 / 2 < z.re} := by
    ext z
    simp only [mem_inter_iff, mem_sdiff, mem_singleton_iff, mem_ofPred_eq]
    refine ⟨fun h => ⟨h.1.1, h.2.1⟩, fun h => ⟨⟨h.1, fun hz => ?_⟩, h.2, fun hz => ?_⟩⟩
    · have := h.2
      rw [hz] at this
      norm_num at this
    · have := h.1
      rw [hz] at this
      norm_num at this
  have hu : ({z : ℂ | z.re < 1 / 2} \ {-1}) ∪ ({z : ℂ | -1 / 2 < z.re} \ {1}) =
      twicePuncturedSet := by
    ext z
    simp only [twicePuncturedSet, mem_union, mem_sdiff, mem_singleton_iff, mem_ofPred_eq]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · refine ⟨h2, fun hz => ?_⟩
        rw [hz] at h1
        norm_num at h1
      · refine ⟨fun hz => ?_, h2⟩
        rw [hz] at h1
        norm_num at h1
    · rintro ⟨h1, h2⟩
      by_cases h : z.re < 1 / 2
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr ⟨by linarith, h2⟩
  refine (cyclesBoundR_union_succ
    ((isOpen_lt Complex.continuous_re continuous_const).sdiff isClosed_singleton)
    ((isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton) hU hV
    ((cyclesBoundR_of_convex R ((convex_halfSpace_re_lt _).inter (convex_halfSpace_re_gt _))
      k).of_homeomorph (Homeomorph.setCongr hi))).of_homeomorph (Homeomorph.setCongr hu.symm)

/-- `H_{k+2}(ℂ ∖ {-1, 1}; R) = 0` for the subtype `{z : ℂ // z ≠ -1 ∧ z ≠ 1}`. -/
theorem cyclesBoundR_twicePunctured (k : ℕ) :
    CyclesBoundR R {z : ℂ // z ≠ -1 ∧ z ≠ 1} (k + 1) :=
  cyclesBoundR_twicePuncturedSet R k

/-- If `H_{j+2}(X; ℚ) = 0` for every `j` (as `CyclesBoundR ℚ X (j + 1)`), then `H_k(X; ℚ) = 0`
for every `k ≥ 2`. -/
theorem isZero_HR_of_cyclesBoundR {X : Type} [TopologicalSpace X]
    (h : ∀ j, CyclesBoundR ℚ X (j + 1)) (k : ℕ) (hk : 2 ≤ k) : IsZero (HR k X) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  exact cyclesBoundR_iff.1 (h j)

/-- `H_k(ℂ ∖ {-1, 1}; ℚ) = 0` for every `k ≥ 2` (the set `twicePuncturedSet`). -/
theorem isZero_HR_twicePuncturedSet (k : ℕ) (hk : 2 ≤ k) : IsZero (HR k ↥twicePuncturedSet) :=
  isZero_HR_of_cyclesBoundR (cyclesBoundR_twicePuncturedSet ℚ) k hk

/-- `H_k(ℂ ∖ {-1, 1}; ℚ) = 0` for every `k ≥ 2` (the subtype `{z : ℂ // z ≠ -1 ∧ z ≠ 1}`). -/
theorem isZero_HR_twicePunctured (k : ℕ) (hk : 2 ≤ k) :
    IsZero (HR k {z : ℂ // z ≠ -1 ∧ z ≠ 1}) :=
  isZero_HR_of_cyclesBoundR (cyclesBoundR_twicePunctured ℚ) k hk

/-- `H_k(ℂ ∖ {-1, 1}; ULift ℚ) = 0` for every `k ≥ 2` (the set `twicePuncturedSet`), with the
coefficients read by `eulerChar`. -/
theorem isZero_HQ_twicePuncturedSet (k : ℕ) (hk : 2 ≤ k) : IsZero (HQ k ↥twicePuncturedSet) :=
  (isZero_HQ_iff k _).2 (isZero_HR_twicePuncturedSet k hk)

/-- `H_k(ℂ ∖ {-1, 1}; ULift ℚ) = 0` for every `k ≥ 2` (the subtype), with the coefficients read
by `eulerChar`. -/
theorem isZero_HQ_twicePunctured (k : ℕ) (hk : 2 ≤ k) :
    IsZero (HQ k {z : ℂ // z ≠ -1 ∧ z ≠ 1}) :=
  (isZero_HQ_iff k _).2 (isZero_HR_twicePunctured k hk)

/-- `ℂ ∖ {-1, 1}` is path connected (as a subset of `ℂ`). -/
theorem isPathConnected_twicePuncturedSet : IsPathConnected twicePuncturedSet := by
  have h : twicePuncturedSet = ({-1, 1} : Set ℂ)ᶜ := by
    ext z
    simp only [twicePuncturedSet, mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or,
      mem_ofPred_eq]
  rw [h]
  refine Set.Countable.isPathConnected_compl_of_one_lt_rank ?_
    ((countable_singleton 1).insert (-1))
  rw [Complex.rank_real_complex]
  norm_num

/-- `ℂ ∖ {-1, 1}` (the set `twicePuncturedSet`) is a path-connected space. -/
instance pathConnectedSpace_twicePuncturedSet : PathConnectedSpace ↥twicePuncturedSet :=
  isPathConnected_iff_pathConnectedSpace.1 isPathConnected_twicePuncturedSet

/-- `ℂ ∖ {-1, 1}` (the subtype `{z : ℂ // z ≠ -1 ∧ z ≠ 1}`) is a path-connected space. -/
instance pathConnectedSpace_twicePunctured : PathConnectedSpace {z : ℂ // z ≠ -1 ∧ z ≠ 1} :=
  pathConnectedSpace_twicePuncturedSet

/-- The Euler characteristic of `ℂ ∖ {-1, 1}` is `1 - dim_ℚ H₁(ℂ ∖ {-1, 1}; ℚ)`. -/
theorem eulerChar_twicePunctured_eq :
    eulerChar {z : ℂ // z ≠ -1 ∧ z ≠ 1} =
      1 - (Module.finrank ℚ (FirstHomology.H1 ℚ {z : ℂ // z ≠ -1 ∧ z ≠ 1}) : ℤ) :=
  eulerChar_eq_one_sub_finrank_H1 _ isZero_HR_twicePunctured

/-- The Euler characteristic of `ℂ ∖ {-1, 1}` (the set `twicePuncturedSet`) is
`1 - dim_ℚ H₁(ℂ ∖ {-1, 1}; ℚ)`. -/
theorem eulerChar_twicePuncturedSet_eq :
    eulerChar ↥twicePuncturedSet =
      1 - (Module.finrank ℚ (FirstHomology.H1 ℚ ↥twicePuncturedSet) : ℤ) :=
  eulerChar_eq_one_sub_finrank_H1 _ isZero_HR_twicePuncturedSet

end TwicePunctured

section Circle

/-- A retract has no more homology than the space it is a retract of: if `r ∘ i = id` and
`H_k(Y; ℚ) = 0`, then `H_k(X; ℚ) = 0`. -/
theorem isZero_HR_of_retract {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (i : C(X, Y)) (r : C(Y, X)) (h : r.comp i = ContinuousMap.id X) {k : ℕ}
    (hY : IsZero (HR k Y)) : IsZero (HR k X) := by
  let F := (singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)
  have hc : 𝟙 (TopCat.of X) = TopCat.ofHom i ≫ TopCat.ofHom r := by
    rw [← TopCat.ofHom_comp, h, TopCat.ofHom_id]
  have h0 : F.map (𝟙 (TopCat.of X)) = 0 := by
    rw [hc, F.map_comp, hY.eq_of_tgt (F.map (TopCat.ofHom i)) 0, zero_comp]
  rw [F.map_id] at h0
  exact (IsZero.iff_id_eq_zero _).2 h0

/-- The inclusion of the unit circle into `ℂ ∖ 0`. -/
def circleToPunctured : C(Circle, ↥({0}ᶜ : Set ℂ)) where
  toFun z := ⟨z, Circle.coe_ne_zero z⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- The radial retraction `z ↦ z / |z|` of `ℂ ∖ 0` onto the unit circle. -/
def puncturedToCircle : C(↥({0}ᶜ : Set ℂ), Circle) where
  toFun z := ⟨(z : ℂ) / (‖(z : ℂ)‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 z.2)])⟩
  continuous_toFun := (continuous_subtype_val.div
    (Complex.continuous_ofReal.comp continuous_subtype_val.norm) fun z =>
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 z.2)).subtype_mk _

/-- The radial retraction restricts to the identity on the unit circle. -/
theorem puncturedToCircle_comp_circleToPunctured :
    puncturedToCircle.comp circleToPunctured = ContinuousMap.id Circle := by
  ext z
  change (z : ℂ) / (‖(z : ℂ)‖ : ℂ) = z
  rw [Circle.norm_coe, Complex.ofReal_one, div_one]

/-- `H_k(S¹; ℚ) = 0` for every `k ≥ 2`. -/
theorem isZero_HR_circle (k : ℕ) (hk : 2 ≤ k) : IsZero (HR k Circle) :=
  isZero_HR_of_retract circleToPunctured puncturedToCircle
    puncturedToCircle_comp_circleToPunctured
    (isZero_HR_of_cyclesBoundR (cyclesBoundR_puncturedPlane ℚ) k hk)

/-- The circle has Euler characteristic `0`. -/
theorem eulerChar_circle : eulerChar Circle = 0 :=
  eulerChar_circle_of_isZero isZero_HR_circle

end Circle

end EulerCharModels
