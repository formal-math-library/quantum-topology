import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.WeightedCoefficients
import Canon.Lemmas.SatakeTheory.VacuumChart.DualFrame
import Canon.Lemmas.SatakeTheory.VacuumChart.Grading

/-!
# The symbols of a dual frame

The symbols of the vertical fields of a dual frame are the coordinates of weights that are not
positive, up to smaller terms, and together with the vacuum conditions they cut out the origin.

## Main results

* `DerivedGeometry.ClassicalPrestack.SliceChart.IsDualFrame.exists_matrix`
* `DerivedGeometry.ClassicalPrestack.SliceChart.IsDualFrame.map_coord_eq_zero`
-/

noncomputable section

universe u

open TensorProduct MvPolynomial

/-- The identity behind the symbols of a dual frame. -/
theorem sum_mul_eq_add_sum {A B ι : Type*} [CommRing A] [CommRing B] [Fintype ι] [DecidableEq ι]
    (φ : A →+* B) {p : ι → Prop} [DecidablePred p] {X σ : ι → B} {x c f r : ι → A} {t : ι → ι → A}
    {i : ι} (hσ : ∀ j, p j → σ j = X j - φ (c j)) (hσ' : ∀ j, ¬p j → σ j = φ (x j)) (hi : ¬p i)
    (h0 : ∀ j, p j → r j = 0 ∧ ∀ l, t l j = 0) (hc : ∀ j, ¬p j → c j = 0)
    (hr : ∑ j, r j * x j = ∑ l, c l * f l)
    (ht : ∀ l, ∑ j, t l j * x j = if p l then 0 else f l) :
    ∑ l, φ (f l) * X l = σ i + ∑ j, σ j * (if p j then φ (f j) else
      φ (r j - if i = j then 1 else 0) + ∑ l, φ (t l j) * X l) := by
  have h1 (j) : σ j * (if p j then φ (f j) else
      φ (r j - if i = j then 1 else 0) + ∑ l, φ (t l j) * X l) =
      (if p j then φ (f j) else 0) * X j - φ (c j * f j) + φ (r j * x j) -
        (if i = j then φ (x j) else 0) + ∑ l, φ (t l j * x j) * X l := by
    by_cases hj : p j
    · rw [hσ j hj, if_pos hj, if_pos hj, (h0 j hj).1, if_neg (by rintro rfl; exact hi hj), map_mul]
      simp only [(h0 j hj).2, zero_mul, map_zero, Finset.sum_const_zero]
      ring
    · rw [hσ' j hj, if_neg hj, if_neg hj, hc j hj, zero_mul, zero_mul, map_zero, sub_zero, zero_add,
        mul_add, Finset.mul_sum, map_mul]
      congr 1
      · split_ifs <;> simp [mul_sub, mul_comm]
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [map_mul]
        ring
  have h2 : ∑ j, ∑ l, φ (t l j * x j) * X l = ∑ l, φ (if p l then 0 else f l) * X l := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [← Finset.sum_mul, ← map_sum, ht]
  have h3 : ∑ l, φ (f l) * X l = ∑ l, (if p l then φ (f l) else 0) * X l +
      ∑ l, φ (if p l then 0 else f l) * X l := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun j _ ↦ h1 j, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, h2, h3, ← map_sum, ← map_sum, hr,
    Finset.sum_ite_eq, if_pos (Finset.mem_univ i), hσ' i hi]
  ring

section Polynomials

variable {k A R ι : Type*} [Field k] [CommRing A] [Algebra k A] [CommRing R] [Algebra k R]
  {π : A →ₐ[k] R} {x : ι → A} {p : ι → Prop}
  (hb : Function.Bijective (aeval (R := k) fun i : {i // p i} ↦ π (x i)))

include hb

/-- If some elements of an algebra go to independent generators and the others to zero, then they
all vanish at a point. -/
theorem exists_algHom_eq_zero (h0 : ∀ i, ¬p i → π (x i) = 0) :
    ∃ ε : A →ₐ[k] k, ∀ i, ε (x i) = 0 := by
  let e := AlgEquiv.ofBijective _ hb
  let ε₀ : MvPolynomial {i // p i} k →ₐ[k] k := aeval fun _ ↦ 0
  refine ⟨(ε₀.comp e.symm.toAlgHom).comp π, fun i ↦ ?_⟩
  change ε₀ (e.symm (π (x i))) = 0
  by_cases hi : p i
  · have h1 : e.symm (π (x i)) = X ⟨i, hi⟩ := (AlgEquiv.symm_apply_eq _).2
      (aeval_X (fun i : {i // p i} ↦ π (x i)) ⟨i, hi⟩).symm
    rw [h1]
    exact aeval_X _ _
  · rw [h0 i hi, map_zero, map_zero]

/-- If some elements of an algebra go to independent generators, then they generate it up to the
kernel. -/
theorem exists_mem_adjoin_sub_mem_ker (f : A) :
    ∃ g ∈ Algebra.adjoin k (x '' {i | p i}), f - g ∈ RingHom.ker π := by
  obtain ⟨q, hq⟩ := hb.2 (π f)
  refine ⟨aeval (fun i : {i // p i} ↦ x i) q, ?_, ?_⟩
  · refine Algebra.adjoin_mono ?_ ((Algebra.adjoin_range_eq_range_aeval k _).ge ⟨q, rfl⟩)
    rintro _ ⟨i, rfl⟩
    exact ⟨i, i.2, rfl⟩
  · rw [RingHom.mem_ker, map_sub, ← hq, sub_eq_zero]
    exact (DFunLike.congr_fun (comp_aeval (fun i : {i // p i} ↦ x i) π) q).symm

end Polynomials

namespace DerivedGeometry.ClassicalPrestack.SliceChart

variable {k : Type u} [Field k] {Y : ClassicalPrestack k} {a : Y.obj} {n : ℕ} (S : SliceChart Y a n)

/-- The ideal of the affine space in the chart. -/
abbrev sliceIdeal : Ideal (Y.p.obj S.point) :=
  Ideal.span (S.coordinates.coord '' {i | S.weight i ≤ 0})

/-- The ideal of the origin of the chart. -/
abbrev originIdeal : Ideal (Y.p.obj S.point) := Ideal.span (Set.range S.coordinates.coord)

/-- A function of a weight that is not positive lies in the ideal of the affine space, if it
vanishes at the origin. -/
theorem mem_sliceIdeal {m : ℤ} (hm : m ≤ 0) {f : Y.p.obj S.point}
    (hf : f ∈ S.scaling.functionWeight m) (h : m = 0 → f ∈ S.originIdeal) : f ∈ S.sliceIdeal := by
  have hI : S.sliceIdeal.IsHomogeneous S.scaling.functionWeight := Ideal.homogeneous_span _ _ <| by
    rintro _ ⟨i, -, rfl⟩
    exact ⟨_, S.coord_mem i⟩
  obtain ⟨g, hg, hfg⟩ := exists_mem_adjoin_sub_mem_ker S.bijective_aeval f
  have hT : ∀ y ∈ S.coordinates.coord '' {i | 0 < S.weight i}, ∃ l > 0,
      y ∈ S.scaling.functionWeight l := by
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨_, mul_pos S.scale_pos hi, S.coord_mem i⟩
  obtain ⟨c, hc, hc'⟩ := exists_sub_algebraMap_mem hI hT hg (S.ker_slice.le hfg) hm hf
  obtain hm | rfl := hm.lt_or_eq
  · rwa [hc' hm, map_zero, sub_zero] at hc
  obtain ⟨ε, hε⟩ := exists_algHom_eq_zero S.bijective_aeval fun i hi ↦
    S.ker_slice.ge (Ideal.subset_span ⟨i, not_lt.1 hi, rfl⟩)
  have hε' : S.originIdeal ≤ RingHom.ker ε := Ideal.span_le.2 (Set.range_subset_iff.2 hε)
  have h1 : c = 0 := by
    have h2 := hε' (Ideal.span_mono (Set.image_subset_range _ _) hc)
    rw [RingHom.mem_ker, map_sub, hε' (h rfl), zero_sub, neg_eq_zero] at h2
    exact (ε.commutes c).symm.trans h2
  rwa [h1, map_zero, sub_zero] at hc

/-- A homogeneous function in an ideal generated by coordinates has homogeneous coefficients, which
are its derivatives at the origin. -/
theorem exists_sum_coord {m : ℤ} {f : Y.p.obj S.point}
    (hf : f ∈ S.scaling.functionWeight (S.scale * m)) {s : Set (Fin n)}
    (h : f ∈ Ideal.span (S.coordinates.coord '' s)) : ∃ r : Fin n → Y.p.obj S.point,
      (∀ j, r j ∈ S.scaling.functionWeight (S.scale * (m - S.weight j))) ∧ (∀ j ∉ s, r j = 0) ∧
      (∀ j, S.coordinates.deriv j f - r j ∈ S.originIdeal) ∧
      ∑ j, r j * S.coordinates.coord j = f := by
  obtain ⟨r, hr, hr', rfl⟩ := exists_sum_eq_of_mem_span S.coord_mem hf h
  refine ⟨r, fun j ↦ mul_sub S.scale m (S.weight j) ▸ hr j, hr', fun j ↦ ?_, rfl⟩
  have h1 (i) : S.coordinates.deriv j (r i * S.coordinates.coord i) =
      (if j = i then r i else 0) + S.coordinates.deriv j (r i) * S.coordinates.coord i := by
    rw [Derivation.leibniz, CoordinateSystem.deriv_coord, smul_eq_mul, mul_ite, mul_one, mul_zero,
      smul_eq_mul, mul_comm (S.coordinates.coord i)]
  rw [map_sum, Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_add_distrib, Finset.sum_ite_eq,
    if_pos (Finset.mem_univ j), add_sub_cancel_left]
  exact sum_mem fun i _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

variable {S} {c : Fin n → k} {I : Finset (Fin n)}
  {v : Fin n → Derivation k (Y.p.obj S.point) (Y.p.obj S.point)}

namespace IsDualFrame

variable (hv : S.IsDualFrame c I v)

include hv

/-- The form that a vertical field moves the linear form by has the weight of the field. -/
theorem sum_mem_functionWeight (hc : ∀ i, S.weight i ≠ 1 → c i = 0) {i : Fin n} (hi : i ∈ I) :
    ∑ l, c l • v i (S.coordinates.coord l) ∈ S.scaling.functionWeight (S.scale * S.weight i) := by
  refine sum_mem fun l _ ↦ ?_
  by_cases hl : S.weight l = 1
  · have h1 := hv.mem_functionWeight i hi l
    rw [hl, add_sub_cancel_right] at h1
    exact Submodule.smul_mem _ _ h1
  · rw [hc l hl, zero_smul]
    exact zero_mem _

/-- The form that a vertical field moves the linear form by vanishes at the origin. -/
theorem sum_mem_originIdeal {i : Fin n} (hi : i ∈ I) :
    ∑ l, c l • v i (S.coordinates.coord l) ∈ S.originIdeal :=
  sum_mem fun l _ ↦ Submodule.smul_of_tower_mem _ _ (hv.mem_span i hi l)

/-- **The vertical fields and the vacuum conditions** cut out the origin, if there is a field for
each coordinate of positive weight. -/
theorem map_coord_eq_zero (hc : ∀ i, S.weight i ≠ 1 → c i = 0) (hI : ∀ i, 0 < S.weight i → i ∈ I)
    {L : Type*} [Field L] [Algebra k L] (q : Y.p.obj S.point →ₐ[k] L) {η : Fin n → L}
    (hq : ∀ l, S.weight l ≤ 0 → q (S.coordinates.coord l) = 0)
    (hη : ∀ l, 0 < S.weight l → η l = algebraMap k L (c l))
    (h : ∀ i ∈ I, ∑ l, q (v i (S.coordinates.coord l)) * η l = 0) (l : Fin n) :
    q (S.coordinates.coord l) = 0 := by
  have hJ : S.sliceIdeal ≤ RingHom.ker q := Ideal.span_le.2 <| by
    rintro _ ⟨l, hl, rfl⟩
    exact hq l hl
  -- functions of small weights
  have key {m : ℤ} {f : Y.p.obj S.point} (hf : f ∈ S.scaling.functionWeight (S.scale * m))
      (hf' : f ∈ S.originIdeal) (h : ∀ j, S.weight j ≤ m → q (S.coordinates.coord j) = 0 ∨
        S.weight j = m ∧ S.coordinates.deriv j f ∈ S.originIdeal) : q f = 0 := by
    obtain ⟨r, hr, -, hr', h1⟩ := S.exists_sum_coord hf (s := Set.univ) (by rwa [Set.image_univ])
    rw [← h1, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_mul]
    obtain hj | hj := lt_or_ge m (S.weight j)
    · have h0 := mul_neg_of_pos_of_neg S.scale_pos (sub_neg.2 hj)
      rw [hJ (S.mem_sliceIdeal h0.le (hr j) fun h ↦ (h0.ne h).elim), zero_mul]
    obtain hj' | ⟨rfl, hj'⟩ := h j hj
    · rw [hj', mul_zero]
    · rw [hJ (S.mem_sliceIdeal (by rw [sub_self, mul_zero]) (hr j) fun _ ↦
        (Submodule.sub_mem_iff_right _ hj').1 (hr' j)), zero_mul]
  suffices h : ∀ (m : ℕ) (l), S.weight l ≤ m → q (S.coordinates.coord l) = 0 from
    h _ l (Int.self_le_toNat _)
  intro m
  induction m with
  | zero => exact hq
  | succ m ih =>
    intro l hl
    obtain hl' | hl' := le_or_gt (S.weight l) m
    · exact ih l hl'
    have hlw : S.weight l = m + 1 := by push_cast at hl; lia
    have hlI : l ∈ I := hI l (by lia)
    have h1 : q (∑ j, c j • v l (S.coordinates.coord j)) = 0 := by
      refine (map_sum q _ _).trans (Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) (h l hlI))
      obtain hj | hj := lt_or_ge 0 (S.weight j)
      · rw [hη j hj, map_smul, Algebra.smul_def, mul_comm]
      · rw [hc j (by lia), zero_smul, map_zero, key (hv.mem_functionWeight l hlI j)
          (hv.mem_span l hlI j) fun j' hj' ↦ .inl (ih j' (by lia)), zero_mul]
    have h2 := key (f := ∑ j, c j • v l (S.coordinates.coord j) - S.coordinates.coord l)
      (sub_mem (hv.sum_mem_functionWeight hc hlI) (S.coord_mem l))
      (sub_mem (hv.sum_mem_originIdeal hlI) (Ideal.subset_span ⟨l, rfl⟩)) fun j hj ↦ by
        obtain hj' | hj' := le_or_gt (S.weight j) m
        · exact .inl (ih j hj')
        have hjl : S.weight j = S.weight l := by lia
        refine .inr ⟨hjl, ?_⟩
        have h3 := hv.sub_mem_span l hlI j (hI j (by lia)) hjl
        rw [map_sub, CoordinateSystem.deriv_coord]
        simpa only [eq_comm] using h3
    rwa [map_sub, h1, zero_sub, neg_eq_zero] at h2

/-- The values of a vertical field of a weight that is not positive are combinations of the
coordinates, with small coefficients. -/
theorem exists_coefficients (hc : ∀ i, S.weight i ≠ 1 → c i = 0) {i : Fin n} (hi : i ∈ I)
    (hi' : S.weight i ≤ 0) : ∃ (r : Fin n → Y.p.obj S.point) (t : Fin n → Fin n → Y.p.obj S.point),
      (∀ j, 0 < S.weight j → r j = 0 ∧ ∀ l, t l j = 0) ∧
      ∑ j, r j * S.coordinates.coord j = ∑ l, c l • v i (S.coordinates.coord l) ∧
      (∀ l, ∑ j, t l j * S.coordinates.coord j =
        if 0 < S.weight l then 0 else v i (S.coordinates.coord l)) ∧
      ∀ j ∈ I, S.weight i ≤ S.weight j →
        r j - (if i = j then 1 else 0) ∈ S.sliceIdeal ∧ ∀ l, t l j ∈ S.sliceIdeal := by
  have hF := hv.sum_mem_functionWeight hc hi
  have hF' := S.mem_sliceIdeal (mul_nonpos_of_nonneg_of_nonpos S.scale_pos.le hi') hF fun _ ↦
    hv.sum_mem_originIdeal hi
  obtain ⟨r, hr, hr0, hr', h1⟩ := S.exists_sum_coord hF hF'
  have key (l) : ∃ t : Fin n → Y.p.obj S.point, (∀ j, 0 < S.weight j → t j = 0) ∧
      (∑ j, t j * S.coordinates.coord j =
        if 0 < S.weight l then 0 else v i (S.coordinates.coord l)) ∧
      ∀ j, S.weight i ≤ S.weight j → t j ∈ S.sliceIdeal := by
    by_cases hl : 0 < S.weight l
    · exact ⟨0, fun _ _ ↦ rfl, by simp [hl], fun j _ ↦ zero_mem _⟩
    · have h2 := hv.mem_functionWeight i hi l
      have h3 := mul_neg_of_pos_of_neg S.scale_pos (show S.weight i + S.weight l - 1 < 0 by lia)
      obtain ⟨t, ht, ht0, -, h4⟩ :=
        S.exists_sum_coord h2 (S.mem_sliceIdeal h3.le h2 fun h ↦ (h3.ne h).elim)
      refine ⟨t, fun j hj ↦ ht0 j hj.not_ge, by rw [h4, if_neg hl], fun j hj ↦ ?_⟩
      have h5 := mul_neg_of_pos_of_neg S.scale_pos
        (show S.weight i + S.weight l - 1 - S.weight j < 0 by lia)
      exact S.mem_sliceIdeal h5.le (ht j) fun h ↦ (h5.ne h).elim
  choose t ht ht' ht'' using key
  refine ⟨r, t, fun j hj ↦ ⟨hr0 j hj.not_ge, fun l ↦ ht l j hj⟩, h1, ht', fun j hj hij ↦
    ⟨?_, fun l ↦ ht'' l j hij⟩⟩
  obtain hij | hij := hij.lt_or_eq
  · have h2 := mul_neg_of_pos_of_neg S.scale_pos (sub_neg.2 hij)
    rw [if_neg (by rintro rfl; exact lt_irrefl _ hij), sub_zero]
    exact S.mem_sliceIdeal h2.le (hr j) fun h ↦ (h2.ne h).elim
  · have h2 := hr j
    rw [hij, sub_self, mul_zero] at h2
    refine S.mem_sliceIdeal le_rfl (sub_mem h2 ?_) fun _ ↦ ?_
    · split_ifs
      exacts [SetLike.GradedOne.one_mem, zero_mem _]
    · exact sub_sub_sub_cancel_left (if i = j then 1 else 0) (r j)
        (S.coordinates.deriv j (∑ l, c l • v i (S.coordinates.coord l))) ▸
          sub_mem (hv.sub_mem_span i hi j hj hij.symm) (hr' j)

/-- **The symbols of the vertical fields** are the coordinates of weights that are not positive, up
to smaller terms. -/
theorem exists_matrix (hc : ∀ i, S.weight i ≠ 1 → c i = 0) [CharZero k] (K : Type u)
    [CommRing K] [Algebra k K] :
    let W := (S.weightedCoordinates hc).withCoefficients K
    ∃ e : Fin n → Fin n → MvPolynomial (Fin n) (K ⊗[k] Y.p.obj S.point),
      (∀ i ∈ I, S.weight i ≤ 0 → ∀ j ∈ I, S.weight j ≤ 0 → S.weight i ≤ S.weight j →
        e i j ∈ Ideal.span (Set.range W.symbol)) ∧
      ∀ i ∈ I, S.weight i ≤ 0 → ∑ l, C (1 ⊗ₜ v i (S.coordinates.coord l)) * X l =
        W.symbol i + ∑ j, W.symbol j * e i j := by
  intro W
  let φ : Y.p.obj S.point →+* MvPolynomial (Fin n) (K ⊗[k] Y.p.obj S.point) :=
    C.comp (Algebra.TensorProduct.includeRight : Y.p.obj S.point →ₐ[k] _).toRingHom
  have hφ (r : k) : φ (algebraMap k _ r) = C (algebraMap K _ (algebraMap k K r)) :=
    congrArg C (((Algebra.TensorProduct.includeRight : Y.p.obj S.point →ₐ[k] _).commutes r).trans
      (IsScalarTower.algebraMap_apply k K _ r))
  have hσ (j) (hj : 0 < S.weight j) : W.symbol j = X j - φ (algebraMap k _ (c j)) := by
    rw [hφ]
    exact if_pos hj
  have hσ' (j) (hj : ¬0 < S.weight j) : W.symbol j = φ (S.coordinates.coord j) := if_neg hj
  have hJ : S.sliceIdeal ≤ (Ideal.span (Set.range W.symbol)).comap φ := Ideal.span_le.2 <| by
    rintro _ ⟨j, hj, rfl⟩
    exact Ideal.subset_span ⟨j, hσ' j hj.not_gt⟩
  suffices h : ∀ i, ∃ e : Fin n → MvPolynomial (Fin n) (K ⊗[k] Y.p.obj S.point),
      i ∈ I → S.weight i ≤ 0 → (∀ j ∈ I, S.weight j ≤ 0 → S.weight i ≤ S.weight j →
        e j ∈ Ideal.span (Set.range W.symbol)) ∧
      ∑ l, φ (v i (S.coordinates.coord l)) * X l = W.symbol i + ∑ j, W.symbol j * e j by
    choose e he using h
    exact ⟨e, fun i hi hi' ↦ (he i hi hi').1, fun i hi hi' ↦ (he i hi hi').2⟩
  intro i
  by_cases hi : i ∈ I ∧ S.weight i ≤ 0
  swap
  · exact ⟨0, fun h h' ↦ (hi ⟨h, h'⟩).elim⟩
  obtain ⟨r, t, h0, hr, ht, h⟩ := hv.exists_coefficients hc hi.1 hi.2
  refine ⟨fun j ↦ if 0 < S.weight j then φ (v i (S.coordinates.coord j)) else
    φ (r j - if i = j then 1 else 0) + ∑ l, φ (t l j) * X l, fun _ _ ↦ ⟨fun j hj hj' hij ↦ ?_, ?_⟩⟩
  · beta_reduce
    rw [if_neg hj'.not_gt]
    exact add_mem (hJ (h j hj hij).1) (sum_mem fun l _ ↦ Ideal.mul_mem_right _ _
      (hJ ((h j hj hij).2 l)))
  · exact sum_mul_eq_add_sum φ hσ hσ' hi.2.not_gt h0 (fun j hj ↦ by rw [hc j (by lia), map_zero])
      (hr.trans (Finset.sum_congr rfl fun l _ ↦ Algebra.smul_def _ _)) ht

end IsDualFrame

end DerivedGeometry.ClassicalPrestack.SliceChart

end
