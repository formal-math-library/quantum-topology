import Canon.Lemmas.Subfactor.BasicConstruction
import Canon.Lemmas.Subfactor.BasicConstructionOnSpace
import Canon.Lemmas.Subfactor.SubfactorFactor
import Canon.Lemmas.VonNeumann.SimpleFactor

/-!
# The basic construction below a projection

Let `Q ≤ R` be von Neumann algebras on `H`, `R` a factor with a trace `tr`, and `e` a projection of
`R` with `tr (e z) = c tr z` for `z` in `Q`, for a number `c ≠ 0`, and with `R e = Q e`
(`Published5.IsMarkovProjection`). Then `R` is a basic construction, with Jones projection `e`, of
the inclusion in `Q` of the algebra `P` of the elements of `Q` that commute with `e`.

## Main results

* `Published5.IsMarkovProjection.exists_eq_smul_one`: `P` is a factor.
* `Published5.IsMarkovProjection.jonesIndex_eq`, `Published5.IsMarkovProjection.jonesIndex_eq'`: the
  inclusions `P ⊆ Q` and `Q ⊆ R` have the index `c⁻¹`.
* `Published5.IsMarkovProjection.isBasicConstruction`: `R` is a basic construction of `P ⊆ Q`.
-/

namespace Published5

open VonNeumannAlgebra Subfactor

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Let the factor `R` be spanned by the products `x * e * y` with `x`, `y` in `Q`, and let `e`
compress every element of `Q` to an element `y * e` with `y` in `Q` commuting with `e`. Then an
element of `Q` that commutes with `e` and with all elements of this kind is a scalar. -/
theorem exists_eq_smul_one_of_span {Q R : VonNeumannAlgebra H} {e : H →L[ℂ] H} (hQR : Q ≤ R)
    (hR : R.IsFactorB) (heR : e ∈ R)
    (hspan : Submodule.span ℂ {z : H →L[ℂ] H | ∃ x ∈ Q, ∃ y ∈ Q, z = x * e * y} =
      R.toStarSubalgebra.toSubalgebra.toSubmodule)
    (hcomp : ∀ x ∈ Q, ∃ y ∈ Q, e * y = y * e ∧ e * x * e = y * e)
    (hinj : ∀ y ∈ Q, e * y = 0 → y = 0) {z : H →L[ℂ] H} (hz : z ∈ Q)
    (hze : e * z = z * e) (hzP : ∀ y ∈ Q, e * y = y * e → y * z = z * y) :
    ∃ a : ℂ, z = a • (1 : H →L[ℂ] H) := by
  obtain ⟨n, a, b, ha, hb, hab⟩ :=
    BasicConstruction.exists_sum_eq_of_mem_span (A := Q.toStarSubalgebra) (e := e) (z := 1) (by
      have h1 : (1 : H →L[ℂ] H) ∈ R.toStarSubalgebra.toSubalgebra.toSubmodule := one_mem R
      rw [← hspan] at h1
      exact h1)
  -- the element `∑ i, a i * z * e * b i` of `R` commutes with `R`
  set Z : H →L[ℂ] H := ∑ i, a i * (z * e) * b i with hZ
  have hZR : Z ∈ R := sum_mem fun i _ =>
    mul_mem (mul_mem (hQR (ha i)) (mul_mem (hQR hz) heR)) (hQR (hb i))
  have hZl : ∀ x ∈ Q, ∀ y ∈ Q, Z * (x * e * y) = x * (z * e) * y := by
    intro x hx y hy
    have h1 : ∀ i, a i * (z * e) * b i * (x * e * y) = a i * e * b i * (x * (z * e) * y) := by
      intro i
      obtain ⟨w, hw, hwe, hw1⟩ := hcomp _ (mul_mem (hb i) hx)
      calc a i * (z * e) * b i * (x * e * y) = a i * (z * (e * (b i * x) * e)) * y := by
            simp only [mul_assoc]
        _ = a i * (e * (b i * x) * e) * z * y := by
            rw [hw1, ← mul_assoc z, ← hzP w hw hwe, mul_assoc w, ← hze]
            simp only [mul_assoc]
        _ = a i * e * b i * (x * (z * e) * y) := by
            rw [← hze]; simp only [mul_assoc]
    rw [hZ, Finset.sum_mul, Finset.sum_congr rfl fun i _ => h1 i, ← Finset.sum_mul, ← hab, one_mul]
  have hZr : ∀ x ∈ Q, ∀ y ∈ Q, x * e * y * Z = x * (z * e) * y := by
    intro x hx y hy
    have h1 : ∀ i, x * e * y * (a i * (z * e) * b i) = x * (z * e) * y * (a i * e * b i) := by
      intro i
      obtain ⟨w, hw, hwe, hw1⟩ := hcomp _ (mul_mem hy (ha i))
      calc x * e * y * (a i * (z * e) * b i) = x * (e * (y * a i) * e) * z * b i := by
            rw [← hze]; simp only [mul_assoc]
        _ = x * (z * (e * (y * a i) * e)) * b i := by
            rw [hw1, ← mul_assoc z, ← hzP w hw hwe, mul_assoc w, ← hze]
            simp only [mul_assoc]
        _ = x * (z * e) * y * (a i * e * b i) := by simp only [mul_assoc]
    rw [hZ, Finset.mul_sum, Finset.sum_congr rfl fun i _ => h1 i, ← Finset.mul_sum, ← hab, mul_one]
  have hcomm : ∀ w ∈ Submodule.span ℂ {z : H →L[ℂ] H | ∃ x ∈ Q, ∃ y ∈ Q, z = x * e * y},
      w * Z = Z * w := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨x, hx, y, hy, rfl⟩ := hw
      rw [hZl x hx y hy, hZr x hx y hy]
    | zero => rw [zero_mul, mul_zero]
    | add u v _ _ hu hv => rw [add_mul, mul_add, hu, hv]
    | smul t u _ hu => rw [smul_mul_assoc, mul_smul_comm, hu]
  have hZc : Z ∈ R.commutant := mem_commutant_iff.2 fun w hw => hcomm w (by
    rw [hspan]; exact hw)
  obtain ⟨t, ht⟩ := hR Z hZR hZc
  refine ⟨t, sub_eq_zero.1 (hinj _ (sub_mem hz (Q.smul_one_mem t)) ?_)⟩
  have h1 := hZl 1 (one_mem Q) 1 (one_mem Q)
  rw [one_mul, mul_one, one_mul, mul_one, ht, smul_mul_assoc, one_mul] at h1
  rw [mul_sub, hze, ← h1, mul_smul_comm, mul_one, sub_self]

/-- The projection `e` of the factor `R` has the scalar `c ≠ 0` as its expectation onto `Q` for the
trace `tr`, and `R e = Q e`. -/
structure IsMarkovProjection (Q R : VonNeumannAlgebra H) (e : H →L[ℂ] H)
    (tr : (H →L[ℂ] H) →ₗ[ℂ] ℂ) (c : ℂ) : Prop where
  le : Q ≤ R
  isFactor : R.IsFactorB
  isTrace : R.IsTrace (fun x => tr x)
  mem : e ∈ R
  isStarProjection : IsStarProjection e
  ne_zero : c ≠ 0
  tr_mul : ∀ z ∈ Q, tr (e * z) = c * tr z
  exists_mul_eq : ∀ x ∈ R, ∃ y ∈ Q, x * e = y * e

namespace IsMarkovProjection

variable {Q R : VonNeumannAlgebra H} {e : H →L[ℂ] H} {tr : (H →L[ℂ] H) →ₗ[ℂ] ℂ} {c : ℂ}

/-- The projection `e` is idempotent. -/
theorem mul_self (h : IsMarkovProjection Q R e tr c) : e * e = e :=
  h.isStarProjection.isIdempotentElem.eq

/-- The projection `e` is self-adjoint. -/
theorem star_eq (h : IsMarkovProjection Q R e tr c) : star e = e :=
  h.isStarProjection.isSelfAdjoint.star_eq

/-- The functional `tr` is tracial on `R`. -/
theorem tr_mul_comm (h : IsMarkovProjection Q R e tr c) {x y : H →L[ℂ] H} (hx : x ∈ R)
    (hy : y ∈ R) : tr (x * y) = tr (y * x) :=
  h.isTrace.mul_comm hx hy

/-- An element of `Q` is determined by its traces against `Q`. -/
theorem eq_of_tr_mul_eq (h : IsMarkovProjection Q R e tr c) {y y' : H →L[ℂ] H} (hy : y ∈ Q)
    (hy' : y' ∈ Q) (hyy' : ∀ z ∈ Q, tr (y * z) = tr (y' * z)) : y = y' :=
  (h.isTrace.of_le h.le).eq_of_forall_mul_eq hy hy' hyy'

/-- Multiplication by `e` is injective on `Q`. -/
theorem eq_zero_of_mul_eq_zero (h : IsMarkovProjection Q R e tr c) {y : H →L[ℂ] H} (hy : y ∈ Q)
    (hye : e * y = 0) : y = 0 :=
  h.eq_of_tr_mul_eq hy (zero_mem Q) fun z hz => by
    have h1 := h.tr_mul (y * z) (mul_mem hy hz)
    rw [← mul_assoc, hye, zero_mul, map_zero, eq_comm, mul_eq_zero] at h1
    rw [zero_mul, map_zero, h1.resolve_left h.ne_zero]

/-- Multiplication by `e` on the right is injective on `Q`. -/
theorem eq_zero_of_mul_eq_zero' (h : IsMarkovProjection Q R e tr c) {y : H →L[ℂ] H} (hy : y ∈ Q)
    (hye : y * e = 0) : y = 0 := by
  have h1 := h.eq_zero_of_mul_eq_zero (star_mem hy) (by
    rw [← h.star_eq, ← star_mul, hye, star_zero])
  rwa [star_eq_zero] at h1

/-- The scalar `c` is the trace of `e`, a positive real number. -/
theorem exists_pos (h : IsMarkovProjection Q R e tr c) : ∃ r : ℝ, 0 < r ∧ c = r := by
  have h1 := h.tr_mul 1 (one_mem Q)
  rw [mul_one, h.isTrace.map_one, mul_one] at h1
  have he0 : e ≠ 0 := fun h0 => h.ne_zero (by rw [← h1, h0, map_zero])
  obtain ⟨r, hr, hr'⟩ := h.isTrace.exists_pos_eq_star_mul_self h.mem he0
  rw [h.star_eq, h.mul_self, h1] at hr'
  exact ⟨r, hr, hr'⟩

/-- The scalar `c` is real. -/
theorem ofReal_re (h : IsMarkovProjection Q R e tr c) : (c.re : ℂ) = c := by
  obtain ⟨r, -, rfl⟩ := h.exists_pos
  rw [Complex.ofReal_re]

/-- The products `e * x` with `x` in `R` are the products `e * y` with `y` in `Q`. -/
theorem exists_eq_mul (h : IsMarkovProjection Q R e tr c) {x : H →L[ℂ] H} (hx : x ∈ R) :
    ∃ y ∈ Q, e * x = e * y := by
  obtain ⟨y, hy, hxy⟩ := h.exists_mul_eq (star x) (star_mem hx)
  refine ⟨star y, star_mem hy, ?_⟩
  have h1 := congrArg star hxy
  rwa [star_mul, star_mul, star_star, h.star_eq] at h1

/-- The compression by `e` of an element `x` of `Q` is `y * e` for an element `y` of `Q` that
commutes with `e` and has the same traces as `x` against the elements of `Q` that commute
with `e`. -/
theorem exists_compression_eq (h : IsMarkovProjection Q R e tr c) {x : H →L[ℂ] H} (hx : x ∈ Q) :
    ∃ y ∈ Q, e * y = y * e ∧ e * x * e = y * e ∧
      ∀ z ∈ Q, e * z = z * e → tr (y * z) = tr (x * z) := by
  have hxR := h.le hx
  obtain ⟨y, hy, hxy⟩ := h.exists_mul_eq (e * x) (mul_mem h.mem hxR)
  obtain ⟨y', hy', hxy'⟩ := h.exists_eq_mul (mul_mem hxR h.mem)
  have hyR := h.le hy
  have key : ∀ z ∈ Q, c * tr (y * z) = tr (e * x * e * z) := fun z hz => by
    have hzR := h.le hz
    rw [hxy, mul_assoc, h.tr_mul_comm hyR (mul_mem h.mem hzR), mul_assoc,
      h.tr_mul _ (mul_mem hz hy), h.tr_mul_comm hzR hyR]
  have key' : ∀ z ∈ Q, c * tr (y' * z) = tr (e * x * e * z) := fun z hz => by
    rw [mul_assoc e x e, hxy', mul_assoc, h.tr_mul _ (mul_mem hy' hz)]
  have hyy' : y = y' := h.eq_of_tr_mul_eq hy hy' fun z hz =>
    mul_left_cancel₀ h.ne_zero ((key z hz).trans (key' z hz).symm)
  refine ⟨y, hy, ?_, hxy, fun z hz hze => mul_left_cancel₀ h.ne_zero ?_⟩
  · rw [← hxy, mul_assoc, hxy', hyy']
  · have hzR := h.le hz
    rw [key z hz, mul_assoc, hze, ← mul_assoc,
      h.tr_mul_comm (mul_mem (mul_mem h.mem hxR) hzR) h.mem, ← mul_assoc, ← mul_assoc, h.mul_self,
      mul_assoc, h.tr_mul _ (mul_mem hx hz)]

/-- The factor `R` is spanned by the products `x * e * y` with `x`, `y` in `Q`. -/
theorem span_eq (h : IsMarkovProjection Q R e tr c) :
    Submodule.span ℂ {z : H →L[ℂ] H | ∃ x ∈ Q, ∃ y ∈ Q, z = x * e * y} =
      R.toStarSubalgebra.toSubalgebra.toSubmodule := by
  set S : Submodule ℂ (H →L[ℂ] H) :=
    Submodule.span ℂ {z : H →L[ℂ] H | ∃ x ∈ Q, ∃ y ∈ Q, z = x * e * y} with hS
  have hSR : S ≤ R.toStarSubalgebra.toSubalgebra.toSubmodule := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    show x * e * y ∈ R
    exact mul_mem (mul_mem (h.le hx) h.mem) (h.le hy)
  have hleft : ∀ m ∈ R, ∀ z ∈ S, m * z ∈ S := by
    intro m hm z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, hx, y, hy, rfl⟩ := hz
      obtain ⟨x', hx', hxx'⟩ := h.exists_mul_eq (m * x) (mul_mem hm (h.le hx))
      exact Submodule.subset_span ⟨x', hx', y, hy, by rw [← hxx', mul_assoc, mul_assoc, mul_assoc]⟩
    | zero => rw [mul_zero]; exact zero_mem S
    | add z w _ _ hz hw => rw [mul_add]; exact add_mem hz hw
    | smul a z _ hz => rw [mul_smul_comm]; exact S.smul_mem a hz
  have hright : ∀ m ∈ R, ∀ z ∈ S, z * m ∈ S := by
    intro m hm z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, hx, y, hy, rfl⟩ := hz
      obtain ⟨y', hy', hyy'⟩ := h.exists_eq_mul (mul_mem (h.le hy) hm)
      exact Submodule.subset_span ⟨x, hx, y', hy', by
        rw [mul_assoc, mul_assoc, hyy', ← mul_assoc]⟩
    | zero => rw [zero_mul]; exact zero_mem S
    | add z w _ _ hz hw => rw [add_mul]; exact add_mem hz hw
    | smul a z _ hz => rw [smul_mul_assoc]; exact S.smul_mem a hz
  have he : e ∈ S := Submodule.subset_span ⟨1, one_mem Q, 1, one_mem Q, by rw [one_mul, mul_one]⟩
  have he0 : e ≠ 0 := fun h0 => by
    have h1 := h.tr_mul 1 (one_mem Q)
    rw [h0, zero_mul, map_zero, h.isTrace.map_one, mul_one] at h1
    exact h.ne_zero h1.symm
  have h1 : (1 : H →L[ℂ] H) ∈ (S : Set (H →L[ℂ] H)) :=
    h.isFactor.one_mem_of_isTrace h.isTrace S (fun x hx y hy => add_mem hx hy) hleft hright
      ⟨e, he, h.mem, he0⟩
  exact le_antisymm hSR fun z hz => by simpa using hleft z hz 1 h1

/-- The unit is a finite sum of products `a i * e * b i` with `a i`, `b i` in `Q`. -/
theorem exists_sum_eq_one (h : IsMarkovProjection Q R e tr c) :
    ∃ (n : ℕ) (a b : Fin n → H →L[ℂ] H), (∀ i, a i ∈ Q) ∧ (∀ i, b i ∈ Q) ∧
      1 = ∑ i, a i * e * b i :=
  BasicConstruction.exists_sum_eq_of_mem_span (A := Q.toStarSubalgebra) (by
    have h1 : (1 : H →L[ℂ] H) ∈ R.toStarSubalgebra.toSubalgebra.toSubmodule := one_mem R
    rw [← h.span_eq] at h1
    exact h1)

/-- The scalar `c` is the trace of `e`. -/
theorem tr_eq (h : IsMarkovProjection Q R e tr c) : tr e = c := by
  have h1 := h.tr_mul 1 (one_mem Q)
  rwa [mul_one, h.isTrace.map_one, mul_one] at h1

/-- The projection `e` lies in `Q` only if `Q = R`. -/
theorem mem_iff (h : IsMarkovProjection Q R e tr c) : e ∈ Q ↔ Q = R := by
  refine ⟨fun he => ?_, fun hQR => by rw [hQR]; exact h.mem⟩
  have h1 : e = c • (1 : H →L[ℂ] H) := h.eq_of_tr_mul_eq he (Q.smul_one_mem c) fun z hz => by
    rw [h.tr_mul z hz, smul_mul_assoc, one_mul, map_smul, smul_eq_mul]
  refine le_antisymm h.le fun x hx => ?_
  obtain ⟨y, hy, hxy⟩ := h.exists_mul_eq x hx
  rw [h1, mul_smul_comm, mul_smul_comm, mul_one, mul_one] at hxy
  rw [smul_right_injective _ h.ne_zero hxy]
  exact hy

/-- The projection `e` is `1` exactly when `Q = R`. -/
theorem eq_one_iff (h : IsMarkovProjection Q R e tr c) : e = 1 ↔ Q = R := by
  refine ⟨fun he => h.mem_iff.1 (he ▸ one_mem Q), fun hQR => ?_⟩
  have h1 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, h.mul_self, sub_self]
  exact (sub_eq_zero.1 (h.eq_zero_of_mul_eq_zero'
    (sub_mem (one_mem Q) (h.mem_iff.2 hQR)) h1)).symm

/-! ### The algebra of the elements of `Q` that commute with `e` -/

/-- The elements of `Q` that commute with `e` form a von Neumann algebra. -/
theorem exists_forall_mem_iff (Q : VonNeumannAlgebra H) {e : H →L[ℂ] H} (he : star e = e) :
    ∃ P : VonNeumannAlgebra H, ∀ x, x ∈ P ↔ x ∈ Q ∧ e * x = x * e := by
  refine ⟨ofCommutant (insert e (Q.commutant : Set (H →L[ℂ] H))), fun x => ?_⟩
  have hx : x ∈ Q ↔ ∀ g ∈ Q.commutant, g * x = x * g := by
    conv_lhs => rw [← commutant_commutant Q, mem_commutant_iff]
  rw [mem_ofCommutant_of_star_mem, Set.forall_mem_insert, and_comm, hx]
  · rfl
  · rintro g (rfl | hg)
    · exact Or.inl he
    · exact Or.inr (star_mem (s := Q.commutant) hg)

variable {P : VonNeumannAlgebra H}

/-- **The algebra below is a factor.** An element of `Q` that commutes with `e` and with all
elements of this kind is a scalar. -/
theorem exists_eq_smul_one (h : IsMarkovProjection Q R e tr c) {z : H →L[ℂ] H} (hz : z ∈ Q)
    (hze : e * z = z * e) (hzP : ∀ y ∈ Q, e * y = y * e → y * z = z * y) :
    ∃ a : ℂ, z = a • (1 : H →L[ℂ] H) :=
  exists_eq_smul_one_of_span h.le h.isFactor h.mem h.span_eq (fun x hx => by
    obtain ⟨y, hy, hye, hxy, -⟩ := h.exists_compression_eq hx
    exact ⟨y, hy, hye, hxy⟩) (fun y hy hye => h.eq_zero_of_mul_eq_zero hy hye) hz hze hzP

/-- **The index of the algebra below.** The inclusion in `Q` of the algebra `P` of the elements of
`Q` that commute with `e` has the index `c⁻¹`. -/
theorem jonesIndex_eq (h : IsMarkovProjection Q R e tr c)
    (hP : ∀ x, x ∈ P ↔ x ∈ Q ∧ e * x = x * e) : jonesIndex P Q = ENNReal.ofReal c.re⁻¹ := by
  obtain ⟨n, a, b, ha, hb, hab⟩ := h.exists_sum_eq_one
  have hPQ : P ≤ Q := fun x hx => ((hP x).1 hx).1
  have hτP : P.IsTrace (fun x => tr x) := h.isTrace.of_le (hPQ.trans h.le)
  have hPf : P.IsFactorB := fun z hz hzP =>
    h.exists_eq_smul_one ((hP z).1 hz).1 ((hP z).1 hz).2 fun y hy hye =>
      (mem_commutant_iff.1 hzP) y ((hP y).2 ⟨hy, hye⟩)
  choose! F hFQ hFe hF hFtr using fun x hx => h.exists_compression_eq (x := x) hx
  have hFP : ∀ x ∈ Q, F x ∈ P := fun x hx => (hP _).2 ⟨hFQ x hx, hFe x hx⟩
  have huniq : ∀ x ∈ Q, ∀ w ∈ P, e * x * e = w * e → F x = w := fun x hx w hw hxw =>
    sub_eq_zero.1 (h.eq_zero_of_mul_eq_zero (sub_mem (hFQ x hx) (hPQ hw)) (by
      rw [mul_sub, hFe x hx, ((hP w).1 hw).2, ← hF x hx, hxw, sub_self]))
  have hdual : IsDualBasis P Q b fun i x => F (x * a i) := by
    refine ⟨hb, fun i x hx => hFP _ (mul_mem hx (ha i)), fun i x hx y hy => ?_,
      fun i w hw x hx => ?_, fun x hx => ?_⟩
    · have hxa := mul_mem hx (ha i)
      have hya := mul_mem hy (ha i)
      refine huniq _ (mul_mem (add_mem hx hy) (ha i)) _ (add_mem (hFP _ hxa) (hFP _ hya)) ?_
      rw [add_mul, mul_add, add_mul, add_mul, hF _ hxa, hF _ hya]
    · have hxa := mul_mem hx (ha i)
      refine huniq _ (mul_mem (mul_mem (hPQ hw) hx) (ha i)) _ (mul_mem hw (hFP _ hxa)) ?_
      rw [mul_assoc w, ← mul_assoc e, ((hP w).1 hw).2, mul_assoc w, mul_assoc w, hF _ hxa,
        mul_assoc]
    · refine sub_eq_zero.1 (h.eq_zero_of_mul_eq_zero (sub_mem (sum_mem fun i _ =>
        mul_mem (hFQ _ (mul_mem hx (ha i))) (hb i)) hx) ?_)
      have h1 : ∀ i, e * (F (x * a i) * b i) = e * x * (a i * e * b i) := fun i => by
        rw [← mul_assoc, hFe _ (mul_mem hx (ha i)), ← hF _ (mul_mem hx (ha i))]
        simp only [mul_assoc]
      rw [mul_sub, Finset.mul_sum, Finset.sum_congr rfl fun i _ => h1 i, ← Finset.mul_sum, ← hab,
        mul_one, sub_self]
  refine jonesIndex_eq_of_isDualBasis hPQ ⟨_, hτP⟩ hdual _ fun τ hτ => ?_
  have h2 : ∀ i, τ (F (b i * a i)) = c⁻¹ * tr (a i * e * b i) := fun i => by
    have hba := mul_mem (hb i) (ha i)
    rw [hτP.eq_of_isFactor hPf hτ (hFP _ hba)]
    have h3 := hFtr _ hba 1 (one_mem Q) (by rw [one_mul, mul_one])
    rw [mul_one, mul_one] at h3
    rw [h3, mul_assoc, h.tr_mul_comm (h.le (ha i)) (mul_mem h.mem (h.le (hb i))), mul_assoc,
      h.tr_mul _ hba, inv_mul_cancel_left₀ h.ne_zero]
  have h4 : c⁻¹ * tr 1 = c⁻¹ := by rw [h.isTrace.map_one, mul_one]
  rw [Finset.sum_congr rfl fun i _ => h2 i, ← Finset.mul_sum, ← map_sum, ← hab, h4,
    Complex.ofReal_inv, h.ofReal_re]

/-- **The index of `Q` in `R`** is `c⁻¹`. -/
theorem jonesIndex_eq' (h : IsMarkovProjection Q R e tr c) (hQ : Q.IsFactorB) :
    jonesIndex Q R = ENNReal.ofReal c.re⁻¹ := by
  obtain ⟨n, a, b, ha, hb, hab⟩ := h.exists_sum_eq_one
  have hτQ : Q.IsTrace (fun x => tr x) := h.isTrace.of_le h.le
  choose! F hFQ hF using h.exists_mul_eq
  have huniq : ∀ x ∈ R, ∀ w ∈ Q, x * e = w * e → F x = w := fun x hx w hw hxw =>
    sub_eq_zero.1 (h.eq_zero_of_mul_eq_zero' (sub_mem (hFQ x hx) hw) (by
      rw [sub_mul, ← hF x hx, hxw, sub_self]))
  have hdual : IsDualBasis Q R (fun i => e * b i) fun i x => F (x * a i) := by
    refine ⟨fun i => mul_mem h.mem (h.le (hb i)), fun i x hx => hFQ _ (mul_mem hx (h.le (ha i))),
      fun i x hx y hy => ?_, fun i w hw x hx => ?_, fun x hx => ?_⟩
    · have hxa := mul_mem hx (h.le (ha i))
      have hya := mul_mem hy (h.le (ha i))
      refine huniq _ (mul_mem (add_mem hx hy) (h.le (ha i))) _ (add_mem (hFQ _ hxa) (hFQ _ hya)) ?_
      rw [add_mul, add_mul, add_mul, hF _ hxa, hF _ hya]
    · have hxa := mul_mem hx (h.le (ha i))
      refine huniq _ (mul_mem (mul_mem (h.le hw) hx) (h.le (ha i))) _ (mul_mem hw (hFQ _ hxa)) ?_
      rw [mul_assoc w, mul_assoc w, mul_assoc w, hF _ hxa]
    · have h1 : ∀ i, F (x * a i) * (e * b i) = x * (a i * e * b i) := fun i => by
        rw [← mul_assoc, ← hF _ (mul_mem hx (h.le (ha i)))]
        simp only [mul_assoc]
      rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.mul_sum, ← hab, mul_one]
  refine jonesIndex_eq_of_isDualBasis h.le ⟨_, hτQ⟩ hdual _ fun τ hτ => ?_
  have h2 : ∀ i, τ (F (e * b i * a i)) = c⁻¹ * tr (a i * e * b i) := fun i => by
    have hba := mul_mem (mul_mem h.mem (h.le (hb i))) (h.le (ha i))
    have hF' := hFQ _ hba
    rw [hτQ.eq_of_isFactor hQ hτ hF', eq_inv_mul_iff_mul_eq₀ h.ne_zero, ← h.tr_mul _ hF',
      h.tr_mul_comm h.mem (h.le hF'), ← hF _ hba, mul_assoc, mul_assoc,
      h.tr_mul_comm h.mem (mul_mem (h.le (hb i)) (mul_mem (h.le (ha i)) h.mem)),
      mul_assoc, mul_assoc, h.mul_self,
      h.tr_mul_comm (h.le (hb i)) (mul_mem (h.le (ha i)) h.mem)]
  have h4 : c⁻¹ * tr 1 = c⁻¹ := by rw [h.isTrace.map_one, mul_one]
  rw [Finset.sum_congr rfl fun i _ => h2 i, ← Finset.mul_sum, ← map_sum, ← hab, h4,
    Complex.ofReal_inv, h.ofReal_re]

/-- The conditional expectation of `R` onto `Q` that preserves the trace sends `e` to the inverse of
the index. -/
theorem exists_isConditionalExpectation (h : IsMarkovProjection Q R e tr c) (hQ : Q.IsFactorB) :
    ∃ τ E, IsConditionalExpectation Q R τ E ∧
      E e = (((jonesIndex Q R).toReal⁻¹ : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
  refine ⟨_, _, (h.isTrace.isExpectation_traceExpectation h.le).isConditionalExpectation h.isTrace
    fun x hx => h.isTrace.traceExpectation_trace h.le hx, ?_⟩
  have hidx := h.jonesIndex_eq' hQ
  obtain ⟨r, hr, rfl⟩ := h.exists_pos
  rw [hidx, Complex.ofReal_re, ENNReal.toReal_ofReal (inv_nonneg.2 hr.le), inv_inv]
  refine h.isTrace.traceExpectation_eq h.le h.mem (Q.smul_one_mem _) fun a ha => ?_
  rw [smul_mul_assoc, one_mul, map_smul, smul_eq_mul, h.tr_mul a ha]

/-- **The downward basic construction.** If `Q ≤ R` are factors of type II₁, then `R` with the
projection `e` is a basic construction of the inclusion in `Q` of the algebra `P` of the elements
of `Q` that commute with `e`. -/
theorem isBasicConstruction (h : IsMarkovProjection Q R e tr c) (hQ : Q.IsIIOneFactor)
    (hR : R.IsIIOneFactor) (hP : ∀ x, x ∈ P ↔ x ∈ Q ∧ e * x = x * e) :
    IsBasicConstruction P Q R e where
  le := h.le
  isIIOneFactor := hR
  jonesIndex_eq := by rw [h.jonesIndex_eq hP, h.jonesIndex_eq' hQ.1]
  isStarProjection := h.isStarProjection
  mul_mul_eq τ hτ x hx := by
    obtain ⟨y, hy, hye, hxy, hyz⟩ := h.exists_compression_eq hx
    have hτQ : Q.IsTrace (fun x => tr x) := h.isTrace.of_le h.le
    refine ⟨y, (hP y).2 ⟨hy, hye⟩, fun z hz => ?_, hxy⟩
    have hzQ := ((hP z).1 hz).1
    rw [hτQ.eq_of_isFactor hQ.1 hτ (mul_mem hy hzQ), hτQ.eq_of_isFactor hQ.1 hτ (mul_mem hx hzQ)]
    exact hyz z hzQ ((hP z).1 hz).2
  span_eq := h.span_eq
  markov τ hτ x hx := by
    have hxR := h.le hx
    obtain ⟨r, hr, rfl⟩ := h.exists_pos
    rw [h.isTrace.eq_of_isFactor hR.1 hτ (mul_mem hxR h.mem), h.isTrace.eq_of_isFactor hR.1 hτ hxR,
      h.jonesIndex_eq hP, Complex.ofReal_re, ENNReal.toReal_ofReal (inv_nonneg.2 hr.le), inv_inv,
      h.tr_mul_comm hxR h.mem, h.tr_mul x hx]

/-- The algebra of the elements of `Q` that commute with `e` is a factor of type II₁. -/
theorem isIIOneFactor (h : IsMarkovProjection Q R e tr c) (hQ : Q.IsIIOneFactor)
    (hP : ∀ x, x ∈ P ↔ x ∈ Q ∧ e * x = x * e) : P.IsIIOneFactor :=
  IsIIOneFactor.of_jonesIndex_ne_top (fun z hz hzP =>
    h.exists_eq_smul_one ((hP z).1 hz).1 ((hP z).1 hz).2 fun y hy hye =>
      (mem_commutant_iff.1 hzP) y ((hP y).2 ⟨hy, hye⟩)) hQ (fun x hx => ((hP x).1 hx).1)
    (by rw [h.jonesIndex_eq hP]; exact ENNReal.ofReal_ne_top)

end IsMarkovProjection

end Published5
