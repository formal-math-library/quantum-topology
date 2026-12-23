/-
The weight filtration of a class of degree one on the quotient by an annihilator.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Lefschetz.Basic
import Canon.Lemmas.QuantumGroup.Positivity.Lefschetz.WeightFiltration

/-!
# Weight pieces of a Lefschetz algebra relative to a class

For `C` of degree `L.dim - e` the algebra `A / ann C` is realised as the ideal `C A`.  The weight
piece `W_y^n` of a class `c` of degree `1` consists of the classes of degree `n` whose image in
`C A` has weight at least `y` for multiplication by `c`; it contains the annihilator of `C`.

* `HodgeRiemann.IsWeightDatum`: the degrees of `C` and `c`.
* `HodgeRiemann.weightPiece`: the weight pieces, with their behaviour under multiplication, their
  orthogonality, and their functoriality in `C`.
-/

namespace HodgeRiemann

open LinearMap (ker range)

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- Degrees for a weight filtration: `C` has degree `L.dim - e` and `c` has degree `1`. -/
structure IsWeightDatum (L : LefschetzAlgebra A) (C c : A) (e : ℕ) : Prop where
  le_dim : e ≤ L.dim
  base_mem : C ∈ L.gr (L.dim - e)
  class_mem : c ∈ L.gr 1

/-- Multiplication by `c` on the ideal `C A`. -/
noncomputable def mulRangeEnd (C c : A) : Module.End ℝ (range (LinearMap.mulLeft ℝ C)) :=
  (LinearMap.mulLeft ℝ c).restrict fun z hz => by
    obtain ⟨x, rfl⟩ := hz
    exact ⟨c * x, by simp only [LinearMap.mulLeft_apply]; ring⟩

@[simp]
theorem mulRangeEnd_apply_coe (C c : A) (z : range (LinearMap.mulLeft ℝ C)) :
    (mulRangeEnd C c z : A) = c * z :=
  rfl

/-- The map `x ↦ C x` onto the ideal `C A`. -/
noncomputable abbrev toMulRange (C : A) : A →ₗ[ℝ] range (LinearMap.mulLeft ℝ C) :=
  (LinearMap.mulLeft ℝ C).rangeRestrict

theorem mulRangeEnd_pow_toMulRange (C c : A) (k : ℕ) (x : A) :
    (mulRangeEnd C c ^ k) (toMulRange C x) = toMulRange C (c ^ k * x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    ext
    simp only [mulRangeEnd_apply_coe, LinearMap.codRestrict_apply, LinearMap.mulLeft_apply]
    ring

/-- The classes of degree `n` of weight at least `y` for `c` modulo the annihilator of `C`. -/
noncomputable def weightPiece (L : LefschetzAlgebra A) (C c : A) (y : ℤ) (n : ℕ) :
    Submodule ℝ A :=
  L.gr n ⊓ (weightFiltration (mulRangeEnd C c) y).comap (toMulRange C)

variable {L : LefschetzAlgebra A} {C c a x w : A} {e k n : ℕ} {y y' : ℤ}

theorem weightPiece_antitone (n : ℕ) : Antitone fun y => weightPiece L C c y n :=
  fun _ _ h => inf_le_inf le_rfl (Submodule.comap_mono (weightFiltration_antitone _ h))

theorem weightPiece_le (h : y' ≤ y) (hx : x ∈ weightPiece L C c y n) :
    x ∈ weightPiece L C c y' n :=
  weightPiece_antitone n h hx

theorem mem_weightPiece_of_mul_eq_zero (hx : x ∈ L.gr n) (h : C * x = 0) :
    x ∈ weightPiece L C c y n := by
  have h0 : toMulRange C x = 0 := Subtype.ext h
  exact ⟨hx, by simp [h0]⟩

theorem weightPiece_congr (hx : x ∈ L.gr n) (hCx : C * x = C * w)
    (hw : w ∈ weightPiece L C c y k) : x ∈ weightPiece L C c y n := by
  have h : toMulRange C x = toMulRange C w := Subtype.ext hCx
  exact ⟨hx, by rw [SetLike.mem_coe, Submodule.mem_comap, h]; exact hw.2⟩

theorem mul_mem_weightPiece (ha : a ∈ L.gr k) (hx : x ∈ weightPiece L C c y n) :
    a * x ∈ weightPiece L C c y (k + n) := by
  refine ⟨L.mul_mem ha hx.1, ?_⟩
  have hcomm : Commute (mulRangeEnd C a) (mulRangeEnd C c) := by
    refine LinearMap.ext fun z => Subtype.ext ?_
    simp [mul_left_comm]
  have heq : toMulRange C (a * x) = mulRangeEnd C a (toMulRange C x) :=
    Subtype.ext (by simp [mul_left_comm])
  rw [SetLike.mem_coe, Submodule.mem_comap, heq]
  exact map_mem_weightFiltration_of_commute hcomm hx.2

/-- A class killed by `c` has weight at least `0`. -/
theorem mem_weightPiece_zero (hx : x ∈ L.gr n) (h : C * c * x = 0) :
    x ∈ weightPiece L C c 0 n := by
  refine ⟨hx, mem_weightFiltration_zero_of_apply_eq_zero ?_⟩
  have h1 := mulRangeEnd_pow_toMulRange C c 1 x
  rw [pow_one, pow_one] at h1
  rw [h1]
  exact Subtype.ext (by simpa [mul_assoc] using h)

/-- `c ^ y` is injective from the graded piece of weight `-y`. -/
theorem mem_weightPiece_of_pow_mul_mem {y : ℕ} (hx : x ∈ L.gr n)
    (h : c ^ y * x ∈ weightPiece L C c (y + 1) k) : x ∈ weightPiece L C c (1 - y) n := by
  refine ⟨hx, mem_weightFiltration_of_pow_mem ?_⟩
  rw [mulRangeEnd_pow_toMulRange]
  exact h.2

/-- Weights that add up to something positive are orthogonal. -/
theorem deg_mul_weightPiece_eq_zero (hx : x ∈ weightPiece L C c y n)
    (hw : w ∈ weightPiece L C c y' k)
    (h : 0 < y + y') : L.deg (C * x * w) = 0 := by
  obtain ⟨g, hg⟩ := (toMulRange C).exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict _)
  let B : range (LinearMap.mulLeft ℝ C) →ₗ[ℝ] range (LinearMap.mulLeft ℝ C) →ₗ[ℝ] ℝ :=
    ((LinearMap.mul ℝ A).compr₂ L.deg).compl₁₂ (Submodule.subtype _) g
  have hgC : ∀ z, C * g z = z := fun z => congrArg Subtype.val (LinearMap.congr_fun hg z)
  have hB : ∀ u v, B (mulRangeEnd C c u) v = B u (mulRangeEnd C c v) := fun u v => by
    obtain ⟨_, p, rfl⟩ := u
    change L.deg (c * (C * p) * g v) = L.deg (C * p * g (mulRangeEnd C c v))
    congr 1
    calc c * (C * p) * g v = p * (c * (C * g v)) := by ring
      _ = p * (c * v) := by rw [hgC]
      _ = p * (C * g (mulRangeEnd C c v)) := by rw [hgC, mulRangeEnd_apply_coe]
      _ = C * p * g (mulRangeEnd C c v) := by ring
  have h0 := weightFiltration_orthogonal B hB h hx.2 hw.2
  change L.deg (C * x * g (toMulRange C w)) = 0 at h0
  rw [← h0]
  congr 1
  have := hgC (toMulRange C w)
  simp only [LinearMap.codRestrict_apply, LinearMap.mulLeft_apply] at this
  calc C * x * w = x * (C * w) := by ring
    _ = x * (C * g (toMulRange C w)) := by rw [this]
    _ = C * x * g (toMulRange C w) := by ring

/-- Weights do not drop when `C` is multiplied. -/
theorem mem_weightPiece_mul (hx : x ∈ weightPiece L C c y n) :
    x ∈ weightPiece L (C * a) c y n := by
  refine ⟨hx.1, ?_⟩
  let f : range (LinearMap.mulLeft ℝ C) →ₗ[ℝ] range (LinearMap.mulLeft ℝ (C * a)) :=
    (LinearMap.mulLeft ℝ a).restrict fun u hu => by
      obtain ⟨p, rfl⟩ := hu
      exact ⟨p, by simp only [LinearMap.mulLeft_apply]; ring⟩
  have hf : f (toMulRange C x) = toMulRange (C * a) x := Subtype.ext (by simp [f]; ring)
  rw [SetLike.mem_coe, Submodule.mem_comap, ← hf]
  exact map_mem_weightFiltration f (fun v => Subtype.ext (by simp [f]; ring)) hx.2

/-- Passing from `C` to `C c` raises the weight by one. -/
theorem mem_weightPiece_mul_class (hx : x ∈ weightPiece L C c y n) :
    x ∈ weightPiece L (C * c) c (y + 1) n := by
  refine ⟨hx.1, ?_⟩
  let f : range (LinearMap.mulLeft ℝ C) →ₗ[ℝ] range (LinearMap.mulLeft ℝ (C * c)) :=
    (LinearMap.mulLeft ℝ c).restrict fun u hu => by
      obtain ⟨p, rfl⟩ := hu
      exact ⟨p, by simp only [LinearMap.mulLeft_apply]; ring⟩
  have hf : f (toMulRange C x) = toMulRange (C * c) x := Subtype.ext (by simp [f]; ring)
  have hsurj : Function.Surjective f := by
    rintro ⟨_, p, rfl⟩
    exact ⟨toMulRange C p, Subtype.ext (by simp [f]; ring)⟩
  have hker : ker f = ker (mulRangeEnd C c) := by
    ext u
    simp only [LinearMap.mem_ker, ← Submodule.coe_eq_zero, mulRangeEnd_apply_coe]
    rfl
  rw [SetLike.mem_coe, Submodule.mem_comap, ← hf, weightFiltration_map_of_ker_eq f
    (fun v => Subtype.ext (by simp [f])) hsurj hker]
  exact Submodule.mem_map_of_mem hx.2

namespace IsWeightDatum

variable (hd : IsWeightDatum L C c e)

include hd

theorem pow_mem : c ^ k ∈ L.gr k := by
  induction k with
  | zero => simpa using L.one_mem
  | succ k ih => rw [pow_succ]; exact L.mul_mem ih hd.class_mem

theorem pow_mul_mem (hx : x ∈ weightPiece L C c y n) :
    c ^ k * x ∈ weightPiece L C c (y + 2 * k) (k + n) := by
  refine ⟨L.mul_mem hd.pow_mem hx.1, ?_⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, ← mulRangeEnd_pow_toMulRange]
  exact pow_mem_weightFiltration_add k hx.2

theorem class_mul_mem (hx : x ∈ weightPiece L C c y n) :
    c * x ∈ weightPiece L C c (y + 2) (1 + n) := by
  simpa using hd.pow_mul_mem (k := 1) hx

theorem mulRangeEnd_pow_eq_zero : mulRangeEnd C c ^ (e + 1) = 0 := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨_, x, rfl⟩ := z
  have h : C * c ^ (e + 1) = 0 :=
    L.eq_zero_of_dim_lt (L.mul_mem hd.base_mem hd.pow_mem) (by have := hd.le_dim; omega)
  refine Subtype.ext ?_
  rw [show (⟨LinearMap.mulLeft ℝ C x, x, rfl⟩ : range (LinearMap.mulLeft ℝ C)) = toMulRange C x
    from rfl, mulRangeEnd_pow_toMulRange]
  simp [← mul_assoc, h]

theorem mul_eq_zero (hx : x ∈ weightPiece L C c y n) (hy : (e : ℤ) < y) : C * x = 0 := by
  have h := hx.2
  rw [SetLike.mem_coe, Submodule.mem_comap, weightFiltration_eq_bot hd.mulRangeEnd_pow_eq_zero
    (by push_cast; omega), Submodule.mem_bot] at h
  exact congrArg Subtype.val h

theorem mem_of_le (hx : x ∈ L.gr n) (hy : y ≤ -e) : x ∈ weightPiece L C c y n :=
  ⟨hx, by
    rw [SetLike.mem_coe, Submodule.mem_comap, weightFiltration_eq_top hd.mulRangeEnd_pow_eq_zero
      (by push_cast; omega)]
    trivial⟩

theorem mem_top (z : A) :
    toMulRange C z ∈ weightFiltration (mulRangeEnd C c) (-e : ℤ) := by
  rw [weightFiltration_eq_top hd.mulRangeEnd_pow_eq_zero (by push_cast; omega)]
  trivial

/-- The weight filtration of `C A` is graded. -/
theorem component_mem {z : A} (hz : toMulRange C z ∈ weightFiltration (mulRangeEnd C c) y) :
    letI := L.graded
    toMulRange C (GradedRing.proj L.gr k z) ∈ weightFiltration (mulRangeEnd C c) y := by
  classical
  let := L.graded
  set m := L.dim - e
  set 𝒱 : ℕ → Submodule ℝ (range (LinearMap.mulLeft ℝ C)) :=
    fun i => (L.gr (m + i)).comap (range (LinearMap.mulLeft ℝ C)).subtype with h𝒱
  have hind : iSupIndep 𝒱 := by
    rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv hsum i hi
    have h0 : ∑ j ∈ s, (v j : A) = 0 := by
      simpa using congrArg Subtype.val hsum
    refine Subtype.ext ?_
    exact (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero (fun j => L.gr (m + j))).1
      ((DirectSum.Decomposition.isInternal L.gr).submodule_iSupIndep.comp
        fun a b h => by omega) s (fun j => (v j : A)) (fun j hj => hv j hj) h0 i hi
  have htop : iSup 𝒱 = ⊤ := by
    refine eq_top_iff.2 fun u _ => ?_
    obtain ⟨_, x, rfl⟩ := u
    have hu : toMulRange C x = ∑ i ∈ (DirectSum.decompose L.gr x).support,
        toMulRange C ↑(DirectSum.decompose L.gr x i) := by
      rw [← map_sum, DirectSum.sum_support_decompose]
    rw [show (⟨LinearMap.mulLeft ℝ C x, x, rfl⟩ : range (LinearMap.mulLeft ℝ C)) = toMulRange C x
      from rfl, hu]
    refine sum_mem fun i _ => Submodule.mem_iSup_of_mem i ?_
    exact L.mul_mem hd.base_mem (SetLike.coe_mem _)
  have hc : ∀ i, ∀ v ∈ 𝒱 i, mulRangeEnd C c v ∈ 𝒱 (i + 1) := fun i v hv => by
    simp only [h𝒱, Submodule.mem_comap, Submodule.subtype_apply, mulRangeEnd_apply_coe] at hv ⊢
    rw [show m + (i + 1) = 1 + (m + i) by omega]
    exact L.mul_mem hd.class_mem hv
  have hproj : ∀ w, (GradedRing.proj L.gr (m + k) (C * w) : A) = C * GradedRing.proj L.gr k w :=
    fun w => by
      simp only [GradedRing.proj_apply]
      exact DirectSum.coe_decompose_mul_add_of_left_mem L.gr hd.base_mem
  have hle := weightFiltration_le_iSup_inf hind htop (· + 1) (add_left_injective 1) hc y hz
  let P : range (LinearMap.mulLeft ℝ C) →ₗ[ℝ] range (LinearMap.mulLeft ℝ C) :=
    LinearMap.codRestrict _ (((DFinsupp.lapply (M := fun i => L.gr i) (m + k)).comp
      (DirectSum.decomposeLinearEquiv L.gr).toLinearMap |> (L.gr (m + k)).subtype.comp).comp
        (Submodule.subtype _)) fun u => by
      obtain ⟨_, w, rfl⟩ := u
      exact ⟨GradedRing.proj L.gr k w, (hproj w).symm⟩
  have hP : P (toMulRange C z) = toMulRange C (GradedRing.proj L.gr k z) :=
    Subtype.ext (hproj z)
  rw [← hP]
  refine Submodule.iSup_induction _ hle
    (motive := fun u => P u ∈ weightFiltration (mulRangeEnd C c) y) (fun i u hu => ?_)
    (by simp) fun u v hu hv => by simpa using add_mem hu hv
  by_cases hik : i = k
  · subst hik
    have : P u = u := Subtype.ext (DirectSum.decompose_of_mem_same L.gr hu.2)
    rw [this]
    exact hu.1
  · have : P u = 0 := Subtype.ext
      (DirectSum.decompose_of_mem_ne L.gr hu.2 (by omega))
    rw [this]
    exact zero_mem _

/-- The preimage in degree `n` of a value of `c ^ k` on classes of weight `y`. -/
theorem exists_mem_of_mem_image {z : A}
    (hz : toMulRange C z ∈ weightFiltration (mulRangeEnd C c) y)
    (hx : x ∈ L.gr (k + n)) (h : C * c ^ k * z = C * x) :
    ∃ u ∈ weightPiece L C c y n, C * c ^ k * u = C * x := by
  let := L.graded
  refine ⟨GradedRing.proj L.gr n z, ⟨SetLike.coe_mem _, hd.component_mem hz⟩, ?_⟩
  have h1 : C * c ^ k ∈ L.gr (L.dim - e + k) := L.mul_mem hd.base_mem hd.pow_mem
  rw [GradedRing.proj_apply, ← DirectSum.coe_decompose_mul_add_of_left_mem L.gr h1, h]
  exact DirectSum.decompose_of_mem_same L.gr
    (by rw [Nat.add_assoc]; exact L.mul_mem hd.base_mem hx)

/-- `c ^ y` maps the weight `-y` onto the weight `y`. -/
theorem exists_pow_mul_eq {y : ℕ} (hx : x ∈ weightPiece L C c y (y + n)) :
    ∃ u ∈ weightPiece L C c (-(y : ℤ)) n, C * c ^ y * u = C * x := by
  obtain ⟨⟨_, z, rfl⟩, hz, heq⟩ := exists_pow_apply_eq hx.2
  refine hd.exists_mem_of_mem_image (z := z) hz hx.1 ?_
  have := congrArg Subtype.val ((mulRangeEnd_pow_toMulRange C c y z).symm.trans heq)
  simpa [mul_assoc] using this

/-- Below degree `y` there is nothing of weight `y`. -/
theorem mul_eq_zero_of_lt {y : ℕ} (hx : x ∈ weightPiece L C c y n) (hy : n < y) : C * x = 0 := by
  let := L.graded
  obtain ⟨⟨_, z, rfl⟩, -, heq⟩ := exists_pow_apply_eq hx.2
  have h : C * c ^ y * z = C * x := by
    simpa [mul_assoc] using congrArg Subtype.val
      ((mulRangeEnd_pow_toMulRange C c y z).symm.trans heq)
  have h1 : C * c ^ y ∈ L.gr (L.dim - e + y) := L.mul_mem hd.base_mem hd.pow_mem
  have h2 := DirectSum.coe_decompose_mul_of_left_mem_of_not_le L.gr (n := L.dim - e + n)
    (b := z) h1 (by omega)
  rw [h, DirectSum.decompose_of_mem_same L.gr (L.mul_mem hd.base_mem hx.1)] at h2
  exact h2

/-- A class of positive weight is a multiple of `c` in `A / ann C`. -/
theorem exists_class_mul_eq (hx : x ∈ weightPiece L C c y (1 + n)) (hy : 0 < y) :
    ∃ u ∈ L.gr n, C * c * u = C * x := by
  obtain ⟨⟨_, z, rfl⟩, heq⟩ := exists_apply_eq_of_mem_weightFiltration (m := 1) one_pos
    (weightFiltration_antitone _ (by exact_mod_cast hy) hx.2)
  obtain ⟨u, hu, hu'⟩ := hd.exists_mem_of_mem_image (z := z) (y := -e) (k := 1)
    (hd.mem_top z) hx.1 (by simpa [mul_assoc, mul_left_comm c] using congrArg Subtype.val heq)
  exact ⟨u, hu.1, by simpa using hu'⟩

/-- Above weight `0`, a class killed by `c` modulo weight is congruent to one killed by `c`. -/
theorem exists_class_mul_eq_zero (hx : x ∈ weightPiece L C c y n) (hy : 0 ≤ y)
    (h : c * x ∈ weightPiece L C c (y + 3) (1 + n)) :
    ∃ t ∈ weightPiece L C c (y + 1) n, C * c * (x - t) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, y = m := ⟨y.toNat, by omega⟩
  rcases Nat.lt_or_ge n (m + 2) with hn | hn
  · have h0 := hd.mul_eq_zero_of_lt (y := m + 3) (by exact_mod_cast h) (by omega)
    exact ⟨0, zero_mem _, by rw [sub_zero, mul_assoc, h0]⟩
  · obtain ⟨i, rfl⟩ : ∃ i, n = (m + 2) + i := ⟨n - (m + 2), by omega⟩
    have h' : c * x ∈ weightPiece L C c ((m + 3 : ℕ) : ℤ) (m + 3 + i) := by
      rw [show m + 3 + i = 1 + (m + 2 + i) by omega]
      exact_mod_cast h
    obtain ⟨u, hu, hcu⟩ := hd.exists_pow_mul_eq h'
    refine ⟨c ^ (m + 2) * u, weightPiece_le (by push_cast; omega) (hd.pow_mul_mem hu), ?_⟩
    rw [mul_sub, mul_assoc C c x, ← hcu]
    ring

/-- The pairing of opposite graded pieces is perfect. -/
theorem mem_succ_of_deg (hnk : n + k = e) (hx : x ∈ L.gr n)
    (h : ∀ w ∈ weightPiece L C c (-y) k, L.deg (C * x * w) = 0) :
    x ∈ weightPiece L C c (y + 1) n := by
  classical
  let := L.graded
  have := L.finite
  obtain ⟨g, hg⟩ := (toMulRange C).exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict _)
  have hgC : ∀ z, C * g z = z := fun z => congrArg Subtype.val (LinearMap.congr_fun hg z)
  let B : range (LinearMap.mulLeft ℝ C) →ₗ[ℝ] range (LinearMap.mulLeft ℝ C) →ₗ[ℝ] ℝ :=
    ((LinearMap.mul ℝ A).compr₂ L.deg).compl₁₂ (Submodule.subtype _) g
  have hval : ∀ p q, B (toMulRange C p) (toMulRange C q) = L.deg (C * p * q) := fun p q => by
    change L.deg (C * p * g (toMulRange C q)) = _
    have := hgC (toMulRange C q)
    simp only [LinearMap.codRestrict_apply, LinearMap.mulLeft_apply] at this
    rw [show C * p * g (toMulRange C q) = p * (C * g (toMulRange C q)) by ring, this]
    congr 1
    ring
  have hB : ∀ u v, B (mulRangeEnd C c u) v = B u (mulRangeEnd C c v) := fun u v => by
    obtain ⟨_, p, rfl⟩ := u
    obtain ⟨_, q, rfl⟩ := v
    have e1 : mulRangeEnd C c (toMulRange C p) = toMulRange C (c * p) := by
      simpa using mulRangeEnd_pow_toMulRange C c 1 p
    have e2 : mulRangeEnd C c (toMulRange C q) = toMulRange C (c * q) := by
      simpa using mulRangeEnd_pow_toMulRange C c 1 q
    change B (mulRangeEnd C c (toMulRange C p)) (toMulRange C q) =
      B (toMulRange C p) (mulRangeEnd C c (toMulRange C q))
    rw [e1, e2, hval, hval]
    congr 1
    ring
  have hnd : ∀ u, (∀ v, B u v = 0) → u = 0 := fun u hu => by
    obtain ⟨_, p, rfl⟩ := u
    exact Subtype.ext (L.perfect _ fun q => (hval p q).symm.trans (hu _))
  refine ⟨hx, ?_⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, mem_weightFiltration_iff_orthogonal B hB hnd
    hd.mulRangeEnd_pow_eq_zero]
  rintro ⟨_, z, rfl⟩ hz
  change B (toMulRange C x) (toMulRange C z) = 0
  rw [hval]
  have hz' := hd.component_mem (k := k) hz
  rw [show (1 : ℤ) - (y + 1) = -y by ring] at hz'
  have h1 := h _ ⟨SetLike.coe_mem _, hz'⟩
  change L.deg (C * x * (DirectSum.decompose L.gr z k : A)) = 0 at h1
  have hCx : C * x ∈ L.gr (L.dim - e + n) := L.mul_mem hd.base_mem hx
  rw [← DirectSum.coe_decompose_mul_add_of_left_mem L.gr hCx] at h1
  conv_lhs => rw [← DirectSum.sum_support_decompose L.gr (C * x * z)]
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i = L.dim - e + n + k
  · subst hi
    exact h1
  · exact L.deg_eq_zero i (by have := hd.le_dim; omega) _ (SetLike.coe_mem _)

end IsWeightDatum

end HodgeRiemann
