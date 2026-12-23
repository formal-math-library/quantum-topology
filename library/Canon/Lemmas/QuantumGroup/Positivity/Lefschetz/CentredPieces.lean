/-
Lifts of primitive classes through the relative weight filtration of two classes.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Lefschetz.WeightPiece

/-!
# Lifts of relatively primitive classes

For classes `c` and `l` of degree `1` the slope of a class of degree `n` and weight `y` for `c` is
`z = 2 n - dim - y`.  Multiplication by `l` raises slopes by two.  If its powers identify opposite
slopes, every primitive class of slope `-R` has exactly one lift `u` such that `l ^ s u` has slope
less than `s` for all `s > R` (Deligne's lemma), and the classes `l ^ i u`, `i ≤ R`, of all these
lifts decompose every degree.  The conditions are kept by every class that does not raise slopes,
so the decomposition is one of modules over those classes.

* `HodgeRiemann.slopePiece`: classes of bounded slope.
* `HodgeRiemann.IsSplittingPair`: the hypotheses on `c` and `l`.
* `HodgeRiemann.primitiveLift`: the lifts, with existence and uniqueness.
* `HodgeRiemann.IsSplittingPair.slopePiece_le_stringSpan` and
  `HodgeRiemann.IsSplittingPair.eq_zero_of_sum_eq_zero`: the decomposition.
-/

namespace HodgeRiemann

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- The classes of degree `n` of slope at most `z` for `c`. -/
noncomputable abbrev slopePiece (L : LefschetzAlgebra A) (c : A) (z : ℤ) (n : ℕ) :
    Submodule ℝ A :=
  weightPiece L 1 c (2 * n - L.dim - z) n

/-- The powers of `l` are injective from slope `-s` to slope `s`. -/
structure IsSplittingPair (L : LefschetzAlgebra A) (c l : A) : Prop where
  class_mem : c ∈ L.gr 1
  slot_mem : l ∈ L.gr 1
  relative : ∀ (n s : ℕ), ∀ x ∈ slopePiece L c (-(s : ℤ)) n,
    l ^ s * x ∈ slopePiece L c (s - 1) (s + n) → x ∈ slopePiece L c (-(s : ℤ) - 1) n

/-- The lifts of the primitive classes of slope `-R` in degree `n`. -/
def primitiveLift (L : LefschetzAlgebra A) (c l : A) (R n : ℕ) : Submodule ℝ A where
  carrier := {x | x ∈ slopePiece L c (-(R : ℤ)) n ∧
    ∀ s : ℕ, R < s → l ^ s * x ∈ slopePiece L c (s - 1) (s + n)}
  zero_mem' := ⟨zero_mem _, fun s _ => by simp⟩
  add_mem' := fun hx hy => ⟨add_mem hx.1 hy.1, fun s hs => by
    rw [mul_add]; exact add_mem (hx.2 s hs) (hy.2 s hs)⟩
  smul_mem' := fun r x hx => ⟨Submodule.smul_mem _ r hx.1, fun s hs => by
    rw [mul_smul_comm]; exact Submodule.smul_mem _ r (hx.2 s hs)⟩

/-- The multiples `l ^ i u` in degree `n` of the lifts `u` of slope `-R`. -/
noncomputable def stringPart (L : LefschetzAlgebra A) (c l : A) (R i n : ℕ) : Submodule ℝ A :=
  if i ≤ n then (primitiveLift L c l R (n - i)).map (LinearMap.mulLeft ℝ (l ^ i)) else ⊥

/-- The span in degree `n` of the multiples of slope at most `z`. -/
noncomputable def stringSpan (L : LefschetzAlgebra A) (c l : A) (z : ℤ) (n : ℕ) :
    Submodule ℝ A :=
  ⨆ (R : ℕ) (i : ℕ) (_ : R ≤ L.dim) (_ : i ≤ R) (_ : 2 * (i : ℤ) - R ≤ z),
    stringPart L c l R i n

variable {L : LefschetzAlgebra A} {c l a x : A} {R i m n q s : ℕ} {z z' : ℤ}

theorem mem_stringPart_add :
    x ∈ stringPart L c l R i (i + m) ↔ ∃ u ∈ primitiveLift L c l R m, l ^ i * u = x := by
  simp [stringPart, Submodule.mem_map]

theorem stringPart_eq_bot (h : n < i) : stringPart L c l R i n = ⊥ := by
  simp [stringPart, not_le.2 h]

theorem slopePiece_mono (h : z ≤ z') : slopePiece L c z n ≤ slopePiece L c z' n :=
  fun _ hx => weightPiece_le (by omega) hx

/-- Multiplication by a class of degree `1` that raises weights by two keeps the slopes. -/
theorem mul_mem_slopePiece
    (ha : ∀ y n, ∀ x ∈ weightPiece L 1 c y n, a * x ∈ weightPiece L 1 c (y + 2) (1 + n))
    (hx : x ∈ slopePiece L c z n) : a * x ∈ slopePiece L c z (1 + n) :=
  weightPiece_le (by push_cast; omega) (ha _ n x hx)

/-- The lifts form a module over the classes that raise weights by two. -/
theorem mul_mem_primitiveLift
    (ha : ∀ y n, ∀ x ∈ weightPiece L 1 c y n, a * x ∈ weightPiece L 1 c (y + 2) (1 + n))
    (hx : x ∈ primitiveLift L c l R n) : a * x ∈ primitiveLift L c l R (1 + n) := by
  refine ⟨mul_mem_slopePiece ha hx.1, fun s hs => ?_⟩
  rw [mul_left_comm, Nat.add_left_comm]
  exact mul_mem_slopePiece ha (hx.2 s hs)

/-- Slopes with negative sum are orthogonal. -/
theorem deg_mul_slopePiece_eq_zero (hx : x ∈ slopePiece L c z n) {w : A}
    (hw : w ∈ slopePiece L c z' m) (hz : z + z' < 0) : L.deg (x * w) = 0 := by
  by_cases hnm : n + m = L.dim
  · simpa using deg_mul_weightPiece_eq_zero hx hw (by omega)
  · exact L.deg_mul_eq_zero hx.1 hw.1 hnm

theorem slot_pow_mul_mem_stringSpan (hz : z + (q : ℤ) ≤ 0) (hx : x ∈ stringSpan L c l z n) :
    l ^ q * x ∈ stringSpan L c l (z + 2 * q) (q + n) := by
  have hle : stringSpan L c l z n ≤
      (stringSpan L c l (z + 2 * q) (q + n)).comap (LinearMap.mulLeft ℝ (l ^ q)) := by
    simp only [stringSpan, iSup_le_iff]
    intro R i hR hi hiz y hy
    rcases Nat.lt_or_ge n i with hn | hn
    · rw [stringPart_eq_bot hn, Submodule.mem_bot] at hy
      simp [hy]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    obtain ⟨u, hu, rfl⟩ := mem_stringPart_add.1 hy
    refine Submodule.mem_iSup_of_mem R (Submodule.mem_iSup_of_mem (q + i)
      (Submodule.mem_iSup_of_mem hR (Submodule.mem_iSup_of_mem (by omega)
        (Submodule.mem_iSup_of_mem (by push_cast; omega) ?_))))
    rw [← Nat.add_assoc, mem_stringPart_add]
    exact ⟨u, hu, by rw [LinearMap.mulLeft_apply, pow_add, mul_assoc]⟩
  exact hle hx

theorem stringSpan_mono (hz : z ≤ z') : stringSpan L c l z n ≤ stringSpan L c l z' n := by
  simp only [stringSpan, iSup_le_iff]
  intro R i hR hi hiz y hy
  exact Submodule.mem_iSup_of_mem R (Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hR
    (Submodule.mem_iSup_of_mem hi (Submodule.mem_iSup_of_mem (hiz.trans hz) hy))))

namespace IsSplittingPair

variable (h : IsSplittingPair L c l)

include h

theorem isWeightDatum : IsWeightDatum L 1 c L.dim :=
  ⟨le_rfl, by simpa using L.one_mem, h.class_mem⟩

theorem slot_pow_mem (k : ℕ) : l ^ k ∈ L.gr k := by
  simpa using L.prod_mem (l := fun _ : Fin k => l) fun _ => h.slot_mem

theorem slot_pow_mul_mem (k : ℕ) (hx : x ∈ slopePiece L c z n) :
    l ^ k * x ∈ slopePiece L c (z + 2 * k) (k + n) :=
  weightPiece_le (by push_cast; omega) (mul_mem_weightPiece (h.slot_pow_mem k) hx)

/-- Slopes are bounded below. -/
theorem eq_zero_of_lt (hx : x ∈ slopePiece L c z n) (hz : z < (n : ℤ) - L.dim) : x = 0 := by
  obtain ⟨y, hy⟩ : ∃ y : ℕ, 2 * (n : ℤ) - L.dim - z = y :=
    ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
  rw [slopePiece, hy] at hx
  simpa using h.isWeightDatum.mul_eq_zero_of_lt hx (by omega)

/-- Slopes are bounded above. -/
theorem mem_slopePiece_of_le (hx : x ∈ L.gr n) (hz : 2 * (n : ℤ) ≤ z) :
    x ∈ slopePiece L c z n :=
  h.isWeightDatum.mem_of_le hx (by omega)

/-- The pairing of opposite slopes is perfect. -/
theorem mem_pred_of_deg (hnm : n + m = L.dim) (hx : x ∈ L.gr n)
    (hw : ∀ w ∈ slopePiece L c (-z) m, L.deg (x * w) = 0) : x ∈ slopePiece L c (z - 1) n := by
  refine weightPiece_le (y := 2 * (n : ℤ) - L.dim - z + 1) (by omega) ?_
  refine h.isWeightDatum.mem_succ_of_deg hnm hx fun w hw' => ?_
  rw [one_mul]
  exact hw w (weightPiece_le (by omega) hw')

/-- A class of slope `s` in a degree below `s` has smaller slope. -/
theorem mem_pred_of_degree_lt (hx : x ∈ slopePiece L c (s : ℤ) n) (hns : n < s) :
    x ∈ slopePiece L c (s - 1) n := by
  rcases Nat.lt_or_ge L.dim n with hn | hn
  · rw [L.eq_zero_of_dim_lt hx.1 hn]
    exact zero_mem _
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
    refine h.mem_pred_of_deg hm.symm hx.1 fun w hw => ?_
    rw [h.eq_zero_of_lt hw (by omega), mul_zero, map_zero]

/-- The powers of `l` are surjective from slope `-s` to slope `s`. -/
theorem exists_pow_mul_sub_mem {t : A} (ht : t ∈ slopePiece L c (s : ℤ) (s + n)) :
    ∃ x ∈ slopePiece L c (-(s : ℤ)) n, l ^ s * x - t ∈ slopePiece L c (s - 1) (s + n) := by
  rcases Nat.lt_or_ge L.dim (s + n) with hn | hn
  · exact ⟨0, zero_mem _, by rw [L.eq_zero_of_dim_lt ht.1 hn]; simp⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  have := L.finite
  let P := slopePiece L c (-(s : ℤ)) n
  let Q := slopePiece L c (-(s : ℤ)) m
  let Ψ : Q →ₗ[ℝ] Module.Dual ℝ P :=
    ((LinearMap.mul ℝ A).compr₂ L.deg).compl₁₂
      ((LinearMap.mulLeft ℝ (l ^ s)).comp Q.subtype) P.subtype
  let φ : Module.Dual ℝ Q := (L.deg.comp (LinearMap.mulLeft ℝ t)).comp Q.subtype
  have hφ : φ ∈ LinearMap.range Ψ.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    rintro ⟨w, hw⟩ hker
    have hlow : w ∈ slopePiece L c (-(s : ℤ) - 1) m := by
      refine h.relative m s w hw ?_
      refine h.mem_pred_of_deg (z := s) (m := n) (by omega)
        (L.mul_mem (h.slot_pow_mem s) hw.1) fun v hv => ?_
      exact LinearMap.congr_fun hker ⟨v, hv⟩
    exact deg_mul_slopePiece_eq_zero ht hlow (by omega)
  obtain ⟨ψ, hψ⟩ := hφ
  obtain ⟨⟨x, hx⟩, hxψ⟩ := (Module.evalEquiv ℝ P).surjective ψ
  refine ⟨x, hx, h.mem_pred_of_deg (z := s) hm.symm
    (sub_mem (L.mul_mem (h.slot_pow_mem s) hx.1) ht.1) fun w hw => ?_⟩
  have := LinearMap.congr_fun hψ ⟨w, hw⟩
  rw [← hxψ] at this
  simp only [LinearMap.dualMap_apply, Module.evalEquiv_apply, Module.Dual.eval_apply] at this
  change L.deg (l ^ s * w * x) = L.deg (t * w) at this
  rw [sub_mul, map_sub, ← this, mul_right_comm, sub_self]

/-- A lift of smaller slope vanishes. -/
theorem eq_zero_of_mem_primitiveLift (hx : x ∈ primitiveLift L c l R n)
    (hlow : x ∈ slopePiece L c (-(R : ℤ) - 1) n) : x = 0 := by
  have key : ∀ j : ℕ, x ∈ slopePiece L c (-((R + 1 + j : ℕ) : ℤ)) n := fun j => by
    induction j with
    | zero => exact slopePiece_mono (by push_cast; omega) hlow
    | succ j ih =>
      exact slopePiece_mono (by push_cast; omega)
        (h.relative n (R + 1 + j) x ih (hx.2 _ (by omega)))
  exact h.eq_zero_of_lt (key L.dim) (by push_cast; omega)

/-- Every primitive class of slope `-R` has a lift. -/
theorem exists_primitiveLift (hx : x ∈ slopePiece L c (-(R : ℤ)) n)
    (hprim : l ^ (R + 1) * x ∈ slopePiece L c (R + 1) (R + 1 + n)) :
    ∃ u ∈ primitiveLift L c l R n, x - u ∈ slopePiece L c (-(R : ℤ) - 1) n := by
  have key : ∀ j : ℕ, ∃ u ∈ slopePiece L c (-(R : ℤ)) n,
      x - u ∈ slopePiece L c (-(R : ℤ) - 1) n ∧
      l ^ (R + 1 + j) * u ∈ slopePiece L c ((R + 1 + j : ℕ) : ℤ) (R + 1 + j + n) ∧
      ∀ s, R < s → s < R + 1 + j → l ^ s * u ∈ slopePiece L c (s - 1) (s + n) := fun j => by
    induction j with
    | zero => exact ⟨x, hx, by simp, by simpa using hprim, fun s h₁ h₂ => by omega⟩
    | succ j ih =>
      obtain ⟨u, hu, hxu, htop, hlt⟩ := ih
      obtain ⟨v, hv, hvu⟩ := h.exists_pow_mul_sub_mem htop
      have hnew : l ^ (R + 1 + j) * (u - v) ∈
          slopePiece L c (((R + 1 + j : ℕ) : ℤ) - 1) (R + 1 + j + n) := by
        rw [mul_sub]
        simpa using neg_mem hvu
      refine ⟨u - v, sub_mem hu (slopePiece_mono (by push_cast; omega) hv), ?_, ?_, ?_⟩
      · rw [sub_sub_eq_add_sub, add_sub_right_comm]
        exact add_mem hxu (slopePiece_mono (by push_cast; omega) hv)
      · have := h.slot_pow_mul_mem 1 hnew
        rw [← mul_assoc, ← pow_add, Nat.add_comm 1 (R + 1 + j)] at this
        rw [show R + 1 + (j + 1) + n = 1 + (R + 1 + j + n) by omega, ← Nat.add_assoc]
        exact slopePiece_mono (by push_cast; omega) this
      · intro s h₁ h₂
        rcases Nat.lt_or_ge s (R + 1 + j) with hs | hs
        · rw [mul_sub]
          exact sub_mem (hlt s h₁ hs)
            (slopePiece_mono (by push_cast; omega) (h.slot_pow_mul_mem s hv))
        · obtain rfl : s = R + 1 + j := by omega
          exact hnew
  obtain ⟨u, hu, hxu, -, hlt⟩ := key (L.dim + 1)
  refine ⟨u, ⟨hu, fun s hs => ?_⟩, hxu⟩
  rcases Nat.lt_or_ge s (R + 1 + (L.dim + 1)) with hs' | hs'
  · exact hlt s hs hs'
  · rw [L.eq_zero_of_dim_lt (L.mul_mem (h.slot_pow_mem s) hu.1) (by omega)]
    exact zero_mem _

/-- Lifts occur in slopes up to the dimension. -/
theorem eq_zero_of_dim_lt_add (hx : x ∈ primitiveLift L c l R n) (hR : L.dim < R + n) : x = 0 :=
  h.eq_zero_of_lt hx.1 (by omega)

/-- Multiples of lifts by the powers of `l` up to the length of the string are injective. -/
theorem eq_zero_of_pow_mul_eq_zero (hx : x ∈ primitiveLift L c l R n) (hi : i ≤ R)
    (h0 : l ^ i * x = 0) : x = 0 := by
  refine h.eq_zero_of_mem_primitiveLift hx (h.relative n R x hx.1 ?_)
  rw [← Nat.sub_add_cancel hi, pow_add, mul_assoc, h0, mul_zero]
  exact zero_mem _

theorem stringPart_le_slopePiece :
    stringPart L c l R i n ≤ slopePiece L c (2 * (i : ℤ) - R) n := by
  intro x hx
  rcases Nat.lt_or_ge n i with hn | hn
  · rw [stringPart_eq_bot hn, Submodule.mem_bot] at hx
    exact hx ▸ zero_mem _
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    obtain ⟨u, hu, rfl⟩ := mem_stringPart_add.1 hx
    exact slopePiece_mono (by omega) (h.slot_pow_mul_mem i hu.1)

/-- The multiples of the lifts span. -/
theorem slopePiece_le_stringSpan (z : ℤ) (n : ℕ) :
    slopePiece L c z n ≤ stringSpan L c l z n := by
  suffices key : ∀ (N : ℕ) (z : ℤ), z + L.dim < N → ∀ n,
      slopePiece L c z n ≤ stringSpan L c l z n from
    key ((z + L.dim).toNat + 1) z (by omega) n
  intro N
  induction N with
  | zero =>
    intro z hz n x hx
    rw [h.eq_zero_of_lt hx (by omega)]
    exact zero_mem _
  | succ N ih =>
    intro z hz n x hx
    have hlow : ∀ y ∈ slopePiece L c (z - 1) n, y ∈ stringSpan L c l z n := fun y hy =>
      stringSpan_mono (by omega) (ih (z - 1) (by omega) n hy)
    rcases le_or_gt z 0 with hz0 | hz0
    · obtain ⟨s, rfl⟩ : ∃ s : ℕ, z = -(s : ℤ) := ⟨z.natAbs, by omega⟩
      have hprim : ∀ y ∈ slopePiece L c (-(s : ℤ)) n,
          l ^ (s + 1) * y ∈ slopePiece L c (s + 1) (s + 1 + n) →
          y ∈ stringSpan L c l (-(s : ℤ)) n := fun y hy hy' => by
        obtain ⟨u, hu, hyu⟩ := h.exists_primitiveLift hy hy'
        rw [← sub_add_cancel y u]
        refine add_mem (hlow _ hyu) ?_
        rcases Nat.lt_or_ge L.dim s with hs | hs
        · rw [h.eq_zero_of_dim_lt_add hu (by omega)]
          exact zero_mem _
        refine Submodule.mem_iSup_of_mem s (Submodule.mem_iSup_of_mem 0
          (Submodule.mem_iSup_of_mem hs (Submodule.mem_iSup_of_mem (Nat.zero_le _)
            (Submodule.mem_iSup_of_mem (by omega) ?_))))
        simpa [stringPart] using hu
      rcases n with _ | k
      · refine hprim x hx ?_
        have := h.mem_pred_of_degree_lt (s := s + 2)
          (slopePiece_mono (by push_cast; omega) (h.slot_pow_mul_mem (s + 1) hx)) (by omega)
        exact slopePiece_mono (by push_cast; omega) this
      · have ht : l ^ (s + 1) * x ∈ slopePiece L c ((s + 2 : ℕ) : ℤ) (s + 2 + k) := by
          rw [show s + 2 + k = s + 1 + (k + 1) by omega]
          exact slopePiece_mono (by push_cast; omega) (h.slot_pow_mul_mem (s + 1) hx)
        obtain ⟨v, hv, hvx⟩ := h.exists_pow_mul_sub_mem ht
        have hlv : l * v ∈ slopePiece L c (-(s : ℤ)) (k + 1) := by
          have := h.slot_pow_mul_mem 1 hv
          rw [pow_one, Nat.add_comm 1 k] at this
          exact slopePiece_mono (by push_cast; omega) this
        rw [← sub_add_cancel x (l * v)]
        refine add_mem (hprim _ (sub_mem hx hlv) ?_) ?_
        · rw [mul_sub, ← mul_assoc, ← pow_succ, ← neg_sub,
            show s + 1 + (k + 1) = s + 2 + k by omega]
          exact neg_mem (slopePiece_mono (by push_cast; omega) hvx)
        · have := slot_pow_mul_mem_stringSpan (q := 1) (by omega)
            (ih _ (by push_cast; omega) k hv)
          rw [pow_one, Nat.add_comm 1 k] at this
          exact stringSpan_mono (by push_cast; omega) this
    · obtain ⟨s, rfl⟩ : ∃ s : ℕ, z = (s : ℤ) := ⟨z.natAbs, by omega⟩
      rcases Nat.lt_or_ge n s with hn | hn
      · exact hlow _ (h.mem_pred_of_degree_lt hx hn)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      obtain ⟨v, hv, hvx⟩ := h.exists_pow_mul_sub_mem hx
      rw [← sub_sub_cancel (l ^ s * v) x]
      exact sub_mem (stringSpan_mono (by omega)
        (slot_pow_mul_mem_stringSpan (by omega) (ih _ (by omega) k hv))) (hlow _ hvx)

/-- The multiples of the lifts are independent. -/
theorem eq_zero_of_sum_eq_zero {σ : Finset (ℕ × ℕ)} (hσ : ∀ k ∈ σ, k.2 ≤ k.1) {v : ℕ × ℕ → A}
    (hv : ∀ k ∈ σ, v k ∈ stringPart L c l k.1 k.2 n) (hsum : ∑ k ∈ σ, v k = 0) :
    ∀ k ∈ σ, v k = 0 := by
  classical
  by_contra! hne
  obtain ⟨k₀, hk₀, hne₀⟩ := hne
  set σ' := σ.filter fun k => v k ≠ 0 with hσ'
  obtain ⟨k₁, hk₁, hmax₁⟩ := σ'.exists_max_image (fun k => 2 * (k.2 : ℤ) - k.1)
    ⟨k₀, Finset.mem_filter.2 ⟨hk₀, hne₀⟩⟩
  obtain ⟨k, hk, hmax⟩ :=
    (σ'.filter fun j => 2 * (j.2 : ℤ) - j.1 = 2 * k₁.2 - k₁.1).exists_max_image Prod.snd
      ⟨k₁, Finset.mem_filter.2 ⟨hk₁, rfl⟩⟩
  obtain ⟨hk, hkz⟩ := Finset.mem_filter.1 hk
  obtain ⟨hkσ, hvk⟩ := Finset.mem_filter.1 hk
  obtain ⟨R, i⟩ := k
  have hi : i ≤ R := hσ _ hkσ
  rcases Nat.lt_or_ge n i with hn | hn
  · have := hv _ hkσ
    rw [stringPart_eq_bot hn, Submodule.mem_bot] at this
    exact hvk this
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨u, hu, huv⟩ := mem_stringPart_add.1 (hv _ hkσ)
  have hmem : l ^ (R - i) * v (R, i) ∈ slopePiece L c (R - 1) (R - i + (i + m)) := by
    rw [← Finset.sum_filter_ne_zero, ← hσ', ← Finset.add_sum_erase _ _ hk] at hsum
    rw [eq_neg_of_add_eq_zero_left hsum, mul_neg, Finset.mul_sum]
    refine neg_mem (sum_mem fun k' hk' => ?_)
    obtain ⟨hne', hk'σ'⟩ := Finset.mem_erase.1 hk'
    obtain ⟨hk'σ, -⟩ := Finset.mem_filter.1 hk'σ'
    obtain ⟨R', i'⟩ := k'
    have hi' : i' ≤ R' := hσ _ hk'σ
    rcases (hmax₁ _ hk'σ').lt_or_eq with hlt | heq
    · have := h.slot_pow_mul_mem (R - i) (h.stringPart_le_slopePiece (hv _ hk'σ))
      exact slopePiece_mono (by simp only at hkz hlt; omega) this
    · have hle : i' ≤ i := hmax (R', i') (Finset.mem_filter.2 ⟨hk'σ', heq⟩)
      simp only at hkz heq
      have hlt : i' < i := by
        refine lt_of_le_of_ne hle fun hii => hne' ?_
        rw [Prod.mk.injEq]
        exact ⟨by omega, hii⟩
      obtain ⟨m', hm'⟩ := Nat.exists_eq_add_of_le (show i' ≤ i + m by omega)
      have := hv _ hk'σ
      rw [hm', mem_stringPart_add] at this
      obtain ⟨u', hu', huv'⟩ := this
      have h' := hu'.2 (R - i + i') (by omega)
      rw [pow_add, mul_assoc, huv', Nat.add_assoc, ← hm'] at h'
      exact slopePiece_mono (by omega) h'
  have hu0 : u = 0 := h.eq_zero_of_mem_primitiveLift hu (h.relative m R u hu.1 (by
    rw [← huv, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hi, ← Nat.add_assoc,
      Nat.sub_add_cancel hi] at hmem
    exact hmem))
  exact hvk (by rw [← huv, hu0, mul_zero])

end IsSplittingPair

end HodgeRiemann
