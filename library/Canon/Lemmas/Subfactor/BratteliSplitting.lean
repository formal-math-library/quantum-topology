import Canon.Lemmas.Subfactor.BratteliVectors
import Mathlib.LinearAlgebra.Projection

/-!
# Bratteli diagrams and the splitting of minimal idempotents

In an inclusion `A ⊆ A'` of finite-dimensional semisimple complex algebras, a minimal idempotent of
`A` is a sum of minimal idempotents of `A'`.  The entry of the inclusion matrix at a simple summand
of `A` and one of `A'` is the number of those terms which lie in the summand of `A'`, for a minimal
idempotent of the summand of `A`.  The definition of `Subfactor.IsBratteliDiagram` has instead the
dimension of a corner of `A'`, which is the square of this number.

## Main results

* `Subfactor.finrank_span_corner_eq_card_sq`: the dimension of the corner is the square of the
  number of minimal idempotents.
* `Subfactor.isBratteliDiagram_iff_exists_sum`: the Bratteli diagram in terms of these numbers.
-/

open Module Matrix Finset

namespace Subfactor

variable {B : Type*} [Ring B] [Algebra ℂ B]

section Splitting

variable {A : Subalgebra ℂ B} {l : ℕ} {b : Fin l → ℕ}
  (F : A ≃ₐ[ℂ] Π j, Matrix (Fin (b j)) (Fin (b j)) ℂ)

/-- A minimal idempotent lies in one simple summand. -/
theorem IsMinimalIdempotent.mul_eq_self_or_eq_zero {c f : B} (hf : IsMinimalIdempotent A f)
    (hc : IsPrimitiveCentralIdempotent A c) : f * c = f ∨ f * c = 0 := by
  obtain ⟨hmem, hne, hff, hmin⟩ := hf
  obtain ⟨hcA, -, hcc, hcent, -⟩ := hc
  obtain ⟨d, hd⟩ := hmin _ hcA
  have hfc : f * c = d • f := by
    rw [← hd, mul_assoc, hcent f hmem, ← mul_assoc, hff]
  have hdd : (d * d - d) • f = 0 := by
    rw [sub_smul, sub_eq_zero]
    calc (d * d) • f = d • (f * c) := by rw [hfc, smul_smul]
      _ = (d • f) * c := (smul_mul_assoc _ _ _).symm
      _ = f * c := by rw [← hfc, mul_assoc, hcc]
      _ = d • f := hfc
  rcases IsIdempotentElem.iff_eq_zero_or_one.1
    (sub_eq_zero.1 ((smul_eq_zero.1 hdd).resolve_right hne)) with rfl | rfl
  · exact Or.inr (hfc.trans (zero_smul _ _))
  · exact Or.inl (hfc.trans (one_smul _ _))

/-- A minimal idempotent has trace one in the factor in which it lies. -/
theorem trace_eq_one_of_isMinimalIdempotent [∀ i, NeZero (b i)] (j : Fin l) {f : B}
    (hf : IsMinimalIdempotent A f) (hfu : f * summandUnit F j = f) :
    (F ⟨f, hf.1⟩ j).trace = 1 := by
  obtain ⟨hmem, hne, hff, hmin⟩ := hf
  obtain ⟨-, -, -, hcomm, -⟩ := isPrimitiveCentralIdempotent_summandUnit F j
  have htr := finrank_span_corner_summandUnit F j hmem hff
  obtain ⟨t, ht⟩ := Matrix.exists_natCast_eq_trace (F ⟨f, hmem⟩ j) (by
    rw [← Pi.mul_apply, ← map_mul]
    exact congrFun (congrArg F (Subtype.ext hff)) j)
  have hspan : Submodule.span ℂ
      ((fun c => f * summandUnit F j * c * (summandUnit F j * f)) '' (A : Set B)) =
        Submodule.span ℂ {f} := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨a, ha, rfl⟩
      obtain ⟨d, hd⟩ := hmin a ha
      refine Submodule.mem_span_singleton.2 ⟨d, ?_⟩
      simp only [hcomm f hmem, hfu, hd]
    · rintro _ rfl
      refine Submodule.subset_span ⟨1, A.one_mem, ?_⟩
      simp only [hcomm _ hmem, hfu, mul_one, hff]
  rw [hspan, finrank_span_singleton hne, ht] at htr
  have h1 : t ^ 2 = 1 := by exact_mod_cast htr.symm
  rw [ht, (Nat.pow_eq_one.1 h1).resolve_right two_ne_zero, Nat.cast_one]

/-- An idempotent complex matrix is the sum of finitely many idempotents `g` with `g X g` in `ℂ g`
for every matrix `X`, each a product of a column and a row. -/
theorem exists_rank_one_splitting {m : ℕ} (P : Matrix (Fin m) (Fin m) ℂ) (hP : P * P = P) :
    ∃ (r : ℕ) (g : Fin r → Matrix (Fin m) (Fin m) ℂ), ∑ i, g i = P ∧
      (∀ i, g i ≠ 0 ∧ g i * g i = g i ∧ ∀ X, ∃ c : ℂ, g i * X * g i = c • g i) ∧
      ∀ i k, i ≠ k → g i * g k = 0 := by
  let W := LinearMap.range (Matrix.toLin' P)
  let v := Module.finBasis ℂ W
  let φ : ∀ i : Fin (finrank ℂ W), (Fin m → ℂ) →ₗ[ℂ] ℂ := fun i =>
    (v.coord i).comp (Matrix.toLin' P).rangeRestrict
  let g : ∀ i : Fin (finrank ℂ W), (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ) := fun i =>
    (φ i).smulRight (v i : Fin m → ℂ)
  have hPW : ∀ w : W, (Matrix.toLin' P).rangeRestrict w = w := fun w => by
    obtain ⟨_, x, rfl⟩ := w
    refine Subtype.ext ?_
    change Matrix.toLin' P (Matrix.toLin' P x) = Matrix.toLin' P x
    rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, hP]
  have hφ : ∀ i k, φ i (v k : Fin m → ℂ) = if k = i then 1 else 0 := fun i k => by
    simp only [φ, LinearMap.comp_apply, hPW, Basis.coord_apply, Basis.repr_self,
      Finsupp.single_apply]
  have hgg : ∀ i k (X : (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ)),
      g i ∘ₗ X ∘ₗ g k = φ i (X (v k)) • (φ k).smulRight (v i : Fin m → ℂ) := fun i k X =>
    LinearMap.ext fun x => by simp [g, smul_smul, mul_comm]
  refine ⟨finrank ℂ W, fun i => LinearMap.toMatrix' (g i), ?_, fun i => ⟨?_, ?_, fun X => ?_⟩,
    fun i k hik => ?_⟩
  · apply Matrix.toLin'.injective
    rw [map_sum]
    simp only [Matrix.toLin'_toMatrix']
    refine LinearMap.ext fun x => ?_
    have h := congrArg Subtype.val (v.sum_repr ((Matrix.toLin' P).rangeRestrict x))
    rw [AddSubmonoidClass.coe_finsetSum] at h
    rw [LinearMap.sum_apply]
    exact h
  · intro h
    have h' : g i (v i) = 0 := by rw [LinearMap.toMatrix'.map_eq_zero_iff.1 h]; rfl
    simp [g, hφ, v.ne_zero] at h'
  · have h := hgg i i LinearMap.id
    rw [LinearMap.id_comp, LinearMap.id_apply, hφ, if_pos rfl, one_smul] at h
    rw [← LinearMap.toMatrix'_comp, h]
  · refine ⟨φ i (Matrix.toLin' X (v i)), ?_⟩
    have h := hgg i i (Matrix.toLin' X)
    rw [← map_smul, ← h, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp,
      LinearMap.toMatrix'_toLin', mul_assoc]
  · have h := hgg i k LinearMap.id
    rw [LinearMap.id_comp, LinearMap.id_apply, hφ, if_neg hik.symm, zero_smul] at h
    rw [← LinearMap.toMatrix'_comp, h, map_zero]

include F in
/-- An idempotent of a product of matrix algebras is a sum of minimal idempotents. -/
theorem exists_sum_isMinimalIdempotent {e : B} (he : e ∈ A) (hee : e * e = e) :
    ∃ s : Finset B, (∀ f ∈ s, IsMinimalIdempotent A f) ∧ ∑ f ∈ s, f = e := by
  classical
  have hP : ∀ j, F ⟨e, he⟩ j * F ⟨e, he⟩ j = F ⟨e, he⟩ j := fun j => by
    rw [← Pi.mul_apply, ← map_mul]
    exact congrFun (congrArg F (Subtype.ext hee)) j
  choose r g hsum hmin horth using fun j => exists_rank_one_splitting _ (hP j)
  let h : (Σ j, Fin (r j)) → A := fun q => F.symm (Pi.single q.1 (g q.1 q.2))
  have hmul : ∀ q q', q ≠ q' → h q * h q' = 0 := by
    rintro ⟨j, i⟩ ⟨j', i'⟩ hq
    apply F.injective
    simp only [h, map_mul, F.apply_symm_apply, map_zero]
    rcases eq_or_ne j j' with rfl | hj
    · rw [← Pi.single_mul, horth j i i' fun hi => hq (by rw [hi]), Pi.single_zero]
    · funext z
      rcases eq_or_ne z j with rfl | hz
      · simp [Pi.single_eq_of_ne hj]
      · simp [Pi.single_eq_of_ne hz]
  have hne : ∀ q, h q ≠ 0 := fun q hq => (hmin q.1 q.2).1 (by
    have := congrFun (F.symm.map_eq_zero_iff.1 hq) q.1
    simpa using this)
  have hidem : ∀ q, h q * h q = h q := fun q => by
    simp only [h, ← map_mul, ← Pi.single_mul, (hmin q.1 q.2).2.1]
  have hinj : Function.Injective fun q => (h q : B) := fun q q' hq => by
    by_contra hqq
    have := hmul q q' hqq
    rw [← Subtype.ext hq, hidem] at this
    exact hne q this
  refine ⟨univ.map ⟨_, hinj⟩, fun f hf => ?_, ?_⟩
  · obtain ⟨q, -, rfl⟩ := Finset.mem_map.1 hf
    refine ⟨(h q).2, fun h0 => hne q (Subtype.ext h0), congrArg Subtype.val (hidem q),
      fun a ha => ?_⟩
    obtain ⟨c, hc⟩ := (hmin q.1 q.2).2.2 (F ⟨a, ha⟩ q.1)
    refine ⟨c, congrArg Subtype.val (?_ : h q * ⟨a, ha⟩ * h q = c • h q)⟩
    apply F.injective
    simp only [h, map_mul, F.apply_symm_apply, map_smul]
    funext z
    rcases eq_or_ne z q.1 with rfl | hz
    · simp [hc]
    · simp [Pi.single_eq_of_ne hz]
  · rw [Finset.sum_map]
    change ∑ q, (h q : B) = e
    rw [← AddSubmonoidClass.coe_finsetSum]
    refine congrArg Subtype.val (?_ : ∑ q, h q = ⟨e, he⟩)
    apply F.injective
    rw [map_sum]
    simp only [h, F.apply_symm_apply, Fintype.sum_sigma]
    funext z
    simp only [← hsum, Finset.sum_apply]
    rw [Finset.sum_eq_single z (fun j _ hj => by simp [Pi.single_eq_of_ne hj.symm]) (by simp)]
    simp

/-- If an idempotent is a sum of minimal idempotents, its trace in the `j`-th factor is the number
of those which lie in this factor. -/
theorem trace_eq_card_filter [DecidableEq B] [∀ i, NeZero (b i)] (j : Fin l) {e : B} (he : e ∈ A)
    {s : Finset B} (hs : ∀ f ∈ s, IsMinimalIdempotent A f) (hsum : ∑ f ∈ s, f = e) :
    (F ⟨e, he⟩ j).trace = #{f ∈ s | f * summandUnit F j = f} := by
  have h : (⟨e, he⟩ : A) = ∑ f ∈ s.attach, ⟨f, (hs f f.2).1⟩ := Subtype.ext (by
    rw [AddSubmonoidClass.coe_finsetSum]
    exact hsum.symm.trans (Finset.sum_attach s fun f => f).symm)
  rw [h, map_sum, Finset.sum_apply, Matrix.trace_sum, Finset.card_filter, Nat.cast_sum,
    ← Finset.sum_attach s]
  refine Finset.sum_congr rfl fun f _ => ?_
  rcases (hs f f.2).mul_eq_self_or_eq_zero (isPrimitiveCentralIdempotent_summandUnit F j)
    with h1 | h1
  · rw [trace_eq_one_of_isMinimalIdempotent F j (hs f f.2) h1, if_pos h1, Nat.cast_one]
  · have h2 : F ⟨f, (hs f f.2).1⟩ * Pi.single j 1 = 0 := by
      have h : (⟨f, (hs f f.2).1⟩ * F.symm (Pi.single j 1) : A) = 0 := Subtype.ext h1
      simpa using congrArg F h
    have h3 := congrFun h2 j
    simp only [Pi.mul_apply, Pi.single_eq_same, mul_one, Pi.zero_apply] at h3
    rw [h3, if_neg fun h => (hs f f.2).2.1 (h.symm.trans h1), Matrix.trace_zero, Nat.cast_zero]

end Splitting

section Semisimple

variable {A : Subalgebra ℂ B} [FiniteDimensional ℂ A] [IsSemisimpleRing A]

/-- In a finite-dimensional semisimple algebra every idempotent is a sum of minimal ones. -/
theorem exists_sum_eq_of_isIdempotentElem {e : B} (he : e ∈ A) (hee : e * e = e) :
    ∃ s : Finset B, (∀ f ∈ s, IsMinimalIdempotent A f) ∧ ∑ f ∈ s, f = e := by
  obtain ⟨l, b, -, ⟨F⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ A
  exact exists_sum_isMinimalIdempotent F he hee

/-- If an idempotent `e` is a sum of minimal idempotents of a semisimple algebra `A`, the number of
those which lie under the unit `c` of a simple summand is the square root of the dimension of the
corner that `e c` cuts out of `A`.  So it is the same number for all such sums. -/
theorem finrank_span_corner_eq_card_sq [DecidableEq B] {c e : B}
    (hc : IsPrimitiveCentralIdempotent A c) (he : e ∈ A) (hee : e * e = e) {s : Finset B}
    (hs : ∀ f ∈ s, IsMinimalIdempotent A f) (hsum : ∑ f ∈ s, f = e) :
    finrank ℂ (Submodule.span ℂ ((fun a => e * c * a * (c * e)) '' (A : Set B))) =
      #{f ∈ s | f * c = f} ^ 2 := by
  obtain ⟨l, b, hb, ⟨F⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ A
  obtain ⟨j, rfl⟩ := exists_summandUnit_eq F hc
  have h := finrank_span_corner_summandUnit F j he hee
  rw [trace_eq_card_filter F j he hs hsum] at h
  exact_mod_cast h

/-- Every simple summand contains a minimal idempotent. -/
theorem IsPrimitiveCentralIdempotent.exists_isMinimalIdempotent {c : B}
    (hc : IsPrimitiveCentralIdempotent A c) : ∃ e, IsMinimalIdempotent A e ∧ e * c = e := by
  obtain ⟨s, hs, hsum⟩ := exists_sum_eq_of_isIdempotentElem hc.1 hc.2.2.1
  by_contra! h
  refine hc.2.1 ?_
  rw [← hc.2.2.1]
  nth_rw 1 [← hsum]
  rw [Finset.sum_mul]
  exact Finset.sum_eq_zero fun f hf =>
    ((hs f hf).mul_eq_self_or_eq_zero hc).resolve_left (h f (hs f hf))

end Semisimple

/-- The Bratteli diagram in terms of minimal idempotents: the simple summand of `x` in `A n` occurs
`mult x y` times in that of `y` in `A (n + 1)` when a minimal idempotent of the first one splits in
`A (n + 1)` as a sum of minimal idempotents with `mult x y` of them in the second one. -/
theorem isBratteliDiagram_iff_exists_sum [DecidableEq B] {ι : Type*} {A : ℕ → Subalgebra ℂ B}
    {V : ℕ → Set ι} {mult : ι → ι → ℕ} :
    IsBratteliDiagram A V mult ↔
      (∀ n, A n ≤ A (n + 1)) ∧ (∀ n, FiniteDimensional ℂ (A n) ∧ IsSemisimpleRing (A n)) ∧
      ∃ p : ℕ → ι → B,
        (∀ n, Set.BijOn (p n) (V n) {c | IsPrimitiveCentralIdempotent (A n) c}) ∧
        ∀ n, ∀ x ∈ V n, ∀ y ∈ V (n + 1), ∀ e, IsMinimalIdempotent (A n) e → e * p n x = e →
          ∃ s : Finset B, (∀ f ∈ s, IsMinimalIdempotent (A (n + 1)) f) ∧ ∑ f ∈ s, f = e ∧
            #{f ∈ s | f * p (n + 1) y = f} = mult x y := by
  refine and_congr_right fun hle => and_congr_right fun hA => exists_congr fun p => ?_
  have := fun n => (hA n).1
  have := fun n => (hA n).2
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun n => ⟨h1 n, h2 n, h3 n⟩, fun n x hx y hy e he hex => ?_⟩
    obtain ⟨s, hs, hsum⟩ := exists_sum_eq_of_isIdempotentElem (hle n he.1) he.2.2.1
    refine ⟨s, hs, hsum, Nat.pow_left_injective two_pos.ne' ?_⟩
    exact (finrank_span_corner_eq_card_sq (h1 _ y hy) (hle n he.1) he.2.2.1 hs hsum).symm.trans
      (h4 n x hx y hy e he hex)
  · rintro ⟨h, h4⟩
    refine ⟨fun n x hx => (h n).mapsTo hx, fun n => (h n).injOn, fun n c hc => (h n).surjOn hc,
      fun n x hx y hy e he hex => ?_⟩
    obtain ⟨s, hs, hsum, hcard⟩ := h4 n x hx y hy e he hex
    rw [finrank_span_corner_eq_card_sq ((h _).mapsTo hy) (hle n he.1) he.2.2.1 hs hsum, hcard]

end Subfactor
