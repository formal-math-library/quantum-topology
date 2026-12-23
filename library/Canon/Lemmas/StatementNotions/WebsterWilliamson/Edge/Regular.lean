import Mathlib.RingTheory.Regular.IsSMulRegular

/-!
# Koszul complexes and regular sequences

The Koszul complex of finitely many elements of a ring is written down on the families of elements
of a module that are indexed by the sets of the indices. If some of the elements form a regular
sequence, the complex has the homology of the Koszul complex of the other elements on the quotient
by the ideal of the sequence. This is stated for cycles and boundaries.

## Main definitions

* `StatementNotions.WebsterWilliamson.koszulOn`: the differential.
* `StatementNotions.WebsterWilliamson.IsKoszulQuotient`: a map of modules that gives a bijection in
  homology.
* `StatementNotions.WebsterWilliamson.IsRegularFamily`: the families that are regular sequences in a
  suitable order.

## Main results

* `StatementNotions.WebsterWilliamson.IsKoszulQuotient.of_isRegularFamily`: the quotient by the ideal
  of a regular family.
-/

namespace StatementNotions.WebsterWilliamson

variable {ι A : Type*} [LinearOrder ι] [CommRing A] (f : ι → A)

/-- The sign of the index `i` before the set `J`: minus one to the number of the elements of `J`
less than `i`. -/
def indexSign (i : ι) (J : Finset ι) : ℤ := (-1) ^ (J.filter (· < i)).card

theorem indexSign_mul_self (i : ι) (J : Finset ι) : indexSign i J * indexSign i J = 1 := by
  rw [indexSign, ← mul_pow]
  simp

theorem indexSign_insert_self (i : ι) (J : Finset ι) :
    indexSign i (insert i J) = indexSign i J := by
  rw [indexSign, Finset.filter_insert, if_neg (lt_irrefl i), indexSign]

theorem indexSign_insert_of_lt {i j : ι} {J : Finset ι} (h : j < i) (hj : j ∉ J) :
    indexSign i (insert j J) = -indexSign i J := by
  rw [indexSign, Finset.filter_insert, if_pos h, Finset.card_insert_of_notMem (by simp [hj]),
    pow_succ, mul_neg_one, indexSign]

theorem indexSign_insert_of_gt {i j : ι} {J : Finset ι} (h : i < j) :
    indexSign i (insert j J) = indexSign i J := by
  rw [indexSign, Finset.filter_insert, if_neg h.not_gt, indexSign]

/-- Two indices in front of a set anticommute. -/
theorem indexSign_mul_indexSign {i j : ι} {J : Finset ι} (h : i ≠ j) (hi : i ∉ J) (hj : j ∉ J) :
    indexSign i J * indexSign j (insert i J) = -(indexSign j J * indexSign i (insert j J)) := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [indexSign_insert_of_lt h hi, indexSign_insert_of_gt h, mul_neg, mul_comm]
  · rw [indexSign_insert_of_lt h hj, indexSign_insert_of_gt h, mul_neg, neg_neg, mul_comm]

variable {M W : Type*} [AddCommGroup M] [Module A M] [AddCommGroup W] [Module A W]

/-- The differential of the Koszul complex of the elements `f i` with `i` in `T`. -/
def koszulOn (T : Finset ι) : (Finset ι → M) →ₗ[A] (Finset ι → M) where
  toFun x J := ∑ i ∈ T \ J, indexSign i J • f i • x (insert i J)
  map_add' x y := by
    funext J
    simp [Finset.sum_add_distrib]
  map_smul' a x := by
    funext J
    simp [Finset.smul_sum, smul_comm a]

theorem koszulOn_apply (T : Finset ι) (x : Finset ι → M) (J : Finset ι) :
    koszulOn f T x J = ∑ i ∈ T \ J, indexSign i J • f i • x (insert i J) :=
  rfl

/-- The value of the differential at a set depends on the values at larger sets only. -/
theorem koszulOn_congr {T : Finset ι} {x y : Finset ι → M} {J : Finset ι}
    (h : ∀ i ∈ T \ J, x (insert i J) = y (insert i J)) : koszulOn f T x J = koszulOn f T y J :=
  Finset.sum_congr rfl fun i hi => by rw [h i hi]

theorem koszulOn_comp (T : Finset ι) (q : M →ₗ[A] W) (x : Finset ι → M) (J : Finset ι) :
    koszulOn f T (fun J => q (x J)) J = q (koszulOn f T x J) := by
  simp [koszulOn_apply]

theorem koszulOn_koszulOn (T : Finset ι) (x : Finset ι → M) :
    koszulOn f T (koszulOn f T x) = 0 := by
  funext J
  simp only [koszulOn_apply, Finset.smul_sum, Pi.zero_apply]
  rw [Finset.sum_sigma']
  refine Finset.sum_involution (fun a _ => ⟨a.2, a.1⟩) ?_ ?_ ?_ fun _ _ => rfl
  · rintro ⟨i, j⟩ h
    simp only [Finset.mem_sigma, Finset.mem_sdiff, Finset.mem_insert, not_or] at h
    obtain ⟨⟨-, hi⟩, -, hji, hj⟩ := h
    have h1 (a b : ι) (y : M) : indexSign a J • f a • indexSign b (insert a J) • f b • y =
        (indexSign a J * indexSign b (insert a J)) • (f a * f b) • y := by
      rw [smul_comm (f a), smul_smul, smul_smul]
    change indexSign i J • f i • indexSign j (insert i J) • f j • x (insert j (insert i J)) +
      indexSign j J • f j • indexSign i (insert j J) • f i • x (insert i (insert j J)) = 0
    rw [h1, h1, indexSign_mul_indexSign (Ne.symm hji) hi hj, neg_smul, Finset.insert_comm i j,
      mul_comm (f i), neg_add_cancel]
  · rintro ⟨i, j⟩ h _
    simp only [Finset.mem_sigma, Finset.mem_sdiff, Finset.mem_insert, not_or] at h
    exact fun h' => h.2.2.1 (congrArg Sigma.fst h')
  · rintro ⟨i, j⟩ h
    simp only [Finset.mem_sigma, Finset.mem_sdiff, Finset.mem_insert, not_or] at h ⊢
    exact ⟨⟨h.2.1, h.2.2.2⟩, h.1.1, Ne.symm h.2.2.1, h.1.2⟩

section Insert

variable {T : Finset ι} {i : ι} (hi : i ∉ T)

include hi

/-- The differential with one more element, at a set without its index. -/
theorem koszulOn_insert_of_notMem (x : Finset ι → M) {J : Finset ι} (hJ : i ∉ J) :
    koszulOn f (insert i T) x J =
      koszulOn f T x J + indexSign i J • f i • x (insert i J) := by
  rw [koszulOn_apply, Finset.insert_sdiff_of_notMem _ hJ,
    Finset.sum_insert fun h => hi (Finset.mem_sdiff.1 h).1, add_comm, koszulOn_apply]

/-- The differential with one more element, at a set with its index. -/
theorem koszulOn_insert_insert (x : Finset ι → M) {J : Finset ι} (hJ : i ∉ J) :
    koszulOn f (insert i T) x (insert i J) =
      -indexSign i J • koszulOn f T (fun J => indexSign i J • x (insert i J)) J := by
  rw [koszulOn_apply, koszulOn_apply, Finset.smul_sum]
  have h : insert i T \ insert i J = T \ J := by
    rw [Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem hi]
  rw [h]
  refine Finset.sum_congr rfl fun a ha => ?_
  obtain ⟨haT, haJ⟩ := Finset.mem_sdiff.1 ha
  have hai : a ≠ i := fun h => hi (h ▸ haT)
  have h1 := indexSign_mul_indexSign hai haJ hJ
  have h2 : indexSign a (insert i J) =
      -indexSign i J * (indexSign a J * indexSign i (insert a J)) := by
    rw [h1, neg_mul_neg, ← mul_assoc, indexSign_mul_self, one_mul]
  rw [smul_comm (f a) (indexSign i (insert a J)), smul_smul, smul_smul, mul_assoc, ← h2,
    Finset.insert_comm]

end Insert

/-- The map `q` induces a surjection of the cycles of the Koszul complex of the elements with
indices in `T'` onto those of the complex for `T`, and only boundaries go to boundaries. -/
structure IsKoszulQuotient (T T' : Finset ι) (q : M →ₗ[A] W) : Prop where
  comm (x : Finset ι → M) {J : Finset ι} (hJ : J ⊆ T) :
    koszulOn f T (fun J => q (x J)) J = q (koszulOn f T' x J)
  exists_cycle (z : Finset ι → W) (hz : ∀ J ⊆ T, koszulOn f T z J = 0) :
    ∃ x : Finset ι → M, (∀ J ⊆ T', koszulOn f T' x J = 0) ∧ ∀ J ⊆ T, q (x J) = z J
  exists_boundary (x : Finset ι → M) (hx : ∀ J ⊆ T', koszulOn f T' x J = 0) (b : Finset ι → W)
    (hb : ∀ J ⊆ T, koszulOn f T b J = q (x J)) :
    ∃ b' : Finset ι → M, ∀ J ⊆ T', koszulOn f T' b' J = x J

/-- The elements `f i` with `i` in `E` form a regular sequence in a suitable order. -/
inductive IsRegularFamily {ι A : Type*} [CommRing A] (f : ι → A) : Finset ι → Prop
  | empty : IsRegularFamily f ∅
  | cons {E : Finset ι} {i : ι} (hE : IsRegularFamily f E) (hi : i ∉ E)
    (h : ∀ a, f i * a ∈ Ideal.span (f '' E) → a ∈ Ideal.span (f '' E)) :
    IsRegularFamily f (E.cons i hi)

namespace IsKoszulQuotient

variable {f}

theorem of_bijective {T : Finset ι} {q : M →ₗ[A] W} (hq : Function.Bijective q) :
    IsKoszulQuotient f T T q where
  comm x J _ := koszulOn_comp f T q x J
  exists_cycle z hz := by
    choose x hx using fun J => hq.2 (z J)
    exact ⟨x, fun J hJ => hq.1 (by
      rw [← koszulOn_comp, koszulOn_congr f fun a _ => hx _, hz J hJ, map_zero]), fun J _ => hx J⟩
  exists_boundary x _ b hb := by
    choose b' hb' using fun J => hq.2 (b J)
    exact ⟨b', fun J hJ => hq.1 (by
      rw [← koszulOn_comp, koszulOn_congr f fun a _ => hb' _, hb J hJ])⟩

theorem of_isSMulRegular {T : Finset ι} {i : ι} (hi : i ∉ T) (hreg : IsSMulRegular M (f i))
    {q : M →ₗ[A] W} (hq : Function.Surjective q) (hker : ∀ m, q m = 0 ↔ ∃ m', f i • m' = m) :
    IsKoszulQuotient f T (insert i T) q := by
  have hT {J : Finset ι} (hJ : J ⊆ T) : i ∉ J := fun h => hi (hJ h)
  have hT' {J : Finset ι} (hJ : J ⊆ T) {a : ι} (ha : a ∈ T \ J) : insert a J ⊆ T :=
    Finset.insert_subset (Finset.mem_sdiff.1 ha).1 hJ
  -- a chain for `insert i T` from its values without and with the index `i`
  have hjoin (x₀ y : Finset ι → M) : ∃ x : Finset ι → M, ∀ J ⊆ T, x J = x₀ J ∧
      indexSign i J • x (insert i J) = y J ∧
      koszulOn f (insert i T) x J = koszulOn f T x₀ J + f i • y J ∧
      koszulOn f (insert i T) x (insert i J) = -indexSign i J • koszulOn f T y J := by
    let x : Finset ι → M := fun J =>
      if i ∈ J then indexSign i (J.erase i) • y (J.erase i) else x₀ J
    have h0 (J) (hJ : J ⊆ T) : x J = x₀ J := if_neg (hT hJ)
    have h1 (J) (hJ : J ⊆ T) : indexSign i J • x (insert i J) = y J := by
      simp only [x, Finset.mem_insert_self, if_true, Finset.erase_insert (hT hJ), smul_smul,
        indexSign_mul_self, one_smul]
    refine ⟨x, fun J hJ => ⟨h0 J hJ, h1 J hJ, ?_, ?_⟩⟩
    · rw [koszulOn_insert_of_notMem f hi x (hT hJ), smul_comm, h1 J hJ]
      exact congrArg (· + _) (koszulOn_congr f fun a ha => h0 _ (hT' hJ ha))
    · rw [koszulOn_insert_insert f hi x (hT hJ)]
      exact congrArg (_ • ·) (koszulOn_congr f fun a ha => h1 _ (hT' hJ ha))
  have hsub {P : Finset ι → Prop} (h0 : ∀ J ⊆ T, P J) (h1 : ∀ J ⊆ T, P (insert i J))
      (J : Finset ι) (hJ : J ⊆ insert i T) : P J := by
    by_cases h : i ∈ J
    · rw [← Finset.insert_erase h]
      exact h1 _ (Finset.subset_insert_iff.1 hJ)
    · exact h0 J ((Finset.subset_insert_iff_of_notMem h).1 hJ)
  constructor
  · intro x J hJ
    rw [koszulOn_comp, koszulOn_insert_of_notMem f hi x (hT hJ), map_add, smul_comm,
      (hker _).2 ⟨_, rfl⟩, add_zero]
  · intro z hz
    choose x₀ hx₀ using fun J => hq (z J)
    have h1 (J : Finset ι) : ∃ y, J ⊆ T → f i • y = -koszulOn f T x₀ J := by
      by_cases hJ : J ⊆ T
      · obtain ⟨y, hy⟩ := (hker (-koszulOn f T x₀ J)).1 (by
          rw [map_neg, ← koszulOn_comp, koszulOn_congr f fun a _ => hx₀ _, hz J hJ, neg_zero])
        exact ⟨y, fun _ => hy⟩
      · exact ⟨0, fun h => absurd h hJ⟩
    choose y hy using h1
    obtain ⟨x, hx⟩ := hjoin x₀ y
    refine ⟨x, hsub (fun J hJ => ?_) fun J hJ => ?_, fun J hJ => by rw [(hx J hJ).1, hx₀]⟩
    · rw [(hx J hJ).2.2.1, hy J hJ, add_neg_cancel]
    · have h2 : f i • koszulOn f T y J = 0 := by
        rw [← Pi.smul_apply, ← map_smul,
          koszulOn_congr f (y := -koszulOn f T x₀) fun a ha => hy _ (hT' hJ ha), map_neg,
          koszulOn_koszulOn, neg_zero, Pi.zero_apply]
      rw [(hx J hJ).2.2.2, hreg (h2.trans (smul_zero _).symm), smul_zero]
  · intro x hx b hb
    choose b₀ hb₀ using fun J => hq (b J)
    have h1 (J : Finset ι) : ∃ c, J ⊆ T → f i • c = x J - koszulOn f T b₀ J := by
      by_cases hJ : J ⊆ T
      · obtain ⟨c, hc⟩ := (hker (x J - koszulOn f T b₀ J)).1 (by
          rw [map_sub, ← koszulOn_comp, koszulOn_congr f fun a _ => hb₀ _, hb J hJ, sub_self])
        exact ⟨c, fun _ => hc⟩
      · exact ⟨0, fun h => absurd h hJ⟩
    choose c hc using h1
    obtain ⟨b', hb'⟩ := hjoin b₀ c
    refine ⟨b', hsub (fun J hJ => ?_) fun J hJ => ?_⟩
    · rw [(hb' J hJ).2.2.1, hc J hJ, add_sub_cancel]
    · have h2 := hx J (hJ.trans (Finset.subset_insert i T))
      have h3 : f i • (koszulOn f T c J + indexSign i J • x (insert i J)) = 0 := by
        rw [koszulOn_insert_of_notMem f hi x (hT hJ)] at h2
        rw [smul_add, ← Pi.smul_apply, ← map_smul,
          koszulOn_congr f (y := x - koszulOn f T b₀) fun a ha => hc _ (hT' hJ ha), map_sub,
          koszulOn_koszulOn, sub_zero, smul_comm, h2]
      have h4 := eq_neg_of_add_eq_zero_left (hreg (h3.trans (smul_zero _).symm))
      rw [(hb' J hJ).2.2.2, h4, neg_smul_neg, smul_smul, indexSign_mul_self, one_smul]

variable {M' : Type*} [AddCommGroup M'] [Module A M'] {T T' T'' : Finset ι}

theorem trans {q : M' →ₗ[A] W} {q' : M →ₗ[A] M'} (h : IsKoszulQuotient f T T' q)
    (h' : IsKoszulQuotient f T' T'' q') (hT : T ⊆ T') (hT' : T' ⊆ T'') :
    IsKoszulQuotient f T T'' (q ∘ₗ q') where
  comm x J hJ := (h.comm _ hJ).trans (congrArg q (h'.comm x (hJ.trans hT)))
  exists_cycle z hz := by
    obtain ⟨y, hy, hyz⟩ := h.exists_cycle z hz
    obtain ⟨x, hx, hxy⟩ := h'.exists_cycle y hy
    exact ⟨x, hx, fun J hJ => (congrArg q (hxy J (hJ.trans hT))).trans (hyz J hJ)⟩
  exists_boundary x hx b hb := by
    obtain ⟨b', hb'⟩ := h.exists_boundary (fun J => q' (x J)) (fun J hJ => by
      rw [h'.comm x hJ, hx J (hJ.trans hT'), map_zero]) b hb
    exact h'.exists_boundary x hx b' hb'

/-- The Koszul complex of a regular family and further elements, modulo the ideal of the family. -/
theorem of_isRegularFamily {E : Finset ι} (h : IsRegularFamily f E) {T : Finset ι}
    (hT : Disjoint T E) :
    IsKoszulQuotient f T (T ∪ E) (Submodule.mkQ (Ideal.span (f '' E))) := by
  induction h generalizing T with
  | empty =>
    have hinj : Function.Injective (Submodule.mkQ (Ideal.span (f '' (∅ : Finset ι)))) := by
      rw [← LinearMap.ker_eq_bot]
      simp
    rw [Finset.union_empty]
    exact IsKoszulQuotient.of_bijective ⟨hinj, Submodule.mkQ_surjective _⟩
  | @cons E i hE hi h ih =>
    have hiT : i ∉ T := Finset.disjoint_right.1 hT (Finset.mem_cons_self i E)
    have hTE : Disjoint (insert i T) E := Finset.disjoint_insert_left.2
      ⟨hi, hT.mono_right (Finset.subset_cons hi)⟩
    have hspan : Ideal.span (f '' (E.cons i hi)) = Ideal.span (insert (f i) (f '' E)) := by
      rw [Finset.coe_cons, Set.image_insert_eq]
    have hle : Ideal.span (f '' E) ≤ Ideal.span (f '' (E.cons i hi)) :=
      hspan.ge.trans' (Ideal.span_mono (Set.subset_insert _ _))
    have h1 : IsKoszulQuotient f T (insert i T) (Submodule.factor hle) := by
      refine of_isSMulRegular hiT (.of_right_eq_zero_of_smul fun m hm => ?_)
        (Submodule.factor_surjective _) fun m => ?_
      · obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ m
        rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hm
        exact (Submodule.Quotient.mk_eq_zero _).2 (h a hm)
      · obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ m
        rw [Submodule.factor_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hspan,
          Ideal.mem_span_insert']
        constructor
        · rintro ⟨b, hb⟩
          refine ⟨Submodule.mkQ _ (-b), ?_⟩
          rw [← map_smul, eq_comm, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero]
          convert hb using 1
          rw [smul_eq_mul]
          ring
        · rintro ⟨m, hm⟩
          obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ m
          refine ⟨-b, ?_⟩
          rw [← map_smul, eq_comm, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero] at hm
          convert hm using 1
          rw [smul_eq_mul]
          ring
    have h2 := h1.trans (ih hTE) (Finset.subset_insert i T) Finset.subset_union_left
    rw [Submodule.factor_comp_mk] at h2
    convert h2 using 1
    ext a
    simp only [Finset.mem_union, Finset.mem_cons, Finset.mem_insert]
    tauto

end IsKoszulQuotient

end StatementNotions.WebsterWilliamson
