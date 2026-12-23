import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.PairMap
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Resolution
import Mathlib.Data.Fintype.BigOperators

/-!
# Maps at one pair of rows commute

Maps at two different pairs commute, and a map at a pair commutes with the Koszul differentials
when its matrices commute with those of the two rows.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

/-- The transpose of a map given by matrices acting on functions of the sets of two rows. -/
def localMap {R : Type*} [CommRing R] (U : Fin 2 → Matrix (Fin 2) (Fin 2) R)
    (h : Finset (Fin 2) → R) (L : Finset (Fin 2)) : R :=
  ∑ T, localEntry U L T * h T

lemma univ_finset_fin_two :
    (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, Finset.univ} := by
  decide

lemma localMap_eq {R : Type*} [CommRing R] (U : Fin 2 → Matrix (Fin 2) (Fin 2) R)
    (h : Finset (Fin 2) → R) :
    localMap U h ∅ = U 0 0 0 * h ∅ + U 0 0 1 * h Finset.univ ∧
      localMap U h Finset.univ = U 0 1 0 * h ∅ + U 0 1 1 * h Finset.univ ∧
      localMap U h {0} = U 1 0 0 * h {0} + U 1 0 1 * h {1} ∧
      localMap U h {1} = U 1 1 0 * h {0} + U 1 1 1 * h {1} := by
  simp only [localMap, univ_finset_fin_two]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [localEntry, localIndex]

lemma koszulDifferential_two {R : Type*} [CommRing R] (a b : Fin 2 → R)
    (h : Finset (Fin 2) → R) :
    koszulDifferential a b h ∅ = b 0 * h {0} + b 1 * h {1} ∧
      koszulDifferential a b h Finset.univ = -(a 0 * h {1}) + a 1 * h {0} ∧
      koszulDifferential a b h {0} = a 0 * h ∅ + b 1 * h Finset.univ ∧
      koszulDifferential a b h {1} = a 1 * h ∅ - b 0 * h Finset.univ := by
  rw [koszulDifferential_eq_sum]
  simp only [Fin.sum_univ_two, koszulTerm, koszulSign]
  have e : symmDiff (∅ : Finset (Fin 2)) {0} = {0} ∧ symmDiff (∅ : Finset (Fin 2)) {1} = {1} ∧
      symmDiff (Finset.univ : Finset (Fin 2)) {0} = {1} ∧
      symmDiff (Finset.univ : Finset (Fin 2)) {1} = {0} ∧
      symmDiff ({0} : Finset (Fin 2)) {0} = ∅ ∧
      symmDiff ({0} : Finset (Fin 2)) {1} = Finset.univ ∧
      symmDiff ({1} : Finset (Fin 2)) {0} = Finset.univ ∧
      symmDiff ({1} : Finset (Fin 2)) {1} = ∅ := by decide
  have k : ((Finset.univ : Finset (Fin 2)).filter fun r => (0 : Fin 2) < r).card = 1 ∧
      ((Finset.univ : Finset (Fin 2)).filter fun r => (1 : Fin 2) < r).card = 0 ∧
      (({0} : Finset (Fin 2)).filter fun r => (0 : Fin 2) < r).card = 0 ∧
      (({0} : Finset (Fin 2)).filter fun r => (1 : Fin 2) < r).card = 0 ∧
      (({1} : Finset (Fin 2)).filter fun r => (0 : Fin 2) < r).card = 1 ∧
      (({1} : Finset (Fin 2)).filter fun r => (1 : Fin 2) < r).card = 0 := by decide
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := e
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := k
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [e1, e2, e3, e4, e6, e7, k1, k2, k3, k4, k5, k6] <;> ring

/-- A chain map between two factorizations with two rows, given by matrices. -/
lemma localMap_koszulDifferential {R : Type*} [CommRing R] (a b a' b' : Fin 2 → R)
    (U : Fin 2 → Matrix (Fin 2) (Fin 2) R)
    (hU : ∀ e, U (e + 1) * (![!![a 0, b 1; a 1, -b 0], !![b 0, b 1; a 1, -a 0]] e) =
      (![!![a' 0, b' 1; a' 1, -b' 0], !![b' 0, b' 1; a' 1, -a' 0]] e) * U e)
    (h : Finset (Fin 2) → R) :
    koszulDifferential a' b' (localMap U h) = localMap U (koszulDifferential a b h) := by
  obtain ⟨g1, g2, g3, g4⟩ := localMap_eq U h
  obtain ⟨k1, k2, k3, k4⟩ := koszulDifferential_two a' b' (localMap U h)
  obtain ⟨l1, l2, l3, l4⟩ := localMap_eq U (koszulDifferential a b h)
  obtain ⟨d1, d2, d3, d4⟩ := koszulDifferential_two a b h
  have hU' : ∀ e i j, (U (e + 1) * (![!![a 0, b 1; a 1, -b 0], !![b 0, b 1; a 1, -a 0]] e)) i j =
      ((![!![a' 0, b' 1; a' 1, -b' 0], !![b' 0, b' 1; a' 1, -a' 0]] e) * U e) i j :=
    fun e i j => by rw [hU e]
  have h000 := hU' 0 0 0; have h001 := hU' 0 0 1; have h010 := hU' 0 1 0; have h011 := hU' 0 1 1
  have h100 := hU' 1 0 0; have h101 := hU' 1 0 1; have h110 := hU' 1 1 0; have h111 := hU' 1 1 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h000 h001 h010 h011 h100 h101 h110 h111
  funext L
  have hL : L = ∅ ∨ L = {0} ∨ L = {1} ∨ L = Finset.univ := by revert L; decide
  rcases hL with rfl | rfl | rfl | rfl
  · rw [k1, l1, g3, g4, d1, d2]
    linear_combination -(h {0}) * h100 - h {1} * h101
  · rw [k3, l3, g1, g2, d3, d4]
    linear_combination -(h ∅) * h000 - h Finset.univ * h001
  · rw [k4, l4, g1, g2, d3, d4]
    linear_combination -(h ∅) * h010 - h Finset.univ * h011
  · rw [k2, l2, g3, g4, d1, d2]
    linear_combination -(h {0}) * h110 - h {1} * h111

lemma neg_one_pow_card_eq {R : Type*} [CommRing R] {T L : Finset (Fin 2)}
    (h : (localIndex T).1 = (localIndex L).1) :
    ((-1 : R)) ^ T.card = (-1) ^ L.card := by
  have h' : T.card % 2 = L.card % 2 := congrArg Fin.val h
  rw [neg_one_pow_eq_pow_mod_two, h', ← neg_one_pow_eq_pow_mod_two]

namespace PairMap

variable {N K : ℕ} {R : Type*} [CommRing R]

lemma row_inj {c c' : Fin N} {t t' : Fin 2} :
    row (K := K) c t = row c' t' ↔ c = c' ∧ t = t' := by
  simp [row, Fin.castAdd_inj, Prod.ext_iff]

lemma mem_replaceSet {c : Fin N} {S : Finset (Fin (N * 2 + K))}
    {T : Finset (Fin 2)} {r : Fin (N * 2 + K)} :
    r ∈ replaceSet c S T ↔
      (r ∈ S ∧ ∀ t, row c t ≠ r) ∨ ∃ t ∈ T, row c t = r := by
  simp [replaceSet]

lemma mem_localSet {c : Fin N} {S : Finset (Fin (N * 2 + K))} {t : Fin 2} :
    t ∈ localSet c S ↔ row c t ∈ S := by
  simp [localSet]

@[simp] lemma localSet_replaceSet (c : Fin N) (S : Finset (Fin (N * 2 + K)))
    (T : Finset (Fin 2)) : localSet c (replaceSet c S T) = T := by
  ext t
  simp [mem_localSet, mem_replaceSet, row_inj]

@[simp] lemma replaceSet_replaceSet (c : Fin N) (S : Finset (Fin (N * 2 + K)))
    (T T' : Finset (Fin 2)) :
    replaceSet c (replaceSet c S T) T' = replaceSet c S T' := by
  ext r
  simp only [mem_replaceSet]
  constructor
  · rintro (⟨⟨h, -⟩ | ⟨t, -, rfl⟩, h'⟩ | h)
    · exact Or.inl ⟨h, h'⟩
    · exact absurd rfl (h' t)
    · exact Or.inr h
  · rintro (⟨h, h'⟩ | h)
    · exact Or.inl ⟨Or.inl ⟨h, h'⟩, h'⟩
    · exact Or.inr h

lemma localSet_replaceSet_of_ne {b c : Fin N} (h : b ≠ c)
    (S : Finset (Fin (N * 2 + K))) (T : Finset (Fin 2)) :
    localSet b (replaceSet c S T) = localSet b S := by
  ext t
  simp [mem_localSet, mem_replaceSet, row_inj, Ne.symm h]

lemma replaceSet_comm {b c : Fin N} (h : b ≠ c) (S : Finset (Fin (N * 2 + K)))
    (T T' : Finset (Fin 2)) :
    replaceSet b (replaceSet c S T) T' = replaceSet c (replaceSet b S T') T := by
  ext r
  simp only [mem_replaceSet]
  constructor
  · rintro (⟨⟨h₁, h₂⟩ | ⟨t, ht, rfl⟩, h'⟩ | ⟨t, ht, rfl⟩)
    · exact Or.inl ⟨Or.inl ⟨h₁, h'⟩, h₂⟩
    · exact Or.inr ⟨t, ht, rfl⟩
    · exact Or.inl ⟨Or.inr ⟨t, ht, rfl⟩, fun u e => h (row_inj.1 e).1.symm⟩
  · rintro (⟨⟨h₁, h₂⟩ | ⟨t, ht, rfl⟩, h'⟩ | ⟨t, ht, rfl⟩)
    · exact Or.inl ⟨Or.inl ⟨h₁, h'⟩, h₂⟩
    · exact Or.inr ⟨t, ht, rfl⟩
    · exact Or.inl ⟨Or.inr ⟨t, ht, rfl⟩, fun u e => h (row_inj.1 e).1⟩

lemma map_apply (c : Fin N)
    (U : Fin 2 → Matrix (Fin 2) (Fin 2) (R)) (f : Finset (Fin (N * 2 + K)) → R)
    (S : Finset (Fin (N * 2 + K))) :
    map c U f S = ∑ T, localEntry U (localSet c S) T * f (replaceSet c S T) :=
  rfl

lemma map_comm {b c : Fin N} (h : b ≠ c)
    (U V : Fin 2 → Matrix (Fin 2) (Fin 2) (R)) (f : Finset (Fin (N * 2 + K)) → R) :
    map b U (map c V f) = map c V (map b U f) := by
  funext S
  simp only [map_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun T' _ => ?_
  rw [localSet_replaceSet_of_ne h, localSet_replaceSet_of_ne h.symm, replaceSet_comm h]
  ring

/-- Two maps at one pair of rows compose by multiplying their matrices. -/
lemma map_map (c : Fin N)
    (U V : Fin 2 → Matrix (Fin 2) (Fin 2) R) (f : Finset (Fin (N * 2 + K)) → R) :
    map c U (map c V f) = map c (fun e => U e * V e) f := by
  funext S
  simp only [map_apply, localSet_replaceSet, replaceSet_replaceSet, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [← Finset.sum_mul]
  refine congrArg (· * _) ?_
  have cases4 : ∀ X : Finset (Fin 2), X = ∅ ∨ X = {0} ∨ X = {1} ∨ X = Finset.univ := by decide
  rw [univ_finset_fin_two, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  rcases cases4 (localSet c S) with h | h | h | h <;>
    rcases cases4 T with rfl | rfl | rfl | rfl <;> rw [h] <;>
    simp [localEntry, localIndex, Matrix.mul_apply, Fin.sum_univ_two]

lemma row_val (c : Fin N) (t : Fin 2) :
    (row (K := K) c t : ℕ) = t.1 + 2 * c.1 :=
  rfl

/-- The rows after the two rows of `c`, as a sign. -/
def laterSign (c : Fin N) (S : Finset (Fin (N * 2 + K))) : R :=
  (-1) ^ (S.filter fun r => row c 1 < r).card

lemma koszulSign_row (c : Fin N) (S : Finset (Fin (N * 2 + K))) (t : Fin 2) :
    koszulSign S (row c t) =
      laterSign (R := R) c S * (koszulSign (localSet c S) t : R) := by
  rw [koszulSign, laterSign, koszulSign, ← pow_add]
  congr 1
  have hu : S.filter (row c t < ·) = S.filter (row c 1 < ·) ∪
      ((localSet c S).filter (t < ·)).image (row c) := by
    ext r
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, mem_localSet, Fin.lt_def,
      row_val]
    constructor
    · rintro ⟨hr, h⟩
      by_cases h1 : (row (K := K) c 1).1 < r.1
      · exact Or.inl ⟨hr, by simpa [row_val] using h1⟩
      · refine Or.inr ⟨1, ⟨?_, ?_⟩, ?_⟩
        · convert hr
          apply Fin.ext
          simp only [row_val] at h1 ⊢
          omega
        · simp only [row_val] at h1
          have := t.2
          simp only [Fin.val_one] at h1 ⊢
          omega
        · apply Fin.ext
          simp only [row_val] at h1 ⊢
          have := t.2
          simp only [Fin.val_one] at h1 ⊢
          omega
    · rintro (⟨hr, h⟩ | ⟨u, ⟨hu, h⟩, rfl⟩)
      · have := t.2
        simp only [Fin.val_one] at h
        exact ⟨hr, by omega⟩
      · exact ⟨hu, by rw [row_val]; omega⟩
  rw [hu, Finset.card_union_of_disjoint, Finset.card_image_of_injective]
  · exact fun u v h => (row_inj.1 h).2
  · rw [Finset.disjoint_left]
    intro r hr hr'
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hr'
    have h := (Finset.mem_filter.1 hr).2
    rw [Fin.lt_def, row_val, row_val] at h
    have := u.2
    simp only [Fin.val_one] at h
    omega

lemma symmDiff_row (c : Fin N) (S : Finset (Fin (N * 2 + K))) (t : Fin 2) :
    symmDiff S {row c t} = replaceSet c S (symmDiff (localSet c S) {t}) := by
  ext r
  simp only [Finset.mem_symmDiff, Finset.mem_singleton, mem_replaceSet, mem_localSet]
  constructor
  · rintro (⟨hr, hne⟩ | ⟨rfl, hr⟩)
    · by_cases h : ∃ u, row c u = r
      · obtain ⟨u, rfl⟩ := h
        exact Or.inr ⟨u, Or.inl ⟨hr, fun e => hne (congrArg _ e)⟩, rfl⟩
      · exact Or.inl ⟨hr, fun u e => h ⟨u, e⟩⟩
    · exact Or.inr ⟨t, Or.inr ⟨rfl, hr⟩, rfl⟩
  · rintro (⟨hr, hne⟩ | ⟨u, ⟨hu, hne⟩ | ⟨rfl, hu⟩, rfl⟩)
    · exact Or.inl ⟨hr, fun e => hne t e.symm⟩
    · exact Or.inl ⟨hu, fun e => hne (row_inj.1 e).2⟩
    · exact Or.inr ⟨rfl, hu⟩

lemma sum_pairTerms (c : Fin N) (a b : Fin (N * 2 + K) → R)
    (g : Finset (Fin (N * 2 + K)) → R) (S : Finset (Fin (N * 2 + K))) :
    ∑ t, koszulTerm a b (row c t) g S = laterSign (R := R) c S *
      koszulDifferential (a ∘ row c) (b ∘ row c)
        (fun T => g (replaceSet c S T)) (localSet c S) := by
  rw [koszulDifferential_eq_sum, LinearMap.sum_apply, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [koszulTerm, LinearMap.coe_mk, AddHom.coe_mk, koszulSign_row,
    symmDiff_row, Function.comp_apply, mem_localSet]
  ring

/-- The basis vectors with the rows at `c` removed. -/
def outerSet (c : Fin N) (S : Finset (Fin (N * 2 + K))) :
    Finset (Fin (N * 2 + K)) :=
  replaceSet c S ∅

lemma koszulSign_replaceSet (c : Fin N) (S : Finset (Fin (N * 2 + K)))
    {i : Fin (N * 2 + K)} (hi : ∀ t, row c t ≠ i) (T : Finset (Fin 2)) :
    (koszulSign (replaceSet c S T) i : R) = koszulSign (outerSet c S) i *
      (if i.1 < 2 * c.1 then (-1) ^ T.card else 1) := by
  have h0 := hi 0
  have h1 := hi 1
  simp only [ne_eq, Fin.ext_iff, row_val, Fin.val_one, Fin.val_zero] at h0 h1
  unfold koszulSign outerSet
  by_cases h : i.1 < 2 * c.1
  · rw [if_pos h, ← pow_add]
    congr 1
    rw [← Finset.card_image_of_injective T
      (fun u v e => (row_inj.1 e).2 : Function.Injective (row (K := K) c)),
      ← Finset.card_union_of_disjoint]
    · congr 1
      ext r
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, mem_replaceSet,
        Finset.notMem_empty, false_and, exists_false, or_false]
      constructor
      · rintro ⟨hr | hr, hlt⟩
        · exact Or.inl ⟨hr, hlt⟩
        · exact Or.inr hr
      · rintro (⟨hr, hlt⟩ | ⟨t, ht, rfl⟩)
        · exact ⟨Or.inl hr, hlt⟩
        · exact ⟨Or.inr ⟨t, ht, rfl⟩, by rw [Fin.lt_def, row_val]; omega⟩
    · rw [Finset.disjoint_left]
      intro r hr hr'
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hr'
      have hu := (Finset.mem_filter.1 hr).1
      simp only [mem_replaceSet, Finset.notMem_empty, false_and, exists_false, or_false] at hu
      exact hu.2 u rfl
  · rw [if_neg h, mul_one]
    congr 2
    ext r
    simp only [Finset.mem_filter, mem_replaceSet, Finset.notMem_empty, false_and, exists_false,
      or_false]
    constructor
    · rintro ⟨hr | ⟨t, -, rfl⟩, hlt⟩
      · exact ⟨hr, hlt⟩
      · rw [Fin.lt_def, row_val] at hlt
        have := t.2
        omega
    · rintro ⟨hr, hlt⟩
      exact ⟨Or.inl hr, hlt⟩

lemma replaceSet_localSet (c : Fin N) (S : Finset (Fin (N * 2 + K))) :
    replaceSet c S (localSet c S) = S := by
  ext r
  simp only [mem_replaceSet, mem_localSet]
  constructor
  · rintro (⟨h, -⟩ | ⟨t, h, rfl⟩) <;> exact h
  · intro h
    by_cases h' : ∃ t, row c t = r
    · obtain ⟨t, rfl⟩ := h'
      exact Or.inr ⟨t, h, rfl⟩
    · exact Or.inl ⟨h, fun t e => h' ⟨t, e⟩⟩

lemma koszulTerm_map (c : Fin N) {a b a' b' : Fin (N * 2 + K) → R}
    {i : Fin (N * 2 + K)} (hi : ∀ t, row c t ≠ i) (ha : a' i = a i) (hb : b' i = b i)
    (U : Fin 2 → Matrix (Fin 2) (Fin 2) (R)) (f : Finset (Fin (N * 2 + K)) → R) :
    koszulTerm a' b' i (map c U f) = map c U (koszulTerm a b i f) := by
  funext S
  have hS : localSet c (symmDiff S {i}) = localSet c S := by
    ext t
    simp [mem_localSet, Finset.mem_symmDiff, hi t]
  simp only [koszulTerm, LinearMap.coe_mk, AddHom.coe_mk, map_apply, hS, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  have hm : i ∈ replaceSet c S T ↔ i ∈ S := by
    simp [mem_replaceSet, hi]
  have hr : replaceSet c (symmDiff S {i}) T = symmDiff (replaceSet c S T) {i} := by
    ext r
    by_cases hr : r = i
    · subst hr
      simp [Finset.mem_symmDiff, mem_replaceSet, hi]
    · simp [Finset.mem_symmDiff, mem_replaceSet, hr]
  by_cases he : (localIndex (localSet c S)).1 = (localIndex T).1
  · have hsg : (koszulSign (replaceSet c S T) i : R) = koszulSign S i := by
      conv_rhs => rw [← replaceSet_localSet c S]
      rw [koszulSign_replaceSet c S hi, koszulSign_replaceSet c S hi,
        neg_one_pow_card_eq he]
    simp only [hm, hsg, hr, ha, hb]
    ring
  · simp [localEntry, he]

lemma laterSign_replaceSet (c : Fin N) (S : Finset (Fin (N * 2 + K)))
    (T : Finset (Fin 2)) : laterSign (R := R) c (replaceSet c S T) = laterSign (R := R) c S := by
  unfold laterSign
  congr 2
  ext r
  simp only [Finset.mem_filter, mem_replaceSet]
  constructor
  · rintro ⟨⟨h, -⟩ | ⟨t, -, rfl⟩, hlt⟩
    · exact ⟨h, hlt⟩
    · rw [Fin.lt_def, row_val, row_val] at hlt
      have := t.2
      simp only [Fin.val_one] at hlt
      omega
  · rintro ⟨h, hlt⟩
    refine ⟨Or.inl ⟨h, fun t e => ?_⟩, hlt⟩
    rw [← e, Fin.lt_def, row_val, row_val] at hlt
    have := t.2
    simp only [Fin.val_one] at hlt
    omega

/-- The rows of `c` of the two factorizations, when the matrices commute with the small ones. -/
lemma pairTerms_map (c : Fin N) (a b a' b' : Fin (N * 2 + K) → R)
    (U : Fin 2 → Matrix (Fin 2) (Fin 2) (R))
    (hU : ∀ e, U (e + 1) * (![!![a (row c 0), b (row c 1);
          a (row c 1), -b (row c 0)],
        !![b (row c 0), b (row c 1);
          a (row c 1), -a (row c 0)]] e) =
      (![!![a' (row c 0), b' (row c 1);
          a' (row c 1), -b' (row c 0)],
        !![b' (row c 0), b' (row c 1);
          a' (row c 1), -a' (row c 0)]] e) * U e)
    (f : Finset (Fin (N * 2 + K)) → R) :
    ∑ t, koszulTerm a' b' (row c t) (map c U f) =
      map c U (∑ t, koszulTerm a b (row c t) f) := by
  funext S
  rw [Finset.sum_apply, sum_pairTerms, map_apply]
  have hl : (fun T => map c U f (replaceSet c S T)) =
      localMap U fun T => f (replaceSet c S T) := by
    funext T
    simp only [map_apply, localSet_replaceSet, replaceSet_replaceSet]
    rfl
  have hk := localMap_koszulDifferential (a ∘ row c) (b ∘ row c)
    (a' ∘ row c) (b' ∘ row c) U
    (by simp only [Function.comp_apply]; exact hU) (fun T => f (replaceSet c S T))
  rw [hl, hk, localMap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.sum_apply, sum_pairTerms, localSet_replaceSet, laterSign_replaceSet]
  simp only [replaceSet_replaceSet]
  ring

/-- A scalar matrix at a pair of rows acts as the scalar. -/
lemma map_smul_one (c : Fin N) (x : R)
    (f : Finset (Fin (N * 2 + K)) → R) :
    map c (fun _ => x • (1 : Matrix (Fin 2) (Fin 2) R)) f = x • f := by
  funext S
  rw [map_apply, Finset.sum_eq_single (localSet c S), replaceSet_localSet]
  · simp [localEntry]
  · intro T _ hT
    have hne : ∀ A B : Finset (Fin 2), localIndex A = localIndex B → A = B := by decide
    refine mul_eq_zero_of_left ?_ _
    simp only [localEntry, ite_eq_right_iff]
    intro h
    simp only [Matrix.smul_apply, Matrix.one_apply]
    rw [if_neg fun h' => hT (hne _ _ (Prod.ext h h')).symm, smul_zero]
  · simp

lemma replaceSet_eq_union (c : Fin N) (S : Finset (Fin (N * 2 + K))) (T : Finset (Fin 2)) :
    replaceSet c S T = outerSet c S ∪ T.image (row c) := by
  simp [outerSet, replaceSet]

lemma disjoint_outerSet (c : Fin N) (S : Finset (Fin (N * 2 + K))) (T : Finset (Fin 2)) :
    Disjoint (outerSet c S) (T.image (row c)) := by
  rw [Finset.disjoint_left]
  intro r hr hr'
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hr'
  simp only [outerSet, mem_replaceSet, Finset.notMem_empty, false_and, exists_false,
    or_false] at hr
  exact hr.2 t rfl

lemma sum_replaceSet (c : Fin N) (S : Finset (Fin (N * 2 + K))) (T : Finset (Fin 2))
    (g : Fin (N * 2 + K) → ℤ) :
    ∑ r ∈ replaceSet c S T, g r = ∑ r ∈ outerSet c S, g r + ∑ t ∈ T, g (row c t) := by
  rw [replaceSet_eq_union, Finset.sum_union (disjoint_outerSet c S T),
    Finset.sum_image fun u _ v _ e => (row_inj.1 e).2]

lemma card_replaceSet (c : Fin N) (S : Finset (Fin (N * 2 + K))) (T : Finset (Fin 2)) :
    (replaceSet c S T).card = (outerSet c S).card + T.card := by
  rw [replaceSet_eq_union, Finset.card_union_of_disjoint (disjoint_outerSet c S T),
    Finset.card_image_of_injective _ fun u v e => (row_inj.1 e).2]

end PairMap

end Canon.LinkHomology.KhovanovRozansky
