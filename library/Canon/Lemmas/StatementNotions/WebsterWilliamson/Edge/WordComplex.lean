import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.Normal
import Canon.Lemmas.StatementNotions.WebsterWilliamson.WordModel

/-!
# The complex of graded spaces of a braid word

The rings of the vertices of the cube of a braid word form a complex of graded spaces with two
families of operators, the variables of the first and of the last level. These complexes arise from
each other by the steps of the letters, so they are models of the Rouquier complexes.

## Main definitions

* `StatementNotions.WebsterWilliamson.Edge.outer`: the complex of a word.
* `StatementNotions.WebsterWilliamson.Edge.unitStep`, `StatementNotions.WebsterWilliamson.Edge.mulStep`:
  the steps of the positive and of the negative letters.
* `StatementNotions.WebsterWilliamson.Edge.wordFamily`: the complexes of all words.
-/

open MvPolynomial Soergel

noncomputable section

namespace StatementNotions.WebsterWilliamson

section Tail

variable {m : ℕ} (T : Finset (Fin (m + 1)))

theorem tail_erase_succ (a : Fin m) : tail (T.erase a.succ) = (tail T).erase a := by
  ext b
  simp [Fin.succ_inj]

theorem tail_erase_zero : tail (T.erase 0) = tail T := by
  ext b
  simp [Fin.succ_ne_zero]

theorem sum_eq_add_sum_tail {M : Type*} [AddCommMonoid M] (f : Fin (m + 1) → M) :
    ∑ a ∈ T, f a = (if 0 ∈ T then f 0 else 0) + ∑ a ∈ tail T, f a.succ := by
  rw [tail, Finset.sum_filter, ← Fin.sum_univ_succ fun a => if a ∈ T then f a else 0,
    ← Finset.sum_filter, Finset.filter_univ_mem]

theorem card_eq_add_card_tail : T.card = (if 0 ∈ T then 1 else 0) + (tail T).card := by
  rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones]
  exact sum_eq_add_sum_tail T fun _ => 1

theorem indexSign_succ (a : Fin m) :
    indexSign a.succ T = (if 0 ∈ T then -1 else 1) * indexSign a (tail T) := by
  have h : tail (T.filter (· < a.succ)) = (tail T).filter (· < a) := by
    ext b
    simp
  rw [indexSign, card_eq_add_card_tail, h, pow_add, indexSign]
  congr 1
  split_ifs <;> simp_all

theorem indexSign_zero : indexSign 0 T = 1 := by
  simp [indexSign]

/-- A vertex is given by its membership for the first letter and the vertex of the others. -/
theorem exists_tail_eq (b : Bool) (S : Finset (Fin m)) : ∃ T, decide (0 ∈ T) = b ∧ tail T = S := by
  cases b
  · refine ⟨S.map (Fin.succEmb m), by simp [Fin.succ_ne_zero], ?_⟩
    ext a
    simp
  · refine ⟨insert 0 (S.map (Fin.succEmb m)), by simp, ?_⟩
    ext a
    simp [Fin.succ_ne_zero]

theorem eq_of_tail_eq {T T' : Finset (Fin (m + 1))} (h : 0 ∈ T ↔ 0 ∈ T') (h' : tail T = tail T') :
    T = T' := by
  ext a
  cases a using Fin.cases with
  | zero => exact h
  | succ a => rw [← mem_tail, h', mem_tail]

theorem exists_family {b : Bool} {P : Finset (Fin m) → Type*}
    (f : ∀ T : Finset (Fin (m + 1)), decide (0 ∈ T) = b → P (tail T)) :
    ∃ F : ∀ S, P S, ∀ T h, F (tail T) = f T h := by
  let e : {T : Finset (Fin (m + 1)) // decide (0 ∈ T) = b} ≃ Finset (Fin m) :=
    .ofBijective (fun T => tail T.1) ⟨fun T T' h => Subtype.ext (eq_of_tail_eq (by
      rw [← decide_eq_decide, T.2, T'.2]) h), fun S => by
        obtain ⟨T, h, hT⟩ := exists_tail_eq b S
        exact ⟨⟨T, h⟩, hT⟩⟩
  exact ⟨(Equiv.piCongrLeft' P e.symm).symm fun T => f T.1 T.2, fun T h =>
    congrFun ((Equiv.piCongrLeft' P e.symm).apply_symm_apply fun T => f T.1 T.2) ⟨T, h⟩⟩

end Tail

namespace Edge

variable {K : Type} [CommRing K] {n : ℕ} {w : List (Fin (n - 1) × Bool)}

variable (K) in
/-- The factor of the map of a crossing. -/
def factor (a : Fin w.length) : Poly K w := if (w.get a).2 then character K a else 1

theorem isTriangular_erase {T : Finset (Fin w.length)} {a b : Fin w.length} (h : b ≠ a) :
    IsTriangular (T.erase a) b ↔ IsTriangular T b := by
  simp [IsTriangular, h]

theorem factor_mul_relation_mem (a : Fin w.length) (T : Finset (Fin w.length)) (b : Fin w.length)
    (q : Fin n) :
    factor K a * relation K w (T.erase a) (finProdFinEquiv (b.succ, q)) ∈ letterIdeal K T := by
  have h := relation_mem_letterIdeal (K := K) (T := T) b q
  by_cases ha : a ∈ T
  swap
  · rw [Finset.erase_eq_of_notMem ha]
    exact Ideal.mul_mem_left _ _ h
  by_cases hb : b = a
  · subst hb
    rw [relation_succ] at h ⊢
    by_cases hq : q = fst b
    · rw [if_pos hq] at h ⊢
      by_cases hw : (w.get b).2 = true
      · have h₁ : IsTriangular (T.erase b) b := by rw [IsTriangular, if_pos hw]; simp
        have h₂ : ¬ IsTriangular T b := by rw [IsTriangular, if_pos hw]; simp [ha]
        rw [if_neg h₂] at h
        rw [if_pos h₁, factor, if_pos hw, mul_one, mul_comm]
        exact h
      · have h₁ : ¬ IsTriangular (T.erase b) b := by rw [IsTriangular, if_neg hw]; simp
        have h₂ : IsTriangular T b := by rw [IsTriangular, if_neg hw]; exact ha
        rw [if_pos h₂, mul_one] at h
        rw [if_neg h₁]
        exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ h)
    · rw [if_neg hq] at h ⊢
      exact Ideal.mul_mem_left _ _ h
  · rw [relation_succ] at h ⊢
    simp only [isTriangular_erase hb]
    exact Ideal.mul_mem_left _ _ h

variable (K) in
/-- The map of a crossing on the rings of the vertices. -/
def edge (T : Finset (Fin w.length)) (a : Fin w.length) :
    LetterRing K (T.erase a) →ₗ[Poly K w] LetterRing K T :=
  Submodule.mapQ _ _ (LinearMap.mulLeft (Poly K w) (factor K a))
    (letterIdeal_le (J := Submodule.comap (LinearMap.mulLeft (Poly K w) (factor K a)) _)
      (factor_mul_relation_mem a T))

variable (K w) in
/-- The families of elements of the rings of all the vertices. -/
abbrev Family : Type := ∀ T : Finset (Fin w.length), LetterRing K T

variable (K w) in
/-- The differential. -/
def total : Family K w →ₗ[Poly K w] Family K w :=
  LinearMap.pi fun T => ∑ a ∈ T, indexSign a T • edge K T a ∘ₗ LinearMap.proj (T.erase a)

variable (w) in
/-- The number of the positive letters outside a vertex. -/
def missing (T : Finset (Fin w.length)) : ℕ :=
  (Finset.univ.filter fun a => (w.get a).2 ∧ a ∉ T).card

variable (K w) in
/-- The families of degree `s` in position `c`. -/
def part (s c : ℤ) : Submodule K (Family K w) :=
  Submodule.pi Set.univ fun T => if (T.card : ℤ) = c + w.countP (·.2) then
    grade K T (s - 2 * missing w T) else ⊥

theorem mem_part {s c : ℤ} {F : Family K w} : F ∈ part K w s c ↔
    ∀ T, ((T.card : ℤ) = c + w.countP (·.2) → F T ∈ grade K T (s - 2 * missing w T)) ∧
      ((T.card : ℤ) ≠ c + w.countP (·.2) → F T = 0) := by
  simp only [part, Submodule.mem_pi, Set.mem_univ, true_implies]
  refine forall_congr' fun T => ?_
  split_ifs with h <;> simp [h]

theorem exists_eq_mk (F : Family K w) :
    ∃ p : Finset (Fin w.length) → Poly K w, F = fun T => Ideal.Quotient.mk _ (p T) := by
  choose p hp using fun T => Ideal.Quotient.mk_surjective (F T)
  exact ⟨p, funext fun T => (hp T).symm⟩

theorem total_mk (p : Finset (Fin w.length) → Poly K w) (T : Finset (Fin w.length)) :
    total K w (fun T => Ideal.Quotient.mk _ (p T)) T =
      Ideal.Quotient.mk _ (∑ a ∈ T, indexSign a T • (factor K a * p (T.erase a))) := by
  rw [total, LinearMap.pi_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_zsmul]
  rfl

theorem smul_mem_part {s s' c : ℤ} (h : s + 2 = s') (x : Fin (w.length + 1) × Fin n)
    {F : Family K w} (hF : F ∈ part K w s c) : (X x : Poly K w) • F ∈ part K w s' c := by
  rw [mem_part] at hF ⊢
  refine fun T => ⟨fun h' => ?_, fun h' => by rw [Pi.smul_apply, (hF T).2 h', smul_zero]⟩
  rw [← h, show s + 2 - 2 * missing w T = 2 + (s - 2 * missing w T) by ring]
  exact SetLike.GradedMul.mul_mem (var_mem_grade x) ((hF T).1 h')

theorem missing_erase {T : Finset (Fin w.length)} {a : Fin w.length} (ha : a ∈ T) :
    missing w (T.erase a) = missing w T + if (w.get a).2 then 1 else 0 := by
  rw [missing, missing]
  split_ifs with h
  · rw [← Finset.card_insert_of_notMem (s := Finset.univ.filter fun b => (w.get b).2 ∧ b ∉ T)
      (a := a) (by simp [ha])]
    congr 1
    ext b
    by_cases hb : b = a
    · subst hb
      simpa using h
    · simp [hb]
  · rw [add_zero]
    congr 1
    ext b
    by_cases hb : b = a
    · subst hb
      simp [ha, List.get_eq_getElem .. ▸ h]
    · simp [hb]

theorem factor_mem (a : Fin w.length) : factor K a ∈
    weightedHomogeneousSubmodule K (fun _ => (2 : ℤ)) (if (w.get a).2 then 2 else 0) := by
  rw [factor]
  split_ifs
  · exact Submodule.sub_mem _ (isWeightedHomogeneous_X K _ _) (isWeightedHomogeneous_X K _ _)
  · exact isWeightedHomogeneous_one K _

theorem edge_mem_grade {T : Finset (Fin w.length)} {a : Fin w.length} (ha : a ∈ T) {s : ℤ}
    {x : LetterRing K (T.erase a)} (hx : x ∈ grade K (T.erase a) (s - 2 * missing w (T.erase a))) :
    edge K T a x ∈ grade K T (s - 2 * missing w T) := by
  obtain ⟨p, hp, rfl⟩ := hx
  have h : (if (w.get a).2 then 2 else 0) + (s - 2 * missing w (T.erase a)) =
      s - 2 * missing w T := by
    rw [missing_erase ha]
    split_ifs
    · push_cast
      ring
    · simp
  exact ⟨factor K a * p, h ▸ IsWeightedHomogeneous.mul (factor_mem a) hp, rfl⟩

theorem total_mem_part {s c c' : ℤ} (h : c + 1 = c') {F : Family K w} (hF : F ∈ part K w s c) :
    total K w F ∈ part K w s c' := by
  rw [mem_part] at hF ⊢
  intro T
  rw [total, LinearMap.pi_apply, LinearMap.sum_apply]
  have hT {a : Fin w.length} (ha : a ∈ T) := Finset.card_erase_add_one ha
  constructor
  · refine fun h' => Submodule.sum_mem _ fun a ha => ?_
    refine zsmul_mem (edge_mem_grade ha ((hF _).1 ?_)) _
    have := hT ha
    omega
  · refine fun h' => Finset.sum_eq_zero fun a ha => ?_
    rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, (hF _).2 ?_, map_zero,
      smul_zero]
    have := hT ha
    omega

section Cons

variable (l : Fin (n - 1) × Bool)

variable (K w) in
/-- A family for the later letters as a family for all letters, at the vertices with or without the
first letter. -/
def slice (b : Bool) : Family K w →ₗ[K] Family K (l :: w) :=
  LinearMap.pi fun T => if decide ((0 : Fin (w.length + 1)) ∈ T) = b then
    (incl K l T).toLinearMap ∘ₗ LinearMap.proj (tail T) else 0

theorem slice_apply (b : Bool) (F : Family K w) (T : Finset (Fin (w.length + 1))) :
    slice K w l b F T =
      if decide ((0 : Fin (w.length + 1)) ∈ T) = b then incl K l T (F (tail T)) else 0 := by
  rw [slice, LinearMap.pi_apply]
  split_ifs <;> rfl

theorem slice_mk (b : Bool) (p : Finset (Fin w.length) → Poly K w) :
    slice K w l b (fun T => Ideal.Quotient.mk _ (p T)) = fun T => Ideal.Quotient.mk _
      (if decide ((0 : Fin (w.length + 1)) ∈ T) = b then lift K w l (p (tail T)) else 0) := by
  funext T
  rw [slice_apply]
  split_ifs
  · rfl
  · exact (map_zero _).symm

theorem factor_succ (a : Fin w.length) :
    factor (w := l :: w) K a.succ = lift K w l (factor K a) := by
  have h : factor (w := l :: w) K a.succ =
      if (w.get a).2 then character (w := l :: w) K a.succ else 1 := rfl
  rw [h, factor, apply_ite (lift K w l), map_one, character, character, lift, map_sub, rename_X,
    rename_X]
  rfl

theorem incl_mk (T : Finset (Fin (l :: w).length)) (p : Poly K w) :
    incl K l T (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (lift K w l p) :=
  rfl

theorem total_slice_true (F : Family K w) :
    total K (l :: w) (slice K w l true F) = -slice K w l true (total K w F) := by
  obtain ⟨p, rfl⟩ := exists_eq_mk F
  have h (T : Finset (Fin w.length)) := total_mk p T
  funext T
  rw [slice_mk, Pi.neg_apply, slice_apply, h]
  refine (total_mk (w := l :: w) _ T).trans ?_
  refine (congrArg _ (sum_eq_add_sum_tail (m := w.length) T _)).trans ?_
  simp only [factor_succ, indexSign_succ, tail_erase_succ, tail_erase_zero, indexSign_zero,
    incl_mk]
  by_cases hT : (0 : Fin (w.length + 1)) ∈ T
  · have h₁ (a : Fin w.length) : (0 : Fin (w.length + 1)) ∈ T.erase a.succ :=
      Finset.mem_erase.2 ⟨(Fin.succ_ne_zero a).symm, hT⟩
    simp [hT, h₁]
  · have h₁ (a : Fin w.length) : (0 : Fin (w.length + 1)) ∉ T.erase a.succ :=
      fun h => hT (Finset.mem_of_mem_erase h)
    simp [hT, h₁]

theorem total_slice_false (F : Family K w) :
    total K (l :: w) (slice K w l false F) = slice K w l false (total K w F) +
      factor (w := l :: w) K 0 • slice K w l true F := by
  obtain ⟨p, rfl⟩ := exists_eq_mk F
  have h (T : Finset (Fin w.length)) := total_mk p T
  funext T
  rw [slice_mk, Pi.add_apply, Pi.smul_apply, slice_apply, slice_apply, h]
  refine (total_mk (w := l :: w) _ T).trans ?_
  refine (congrArg _ (sum_eq_add_sum_tail (m := w.length) T _)).trans ?_
  simp only [factor_succ, indexSign_succ, tail_erase_succ, tail_erase_zero, indexSign_zero,
    incl_mk]
  by_cases hT : (0 : Fin (w.length + 1)) ∈ T
  · have h₁ (a : Fin w.length) : (0 : Fin (w.length + 1)) ∈ T.erase a.succ :=
      Finset.mem_erase.2 ⟨(Fin.succ_ne_zero a).symm, hT⟩
    simp [hT, h₁]
    rfl
  · have h₁ (a : Fin w.length) : (0 : Fin (w.length + 1)) ∉ T.erase a.succ :=
      fun h => hT (Finset.mem_of_mem_erase h)
    simp [hT, h₁]

theorem missing_cons (T : Finset (Fin (w.length + 1))) :
    missing (l :: w) T = (if l.2 ∧ (0 : Fin (w.length + 1)) ∉ T then 1 else 0) +
      missing w (tail T) := by
  have h : tail (Finset.univ.filter fun a : Fin (w.length + 1) => ((l :: w).get a).2 ∧ a ∉ T) =
      Finset.univ.filter fun a => (w.get a).2 ∧ a ∉ tail T := by
    ext a
    simp
  rw [missing, missing, ← h]
  refine (card_eq_add_card_tail _).trans ?_
  simp

theorem isTriangular_zero_iff (T : Finset (Fin (w.length + 1))) :
    IsTriangular (w := l :: w) T 0 ↔ decide ((0 : Fin (w.length + 1)) ∈ T) = !l.2 := by
  have h : IsTriangular (w := l :: w) T 0 ↔
    if l.2 then (0 : Fin (w.length + 1)) ∉ T else (0 : Fin (w.length + 1)) ∈ T := Iff.rfl
  rw [h]
  cases l.2 <;> simp

variable {l} {b : Bool} {s s' c c' : ℤ} {T : Finset (Fin (w.length + 1))}

theorem card_eq_iff (hT : decide ((0 : Fin (w.length + 1)) ∈ T) = b)
    (hc : c + b.toNat = c' + l.2.toNat) :
    (T.card : ℤ) = c' + (l :: w).countP (·.2) ↔ ((tail T).card : ℤ) = c + w.countP (·.2) := by
  rw [card_eq_add_card_tail, List.countP_cons]
  subst hT
  by_cases h : (0 : Fin (w.length + 1)) ∈ T <;> cases h' : l.2 <;> simp [h, h'] at hc ⊢ <;> omega

theorem sub_missing_eq (hT : decide ((0 : Fin (w.length + 1)) ∈ T) = b)
    (hs : s + 2 * (l.2 && !b).toNat = s') :
    s' - 2 * missing (l :: w) T = s - 2 * missing w (tail T) := by
  rw [missing_cons]
  subst hT
  by_cases h : (0 : Fin (w.length + 1)) ∈ T <;> cases h' : l.2 <;> simp [h, h'] at hs ⊢ <;> omega

theorem slice_mem_part (hc : c + b.toNat = c' + l.2.toNat) (hs : s + 2 * (l.2 && !b).toNat = s')
    {F : Family K w} (hF : F ∈ part K w s c) : slice K w l b F ∈ part K (l :: w) s' c' := by
  rw [mem_part] at hF ⊢
  intro T
  rw [slice_apply]
  by_cases hT : decide ((0 : Fin (w.length + 1)) ∈ T) = b
  · rw [if_pos hT, ne_eq, card_eq_iff hT hc, sub_missing_eq hT hs]
    exact ⟨fun h => incl_mem_grade l T ((hF _).1 h), fun h => by rw [(hF _).2 h, map_zero]⟩
  · rw [if_neg hT]
    exact ⟨fun _ => zero_mem _, fun _ => rfl⟩

theorem eq_zero_of_slices {F F₁ F₂ : Family K w} (h : slice K w l (!l.2) F + (slice K w l l.2 F₁ +
    (X (0, lo n l.1) : Poly K (l :: w)) • slice K w l l.2 F₂) = 0) : F = 0 ∧ F₁ = 0 ∧ F₂ = 0 := by
  have h₀ (T : Finset (Fin (w.length + 1))) := congrFun h T
  simp only [Pi.add_apply, Pi.smul_apply, slice_apply] at h₀
  have h₁ (S) : F S = 0 := by
    obtain ⟨T, hT, rfl⟩ := exists_tail_eq (!l.2) S
    have h₂ := h₀ T
    rw [if_pos hT, if_neg (by rw [hT]; simp), if_neg (by rw [hT]; simp), smul_zero, add_zero,
      add_zero] at h₂
    exact incl_injective l T (h₂.trans (map_zero _).symm)
  have h₂ (S) : F₁ S = 0 ∧ F₂ S = 0 := by
    obtain ⟨T, hT, rfl⟩ := exists_tail_eq l.2 S
    have h₂ := h₀ T
    rw [if_neg (by rw [hT]; simp), if_pos hT, if_pos hT, zero_add] at h₂
    exact eq_zero_of_incl_add (by rw [isTriangular_zero_iff, hT]; simp) h₂
  exact ⟨funext h₁, funext fun S => (h₂ S).1, funext fun S => (h₂ S).2⟩

theorem slices_injective {F F' F₁ F₁' F₂ F₂' : Family K w} (h : slice K w l (!l.2) F +
      (slice K w l l.2 F₁ + (X (0, lo n l.1) : Poly K (l :: w)) • slice K w l l.2 F₂) =
    slice K w l (!l.2) F' +
      (slice K w l l.2 F₁' + (X (0, lo n l.1) : Poly K (l :: w)) • slice K w l l.2 F₂')) :
    F = F' ∧ F₁ = F₁' ∧ F₂ = F₂' := by
  rw [← sub_eq_zero] at h
  obtain ⟨h₁, h₂, h₃⟩ := eq_zero_of_slices (l := l) (F := F - F') (F₁ := F₁ - F₁')
    (F₂ := F₂ - F₂') (by
      rw [map_sub, map_sub, map_sub, smul_sub, ← h]
      abel)
  exact ⟨sub_eq_zero.1 h₁, sub_eq_zero.1 h₂, sub_eq_zero.1 h₃⟩

/-- The families for all letters are made up of those for the later letters. -/
theorem exists_slices {c₁ s₁ : ℤ} (hc : c₁ + (!l.2).toNat = c + l.2.toNat)
    (hs : s₁ + 2 * l.2.toNat = s) {F : Family K (l :: w)} (hF : F ∈ part K (l :: w) s c) :
    ∃ F₀ ∈ part K w s₁ c₁, ∃ F₁ ∈ part K w s c, ∃ F₂ ∈ part K w (s - 2) c,
      slice K w l (!l.2) F₀ + (slice K w l l.2 F₁ +
        (X (0, lo n l.1) : Poly K (l :: w)) • slice K w l l.2 F₂) = F := by
  rw [mem_part] at hF
  have h₀ (T : Finset (Fin (w.length + 1)))
      (hT : decide ((0 : Fin (w.length + 1)) ∈ T) = !l.2) : ∃ x : LetterRing K (tail T),
      (((tail T).card : ℤ) = c₁ + w.countP (·.2) →
        x ∈ grade K (tail T) (s₁ - 2 * missing w (tail T))) ∧
      (((tail T).card : ℤ) ≠ c₁ + w.countP (·.2) → x = 0) ∧ incl K l T x = F T := by
    have h₁ := card_eq_iff hT hc
    by_cases h : ((tail T).card : ℤ) = c₁ + w.countP (·.2)
    · obtain ⟨x, hx, hx'⟩ := exists_incl_eq ((isTriangular_zero_iff l T).2 hT)
        ((hF T).1 (h₁.2 h))
      rw [sub_missing_eq hT (by simpa using hs)] at hx
      exact ⟨x, fun _ => hx, fun h' => absurd h h', hx'⟩
    · exact ⟨0, fun h' => absurd h' h, fun _ => rfl, by rw [map_zero, (hF T).2 (mt h₁.1 h)]⟩
  have h₁ (T : Finset (Fin (w.length + 1)))
      (hT : decide ((0 : Fin (w.length + 1)) ∈ T) = l.2) :
      ∃ x : LetterRing K (tail T) × LetterRing K (tail T),
      (((tail T).card : ℤ) = c + w.countP (·.2) →
        x.1 ∈ grade K (tail T) (s - 2 * missing w (tail T)) ∧
          x.2 ∈ grade K (tail T) (s - 2 - 2 * missing w (tail T))) ∧
      (((tail T).card : ℤ) ≠ c + w.countP (·.2) → x = 0) ∧
        incl K l T x.1 + (X (0, lo n l.1) : Poly K (l :: w)) • incl K l T x.2 = F T := by
    have h₁ := card_eq_iff hT (c := c) (c' := c) rfl
    by_cases h : ((tail T).card : ℤ) = c + w.countP (·.2)
    · obtain ⟨x, hx, y, hy, hxy⟩ := exists_incl_add_eq (l := l) ((hF T).1 (h₁.2 h))
      rw [sub_missing_eq hT (s := s) (by simp)] at hx hy
      refine ⟨(x, y), fun _ => ⟨hx, ?_⟩, fun h' => absurd h h', hxy⟩
      rwa [sub_right_comm]
    · exact ⟨0, fun h' => absurd h' h, fun _ => rfl, by simp [(hF T).2 (mt h₁.1 h)]⟩
  choose f₀ hf₀ using h₀
  choose f₁ hf₁ using h₁
  obtain ⟨F₀, hF₀⟩ := exists_family f₀
  obtain ⟨F₁, hF₁⟩ := exists_family (P := fun S => LetterRing K S × LetterRing K S) f₁
  refine ⟨F₀, mem_part.2 fun S => ?_, fun S => (F₁ S).1, mem_part.2 fun S => ?_,
    fun S => (F₁ S).2, mem_part.2 fun S => ?_, ?_⟩
  · obtain ⟨T, hT, rfl⟩ := exists_tail_eq (!l.2) S
    rw [hF₀ T hT]
    exact ⟨(hf₀ T hT).1, (hf₀ T hT).2.1⟩
  · obtain ⟨T, hT, rfl⟩ := exists_tail_eq l.2 S
    rw [hF₁ T hT]
    exact ⟨fun h => ((hf₁ T hT).1 h).1, fun h => congrArg Prod.fst ((hf₁ T hT).2.1 h)⟩
  · obtain ⟨T, hT, rfl⟩ := exists_tail_eq l.2 S
    rw [hF₁ T hT]
    exact ⟨fun h => ((hf₁ T hT).1 h).2, fun h => congrArg Prod.snd ((hf₁ T hT).2.1 h)⟩
  · funext T
    simp only [Pi.add_apply, Pi.smul_apply, slice_apply]
    by_cases hT : decide ((0 : Fin (w.length + 1)) ∈ T) = l.2
    · rw [if_neg (by rw [hT]; simp), if_pos hT, if_pos hT, zero_add, hF₁ T hT]
      exact (hf₁ T hT).2.2
    · have hT' : decide ((0 : Fin (w.length + 1)) ∈ T) = !l.2 := by
        revert hT
        cases decide ((0 : Fin (w.length + 1)) ∈ T) <;> cases l.2 <;> simp
      rw [if_pos hT', if_neg hT, if_neg hT, smul_zero, add_zero, add_zero, hF₀ T hT']
      exact (hf₀ T hT').2.2

theorem slice_smul (b : Bool) (p : Poly K w) (F : Family K w) :
    slice K w l b (p • F) = lift K w l p • slice K w l b F := by
  obtain ⟨f, rfl⟩ := exists_eq_mk F
  refine (slice_mk l b fun T => p * f T).trans ?_
  rw [slice_mk]
  funext T
  refine (congrArg _ ?_).trans (map_mul (Ideal.Quotient.mk _) (lift K w l p) _)
  split_ifs
  · exact map_mul _ _ _
  · exact (mul_zero _).symm

theorem lift_X (a : Fin (w.length + 1)) (q : Fin n) : lift K w l (X (a, q)) = X (a.succ, q) :=
  rename_X _ _

theorem smul_slice_eq {b : Bool} {p p' : Poly K (l :: w)}
    (h : ∀ T, decide ((0 : Fin (w.length + 1)) ∈ T) = b →
      Ideal.Quotient.mk (letterIdeal (w := l :: w) K T) p = Ideal.Quotient.mk _ p')
    (F : Family K w) : p • slice K w l b F = p' • slice K w l b F := by
  obtain ⟨f, rfl⟩ := exists_eq_mk F
  funext T
  rw [Pi.smul_apply, Pi.smul_apply, slice_apply]
  split_ifs with hT
  · exact congrArg (· * Ideal.Quotient.mk _ (lift K w l (f (tail T)))) (h T hT)
  · rw [smul_zero, smul_zero]

end Cons

variable (K w) in
/-- The complex of graded spaces of a word. -/
def outer : OuterComplex.{0} K n where
  X s c := part K w s c
  xl q _ _ _ h := (Algebra.lsmul K K (Family K w) (X (0, q))).restrict
    fun _ => smul_mem_part h (0, q)
  xr q _ _ _ h := (Algebra.lsmul K K (Family K w) (X (Fin.last _, q))).restrict
    fun _ => smul_mem_part h (Fin.last _, q)
  d _ _ _ h := ((-1 : ℤ) ^ w.countP (·.2) • (total K w).restrictScalars K).restrict
    fun _ hF => zsmul_mem (total_mem_part h hF) _
  xl_xl p q _ _ _ _ _ _ m := Subtype.ext
    (smul_comm (X (0, p) : Poly K w) (X (0, q) : Poly K w) m.1)
  xr_xl p q _ _ _ _ _ _ m := Subtype.ext
    (smul_comm (X (Fin.last w.length, p) : Poly K w) (X (0, q) : Poly K w) m.1)
  d_xl p _ _ _ _ _ _ m := Subtype.ext
    (((-1 : ℤ) ^ w.countP (·.2) • total K w).map_smul (X (0, p)) m.1)

section Step

variable (l : Fin (n - 1) × Bool)

variable (K w) in
/-- The step of a letter. -/
def step : OuterComplex.Step (outer K w) (outer K (l :: w)) (lo n l.1) (hi n l.1) where
  v s c := (slice K w l l.2).restrict fun _ => slice_mem_part rfl (by simp)
  xl_v q c _ _ h m hi hj := Subtype.ext <| by
    refine Eq.trans ?_ (slice_smul l.2 (X (0, q)) m.1).symm
    rw [lift_X]
    exact smul_slice_eq (fun T _ => var_eq (w := l :: w) 0 hi hj) _
  add_v c _ _ h m := Subtype.ext <| by
    refine (add_smul (X (0, lo n l.1) : Poly K (l :: w)) (X (0, hi n l.1))
      (slice K w l l.2 m.1)).symm.trans ?_
    refine Eq.trans ?_ ((congrArg (slice K w l l.2)
      (add_smul (X (0, lo n l.1) : Poly K w) (X (0, hi n l.1)) m.1)).symm.trans
        (slice_smul l.2 _ m.1)).symm
    rw [map_add, lift_X, lift_X]
    exact smul_slice_eq (fun T _ => var_add_var (w := l :: w) 0) _
  mul_v c _ _ _ h h' m := Subtype.ext <| by
    refine (mul_smul (X (0, lo n l.1) : Poly K (l :: w)) (X (0, hi n l.1))
      (slice K w l l.2 m.1)).symm.trans ?_
    refine Eq.trans ?_ ((congrArg (slice K w l l.2)
      (mul_smul (X (0, lo n l.1) : Poly K w) (X (0, hi n l.1)) m.1)).symm.trans
        (slice_smul l.2 _ m.1)).symm
    rw [map_mul, lift_X, lift_X]
    refine smul_slice_eq (fun T _ => ?_) _
    have h₁ : (var (K := K) T (0, lo n l.1) - var T (1, lo n l.1)) *
      (var T (0, hi n l.1) - var T (1, lo n l.1)) = 0 := var_fst_mul (w := l :: w) 0
    have h₂ : var (K := K) T (0, lo n l.1) + var T (0, hi n l.1) =
      var T (1, lo n l.1) + var T (1, hi n l.1) := var_add_var (w := l :: w) 0
    change var T (0, lo n l.1) * var T (0, hi n l.1) = var T (1, lo n l.1) * var T (1, hi n l.1)
    linear_combination h₁ + var T (1, lo n l.1) * h₂
  xr_v q c _ _ h m := Subtype.ext <| by
    refine Eq.trans ?_ (slice_smul l.2 (X (Fin.last _, q)) m.1).symm
    rw [lift_X]
    rfl

end Step

section Letter

variable (i : Fin (n - 1))

theorem coe_units_smul {M : Type*} [AddCommGroup M] [Module K M] (e : ℕ) (x : M) :
    (((-1) ^ e : Kˣ) : K) • x = (-1 : ℤ) ^ e • x := by
  rw [← Int.cast_smul_eq_zsmul K]
  simp

theorem signed_slice_true_of_pos (F : Family K w) :
    (-1 : ℤ) ^ ((i, true) :: w).countP (·.2) • total K _ (slice K w (i, true) true F) =
      slice K w (i, true) true ((-1 : ℤ) ^ w.countP (·.2) • total K w F) := by
  rw [total_slice_true, List.countP_cons_of_pos rfl, pow_succ, map_zsmul]
  simp

theorem signed_slice_false_of_pos (F : Family K w) :
    (-1 : ℤ) ^ ((i, true) :: w).countP (·.2) • total K _ (slice K w (i, true) false F) =
      -slice K w (i, true) false ((-1 : ℤ) ^ w.countP (·.2) • total K w F) +
        (((-1) ^ w.countP (·.2) : Kˣ) : K) • ((X (0, lo n i) : Poly K ((i, true) :: w)) •
          slice K w (i, true) true F -
            slice K w (i, true) true ((X (0, hi n i) : Poly K w) • F)) := by
  have h₁ : factor (w := (i, true) :: w) K 0 • slice K w (i, true) true F =
      (X ((0 : Fin (w.length + 1)).succ, hi n i) : Poly K ((i, true) :: w)) •
        slice K w (i, true) true F - (X (0, lo n i) : Poly K ((i, true) :: w)) •
          slice K w (i, true) true F := by
    refine (smul_slice_eq (fun T _ => ?_) _).trans
      (sub_smul (R := Poly K ((i, true) :: w)) (M := Family K ((i, true) :: w)) _ _ _)
    have h₂ : var (K := K) T (0, lo n i) + var T (0, hi n i) =
      var T (1, lo n i) + var T (1, hi n i) := var_add_var (w := (i, true) :: w) 0
    change var T (0, hi n i) - var T (1, lo n i) = var T (1, hi n i) - var T (0, lo n i)
    linear_combination h₂
  have h₂ (x : Family K ((i, true) :: w)) :
      (((-1) ^ w.countP (·.2) : Kˣ) : K) • x = (-1 : ℤ) ^ w.countP (·.2) • x :=
    coe_units_smul (K := K) _ x
  rw [total_slice_false, h₁, List.countP_cons_of_pos rfl, pow_succ, map_zsmul, slice_smul, lift_X,
    h₂]
  module

variable (K w) in
/-- The step of a positive letter. -/
def unitStep : OuterComplex.UnitStep (outer K w) (outer K ((i, true) :: w)) (lo n i) (hi n i) where
  toStep := step K w (i, true)
  u h hc := (slice K w (i, true) false).restrict
    fun _ => slice_mem_part (by simpa using hc.symm) (by simpa using h)
  unit := (-1) ^ w.countP (·.2)
  xl_u q _ _ _ c c' h h' hc m := Subtype.ext <| by
    refine Eq.trans ?_ (slice_smul false (X (0, q)) m.1).symm
    rw [lift_X]
    exact smul_slice_eq (fun T hT => var_eq_of_isTriangular (w := (i, true) :: w) 0
      ((isTriangular_zero_iff _ T).2 hT) q) _
  xr_u q _ _ _ c c' h h' hc m := Subtype.ext <| by
    refine Eq.trans ?_ (slice_smul false (X (Fin.last _, q)) m.1).symm
    rw [lift_X]
    rfl
  d_v _ _ _ _ m := Subtype.ext (signed_slice_true_of_pos i m.1)
  d_u _ _ _ m := Subtype.ext (signed_slice_false_of_pos i m.1)
  bijective {s s' c c'} h hc := by
    constructor
    · rintro ⟨m, m₁, m₂⟩ ⟨m', m₁', m₂'⟩ hm
      have h₁ := slices_injective (l := (i, true)) ((add_assoc _ _ _).symm.trans
        ((congrArg Subtype.val hm).trans (add_assoc _ _ _)))
      exact Prod.ext (Subtype.ext h₁.1) (Prod.ext (Subtype.ext h₁.2.1) (Subtype.ext h₁.2.2))
    · rintro ⟨F, hF⟩
      obtain ⟨F₀, h₀, F₁, h₁, F₂, h₂, hF'⟩ := exists_slices (l := (i, true)) (s₁ := s) (c₁ := c')
        (by simpa using hc.symm) (by simpa using h) hF
      rw [← eq_sub_iff_add_eq.2 h] at h₂
      exact ⟨(⟨F₀, h₀⟩, ⟨F₁, h₁⟩, ⟨F₂, h₂⟩), Subtype.ext ((add_assoc _ _ _).trans hF')⟩

theorem signed_slice_true_of_neg (F : Family K w) :
    (-1 : ℤ) ^ ((i, false) :: w).countP (·.2) • total K _ (slice K w (i, false) true F) =
      -slice K w (i, false) true ((-1 : ℤ) ^ w.countP (·.2) • total K w F) := by
  rw [total_slice_true, List.countP_cons_of_neg (by simp), map_zsmul, smul_neg]

theorem signed_slice_false_of_neg (F : Family K w) :
    (-1 : ℤ) ^ ((i, false) :: w).countP (·.2) • total K _ (slice K w (i, false) false F) =
      slice K w (i, false) false ((-1 : ℤ) ^ w.countP (·.2) • total K w F) +
        (((-1) ^ w.countP (·.2) : Kˣ) : K) • slice K w (i, false) true F := by
  have h₁ : factor (w := (i, false) :: w) K 0 • slice K w (i, false) true F =
    slice K w (i, false) true F := one_smul (Poly K ((i, false) :: w)) _
  have h₂ (x : Family K ((i, false) :: w)) :
      (((-1) ^ w.countP (·.2) : Kˣ) : K) • x = (-1 : ℤ) ^ w.countP (·.2) • x :=
    coe_units_smul (K := K) _ x
  rw [total_slice_false, h₁, List.countP_cons_of_neg (by simp), map_zsmul, h₂, smul_add]

variable (K w) in
/-- The step of a negative letter. -/
def mulStep : OuterComplex.MulStep (outer K w) (outer K ((i, false) :: w)) (lo n i) (hi n i) where
  toStep := step K w (i, false)
  u s _ _ hc := (slice K w (i, false) true).restrict
    fun _ => slice_mem_part (by simpa using hc) (by simp)
  unit := (-1) ^ w.countP (·.2)
  xl_u q _ _ _ _ _ _ m := Subtype.ext <| by
    refine Eq.trans ?_ (slice_smul true (X (0, q)) m.1).symm
    rw [lift_X]
    exact smul_slice_eq (fun T hT => var_eq_of_isTriangular (w := (i, false) :: w) 0
      ((isTriangular_zero_iff _ T).2 hT) q) _
  xr_u q _ _ _ _ _ _ m := Subtype.ext <| by
    refine Eq.trans ?_ (slice_smul true (X (Fin.last _, q)) m.1).symm
    rw [lift_X]
    rfl
  d_v _ _ _ _ m := Subtype.ext (signed_slice_false_of_neg i m.1)
  d_u _ _ _ _ _ _ m := Subtype.ext (signed_slice_true_of_neg i m.1)
  bijective {s s' c c'} h hc := by
    constructor
    · rintro ⟨m₁, m₂, m⟩ ⟨m₁', m₂', m'⟩ hm
      have h₁ := slices_injective (l := (i, false)) ((add_comm _ _).trans
        ((congrArg Subtype.val hm).trans (add_comm _ _)))
      exact Prod.ext (Subtype.ext h₁.2.1) (Prod.ext (Subtype.ext h₁.2.2) (Subtype.ext h₁.1))
    · rintro ⟨F, hF⟩
      obtain ⟨F₀, h₀, F₁, h₁, F₂, h₂, hF'⟩ := exists_slices (l := (i, false)) (s₁ := s') (c₁ := c)
        (by simpa using hc) (by simp) hF
      rw [← eq_sub_iff_add_eq.2 h] at h₂
      exact ⟨(⟨F₁, h₁⟩, ⟨F₂, h₂⟩, ⟨F₀, h₀⟩), Subtype.ext ((add_comm _ _).trans hF')⟩

end Letter

variable (K n) in
theorem nonempty_model_nil : Nonempty (OuterComplex.Model (outer K []) (regular K n) 0) := by
  let F : LetterRing K (w := ([] : List (Fin (n - 1) × Bool))) ∅ →ₐ[K] MvPolynomial (Fin n) K :=
    Ideal.Quotient.liftₐ _ (rename Prod.snd)
      fun p hp => letterIdeal_le (w := []) (J := RingHom.ker (rename Prod.snd))
        (fun a => a.elim0) hp
  let G : MvPolynomial (Fin n) K →ₐ[K] LetterRing K (w := ([] : List (Fin (n - 1) × Bool))) ∅ :=
    aeval fun q => var ∅ (0, q)
  have hF (a : Fin 1) (q : Fin n) : F (var ∅ (a, q)) = X q := rename_X _ _
  have hFG : F.comp G = AlgHom.id K _ := MvPolynomial.algHom_ext fun q => by
    rw [AlgHom.comp_apply, aeval_X, hF]
    rfl
  have hGF : G.comp F = AlgHom.id K _ := algHom_ext fun a q => by
    rw [AlgHom.comp_apply, hF, aeval_X, Subsingleton.elim (α := Fin 1) a 0]
    rfl
  have hinj : Function.Injective F := Function.LeftInverse.injective (g := G)
    (DFunLike.congr_fun hGF)
  have hmul (x : Fin 1 × Fin n) (y) : F ((X x : Poly K []) • y) = X x.2 * F y := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact (map_mul (rename Prod.snd) (X x) p).trans (congrArg (· * _) (rename_X _ _))
  refine ⟨{
    emb s c := F.toLinearMap ∘ₗ LinearMap.proj ∅ ∘ₗ (part K [] s c).subtype
    injective s c m m' h := ?_
    range_eq s c := ?_
    xl q _ _ _ _ m := hmul (0, q) (m.1 ∅)
    xr q _ _ _ _ m := hmul (0, q) (m.1 ∅)
    d s c c' h m := ?_ }⟩
  · refine Subtype.ext (funext fun T => ?_)
    rw [Subsingleton.elim (α := Finset (Fin 0)) T ∅]
    exact hinj h
  · have h₀ (m : part K (n := n) [] s c) : c = 0 → m.1 ∅ ∈ grade K ∅ s := fun hc => by
      simpa [missing] using (mem_part.1 m.2 ∅).1 (by simp [hc])
    have h₁ (m : part K (n := n) [] s c) : c ≠ 0 → m.1 ∅ = 0 := fun hc => by
      refine (mem_part.1 m.2 ∅).2 ?_
      simpa using hc.symm
    by_cases hc : c = 0
    · subst hc
      rw [regular_piece_zero, add_zero]
      ext p
      constructor
      · rintro ⟨m, rfl⟩
        have : SetLike.GradedMonoid (polyPiece K n) := WeightedHomogeneousSubmodule.gradedMonoid
        exact map_mem_of_mem_grade (polyPiece K n) F
          (fun a q => (hF a q).symm ▸ X_mem_polyPiece K n q) (h₀ m rfl)
      · intro hp
        refine ⟨⟨fun T => aeval (fun q => var T (0, q)) p, mem_part.2 fun T => ?_⟩,
          DFunLike.congr_fun hFG p⟩
        have hT : (T.card : ℤ) = 0 := by rw [Subsingleton.elim (α := Finset (Fin 0)) T ∅]; rfl
        have h := aeval_mem_of_isWeightedHomogeneous (grade K T) (g := fun q => var T (0, q))
          (fun q => var_mem_grade _) (w := fun _ => 2) hp
        exact ⟨fun _ => by simpa [missing] using h, fun h' => absurd hT (by simpa using h')⟩
    · rw [regular_piece_of_ne K n _ hc, LinearMap.range_eq_bot]
      exact LinearMap.ext fun m => (congrArg F (h₁ m hc)).trans (map_zero F)
  · have h₂ : total K (n := n) [] m.1 ∅ = 0 := by
      rw [total, LinearMap.pi_apply, Finset.sum_empty, LinearMap.zero_apply]
    change F ((-1 : ℤ) ^ _ • total K [] m.1 ∅) = 0
    rw [h₂, smul_zero, map_zero]

variable (K n) in
/-- The complexes of the words. -/
def wordFamily : OuterComplex.WordFamily.{0} K n where
  obj := outer K
  nil := nonempty_model_nil K n
  cons_true i w := ⟨unitStep K w i⟩
  cons_false i w := ⟨mulStep K w i⟩

end Edge

end StatementNotions.WebsterWilliamson
