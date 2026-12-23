/-
The invertible simple objects of the Verlinde category and their action.
-/
import Canon.Lemmas.TensorCat.InvertibleIso
import Canon.Lemmas.TensorCat.InvertibleSimple
import Canon.Lemmas.VerlindeSL.MonodromyLabels
import Canon.Lemmas.VerlindeSL.SimpleCurrent

/-!
# Invertible simple objects and their orbits

With `K = l - n`, the invertible simple objects of the braided Verlinde category are the objects
of the rectangles with `j < n` rows of length `K`, the tensor powers of the object `J` of the
row of length `K`.  Tensoring `j` times with `J` raises the number of cells by `j K` modulo `n`,
so for `n` and `K` coprime the action is free and every orbit has exactly one member with a
number of cells divisible by `n`.

## Main results

* `VerlindeSL.Ver.nonempty_current_tensor_rect`: `J ⊗ (K^j) ≅ (K^(j+1))`.
* `VerlindeSL.Ver.isInvertible_rect`: the rectangles are invertible.
* `VerlindeSL.Ver.exists_rect_of_isInvertible`: only they are.
* `VerlindeSL.Ver.exists_current_power`: the powers of `J` on the simple objects.
* `VerlindeSL.Ver.dvd_of_current_power_iso`: freeness for coprime `n` and `K`.
* `VerlindeSL.existsUnique_shift`: the member of an orbit of trivial degree.
-/

open CategoryTheory MonoidalCategory Limits QuantumGroup KazhdanWenzl YoungDiagram

namespace VerlindeSL

/-- For `n` and `K` coprime exactly one multiple `j K`, `j < n`, shifts `m` to a multiple
of `n`. -/
theorem existsUnique_shift {n K : ℕ} (hn : 0 < n) (hcop : Nat.Coprime n K) (m : ℕ) :
    ∃! j, j < n ∧ n ∣ j * K + m := by
  have hcop' : Nat.Coprime K n := hcop.symm
  have : NeZero n := ⟨hn.ne'⟩
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime K hcop'
  refine ⟨((-(m : ZMod n)) * (↑u⁻¹ : ZMod n)).val, ⟨ZMod.val_lt _, ?_⟩, ?_⟩
  · rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val,
      mul_assoc, show ((K : ℕ) : ZMod n) = (u : ZMod n) from rfl, Units.inv_mul, mul_one,
      neg_add_cancel]
  · rintro j ⟨hj, hd⟩
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul,
      show ((K : ℕ) : ZMod n) = (u : ZMod n) from rfl] at hd
    rw [← ZMod.val_cast_of_lt hj, eq_neg_of_add_eq_zero_left hd |>.symm, mul_assoc,
      Units.mul_inv, mul_one]

variable {q : ℂˣ} {n l : ℕ} [BraidedCategory (Ver q n).1]
  {P : PieriSystem ℂ (Ver.vectorObj q n) (Alc n l) (Alc.edge n l)}

omit [BraidedCategory (Ver q n).1] in
/-- Labels of equal levels with equal rows have isomorphic objects. -/
theorem Ver.nonempty_iso_of_rowLen {m m' : ℕ} (μ : Alc n l m) (κ : Alc n l m') (hm : m = m')
    (h : ∀ i, μ.1.1.rowLen i = κ.1.1.rowLen i) : Nonempty (P.T m μ ≅ P.T m' κ) := by
  subst hm
  exact ⟨eqToIso (congrArg _ (Alc.ext (eq_of_forall_rowLen h)))⟩

variable (hn : 2 ≤ n) (hl : orderOf (q ^ 2) = l) (hnl : n < l)
  (hidem : ∀ m μ (s : PieriPath (Alc.edge n l) m μ),
    P.proj m μ s ≫ P.incl m μ s = Ver.wordEnd q n m (alcoveIdem q n l m μ s))
  (γ : ℂ) (hγ : γ ≠ 0) (hβ : (β_ (Ver.vectorObj q n) (Ver.vectorObj q n)).hom =
    γ • ((q : ℂ) ^ 2 • 𝟙 (Ver.vectorObj q n ⊗ Ver.vectorObj q n) -
      (1 + (q : ℂ) ^ 2) • Ver.squareAntisym q n))

include hl hnl hidem hγ hβ in
/-- `J ⊗ (K^j) ≅ (K^(j+1))`. -/
theorem Ver.nonempty_current_tensor_rect {j : ℕ} (hj : j < n) (κ : Alc n l (j * (l - n)))
    (κ' : Alc n l ((j + 1) * (l - n))) (hκ : ∀ i, κ.1.1.rowLen i = if i < j then l - n else 0)
    (hκ' : ∀ i, κ'.1.1.rowLen i = if i < j + 1 then l - n else 0) :
    Nonempty (Ver.current P hn ⊗ P.T _ κ ≅ P.T _ κ') := by
  obtain ⟨e⟩ := Ver.nonempty_current_tensor_iso hn hl hnl hidem γ hγ hβ _ κ
  obtain ⟨e'⟩ := Ver.nonempty_iso_of_rowLen (P := P) (Alc.rotate hn κ) κ' (by ring) fun i => by
    rw [Alc.rowLen_rotate, hκ, hκ, hκ']
    split_ifs <;> omega
  exact ⟨e ≪≫ e'⟩

variable (hP : P.IsCyclicType n (Alc.colLabel n l hnl le_rfl))

include hn hl hidem hP in
omit [BraidedCategory (Ver q n).1] in
/-- The rectangle with `n` rows gives the unit object. -/
theorem Ver.nonempty_fullRect_iso_unit (κ : Alc n l (n * (l - n)))
    (hκ : ∀ i, κ.1.1.rowLen i = if i < n then l - n else 0) :
    Nonempty (P.T _ κ ≅ 𝟙_ (Ver q n).1) := by
  obtain ⟨e⟩ := (Ver.nonempty_iso_iff_rowDiff_eq hn hl hnl hP hidem (μ := κ) (μ' := P.root)).2 (by
    funext i
    have hi := i.isLt
    have h0 : ∀ i, P.root.1.1.rowLen i = 0 := fun i => by
      by_contra h
      have h2 : P.root.1.1 = ⊥ := eq_bot_of_card_eq_zero P.root.1.2.1
      exact notMem_bot _ (h2 ▸ mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h))
    simp only [Alc.rowDiff, hκ, h0]
    rw [if_pos (by omega), if_pos (by omega)]
    omega)
  exact ⟨e ≪≫ P.unitIso⟩

include hn hl hnl hidem hγ hβ hP in
/-- The object `J` is invertible. -/
theorem Ver.isInvertible_current : TensorCat.IsInvertible (Ver.current P hn) := by
  obtain ⟨κ, hκ⟩ := Alc.exists_rotate_iterate_root hn P.root (n - 1) (Nat.sub_le n 1)
  obtain ⟨κ₁, hκ₁⟩ := Alc.exists_rotate_iterate_root hn P.root (n - 1 + 1) (by omega)
  obtain ⟨e⟩ := Ver.nonempty_current_tensor_rect hn hl hnl hidem γ hγ hβ (by omega) κ κ₁ hκ hκ₁
  obtain ⟨κ', hκ'⟩ := Alc.exists_rotate_iterate_root hn P.root n le_rfl
  obtain ⟨e₁⟩ := Ver.nonempty_iso_of_rowLen (P := P) κ₁ κ' (by rw [Nat.sub_add_cancel (by omega)])
    fun i => by rw [hκ₁, hκ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
  obtain ⟨e₂⟩ := Ver.nonempty_fullRect_iso_unit hn hl hnl hidem hP κ' hκ'
  exact TensorCat.IsInvertible.of_tensorIso (e ≪≫ e₁ ≪≫ e₂)
    ((β_ _ _).symm ≪≫ e ≪≫ e₁ ≪≫ e₂)

include hn hl hnl hidem hγ hβ hP in
/-- **The rectangles of width `K` are invertible.** -/
theorem Ver.isInvertible_rect : ∀ (j : ℕ), j ≤ n → ∀ κ : Alc n l (j * (l - n)),
    (∀ i, κ.1.1.rowLen i = if i < j then l - n else 0) →
      TensorCat.IsInvertible (P.T _ κ) := by
  intro j
  induction j with
  | zero =>
    intro _ κ hκ
    obtain ⟨e⟩ := Ver.nonempty_iso_of_rowLen (P := P) P.root κ (Nat.zero_mul _).symm fun i => by
      rw [hκ, if_neg (Nat.not_lt_zero i)]
      by_contra h
      have h2 : P.root.1.1 = ⊥ := eq_bot_of_card_eq_zero P.root.1.2.1
      exact notMem_bot _ (h2 ▸ mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h))
    exact TensorCat.IsInvertible.unit.of_iso (P.unitIso.symm ≪≫ e)
  | succ j ih =>
    intro hj κ hκ
    obtain ⟨κ₀, hκ₀⟩ := Alc.exists_rotate_iterate_root hn P.root j (by omega)
    obtain ⟨e⟩ := Ver.nonempty_current_tensor_rect hn hl hnl hidem γ hγ hβ (by omega) κ₀ κ hκ₀ hκ
    exact ((Ver.isInvertible_current hn hl hnl hidem γ hγ hβ hP).tensor
      (ih (by omega) κ₀ hκ₀)).of_iso e

include hn hl hnl in
omit [BraidedCategory (Ver q n).1] in
/-- **Only the rectangles are invertible**: a diagram with fewer than `n` rows and an invertible
object has all its rows of length `K`. -/
theorem Ver.exists_rect_of_isInvertible {m : ℕ} (μ : Alc n l m)
    (h0 : μ.1.1.rowLen (n - 1) = 0) (hinv : TensorCat.IsInvertible (P.T m μ)) :
    ∃ j < n, ∀ i, μ.1.1.rowLen i = if i < j then l - n else 0 := by
  classical
  have : TensorCat.IsTensor ℂ (Ver q n).1 := Ver.isTensor q n hn (by omega)
  have : TensorCat.IsSemisimple (Ver q n).1 := Ver.isSemisimple
  have := TensorCat.IsLocallyFinite.hasKernels ℂ (Ver q n).1
  have : Simple (Ver.vectorObj q n) := Ver.simple_vector
    (sq_ne_one_of_one_lt_orderOf (by omega)) fun h => by
      have h1 : ((q : ℂ) ^ 2) ^ n = 1 := ((sum_pivotWeight_eq_zero_iff q (by omega)).1 h).2
      have h2 : (q ^ 2) ^ n = 1 := Units.ext (by
        rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_one]
        exact h1)
      have := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h2)
      omega
  have := hinv.simple_tensor_left ℂ (Ver.vectorObj q n)
  -- at most one step
  have huniq : ∀ ν ν' : Alc n l (m + 1), Alc.edge n l m μ ν → Alc.edge n l m μ ν' → ν = ν' := by
    intro ν ν' hν hν'
    by_contra hne
    have := P.simple_T (m + 1) ν
    have := P.simple_T (m + 1) ν'
    have hi : IsIso (P.inclR μ ν) := isIso_of_hom_simple fun h => P.ne_zero _ ν (by
      rw [← P.inclR_projR μ ν hν, h, zero_comp])
    have hi' : IsIso (P.inclR μ ν') := isIso_of_hom_simple fun h => P.ne_zero _ ν' (by
      rw [← P.inclR_projR μ ν' hν', h, zero_comp])
    refine P.ne_zero _ ν ?_
    rw [← (asIso (P.inclR μ ν) ≪≫ (asIso (P.inclR μ ν')).symm).hom_inv_id,
      P.hom_eq_zero hne (asIso (P.inclR μ ν) ≪≫ (asIso (P.inclR μ ν')).symm).hom, zero_comp]
  set r := μ.1.1.colLen 0 with hr
  have hrn : r < n := μ.colLen_lt_of_rowLen_eq_zero (by omega) h0
  have hlast : μ.1.1.rowLen r = 0 := by
    by_contra hne
    have h1 : (r, 0) ∈ μ.1.1 := mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero hne)
    rw [mem_iff_lt_colLen] at h1
    omega
  have hK : μ.1.1.rowLen 0 ≤ l - n := by
    have h1 : μ.1.1.rowLen 0 ≤ μ.1.1.rowLen (n - 1) + (l - n) := μ.2
    omega
  refine ⟨r, hrn, fun i => ?_⟩
  split_ifs with hi
  swap
  · have h1 := μ.1.1.rowLen_anti r i (by omega)
    omega
  by_contra hne
  have hex : ∃ j, μ.1.1.rowLen j < l - n :=
    ⟨i, lt_of_le_of_ne ((μ.1.1.rowLen_anti 0 i (Nat.zero_le _)).trans hK) hne⟩
  set j := Nat.find hex
  have hj : μ.1.1.rowLen j < l - n := Nat.find_spec hex
  have hjr : j < r := lt_of_le_of_lt (Nat.find_min' hex
    (lt_of_le_of_ne ((μ.1.1.rowLen_anti 0 i (Nat.zero_le _)).trans hK) hne)) hi
  have hx : μ.1.1.IsAddable (j, μ.1.1.rowLen j) := by
    refine ⟨fun h1 => lt_irrefl _ (mem_iff_lt_rowLen.1 h1), ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos j with hj0 | hj0
      · exact Or.inl hj0
      · refine Or.inr (mem_iff_lt_rowLen.2 ?_)
        have h1 := Nat.find_min hex (show j - 1 < j by omega)
        simp only
        omega
    · rcases Nat.eq_zero_or_pos (μ.1.1.rowLen j) with hj0 | hj0
      · exact Or.inl hj0
      · exact Or.inr (mem_iff_lt_rowLen.2 (by simp only; omega))
  have hxr : μ.1.1.IsAddable (r, 0) :=
    ⟨fun h1 => lt_irrefl r (mem_iff_lt_colLen.1 h1),
      Or.inr (mem_iff_lt_colLen.2 (by simp only; omega)), Or.inl rfl⟩
  obtain ⟨ν, hν, hc⟩ := Alc.exists_edge_of_isAddable hn μ h0 hx (by simp only; omega)
    fun h1 => by simp only at h1; rw [h1] at hj; exact hj
  obtain ⟨ν', hν', hc'⟩ := Alc.exists_edge_of_isAddable hn μ h0 hxr hrn
    fun h1 => by simp only at h1; omega
  obtain rfl := huniq ν ν' hν hν'
  simp only at hc hc'
  have hpos : 0 < μ.1.1.rowLen j := by
    have h1 : (j, 0) ∈ μ.1.1 := mem_iff_lt_colLen.2 hjr
    exact mem_iff_lt_rowLen.1 h1
  omega

include hl hnl hidem hγ hβ in
/-- Tensoring `j` times with `J` gives the object of a diagram with `j K` cells more. -/
theorem Ver.exists_current_power {m : ℕ} (μ : Alc n l m) (j : ℕ) :
    ∃ κ : Alc n l (j * (l - n) + m),
      Nonempty ((fun Z => Ver.current P hn ⊗ Z)^[j] (P.T m μ) ≅ P.T _ κ) := by
  induction j with
  | zero =>
    obtain ⟨κ, hκ⟩ : ∃ κ : Alc n l (0 * (l - n) + m), κ.1.1 = μ.1.1 :=
      ⟨⟨⟨μ.1.1, μ.1.2.1.trans (by ring), μ.1.2.2⟩, μ.2⟩, rfl⟩
    obtain ⟨e⟩ := Ver.nonempty_iso_of_rowLen (P := P) μ κ (by ring) fun i => by rw [hκ]
    exact ⟨κ, ⟨e⟩⟩
  | succ j ih =>
    obtain ⟨κ, ⟨e⟩⟩ := ih
    obtain ⟨e'⟩ := Ver.nonempty_current_tensor_iso hn hl hnl hidem γ hγ hβ _ κ
    obtain ⟨κ', hκ'⟩ : ∃ κ' : Alc n l ((j + 1) * (l - n) + m),
        κ'.1.1 = (Alc.rotate hn κ).1.1 :=
      ⟨⟨⟨_, (Alc.rotate hn κ).1.2.1.trans (by ring), (Alc.rotate hn κ).1.2.2⟩,
        (Alc.rotate hn κ).2⟩, rfl⟩
    obtain ⟨e''⟩ := Ver.nonempty_iso_of_rowLen (P := P) (Alc.rotate hn κ) κ' (by ring)
      fun i => by rw [hκ']
    refine ⟨κ', ⟨?_⟩⟩
    rw [Function.iterate_succ_apply']
    exact whiskerLeftIso _ e ≪≫ e' ≪≫ e''

include hl hnl hidem hγ hβ hP in
/-- **For coprime `n` and `K` the action of `J` is free.** -/
theorem Ver.dvd_of_current_power_iso (hcop : Nat.Coprime n (l - n)) {m : ℕ} (μ : Alc n l m)
    {j : ℕ} (e : (fun Z => Ver.current P hn ⊗ Z)^[j] (P.T m μ) ≅ P.T m μ) : n ∣ j := by
  obtain ⟨κ, ⟨e'⟩⟩ := Ver.exists_current_power hn hl hnl hidem γ hγ hβ μ j
  have hne : (e'.symm ≪≫ e).hom ≠ 0 := fun h => P.ne_zero _ κ (by
    rw [← (e'.symm ≪≫ e).hom_inv_id, h, zero_comp])
  have h1 := hP.level _ _ κ μ _ hne
  have h2 : n ∣ j * (l - n) := by
    have h3 := (Nat.modEq_iff_dvd' (Nat.le_add_left m _)).1 h1.symm
    rwa [Nat.add_sub_cancel] at h3
  exact hcop.dvd_of_dvd_mul_right h2


end VerlindeSL
