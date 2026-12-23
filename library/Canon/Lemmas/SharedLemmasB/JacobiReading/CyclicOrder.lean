/-
Rotations of lists and cyclic orders.
-/
import Mathlib.Data.List.Rotate
import Mathlib.Data.List.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Order.Circular

/-!
# Rotations of lists and cyclic orders

Let the entries of a list be in increasing order with respect to one numbering.  Another numbering
has the same cyclic order on the entries exactly when some rotation of the list is in increasing
order with respect to it.
-/

namespace SharedLemmasB.JacobiReading

attribute [local instance] LT.toSBtw

variable {α : Type*} {a b : α → ℕ} {l l' : List α}

/-- A list can be reordered so that a numbering increases. -/
theorem exists_perm (hb : (l.map b).Nodup) : ∃ l' : List α, l'.Perm l ∧
    (l'.map b).Pairwise (· < ·) := by
  refine ⟨l.insertionSort (b · ≤ b ·), List.perm_insertionSort _ l, ?_⟩
  rw [List.map_insertionSort _ (· ≤ ·) b l fun _ _ _ _ => Iff.rfl]
  exact (List.sortedLE_insertionSort.sortedLT_of_nodup
    ((List.perm_insertionSort _ _).nodup_iff.2 hb)).pairwise

/-- If a numbering `b` keeps the cyclic order of the entries of a list in which `a` increases, then
`b` increases in some rotation of the list. -/
theorem exists_isRotated (ha : (l.map a).Pairwise (· < ·)) (hb : (l.map b).Nodup)
    (h : ∀ x ∈ l, ∀ y ∈ l, ∀ z ∈ l, a x < a y → a y < a z → sbtw (b x) (b y) (b z)) :
    ∃ l' : List α, l'.IsRotated l ∧ (l'.map b).Pairwise (· < ·) := by
  classical
  rcases eq_or_ne l [] with rfl | hl
  · exact ⟨[], .refl _, .nil⟩
  obtain ⟨m, hm, hmin⟩ := l.toFinset.exists_min_image b (by simpa [Finset.nonempty_iff_ne_empty])
  simp only [List.mem_toFinset] at hm hmin
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hm
  rw [List.pairwise_map, List.pairwise_append, List.pairwise_cons] at ha
  obtain ⟨h₁, ⟨hm₂, h₂⟩, h₁₂⟩ := ha
  have key {x y z} (hx hy hz hxy hyz) : sbtw (b x) (b y) (b z) := h x hx y hy z hz hxy hyz
  have hlt : ∀ y ∈ l₁ ++ m :: l₂, a y ≠ a m → b m < b y := fun y hy hne =>
    (hmin y hy).lt_of_ne fun e => hne (congrArg a (List.inj_on_of_nodup_map hb hm hy e)).symm
  have i₁ {y} (hy : y ∈ l₁) : y ∈ l₁ ++ m :: l₂ ∧ a y < a m ∧ b m < b y :=
    have h := h₁₂ y hy m (by simp)
    ⟨by simp [hy], h, hlt y (by simp [hy]) h.ne⟩
  have i₂ {y} (hy : y ∈ l₂) : y ∈ l₁ ++ m :: l₂ ∧ a m < a y ∧ b m < b y :=
    ⟨by simp [hy], hm₂ y hy, hlt y (by simp [hy]) (hm₂ y hy).ne'⟩
  simp only [sbtw_iff] at key
  refine ⟨m :: l₂ ++ l₁, List.isRotated_append, ?_⟩
  rw [List.pairwise_map, List.pairwise_append, List.pairwise_cons]
  refine ⟨⟨fun y hy => (i₂ hy).2.2, h₂.imp_of_mem fun hy hz hyz => ?_⟩,
    h₁.imp_of_mem fun hy hz hyz => ?_, fun y hy z hz => ?_⟩
  · have := key hm (i₂ hy).1 (i₂ hz).1 (i₂ hy).2.1 hyz
    have := i₂ hy
    have := i₂ hz
    omega
  · have := key (i₁ hy).1 (i₁ hz).1 hm hyz (i₁ hz).2.1
    have := i₁ hy
    have := i₁ hz
    omega
  · rcases List.mem_cons.1 hy with rfl | hy
    · exact (i₁ hz).2.2
    · have := key (i₁ hz).1 hm (i₂ hy).1 (i₁ hz).2.1 (i₂ hy).2.1
      have := i₁ hz
      have := i₂ hy
      omega

/-- Two numberings that increase in a list order its entries in the same way. -/
theorem lt_of_pairwise (ha : (l.map a).Pairwise (· < ·)) (hb : (l.map b).Pairwise (· < ·)) {x y : α}
    (hx : x ∈ l) (hy : y ∈ l) (hxy : a x < a y) : b x < b y := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  rw [List.pairwise_map, List.pairwise_iff_getElem] at ha hb
  rcases lt_trichotomy i j with h | rfl | h
  · exact hb i j hi hj h
  · exact absurd hxy (lt_irrefl _)
  · exact absurd hxy (ha j i hj hi h).asymm

/-- If `a` increases in a list and `b` in a rotation of it, then `b` keeps the cyclic order. -/
theorem sbtw_of_isRotated (ha : (l.map a).Pairwise (· < ·)) (hb : (l'.map b).Pairwise (· < ·))
    (h : l'.IsRotated l) {x y z : α} (hx : x ∈ l) (hy : y ∈ l) (hz : z ∈ l) (hxy : a x < a y)
    (hyz : a y < a z) : sbtw (b x) (b y) (b z) := by
  obtain ⟨n, rfl⟩ := h.symm
  rw [List.rotate_eq_drop_append_take_mod] at hb
  generalize n % l.length = k at hb
  rw [← List.take_append_drop k l] at ha hx hy hz
  generalize l.take k = l₁ at *
  generalize l.drop k = l₂ at *
  rw [List.map_append, List.pairwise_append] at ha hb
  rw [sbtw_iff]
  obtain ⟨ha₁, ha₂, ha⟩ := ha
  obtain ⟨hb₂, hb₁, hb⟩ := hb
  simp only [List.forall_mem_map] at ha hb
  rcases List.mem_append.1 hx with hx | hx <;> rcases List.mem_append.1 hy with hy | hy <;>
    rcases List.mem_append.1 hz with hz | hz
  · exact .inl ⟨lt_of_pairwise ha₁ hb₁ hx hy hxy, lt_of_pairwise ha₁ hb₁ hy hz hyz⟩
  · exact .inr (.inr ⟨hb z hz x hx, lt_of_pairwise ha₁ hb₁ hx hy hxy⟩)
  · exact absurd hyz (ha z hz y hy).asymm
  · exact .inr (.inl ⟨lt_of_pairwise ha₂ hb₂ hy hz hyz, hb z hz x hx⟩)
  · exact absurd hxy (ha y hy x hx).asymm
  · exact absurd hxy (ha y hy x hx).asymm
  · exact absurd hyz (ha z hz y hy).asymm
  · exact .inl ⟨lt_of_pairwise ha₂ hb₂ hx hy hxy, lt_of_pairwise ha₂ hb₂ hy hz hyz⟩

/-- Two entries follow each other in an increasing list if there is none between them. -/
theorem exists_eq_append_cons_cons (hb : (l.map b).Pairwise (· < ·)) {p q : α} (hp : p ∈ l)
    (hq : q ∈ l) (hpq : b p < b q) (h : ∀ x ∈ l, b p < b x → b q ≤ b x) :
    ∃ l₁ l₂, l = l₁ ++ p :: q :: l₂ := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hp
  rw [List.pairwise_map, List.pairwise_append, List.pairwise_cons] at hb
  obtain ⟨-, ⟨h₁, h₂⟩, h₃⟩ := hb
  rw [List.mem_append, List.mem_cons] at hq
  rcases hq with hq | rfl | hq
  · exact absurd (h₃ q hq p (by simp)) hpq.asymm
  · exact absurd hpq (lt_irrefl _)
  · rcases l₂ with _ | ⟨a, l₂⟩
    · simp at hq
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact ⟨l₁, l₂, rfl⟩
      · exact absurd ((List.pairwise_cons.1 h₂).1 q hq) (h a (by simp) (h₁ a (by simp))).not_gt

end SharedLemmasB.JacobiReading
