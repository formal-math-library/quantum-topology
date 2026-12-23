import Canon.Other.Proofs.Lemmas.Combinatorics.BoundedShape

/-!
# Adding vertical strips to shapes

A vertical strip is added to a shape with at most `n` rows by choosing the rows that grow by one
box, provided the row lengths stay antitone. A column is the strip added to the empty shape in
the first rows.

## Main definitions

* `Canon.BoundedShape.CanAddStrip`, `Canon.BoundedShape.addStrip`, `Canon.BoundedShape.column`.
-/

open Finset Function

namespace Canon

namespace BoundedShape

variable {n k : ℕ}

/-- One box can be added to each row in `S`. -/
def CanAddStrip (μ : BoundedShape n k) (S : Finset (Fin n)) : Prop :=
  Antitone fun i => μ.1 i + if i ∈ S then 1 else 0

instance (μ : BoundedShape n k) : DecidablePred μ.CanAddStrip := fun _ => by
  unfold CanAddStrip Antitone; infer_instance

/-- The shape with one box added to each row in `S`. -/
def addStrip (μ : BoundedShape n k) (S : Finset (Fin n)) (h : μ.CanAddStrip S) :
    BoundedShape n (k + S.card) :=
  ⟨fun i => μ.1 i + if i ∈ S then 1 else 0, h, by simp [sum_add_distrib, μ.sum_eq]⟩

@[simp]
theorem addStrip_val (μ : BoundedShape n k) (S : Finset (Fin n)) (h : μ.CanAddStrip S)
    (i : Fin n) : (μ.addStrip S h).1 i = μ.1 i + if i ∈ S then 1 else 0 := rfl

/-- A strip with the same rows gives the same shape. -/
theorem addStrip_injective {μ : BoundedShape n k} {S T : Finset (Fin n)} (hS : μ.CanAddStrip S)
    (hT : μ.CanAddStrip T) (h : (μ.addStrip S hS).1 = (μ.addStrip T hT).1) : S = T := by
  ext i
  have := congrFun h i
  simp only [addStrip_val, Nat.add_left_cancel_iff] at this
  by_cases hi : i ∈ S <;> by_cases hi' : i ∈ T <;> simp_all

/-- The first `j` rows. -/
def initialRows (n j : ℕ) : Finset (Fin n) :=
  univ.filter fun i => (i : ℕ) < j

theorem mem_initialRows {j : ℕ} {i : Fin n} : i ∈ initialRows n j ↔ (i : ℕ) < j := by
  simp [initialRows]

theorem card_initialRows {j : ℕ} (hj : j ≤ n) : (initialRows n j).card = j := by
  have h : (initialRows n j).map Fin.valEmbedding = Finset.range j := by
    ext a
    simp only [mem_map, mem_initialRows, Fin.valEmbedding_apply, mem_range]
    exact ⟨fun ⟨i, hi, e⟩ => e ▸ hi, fun ha => ⟨⟨a, ha.trans_le hj⟩, ha, rfl⟩⟩
  rw [← card_map Fin.valEmbedding, h, card_range]

/-- The strips that can be added to the empty shape are the initial segments of the rows. -/
theorem canAddStrip_default_iff {S : Finset (Fin n)} :
    (default : BoundedShape n 0).CanAddStrip S ↔ S = initialRows n S.card := by
  have h0 : ∀ i, (default : BoundedShape n 0).1 i = 0 := fun i =>
    Nat.le_zero.mp ((default : BoundedShape n 0).le_size i)
  refine ⟨fun h => ?_, fun h a b hab => ?_⟩
  · have hdown : ∀ a b : Fin n, a ≤ b → b ∈ S → a ∈ S := fun a b hab hb => by
      by_contra ha
      simpa [h0, ha, hb] using h hab
    ext i
    rw [mem_initialRows]
    refine ⟨fun hi => ?_, fun hi => ?_⟩
    · have hle : Finset.Iic i ⊆ S := fun a ha => hdown a i (Finset.mem_Iic.1 ha) hi
      have := Finset.card_le_card hle
      rw [Fin.card_Iic] at this
      omega
    · by_contra hc
      have hlt : S ⊆ Finset.Iio i := fun a ha => Finset.mem_Iio.2 <|
        lt_of_not_ge fun hia => hc (hdown i a hia ha)
      have := Finset.card_le_card hlt
      rw [Fin.card_Iio] at this
      omega
  · simp only [h0, zero_add]
    rw [h]
    simp only [mem_initialRows]
    have hab' : (a : ℕ) ≤ b := hab
    split_ifs <;> omega

/-- The column of `j` boxes. -/
def column (n j : ℕ) (hj : j ≤ n) : BoundedShape n j :=
  ⟨fun i => if (i : ℕ) < j then 1 else 0, fun a b hab => by
      have hab' : (a : ℕ) ≤ b := hab
      show (if (b : ℕ) < j then 1 else 0) ≤ if (a : ℕ) < j then 1 else 0
      split_ifs <;> omega,
    by simpa [initialRows] using card_initialRows hj⟩

@[simp]
theorem column_val (n j : ℕ) (hj : j ≤ n) (i : Fin n) :
    (column n j hj).1 i = if (i : ℕ) < j then 1 else 0 := rfl

end BoundedShape

end Canon
