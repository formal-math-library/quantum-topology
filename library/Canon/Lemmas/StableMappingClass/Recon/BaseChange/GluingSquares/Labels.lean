/-
The labellings of two nodes on the points.
-/
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.SplitSums

/-!
# The labellings on the points

The values of the labellings which arise when a second node is added.
-/

noncomputable section

namespace StableMappingClass.Recon

variable {n n₁ n₂ : ℕ}

/-- The exchange of the last two points fixes the others. -/
theorem swap_last_castSucc (j : Fin n) :
    Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)) j.castSucc.castSucc =
      j.castSucc.castSucc :=
  Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff, j.2.ne]) (by simp [Fin.ext_iff]; omega)

section PairExchange

variable (n)

theorem pairExchange_symm_apply (j : Fin n) :
    (pairExchange n).symm j.castSucc.castSucc.castSucc.castSucc =
      j.castSucc.castSucc.castSucc.castSucc := by
  rw [Equiv.symm_apply_eq]
  ext
  have := j.2
  simp [pairExchange, Equiv.swap_apply_def, Fin.ext_iff]
  split_ifs <;> simp_all <;> omega

theorem pairExchange_symm_zero :
    (pairExchange n).symm (Fin.last n).castSucc.castSucc.castSucc =
      (Fin.last (n + 2)).castSucc := by
  rw [Equiv.symm_apply_eq]
  ext
  simp [pairExchange, Equiv.swap_apply_def, Fin.ext_iff]

theorem pairExchange_symm_one :
    (pairExchange n).symm (Fin.last (n + 1)).castSucc.castSucc = Fin.last (n + 3) := by
  rw [Equiv.symm_apply_eq]
  ext
  simp [pairExchange, Equiv.swap_apply_def, Fin.ext_iff]

theorem pairExchange_symm_two :
    (pairExchange n).symm (Fin.last (n + 2)).castSucc =
      (Fin.last n).castSucc.castSucc.castSucc := by
  rw [Equiv.symm_apply_eq]
  ext
  simp [pairExchange, Equiv.swap_apply_def, Fin.ext_iff]

theorem pairExchange_symm_three :
    (pairExchange n).symm (Fin.last (n + 3)) = (Fin.last (n + 1)).castSucc.castSucc := by
  rw [Equiv.symm_apply_eq]
  ext
  simp [pairExchange, Equiv.swap_apply_def, Fin.ext_iff]

/-- The exchange of the pairs is an involution. -/
theorem pairExchange_mul_self : pairExchange n * pairExchange n = 1 :=
  Equiv.ext fun j => by
    simp only [pairExchange, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, Equiv.swap_apply_def,
      Fin.ext_iff]
    split_ifs <;> simp_all

end PairExchange

section CycleLast

variable (n)

/-- The permutation in a non-separating gluing with a new point fixes the first points. -/
theorem cycleIcc_symm_apply (j : Fin n) :
    (Fin.cycleIcc (Fin.last n).castSucc.castSucc (Fin.last (n + 2))).symm
      j.castSucc.castSucc.castSucc = j.castSucc.castSucc.castSucc := by
  rw [Equiv.symm_apply_eq, Fin.cycleIcc_of_lt (by simp [Fin.lt_def])]

theorem cycleIcc_symm_zero :
    (Fin.cycleIcc (Fin.last n).castSucc.castSucc (Fin.last (n + 2))).symm
      (Fin.last n).castSucc.castSucc = Fin.last (n + 2) := by
  rw [Equiv.symm_apply_eq, Fin.cycleIcc_of_last (Fin.le_last _)]

theorem cycleIcc_symm_one :
    (Fin.cycleIcc (Fin.last n).castSucc.castSucc (Fin.last (n + 2))).symm
      (Fin.last (n + 1)).castSucc = (Fin.last n).castSucc.castSucc := by
  rw [Equiv.symm_apply_eq, Fin.cycleIcc_of_ge_of_lt le_rfl (by simp [Fin.lt_def])]
  simp [Fin.ext_iff]

theorem cycleIcc_symm_two :
    (Fin.cycleIcc (Fin.last n).castSucc.castSucc (Fin.last (n + 2))).symm
      (Fin.last (n + 2)) = (Fin.last (n + 1)).castSucc := by
  rw [Equiv.symm_apply_eq, Fin.cycleIcc_of_ge_of_lt (by simp [Fin.le_def])
    (by simp [Fin.lt_def])]
  simp

end CycleLast

section CycleBlock

variable {a k : ℕ} (h : a + 1 + k = a + k + 1)

/-- The permutation in a separating gluing with a new point on the first side. -/
theorem cycleIcc_block_castAdd (i : Fin a) :
    Fin.cycleIcc ⟨a, by omega⟩ (Fin.last (a + k)) (Fin.castAdd k i).castSucc =
      blockLabel h (Sum.inl i.castSucc) := by
  rw [Fin.cycleIcc_of_lt (by simp [Fin.lt_def])]
  ext; simp [blockLabel]

theorem cycleIcc_block_natAdd (i : Fin k) :
    Fin.cycleIcc ⟨a, by omega⟩ (Fin.last (a + k)) (Fin.natAdd a i).castSucc =
      blockLabel h (Sum.inr i) := by
  rw [Fin.cycleIcc_of_ge_of_lt (by simp [Fin.le_def]) (by simp [Fin.lt_def])]
  ext
  rw [Fin.val_add_one_of_lt (by simp [Fin.lt_def])]
  simp [blockLabel]
  omega

theorem cycleIcc_block_last :
    Fin.cycleIcc ⟨a, by omega⟩ (Fin.last (a + k)) (Fin.last (a + k)) =
      blockLabel h (Sum.inl (Fin.last a)) := by
  rw [Fin.cycleIcc_of_last (Fin.le_last _)]
  ext; simp [blockLabel]

end CycleBlock

variable (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n)

theorem splitPair_inl_castSucc (i : Fin n₁) :
    splitPair e (Sum.inl i.castSucc) = (e (Sum.inl i)).castSucc.castSucc :=
  (splitPair_inl_castAdd e i).trans (Fin.ext rfl)

theorem splitPair_inr_castSucc (i : Fin n₂) :
    splitPair e (Sum.inr i.castSucc) = (e (Sum.inr i)).castSucc.castSucc :=
  (splitPair_inr_castAdd e i).trans (Fin.ext rfl)

theorem splitPair_inl_last :
    splitPair e (Sum.inl (Fin.last n₁)) = (Fin.last n).castSucc :=
  (congrArg (fun k => splitPair e (Sum.inl k)) (Fin.ext rfl)).trans
    ((splitPair_inl_natAdd e 0).trans (Fin.ext rfl))

theorem splitPair_inr_last :
    splitPair e (Sum.inr (Fin.last n₂)) = Fin.last (n + 1) :=
  (congrArg (fun k => splitPair e (Sum.inr k)) (Fin.ext rfl)).trans
    ((splitPair_inr_natAdd e 0).trans (Fin.ext rfl))

theorem addPairLeft_inl_castSucc (i : Fin n₁) :
    addPairLeft e (Sum.inl i.castSucc.castSucc) = (e (Sum.inl i)).castSucc.castSucc :=
  (addPairLeft_castAdd e i).trans (Fin.ext rfl)

theorem addPairLeft_inl_castSucc_last :
    addPairLeft e (Sum.inl (Fin.last n₁).castSucc) = (Fin.last n).castSucc :=
  (congrArg (fun k => addPairLeft e (Sum.inl k)) (Fin.ext rfl)).trans
    ((addPairLeft_natAdd e 0).trans (Fin.ext rfl))

theorem addPairLeft_inl_last :
    addPairLeft e (Sum.inl (Fin.last (n₁ + 1))) = Fin.last (n + 1) :=
  (congrArg (fun k => addPairLeft e (Sum.inl k)) (Fin.ext rfl)).trans
    ((addPairLeft_natAdd e 1).trans (Fin.ext rfl))

theorem addPairLeft_inr_apply (i : Fin n₂) :
    addPairLeft e (Sum.inr i) = (e (Sum.inr i)).castSucc.castSucc :=
  (addPairLeft_inr e i).trans (Fin.ext rfl)

theorem addPairRight_inl_apply (i : Fin n₁) :
    addPairRight e (Sum.inl i) = (e (Sum.inl i)).castSucc.castSucc :=
  (addPairRight_inl e i).trans (Fin.ext rfl)

theorem addPairRight_inr_castSucc (i : Fin n₂) :
    addPairRight e (Sum.inr i.castSucc.castSucc) = (e (Sum.inr i)).castSucc.castSucc :=
  (addPairRight_castAdd e i).trans (Fin.ext rfl)

theorem addPairRight_inr_castSucc_last :
    addPairRight e (Sum.inr (Fin.last n₂).castSucc) = (Fin.last n).castSucc :=
  (congrArg (fun k => addPairRight e (Sum.inr k)) (Fin.ext rfl)).trans
    ((addPairRight_natAdd e 0).trans (Fin.ext rfl))

theorem addPairRight_inr_last :
    addPairRight e (Sum.inr (Fin.last (n₂ + 1))) = Fin.last (n + 1) :=
  (congrArg (fun k => addPairRight e (Sum.inr k)) (Fin.ext rfl)).trans
    ((addPairRight_natAdd e 1).trans (Fin.ext rfl))

theorem addPoint_inl_apply (i : Fin n₁) : addPoint e (Sum.inl i) = (e (Sum.inl i)).castSucc :=
  (addPoint_inl e i).trans (Fin.ext rfl)

theorem addPoint_inr_castSucc (i : Fin n₂) :
    addPoint e (Sum.inr i.castSucc) = (e (Sum.inr i)).castSucc :=
  (addPoint_inr_castAdd e i).trans (Fin.ext rfl)

theorem addPoint_inr_last : addPoint e (Sum.inr (Fin.last n₂)) = Fin.last n :=
  (congrArg (fun k => addPoint e (Sum.inr k)) (Fin.ext rfl)).trans
    ((addPoint_inr_natAdd e 0).trans (Fin.ext rfl))

theorem blockLeft_inl (k : ℕ) (i : Fin n₁) :
    blockLeft e k (Sum.inl i) = Fin.castAdd k (e (Sum.inl i)) := by
  ext; simp [blockLeft]

theorem blockLeft_inr_castAdd (k : ℕ) (i : Fin n₂) :
    blockLeft e k (Sum.inr (Fin.castAdd k i)) = Fin.castAdd k (e (Sum.inr i)) := by
  ext; simp [blockLeft]

theorem blockLeft_inr_natAdd (k : ℕ) (i : Fin k) :
    blockLeft e k (Sum.inr (Fin.natAdd n₂ i)) = Fin.natAdd n i := by
  ext; simp [blockLeft]

theorem blockRight_inl (k : ℕ) (i : Fin n₁) :
    blockRight k e (Sum.inl i) = Fin.natAdd k (e (Sum.inl i)) := by
  ext; simp [blockRight]

theorem blockRight_inr_castAdd (k : ℕ) (i : Fin k) :
    blockRight k e (Sum.inr (Fin.castAdd n₂ i)) = Fin.castAdd n i := by
  ext; simp [blockRight]

theorem blockRight_inr_natAdd (k : ℕ) (i : Fin n₂) :
    blockRight k e (Sum.inr (Fin.natAdd k i)) = Fin.natAdd k (e (Sum.inr i)) := by
  ext; simp [blockRight]

end StableMappingClass.Recon
