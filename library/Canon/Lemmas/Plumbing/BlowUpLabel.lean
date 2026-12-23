import Canon.Lemmas.Plumbing.BlowUpGraph
import Canon.Lemmas.Plumbing.ZhatBlowUp

/-!
# The labels of the same spinᶜ structure before and after a blow-up

For a blow-up along the indicator `χ` of the neighbours of the new vertex, a label `b'` of the new
graph corresponds to the labels in the class of its restriction `b' + y χ`, where `y` is its last
entry.  Every label has one corresponding class, and the series of corresponding labels agree.

## Main statements

* `Plumbing.Graph.sameSpinCLabel_of_isBlowUpLabel`: the correspondence through restrictions.
* `Plumbing.Graph.IsBlowUp.isNegativeDefinite`: negative definiteness is kept.
* `Plumbing.Graph.IsBlowUp.exists_isBlowUpLabel`: every label has a corresponding one.
* `Plumbing.Graph.IsBlowUpLabel.sameSpinCLabel`: it is unique as a class.
* `Plumbing.Graph.IsBlowUpLabel.zhatCoeff_eq`: the series agree.
-/

open Matrix

namespace Plumbing

namespace Graph

variable {s : ℕ} {Γ : Graph s} {Γ' : Graph (s + 1)} {χ : Fin s → ℤ}

/-- The relation of labels is symmetric. -/
theorem SameSpinCLabel.symm {a a' : Fin s → ℤ} (h : Γ.SameSpinCLabel a a') :
    Γ.SameSpinCLabel a' a := by
  obtain ⟨n, hn⟩ := h
  exact ⟨-n, by rw [mulVec_neg, smul_neg, ← hn, neg_sub]⟩

/-- The relation of labels is transitive. -/
theorem SameSpinCLabel.trans {a a' a'' : Fin s → ℤ} (h : Γ.SameSpinCLabel a a')
    (h' : Γ.SameSpinCLabel a' a'') : Γ.SameSpinCLabel a a'' := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨n', hn'⟩ := h'
  exact ⟨n + n', by rw [mulVec_add, smul_add, ← hn, ← hn']; abel⟩

/-- The relation of labels is compatible with negation. -/
theorem SameSpinCLabel.neg {a a' : Fin s → ℤ} (h : Γ.SameSpinCLabel a a') :
    Γ.SameSpinCLabel (-a) (-a') := by
  obtain ⟨n, hn⟩ := h
  exact ⟨-n, by rw [mulVec_neg, smul_neg, ← hn]; abel⟩

/-- The blown up matrix over the integers, applied to a vector. -/
theorem mulVec_snoc_int
    (hold : ∀ i j : Fin s,
      Γ'.linkingMatrix i.castSucc j.castSucc = Γ.linkingMatrix i j - χ i * χ j)
    (hcol : ∀ i : Fin s, Γ'.linkingMatrix i.castSucc (Fin.last s) = χ i)
    (hrow : ∀ i : Fin s, Γ'.linkingMatrix (Fin.last s) i.castSucc = χ i)
    (hnew : Γ'.linkingMatrix (Fin.last s) (Fin.last s) = -1) (n : Fin s → ℤ) (k : ℤ) :
    Γ'.linkingMatrix *ᵥ Fin.snoc n k =
      Fin.snoc (Γ.linkingMatrix *ᵥ n + (k - χ ⬝ᵥ n) • χ) (χ ⬝ᵥ n - k) := by
  have hmv := mulVec_snoc_of_blowUp (R := ℤ) hold hcol hrow hnew n k
  have hid : ∀ {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ), A.map (Int.cast : ℤ → ℤ) = A :=
    fun A => rfl
  rw [hid, hid] at hmv
  simpa only [Int.cast_id] using hmv

/-- Restriction carries the image of the blown up matrix to that of the matrix. -/
theorem restrict_mulVec
    (hold : ∀ i j : Fin s,
      Γ'.linkingMatrix i.castSucc j.castSucc = Γ.linkingMatrix i j - χ i * χ j)
    (hcol : ∀ i : Fin s, Γ'.linkingMatrix i.castSucc (Fin.last s) = χ i)
    (hrow : ∀ i : Fin s, Γ'.linkingMatrix (Fin.last s) i.castSucc = χ i)
    (hnew : Γ'.linkingMatrix (Fin.last s) (Fin.last s) = -1) (z : Fin (s + 1) → ℤ) (w : Fin s) :
    (Γ'.linkingMatrix *ᵥ z) w.castSucc + χ w * (Γ'.linkingMatrix *ᵥ z) (Fin.last s) =
      (Γ.linkingMatrix *ᵥ Fin.init z) w := by
  conv_lhs => rw [← Fin.snoc_init_self z, mulVec_snoc_int hold hcol hrow hnew]
  simp
  ring

/-- Corresponding labels restrict to one class. -/
theorem sameSpinCLabel_of_isBlowUpLabel
    (hold : ∀ i j : Fin s,
      Γ'.linkingMatrix i.castSucc j.castSucc = Γ.linkingMatrix i j - χ i * χ j)
    (hcol : ∀ i : Fin s, Γ'.linkingMatrix i.castSucc (Fin.last s) = χ i)
    (hrow : ∀ i : Fin s, Γ'.linkingMatrix (Fin.last s) i.castSucc = χ i)
    (hnew : Γ'.linkingMatrix (Fin.last s) (Fin.last s) = -1)
    {b : Fin s → ℤ} {b' : Fin (s + 1) → ℤ} (h : Γ.IsBlowUpLabel Γ' b b') :
    Γ.SameSpinCLabel b (Fin.init b' + b' (Fin.last s) • χ) := by
  obtain ⟨-, -, -, k', ⟨z, hz⟩, ⟨n, hn⟩⟩ := h
  refine ⟨n - Fin.init z, funext fun w => ?_⟩
  have h1 := congrFun hz w.castSucc
  have h2 := congrFun hz (Fin.last s)
  have h3 := congrFun hn w
  have h4 := restrict_mulVec hold hcol hrow hnew z w
  have h5 := restrict_mulVec hold hcol hrow hnew 1 w
  have h6 : (Fin.init (1 : Fin (s + 1) → ℤ)) = 1 := rfl
  rw [h6] at h5
  simp only [characteristicVector, hcol, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, mulVec_sub, Fin.init] at h1 h2 h3 ⊢
  linear_combination h3 - h1 - χ w * h2 - h5 - 2 * h4

/-- The converse: a label restricting into the class corresponds. -/
theorem isBlowUpLabel_of_sameSpinCLabel
    (hold : ∀ i j : Fin s,
      Γ'.linkingMatrix i.castSucc j.castSucc = Γ.linkingMatrix i j - χ i * χ j)
    (hcol : ∀ i : Fin s, Γ'.linkingMatrix i.castSucc (Fin.last s) = χ i)
    (hrow : ∀ i : Fin s, Γ'.linkingMatrix (Fin.last s) i.castSucc = χ i)
    (hnew : Γ'.linkingMatrix (Fin.last s) (Fin.last s) = -1)
    {b : Fin s → ℤ} {b' : Fin (s + 1) → ℤ} (hblow : Γ.IsBlowUp Γ') (hb : Γ.IsSpinCLabel b)
    (hb' : Γ'.IsSpinCLabel b')
    (h : Γ.SameSpinCLabel b (Fin.init b' + b' (Fin.last s) • χ)) :
    Γ.IsBlowUpLabel Γ' b b' := by
  obtain ⟨n, hn⟩ := h
  refine ⟨hblow, hb, hb', Γ'.characteristicVector b', ⟨0, by simp⟩, n, funext fun w => ?_⟩
  have h3 := congrFun hn w
  have h5 := restrict_mulVec hold hcol hrow hnew 1 w
  have h6 : (Fin.init (1 : Fin (s + 1) → ℤ)) = 1 := rfl
  rw [h6] at h5
  simp only [characteristicVector, hcol, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Fin.init] at h3 ⊢
  linear_combination h3 + h5

/-- Two labels of the new graph with restrictions in one class are the same. -/
theorem sameSpinCLabel_of_restrict
    (hold : ∀ i j : Fin s,
      Γ'.linkingMatrix i.castSucc j.castSucc = Γ.linkingMatrix i j - χ i * χ j)
    (hcol : ∀ i : Fin s, Γ'.linkingMatrix i.castSucc (Fin.last s) = χ i)
    (hrow : ∀ i : Fin s, Γ'.linkingMatrix (Fin.last s) i.castSucc = χ i)
    (hnew : Γ'.linkingMatrix (Fin.last s) (Fin.last s) = -1)
    {a a' : Fin (s + 1) → ℤ} (ha : Γ'.IsSpinCLabel a) (ha' : Γ'.IsSpinCLabel a')
    (h : Γ.SameSpinCLabel (Fin.init a + a (Fin.last s) • χ)
      (Fin.init a' + a' (Fin.last s) • χ)) :
    Γ'.SameSpinCLabel a a' := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨j, hj⟩ : ∃ j, a' (Fin.last s) - a (Fin.last s) = 2 * j :=
    Int.modEq_iff_dvd.1 ((ha _).trans (ha' _).symm)
  refine ⟨Fin.snoc n (χ ⬝ᵥ n - j), funext fun i => ?_⟩
  refine Fin.lastCases ?_ (fun w => ?_) i
  · simp [mulVec_snoc_int hold hcol hrow hnew, hj]
  · have h3 := congrFun hn w
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat, Fin.init] at h3
    simp [mulVec_snoc_int hold hcol hrow hnew]
    linear_combination h3 - χ w * hj

/-- The indicator of the neighbours of the new vertex of a blow-up. -/
theorem IsBlowUp.exists_indicator (h : Γ.IsBlowUp Γ') :
    ∃ χ : Fin s → ℤ,
      (∀ i j : Fin s,
        Γ'.linkingMatrix i.castSucc j.castSucc = Γ.linkingMatrix i j - χ i * χ j) ∧
      (∀ i : Fin s, Γ'.linkingMatrix i.castSucc (Fin.last s) = χ i) ∧
      (∀ i : Fin s, Γ'.linkingMatrix (Fin.last s) i.castSucc = χ i) ∧
      Γ'.linkingMatrix (Fin.last s) (Fin.last s) = -1 ∧
      ((∃ v, χ = Pi.single v 1) ∨ ∃ u v, u ≠ v ∧ χ = Pi.single u 1 + Pi.single v 1) := by
  rcases h with ⟨v, rfl⟩ | ⟨u, v, huv, rfl⟩
  · obtain ⟨h1, h2, h3, h4⟩ := linkingMatrix_blowUpVertex Γ v
    exact ⟨_, h1, h2, h3, h4, Or.inl ⟨v, rfl⟩⟩
  · obtain ⟨h1, h2, h3, h4⟩ := linkingMatrix_blowUpEdge Γ huv
    exact ⟨_, h1, h2, h3, h4, Or.inr ⟨u, v, huv.ne, rfl⟩⟩

/-- A blow-up of a negative definite graph is negative definite. -/
theorem IsBlowUp.isNegativeDefinite (h : Γ.IsBlowUp Γ') (hneg : Γ.IsNegativeDefinite) :
    Γ'.IsNegativeDefinite := by
  obtain ⟨χ, hold, hcol, hrow, hnew, -⟩ := h.exists_indicator
  exact isNegativeDefinite_of_blowUp hneg hold hcol hrow hnew

/-- The degrees along the two kinds of indicators. -/
theorem degree_of_blowUp_leaf {v : Fin s}
    (hold : ∀ i j : Fin s, Γ'.linkingMatrix i.castSucc j.castSucc =
      Γ.linkingMatrix i j - (Pi.single v 1 : Fin s → ℤ) i * (Pi.single v 1 : Fin s → ℤ) j)
    (hcol : ∀ i : Fin s,
      Γ'.linkingMatrix i.castSucc (Fin.last s) = (Pi.single v 1 : Fin s → ℤ) i)
    (hrow : ∀ i : Fin s,
      Γ'.linkingMatrix (Fin.last s) i.castSucc = (Pi.single v 1 : Fin s → ℤ) i)
    (hnew : Γ'.linkingMatrix (Fin.last s) (Fin.last s) = -1) :
    (∀ i : Fin s, i ≠ v → Γ'.degree i.castSucc = Γ.degree i) ∧
      Γ'.degree v.castSucc = Γ.degree v + 1 ∧ Γ'.degree (Fin.last s) = 1 := by
  obtain ⟨h1, h2⟩ := degree_of_blowUp hold hcol hrow hnew
  refine ⟨fun i hi => ?_, ?_, ?_⟩
  · have := h1 i
    simp [hi] at this
    omega
  · have := h1 v
    simp at this
    omega
  · simp at h2
    omega

/-- The degrees along the indicator of two vertices. -/
theorem degree_of_blowUp_edge {u v : Fin s} (huv : u ≠ v)
    (hold : ∀ i j : Fin s, Γ'.linkingMatrix i.castSucc j.castSucc = Γ.linkingMatrix i j -
      (Pi.single u 1 + Pi.single v 1 : Fin s → ℤ) i * (Pi.single u 1 + Pi.single v 1 : Fin s → ℤ) j)
    (hcol : ∀ i : Fin s, Γ'.linkingMatrix i.castSucc (Fin.last s) =
      (Pi.single u 1 + Pi.single v 1 : Fin s → ℤ) i)
    (hrow : ∀ i : Fin s, Γ'.linkingMatrix (Fin.last s) i.castSucc =
      (Pi.single u 1 + Pi.single v 1 : Fin s → ℤ) i)
    (hnew : Γ'.linkingMatrix (Fin.last s) (Fin.last s) = -1) :
    (∀ i : Fin s, Γ'.degree i.castSucc = Γ.degree i) ∧ Γ'.degree (Fin.last s) = 2 := by
  obtain ⟨h1, h2⟩ := degree_of_blowUp hold hcol hrow hnew
  refine ⟨fun i => ?_, ?_⟩
  · have := h1 i
    rcases eq_or_ne i u with rfl | hu
    · simp [Finset.sum_add_distrib, huv] at this
      omega
    · rcases eq_or_ne i v with rfl | hv
      · simp [Finset.sum_add_distrib, hu] at this
        omega
      · simp [hu, hv] at this
        omega
  · simp [Finset.sum_add_distrib] at h2
    omega

/-- Every label has a corresponding one on the blow-up. -/
theorem IsBlowUp.exists_isBlowUpLabel (h : Γ.IsBlowUp Γ') {b : Fin s → ℤ}
    (hb : Γ.IsSpinCLabel b) : ∃ b', Γ.IsBlowUpLabel Γ' b b' := by
  obtain ⟨χ, hold, hcol, hrow, hnew, ⟨v, rfl⟩ | ⟨u, v, huv, rfl⟩⟩ := h.exists_indicator
  · obtain ⟨hd, hdv, hde⟩ := degree_of_blowUp_leaf hold hcol hrow hnew
    refine ⟨Fin.snoc (b - Pi.single v 1) 1,
      isBlowUpLabel_of_sameSpinCLabel hold hcol hrow hnew h hb ?_ ⟨0, by simp⟩⟩
    intro i
    refine Fin.lastCases ?_ (fun w => ?_) i
    · simp [hde]
    · have := hb w
      rcases eq_or_ne w v with rfl | hw
      · simp only [Int.ModEq, Fin.snoc_castSucc, Pi.sub_apply, Pi.single_eq_same, hdv] at this ⊢
        push_cast
        omega
      · simpa [hw, hd w hw] using this
  · obtain ⟨hd, hde⟩ := degree_of_blowUp_edge huv hold hcol hrow hnew
    refine ⟨Fin.snoc b 0,
      isBlowUpLabel_of_sameSpinCLabel hold hcol hrow hnew h hb ?_ ⟨0, by simp⟩⟩
    intro i
    refine Fin.lastCases ?_ (fun w => ?_) i
    · simp [hde, Int.ModEq]
    · simpa [hd w] using hb w

/-- Labels corresponding to one label are the same. -/
theorem IsBlowUpLabel.sameSpinCLabel {b : Fin s → ℤ} {b' b'' : Fin (s + 1) → ℤ}
    (h : Γ.IsBlowUpLabel Γ' b b') (h' : Γ.IsBlowUpLabel Γ' b b'') :
    Γ'.SameSpinCLabel b' b'' := by
  obtain ⟨χ, hold, hcol, hrow, hnew, -⟩ := h.1.exists_indicator
  exact sameSpinCLabel_of_restrict hold hcol hrow hnew h.2.2.1 h'.2.2.1
    ((sameSpinCLabel_of_isBlowUpLabel hold hcol hrow hnew h).symm.trans
      (sameSpinCLabel_of_isBlowUpLabel hold hcol hrow hnew h'))

/-- The series of corresponding labels agree. -/
theorem IsBlowUpLabel.zhatCoeff_eq {b : Fin s → ℤ} {b' : Fin (s + 1) → ℤ}
    (h : Γ.IsBlowUpLabel Γ' b b') (hneg : Γ.IsNegativeDefinite) (e : ℚ) :
    Γ'.zhatCoeff (-b') e = Γ.zhatCoeff (-b) e := by
  obtain ⟨χ, hold, hcol, hrow, hnew, hχ⟩ := h.1.exists_indicator
  have hsame := sameSpinCLabel_of_isBlowUpLabel hold hcol hrow hnew h
  have hsplit : -b' = Fin.snoc (-Fin.init b') (-b' (Fin.last s)) := by
    funext i
    refine Fin.lastCases ?_ (fun w => ?_) i <;> simp [Fin.init]
  rw [hsplit, ← zhatCoeff_congr hsame.neg]
  have hres : -(Fin.init b' + b' (Fin.last s) • χ) = -Fin.init b' + -b' (Fin.last s) • χ := by
    rw [neg_smul, neg_add]
  rw [hres]
  have hlast := h.2.2.1 (Fin.last s)
  rcases hχ with ⟨v, rfl⟩ | ⟨u, v, huv, rfl⟩
  · obtain ⟨hd, hdv, hde⟩ := degree_of_blowUp_leaf hold hcol hrow hnew
    refine zhatCoeff_eq_of_blowUp_leaf hneg hold hcol hrow hnew hd hdv hde _ ?_ e
    rw [hde, Int.ModEq] at hlast
    rw [Int.odd_iff]
    omega
  · obtain ⟨hd, hde⟩ := degree_of_blowUp_edge huv hold hcol hrow hnew
    refine zhatCoeff_eq_of_blowUp_edge hneg huv hold hcol hrow hnew hd hde _ ?_ e
    rw [hde, Int.ModEq] at hlast
    rw [Int.even_iff]
    omega

end Graph

end Plumbing
