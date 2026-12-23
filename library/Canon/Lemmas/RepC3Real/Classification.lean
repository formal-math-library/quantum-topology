import Canon.Lemmas.RepC3Real.Basic

/-!
# The simple real representations of the cyclic group of order three

The plane of the rotation is simple, because a rotation by a third of a turn has no real
eigenvector; with the trivial representation it exhausts the simple objects of
`FDRep ℝ (Multiplicative (ZMod 3))` up to isomorphism.
-/

namespace CategoryTheory.RepC3Real

open MonoidalCategory Module Limits

attribute [local instance] invertibleNatCard

/-- The matrix of the generator. -/
theorem rotMat_gen : rotMat gen = !![0, -1; 1, -1] := by decide

/-- The rotation by a third of a turn has no real eigenvector. -/
theorem eq_zero_of_rotMat_mulVec_eq_smul (w : Fin 2 → ℝ) (c : ℝ)
    (h : Matrix.toLin' ((rotMat gen).map (Int.castRingHom ℝ)) w = c • w) : w = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  rw [rotMat_gen] at h0 h1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  have hw : (c ^ 2 + c + 1) * w 1 = 0 := by linear_combination (-1 : ℝ) * h0 - c * h1
  have hw1 : w 1 = 0 := by
    rcases mul_eq_zero.1 hw with hc | hc
    · nlinarith [sq_nonneg (c + 1 / 2)]
    · exact hc
  have hw0 : w 0 = 0 := by rw [hw1] at h1; linarith
  funext i
  fin_cases i
  · exact hw0
  · exact hw1

/-- The plane of the rotation is a simple object: a subrepresentation of dimension one would
be spanned by a real eigenvector of the rotation. -/
theorem simple_rot : Simple rot := by
  refine ⟨fun {Y} f _ => ⟨fun hf h0 => ?_, fun hf => ?_⟩⟩
  · rw [h0, isIsoZero_iff_source_target_isZero] at hf
    have h2 : finrank ℝ rot = 0 := by
      have : Subsingleton rot := ⟨fun a b => by
        have ha : TensorCat.fdRepLin (𝟙 rot) a = TensorCat.fdRepLin (𝟙 rot) b := by
          rw [hf.2.eq_of_src (𝟙 rot) 0]
          rfl
        exact ha⟩
      exact Module.finrank_zero_of_subsingleton
    rw [finrank_rot] at h2
    exact two_ne_zero h2
  · have hinj := TensorCat.fdRep_injective_of_mono f
    have hle : finrank ℝ Y ≤ 2 :=
      (LinearMap.finrank_le_finrank_of_injective hinj).trans_eq finrank_rot
    have hpos : 0 < finrank ℝ Y :=
      TensorCat.fdRep_finrank_pos Y fun hY => hf (hY.eq_of_src _ _)
    rcases (by omega : finrank ℝ Y = 1 ∨ finrank ℝ Y = 2) with h1 | h2
    · exfalso
      obtain ⟨y, hy0, hy⟩ := finrank_eq_one_iff'.1 h1
      obtain ⟨c, hc⟩ := hy (Y.ρ gen y)
      have hcomm := TensorCat.fdRep_hom_comm_apply f gen y
      rw [← hc] at hcomm
      have hz : TensorCat.fdRepLin f y = 0 :=
        eq_zero_of_rotMat_mulVec_eq_smul (TensorCat.fdRepLin f y) c
          (hcomm.symm.trans (map_smul (TensorCat.fdRepLin f) c y))
      exact hy0 (hinj (hz.trans (map_zero _).symm))
    · exact TensorCat.fdRep_isIso_of_bijective f ⟨hinj,
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (h2.trans finrank_rot.symm)).mp hinj⟩

/-- The two objects `simples i` are simple. -/
theorem simple_simples (i : Fin 2) : Simple (simples i) := by
  fin_cases i
  · exact TensorCat.fdRep_simple_unit ℝ C3
  · exact simple_rot

/-- A representation with no non-zero morphism from the trivial representation nor from the
plane of the rotation has dimension zero: the sum of the two characters is supported at the
unit element. -/
theorem finrank_eq_zero_of_orth (X : RepC3Real)
    (h : ∀ i, finrank ℝ (simples i ⟶ X) = 0) : finrank ℝ X = 0 := by
  have e0 := finrank_hom_eq X 0
  have e1 := finrank_hom_eq X 1
  rw [h 0] at e0
  rw [h 1] at e1
  have hsum : ∑ g : C3, X.character g * ((charTable 0 g : ℝ) + (charTable 1 g : ℝ)) = 0 := by
    simp only [mul_add, Finset.sum_add_distrib]
    have e0' : ∑ g : C3, X.character g * (charTable 0 g : ℝ) = 0 := by
      have := e0; simp only [Nat.cast_zero] at this; linarith
    have e1' : ∑ g : C3, X.character g * (charTable 1 g : ℝ) = 0 := by
      have := e1; simp only [Nat.cast_zero] at this; linarith
    rw [e0', e1', add_zero]
  have hreg : ∀ g : C3, ((charTable 0 g : ℝ) + (charTable 1 g : ℝ)) = if g = 1 then 3 else 0 :=
    fun g => by
      have h' := congrArg (Int.cast (R := ℝ)) (charTable_add g)
      rw [Int.cast_add] at h'
      rw [h']
      split_ifs <;> simp
  simp only [hreg, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hsum
  rw [FDRep.char_one] at hsum
  have : (finrank ℝ X : ℝ) = 0 := by linarith
  exact_mod_cast this

/-- Classification: every simple real representation of the cyclic group of order three is
isomorphic to the trivial representation or to the plane of the rotation. -/
theorem exists_iso_simples (X : RepC3Real) (hX : Simple X) : ∃ i, Nonempty (X ≅ simples i) := by
  by_contra hne
  push Not at hne
  have h : ∀ i, finrank ℝ (simples i ⟶ X) = 0 := fun i => by
    by_contra h0
    obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.1 (Nat.pos_of_ne_zero h0)
    have := simple_simples i
    have := isIso_of_hom_simple hf
    exact (hne i).false (asIso f).symm
  have h0 := finrank_eq_zero_of_orth X h
  have : Subsingleton X := Module.finrank_zero_iff.1 h0
  exact id_nonzero X (by ext x; exact Subsingleton.elim _ _)

end CategoryTheory.RepC3Real
