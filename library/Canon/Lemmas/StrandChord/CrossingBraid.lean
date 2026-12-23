/-
The elements of the crossings of Le, Murakami and Ohtsuki satisfy the braid relations.
-/
import Canon.Lemmas.StrandChord.ElementaryTangle
import Canon.Lemmas.StrandChord.BraidRep
import Canon.Lemmas.StrandChord.KZ

/-!
# The crossings and the braid group

The braid group on `n` strands acts through an associator `Φ` in the semidirect product of the
units of the completed algebra of chord diagrams on `n` strands with the permutations of the
strands (`StrandChord.braidRep`).  For the Knizhnik–Zamolodchikov associator the generator `σ_k`
goes to `x⁺_{k,n}` followed by the transposition of the strands `k` and `k + 1`: the element
`x⁺_{k,n}` of Le, Murakami and Ohtsuki with the crossing below it.  So the elements `Z(X⁺_{k,n})`
and `Z(X⁻_{k,n})` of the two crossings satisfy the relations of the braid group.

## Main results

* `ComplementaryLemmas.Crossing.braidRep_σ`: the images of the generators.
* `ComplementaryLemmas.Crossing.lowerElement_mul`: stacking two braids.
-/

namespace ComplementaryLemmas

namespace Crossing

open StrandChord StrandChord.CompletedChordAlgebra KZAssociator SemidirectProduct Braid
open StrandChord.ChordAlgebra (chordPart chordPart_comm)

/-- The number `1 / (2 π i)`. -/
noncomputable def scale : ℂ := (2 * (Real.pi : ℂ) * Complex.I)⁻¹

/-- `π i` times `1 / (2 π i)` is one half. -/
theorem pi_mul_I_mul_scale : Real.pi * Complex.I * scale = 2⁻¹ := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold scale
  field_simp [Complex.I_ne_zero]

/-- The Knizhnik–Zamolodchikov associator `φ(u₁₂ / (2 π i), u₂₃ / (2 π i))` is an associator. -/
theorem isAssociator_kz :
    IsAssociator ℂ (kzPhi (chordPart ℂ scale (0 : Fin 3) 1) (chordPart ℂ scale 1 2)) :=
  isAssociator_kzPhi_chordPart_of pi_mul_I_mul_scale

variable {m : ℕ}

/-- The chord between two strands, divided by `2 π i`, in the two notations of the library. -/
theorem scaledChord_eq {n : ℕ} (i j : Fin n) : scaledChord i j = chordPart ℂ scale i j := rfl

/-- The strands over the three strands of the associator, for the pair `k`, `k + 1`: the strands
before `k`, the strand `k` and the strand `k + 1`. -/
theorem filter_cab (k : Fin m) :
    Finset.univ.filter (fun a => BraidRep.cab (m + 1) k a = some 0) =
        Finset.univ.filter (· < k.castSucc) ∧
      Finset.univ.filter (fun a => BraidRep.cab (m + 1) k a = some 1) = {k.castSucc} ∧
      Finset.univ.filter (fun a => BraidRep.cab (m + 1) k a = some 2) = {k.succ} := by
  refine ⟨?_, ?_, ?_⟩
  · ext a
    rw [Finset.mem_filter, Finset.mem_filter, Fin.lt_def, Fin.val_castSucc]
    unfold BraidRep.cab
    split_ifs with h1 h2 h3 <;> simp <;> omega
  · ext a
    rw [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff, Fin.val_castSucc]
    unfold BraidRep.cab
    split_ifs with h1 h2 h3 <;> simp <;> omega
  · ext a
    rw [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff, Fin.val_succ]
    unfold BraidRep.cab
    split_ifs with h1 h2 h3 <;> simp <;> omega

/-- The element `v_{k,n}` is the associator with its first strand replaced by the strands before
`k` and its other strands placed on `k` and `k + 1`. -/
theorem pull_cab_eq_vElement (k : Fin m) :
    pull ℂ (BraidRep.cab (m + 1) k)
      (kzPhi (chordPart ℂ scale (0 : Fin 3) 1) (chordPart ℂ scale 1 2)) = vElement k := by
  obtain ⟨h0, h1, h2⟩ := filter_cab k
  rw [pull_kzPhi_chordPart _ _ (by decide) (by decide) h0 h1 h1 h2, vElement_eq_kzPhi]
  simp only [Finset.sum_singleton]
  rfl

/-- The transposition of the strands `k` and `k + 1` exchanges them in `v_{k,n}`: the sum of the
chords from the strands before `k` to the strand `k` becomes the sum of the chords from these
strands to the strand `k + 1`. -/
theorem permute_swap_vElement (k : Fin m) :
    permute ℂ (Equiv.swap k.castSucc k.succ) (vElement k) =
      evalPair (leftChords k.castSucc k.succ) (scaledChord k.castSucc k.succ) KZ.phi := by
  have hne : k.castSucc ≠ k.succ := (Fin.castSucc_lt_succ).ne
  have hswap : ∀ (j : Fin 3) (s : Finset (Fin (m + 1))),
      Finset.univ.filter (fun a => BraidRep.cab (m + 1) k a = some j) = s →
      Finset.univ.filter (fun a =>
        BraidRep.cab (m + 1) k ((Equiv.swap k.castSucc k.succ).symm a) = some j) =
        s.map (Equiv.swap k.castSucc k.succ).toEmbedding := by
    rintro j s rfl
    ext a
    rw [Finset.mem_filter, Finset.mem_map_equiv, Finset.mem_filter]
    simp
  obtain ⟨h0, h1, h2⟩ := filter_cab k
  have hlt : (Finset.univ.filter (· < k.castSucc)).map
      (Equiv.swap k.castSucc k.succ).toEmbedding = Finset.univ.filter (· < k.castSucc) := by
    ext a
    rw [Finset.mem_map_equiv, Equiv.symm_swap, Finset.mem_filter, Finset.mem_filter]
    by_cases ha : a = k.castSucc
    · subst ha
      rw [Equiv.swap_apply_left]
      simp [(Fin.castSucc_lt_succ (i := k)).le]
    · by_cases hb : a = k.succ
      · subst hb
        rw [Equiv.swap_apply_right]
        simp [(Fin.castSucc_lt_succ (i := k)).le]
      · rw [Equiv.swap_apply_of_ne_of_ne ha hb]
  rw [← pull_cab_eq_vElement, permute, pull_pull]
  simp only [Option.bind_some]
  rw [pull_kzPhi_chordPart _ _ (by decide) (by decide) ((hswap 0 _ h0).trans hlt)
      ((hswap 1 _ h1).trans (Finset.map_singleton _ _))
      ((hswap 1 _ h1).trans (Finset.map_singleton _ _))
      ((hswap 2 _ h2).trans (Finset.map_singleton _ _)), evalPair_phi_eq_kzPhi]
  simp only [Finset.sum_singleton, Equiv.toEmbedding_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right]
  rw [chordPart_comm _ hne.symm]
  rfl

/-- The element `v_{k,n}` as a unit of the completed algebra: the associator as a unit, with its
first strand replaced by the strands before `k` and its other strands placed on `k`, `k + 1`. -/
theorem val_pullU_cab (k : Fin m) :
    (pullU ℂ (BraidRep.cab (m + 1) k) isAssociator_kz.unit).val = vElement k ∧
      (pullU ℂ (BraidRep.cab (m + 1) k) isAssociator_kz.unit)⁻¹.val = uElement k := by
  have h : (pullU ℂ (BraidRep.cab (m + 1) k) isAssociator_kz.unit).val = vElement k :=
    pull_cab_eq_vElement k
  refine ⟨h, ?_⟩
  rw [uElement, ← h, Ring.inverse_unit]

/-- The element `R` placed on the strands `k` and `k + 1`. -/
theorem pullU_pair (k : Fin m) :
    pullU ℂ (BraidRep.pair (m + 1) k) (rMatrix ℂ (0 : Fin 2) 1) =
      rMatrix ℂ k.castSucc k.succ := by
  refine pullU_rMatrix_of_filter ℂ _ (by decide) ?_ ?_
  · ext a
    rw [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff, Fin.val_castSucc]
    unfold BraidRep.pair
    split_ifs with h1 h2 <;> simp <;> omega
  · ext a
    rw [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff, Fin.val_succ]
    unfold BraidRep.pair
    split_ifs with h1 h2 <;> simp <;> omega

/-- The image of the generator `σ_k` of the braid group: `x⁺_{k,n}` with the crossing of the
strands `k` and `k + 1` below it. -/
theorem braidRep_σ (k : Fin m) :
    (braidRep isAssociator_kz (m + 1) (BraidGroup.σ k)).left.val = xPlus k ∧
      (braidRep isAssociator_kz (m + 1) (BraidGroup.σ k)).right =
        Equiv.swap k.castSucc k.succ := by
  have hσ : braidRep isAssociator_kz (m + 1) (BraidGroup.σ k) =
      BraidRep.gen isAssociator_kz.unit (rMatrix ℂ (0 : Fin 2) 1) (m + 1) k :=
    braidRepOfPair_σ isAssociator_kz.isBraidingPair (m + 1) k
  rw [hσ]
  unfold BraidRep.gen
  constructor
  · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      SemidirectProduct.left_inl, SemidirectProduct.right_inl, SemidirectProduct.left_inr,
      SemidirectProduct.right_inr, map_one, one_mul, mul_one, SemidirectProduct.inv_left,
      SemidirectProduct.inv_right, inv_one, MulAut.one_apply]
    rw [pullU_pair, Units.val_mul, Units.val_mul, (val_pullU_cab k).2, xPlus,
      ← permute_swap_vElement, ← (val_pullU_cab k).1]
    rfl
  · simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inl,
      SemidirectProduct.right_inr, SemidirectProduct.inv_right, inv_one, one_mul, mul_one]
    rfl

/-- The image of the inverse of the generator `σ_k`: `x⁻_{k,n}` with the crossing of the strands
`k` and `k + 1` below it. -/
theorem braidRep_σ_inv (k : Fin m) :
    (braidRep isAssociator_kz (m + 1) (BraidGroup.σ k)⁻¹).left.val = xMinus k ∧
      (braidRep isAssociator_kz (m + 1) (BraidGroup.σ k)⁻¹).right =
        Equiv.swap k.castSucc k.succ := by
  have hne : k.castSucc ≠ k.succ := (Fin.castSucc_lt_succ).ne
  have hσ : braidRep isAssociator_kz (m + 1) (BraidGroup.σ k) =
      BraidRep.gen isAssociator_kz.unit (rMatrix ℂ (0 : Fin 2) 1) (m + 1) k :=
    braidRepOfPair_σ isAssociator_kz.isBraidingPair (m + 1) k
  have hr : permAut ℂ (Fin (m + 1)) (Equiv.swap k.castSucc k.succ)
      (rMatrix ℂ k.castSucc k.succ) = rMatrix ℂ k.castSucc k.succ := by
    rw [permAut_apply, pullU_rMatrix_of_filter ℂ _ hne (a := k.succ) (b := k.castSucc),
      rMatrix_comm ℂ hne.symm]
    · ext a
      rw [Finset.mem_filter, Finset.mem_singleton, Option.some_inj, Equiv.symm_apply_eq,
        Equiv.swap_apply_left]
      simp
    · ext a
      rw [Finset.mem_filter, Finset.mem_singleton, Option.some_inj, Equiv.symm_apply_eq,
        Equiv.swap_apply_right]
      simp
  have hs : (BraidGroup.adjSwap (m + 1) k)⁻¹ = Equiv.swap k.castSucc k.succ := Equiv.swap_inv _ _
  rw [map_inv, hσ]
  unfold BraidRep.gen
  constructor
  · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      SemidirectProduct.left_inl, SemidirectProduct.right_inl, SemidirectProduct.left_inr,
      SemidirectProduct.right_inr, map_one, one_mul, mul_one, SemidirectProduct.inv_left,
      SemidirectProduct.inv_right, inv_one, MulAut.one_apply, mul_inv_rev, inv_inv]
    rw [hs, pullU_pair, map_inv, hr, ← mul_assoc, Units.val_mul, Units.val_mul,
      (val_pullU_cab k).2, xMinus, ← permute_swap_vElement, ← (val_pullU_cab k).1]
    rfl
  · simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inl,
      SemidirectProduct.right_inr, SemidirectProduct.inv_right, inv_one, one_mul, mul_one]
    exact hs

/-- The chords of a braid on its components, numbered by their lower ends.  In the semidirect
product the element `x * g` stands for the chords `x` above the crossings of the permutation `g`,
on strands numbered by their upper ends; the component with the lower end `a` has the upper end
`g a`. -/
noncomputable def lowerElement {n : ℕ}
    (g : (CompletedChordAlgebra ℂ (Fin n))ˣ ⋊[permAut ℂ (Fin n)] Equiv.Perm (Fin n)) :
    CompletedChordAlgebra ℂ (Fin n) :=
  permute ℂ g.right⁻¹ g.left.val

/-- Stacking a braid `h` below a braid `g`: the components of `g` take the numbers of the lower
ends at which they leave `h`, and the chords of `h` come below those of `g`. -/
theorem lowerElement_mul {n : ℕ}
    (g h : (CompletedChordAlgebra ℂ (Fin n))ˣ ⋊[permAut ℂ (Fin n)] Equiv.Perm (Fin n)) :
    lowerElement (g * h) = permute ℂ h.right⁻¹ (lowerElement g) * lowerElement h := by
  have key : ∀ (σ : Equiv.Perm (Fin n)) (x : (CompletedChordAlgebra ℂ (Fin n))ˣ),
      permute ℂ σ x.val = (permAut ℂ (Fin n) σ x).val := fun _ _ => rfl
  unfold lowerElement
  rw [SemidirectProduct.mul_left, SemidirectProduct.mul_right, key, key, key, key, ← Units.val_mul,
    ← MulAut.mul_apply, ← map_mul, map_mul, ← MulAut.mul_apply, ← map_mul, mul_inv_rev,
    inv_mul_cancel_right]

/-- The elements `x⁺_{k,n}` and `x⁻_{k,n}`, with the strands `k` and `k + 1` exchanged, are the
chords of the braids `σ_k` and `σ_k⁻¹` on components numbered by their lower ends. -/
theorem lowerElement_σ (k : Fin m) :
    lowerElement (braidRep isAssociator_kz (m + 1) (BraidGroup.σ k)) =
        permute ℂ (Equiv.swap k.castSucc k.succ) (xPlus k) ∧
      lowerElement (braidRep isAssociator_kz (m + 1) (BraidGroup.σ k)⁻¹) =
        permute ℂ (Equiv.swap k.castSucc k.succ) (xMinus k) := by
  constructor
  · rw [lowerElement, (braidRep_σ k).1, (braidRep_σ k).2, Equiv.swap_inv]
  · rw [lowerElement, (braidRep_σ_inv k).1, (braidRep_σ_inv k).2, Equiv.swap_inv]

end Crossing

end ComplementaryLemmas
