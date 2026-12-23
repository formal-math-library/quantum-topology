/-
Only the middle degree of the complex of a nerve carries signature.
-/
import Canon.Lemmas.TopologicalTheories.CG.Locality.ComplexSignature
import Canon.Lemmas.TopologicalTheories.Rho.Duality.NerveMatrix

/-!
# The middle degree

A hermitian matrix which pairs complementary degrees of the truncated complex of a nerve has on
the cocycles the signature of its middle block on the middle cocycles: the other degrees are
interchanged with their negatives by changing the signs below the middle.

## Main definitions

* `FarTopology.CG.degreeScale`, `FarTopology.CG.middleIndex`.

## Main results

* `FarTopology.CG.signatureOn_cycles_middle`.
-/

open Matrix TopologicalFour.LTwo FarTopology.Rho.Duality

noncomputable section

namespace FarTopology.CG

variable {X : Type} [MetricSpace X] {ε : ℝ} {N : Nerve X ε} {m : ℕ}

/-- The indices of the middle degree. -/
def middleIndex (N : Nerve X ε) {k : ℕ} (hk : k + k = m) (v : N.Tuple k) : Idx N m :=
  ⟨⟨k, by omega⟩, v⟩

/-- Scaling each degree by a factor. -/
def degreeScale (s : ℕ → ℝ) : (Idx N m → ℂ) →ₗ[ℝ] (Idx N m → ℂ) where
  toFun u i := s i.1 • u i
  map_add' _ _ := funext fun _ => smul_add _ _ _
  map_smul' r _ := funext fun _ => smul_comm _ r _

/-- The coboundary raises the degree by one. -/
theorem coboundary_mulVec_degreeScale (s : ℕ → ℝ) (u : Idx N m → ℂ) (i : Idx N m) :
    ((coboundary N m).map (Rat.castHom ℂ) *ᵥ degreeScale s u) i =
      s (i.1 - 1) • ((coboundary N m).map (Rat.castHom ℂ) *ᵥ u) i := by
  simp only [mulVec, dotProduct, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : (i.1 : ℕ) = j.1 + 1
  · show _ * (s j.1 • u j) = _
    rw [h, Nat.add_sub_cancel, mul_smul_comm]
  · have h0 : coboundary N m i j = 0 := by
      simp [coboundary, assemble, upFam_of_ne _ h]
    simp [h0]

/-- Scaling degrees keeps the cocycles. -/
theorem degreeScale_mem_cycles (s : ℕ → ℝ) {u : Idx N m → ℂ}
    (hu : u ∈ cycles ((coboundary N m).map (Rat.castHom ℂ))) :
    degreeScale s u ∈ cycles ((coboundary N m).map (Rat.castHom ℂ)) :=
  mem_cycles.2 (funext fun i => by
    rw [coboundary_mulVec_degreeScale, mem_cycles.1 hu]; simp)

/-- The value of the real form after scaling degrees. -/
theorem realForm_degreeScale (M : Matrix (Idx N m) (Idx N m) ℂ) (s t : ℕ → ℝ)
    (u v : Idx N m → ℂ) :
    realForm M (degreeScale s u) (degreeScale t v) =
      ∑ i, ∑ j, s i.1 * t j.1 * (star (u i) * (M i j * v j)).re := by
  simp only [realForm_apply, dotProduct, mulVec, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  show (star (s i.1 • u i) * (M i j * (t j.1 • v j))).re = _
  simp only [Complex.real_smul, star_mul', Complex.star_def, Complex.conj_ofReal]
  rw [show (s i.1 : ℂ) * starRingEnd ℂ (u i) * (M i j * ((t j.1 : ℂ) * v j)) =
      ((s i.1 * t j.1 : ℝ) : ℂ) * (starRingEnd ℂ (u i) * (M i j * v j)) by push_cast; ring,
    Complex.re_ofReal_mul]

/-- **Only the middle degree carries signature.** -/
theorem signatureOn_cycles_middle {M : Matrix (Idx N m) (Idx N m) ℂ} (hM : M.IsHermitian)
    {k : ℕ} (hk : k + k = m) (hdeg : ∀ i j, M i j ≠ 0 → (i.1 : ℕ) + j.1 = m) :
    (realForm M).signatureOn (cycles ((coboundary N m).map (Rat.castHom ℂ))) =
      (realForm (M.submatrix (middleIndex N hk) (middleIndex N hk))).signatureOn
        (LinearMap.ker (((opBlock (N.tupleBdry k)).map (Rat.castHom ℂ)).mulVecLin.restrictScalars
          ℝ)) := by
  classical
  set d := (coboundary N m).map (Rat.castHom ℂ) with hd
  set sMid : ℕ → ℝ := fun q => if q = k then 1 else 0 with hsMid
  set sOut : ℕ → ℝ := fun q => if q = k then 0 else 1 with hsOut
  set sFlip : ℕ → ℝ := fun q => if q = k then 0 else if q < k then -1 else 1 with hsFlip
  set A := (cycles d).map (degreeScale (N := N) (m := m) sMid) with hA
  set C := (cycles d).map (degreeScale (N := N) (m := m) sOut) with hC
  have hsum : A ⊔ C = cycles d := by
    refine le_antisymm (sup_le ?_ ?_) fun u hu => Submodule.mem_sup.2
      ⟨_, Submodule.mem_map_of_mem hu, _, Submodule.mem_map_of_mem hu, funext fun i => ?_⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact degreeScale_mem_cycles _ hu
    · rintro _ ⟨u, hu, rfl⟩
      exact degreeScale_mem_cycles _ hu
    · show sMid i.1 • u i + sOut i.1 • u i = u i
      by_cases h : (i.1 : ℕ) = k <;> simp [hsMid, hsOut, h]
  rw [← hsum, LinearMap.BilinForm.signatureOn_sup (realForm_isSymm hM)]
  swap
  · rintro _ ⟨u, -, rfl⟩ _ ⟨v, -, rfl⟩
    rw [realForm_degreeScale]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases h : M i j = 0
    · simp [h]
    · by_cases hi : (i.1 : ℕ) = k
      · have hj : (j.1 : ℕ) = k := by have := hdeg i j h; omega
        simp [hsOut, hj]
      · simp [hsMid, hi]
  have hCzero : (realForm M).signatureOn C = 0 := by
    have hval : ∀ u, (-realForm M) (degreeScale sOut u) (degreeScale sOut u) =
        realForm M (degreeScale sFlip u) (degreeScale sFlip u) := fun u => by
      rw [LinearMap.neg_apply, LinearMap.neg_apply, realForm_degreeScale, realForm_degreeScale,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : M i j = 0
      · simp [h]
      have hij := hdeg i j h
      simp only [hsOut, hsFlip]
      split_ifs <;> first | omega | ring
    have hflip : (cycles d).map (degreeScale (N := N) (m := m) sFlip) = C := by
      refine le_antisymm ?_ ?_ <;> rintro _ ⟨u, hu, rfl⟩ <;>
        refine ⟨degreeScale sFlip u, degreeScale_mem_cycles _ hu, funext fun i => ?_⟩
      · show sOut i.1 • sFlip i.1 • u i = sFlip i.1 • u i
        simp only [hsOut, hsFlip]
        split_ifs <;> simp
      · show sFlip i.1 • sFlip i.1 • u i = sOut i.1 • u i
        simp only [hsOut, hsFlip]
        split_ifs <;> simp
    have h := LinearMap.BilinForm.signatureOn_eq_of_pullback (-realForm M) (realForm M)
      (p := degreeScale (N := N) (m := m) sOut ∘ₗ (cycles d).subtype)
      (p' := degreeScale (N := N) (m := m) sFlip ∘ₗ (cycles d).subtype) (A := C) (A' := C)
      (by rw [LinearMap.range_comp, Submodule.range_subtype])
      (by rw [LinearMap.range_comp, Submodule.range_subtype, hflip]) fun u => hval u
    rw [LinearMap.BilinForm.signatureOn_neg] at h
    omega
  rw [hCzero, add_zero]
  -- the middle degree
  set K := LinearMap.ker (((opBlock (N.tupleBdry k)).map (Rat.castHom ℂ)).mulVecLin.restrictScalars
    ℝ)
  let inc : (N.Tuple k → ℂ) →ₗ[ℝ] (Idx N m → ℂ) :=
    { toFun := fun u i => if h : (i.1 : ℕ) = k then u (h ▸ i.2) else 0
      map_add' := fun u v => funext fun i => by
        by_cases h : (i.1 : ℕ) = k <;> simp [h]
      map_smul' := fun r u => funext fun i => by
        by_cases h : (i.1 : ℕ) = k <;> simp [h] }
  have hinc : ∀ u v, inc u (middleIndex N hk v) = u v := fun u v => dif_pos rfl
  have hinc0 : ∀ u (i : Idx N m), (i.1 : ℕ) ≠ k → inc u i = 0 := fun u i h => dif_neg h
  have hsumMid : ∀ (f : Idx N m → ℂ), (∀ i, (i.1 : ℕ) ≠ k → f i = 0) →
      ∑ i, f i = ∑ v, f (middleIndex N hk v) := fun f hf => by
    rw [Fintype.sum_sigma]
    exact Finset.sum_eq_single (⟨k, by omega⟩ : Fin (m + 2))
      (fun q _ hq => Finset.sum_eq_zero fun v _ => hf _ fun e => hq (Fin.ext e)) (by simp)
  have hmul : ∀ u (i : Idx N m) (w : N.Tuple (k + 1)) (hkm : k + 1 < m + 2),
      i = ⟨⟨k + 1, hkm⟩, w⟩ →
        (d *ᵥ inc u) i = ((opBlock (N.tupleBdry k)).map (Rat.castHom ℂ) *ᵥ u) w := by
    rintro u _ w hkm rfl
    simp only [mulVec, dotProduct]
    rw [hsumMid _ fun j hj => by rw [hinc0 u j hj, mul_zero]]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hinc]
    show ((coboundary N m).map _) _ _ * _ = _
    simp only [coboundary, assemble, Matrix.map_apply, Matrix.of_apply, middleIndex, upFam_self]
  refine LinearMap.BilinForm.signatureOn_eq_of_pullback _ _ (p := inc ∘ₗ K.subtype)
    (p' := K.subtype) ?_ (Submodule.range_subtype K) fun u => ?_
  · rw [LinearMap.range_comp, Submodule.range_subtype]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      refine ⟨inc u, mem_cycles.2 (funext fun i => ?_), funext fun i => ?_⟩
      · obtain ⟨⟨q, hq⟩, w⟩ := i
        by_cases hqk : q = k + 1
        · subst hqk
          rw [hmul u _ w hq rfl]
          exact congrFun (LinearMap.mem_ker.1 hu) w
        · refine Finset.sum_eq_zero fun j _ => ?_
          by_cases hj : (j.1 : ℕ) = k
          · show ((coboundary N m).map _) _ _ * _ = _
            simp [coboundary, assemble, upFam_of_ne _ (show q ≠ j.1 + 1 by omega)]
          · exact mul_eq_zero_of_right _ (hinc0 u j hj)
      · show sMid i.1 • inc u i = inc u i
        by_cases h : (i.1 : ℕ) = k
        · simp [hsMid, h]
        · simp [hinc0 u i h]
    · rintro _ ⟨u, hu, rfl⟩
      have e : inc (u ∘ middleIndex N hk) = degreeScale sMid u := funext fun i => by
        show _ = sMid i.1 • u i
        by_cases h : (i.1 : ℕ) = k
        · obtain ⟨⟨q, hq⟩, v⟩ := i
          change q = k at h
          subst h
          rw [show (⟨⟨q, hq⟩, v⟩ : Idx N m) = middleIndex N hk v from rfl, hinc]
          simp [hsMid, middleIndex]
        · simp [hinc0 _ i h, hsMid, h]
      refine ⟨u ∘ middleIndex N hk, LinearMap.mem_ker.2 (funext fun w => ?_), e⟩
      show ((opBlock (N.tupleBdry k)).map (Rat.castHom ℂ) *ᵥ (u ∘ middleIndex N hk)) w = 0
      rcases lt_or_ge (k + 1) (m + 2) with hkm | hkm
      · rw [← hmul _ _ w hkm rfl, e, mem_cycles.1 (degreeScale_mem_cycles sMid hu)]
        rfl
      · omega
  · show realForm M (inc u) (inc u) = _
    simp only [realForm_apply, dotProduct, mulVec, Pi.star_apply]
    rw [hsumMid _ fun i hi => by rw [hinc0 _ i hi, star_zero, zero_mul]]
    simp only [hinc]
    refine congrArg Complex.re (Finset.sum_congr rfl fun v _ => congrArg _ ?_)
    rw [hsumMid _ fun i hi => by rw [hinc0 _ i hi, mul_zero]]
    simp only [hinc]
    rfl

end FarTopology.CG

end
