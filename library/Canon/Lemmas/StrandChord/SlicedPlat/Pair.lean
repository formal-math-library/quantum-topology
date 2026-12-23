/-
A pair of neighbouring strands slides to the left in the braid representation of an associator.
-/
import Canon.Lemmas.StrandChord.SlicedPlat.Slide
import Canon.Lemmas.StrandChord.SlicedPlat.Rules
import Canon.Lemmas.StrandChord.AssociatorPull

/-!
# Sliding a pair to the left

Let `gens` be the braid representation of an associator `Φ` on `N` strands and `Φ_i` the associator
cabled along the strands below `i` and the strands `i`, `i + 1`.  The braid `slideBraid N i k`
carries the pair of strands at the places `i + k`, `i + k + 1` on top to the places `i`, `i + 1`
below, and its image satisfies

`Φ_(i+k) * gens (slideBraid N i k) = C * s * Φ_i`,

where `s` is its permutation and `C`, the element `slideFactor`, is cabled so that the strands
`i + k` and `i + k + 1` lie over one strand; it becomes `1` when they are deleted.
-/

namespace StrandChord

open CompletedChordAlgebra SemidirectProduct Braid BraidGroup

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- Skew symmetry of an associator as an equation between units. -/
theorem IsAssociator.pullU_reverse_unit (h : IsAssociator R Φ) :
    pullU R ![some 2, some 1, some 0] h.unit = h.unit⁻¹ := by
  apply Units.ext
  show pull R ![some 2, some 1, some 0] Φ =
    pull R (fun a => some ((Equiv.swap (0 : Fin 3) 2).symm a)) Φ
  exact congrArg (fun f => pull R f Φ) (by decide)

namespace SlicedPlat

variable (h : IsAssociator R Φ) (N : ℕ)

/-- The associator cabled along the strands below `i` and the strands `i` and `i + 1`. -/
noncomputable def assoc (i : ℕ) : (CompletedChordAlgebra R (Fin N))ˣ :=
  pullU R (BraidRep.cab N i) h.unit

/-- The element `R` on the strands `i` and `i + 1`. -/
noncomputable def rPair (i : ℕ) : (CompletedChordAlgebra R (Fin N))ˣ :=
  pullU R (BraidRep.pair N i) (rMatrix R (0 : Fin 2) 1)

/-- The generator `σ i` of the braid group on `N` strands, and `1` when there is none. -/
noncomputable def letterBraid (i : ℕ) : BraidGroup N :=
  if hi : i < N - 1 then σ ⟨i, hi⟩ else 1

/-- The transposition of the places `i` and `i + 1`, and `1` when there is none. -/
noncomputable def sw (i : ℕ) : Equiv.Perm (Fin N) :=
  if hi : i < N - 1 then adjSwap N ⟨i, hi⟩ else 1

/-- The braid that carries the pair at the places `i + k`, `i + k + 1` on top to the places
`i`, `i + 1` below. -/
noncomputable def slideBraid (i : ℕ) : ℕ → BraidGroup N
  | 0 => 1
  | k + 1 => slideBraid (i + 1) k * letterBraid N i * letterBraid N (i + 1)

/-- The permutation of `slideBraid`. -/
noncomputable def slidePerm (i : ℕ) : ℕ → Equiv.Perm (Fin N)
  | 0 => 1
  | k + 1 => slidePerm (i + 1) k * (sw N i * sw N (i + 1))

/-- The factor that remains above when a pair slides. -/
noncomputable def slideFactor (i : ℕ) : ℕ → (CompletedChordAlgebra R (Fin N))ˣ
  | 0 => 1
  | k + 1 => slideFactor (i + 1) k * permAut R (Fin N) (slidePerm N (i + 1) k)
      (BraidRep.slideCore N i h.unit (rMatrix R (0 : Fin 2) 1))

variable {N}

/-- The value of the transposition of the places `i` and `i + 1`. -/
theorem sw_apply {i : ℕ} (hi : i + 1 < N) (c : Fin N) :
    (sw N i c).val = if c.val = i then i + 1 else if c.val = i + 1 then i else c.val := by
  unfold sw
  rw [dif_pos (show i < N - 1 by omega)]
  have := BraidRep.adjSwap_symm_apply N ⟨i, by omega⟩ c
  unfold adjSwap at this ⊢
  rwa [Equiv.symm_swap] at this

/-- The transposition of two neighbours is its own inverse. -/
theorem sw_symm (i : ℕ) : (sw N i).symm = sw N i := by
  unfold sw
  split_ifs with hi
  · unfold adjSwap
    exact Equiv.symm_swap _ _
  · rfl

/-- The transposition of the places `i` and `i + 1` fixes the other places. -/
theorem sw_fix (i : ℕ) {c : Fin N} (h1 : c.val ≠ i) (h2 : c.val ≠ i + 1) : sw N i c = c := by
  by_cases hi : i + 1 < N
  · exact Fin.ext (by rw [sw_apply hi, if_neg h1, if_neg h2])
  · unfold sw
    rw [dif_neg (by omega)]
    rfl

/-- The permutation of a slide fixes the places below and above the slide. -/
theorem slidePerm_fix (i k : ℕ) {c : Fin N} (hc : c.val < i ∨ i + k + 2 ≤ c.val) :
    slidePerm N i k c = c := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    show slidePerm N (i + 1) k (sw N i (sw N (i + 1) c)) = c
    rw [sw_fix (i + 1) (by omega) (by omega), sw_fix i (by omega) (by omega),
      ih (i + 1) (by omega)]

/-- The pair at the places `i`, `i + 1` below comes from the places `i + k`, `i + k + 1`. -/
theorem slidePerm_apply (i k : ℕ) (hk : i + k + 1 < N) {c : Fin N} :
    (c.val = i → (slidePerm N i k c).val = i + k) ∧
      (c.val = i + 1 → (slidePerm N i k c).val = i + k + 1) := by
  induction k generalizing i c with
  | zero => exact ⟨fun hc => hc, fun hc => hc⟩
  | succ k ih =>
    constructor <;> intro hc
    · show (slidePerm N (i + 1) k (sw N i (sw N (i + 1) c))).val = _
      rw [sw_fix (i + 1) (by omega) (by omega),
        (ih (i + 1) (by omega)).1 (by rw [sw_apply (by omega), if_pos hc])]
      omega
    · show (slidePerm N (i + 1) k (sw N i (sw N (i + 1) c))).val = _
      have h1 : (sw N (i + 1) c).val = i + 2 := by rw [sw_apply (by omega), if_pos hc]
      rw [(ih (i + 1) (by omega)).2
        (by rw [sw_apply (by omega), if_neg (by omega), if_neg (by omega), h1])]
      omega

/-- The image of a letter in the braid representation. -/
theorem braidRep_letterBraid {i : ℕ} (hi : i + 1 < N) :
    braidRep h N (letterBraid N i) =
      BraidRep.gen h.unit (rMatrix R (0 : Fin 2) 1) N ⟨i, by omega⟩ := by
  unfold letterBraid
  rw [dif_pos (show i < N - 1 by omega)]
  exact braidRepOfPair_σ _ N _

/-- The image of a letter: a crossing in the brackets of its pair, between two associators. -/
theorem braidRep_letterBraid' {i : ℕ} (hi : i + 1 < N) :
    braidRep h N (letterBraid N i) =
      inl (assoc h N i)⁻¹ * (inl (rPair N i) * inr (sw N i)) * inl (assoc h N i) := by
  rw [braidRep_letterBraid h hi, map_inv]
  unfold BraidRep.gen sw
  rw [dif_pos (show i < N - 1 by omega)]
  rfl

/-- **A pair slides to the left.** -/
theorem inl_assoc_mul_slideBraid (i k : ℕ) (hk : i + k + 1 < N) :
    inl (assoc h N (i + k)) * braidRep h N (slideBraid N i k) =
      inl (slideFactor h N i k) * inr (slidePerm N i k) * inl (assoc h N i) := by
  induction k generalizing i with
  | zero => simp [slideBraid, slidePerm, slideFactor]
  | succ k ih =>
    have h2 := BraidRep.inl_mul_gen_mul_gen N h.isBraidingPair h.pullU_reverse_unit
      (⟨i, by omega⟩ : Fin (N - 1)) ⟨i + 1, by omega⟩ rfl
    have e : sw N i * sw N (i + 1) =
        adjSwap N (⟨i, by omega⟩ : Fin (N - 1)) * adjSwap N ⟨i + 1, by omega⟩ := by
      unfold sw
      rw [dif_pos (show i < N - 1 by omega), dif_pos (show i + 1 < N - 1 by omega)]
    calc inl (assoc h N (i + (k + 1))) * braidRep h N (slideBraid N i (k + 1))
        = inl (assoc h N (i + 1 + k)) * braidRep h N (slideBraid N (i + 1) k) *
            (braidRep h N (letterBraid N i) * braidRep h N (letterBraid N (i + 1))) := by
          rw [show i + (k + 1) = i + 1 + k by omega]
          simp only [slideBraid, map_mul, mul_assoc]
      _ = inl (slideFactor h N (i + 1) k) * inr (slidePerm N (i + 1) k) *
            (inl (assoc h N (i + 1)) * braidRep h N (letterBraid N i) *
              braidRep h N (letterBraid N (i + 1))) := by
          rw [ih (i + 1) (by omega)]
          simp only [mul_assoc]
      _ = inl (slideFactor h N (i + 1) k) * inr (slidePerm N (i + 1) k) *
            (inl (BraidRep.slideCore N i h.unit (rMatrix R (0 : Fin 2) 1)) *
              inr (sw N i * sw N (i + 1)) * inl (assoc h N i)) := by
          rw [braidRep_letterBraid h (show i + 1 < N by omega),
            braidRep_letterBraid h (show i + 1 + 1 < N by omega), e]
          exact congrArg (_ * ·) h2
      _ = inl (slideFactor h N (i + 1) k) *
            (inr (slidePerm N (i + 1) k) *
              inl (BraidRep.slideCore N i h.unit (rMatrix R (0 : Fin 2) 1))) *
            inr (sw N i * sw N (i + 1)) * inl (assoc h N i) := by simp only [mul_assoc]
      _ = _ := by
          rw [inr_mul_inl]
          show _ = inl (slideFactor h N (i + 1) k * permAut R (Fin N) (slidePerm N (i + 1) k) _) *
            inr (slidePerm N (i + 1) k * (sw N i * sw N (i + 1))) * _
          simp only [map_mul, mul_assoc]

/-- The three maps of strands of `slideCore` see the pair as one strand and leave the strands
above it empty; without the pair one of their strands has no copy. -/
theorem slideCore_maps (i : ℕ) (a b : Fin N) (ha : a.val = i + 1) (hb : b.val = i + 2) :
    (BraidRep.slideTop N i a = BraidRep.slideTop N i b ∧
      BraidRep.slideMid N i a = BraidRep.slideMid N i b ∧
      BraidRep.slideBot N i a = BraidRep.slideBot N i b) ∧
    (∀ c : Fin N, i + 3 ≤ c.val → BraidRep.slideTop N i c = none ∧
      BraidRep.slideMid N i c = none ∧ BraidRep.slideBot N i c = none) ∧
    ∀ c : Fin N, dropPair a b (BraidRep.slideTop N i) c ≠ some 2 ∧
      dropPair a b (BraidRep.slideMid N i) c ≠ some 1 ∧
      dropPair a b (BraidRep.slideBot N i) c ≠ some 1 := by
  refine ⟨?_, fun c hc => ?_, fun c => ?_⟩
  · unfold BraidRep.slideTop BraidRep.slideMid BraidRep.slideBot BraidRep.place
    rw [ha, hb]
    split_ifs <;> first | omega | simp
  · unfold BraidRep.slideTop BraidRep.slideMid BraidRep.slideBot BraidRep.place
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact ⟨rfl, rfl, rfl⟩
  · unfold dropPair BraidRep.slideTop BraidRep.slideMid BraidRep.slideBot BraidRep.place
    simp only [Fin.ext_iff, ha, hb]
    split_ifs <;> first | omega | simp

/-- The factor of a slide is cabled along a map for which the pair is one strand; without the pair
it is `1`, and it has no end points above the pair. -/
theorem slideFactor_pair (i k : ℕ) (a b : Fin N) (ha : a.val = i + k) (hb : b.val = i + k + 1) :
    (∃ y, pullU R (fun c => some (if c = b then a else c)) y = slideFactor h N i k) ∧
      pullU R (dropPair a b some) (slideFactor h N i k) = 1 := by
  induction k generalizing i with
  | zero => exact ⟨⟨1, map_one _⟩, map_one _⟩
  | succ k ih =>
    obtain ⟨⟨y, hy⟩, h1⟩ := ih (i + 1) (by omega) (by omega)
    have hN : i + 1 + k + 1 < N := by have := b.isLt; omega
    set π := slidePerm N (i + 1) k
    set a' : Fin N := ⟨i + 1, by omega⟩
    set b' : Fin N := ⟨i + 2, by omega⟩
    have pa : π a' = a := Fin.ext (by rw [(slidePerm_apply (i + 1) k hN).1 rfl, ha]; omega)
    have pb : π b' = b := Fin.ext (by
      rw [(slidePerm_apply (i + 1) k hN).2 (show (i + 2) = i + 1 + 1 from rfl), hb]; omega)
    obtain ⟨⟨hT, hM, hB⟩, -, hd⟩ := slideCore_maps i a' b' rfl rfl
    have merge : ∀ {ι : Type} [DecidableEq ι] (f : Fin N → Option ι), f a' = f b' →
        ∀ z : (CompletedChordAlgebra R ι)ˣ,
          pullU R (fun c => some (if c = b then a else c))
              (pullU R (fun c => f (π.symm c)) z) = pullU R (fun c => f (π.symm c)) z ∧
          pullU R (dropPair a b some) (pullU R (fun c => f (π.symm c)) z) =
            pullU R (fun c => dropPair a' b' f (π.symm c)) z := by
      intro ι _ f hf z
      refine ⟨pullU_pullU_eq R _ _ _ (fun c => ?_) z, pullU_pullU_eq R _ _ _ (fun c => ?_) z⟩
      · show f (π.symm (if c = b then a else c)) = f (π.symm c)
        split_ifs with hc
        · rw [hc, ← pa, ← pb, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hf]
        · rfl
      · unfold dropPair
        by_cases hc : c = a ∨ c = b
        · rw [if_pos hc, if_pos]
          · rfl
          · rcases hc with rfl | rfl
            · exact Or.inl (by rw [← pa, Equiv.symm_apply_apply])
            · exact Or.inr (by rw [← pb, Equiv.symm_apply_apply])
        · rw [if_neg hc, if_neg]
          · rfl
          · rintro (e | e)
            · exact hc (Or.inl (by rw [← pa, ← e, Equiv.apply_symm_apply]))
            · exact hc (Or.inr (by rw [← pb, ← e, Equiv.apply_symm_apply]))
    have e : permAut R (Fin N) π (BraidRep.slideCore N i h.unit (rMatrix R (0 : Fin 2) 1)) =
        (pullU R (fun c => BraidRep.slideTop N i (π.symm c)) h.unit)⁻¹ *
          pullU R (fun c => BraidRep.slideMid N i (π.symm c)) (rMatrix R (0 : Fin 2) 1) *
          pullU R (fun c => BraidRep.slideBot N i (π.symm c)) h.unit := by
      unfold BraidRep.slideCore
      rw [map_mul, map_mul, map_inv, permAut_pullU R, permAut_pullU R, permAut_pullU R]
    have core1 : pullU R (dropPair a b some)
        (permAut R (Fin N) π (BraidRep.slideCore N i h.unit (rMatrix R (0 : Fin 2) 1))) = 1 := by
      rw [e, map_mul, map_mul, map_inv, (merge _ hT _).2, (merge _ hM _).2, (merge _ hB _).2,
        pullU_rMatrix_eq_one _ 1 (fun c => (hd _).2.1)]
      have u1 : ∀ (f : Fin N → Option (Fin 3)) (j : Fin 3), (∀ c, f c ≠ some j) →
          pullU R f h.unit = 1 := fun f j hj => Units.ext (h.pull_eq_one f j hj)
      rw [u1 _ 2 (fun c => (hd _).1), u1 _ 1 (fun c => (hd _).2.2)]
      simp
    refine ⟨?_, ?_⟩
    · refine ⟨y * (permAut R (Fin N) π (BraidRep.slideCore N i h.unit (rMatrix R (0 : Fin 2) 1))), ?_⟩
      show _ = slideFactor h N (i + 1) k * _
      rw [map_mul, hy, e, map_mul, map_mul, map_inv, (merge _ hT _).1, (merge _ hM _).1,
        (merge _ hB _).1]
    · show pullU R _ (slideFactor h N (i + 1) k * _) = 1
      rw [map_mul, h1, core1, one_mul]

/-- The factor of a slide has no end points above the pair. -/
theorem inl_slideFactor_mem_low (i k : ℕ) :
    (inl (slideFactor h N i k) : Strands R N) ∈ low R (i + k + 2) := by
  induction k generalizing i with
  | zero =>
    show (inl 1 : Strands R N) ∈ _
    rw [map_one]
    exact Subgroup.one_mem _
  | succ k ih =>
    show (inl (slideFactor h N (i + 1) k *
      permAut R (Fin N) (slidePerm N (i + 1) k) _) : Strands R N) ∈ _
    rw [map_mul, SemidirectProduct.inl_aut]
    have hle : i + 1 + k + 2 ≤ i + (k + 1) + 2 := by omega
    refine Subgroup.mul_mem _ (low_mono hle (ih (i + 1))) ?_
    have hP : (inr (slidePerm N (i + 1) k) : Strands R N) ∈ low R (i + (k + 1) + 2) :=
      inr_mem_low fun c hc => slidePerm_fix (i + 1) k (Or.inr (by omega))
    refine Subgroup.mul_mem _ (Subgroup.mul_mem _ hP ?_) ?_
    · unfold BraidRep.slideCore
      rw [map_mul, map_mul, map_inv]
      have hz : ∀ c : Fin N, i + (k + 1) + 2 ≤ c.val → BraidRep.slideTop N i c = none ∧
          BraidRep.slideMid N i c = none ∧ BraidRep.slideBot N i c = none := by
        intro c hc
        unfold BraidRep.slideTop BraidRep.slideMid BraidRep.slideBot BraidRep.place
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        exact ⟨rfl, rfl, rfl⟩
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _
        (Subgroup.inv_mem _ (inl_pullU_mem_low _ (fun c hc => (hz c hc).1) _))
        (inl_pullU_mem_low _ (fun c hc => (hz c hc).2.1) _))
        (inl_pullU_mem_low _ (fun c hc => (hz c hc).2.2) _)
    · rw [map_inv]
      exact Subgroup.inv_mem _ hP

end SlicedPlat

end StrandChord
