import Canon.Lemmas.NgDGA.Conjugation
import Canon.Lemmas.NgDGA.Swap
import Canon.Lemmas.NgDGA.Tame

/-!
# Tameness of the comparison maps of swaps and scalings

For a twist of a crossing the comparison map is a permutation of the generators followed by a
triangular map, hence tame; for a scaling it only rescales the generators.
-/

namespace NgDGA

open Matrix

variable {R : Type*} [CommRing R] {ι : Type*}

/-- All entries of a matrix lie below a rank. -/
def MatBelow {X l m : Type*} (rank : X → ℕ) (r : ℕ) (M : Matrix l m (FreeAlgebra R X)) : Prop :=
  ∀ i j, M i j ∈ below R rank r

section MatBelow

variable {X l m n : Type*} {rank : X → ℕ} {r : ℕ}

/-- Products of matrices below a rank lie below it. -/
theorem MatBelow.mul [Fintype m] {M : Matrix l m (FreeAlgebra R X)}
    {N : Matrix m n (FreeAlgebra R X)} (hM : MatBelow rank r M) (hN : MatBelow rank r N) :
    MatBelow rank r (M * N) := fun i j => by
  rw [Matrix.mul_apply]
  exact Subalgebra.sum_mem _ fun x _ => mul_mem (hM i x) (hN x j)

end MatBelow

/-- Elements of the cord algebra lie below every rank above those of all cords. -/
theorem incl_mem_below {rank : Gen ι → ℕ} {r : ℕ} (h : ∀ x, rank (Gen.a x) < r)
    (z : CordAlg R ι) : incl z ∈ below R rank r := by
  induction z using FreeAlgebra.induction with
  | grade0 c => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ c
  | grade1 x => rw [incl_ι]; exact ι_mem_below (h x)
  | mul a b ha hb => rw [map_mul]; exact mul_mem ha hb
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

variable [DecidableEq ι]

omit [DecidableEq ι] in
/-- Values of the homotopy lie below every rank above those of the cords and of the `b`. -/
theorem hom_mem_below {rank : Gen ι → ℕ} {r : ℕ} (h : ∀ x, rank (Gen.a x) < r)
    (h' : ∀ x, rank (Gen.b x) < r) (t : Twist R ι) (z : CordAlg R ι) :
    t.hom z ∈ below R rank r := by
  induction z using FreeAlgebra.induction with
  | grade0 c => simp [Twist.hom]
  | grade1 x => rw [Twist.hom_ι]; exact ι_mem_below (h' x)
  | mul a b ha hb =>
    rw [Twist.hom_mul]
    exact add_mem (mul_mem (incl_mem_below h _) hb) (mul_mem ha (incl_mem_below h _))
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

/-- The rank of an ordered pair for the swap of a strand with the strand `q`. -/
def pairRank (q : ι) (i j : ι) : ℕ :=
  (if i = q then 1 else 0) + if j = q then 1 else 0

/-- The ranking of the generators for the swap of `p` and `q`. -/
def swapRank (p q : ι) : Gen ι → ℕ
  | .a x => if (x.1.1 = p ∧ x.1.2 = q) ∨ (x.1.1 = q ∧ x.1.2 = p) then 0
      else pairRank q x.1.1 x.1.2
  | .b x => 3 + if (x.1.1 = p ∧ x.1.2 = q) ∨ (x.1.1 = q ∧ x.1.2 = p) then 0
      else pairRank q x.1.1 x.1.2
  | .c i j => 6 + pairRank q i j
  | .d i j => 6 + pairRank q i j
  | .e i j => 9 + pairRank q i j
  | .f i j => 9 + pairRank q i j

/-- The generators with the strands `p` and `q` exchanged. -/
def swapGen (p q : ι) : Gen ι → Gen ι
  | .a x => .a ⟨(Equiv.swap p q x.1.1, Equiv.swap p q x.1.2),
      (Equiv.swap p q).injective.ne x.2⟩
  | .b x => .b ⟨(Equiv.swap p q x.1.1, Equiv.swap p q x.1.2),
      (Equiv.swap p q).injective.ne x.2⟩
  | .c i j => .c (Equiv.swap p q i) (Equiv.swap p q j)
  | .d i j => .d (Equiv.swap p q i) (Equiv.swap p q j)
  | .e i j => .e (Equiv.swap p q i) (Equiv.swap p q j)
  | .f i j => .f (Equiv.swap p q i) (Equiv.swap p q j)

/-- Exchanging two strands twice changes nothing. -/
theorem swapGen_swapGen (p q : ι) (g : Gen ι) : swapGen p q (swapGen p q g) = g := by
  cases g <;> simp [swapGen]

/-- Exchanging two strands keeps degrees. -/
theorem deg_swapGen (p q : ι) (g : Gen ι) : (swapGen p q g).deg = g.deg := by
  cases g <;> rfl

variable [Fintype ι]

/-- An entry of a swap matrix times a matrix times a swap matrix, at the exchanged place, is the
entry itself up to terms of smaller rank. -/
theorem swap_sandwich_mem_below {p q : ι} (hpq : p ≠ q) {rank : Gen ι → ℕ} {base : ℕ}
    (g : ι → ι → Gen ι) (hg : ∀ i j, rank (g i j) = base + pairRank q i j)
    {y z : Alg R ι} (hy : y ∈ below R rank base) (hz : z ∈ below R rank base) (i j : ι) :
    (swapMat p q y * (Matrix.of fun i j => FreeAlgebra.ι R (g i j)) * swapMat p q z)
        (Equiv.swap p q i) (Equiv.swap p q j) - FreeAlgebra.ι R (g i j) ∈
      below R rank (base + pairRank q i j) := by
  have hb : below R rank base ≤ below R rank (base + pairRank q i j) :=
    below_mono (Nat.le_add_right _ _)
  have hs : ∀ k, Equiv.swap p q k = p ↔ k = q := fun k => by
    rw [← Equiv.eq_symm_apply, Equiv.symm_swap, Equiv.swap_apply_left]
  have hlow : ∀ k l, pairRank q k l < pairRank q i j →
      FreeAlgebra.ι R (g k l) ∈ below R rank (base + pairRank q i j) :=
    fun k l h => ι_mem_below (by rw [hg]; omega)
  simp only [mul_swapMat_apply, swapMat_mul_apply, Matrix.of_apply, Equiv.swap_apply_self,
    hs]
  by_cases hi : i = q <;> by_cases hj : j = q <;>
    simp only [hi, hj, if_true, if_false, sub_zero, sub_self, zero_mem]
  · subst hi hj
    rw [show ∀ a b c d : Alg R ι, a - b - (c - d) * z - a = -b - (c - d) * z by intros; abel]
    refine sub_mem (neg_mem (mul_mem (hb hy) (hlow _ _ ?_))) (mul_mem ?_ (hb hz))
    · simp [pairRank, hpq]
    · exact sub_mem (hlow _ _ (by simp [pairRank, hpq]))
        (mul_mem (hb hy) (hlow _ _ (by simp [pairRank, hpq])))
  · subst hi
    rw [sub_sub_cancel_left]
    exact neg_mem (mul_mem (hb hy) (hlow _ _ (by simp [pairRank, hj, hpq])))
  · subst hj
    rw [sub_sub_cancel_left]
    exact neg_mem (mul_mem (hlow _ _ (by simp [pairRank, hi, hpq])) (hb hz))

/-- The comparison map of a crossing is tame. -/
theorem comp_swapTwist_mem_tame (w : Weight R ι) (t : Twist R ι) {p q : ι}
    (hpq : p ≠ q) : t.comp w (swapTwist R hpq) ∈ tame R Gen.deg := by
  let P : Alg R ι →ₐ[R] Alg R ι :=
    FreeAlgebra.lift R fun g => FreeAlgebra.ι R (swapGen p q g)
  have hP : P ∈ tame R Gen.deg := IsPermMap.mem_tame
    ⟨⟨swapGen p q, swapGen p q, swapGen_swapGen p q, swapGen_swapGen p q⟩, deg_swapGen p q,
      fun g => by simp [P]⟩
  let F := t.comp w (swapTwist R hpq)
  have hFP : F = (F * P) * P := by
    ext g
    simp [P, swapGen_swapGen]
  change F ∈ _
  rw [hFP]
  refine mul_mem ?_ hP
  refine mem_tame_of_triangular (swapRank p q) (fun g => ?_) fun g => ?_
  · rw [← deg_swapGen p q g]
    simpa [P] using t.comp_mem_homog (w := w) (u := swapTwist R hpq) (swapGen p q g)
  have ha : ∀ x : OffDiag ι, swapRank p q (Gen.a x) < 3 := fun x => by
    have := x.2
    simp only [swapRank, pairRank]
    split_ifs <;> simp_all
  have hb : ∀ x : OffDiag ι, swapRank p q (Gen.b x) < 6 := fun x => by
    have := x.2
    simp only [swapRank, pairRank]
    split_ifs <;> simp_all
  have hi : ∀ (r : ℕ), 3 ≤ r → ∀ z : CordAlg R ι, incl z ∈ below R (swapRank p q) r :=
    fun r hr => incl_mem_below fun x => lt_of_lt_of_le (ha x) hr
  have hh : ∀ (r : ℕ), 6 ≤ r → ∀ z : CordAlg R ι, t.hom z ∈ below R (swapRank p q) r :=
    fun r hr => hom_mem_below (fun x => lt_of_lt_of_le (ha x) (by omega))
      (fun x => lt_of_lt_of_le (hb x) hr) t
  have hs : ∀ k, Equiv.swap p q k = p ↔ k = q := fun k => by
    rw [← Equiv.eq_symm_apply, Equiv.symm_swap, Equiv.swap_apply_left]
  have hs' : ∀ k, Equiv.swap p q k = q ↔ k = p := fun k => by
    rw [← Equiv.eq_symm_apply, Equiv.symm_swap, Equiv.swap_apply_right]
  have hR : ∀ z : CordAlg R ι, (swapMat p q z).map incl = swapMat p q (incl z) :=
    fun z => swapMat_map incl p q z
  have hφ : ∀ z : CordAlg R ι, (swapMat p q z).map t.φ = swapMat p q (t.φ z) :=
    fun z => swapMat_map t.φ p q z
  cases g with
  | a x =>
    simp only [AlgHom.mul_apply, F, P, FreeAlgebra.lift_ι_apply, swapGen, Twist.comp, swapTwist,
      swapVal, hs, hs']
    by_cases h : (x.1.1 = p ∧ x.1.2 = q) ∨ (x.1.1 = q ∧ x.1.2 = p)
    · refine ⟨-1, ?_⟩
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> obtain ⟨⟨i, j⟩, hij⟩ := x <;>
        simp only at h1 h2 <;> subst h1 h2 <;> simp [hpq, hpq.symm]
    · refine ⟨1, ?_⟩
      obtain ⟨⟨i, j⟩, hij⟩ := x
      simp only at h
      have h2 : ¬((i = q ∧ j = p) ∨ (i = p ∧ j = q)) := by tauto
      simp only [h2, ↓reduceIte, Equiv.swap_apply_self, Units.val_one, one_smul, map_sub,
        incl_ι, sub_sub_cancel_left, apply_dite incl, map_mul, map_zero, swapRank, h]
      refine neg_mem ?_
      by_cases hiq : i = q
      · have hjp : j ≠ p := fun e => h (Or.inr ⟨hiq, e⟩)
        have hjq : j ≠ q := fun e => hij (hiq.trans e.symm)
        simp only [hiq, dif_pos]
        refine mul_mem (ι_mem_below ?_) (ι_mem_below ?_) <;>
          simp [swapRank, pairRank, hpq, hjq, Equiv.swap_apply_of_ne_of_ne hjp hjq]
      · by_cases hjq : j = q
        · have hip : i ≠ p := fun e => h (Or.inl ⟨e, hjq⟩)
          simp only [hiq, hjq, dif_pos, dif_neg, not_false_iff]
          refine mul_mem (ι_mem_below ?_) (ι_mem_below ?_) <;>
            simp [swapRank, pairRank, hpq, hiq, Equiv.swap_apply_of_ne_of_ne hip hiq]
        · simp [hiq, hjq]
  | b x =>
    simp only [AlgHom.mul_apply, F, P, FreeAlgebra.lift_ι_apply, swapGen, Twist.comp, swapTwist,
      swapVal, hs, hs']
    by_cases h : (x.1.1 = p ∧ x.1.2 = q) ∨ (x.1.1 = q ∧ x.1.2 = p)
    · refine ⟨-1, ?_⟩
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> obtain ⟨⟨i, j⟩, hij⟩ := x <;>
        simp only at h1 h2 <;> subst h1 h2 <;> simp [hpq, hpq.symm]
    · refine ⟨1, ?_⟩
      obtain ⟨⟨i, j⟩, hij⟩ := x
      simp only at h
      have h2 : ¬((i = q ∧ j = p) ∨ (i = p ∧ j = q)) := by tauto
      simp only [h2, ↓reduceIte, Equiv.swap_apply_self, Units.val_one, one_smul, map_sub,
        Twist.hom_ι, sub_sub_cancel_left, apply_dite t.hom, Twist.hom_mul, map_zero, swapRank, h]
      refine neg_mem ?_
      by_cases hiq : i = q
      · have hjp : j ≠ p := fun e => h (Or.inr ⟨hiq, e⟩)
        have hjq : j ≠ q := fun e => hij (hiq.trans e.symm)
        simp only [hiq, dif_pos, incl_ι]
        refine add_mem (mul_mem (hi _ (by omega) _) (ι_mem_below ?_))
          (mul_mem (ι_mem_below ?_) (ι_mem_below ?_)) <;>
          simp [swapRank, pairRank, hpq, hjq, Equiv.swap_apply_of_ne_of_ne hjp hjq]
      · by_cases hjq : j = q
        · have hip : i ≠ p := fun e => h (Or.inl ⟨e, hjq⟩)
          simp only [hiq, hjq, dif_pos, dif_neg, not_false_iff, incl_ι]
          refine add_mem (mul_mem (hi _ (by omega) _) (ι_mem_below ?_))
            (mul_mem (ι_mem_below ?_) (ι_mem_below ?_)) <;>
            simp [swapRank, pairRank, hpq, hiq, Equiv.swap_apply_of_ne_of_ne hip hiq]
        · simp [hiq, hjq]
  | c i j =>
    refine ⟨1, ?_⟩
    simp only [AlgHom.mul_apply, F, P, FreeAlgebra.lift_ι_apply, swapGen, Twist.comp,
      Units.val_one, one_smul, Twist.compC, swapTwist, hR, hφ, Matrix.add_apply, swapRank]
    rw [add_sub_assoc]
    refine add_mem ((MatBelow.mul (MatBelow.mul ?_ ?_) ?_) _ _)
      (swap_sandwich_mem_below hpq (fun i j => Gen.c i j) (fun _ _ => rfl) (hi 6 (by omega) _)
        (hi 6 (by omega) _) i j)
    · exact fun k l => hh _ (by omega) _
    · exact fun k l => hi _ (by omega) _
    · rw [← hR]; exact fun k l => hi _ (by omega) _
  | d i j =>
    refine ⟨1, ?_⟩
    simp only [AlgHom.mul_apply, F, P, FreeAlgebra.lift_ι_apply, swapGen, Twist.comp,
      Units.val_one, one_smul, Twist.compD, swapTwist, hR, hφ, Matrix.add_apply, swapRank]
    rw [add_sub_assoc]
    refine add_mem ((MatBelow.mul (MatBelow.mul ?_ ?_) ?_) _ _)
      (swap_sandwich_mem_below hpq (fun i j => Gen.d i j) (fun _ _ => rfl) (hi 6 (by omega) _)
        (hi 6 (by omega) _) i j)
    · rw [← hR]; exact fun k l => hi _ (by omega) _
    · exact fun k l => hi _ (by omega) _
    · exact fun k l => hh _ (by omega) _
  | e i j =>
    refine ⟨1, ?_⟩
    simp only [AlgHom.mul_apply, F, P, FreeAlgebra.lift_ι_apply, swapGen, Twist.comp,
      Units.val_one, one_smul, Twist.compE, swapTwist, hR, hφ, Matrix.sub_apply, swapRank]
    rw [sub_right_comm]
    refine sub_mem (swap_sandwich_mem_below hpq (fun i j => Gen.e i j) (fun _ _ => rfl)
      (hi 9 (by omega) _) (hi 9 (by omega) _) i j)
      ((MatBelow.mul (MatBelow.mul (MatBelow.mul ?_ ?_) ?_) ?_) _ _)
    · rw [← hR]; exact fun k l => hi _ (by omega) _
    · exact fun k l => hi _ (by omega) _
    · refine fun k l => ι_mem_below ?_
      simp only [swapRank, pairRank]
      split_ifs <;> omega
    · exact fun k l => hh _ (by omega) _
  | f i j =>
    refine ⟨1, ?_⟩
    simp only [AlgHom.mul_apply, F, P, FreeAlgebra.lift_ι_apply, swapGen, Twist.comp,
      Units.val_one, one_smul, Twist.compF, swapTwist, hR, hφ, Matrix.sub_apply, swapRank]
    have hB : MatBelow (swapRank p q) (9 + pairRank q i j) w.gB := fun k l => by
      by_cases h : k = l
      · simp [Weight.gB, weighted, h]
      · simp only [Weight.gB, weighted, h, ↓reduceDIte]
        exact Subalgebra.smul_mem _ (ι_mem_below (lt_of_lt_of_le (hb _) (by omega))) _
    have hD : MatBelow (R := R) (swapRank p q) (9 + pairRank q i j) gD := fun k l => by
      refine ι_mem_below ?_
      simp only [swapRank, pairRank]
      split_ifs <;> omega
    have hi' : ∀ M : Matrix ι ι (CordAlg R ι),
        MatBelow (swapRank p q) (9 + pairRank q i j) (M.map incl) :=
      fun M k l => hi _ (by omega) _
    have hh' : ∀ M : Matrix ι ι (CordAlg R ι),
        MatBelow (swapRank p q) (9 + pairRank q i j) (M.map t.hom) :=
      fun M k l => hh _ (by omega) _
    rw [show ∀ a b c d e : Alg R ι, a - b - c - d - e = (a - e) - b - c - d by intros; abel]
    refine sub_mem (sub_mem (sub_mem (swap_sandwich_mem_below hpq (fun i j => Gen.f i j)
      (fun _ _ => rfl) (hi 9 (by omega) _) (hi 9 (by omega) _) i j) ?_) ?_) ?_
    · rw [← hR]; exact ((hi' _).mul hB).mul (hh' _) _ _
    · rw [← hR]; exact ((hh' _).mul hD).mul (hi' _) _ _
    · exact ((hh' _).mul fun k l => hi _ (by omega) _).mul (hh' _) _ _

/-- The comparison map of a scaling is tame. -/
theorem comp_scaleTwist_mem_tame (w : Weight R ι) (t : Twist R ι) (v : ι → Rˣ) :
    t.comp w (scaleTwist v) ∈ tame R Gen.deg := by
  have h0 : ∀ r : R, t.hom (algebraMap R _ r) = 0 := fun r => by
    simp [Algebra.algebraMap_eq_smul_one]
  have hs : ∀ (a b : R) (x : Alg R ι),
      algebraMap R _ a * x * algebraMap R _ b = (a * b) • x := fun a b x => by
    simp [Algebra.algebraMap_eq_smul_one, smul_smul, mul_comm]
  refine mem_tame_of_triangular (fun _ => 0) (fun g => t.comp_mem_homog g) fun g => ?_
  cases g with
  | a x => exact ⟨v x.1.1 * (v x.1.2)⁻¹, by simp [Twist.comp, scaleTwist]⟩
  | b x => exact ⟨v x.1.1 * (v x.1.2)⁻¹, by simp [Twist.comp, scaleTwist]⟩
  | c i j => exact ⟨v i * (v j)⁻¹, by simp [Twist.comp, Twist.compC, scaleTwist, h0, gC, hs]⟩
  | d i j => exact ⟨v i * (v j)⁻¹, by simp [Twist.comp, Twist.compD, scaleTwist, h0, gD, hs]⟩
  | e i j => exact ⟨v i * (v j)⁻¹, by simp [Twist.comp, Twist.compE, scaleTwist, h0, gE, hs]⟩
  | f i j => exact ⟨v i * (v j)⁻¹, by simp [Twist.comp, Twist.compF, scaleTwist, h0, gF, hs]⟩

end NgDGA
