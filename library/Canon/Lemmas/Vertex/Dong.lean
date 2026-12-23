import Canon.Lemmas.Vertex.LocalFields

/-!
# Dong's lemma

A field which is local with two mutually local fields is local with their products.
-/

noncomputable section

namespace VertexOperator.Local

variable {W : Type*} [AddCommGroup W]

variable (W) in
/-- Multiplication by `x - z` on functions of the exponents of `x`, `y` and `z`. -/
def mulFst : Module.End ℤ (ℤ → ℤ → ℤ → W) where
  toFun H p q n := H (p + 1) q n - H p q (n + 1)
  map_add' H K := by
    funext p q n
    simp only [Pi.add_apply]
    abel
  map_smul' c H := by
    funext p q n
    simp only [Pi.smul_apply, RingHom.id_apply, smul_sub]

variable (W) in
/-- Multiplication by `y - z` on functions of the exponents of `x`, `y` and `z`. -/
def mulSnd : Module.End ℤ (ℤ → ℤ → ℤ → W) where
  toFun H p q n := H p (q + 1) n - H p q (n + 1)
  map_add' H K := by
    funext p q n
    simp only [Pi.add_apply]
    abel
  map_smul' c H := by
    funext p q n
    simp only [Pi.smul_apply, RingHom.id_apply, smul_sub]

theorem mulFst_apply (H : ℤ → ℤ → ℤ → W) (p q n : ℤ) :
    mulFst W H p q n = H (p + 1) q n - H p q (n + 1) := rfl

theorem mulSnd_apply (H : ℤ → ℤ → ℤ → W) (p q n : ℤ) :
    mulSnd W H p q n = H p (q + 1) n - H p q (n + 1) := rfl

theorem commute_mulFst_mulSnd : Commute (mulFst W) (mulSnd W) := by
  refine LinearMap.ext fun H => ?_
  funext p q n
  simp only [Module.End.mul_apply, mulFst_apply, mulSnd_apply]
  abel

/-- The expansion of a function of three exponents in the first two. -/
def expansionFst (r : ℤ) (H : ℤ → ℤ → ℤ → W) (l m n : ℤ) : W :=
  expansion (fun p q => H p q n) r l m

theorem expansion_shift_fst (F : ℤ → ℤ → W) (r m n : ℤ) :
    expansion (fun p q => F (p + 1) q) r m n = expansion F r (m + 1) n :=
  finsum_congr fun j => by
    dsimp only
    rw [show m + r - (j : ℤ) + 1 = m + 1 + r - j by ring]

theorem expansion_shift_snd (F : ℤ → ℤ → W) (r m n : ℤ) :
    expansion (fun p q => F p (q + 1)) r m n = expansion F r m (n + 1) :=
  finsum_congr fun j => by
    dsimp only
    rw [show n + (j : ℤ) + 1 = n + 1 + j by ring]

/-- Every value of the third exponent gives a bounded double sequence. -/
def IsBoundedFst (H : ℤ → ℤ → ℤ → W) : Prop := ∀ n, IsBounded fun p q => H p q n

theorem IsBoundedFst.mulFst {H : ℤ → ℤ → ℤ → W} (h : IsBoundedFst H) :
    IsBoundedFst (mulFst W H) := fun n => by
  obtain ⟨N, hN⟩ := h n
  obtain ⟨N', hN'⟩ := h (n + 1)
  exact ⟨max N N', fun p q hq => by
    simp only [mulFst_apply, hN (p + 1) q (le_of_max_le_left hq), hN' p q (le_of_max_le_right hq),
      sub_zero]⟩

theorem IsBoundedFst.mulSnd {H : ℤ → ℤ → ℤ → W} (h : IsBoundedFst H) :
    IsBoundedFst (mulSnd W H) := fun n => by
  obtain ⟨N, hN⟩ := h n
  obtain ⟨N', hN'⟩ := h (n + 1)
  exact ⟨max N N', fun p q hq => by
    have h1 := le_of_max_le_left hq
    simp only [mulSnd_apply, hN p (q + 1) (by omega), hN' p q (le_of_max_le_right hq),
      sub_zero]⟩

theorem mulFst_expansionFst {H : ℤ → ℤ → ℤ → W} (h : IsBoundedFst H) (r : ℤ) :
    mulFst W (expansionFst r H) = expansionFst r (mulFst W H) := by
  funext l m n
  have hb : IsBounded fun p q => H (p + 1) q n := by
    obtain ⟨N, hN⟩ := h n
    exact ⟨N, fun p q hq => hN _ _ hq⟩
  have h1 := expansion_sub hb (h (n + 1)) r l m
  rw [expansion_shift_fst (fun p q => H p q n)] at h1
  exact h1.symm

theorem mulSnd_expansionFst {H : ℤ → ℤ → ℤ → W} (h : IsBoundedFst H) (r : ℤ) :
    mulSnd W (expansionFst r H) = expansionFst r (mulSnd W H) := by
  funext l m n
  have hb : IsBounded fun p q => H p (q + 1) n := by
    obtain ⟨N, hN⟩ := h n
    exact ⟨N, fun p q hq => hN _ _ (by omega)⟩
  have h1 := expansion_sub hb (h (n + 1)) r l m
  rw [expansion_shift_snd (fun p q => H p q n)] at h1
  exact h1.symm

/-- What kills a function of three exponents kills its expansion. -/
theorem pow_expansionFst_eq_zero {H : ℤ → ℤ → ℤ → W} (h : IsBoundedFst H) (r : ℤ) (a b : ℕ)
    (hab : (mulFst W ^ a * mulSnd W ^ b) H = 0) :
    (mulFst W ^ a * mulSnd W ^ b) (expansionFst r H) = 0 := by
  have key : ∀ a b : ℕ, IsBoundedFst ((mulFst W ^ a * mulSnd W ^ b) H) ∧
      (mulFst W ^ a * mulSnd W ^ b) (expansionFst r H) =
        expansionFst r ((mulFst W ^ a * mulSnd W ^ b) H) := fun a b => by
    induction a with
    | zero =>
      induction b with
      | zero => exact ⟨h, rfl⟩
      | succ b ih =>
        rw [pow_zero, one_mul] at ih ⊢
        rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih.2]
        exact ⟨ih.1.mulSnd, mulSnd_expansionFst ih.1 r⟩
    | succ a ih =>
      rw [pow_succ', mul_assoc]
      change IsBoundedFst (mulFst W _) ∧ mulFst W _ = expansionFst r (mulFst W _)
      rw [ih.2]
      exact ⟨ih.1.mulFst, mulFst_expansionFst ih.1 r⟩
  rw [(key a b).2, hab]
  funext l m n
  exact finsum_eq_zero_of_forall_eq_zero fun j => smul_zero _

/-- If two commuting endomorphisms are nilpotent at a vector, so is their sum. -/
theorem add_pow_apply_eq_zero {E : Type*} [AddCommGroup E] {x y : Module.End ℤ E}
    (h : Commute x y) {a b : ℕ} {g : E} (hx : (x ^ a) g = 0) (hy : (y ^ b) g = 0) :
    ((x + y) ^ (a + b)) g = 0 := by
  rw [h.add_pow', LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hi
  rw [LinearMap.smul_apply]
  rcases le_or_gt a i.1 with ha | ha
  · rw [(h.pow_pow _ _).eq, ← Nat.sub_add_cancel ha, pow_add, ← mul_assoc, Module.End.mul_apply,
      hx, map_zero, smul_zero]
  · rw [← Nat.sub_add_cancel (show b ≤ i.2 by omega), pow_add, ← mul_assoc, Module.End.mul_apply,
      hy, map_zero, smul_zero]

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The commutator of a product of two fields with a third one, at a vector. -/
def tripleCommutator (A B C : VertexOperator R V) (v : V) (p q n : ℤ) : V :=
  ncoeff A p (ncoeff B q (ncoeff C n v)) - ncoeff C n (ncoeff A p (ncoeff B q v))

theorem isBoundedFst_tripleCommutator (A B C : VertexOperator R V) (v : V) :
    IsBoundedFst (tripleCommutator A B C v) := fun n => by
  obtain ⟨N, hN⟩ := exists_ncoeff_eq_zero B (ncoeff C n v)
  obtain ⟨N', hN'⟩ := exists_ncoeff_eq_zero B v
  exact ⟨max N N', fun p q hq => by
    simp only [tripleCommutator, hN q (le_of_max_le_left hq), hN' q (le_of_max_le_right hq),
      map_zero, sub_zero]⟩

/-- Powers of `x - z` and `y - z` kill the commutator of `A(x) B(y)` with `C(z)`. -/
theorem exists_pow_tripleCommutator_eq_zero {A B C : VertexOperator R V} (hA : IsLocal A C)
    (hB : IsLocal B C) : ∃ N : ℕ, ∀ K, N ≤ K → ∀ v,
      (mulFst V ^ K * mulSnd V ^ K) (tripleCommutator A B C v) = 0 := by
  obtain ⟨N₁, h₁⟩ := hA
  obtain ⟨N₂, h₂⟩ := hB
  refine ⟨(max N₁ N₂).toNat, fun K hK v => ?_⟩
  have e₁ : ∀ k : ℕ, (mulFst V ^ k) (fun p q n => commutatorExpansion A C 0 p n (ncoeff B q v)) =
      fun p q n => commutatorExpansion A C k p n (ncoeff B q v) := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih]
      funext p q n
      rw [mulFst_apply, Nat.cast_succ, ← commutatorExpansion_sub, LinearMap.sub_apply]
  have e₂ : ∀ k : ℕ, (mulSnd V ^ k) (fun p q n => ncoeff A p (commutatorExpansion B C 0 q n v)) =
      fun p q n => ncoeff A p (commutatorExpansion B C k q n v) := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih]
      funext p q n
      rw [mulSnd_apply, Nat.cast_succ, ← commutatorExpansion_sub, LinearMap.sub_apply, map_sub]
  have h : tripleCommutator A B C v =
      (fun p q n => ncoeff A p (commutatorExpansion B C 0 q n v)) +
        fun p q n => commutatorExpansion A C 0 p n (ncoeff B q v) := by
    funext p q n
    simp only [tripleCommutator, Pi.add_apply, commutatorExpansion_zero, LinearMap.sub_apply,
      Module.End.mul_apply, map_sub]
    abel
  rw [h, map_add, Module.End.mul_apply, e₂, ((commute_mulFst_mulSnd).pow_pow _ _).eq,
    Module.End.mul_apply, e₁]
  have z₁ : (fun p q n : ℤ => commutatorExpansion A C K p n (ncoeff B q v)) = 0 := by
    funext p q n
    rw [h₁ _ (by omega)]
    rfl
  have z₂ : (fun p q n : ℤ => ncoeff A p (commutatorExpansion B C K q n v)) = 0 := by
    funext p q n
    rw [h₂ _ (by omega), LinearMap.zero_apply, map_zero]
    rfl
  rw [z₁, z₂, map_zero, map_zero, add_zero]

variable (W) in
/-- The exchange of the first two exponents. -/
def exchange : Module.End ℤ (ℤ → ℤ → ℤ → W) where
  toFun H p q n := H q p n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pow_exchange (a b : ℕ) (H : ℤ → ℤ → ℤ → W) :
    (mulFst W ^ a * mulSnd W ^ b) (exchange W H) =
      exchange W ((mulFst W ^ b * mulSnd W ^ a) H) := by
  have h₁ : ∀ b : ℕ, ∀ H, (mulSnd W ^ b) (exchange W H) = exchange W ((mulFst W ^ b) H) := by
    intro b
    induction b with
    | zero => exact fun H => rfl
    | succ b ih =>
      intro H
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]
      rfl
  have h₂ : ∀ a : ℕ, ∀ H, (mulFst W ^ a) (exchange W H) = exchange W ((mulSnd W ^ a) H) := by
    intro a
    induction a with
    | zero => exact fun H => rfl
    | succ a ih =>
      intro H
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]
      rfl
  rw [Module.End.mul_apply, h₁, h₂, ((commute_mulFst_mulSnd).pow_pow _ _).eq, Module.End.mul_apply]

/-- **Dong's lemma**: if three fields are mutually local, the products of two of them are local
with the third one. -/
theorem IsLocal.product {A B C : VertexOperator R V} (hAB : IsLocal A B) (hA : IsLocal A C)
    (hB : IsLocal B C) (r : ℤ) : IsLocal (product A B r) C := by
  obtain ⟨N, hN⟩ := exists_pow_tripleCommutator_eq_zero hA hB
  obtain ⟨N', hN'⟩ := exists_pow_tripleCommutator_eq_zero hB hA
  obtain ⟨L, hL⟩ := hAB
  let g : ℤ → V → ℤ → ℤ → ℤ → V := fun r v l m n =>
    commutatorExpansion A B r l m (ncoeff C n v) - ncoeff C n (commutatorExpansion A B r l m v)
  have hg : ∀ v, g r v = expansionFst r (tripleCommutator A B C v) -
      (r.negOnePow : ℤ) • exchange V (expansionFst r (tripleCommutator B A C v)) := fun v => by
    funext l m n
    have h₁ := map_expansion (ncoeff C n).toAddMonoidHom (isBounded_comp A B v) r l m
    have h₂ := map_expansion (ncoeff C n).toAddMonoidHom (isBounded_comp B A v) r m l
    rw [LinearMap.toAddMonoidHom_coe] at h₁ h₂
    have h₃ := expansion_sub (isBounded_comp A B (ncoeff C n v))
      (isBounded_map (ncoeff C n).toAddMonoidHom (isBounded_comp A B v)) r l m
    have h₄ := expansion_sub (isBounded_comp B A (ncoeff C n v))
      (isBounded_map (ncoeff C n).toAddMonoidHom (isBounded_comp B A v)) r m l
    rw [LinearMap.toAddMonoidHom_coe] at h₃ h₄
    simp only [g, commutatorExpansion_apply, map_sub, map_zsmul, h₁, h₂]
    change _ = expansion (fun p q => tripleCommutator A B C v p q n) r l m -
      (r.negOnePow : ℤ) • expansion (fun q p => tripleCommutator B A C v q p n) r m l
    unfold tripleCommutator
    rw [h₃, h₄, smul_sub]
    abel
  have hpow : ∀ v, (mulFst V ^ max N N' * mulSnd V ^ max N N') (g r v) = 0 := fun v => by
    rw [hg, map_sub, map_zsmul, pow_exchange,
      pow_expansionFst_eq_zero (isBoundedFst_tripleCommutator A B C v) r _ _
        (hN _ (le_max_left _ _) v),
      pow_expansionFst_eq_zero (isBoundedFst_tripleCommutator B A C v) r _ _
        (hN' _ (le_max_right _ _) v), map_zero, smul_zero, sub_zero]
  have hsub : ∀ v, ∀ k : ℕ, ((mulFst V - mulSnd V) ^ k) (g r v) = g (r + k) v := fun v k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih]
      funext l m n
      simp only [g, LinearMap.sub_apply, Pi.sub_apply, mulFst_apply, mulSnd_apply]
      rw [Nat.cast_succ, ← add_assoc, ← commutatorExpansion_sub]
      simp only [LinearMap.sub_apply, map_sub]
      abel
  have hzero : ∀ v, ((-(mulFst V - mulSnd V)) ^ (L - r).toNat) (g r v) = 0 := fun v => by
    rw [neg_pow, Module.End.mul_apply, hsub]
    have : g (r + (L - r).toNat) v = 0 := by
      funext l m n
      simp only [g, hL _ (show L ≤ r + (L - r).toNat by omega), LinearMap.zero_apply, map_zero,
        sub_zero, Pi.zero_apply]
    rw [this, map_zero]
  have hc : Commute (mulFst V) (-(mulFst V - mulSnd V)) :=
    ((Commute.refl _).sub_right commute_mulFst_mulSnd).neg_right
  have hc' : Commute (mulSnd V) (-(mulFst V - mulSnd V)) :=
    (commute_mulFst_mulSnd.symm.sub_right (Commute.refl _)).neg_right
  have hfin : ∀ v, (mulSnd V ^ (max N N' + (L - r).toNat + max N N')) (g r v) = 0 := fun v => by
    have h := add_pow_apply_eq_zero hc (g := (mulSnd V ^ max N N') (g r v)) (a := max N N')
      (b := (L - r).toNat) (by rw [← Module.End.mul_apply, hpow])
      (by rw [← Module.End.mul_apply, ← (hc'.pow_pow _ _).eq, Module.End.mul_apply, hzero,
        map_zero])
    rw [show mulFst V + -(mulFst V - mulSnd V) = mulSnd V by abel] at h
    rw [pow_add, Module.End.mul_apply, h]
  have hval : ∀ v, ∀ M : ℕ, ∀ m n, (mulSnd V ^ M) (g r v) 0 m n =
      commutatorExpansion (Local.product A B r) C M m n v := fun v M => by
    induction M with
    | zero =>
      intro m n
      simp only [g, pow_zero, Module.End.one_apply, Nat.cast_zero, commutatorExpansion_zero,
        ncoeff_product, LinearMap.sub_apply, Module.End.mul_apply]
    | succ M ih =>
      intro m n
      rw [pow_succ', Module.End.mul_apply, mulSnd_apply, ih, ih, Nat.cast_succ,
        ← commutatorExpansion_sub, LinearMap.sub_apply]
  refine isLocal_of_forall (max N N' + (L - r).toNat + max N N' : ℕ) fun m n => ?_
  ext v
  rw [← hval, hfin]
  rfl

end VertexOperator.Local
