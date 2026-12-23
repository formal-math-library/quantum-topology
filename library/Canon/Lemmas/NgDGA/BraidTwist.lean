import Canon.Lemmas.Braid.KnotBraid
import Canon.Lemmas.Braid.Perm
import Canon.Lemmas.NgDGA.BraidRelations
import Canon.Lemmas.NgDGA.SwapTame
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The twist of a braid and its conjugation invariance

Ng's braid action with the matrices `Φ^L`, `Φ^R` is a homomorphism from the braid group to the
units of the monoid of twists. The differential algebras of conjugate twists, by braids or by
scalings, are tame isomorphic; hence so are those of conjugate braids, and for a braid whose
permutation is one cycle only the product of the scaling matters.
-/

namespace NgDGA

variable {R : Type*} [CommRing R]

section

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {w : Weight R ι}

/-- The differential algebras of two twists are tame isomorphic. -/
def TameEquiv (w : Weight R ι) (t t' : Twist R ι) : Prop :=
  ∃ F ∈ tame R (Gen.deg (ι := ι)), ∀ x, t.diff w (F x) = F (t'.diff w x)

/-- Tame isomorphism is reflexive. -/
theorem TameEquiv.refl (t : Twist R ι) : TameEquiv w t t :=
  ⟨1, one_mem _, fun _ => rfl⟩

/-- Tame isomorphism is symmetric. -/
theorem TameEquiv.symm {t t' : Twist R ι} (h : TameEquiv w t t') : TameEquiv w t' t := by
  obtain ⟨F, hF, hd⟩ := h
  obtain ⟨G, hG, hFG, hGF⟩ := exists_tame_inverse hF
  refine ⟨G, hG, fun x => ?_⟩
  have e := hd (G x)
  rw [← AlgHom.mul_apply, hFG, AlgHom.one_apply] at e
  rw [e, ← AlgHom.mul_apply, hGF, AlgHom.one_apply]

/-- Tame isomorphism is transitive. -/
theorem TameEquiv.trans {t t' t'' : Twist R ι} (h : TameEquiv w t t')
    (h' : TameEquiv w t' t'') : TameEquiv w t t'' := by
  obtain ⟨F, hF, hd⟩ := h
  obtain ⟨F', hF', hd'⟩ := h'
  exact ⟨F * F', mul_mem hF hF', fun x => by simp [hd, hd']⟩

/-- Conjugation by a crossing gives tame isomorphic algebras. -/
theorem TameEquiv.of_swap {t t' : Twist R ι} (ht : t.IsValid w) {p q : ι} (hpq : p ≠ q)
    (hu : (swapTwist R hpq).IsValid w) (h : t * swapTwist R hpq = swapTwist R hpq * t') :
    TameEquiv w t t' :=
  ⟨_, comp_swapTwist_mem_tame w t hpq, Twist.diff_comp ht hu h⟩

/-- Conjugation by a scaling gives tame isomorphic algebras. -/
theorem TameEquiv.of_scale {t t' : Twist R ι} (ht : t.IsValid w) (v : ι → Rˣ)
    (h : t * scaleTwist v = scaleTwist v * t') : TameEquiv w t t' :=
  ⟨_, comp_scaleTwist_mem_tame w t v, Twist.diff_comp ht (scaleTwist_isValid w v) h⟩

/-- A scaling passes a crossing with the scalars of the two strands exchanged. -/
theorem swapTwist_mul_scaleTwist {p q : ι} (hpq : p ≠ q) (v : ι → Rˣ) :
    swapTwist R hpq * scaleTwist v = scaleTwist (v ∘ Equiv.swap p q) * swapTwist R hpq := by
  have h1 := swapTwist_isValid_unit (R := R) hpq
  refine Twist.ext_of_isValid_unit (h1.mul (scaleTwist_isValid _ v))
    ((scaleTwist_isValid _ _).mul h1) ?_ ?_
  · ext i j
    simp only [Twist.mul_L, scaleTwist, swapTwist, Matrix.diagonal_map (map_zero _),
      AlgHom.commutes, swapMat_map, FreeAlgebra.lift_ι_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal, swapMat, mul_sub, sub_mul, mul_ite, ite_mul, mul_one, one_mul,
      mul_zero, zero_mul]
    congr 1
    · by_cases h : j = Equiv.swap p q i <;> simp [h]
    · by_cases h : i = p ∧ j = p
      · obtain ⟨rfl, rfl⟩ := h
        simp [Algebra.algebraMap_eq_smul_one, smul_smul]
        congr 1
        rw [mul_left_comm, Units.mul_inv, mul_one]
      · simp [h]
  · ext i j
    simp only [Twist.mul_R', scaleTwist, swapTwist, Matrix.diagonal_map (map_zero _),
      AlgHom.commutes, swapMat_map, FreeAlgebra.lift_ι_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal, swapMat, mul_sub, sub_mul, mul_ite, ite_mul, mul_one, one_mul,
      mul_zero, zero_mul]
    congr 1
    · by_cases h : j = Equiv.swap p q i <;> simp [h]
    · by_cases h : i = p ∧ j = p
      · obtain ⟨rfl, rfl⟩ := h
        simp [Algebra.algebraMap_eq_smul_one, smul_smul]
        congr 1
        rw [mul_right_comm, Units.mul_inv, one_mul]
      · simp [h]

/-- A tuple with product one on a permutation that is one cycle is a coboundary. -/
theorem exists_coboundary {G : Type*} [CommGroup G] (π : Equiv.Perm ι)
    (hπ : ∀ x y, π.SameCycle x y) (d : ι → G) (hd : ∏ i, d i = 1) :
    ∃ v : ι → G, ∀ i, v (π i) = v i * d i := by
  classical
  rcases isEmpty_or_nonempty ι with h | ⟨⟨i₀⟩⟩
  · exact ⟨fun _ => 1, fun i => isEmptyElim i⟩
  have key : ∀ i, ∃ k : ℕ, (π ^ k) i₀ = i := fun i => (hπ i₀ i).exists_nat_pow_eq
  refine ⟨fun i => ∏ l ∈ Finset.range (Nat.find (key i)), d ((π ^ l) i₀), fun i => ?_⟩
  have hlt : ∀ i, ∀ l < Nat.find (key i), (π ^ l) i₀ ≠ i := fun i l hl => Nat.find_min (key i) hl
  have hk := Nat.find_spec (key i)
  dsimp only
  by_cases hi : π i = i₀
  · have h0 : Nat.find (key (π i)) = 0 := (Nat.find_eq_zero _).2 (by simp [hi])
    rw [h0, Finset.range_zero, Finset.prod_empty]
    have hper : ∀ m, (π ^ ((Nat.find (key i) + 1) * m)) i₀ = i₀ := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, pow_succ' π (Nat.find (key i)),
          Equiv.Perm.mul_apply, hk, hi, ih]
    have himg : (Finset.range (Nat.find (key i) + 1)).image (fun l => (π ^ l) i₀) =
        Finset.univ := by
      refine Finset.eq_univ_of_forall fun j => Finset.mem_image.2
        ⟨Nat.find (key j) % (Nat.find (key i) + 1), Finset.mem_range.2 (Nat.mod_lt _ (by omega)),
          ?_⟩
      conv_rhs => rw [← Nat.find_spec (key j),
        ← Nat.mod_add_div (Nat.find (key j)) (Nat.find (key i) + 1), pow_add, Equiv.Perm.mul_apply,
        hper]
    have hlow : ∀ a b, a < b → b ≤ Nat.find (key i) → (π ^ a) i₀ ≠ (π ^ b) i₀ := by
      intro a b hab hb e
      refine hlt i (Nat.find (key i) - b + a) (by omega) ?_
      calc (π ^ (Nat.find (key i) - b + a)) i₀
          = (π ^ (Nat.find (key i) - b + b)) i₀ := by
            rw [pow_add, pow_add, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, e]
        _ = i := by rw [Nat.sub_add_cancel hb, hk]
    have hinj : Set.InjOn (fun l => (π ^ l) i₀) (Finset.range (Nat.find (key i) + 1)) := by
      intro a ha b hb hab
      simp only [Finset.coe_range, Set.mem_Iio] at ha hb
      rcases lt_trichotomy a b with h | h | h
      · exact absurd hab (hlow a b h (by omega))
      · exact h
      · exact absurd hab.symm (hlow b a h (by omega))
    have hprod := hd
    rw [← himg, Finset.prod_image hinj, Finset.prod_range_succ, hk] at hprod
    exact hprod.symm
  · have hne : Nat.find (key (π i)) = Nat.find (key i) + 1 := by
      refine (Nat.find_eq_iff _).2 ⟨by rw [pow_succ', Equiv.Perm.mul_apply, hk], fun m hm => ?_⟩
      rcases m with _ | m
      · simpa using Ne.symm hi
      · rw [pow_succ', Equiv.Perm.mul_apply]
        exact fun e => hlt i m (by omega) (π.injective e)
    rw [hne, Finset.prod_range_succ, hk]

end

/-- The weights of Ng's matrices: `A` has the weight `x` above and `y` below the diagonal and
`x + y` on it, and `Â` has `x'`, `y'` and `x' + y'`. -/
def braidWeight (x y x' y' : R) (n : ℕ) : Weight R (Fin n) :=
  ⟨fun i j => if i < j then x else y, fun i j => if i < j then x' else y', x + y, x' + y'⟩

/-- The twist of a braid: Ng's action with his two matrices. -/
noncomputable def braidTwist (R : Type*) [CommRing R] (n : ℕ) :
    Braid.BraidGroup n →* (Twist R (Fin n))ˣ :=
  Braid.BraidGroup.lift
    (fun i => swapUnit R (p := (⟨i.val, by omega⟩ : Fin n)) (q := ⟨i.val + 1, by omega⟩)
      (by simp [Fin.ext_iff]))
    (fun i j h => Units.ext (swapTwist_comm _ _ (by simp [Fin.ext_iff]; omega)
      (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
      (by simp [Fin.ext_iff]; omega)))
    (fun i j h => Units.ext (by
      obtain ⟨iv, hi⟩ := i
      obtain ⟨jv, hj⟩ := j
      simp only at h
      subst h
      exact swapTwist_braid _ _ (by simp [Fin.ext_iff]; omega)))

/-- The twist of a generator of the braid group. -/
theorem braidTwist_σ {n : ℕ} (i : Fin (n - 1)) :
    (braidTwist R n (Braid.BraidGroup.σ i) : Twist R (Fin n)) =
      swapTwist R (p := (⟨i.val, by omega⟩ : Fin n)) (q := ⟨i.val + 1, by omega⟩)
        (by simp [Fin.ext_iff]) := by
  simp [braidTwist, swapUnit]

/-- The crossing of two neighbouring strands respects Ng's weights. -/
theorem swapCompatible_adjacent {n : ℕ} (x y : R) (i : Fin (n - 1)) :
    SwapCompatible (fun a b : Fin n => if a < b then x else y) (x + y)
      ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ := by
  refine ⟨by simp [Fin.lt_def], fun a b hab h1 h2 => ?_⟩
  have key : (Equiv.swap (⟨i.val, by omega⟩ : Fin n) ⟨i.val + 1, by omega⟩ a <
      Equiv.swap (⟨i.val, by omega⟩ : Fin n) ⟨i.val + 1, by omega⟩ b) ↔ a < b := by
    obtain ⟨av, ha⟩ := a
    obtain ⟨bv, hb⟩ := b
    simp only [Equiv.swap_apply_def, Fin.ext_iff, ne_eq] at hab h1 h2 ⊢
    split_ifs <;> simp only [Fin.lt_def] <;> omega
  simp only [key]

/-- A crossing of neighbours is valid for Ng's weights, in either direction. -/
theorem braidTwist_σ_isValid (x y x' y' : R) {n : ℕ} (i : Fin (n - 1)) :
    (braidTwist R n (Braid.BraidGroup.σ i) : Twist R (Fin n)).IsValid (braidWeight x y x' y' n) ∧
      ((braidTwist R n (Braid.BraidGroup.σ i))⁻¹ : (Twist R (Fin n))ˣ).val.IsValid
        (braidWeight x y x' y' n) := by
  have hne : (⟨i.val, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ := by simp [Fin.ext_iff]
  have hsymm : ∀ {α : Fin n → Fin n → R} {δ : R} {p q : Fin n},
      SwapCompatible α δ p q → SwapCompatible α δ q p := by
    rintro α δ p q ⟨h, h'⟩
    refine ⟨by rw [add_comm]; exact h, fun a b hab h1 h2 => ?_⟩
    rw [Equiv.swap_comm]
    exact h' a b hab h2 h1
  have hα := swapCompatible_adjacent x y i
  have hβ := swapCompatible_adjacent x' y' i
  rw [braidTwist_σ]
  refine ⟨swapTwist_isValid hne hα hβ, ?_⟩
  rw [braidTwist, Braid.BraidGroup.lift_σ]
  exact swapTwist_isValid hne.symm (hsymm hα) (hsymm hβ)

/-- Induction on braids by generators and their inverses. -/
theorem braid_induction {n : ℕ} {P : Braid.BraidGroup n → Prop} (h1 : P 1)
    (hmul : ∀ a b, P a → P b → P (a * b)) (hσ : ∀ i, P (Braid.BraidGroup.σ i))
    (hσ' : ∀ i, P (Braid.BraidGroup.σ i)⁻¹) (a : Braid.BraidGroup n) : P a := by
  have ha : a ∈ Subgroup.closure (Set.range (Braid.BraidGroup.σ : Fin (n - 1) → _)) := by
    rw [Braid.BraidGroup.closure_range_σ]
    exact Subgroup.mem_top a
  induction ha using Subgroup.closure_induction'' with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hσ i
  | inv_mem x hx => obtain ⟨i, rfl⟩ := hx; exact hσ' i
  | one => exact h1
  | mul x y _ _ hx hy => exact hmul x y hx hy

/-- The twist of a braid is valid for Ng's weights. -/
theorem braidTwist_isValid (x y x' y' : R) {n : ℕ} (β : Braid.BraidGroup n) :
    (braidTwist R n β : Twist R (Fin n)).IsValid (braidWeight x y x' y' n) := by
  induction β using braid_induction with
  | h1 => rw [map_one]; exact Twist.isValid_one _
  | hmul a b ha hb => rw [map_mul]; exact ha.mul hb
  | hσ i => exact (braidTwist_σ_isValid x y x' y' i).1
  | hσ' i => rw [map_inv]; exact (braidTwist_σ_isValid x y x' y' i).2

/-- A scaling passes a braid with the scalars permuted by its permutation. -/
theorem scaleTwist_mul_braidTwist {n : ℕ} (β : Braid.BraidGroup n) (v : Fin n → Rˣ) :
    scaleTwist v * (braidTwist R n β : Twist R (Fin n)) =
      (braidTwist R n β : Twist R (Fin n)) *
        scaleTwist (v ∘ Braid.BraidGroup.toPerm n β) := by
  induction β using braid_induction generalizing v with
  | h1 => simp
  | hmul a b ha hb =>
    rw [map_mul, map_mul, Units.val_mul, ← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]
    rfl
  | hσ i =>
    rw [Braid.BraidGroup.toPerm_σ_eq_swap, braidTwist_σ, swapTwist_mul_scaleTwist,
      Function.comp_assoc]
    congr 2
    ext a
    simp
  | hσ' i =>
    rw [Braid.BraidGroup.toPerm_σ_inv, Braid.BraidGroup.adjSwap, braidTwist, map_inv,
      Braid.BraidGroup.lift_σ]
    change scaleTwist v * swapTwist R _ = swapTwist R _ * _
    rw [swapTwist_mul_scaleTwist, Function.comp_assoc]
    congr 2
    ext a
    simp [Equiv.swap_comm]

/-- Conjugate braids with conjugate scalings have tame isomorphic algebras. -/
theorem TameEquiv.of_braid {x y x' y' : R} {n : ℕ} (α : Braid.BraidGroup n) (t : Twist R (Fin n))
    (ht : t.IsValid (braidWeight x y x' y' n)) :
    TameEquiv (braidWeight x y x' y' n) t
      ((braidTwist R n α⁻¹ : Twist R (Fin n)) * t * braidTwist R n α) := by
  induction α using braid_induction generalizing t with
  | h1 => simpa using TameEquiv.refl t
  | hmul a b ha hb =>
    refine (ha t ht).trans ?_
    have h := hb _ (((braidTwist_isValid x y x' y' a⁻¹).mul ht).mul (braidTwist_isValid x y x' y' a))
    simpa [mul_inv_rev, mul_assoc] using h
  | hσ i =>
    refine TameEquiv.of_swap (p := ⟨i.val, by omega⟩) (q := ⟨i.val + 1, by omega⟩) ht
      (by simp [Fin.ext_iff]) ?_ ?_
    · rw [← braidTwist_σ]
      exact (braidTwist_σ_isValid x y x' y' i).1
    · rw [← braidTwist_σ, ← mul_assoc, ← mul_assoc, ← Units.val_mul, ← map_mul, mul_inv_cancel,
        map_one, Units.val_one, one_mul]
  | hσ' i =>
    have hi : ((braidTwist R n (Braid.BraidGroup.σ i)⁻¹ : Twist R (Fin n))) =
        swapTwist R (p := (⟨i.val + 1, by omega⟩ : Fin n)) (q := ⟨i.val, by omega⟩)
          (by simp [Fin.ext_iff]) := by
      rw [map_inv, braidTwist, Braid.BraidGroup.lift_σ]
      rfl
    refine TameEquiv.of_swap (p := ⟨i.val + 1, by omega⟩) (q := ⟨i.val, by omega⟩) ht
      (by simp [Fin.ext_iff]) ?_ ?_
    · rw [← hi]
      exact braidTwist_isValid x y x' y' _
    · rw [← hi, ← mul_assoc, ← mul_assoc, ← Units.val_mul, ← map_mul, inv_inv, inv_mul_cancel,
        map_one, Units.val_one, one_mul]

/-- For a braid whose permutation is one cycle only the product of the scaling matters. -/
theorem TameEquiv.of_prod_eq {x y x' y' : R} {n : ℕ} (β : Braid.BraidGroup n)
    (hβ : ∀ x y, (Braid.BraidGroup.toPerm n β).SameCycle x y) (l l' : Fin n → Rˣ)
    (h : ∏ i, l i = ∏ i, l' i) :
    TameEquiv (braidWeight x y x' y' n) ((braidTwist R n β : Twist R (Fin n)) * scaleTwist l)
      ((braidTwist R n β : Twist R (Fin n)) * scaleTwist l') := by
  obtain ⟨v, hv⟩ := exists_coboundary _ hβ (fun i => l i / l' i)
    (by rw [Finset.prod_div_distrib, h, div_self'])
  refine TameEquiv.of_scale ((braidTwist_isValid x y x' y' β).mul (scaleTwist_isValid _ _)) v ?_
  rw [← mul_assoc, scaleTwist_mul_braidTwist, mul_assoc, mul_assoc, scaleTwist_mul,
    scaleTwist_mul]
  congr 2
  ext i
  simp only [Pi.mul_apply, Function.comp_apply, hv, mul_comm (l i)]
  rw [mul_assoc, div_mul_cancel]

end NgDGA
