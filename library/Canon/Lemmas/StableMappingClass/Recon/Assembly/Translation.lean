/-
The parts of given degree of a translated theory of degree zero.
-/
import Canon.Lemmas.StableMappingClass.Recon.Assembly.DegreePart
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Values

/-!
# The parts of a translate

Push-forward along forgetting `m` points lowers the degree by `2m`, so the part of degree `2d` of
the translate of a theory of degree zero sees the coefficients `T_j` for `j ≤ d + 1` alone, and
`T_{k+1}` enters the part of degree `2k` linearly, through `κ_k`.

## Main results

* `StableMappingClass.Recon.isPushforward_degreePart`: the parts of a push-forward.
* `StableMappingClass.Recon.degreePart_translation_zero`: the part of degree zero.
* `StableMappingClass.Recon.degreePart_translation_congr`: the parts below the first difference.
* `StableMappingClass.Recon.degreePart_translation_sub`: the first difference.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}}

/-- The integral against one part of a class sees the complementary part alone. -/
theorem integral_degreePart_mul (H : IntegralFacts M) {g n : ℕ} (h : 2 < 2 * g + n) (q : ℕ)
    (x y : ComplexCohomology (M.space g n)) :
    M.integral g n (degreePart (M.space g n) q x * y) =
      if q ≤ 2 * (3 * g + n - 3) then
        M.integral g n (x * degreePart (M.space g n) (2 * (3 * g + n - 3) - q) y)
      else 0 := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, add_mul, ha, hb]; split_ifs <;> simp
  | of i a =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | add c d hc hd => simp only [map_add, mul_add, hc, hd]; split_ifs <;> simp
    | of l b =>
      have ha : IsPureDegree i (DirectSum.of (singularCohomologyB ℂ (M.space g n) ℂ) i a) :=
        ⟨a, rfl⟩
      have hb : IsPureDegree l (DirectSum.of (singularCohomologyB ℂ (M.space g n) ℂ) l b) :=
        ⟨b, rfl⟩
      rw [ha.degreePart_eq, hb.degreePart_eq]
      split_ifs with h1 h2 h3 <;> (try simp only [zero_mul, mul_zero, map_zero]) <;>
        first
          | rfl
          | exact H.eq_zero h (ha.mul hb) (by omega)
          | exact (H.eq_zero h (ha.mul hb) (by omega)).symm

variable (H : IntersectionFacts M) {g n m : ℕ} {h : 2 < 2 * g + n}

include H

/-- Push-forwards along forgetting are unique. -/
theorem IntersectionFacts.pushforward_unique {α : ComplexCohomology (M.space g (n + m))}
    {β β' : ComplexCohomology (M.space g n)}
    (hβ : IsPushforward (M.forgetMany h m) (M.integral g (n + m)) (M.integral g n) α β)
    (hβ' : IsPushforward (M.forgetMany h m) (M.integral g (n + m)) (M.integral g n) α β') :
    β = β' :=
  sub_eq_zero.1 <| H.eq_zero_of_integral_mul g n h _ fun y => by
    rw [sub_mul, map_sub, hβ y, hβ' y, sub_self]

/-- **Push-forward along forgetting `m` points lowers the degree by `2m`.** -/
theorem isPushforward_degreePart {α : ComplexCohomology (M.space g (n + m))}
    {β : ComplexCohomology (M.space g n)}
    (hβ : IsPushforward (M.forgetMany h m) (M.integral g (n + m)) (M.integral g n) α β) (q : ℕ) :
    IsPushforward (M.forgetMany h m) (M.integral g (n + m)) (M.integral g n)
      (degreePart (M.space g (n + m)) (q + 2 * m) α) (degreePart (M.space g n) q β) := by
  intro y
  rw [integral_degreePart_mul H.toIntegralFacts h, integral_degreePart_mul H.toIntegralFacts
    (by omega), hβ, degreePart_pullback,
    show 2 * (3 * g + (n + m) - 3) - (q + 2 * m) = 2 * (3 * g + n - 3) - q by omega]
  split_ifs <;> first | rfl | (exfalso; omega)

omit H

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {F : UnitalCohFT M V}

/-- A translate of the degree-zero part by a series starting in degree two is a sum over at most
`3g - 3 + n` forgotten points. -/
theorem IntersectionFacts.exists_translation_sum (H : IntersectionFacts M) {T : ℕ → V}
    (hT : ∀ j < 2, T j = 0) {Θ : M.ClassFamily V}
    (hΘ : M.IsTranslation T (fun g n => ⇑(F.degreeZero.omega g n)) Θ) (h : 2 < 2 * g + n)
    (v : Fin n → V) :
    ∃ β : Fin (3 * g + n - 2) → ComplexCohomology (M.space g n),
      (∀ m : Fin (3 * g + n - 2), IsPushforward (M.forgetMany h m) (M.integral g (n + m))
        (M.integral g n) (M.translationTerm T (fun g n => ⇑(F.degreeZero.omega g n)) g n m v)
        (β m)) ∧
      Θ g n v = ∑ m : Fin (3 * g + n - 2), (Nat.factorial m : ℂ)⁻¹ • β m := by
  obtain ⟨β, hβ, hv⟩ := FurtherNotions.GiventalAction.exists_map_eq_sum hΘ h v LinearMap.id
    (N := 3 * g + n - 2) fun m β hm hβ => H.pushforward_unique hβ fun y => by
      rw [zero_mul, map_zero, H.toIntegralFacts.integral_translationTerm_mul hT h hm v]
  exact ⟨fun m => β m, fun m => hβ m, hv.trans (Finset.sum_range _)⟩

/-- The part of given degree of the term with `m` forgotten points. -/
theorem degreePart_translationTerm (T : ℕ → V) (v : Fin n → V) (p : ℕ) :
    degreePart (M.space g (n + m)) p
        (M.translationTerm T (fun g n => ⇑(F.degreeZero.omega g n)) g n m v) =
      ∑ k : Fin m → Fin (3 * g + n + m - 2), if p = ∑ j, (k j : ℕ) * 2 then
        F.degreeZero.omega g (n + m) (Fin.append v fun j => T (k j)) *
          (List.ofFn fun j => M.psiClass (Fin.natAdd n j) ^ (k j : ℕ)).prod
      else 0 := by
  rw [translationTerm, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hd : IsPureDegree (∑ j, (k j : ℕ) * 2)
      (F.degreeZero.omega g (n + m) (Fin.append v fun j => T (k j)) *
        (List.ofFn fun j => M.psiClass (Fin.natAdd n j) ^ (k j : ℕ)).prod) := by
    have h0 : IsPureDegree 0 (F.degreeZero.omega g (n + m) (Fin.append v fun j => T (k j))) :=
      isPureDegree_degreeZero _
    simpa using h0.mul (isPureDegree_prod _ _ fun j =>
      IsPureDegree.pow (⟨_, rfl⟩ : IsPureDegree 2 (M.psiClass (g := g) (Fin.natAdd n j))) (k j : ℕ))
  exact hd.degreePart_eq p

/-- The part of degree `2(d + m)` of the term sees `T_j` for `j + m ≤ d + 2` alone. -/
theorem degreePart_translationTerm_congr {T T' : ℕ → V} (hT : ∀ j < 2, T j = 0)
    (hT' : ∀ j < 2, T' j = 0) {d : ℕ} (hagree : ∀ j, 2 ≤ j → j + m ≤ d + 2 → T j = T' j)
    (v : Fin n → V) :
    degreePart (M.space g (n + m)) (2 * d + 2 * m)
        (M.translationTerm T (fun g n => ⇑(F.degreeZero.omega g n)) g n m v) =
      degreePart (M.space g (n + m)) (2 * d + 2 * m)
        (M.translationTerm T' (fun g n => ⇑(F.degreeZero.omega g n)) g n m v) := by
  rw [degreePart_translationTerm, degreePart_translationTerm]
  refine Finset.sum_congr rfl fun k _ => ite_congr rfl (fun hk => ?_) fun _ => rfl
  by_cases hsmall : ∃ j, (k j : ℕ) < 2
  · obtain ⟨j, hj⟩ := hsmall
    have hz : ∀ S : ℕ → V, (∀ i < 2, S i = 0) →
        F.degreeZero.omega g (n + m) (Fin.append v fun i => S (k i)) = 0 := fun S hS =>
      MultilinearMap.map_coord_zero _ (Fin.natAdd n j) (by rw [Fin.append_right]; exact hS _ hj)
    rw [hz T hT, hz T' hT']
  · push Not at hsmall
    refine congrArg (fun w => F.degreeZero.omega g (n + m) w * _)
      (congrArg (Fin.append v) (funext fun j => hagree _ (hsmall j) ?_))
    rw [← Finset.sum_mul] at hk
    have h1 := Finset.add_sum_erase univ (fun i => (k i : ℕ)) (Finset.mem_univ j)
    have h2 := Finset.card_nsmul_le_sum (univ.erase j) (fun i => (k i : ℕ)) 2 fun i _ => hsmall i
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at h2
    omega

/-- Without forgotten points the translation plays no part. -/
theorem translationTerm_eq_of_eq_zero (T T' : ℕ → V) (v : Fin n → V) (hm : m = 0) :
    M.translationTerm T (fun g n => ⇑(F.degreeZero.omega g n)) g n m v =
      M.translationTerm T' (fun g n => ⇑(F.degreeZero.omega g n)) g n m v := by
  subst hm
  exact Finset.sum_congr rfl fun k _ => congrArg (fun w => F.degreeZero.omega g (n + 0)
    (Fin.append v w) * _) (funext fun j => j.elim0)

variable {T T' : ℕ → V} {Θ Θ' : M.ClassFamily V}

include H

/-- **The part of degree zero of the translate.** -/
theorem degreePart_translation_zero (f : Frame F) (hT : ∀ j < 2, T j = 0)
    (hΘ : M.IsTranslation T (fun g n => ⇑(F.degreeZero.omega g n)) Θ) (h : 2 < 2 * g + n)
    (v : Fin n → V) :
    degreePart (M.space g n) 0 (Θ g n v) = f.tqftValue g v • 1 := by
  obtain ⟨β, hβ, hv⟩ := H.exists_translation_sum hT hΘ h v
  let m₀ : Fin (3 * g + n - 2) := ⟨0, by omega⟩
  rw [hv, map_sum, Finset.sum_eq_single m₀]
  · have e : β m₀ = f.tqftValue g v • 1 := by
      refine H.pushforward_unique (hβ m₀) fun y => ?_
      show _ = M.integral g n (M.translationTerm T _ g n 0 v *
        ComplexCohomology.pullback (ContinuousMap.id _) y)
      have hα : M.translationTerm T (fun g n => ⇑(F.degreeZero.omega g n)) g n 0 v =
          f.tqftValue g v • 1 := by
        rw [translationTerm, Fintype.sum_unique, List.ofFn_zero, List.prod_nil, mul_one]
        suffices key : ∀ w : Fin 0 → V,
            F.degreeZero.omega g n (Fin.append v w) = f.tqftValue g v • 1 from key _
        intro w
        rw [H.hasTQFTValues f g n h]
        exact congrArg (fun u => f.tqftValue g u • (1 : ComplexCohomology (M.space g n)))
          (funext fun i => Fin.append_left v w i)
      rw [hα, ComplexCohomology.pullback, singularCohomologyRingMap_id, AlgHom.id_apply]
    rw [map_smul, e, map_smul, degreePart_zero, ComplexCohomology.degreeZero_one]
    simp [m₀]
  · intro m _ hm
    have hm1 : 1 ≤ (m : ℕ) := Nat.one_le_iff_ne_zero.2 fun h0 => hm (Fin.ext h0)
    rw [map_smul, H.pushforward_unique (isPushforward_degreePart H (hβ m) 0) (β' := 0), smul_zero]
    intro y
    have hz : degreePart (M.space g (n + (m : ℕ))) (0 + 2 * (m : ℕ))
        (M.translationTerm T (fun g n => ⇑(F.degreeZero.omega g n)) g n m v) = 0 := by
      rw [degreePart_translationTerm]
      refine Finset.sum_eq_zero fun k _ => ?_
      split_ifs with hk
      · by_cases hs : ∃ j, (k j : ℕ) < 2
        · obtain ⟨j, hj⟩ := hs
          rw [MultilinearMap.map_coord_zero _ (Fin.natAdd n j)
            (by rw [Fin.append_right]; exact hT _ hj), zero_mul]
        · push Not at hs
          have h2 := Finset.card_nsmul_le_sum univ (fun i => (k i : ℕ)) 2 fun i _ => hs i
          rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
          rw [← Finset.sum_mul] at hk
          omega
      · rfl
    rw [hz, zero_mul, zero_mul, map_zero, map_zero]
  · simp

/-- **Below the first difference the parts agree.** -/
theorem degreePart_translation_congr (hT : ∀ j < 2, T j = 0) (hT' : ∀ j < 2, T' j = 0)
    (hΘ : M.IsTranslation T (fun g n => ⇑(F.degreeZero.omega g n)) Θ)
    (hΘ' : M.IsTranslation T' (fun g n => ⇑(F.degreeZero.omega g n)) Θ') {d k : ℕ} (hd : d < k)
    (hagree : ∀ j ≤ k, T j = T' j) (h : 2 < 2 * g + n) (v : Fin n → V) :
    degreePart (M.space g n) (2 * d) (Θ g n v) = degreePart (M.space g n) (2 * d) (Θ' g n v) := by
  obtain ⟨β, hβ, hv⟩ := H.exists_translation_sum hT hΘ h v
  obtain ⟨β', hβ', hv'⟩ := H.exists_translation_sum hT' hΘ' h v
  rw [hv, hv', map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, map_smul]
  refine congrArg _ ?_
  rcases Nat.eq_zero_or_pos (m : ℕ) with h0 | hpos
  · refine congrArg _ (H.pushforward_unique (hβ m) fun y => ?_)
    rw [hβ' m y, translationTerm_eq_of_eq_zero T T' v h0]
  · refine H.pushforward_unique (isPushforward_degreePart H (hβ m) (2 * d)) ?_
    rw [degreePart_translationTerm_congr hT hT' (fun j _ hj => hagree j (by omega)) v]
    exact isPushforward_degreePart H (hβ' m) (2 * d)

/-- **The first difference** is a multiple of `κ_k`. -/
theorem degreePart_translation_sub (f : Frame F) (hT : ∀ j < 2, T j = 0)
    (hT' : ∀ j < 2, T' j = 0)
    (hΘ : M.IsTranslation T (fun g n => ⇑(F.degreeZero.omega g n)) Θ)
    (hΘ' : M.IsTranslation T' (fun g n => ⇑(F.degreeZero.omega g n)) Θ') {k : ℕ} (hk : 1 ≤ k)
    (hagree : ∀ j ≤ k, T j = T' j) (h : 2 < 2 * g + n) (hdim : k + 2 < 3 * g + n)
    (v : Fin n → V) {κ : ComplexCohomology (M.space g n)}
    (hκ : IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n)
      (M.psiClass (Fin.last n) ^ (k + 1)) κ) :
    degreePart (M.space g n) (2 * k) (Θ g n v) - degreePart (M.space g n) (2 * k) (Θ' g n v) =
      f.tqftValue g (Fin.snoc v (T (k + 1) - T' (k + 1))) • κ := by
  obtain ⟨β, hβ, hv⟩ := H.exists_translation_sum hT hΘ h v
  obtain ⟨β', hβ', hv'⟩ := H.exists_translation_sum hT' hΘ' h v
  let one : Fin (3 * g + n - 2) := ⟨1, by omega⟩
  rw [hv, hv', map_sum, map_sum, ← Finset.sum_sub_distrib, Finset.sum_eq_single one]
  · have e : degreePart (M.space g n) (2 * k) (β one) -
        degreePart (M.space g n) (2 * k) (β' one) =
          f.tqftValue g (Fin.snoc v (T (k + 1) - T' (k + 1))) • κ := by
      refine H.pushforward_unique (h := h) (m := 1)
        (α := degreePart (M.space g (n + 1)) (2 * k + 2 * 1)
            (M.translationTerm T (fun g n => ⇑(F.degreeZero.omega g n)) g n 1 v) -
          degreePart (M.space g (n + 1)) (2 * k + 2 * 1)
            (M.translationTerm T' (fun g n => ⇑(F.degreeZero.omega g n)) g n 1 v))
        (fun y => by
          rw [sub_mul, sub_mul, map_sub, map_sub, isPushforward_degreePart H (hβ one) (2 * k) y,
            isPushforward_degreePart H (hβ' one) (2 * k) y]) fun y => ?_
      let top : Fin 1 → Fin (3 * g + n + 1 - 2) := fun _ => ⟨k + 1, by omega⟩
      have hsum : ∀ S : ℕ → V, degreePart (M.space g (n + 1)) (2 * k + 2 * 1)
          (M.translationTerm S (fun g n => ⇑(F.degreeZero.omega g n)) g n 1 v) =
            f.tqftValue g (Fin.snoc v (S (k + 1))) • M.psiClass (Fin.last n) ^ (k + 1) :=
        fun S => by
        rw [degreePart_translationTerm, Fintype.sum_eq_single top]
        · rw [if_pos (by rw [Fin.sum_univ_one]; simp only [top]; omega),
            H.hasTQFTValues f g (n + 1) (by omega), smul_mul_assoc, one_mul, List.ofFn_succ,
            List.ofFn_zero, List.prod_singleton]
          exact congrArg (fun u => f.tqftValue g u •
            M.psiClass (g := g) (Fin.last n) ^ (k + 1)) (Fin.append_right_eq_snoc v _)
        · intro k' hk'
          refine if_neg fun he => hk' (funext fun j => Fin.ext ?_)
          rw [Fin.sum_univ_one] at he
          rw [Subsingleton.elim j 0]
          show (k' 0 : ℕ) = k + 1
          omega
      rw [hsum, hsum, ← sub_smul, smul_mul_assoc, map_smul, smul_mul_assoc, map_smul, hκ y]
      refine congrArg₂ (· • ·) ?_ rfl
      rw [Frame.tqftValue, Frame.tqftValue, Frame.tqftValue, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, map_sub, Pi.sub_apply]
      ring
    rw [map_smul, map_smul, ← smul_sub, e]
    simp [one]
  · intro m _ hm
    rw [map_smul, map_smul, ← smul_sub, sub_eq_zero.2, smul_zero]
    rcases Nat.eq_zero_or_pos (m : ℕ) with h0 | hpos
    · refine congrArg _ (H.pushforward_unique (hβ m) fun y => ?_)
      rw [hβ' m y, translationTerm_eq_of_eq_zero T T' v h0]
    · refine H.pushforward_unique (isPushforward_degreePart H (hβ m) (2 * k)) ?_
      have h2 : (m : ℕ) ≠ 1 := fun h1 => hm (Fin.ext h1)
      rw [degreePart_translationTerm_congr hT hT' (fun j _ hj => hagree j (by omega)) v]
      exact isPushforward_degreePart H (hβ' m) (2 * k)
  · simp

end StableMappingClass.Recon
