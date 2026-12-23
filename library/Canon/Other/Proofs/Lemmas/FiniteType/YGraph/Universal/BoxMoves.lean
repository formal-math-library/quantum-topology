import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.BoxJacobi

/-!
# Boxes renumbered, turned and moved to rings

Modulo the next step of the filtration the value of a braid with boxes does not see the order of the
boxes, nor the positions of a box turned cyclically; exchanging two positions of a box changes its
sign, and the leg of a box at a position may be moved to a new ring with a meridian along that
position.

## Main results

* `Canon.BraidGroup.boxValue_turn`, `Canon.BraidGroup.boxValue_swap`
* `Canon.BraidGroup.boxValue_ring`
* `Canon.BraidGroup.boxValue_ring_aux`: the move for any insertion at the last place.
-/

noncomputable section

namespace Canon

open scoped commutatorElement

namespace BraidGroup

open MonoidAlgebra

variable {m n : ℕ}

/-- A box turned cyclically is the same modulo weight two. -/
theorem tripleBox_mul_inv_turn_mem {a b c : Fin m} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    tripleBox a b c * (tripleBox c a b)⁻¹ ∈ pureSeries m 2 := by
  set g := chosenBand a b
  set k := chosenBand b c
  set h := chosenBand a c
  have hg : IsBand a b g := isBand_chosenBand hab
  have hh : IsBand a c h := isBand_chosenBand hac
  have h₁ := coe_mem_pureSeries (r := 2)
    (hg.commutatorElement_mul_mem hh (isBand_chosenBand hbc) hac hbc)
  have h₂ := commutatorElement_mul_tripleBox_inv_mem hh.symm hg
  have := mul_mem ((normal_pureSeries m 2).mem_comm h₁) h₂
  convert this using 1
  simp only [tripleBox, g, h, commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv]
  group

/-- A box turned any number of times is the same modulo weight two. -/
theorem tripleBox_mul_inv_add_mem {t : Fin 3 → Fin m} (ht : Function.Injective t) (r : Fin 3) :
    tripleBox (t r) (t (1 + r)) (t (2 + r)) * (tripleBox (t 0) (t 1) (t 2))⁻¹ ∈
      pureSeries m 2 := by
  have h : ∀ i j : Fin 3, i ≠ j → t i ≠ t j := fun i j hij e => hij (ht e)
  fin_cases r
  · simp
  · show tripleBox (t 1) (t (1 + 1)) (t (2 + 1)) * _ ∈ _
    rw [show (1 + 1 : Fin 3) = 2 from rfl, show (2 + 1 : Fin 3) = 0 from rfl]
    exact tripleBox_mul_inv_turn_mem (h 1 2 (by decide)) (h 1 0 (by decide)) (h 2 0 (by decide))
  · show tripleBox (t 2) (t (1 + 2)) (t (2 + 2)) * _ ∈ _
    rw [show (1 + 2 : Fin 3) = 0 from rfl, show (2 + 2 : Fin 3) = 1 from rfl]
    have := inv_mem (tripleBox_mul_inv_turn_mem (h 0 1 (by decide)) (h 0 2 (by decide))
      (h 1 2 (by decide)))
    simpa using this

/-- Braids congruent to the boxes, in any order, give the value. -/
theorem boxValue_eq_mk_of_perm (hF : RespectsWeight) (φ : Fin m → ℤ) (β : BraidGroup m)
    (t : Fin n → Fin 3 → Fin m) (x : Fin n → BraidGroup m)
    (hx : ∀ i, x i * (tripleBox (t i 0) (t i 1) (t i 2))⁻¹ ∈ pureSeries m 2)
    {l : List (BraidGroup m)} (hl : l.Perm (List.ofFn x)) :
    boxValue φ β t =
      Submodule.Quotient.mk (classMap m φ (of ℚ _ β * augmentationProd ℚ l)) := by
  have h1 : ∀ y ∈ l, y ∈ pureSeries m 1 := fun y hy => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (hl.mem_iff.1 hy)
    simpa using mul_mem (pureSeries_antitone m one_le_two (hx i))
      (tripleBox_mem (t i 0) (t i 1) (t i 2))
  have h := augmentationProd_sub_mem_of_perm (R := ℚ) (N := pureSeries m)
    (fun a ha b hb => commutator_pureSeries_one ha hb) hl h1
  rw [hl.length_eq, List.length_ofFn] at h
  have h0 := mk_classMap_eq_zero hF φ β h
  rw [mul_sub, map_sub, Submodule.Quotient.mk_sub, sub_eq_zero] at h0
  rw [boxValue_eq_mk hF φ β t x hx, h0]

/-- The value sees neither the order of the boxes nor a cyclic turn of a box. -/
theorem boxValue_turn (hF : RespectsWeight) (φ : Fin m → ℤ) (β : BraidGroup m)
    (t : Fin n → Fin 3 → Fin m) (ht : ∀ i, Function.Injective (t i)) (σ : Equiv.Perm (Fin n))
    (r : Fin n → Fin 3) :
    boxValue φ β (fun i k => t (σ i) (k + r i)) = boxValue φ β t := by
  symm
  rw [boxValue_eq_mk_of_perm hF φ β t
    (fun j => tripleBox (t j (r (σ.symm j))) (t j (1 + r (σ.symm j))) (t j (2 + r (σ.symm j))))
    (fun j => tripleBox_mul_inv_add_mem (ht j) _)
    (Equiv.Perm.ofFn_comp_perm σ _)]
  simp [boxValue, Function.comp_def, zero_add]

/-- A family of insertions whose last one moves to a ring carries the value along. -/
theorem boxValue_ring_aux (hF : RespectsWeight) {φ : Fin m → ℤ} {β : BraidGroup m}
    (t : Fin (n + 1) → Fin 3 → Fin m)
    (ht : ∀ i, Function.Injective (t i)) {A M : BraidGroup (m + 2)} {x : BraidGroup m}
    {x' : BraidGroup (m + 2)} (hM : toPerm M = 1) (hA : A * M⁻¹ ∈ pureSeries (m + 2) 1)
    (hcl : ∀ X, closureClass (inclusion (Nat.le_add_right m 2) X * A)
        (Fin.snoc (Fin.snoc φ 0) 0) = closureClass X φ ∧
      closureClass (inclusion (Nat.le_add_right m 2) X * A * x') (Fin.snoc (Fin.snoc φ 0) 0) =
        closureClass (X * x) φ) {v : Fin 3 → Fin (m + 2)}
    (hx' : x' * (tripleBox (v 0) (v 1) (v 2))⁻¹ ∈ pureSeries (m + 2) 2) :
    (Submodule.Quotient.mk (classMap m φ (of ℚ _ β * augmentationProd ℚ (List.ofFn
        fun i : Fin n => tripleBox (t i.castSucc 0) (t i.castSucc 1) (t i.castSucc 2)) *
          (of ℚ _ x - 1))) : YGraphQuotient (n + 1)) =
      boxValue (Fin.snoc (Fin.snoc φ 0) 0) (inclusion (Nat.le_add_right m 2) β * M)
        (Function.update (fun i k => Fin.castLE (Nat.le_add_right m 2) (t i k))
            (Fin.last n) v) := by
  set I := inclusion (Nat.le_add_right m 2)
  set φ' : Fin (m + 2) → ℤ := Fin.snoc (Fin.snoc φ 0) 0
  have hQ : ∀ s : MonoidAlgebra ℚ (BraidGroup m),
      classMap m φ (s * (of ℚ _ x - 1)) = classMap (m + 2) φ'
        (MonoidAlgebra.mapDomainRingHom ℚ I s * of ℚ _ A * (of ℚ _ x' - 1)) := by
    intro s
    induction s using MonoidAlgebra.induction_on with
    | of y =>
      rw [show MonoidAlgebra.mapDomainRingHom ℚ I (of ℚ _ y) = of ℚ _ (I y) by simp [of_apply],
        mul_sub, mul_one, mul_sub, mul_one, map_sub, map_sub, ← map_mul, ← map_mul, ← map_mul,
        classMap_of, classMap_of, classMap_of, classMap_of, (hcl y).1, (hcl y).2]
    | add a b ha hb => simp only [add_mul, map_add, ha, hb]
    | smul r a ha =>
      rw [smul_mul_assoc, map_smul, ha, show MonoidAlgebra.mapDomainRingHom ℚ I (r • a) =
        r • MonoidAlgebra.mapDomainRingHom ℚ I a from
          map_smul (MonoidAlgebra.mapDomainLinearMap ℚ ℚ I) r a, smul_mul_assoc, smul_mul_assoc,
        map_smul]
  set t' := Function.update (fun i k => Fin.castLE (Nat.le_add_right m 2) (t i k)) (Fin.last n) v
    with ht'
  set l := List.ofFn fun i : Fin n =>
    tripleBox (t i.castSucc 0) (t i.castSucc 1) (t i.castSucc 2) with hl
  have hconj := of_mul_augmentationProd_mul_of A⁻¹ (l.map I)
  rw [inv_inv, List.map_map] at hconj
  have hI : MonoidAlgebra.mapDomainRingHom ℚ I (augmentationProd ℚ l) * of ℚ _ A =
      of ℚ _ A * augmentationProd ℚ (l.map ((fun y => A⁻¹ * y * A) ∘ I)) := by
    rw [← hconj, ← mul_assoc, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul,
      mapDomain_augmentationProd]
  rw [hQ, map_mul (MonoidAlgebra.mapDomainRingHom ℚ I),
    show MonoidAlgebra.mapDomainRingHom ℚ I (of ℚ _ β) = of ℚ _ (I β) by simp [of_apply],
    mul_assoc (of ℚ _ (I β)), hI, hl, List.map_ofFn]
  -- the braid changes by a commutator
  have hIA : I β * A = I β * M * (M⁻¹ * (A * M⁻¹) * M) := by group
  have hk : M⁻¹ * (A * M⁻¹) * M ∈ pureSeries (m + 2) 1 := by
    have := (normal_pureSeries (m + 2) 1).conj_mem _ hA M⁻¹
    rwa [inv_inv] at this
  have hAp : toPerm A = 1 := by
    have h := MonoidHom.mem_ker.1 (pureSeries_le_pure (m + 2) 1 hA)
    rwa [map_mul, map_inv, hM, inv_one, mul_one] at h
  have hbox : ∀ i : Fin n, A⁻¹ * I (tripleBox (t i.castSucc 0) (t i.castSucc 1) (t i.castSucc 2)) *
      A * (tripleBox (t' i.castSucc 0) (t' i.castSucc 1) (t' i.castSucc 2))⁻¹ ∈
        pureSeries (m + 2) 2 := fun i => by
    have h₁ : t i.castSucc 0 ≠ t i.castSucc 1 := (ht _).ne (by simp)
    have h₂ : t i.castSucc 1 ≠ t i.castSucc 2 := (ht _).ne (by simp)
    have hconj := conj_tripleBox_mul_inv_mem
      (fun e => h₁ (Fin.castLE_injective (Nat.le_add_right m 2) e))
      (fun e => h₂ (Fin.castLE_injective (Nat.le_add_right m 2) e)) A⁻¹
    rw [map_inv, hAp, inv_one] at hconj
    simp only [Equiv.Perm.one_apply] at hconj
    have := mul_mem ((normal_pureSeries (m + 2) 2).conj_mem _
      (inclusion_tripleBox_mul_inv_mem h₁ h₂) A⁻¹) hconj
    rw [ht', Function.update_of_ne (Fin.castSucc_ne_last i)]
    convert this using 1
    simp only [I]
    group
  rw [← boxValue_mul hF φ' (I β * M) t' hk, ← hIA,
    boxValue_eq_mk hF φ' (I β * A) t' (Fin.snoc (fun i : Fin n => A⁻¹ *
      I (tripleBox (t i.castSucc 0) (t i.castSucc 1) (t i.castSucc 2)) * A) x') fun i => ?_]
  · rw [List.ofFn_succ', List.concat_eq_append, augmentationProd_append, Fin.snoc_last]
    simp only [Fin.snoc_castSucc, Function.comp_def, map_mul, mul_assoc, augmentationProd_cons,
      show augmentationProd ℚ ([] : List (BraidGroup (m + 2))) = 1 from rfl, mul_one]
  · induction i using Fin.lastCases with
    | last => simpa [ht'] using hx'
    | cast i => simpa using hbox i

/-- Legs with one of them moved to the last new position are still distinct in each box. -/
theorem injective_update_castLE (T : Fin n × Fin 3 → Fin m)
    (ht : ∀ i, Function.Injective fun k => T (i, k)) (s : Fin n × Fin 3) (j : Fin n) :
    Function.Injective fun l => Function.update (Fin.castLE (Nat.le_add_right m 2) ∘ T) s
      (Fin.last (m + 1)) (j, l) := fun a b e => by
  by_contra hab
  by_cases ha : (j, a) = s <;> by_cases hb : (j, b) = s
  · exact hab (congrArg Prod.snd (ha.trans hb.symm))
  all_goals simp [ha, hb, Fin.ext_iff] at e
  · omega
  · omega
  · exact hab (ht j (Fin.ext e))

/-- The first leg of a box moved to a new ring. -/
theorem boxValue_ring_zero (hF : RespectsWeight) (hring : HasRings m) (φ : Fin m → ℤ)
    (β : BraidGroup m) (T : Fin n × Fin 3 → Fin m)
    (ht : ∀ i, Function.Injective fun k => T (i, k)) (i : Fin n) :
    boxValue φ β (fun i k => T (i, k)) = boxValue (Fin.snoc (Fin.snoc φ 0) 0)
      (inclusion (Nat.le_add_right m 2) β * meridianRing (T (i, 0)))
      (fun j k => Function.update (Fin.castLE (Nat.le_add_right m 2) ∘ T) (i, 0)
        (Fin.last (m + 1)) (j, k)) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  set π := Equiv.swap (Fin.last N) i with hπ
  obtain ⟨A, x, x', hA, hx, hx', hcl⟩ := hring (T (i, 0)) (T (i, 1)) (T (i, 2))
    ((ht i).ne (show (0 : Fin 3) ≠ 1 by simp)) ((ht i).ne (show (0 : Fin 3) ≠ 2 by simp))
    ((ht i).ne (show (1 : Fin 3) ≠ 2 by simp))
  rw [← boxValue_turn hF φ β _ ht π 0,
    ← boxValue_turn hF _ _ _ (injective_update_castLE T ht (i, 0)) π 0]
  simp only [Pi.zero_apply, add_zero]
  rw [show (fun j k => Function.update (Fin.castLE (Nat.le_add_right m 2) ∘ T) (i, 0)
      (Fin.last (m + 1)) (π j, k)) = Function.update
        (fun j k => Fin.castLE (Nat.le_add_right m 2) (T (π j, k))) (Fin.last N)
          ![Fin.last (m + 1), Fin.castLE (Nat.le_add_right m 2) (T (i, 1)),
            Fin.castLE (Nat.le_add_right m 2) (T (i, 2))] by
    funext j k
    rcases eq_or_ne j (Fin.last N) with rfl | hj
    · fin_cases k <;> simp [hπ]
    · have : π j ≠ i := fun e => hj (π.injective (e.trans (Equiv.swap_apply_left _ _).symm))
      simp [Function.update_of_ne hj, this],
    ← boxValue_ring_aux hF (fun j k => T (π j, k)) (fun j => ht (π j))
      (M := meridianRing (T (i, 0))) (MonoidHom.mem_ker.1 (SetLike.coe_mem _)) hA (hcl φ)
      (x' := x') (by simpa using hx'),
    boxValue_eq_mk hF φ β (fun j k => T (π j, k)) (Fin.snoc (fun j : Fin N =>
      tripleBox (T (π j.castSucc, 0)) (T (π j.castSucc, 1)) (T (π j.castSucc, 2))) x) fun j => ?_]
  · rw [List.ofFn_succ', List.concat_eq_append, augmentationProd_append, Fin.snoc_last]
    simp only [Fin.snoc_castSucc, mul_assoc, augmentationProd_cons,
      show augmentationProd ℚ ([] : List (BraidGroup m)) = 1 from rfl, mul_one]
  · induction j using Fin.lastCases with
    | last => simpa [hπ] using hx
    | cast j => simp [one_mem]

/-- A leg of a box moved to a new ring with a meridian along the position of the leg. -/
theorem boxValue_ring (hF : RespectsWeight) (hring : HasRings m) (φ : Fin m → ℤ)
    (β : BraidGroup m) (T : Fin n × Fin 3 → Fin m)
    (ht : ∀ i, Function.Injective fun k => T (i, k)) (s : Fin n × Fin 3) :
    boxValue φ β (fun i k => T (i, k)) = boxValue (Fin.snoc (Fin.snoc φ 0) 0)
      (inclusion (Nat.le_add_right m 2) β * meridianRing (T s))
      (fun i k => Function.update (Fin.castLE (Nat.le_add_right m 2) ∘ T) s
        (Fin.last (m + 1)) (i, k)) := by
  obtain ⟨i, k⟩ := s
  set r : Fin n → Fin 3 := Function.update 0 i k with hr
  set T₁ : Fin n × Fin 3 → Fin m := fun u => T (u.1, u.2 + r u.1)
  set T' := Function.update (Fin.castLE (Nat.le_add_right m 2) ∘ T) (i, k) (Fin.last (m + 1))
  have hT' : ∀ j, Function.Injective fun l => T' (j, l) := injective_update_castLE T ht (i, k)
  have h₁ := boxValue_ring_zero hF hring φ β T₁
    (fun j a b e => add_right_cancel (ht j e)) i
  rw [show boxValue φ β (fun j l => T₁ (j, l)) = boxValue φ β (fun j l => T (j, l)) from
    boxValue_turn hF φ β (fun j l => T (j, l)) ht 1 r] at h₁
  rw [h₁, show T₁ (i, 0) = T (i, k) by simp [T₁, hr]]
  rw [← boxValue_turn hF _ _ (fun j l => T' (j, l)) hT' 1 r]
  congr 1
  funext j l
  simp only [T', T₁, Function.update_apply, Function.comp_apply, Equiv.Perm.one_apply,
    Prod.mk.injEq]
  rcases eq_or_ne j i with rfl | hj
  · simp [hr, add_eq_right]
  · simp [hj]

/-- A box with its last two positions exchanged is the inverse box modulo weight two. -/
theorem tripleBox_mul_tripleBox_swap_mem {a b c : Fin m} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    tripleBox a b c * tripleBox a c b ∈ pureSeries m 2 := by
  have hg := isBand_chosenBand hab
  have hh := isBand_chosenBand hac
  have h₁ := coe_mem_pureSeries (r := 2)
    (hg.commutatorElement_mul_mem hh (isBand_chosenBand hbc) hac hbc)
  have h₂ := commutatorElement_mul_tripleBox_inv_mem hg.symm hh
  have h₃ := tripleBox_mul_inv_turn_mem hac hab hbc.symm
  refine (normal_pureSeries m 2).mem_comm ?_
  convert mul_mem (mul_mem h₃ (inv_mem h₂)) h₁ using 1
  simp only [tripleBox, commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv]
  group

/-- Exchanging two positions of one box changes the sign. -/
theorem boxValue_swap (hF : RespectsWeight) (φ : Fin m → ℤ) (β : BraidGroup m)
    (t : Fin n → Fin 3 → Fin m) (ht : ∀ i, Function.Injective (t i)) (w : Fin n) :
    boxValue φ β (Function.update t w (t w ∘ Equiv.swap 1 2)) = -boxValue φ β t := by
  set x := fun i => tripleBox (t i 0) (t i 1) (t i 2)
  set y := tripleBox (t w 0) (t w 2) (t w 1)
  set o := ((List.finRange n).erase w).map x
  have hperm : ∀ g : Fin n → BraidGroup m, (∀ j, j ≠ w → g j = x j) →
      (o ++ [g w]).Perm (List.ofFn g) := fun g hg => by
    rw [List.ofFn_eq_map, show o = ((List.finRange n).erase w).map g from
      List.map_congr_left fun j hj => (hg j ((List.nodup_finRange n).mem_erase_iff.1 hj).1).symm]
    refine (List.perm_append_singleton _ _).trans ?_
    exact ((List.perm_cons_erase (List.mem_finRange w)).map g).symm
  rw [eq_neg_iff_add_eq_zero, boxValue_eq_mk_of_perm hF φ β _ (Function.update x w y) (fun j => ?_)
      (hperm _ fun j hj => Function.update_of_ne hj _ _),
    boxValue_eq_mk_of_perm hF φ β t x (fun j => by simp [x, one_mem]) (hperm x fun _ _ => rfl),
    Function.update_self, ← Submodule.Quotient.mk_add, ← map_add, ← mul_add]
  · refine mk_classMap_eq_zero hF φ β ?_
    have h₁ : ∀ z ∈ o, z ∈ pureSeries m 1 := fun z hz => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hz
      exact tripleBox_mem _ _ _
    have hlen : o.length + 1 = n := by
      simp [o, List.length_erase_of_mem (List.mem_finRange w)]
      have := w.isLt
      omega
    have hxy : x w * y ∈ pureSeries m 2 :=
      tripleBox_mul_tripleBox_swap_mem (fun e => by simpa using ht w e)
        (fun e => by simpa using ht w e) fun e => by simpa using ht w e
    have hadd := augmentationProd_mul_sub_mem (R := ℚ) (N := pureSeries m) (l₂ := []) h₁
      (by simp) (tripleBox_mem (t w 0) (t w 1) (t w 2)) (tripleBox_mem (t w 0) (t w 2) (t w 1))
    have htwo := augmentationProd_mem_of_two (R := ℚ) (N := pureSeries m) (l₂ := []) h₁
      (by simp) hxy
    have := sub_mem htwo hadd
    simp only [List.length_nil, add_zero] at this
    rw [sub_sub_cancel, show o.length + 2 = n + 1 by omega] at this
    rw [add_comm (augmentationProd ℚ (o ++ [y]))]
    exact this
  · rcases eq_or_ne j w with rfl | hj
    · simp [y, Equiv.swap_apply_of_ne_of_ne]
    · simp [Function.update_of_ne hj, x, one_mem]

end BraidGroup

end Canon
