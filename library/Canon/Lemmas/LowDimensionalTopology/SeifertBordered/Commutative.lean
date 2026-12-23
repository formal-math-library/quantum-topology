/-
Commutative bordered Seifert groups.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Small
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Squares
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Translations

/-!
# Commutative bordered Seifert groups

A commutative bordered group of rank two has the annulus without cones as its base: a base that
reverses the fibre has no commutative group, a large one neither, and over a disc every element
has a power among those of the fibre.  Over the annulus the boundary circle and the fibre are a
basis, so any element other than one is carried to a power of the fibre by an automorphism.

## Main results

* `LowDimensionalTopology.SeifertBordered.eq_annulus_of_commute`
* `LowDimensionalTopology.SeifertBordered.exists_automorphism_to_fibre`
-/

open NormalSurfaces.SeifertClass

namespace LowDimensionalTopology.SeifertBordered

/-- **A commutative bordered group of rank two lies over the annulus without cones.** -/
theorem eq_annulus_of_commute {ε : Bool} {g r n : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ}
    (hn : 0 < n) (h₂ : ∀ i, 2 ≤ α i) (hc : ε = false → g ≠ 0)
    (hcomm : ∀ a b : BorderedGroup ε g n α β, Commute a b) {a b : BorderedGroup ε g n α β}
    (hab : ∀ m k : ℤ, a ^ m * b ^ k = 1 → m = 0 ∧ k = 0) :
    ε = true ∧ g = 0 ∧ r = 0 ∧ n = 2 := by
  have hα : ∀ i, α i ≠ 0 := fun i => by linarith [h₂ i]
  have hL : ¬ IsLarge ε g n α := fun hL => by
    obtain ⟨x, y, hxy⟩ := hL.exists_not_commute_sq (β := β)
    exact hxy (hcomm _ _)
  obtain rfl : ε = true := by
    by_contra hε
    rw [Bool.not_eq_true] at hε
    subst hε
    have hg := Nat.pos_of_ne_zero (hc rfl)
    set v : BorderedGroup false g n α β :=
      PresentedGroup.of (some (Sum.inr (⟨0, hg⟩, ()))) with hv
    have h := conj_fibre_bordered v
    rw [(hcomm v fibre).eq, mul_inv_cancel_right, hv, sign_of] at h
    have h0 : (fibre : BorderedGroup false g n α β) ^ (2 : ℤ) = 1 := by
      nth_rewrite 1 [zpow_two, h]
      simp [baseSign]
    exact absurd (fibre_zpow_eq_one hα hn h0) two_ne_zero
  obtain rfl : g = 0 := by
    by_contra hg
    exact hL ⟨hn, h₂, nofun, nofun, fun _ h => absurd h hg, fun _ h => absurd h hg⟩
  have hn1 : n ≠ 1 := by
    rintro rfl
    -- the elements with a power among those of the fibre
    let P : Subgroup (BorderedGroup true 0 1 α β) :=
      { carrier := {x | ∃ N : ℤ, N ≠ 0 ∧ x ^ N ∈ Subgroup.zpowers fibre}
        one_mem' := ⟨1, one_ne_zero, by simp⟩
        mul_mem' := fun {x y} ⟨N, hN, hx⟩ ⟨M, hM, hy⟩ => ⟨N * M, mul_ne_zero hN hM, by
          rw [(hcomm x y).mul_zpow, zpow_mul x, mul_comm N M, zpow_mul y]
          exact mul_mem (zpow_mem hx _) (zpow_mem hy _)⟩
        inv_mem' := fun {x} ⟨N, hN, hx⟩ => ⟨N, hN, by rw [inv_zpow]; exact inv_mem hx⟩ }
    have hcone : ∀ i : Fin r,
        PresentedGroup.of (some (cone (Fin.castAdd 1 i))) ∈ P := fun i => by
      refine ⟨(α i : ℤ), by exact_mod_cast hα i, -β i, ?_⟩
      rw [zpow_natCast]
      simpa [liftWord, coneGen, PresentedGroup.of] using
        (cone_pow_eq (ε := true) (g := 0) (n := 1) (α := α) (β := β) i).symm
    have hper : periph 0 ∈ P := by
      have hbase : FreeGroup.lift
          (fun x => (PresentedGroup.of (some x) : BorderedGroup true 0 1 α β))
          (baseWord true 0 (r + 1)) = 1 := by
        rw [← mk_liftWord_baseWord (ε := true) (g := 0) (n := 1) (α := α) (β := β)]
        exact DFunLike.congr_fun (FreeGroup.ext_hom (FreeGroup.lift _)
          ((PresentedGroup.mk _).comp liftWord) fun _ => by simp [liftWord, PresentedGroup.of]) _
      rw [baseWord_eq, surfaceWord_eq, List.ofFn_succ'] at hbase
      simp only [List.ofFn_zero, List.prod_nil, mul_one, List.concat_eq_append,
        List.prod_append, List.prod_cons, map_mul, map_list_prod, List.map_ofFn] at hbase
      have h1 : (List.ofFn ((FreeGroup.lift
          fun x => (PresentedGroup.of (some x) : BorderedGroup true 0 1 α β)) ∘
            fun i : Fin r => coneGen true 0 (Fin.castSucc i))).prod ∈ P :=
        list_prod_mem fun x hx => by
          obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
          rw [Function.comp_apply, coneGen, FreeGroup.lift_apply_of]
          exact hcone i
      have h2 := eq_inv_of_mul_eq_one_right hbase
      have h3 : periph 0 = FreeGroup.lift
          (fun x => (PresentedGroup.of (some x) : BorderedGroup true 0 1 α β))
            (coneGen true 0 (Fin.last r)) := by
        simp only [periph, coneGen, FreeGroup.lift_apply_of]
        rfl
      rw [h3, h2]
      exact inv_mem h1
    have htop : ∀ x, x ∈ P := fun x => by
      have hx : x ∈ Subgroup.closure
          (Set.range (PresentedGroup.of (rels := borderedRels true 0 1 α β))) := by
        rw [PresentedGroup.closure_range_of]
        trivial
      refine (Subgroup.closure_le P).2 ?_ hx
      rintro _ ⟨_ | i | ⟨k, _⟩, rfl⟩
      · exact ⟨1, one_ne_zero, 1, by simp [fibre]⟩
      · refine Fin.addCases hcone (fun k => ?_) i
        rw [Subsingleton.elim k 0]
        exact hper
      · exact k.elim0
    obtain ⟨N, hN, i, hi⟩ := htop a
    obtain ⟨M, hM, j, hj⟩ := htop b
    have hi' : fibre ^ i = a ^ N := hi
    have hj' : fibre ^ j = b ^ M := hj
    have h0 := hab (N * j) (-(M * i)) (by
      rw [zpow_mul, ← hi', zpow_neg, zpow_mul, ← hj', ← zpow_mul, ← zpow_mul, mul_comm i j,
        mul_inv_cancel])
    obtain rfl : j = 0 := (mul_eq_zero.1 h0.1).resolve_left hN
    exact hM (hab 0 M (by rw [zpow_zero, one_mul, ← hj', zpow_zero])).2
  refine ⟨rfl, rfl, ?_⟩
  by_contra h
  exact hL ⟨hn, h₂, nofun, nofun, fun _ _ => by omega, fun _ _ h1 _ => absurd h1 hn1⟩

variable {α : Fin 0 → ℕ} {β : Fin 0 → ℤ}

/-- **An automorphism carries any class over the annulus to a power of the fibre.** -/
theorem exists_automorphism_to_fibre (hcomm : ∀ a b : BorderedGroup true 0 2 α β, Commute a b)
    (htop : ∀ x, x ∈ (peripheralSubgroup 0 : Subgroup (BorderedGroup true 0 2 α β)))
    {x : BorderedGroup true 0 2 α β} (hx : x ≠ 1) :
    ∃ (A : BorderedGroup true 0 2 α β ≃* BorderedGroup true 0 2 α β) (j : ℤ),
      j ≠ 0 ∧ A x = fibre ^ j := by
  let F : Multiplicative (ℤ × ℤ) →* BorderedGroup true 0 2 α β :=
    { toFun := fun v => periph 0 ^ v.toAdd.1 * fibre ^ v.toAdd.2
      map_one' := by simp
      map_mul' := fun u v => by
        rw [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add, zpow_add,
          ((hcomm (periph 0) fibre).zpow_zpow v.toAdd.1 u.toAdd.2).symm.mul_mul_mul_comm] }
  have hF : Function.Bijective F := by
    refine ⟨(injective_iff_map_eq_one F).2 fun v hv => ?_, fun y => ?_⟩
    · obtain ⟨h1, h2⟩ := periph_fibre_zpow_eq_one (fun i => i.elim0) (.inl le_rfl) hv
      exact Multiplicative.toAdd.injective (Prod.ext h1 h2)
    · obtain ⟨p, q, rfl⟩ := mem_peripheralSubgroup.1 (htop y)
      exact ⟨.ofAdd (p, q), rfl⟩
  let M := MulEquiv.ofBijective F hF
  obtain ⟨⟨a, b⟩, hv⟩ : ∃ v, (M.symm x).toAdd = v := ⟨_, rfl⟩
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h
    refine hx (M.symm.injective ?_)
    rw [map_one, ← toAdd_eq_zero, hv, h.1, h.2]
    rfl
  obtain ⟨d, a', b', u, w, hd, ha, hb, huw⟩ :
      ∃ d a' b' u w : ℤ, d ≠ 0 ∧ a = d * a' ∧ b = d * b' ∧ a' * u + b' * w = 1 := by
    obtain ⟨a', ha⟩ := Int.gcd_dvd_left a b
    obtain ⟨b', hb⟩ := Int.gcd_dvd_right a b
    have hd : (Int.gcd a b : ℤ) ≠ 0 := by
      simpa [Int.gcd_eq_zero_iff, or_iff_not_imp_left] using hab
    refine ⟨Int.gcd a b, a', b', Int.gcdA a b, Int.gcdB a b, hd, ha, hb,
      mul_left_cancel₀ hd ?_⟩
    rw [mul_one, mul_add, ← mul_assoc, ← mul_assoc, ← ha, ← hb]
    exact (Int.gcd_eq_gcd_ab a b).symm
  let L : ℤ × ℤ ≃+ ℤ × ℤ :=
    { toFun := fun v => (b' * v.1 - a' * v.2, u * v.1 + w * v.2)
      invFun := fun v => (w * v.1 + a' * v.2, -u * v.1 + b' * v.2)
      left_inv := fun v => Prod.ext
        (show w * (b' * v.1 - a' * v.2) + a' * (u * v.1 + w * v.2) = v.1 by
          linear_combination v.1 * huw)
        (show -u * (b' * v.1 - a' * v.2) + b' * (u * v.1 + w * v.2) = v.2 by
          linear_combination v.2 * huw)
      right_inv := fun v => Prod.ext
        (show b' * (w * v.1 + a' * v.2) - a' * (-u * v.1 + b' * v.2) = v.1 by
          linear_combination v.1 * huw)
        (show u * (w * v.1 + a' * v.2) + w * (-u * v.1 + b' * v.2) = v.2 by
          linear_combination v.2 * huw)
      map_add' := fun p q => Prod.ext (by simp; ring) (by simp; ring) }
  refine ⟨M.symm.trans (L.toMultiplicative.trans M), d, hd, ?_⟩
  have hL : L (a, b) = (0, d) := Prod.ext (show b' * a - a' * b = 0 by rw [ha, hb]; ring)
    (show u * a + w * b = d by rw [ha, hb]; linear_combination d * huw)
  show F (.ofAdd (L (M.symm x).toAdd)) = _
  rw [hv, hL]
  simp [F]

end LowDimensionalTopology.SeifertBordered
