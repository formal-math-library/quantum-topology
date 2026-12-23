import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.BraidCalculus.Block
import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.BraidCalculus.LeafLoop
import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.BraidCalculus.MeridianStep

/-!
# A leaf crosses every strand freely

Up to units only the exponent sums of the loop of a leaf count, whether it runs around strands of
the support of the deep braid or not: these leave the support for meridians of their own.

## Main results

* `Canon.BraidGroup.SurgeryValuation.Negligible.val_markedLoop_congr`
-/

noncomputable section

namespace Canon.BraidGroup

variable {r s n N : ℕ}

/-- A loop around later strands only is a shifted one. -/
theorem lift_lastLoop_map_natAdd (h : r + s = N) (y : FreeGroup (Fin s)) :
    FreeGroup.lift (lastLoop N) (FreeGroup.map (fun a => Fin.cast h (Fin.natAdd r a)) y) =
      shift r (show r + (s + 1) ≤ N + 1 by omega) (FreeGroup.lift (lastLoop s) y) := by
  subst h
  refine DFunLike.congr_fun
    (f := (FreeGroup.lift (lastLoop (r + s))).comp (FreeGroup.map fun a => Fin.natAdd r a))
    (g := (shift r (show r + (s + 1) ≤ r + s + 1 by omega)).comp (FreeGroup.lift (lastLoop s)))
    (FreeGroup.ext_hom _ _ fun a => ?_) y
  simp only [MonoidHom.comp_apply, FreeGroup.map.of, FreeGroup.lift_apply_of]
  exact (shift_lastLoop a).symm

/-- A homomorphism to an abelian group only sees the exponent sums. -/
theorem map_eq_map_of_loopExponent_eq {A : Type*} [CommGroup A] (g : FreeGroup (Fin n) →* A)
    {y y' : FreeGroup (Fin n)} (h : loopExponent y = loopExponent y') : g y = g y' := by
  let Φ : Multiplicative (Fin n → ℤ) →* A :=
    { toFun := fun l => ∏ i, g (FreeGroup.of i) ^ l.toAdd i
      map_one' := by simp
      map_mul' := fun a b => by simp [zpow_add, Finset.prod_mul_distrib] }
  have hΦ : g = Φ.comp loopExponent := FreeGroup.ext_hom _ _ fun i => by
    simp [Φ, loopExponent_of, Pi.single_apply, Finset.prod_ite_eq']
  rw [hΦ, MonoidHom.comp_apply, MonoidHom.comp_apply, h]

namespace SurgeryValuation

variable {K k : ℕ} {Q : Type*} [CommMonoidWithZero Q] {V : SurgeryValuation K Q}

/-- Pure factors before a deep one change places up to units. -/
theorem Negligible.swap (hV : V.Negligible (k + 1)) {A B c : BraidGroup n} (hB : toPerm B = 1)
    (hc : c ∈ (pureBraidGroup n).lowerCentralSeries k) (φ : Fin n → ℤ) :
    Associated (V.val (A * B * c) φ) (V.val (B * A * c) φ) := by
  have h := hV.comm A 1 hc (MonoidHom.mem_ker.2 hB) φ
  rw [mul_one, mul_one, V.val_mul_comm_pure hB (A * c) φ, ← mul_assoc] at h
  exact h.symm

private theorem Negligible.val_markedLoop_congr_aux (hV : V.Negligible (k + 1)) :
    ∀ (t : ℕ) {N r s : ℕ} (h : r + s = N) (M : Finset (Fin s)), M.card = t →
      ∀ {W : BraidGroup N}, toPerm W = 1 → ∀ {y y' : FreeGroup (Fin s)},
        loopExponent y = loopExponent y' → ∀ {S : Finset (Fin (N + 2))} {c : BraidGroup (N + 2)},
          (∀ x ∈ S, (x : ℕ) < r ∨ (x : ℕ) = N + 1 ∨ ∃ b ∈ M, (x : ℕ) = r + (b : ℕ)) →
            c ∈ supported k S → ∀ φ : Fin (N + 2) → ℤ, φ (Fin.last (N + 1)) = 0 →
              Associated
                (V.val (inclusion (N + 1).le_succ (inclusion N.le_succ W *
                    FreeGroup.lift (lastLoop N)
                      (FreeGroup.map (fun a => Fin.cast h (Fin.natAdd r a)) y)) *
                  natGen (N + 2) N ^ 2 * c) φ)
                (V.val (inclusion (N + 1).le_succ (inclusion N.le_succ W *
                    FreeGroup.lift (lastLoop N)
                      (FreeGroup.map (fun a => Fin.cast h (Fin.natAdd r a)) y')) *
                  natGen (N + 2) N ^ 2 * c) φ)
  | 0, N, r, s, h, M, hM, W, hW, y, y', hy, S, c, hS, hc, φ, hφ => by
    subst h
    refine hV.val_leafLoop_congr (MonoidHom.mem_ker.2 hW)
      (map_eq_map_of_loopExponent_eq Abelianization.of hy) (fun x hx => ?_) hc φ (Or.inr hφ)
    rcases hS x hx with hh | hh | ⟨b, hb, -⟩
    · exact Or.inl hh
    · exact Or.inr (Fin.ext hh)
    · simp [Finset.card_eq_zero.1 hM] at hb
  | t + 1, N, r, s, h, M, hM, W, hW, y, y', hy, S, c, hS, hc, φ, hφ => by
    classical
    obtain ⟨b, hb⟩ := Finset.card_pos.1 (by omega : 0 < M.card)
    have hbs := b.2
    set p₀ : Fin N := ⟨r + b, by omega⟩
    obtain ⟨c', hc', hstep⟩ := hV.exists_meridian (n := N + 1) hc (p₀.castLE (N.le_add_right 2))
    set G := pairToLast (N + 2) 0 r with hG
    set W' := (pairToLast N 0 r)⁻¹ * (inclusion (N + 1).le_succ (lastLoop N p₀)⁻¹ *
        natGen (N + 2) N ^ 2) * pairToLast N 0 r *
      ((pairToLast N 0 r)⁻¹ * inclusion (N.le_add_right 2) W * pairToLast N 0 r) with hW'
    have hW'p : toPerm W' = 1 := by
      have hL : toPerm (inclusion (N + 1).le_succ (lastLoop N p₀)) = 1 :=
        toPerm_inclusion _ _ (by
          rw [show lastLoop N p₀ = FreeGroup.lift (lastLoop N) (FreeGroup.of p₀) by simp,
            toPerm_lift_lastLoop])
      simp [hW', hL, toPerm_inclusion _ W hW]
    set φ' : Fin (N + 4) → ℤ := Fin.snoc (Fin.snoc φ 0) 0 ∘ toPerm G with hφ'
    have hr : r < N + 3 := by omega
    obtain ⟨hG₁, hG₂, hG₃⟩ := toPerm_pairToLast (n := N + 2) 0 ⟨r, hr⟩
    rw [Fin.val_zero, ← hG] at hG₁ hG₂ hG₃
    have hval : ∀ x : Fin (N + 2), toPerm G⁻¹ x.castSucc.castSucc =
        (⟨if (x : ℕ) < r then x + 1 else x + 2, by split_ifs <;> omega⟩ : Fin (N + 4)) :=
      fun x => by
      rw [map_inv, Equiv.Perm.inv_eq_iff_eq, eq_comm, ← hG₃]
      congr 1
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_zero, Nat.not_lt_zero,
        if_false]
      split_ifs <;> simp_all [Fin.ext_iff]
    -- one step for either word
    have key : ∀ z : FreeGroup (Fin s), Associated
        (V.val (inclusion (N + 1).le_succ (inclusion N.le_succ W * FreeGroup.lift (lastLoop N)
            (FreeGroup.map (fun a => Fin.cast h (Fin.natAdd r a)) z)) *
          natGen (N + 2) N ^ 2 * c) φ)
        (V.val (inclusion (N + 3).le_succ (inclusion (N + 2).le_succ W' *
            FreeGroup.lift (lastLoop (N + 2))
              (FreeGroup.map (fun a => Fin.cast (show r + 1 + (s + 1) = N + 2 by omega)
                (Fin.natAdd (r + 1) a)) (FreeGroup.map Fin.succ z))) *
          natGen (N + 4) (N + 2) ^ 2 * (G⁻¹ * c' * G)) φ') := fun z => by
      set Z := inclusion (s + 1).le_succ (FreeGroup.lift (lastLoop s) z) * natGen (s + 2) s ^ 2
      have hZ₀ : inclusion (N + 1).le_succ (FreeGroup.lift (lastLoop N)
            (FreeGroup.map (fun a => Fin.cast h (Fin.natAdd r a)) z)) * natGen (N + 2) N ^ 2 =
          shift r (show r + (s + 2) ≤ N + 2 by omega) Z := by
        rw [lift_lastLoop_map_natAdd h, map_mul, map_pow, shift_natGen _ (by omega),
          inclusion_shift_eq, h, shift_inclusion_comm (b := N + 1) _ _ (by omega) (N + 1).le_succ,
          inclusion_shift_eq]
      set W₀ := inclusion (N + 1).le_succ (inclusion N.le_succ W * FreeGroup.lift (lastLoop N)
        (FreeGroup.map (fun a => Fin.cast h (Fin.natAdd r a)) z)) * natGen (N + 2) N ^ 2
      have hW₀ : toPerm W₀ = 1 := by
        simp only [W₀, map_mul, toPerm_natGen_sq, mul_one]
        rw [toPerm_inclusion _ _ (toPerm_inclusion _ W hW),
          toPerm_inclusion _ _ (toPerm_lift_lastLoop _), one_mul]
      have hWW : W₀ = inclusion (N.le_add_right 2) W *
          shift r (show r + (s + 2) ≤ N + 2 by omega) Z := by
        rw [← hZ₀]
        simp only [W₀, map_mul, inclusion_inclusion, mul_assoc]
      clear_value W₀
      set L := lastLoop (N + 2) (p₀.castLE (N.le_add_right 2))
      have hB : toPerm (inclusion (N + 3).le_succ L⁻¹ * natGen (N + 4) (N + 2) ^ 2) = 1 := by
        rw [map_mul, toPerm_natGen_sq, mul_one, toPerm_inclusion _ _ (by
          rw [map_inv, show L = FreeGroup.lift (lastLoop (N + 2)) (FreeGroup.of _) from
            FreeGroup.lift_apply_of.symm, toPerm_lift_lastLoop, inv_one])]
      refine (hstep W₀ hW₀ φ).trans ?_
      rw [map_mul, inclusion_inclusion, mul_assoc _ (inclusion _ L⁻¹)]
      refine (hV.swap hB (supported_le k _ hc') _).trans ?_
      rw [← V.val_conj _ G]
      refine Associated.of_eq (congrArg₂ V.val ?_ rfl)
      have hT : G⁻¹ * inclusion (show N + 2 ≤ N + 4 by omega)
            (shift r (show r + (s + 2) ≤ N + 2 by omega) Z) * G =
          shift (r + 2) (show r + 2 + (s + 2) ≤ N + 4 by omega) Z := by
        have h₁ := conj_toLast_shift (N := N + 2) (le_refl r) (show r + (s + 2) ≤ N + 2 by omega) Z
        have h₂ := conj_toLast_shift (N := N + 3) (Nat.zero_le (r + 1))
          (show r + 1 + (s + 2) ≤ N + 3 by omega) Z
        rw [hG, pairToLast, ← inclusion_inclusion (N + 2).le_succ (N + 3).le_succ, ← h₁, map_mul,
          map_mul, map_inv, ← h₂]
        group
      have hZ₁ : shift (r + 2) (show r + 2 + (s + 2) ≤ N + 4 by omega) Z =
          inclusion (N + 3).le_succ (FreeGroup.lift (lastLoop (N + 2))
            (FreeGroup.map (fun a => Fin.cast (show r + 1 + (s + 1) = N + 2 by omega)
              (Fin.natAdd (r + 1) a)) (FreeGroup.map Fin.succ z))) *
            natGen (N + 4) (N + 2) ^ 2 := by
        rw [lift_lastLoop_map_natAdd,
          show (Fin.succ : Fin s → Fin (s + 1)) =
            fun a => Fin.cast (Nat.add_comm 1 s) (Fin.natAdd 1 a) from
            funext fun a => Fin.ext (by simp),
          lift_lastLoop_map_natAdd (Nat.add_comm 1 s), shift_shift_one, inclusion_shift_eq,
          map_mul, map_pow, shift_natGen _ (by omega),
          shift_inclusion_comm (b := N + 3) _ _ (by omega) (N + 3).le_succ, inclusion_shift_eq,
          show r + 2 + s = N + 2 by omega]
      rw [map_mul (inclusion (N + 3).le_succ), inclusion_inclusion, hW', map_mul, hWW, map_mul,
        inclusion_loop_meridianPair (by omega) (by omega) (N.le_add_right 2),
        inclusion_conj_pairToLast (by omega) (by omega) (N.le_add_right 2), ← hG,
        inclusion_inclusion]
      rw [mul_assoc _ (inclusion (N + 3).le_succ (FreeGroup.lift (lastLoop (N + 2)) _)), ← hZ₁,
        ← hT]
      simp only [L]
      group
    have hc'' := conj_mem_supported G⁻¹ hc'
    rw [inv_inv] at hc''
    refine (key y).trans ((Negligible.val_markedLoop_congr_aux hV t
      (show r + 1 + (s + 1) = N + 2 by omega) ((M.erase b).map (Fin.succEmb s)) ?_ hW'p ?_ ?_
      hc'' φ' ?_).trans (key y').symm)
    · rw [Finset.card_map, Finset.card_erase_of_mem hb]
      omega
    · exact map_eq_map_of_loopExponent_eq (loopExponent.comp (FreeGroup.map Fin.succ)) hy
    · intro x hx
      simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hx
      obtain ⟨x, hx, rfl⟩ := hx
      simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_erase, Fin.castLEEmb_apply] at hx
      rcases hx with rfl | ⟨q, ⟨hqp, hq⟩, rfl⟩
      · left
        rw [map_inv, Equiv.Perm.inv_eq_iff_eq.2 hG₁.symm]
        simp
      · rw [show Fin.castLE _ q = q.castSucc.castSucc from rfl, hval]
        rcases hS q hq with hlt | hlast | ⟨e, he, hqe⟩
        · left; simp [hlt]
        · right; left; simp [show ¬(q : ℕ) < r by omega]; omega
        · right; right
          refine ⟨e.succ, Finset.mem_map_of_mem _ (Finset.mem_erase.2 ⟨fun hh => hqp (Fin.ext ?_),
            he⟩), ?_⟩
          · simp [p₀, hh ▸ hqe]
          · simp [show ¬(q : ℕ) < r by omega]; omega
    · rw [hφ', Function.comp_apply,
        show Fin.last (N + 3) = toPerm G⁻¹ (Fin.last (N + 1)).castSucc.castSucc by
          rw [hval]; simp [Fin.ext_iff, show ¬N + 1 < r by omega],
        map_inv, Equiv.Perm.coe_inv, Equiv.apply_symm_apply, Fin.snoc_castSucc,
        Fin.snoc_castSucc, hφ]

/-- Only the exponent sums of the loop of a leaf count, up to units. -/
theorem Negligible.val_markedLoop_congr (hV : V.Negligible (k + 1)) {N : ℕ} {W : BraidGroup N}
    (hW : toPerm W = 1) {y y' : FreeGroup (Fin N)} (hy : loopExponent y = loopExponent y')
    {S : Finset (Fin (N + 2))} (hS : ∀ x ∈ S, (x : ℕ) ≠ N) {c : BraidGroup (N + 2)}
    (hc : c ∈ supported k S) (φ : Fin (N + 2) → ℤ) (hφ : φ (Fin.last (N + 1)) = 0) :
    Associated
      (V.val (inclusion (N + 1).le_succ (inclusion N.le_succ W * FreeGroup.lift (lastLoop N) y) *
        natGen (N + 2) N ^ 2 * c) φ)
      (V.val (inclusion (N + 1).le_succ (inclusion N.le_succ W * FreeGroup.lift (lastLoop N) y') *
        natGen (N + 2) N ^ 2 * c) φ) := by
  have hid : ∀ u : FreeGroup (Fin N),
      FreeGroup.map (fun a => Fin.cast (Nat.zero_add N) (Fin.natAdd 0 a)) u = u := fun u => by
    rw [show (fun a : Fin N => Fin.cast (Nat.zero_add N) (Fin.natAdd 0 a)) = id from
      funext fun a => Fin.ext (by simp), FreeGroup.map.id]
  have h := Negligible.val_markedLoop_congr_aux hV _ (Nat.zero_add N)
    (Finset.univ : Finset (Fin N)) rfl hW hy (fun x hx => ?_) hc φ hφ
  · simpa only [hid] using h
  · rcases lt_or_ge (x : ℕ) N with hx' | hx'
    · exact Or.inr (Or.inr ⟨⟨x, hx'⟩, Finset.mem_univ _, (Nat.zero_add _).symm⟩)
    · exact Or.inr (Or.inl (by have := hS x hx; omega))

end SurgeryValuation

end Canon.BraidGroup

end
