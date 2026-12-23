import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.BraidCalculus.Meridian
import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.BraidCalculus.Supported
import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.MeridianPair

/-!
# A position handed to a meridian

A deep pure braid may leave any position of its support for a new strand that turns once around
another new one, which turns backwards once around that position; up to units nothing changes.

## Main results

* `Canon.BraidGroup.SurgeryValuation.Negligible.exists_meridian`: the step.
* `Canon.BraidGroup.SurgeryValuation.val_clasp_comm`: a clasp passes a loop of its strands.
-/

noncomputable section

namespace Canon.BraidGroup.SurgeryValuation

variable {K k n : ℕ} {Q : Type*} [CommMonoidWithZero Q] {V : SurgeryValuation K Q}

/-- A loop of the strand before the last may stand on either side of their clasp. -/
theorem val_clasp_comm {W : BraidGroup n} (u : FreeGroup (Fin n)) (φ : Fin (n + 2) → ℤ) :
    V.val (inclusion (n.le_add_right 2) W * natGen (n + 2) n ^ 2 *
        inclusion (n + 1).le_succ (FreeGroup.lift (lastLoop n) u)) φ =
      V.val (inclusion (n + 1).le_succ (inclusion n.le_succ W * FreeGroup.lift (lastLoop n) u) *
        natGen (n + 2) n ^ 2) φ := by
  rw [← V.val_conj_pure _ (toPerm_natGen_sq (n + 2) n), map_mul, inclusion_inclusion]
  congr 1
  have h : Commute (inclusion (n.le_add_right 2) W) (natGen (n + 2) n ^ 2) :=
    (inclusion_commute_natGen _ le_rfl W).pow_right 2
  rw [h.eq]
  group

/-- With a deep factor on the right, a loop of the strand before the last may stand on either side
of the clasp up to units. -/
theorem Negligible.clasp_comm (hV : V.Negligible (k + 1)) {W : BraidGroup n}
    (u : FreeGroup (Fin n)) {c : BraidGroup (n + 2)}
    (hc : c ∈ (pureBraidGroup (n + 2)).lowerCentralSeries k) (φ : Fin (n + 2) → ℤ) :
    Associated
      (V.val (inclusion (n.le_add_right 2) W * natGen (n + 2) n ^ 2 *
        inclusion (n + 1).le_succ (FreeGroup.lift (lastLoop n) u) * c) φ)
      (V.val (inclusion (n + 1).le_succ (inclusion n.le_succ W * FreeGroup.lift (lastLoop n) u) *
        natGen (n + 2) n ^ 2 * c) φ) := by
  set a := natGen (n + 2) n ^ 2 with ha
  have hW : Commute (inclusion (n.le_add_right 2) W) a :=
    (inclusion_commute_natGen _ le_rfl W).pow_right 2
  set L := inclusion (n + 1).le_succ (FreeGroup.lift (lastLoop n) u)
  set x := inclusion (n.le_add_right 2) W
  have hm := hV.comm (x * L) 1 hc (MonoidHom.mem_ker.2 (toPerm_natGen_sq (n + 2) n)) φ
  rw [mul_one, mul_one, ← ha, V.val_mul_comm_pure (toPerm_natGen_sq (n + 2) n) (x * L * c) φ,
    ← mul_assoc, ← mul_assoc, ← hW.eq] at hm
  rw [map_mul, inclusion_inclusion]
  exact hm

/-- A deep braid leaves the position `p` of its support for the meridian of a new strand that
turns backwards once around `p`. -/
theorem Negligible.exists_meridian (hV : V.Negligible (k + 1)) {S : Finset (Fin (n + 1))}
    {c : BraidGroup (n + 1)}
    (hc : c ∈ supported k S) (p : Fin (n + 1)) :
    ∃ c' ∈ supported k
        (insert (Fin.last (n + 2))
          ((S.erase p).map (Fin.castLEEmb (show n + 1 ≤ n + 3 by omega)))),
      ∀ W : BraidGroup (n + 1), toPerm W = 1 → ∀ φ : Fin (n + 1) → ℤ, Associated (V.val (W * c) φ)
        (V.val (inclusion (n + 2).le_succ
          (inclusion (n + 1).le_succ W * (lastLoop (n + 1) p)⁻¹) *
            natGen (n + 3) (n + 1) ^ 2 * c') (Fin.snoc (Fin.snoc φ 0) 0)) := by
  classical
  set g := toLast n p with hg
  set c₁ := g * c * g⁻¹ with hc₁
  have hcd : c₁ ∈ (pureBraidGroup (n + 1)).lowerCentralSeries k :=
    conj_mem_lowerCentralSeries (supported_le k S hc) g
  have hcp : toPerm c₁ = 1 := MonoidHom.mem_ker.1 (lowerCentralSeries_le_pure _ _ hcd)
  obtain ⟨c₀, z, hcz⟩ := exists_eq_inclusion_mul_loop (g := c₁) (by rw [hcp]; rfl)
  have hc₀ : toPerm c₀ = 1 := toPerm_eq_one_of_inclusion_mul_loop (by rw [← hcz]; exact hcp)
  set a := natGen (n + 3) n with ha
  set b := natGen (n + 3) (n + 1) with hb
  set ι := inclusion (show n + 1 ≤ n + 3 by omega) with hι
  set G := ι g with hG
  have hGb : Commute G b := inclusion_commute_natGen _ le_rfl _
  -- the meridian carries the loops
  have hmove : inclusion (n + 2).le_succ (inclusion (n + 1).le_succ (inclusion n.le_succ c₀)) *
      FreeGroup.lift (lastLoop (n + 2)) (FreeGroup.map (fun i => i.castSucc.castSucc) z) =
        b * a * ι c₁ * (b * a)⁻¹ := by
    rw [hcz, map_mul ι, hι, inclusion_inclusion, inclusion_inclusion,
      show FreeGroup.map (fun i : Fin n => i.castSucc.castSucc) z =
        FreeGroup.map Fin.castSucc (FreeGroup.map Fin.castSucc z) from
          (FreeGroup.map.comp _ _ _).symm]
    have hL : FreeGroup.lift (lastLoop (n + 2))
        (FreeGroup.map Fin.castSucc (FreeGroup.map Fin.castSucc z)) =
        b * a * inclusion (show n + 1 ≤ n + 3 by omega) (FreeGroup.lift (lastLoop n) z) *
          (b * a)⁻¹ := by
      rw [lift_lastLoop_map_castSucc, lift_lastLoop_map_castSucc, map_mul, map_mul, map_inv,
        inclusion_natGen _ (show n < n + 2 - 1 by omega), inclusion_inclusion, ← ha, ← hb]
      group
    rw [hL]
    have hc : Commute (inclusion (show n ≤ n + 3 by omega) c₀) (b * a) :=
      (inclusion_commute_natGen _ (Nat.le_succ n) _).mul_right
        (inclusion_commute_natGen _ le_rfl _)
    calc _ = inclusion _ c₀ * (b * a) * inclusion (show n + 1 ≤ n + 3 by omega)
          (FreeGroup.lift (lastLoop n) z) * (b * a)⁻¹ := by group
      _ = _ := by rw [hc.eq]; group
  -- the deep factor after the clasp
  set c₂ := b * a * ι c₁ * (b * a)⁻¹ with hc₂
  have hc₂d : c₂ ∈ (pureBraidGroup (n + 3)).lowerCentralSeries k :=
    conj_mem_lowerCentralSeries (inclusion_mem_lowerCentralSeries _ hcd) _
  refine ⟨G⁻¹ * c₂ * G, ?_, ?_⟩
  · have h1 := conj_mem_supported (G⁻¹ * (b * a) * G)
      (inclusion_mem_supported (show n + 1 ≤ n + 3 by omega) hc)
    rw [show G⁻¹ * (b * a) * G * ι c * (G⁻¹ * (b * a) * G)⁻¹ = G⁻¹ * c₂ * G by
      rw [hc₂, hc₁, map_mul, map_mul, map_inv, ← hG]; group] at h1
    refine supported_mono k (fun x hx => ?_) h1
    simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hx
    obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hx
    have hG₀ : ∀ q, toPerm G (Fin.castLE (by omega) q) = Fin.castLE (by omega) (toPerm g q) :=
      (toPerm_inclusion_apply _ g).1
    have hG₁ : toPerm G (Fin.last (n + 2)) = Fin.last (n + 2) :=
      (toPerm_inclusion_apply _ g).2 _ (by simp)
    simp only [map_mul, map_inv, Equiv.Perm.mul_apply, Fin.castLEEmb_apply, hG₀, Finset.mem_insert,
      Finset.mem_map, Finset.mem_erase]
    rcases eq_or_ne q p with rfl | hqp
    · left
      rw [Equiv.Perm.inv_eq_iff_eq, hG₁, hg, toPerm_toLast, ha, hb, natGen_of_lt (by omega),
        natGen_of_lt (by omega), toPerm_σ, toPerm_σ]
      simp [Equiv.swap_apply_def, left, right, Fin.ext_iff]
    · right
      refine ⟨q, ⟨hqp, hq⟩, ?_⟩
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hqp
      have hj := j.2
      rw [eq_comm, Equiv.Perm.inv_eq_iff_eq, hG₀, hg, toPerm_toLast_succAbove, ha, hb,
        natGen_of_lt (by omega), natGen_of_lt (by omega), toPerm_σ, toPerm_σ]
      simp only [Equiv.swap_apply_def, left, right, Fin.ext_iff, Fin.val_castLE, Fin.val_castSucc]
      split_ifs <;> simp only [Fin.val_castLE, Fin.val_castSucc] at * <;> omega
  · intro W hW φ
    set W₁ := g * W * g⁻¹ with hW₁
    have hW₁' : toPerm (W₁ * inclusion n.le_succ c₀) = 1 := by
      simp [hW₁, hW, toPerm_inclusion _ c₀ hc₀]
    set φ₁ := φ ∘ toPerm g⁻¹ with hφ₁
    have hsc : ∀ q, (toPerm (W₁ * inclusion n.le_succ c₀)).SameCycle (Fin.last n) q →
        q = Fin.last n := fun q hq => by
      rw [hW₁'] at hq
      exact (Equiv.Perm.sameCycle_one.1 hq).symm
    have hwind : (loopWinding (W₁ * inclusion n.le_succ c₀) z).toAdd = 0 := by
      have : loopWinding (W₁ * inclusion n.le_succ c₀) = 1 := FreeGroup.ext_hom _ _ fun i => by
        simp only [loopWinding, FreeGroup.lift_apply_of, MonoidHom.one_apply]
        rw [if_neg fun h => Fin.castSucc_ne_last i (hsc _ h)]
        rfl
      rw [this]
      rfl
    have hframe : meridianFraming (W₁ * inclusion n.le_succ c₀) z φ₁ 0 =
        Fin.snoc (Fin.snoc φ₁ 0) 0 := by
      simp [meridianFraming, hwind]
    have hM := V.val_meridian (W₁ * inclusion n.le_succ c₀) z φ₁ 0
    rw [hframe] at hM
    have h0 : V.val (W * c) φ = V.val (W₁ * inclusion n.le_succ c₀ *
        FreeGroup.lift (lastLoop n) z) φ₁ := by
      rw [mul_assoc W₁, ← hcz, hW₁, hc₁,
        show g * W * g⁻¹ * (g * c * g⁻¹) = g * (W * c) * g⁻¹ by group, V.val_conj_comp, hφ₁,
        Function.comp_assoc, ← Equiv.Perm.coe_mul, ← map_mul, inv_mul_cancel, map_one,
        Equiv.Perm.coe_one, Function.comp_id]
    rw [h0, ← hM]
    have e1 : inclusion (n + 2).le_succ (inclusion (n + 1).le_succ
          (W₁ * inclusion n.le_succ c₀) * (natGen (n + 2) n ^ 2)⁻¹) *
        FreeGroup.lift (lastLoop (n + 2)) (FreeGroup.map (fun i => i.castSucc.castSucc) z) *
          b ^ 2 = ι W₁ * (a ^ 2)⁻¹ * c₂ * b ^ 2 * 1 := by
      set L := FreeGroup.lift (lastLoop (n + 2))
        (FreeGroup.map (fun i : Fin n => i.castSucc.castSucc) z)
      have hc : Commute (inclusion (show n ≤ n + 3 by omega) c₀) (a ^ 2)⁻¹ :=
        ((inclusion_commute_natGen _ le_rfl _).pow_right 2).inv_right
      rw [← hmove]
      simp only [map_mul, map_inv, map_pow, inclusion_inclusion, hι, mul_one,
        inclusion_natGen (show n + 2 ≤ n + 3 by omega) (show n < n + 2 - 1 by omega), ← ha]
      rw [mul_assoc (inclusion _ W₁) _ (a ^ 2)⁻¹, hc.eq]
      group
    rw [e1]
    refine (hV.comm _ _ hc₂d (MonoidHom.mem_ker.2 (toPerm_natGen_sq _ _)) _).trans ?_
    rw [mul_one, ← V.val_conj _ G]
    refine Associated.of_eq ?_
    congr 1
    · rw [lastLoop_eq_conj_toLast, hW₁]
      simp only [map_mul, map_inv, map_pow, inclusion_inclusion,
        inclusion_natGen (show n + 2 ≤ n + 3 by omega) (show n < n + 2 - 1 by omega), ← hg, ← hι,
        ← ha, ← hb, ← hG]
      have hGb2 : G⁻¹ * b ^ 2 * G = b ^ 2 := by
        rw [mul_assoc, ← (hGb.pow_right 2).eq, inv_mul_cancel_left]
      calc G⁻¹ * (G * ι W * G⁻¹ * (a ^ 2)⁻¹ * b ^ 2 * c₂) * G
          = ι W * (G⁻¹ * (a ^ 2)⁻¹ * G) * (G⁻¹ * b ^ 2 * G) * (G⁻¹ * c₂ * G) := by group
        _ = _ := by rw [hGb2]; group
    · funext x
      induction x using Fin.lastCases with
      | last =>
        rw [Function.comp_apply, (toPerm_inclusion_apply _ g).2 _ (by simp)]
        simp
      | cast x =>
        induction x using Fin.lastCases with
        | last =>
          rw [Function.comp_apply, (toPerm_inclusion_apply _ g).2 _ (by simp)]
          simp
        | cast x =>
          rw [Function.comp_apply, show x.castSucc.castSucc = Fin.castLE (by omega) x from rfl,
            (toPerm_inclusion_apply _ g).1]
          simp [hφ₁, show ∀ y : Fin (n + 1), Fin.castLE (show n + 1 ≤ n + 3 by omega) y =
            y.castSucc.castSucc from fun _ => rfl]

end Canon.BraidGroup.SurgeryValuation

end
