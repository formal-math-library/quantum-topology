import Canon.Other.Proofs.Lemmas.Braid.FarClasp
import Canon.Other.Proofs.Lemmas.FiniteType.BandCalculus.Doubling

/-!
# The excess of doubling on the subgroups of trees

When the last strand of a braid of degree `d` is doubled, the excess lies in the commutators of
degree `d - 1` with the loops of the last strand, whatever the braid is conjugated by.

## Main results

* `Canon.BraidGroup.doublingExcess_mem_loopTerm`
-/

noncomputable section

namespace Canon.BraidGroup

open scoped commutatorElement
open SlicedTangle (bundleWord cableWord cableLetter blockWord)

variable {m k d : ℕ}

/-- The double of a clasp of the last two strands. -/
theorem doubleLast_natGen_sq (k : ℕ) :
    doubleLast (k + 1) (natGen (k + 2) k ^ 2) =
      natGen (k + 3) k * natGen (k + 3) (k + 1) ^ 2 * natGen (k + 3) k := by
  have hk : k < k + 2 - 1 := by omega
  have hperm : toPerm (ofWord ([(⟨k, hk⟩, true)] : BraidWord (k + 2))) (Fin.last (k + 1)) =
      ⟨k, by omega⟩ := by
    simp [ofWord, Equiv.swap_apply_def, left, right, Fin.ext_iff]
  have e : bundleWord 2 ([(⟨k, hk⟩, true), (⟨k, hk⟩, true)] : BraidWord (k + 2)) =
      [(⟨k, by omega⟩, true), (⟨k + 1, by omega⟩, true), (⟨k + 1, by omega⟩, true),
        (⟨k, by omega⟩, true)] := by
    rw [bundleWord, cableWord, cableWord, cableWord, hperm]
    simp [cableLetter, blockWord, List.ofFn_succ, ofWord]
  rw [show natGen (k + 2) k ^ 2 = ofWord ([(⟨k, hk⟩, true), (⟨k, hk⟩, true)] : BraidWord (k + 2))
    by simp [natGen_of_lt hk, pow_two, ofWord], doubleLast_ofWord, e]
  simp [ofWord, natGen_of_lt (show k < k + 3 - 1 by omega),
    natGen_of_lt (show k + 1 < k + 3 - 1 by omega), pow_two, mul_assoc]

theorem doublingExcess_natGen_sq (k : ℕ) :
    doublingExcess (k + 1) (natGen (k + 2) k ^ 2) =
      natGen (k + 3) k * natGen (k + 3) (k + 1) ^ 2 * (natGen (k + 3) k)⁻¹ := by
  rw [doublingExcess, doubleLast_natGen_sq, map_pow,
    inclusion_natGen (k + 2).le_succ (show k < k + 2 - 1 by omega)]
  group

/-- A property of the braids that keep the last position holds for all of them when it is closed
under products and inverses and holds for the braids on the other strands and for the clasp. -/
theorem keepLast_induction {C : BraidGroup (m + 1) → Prop}
    (incl : ∀ b, C (inclusion m.le_succ b)) (clasp : 1 ≤ m → C (natGen (m + 1) (m - 1) ^ 2))
    (mul : ∀ x y, toPerm x (Fin.last m) = Fin.last m → toPerm y (Fin.last m) = Fin.last m →
      C x → C y → C (x * y))
    (inv : ∀ x, toPerm x (Fin.last m) = Fin.last m → C x → C x⁻¹)
    {x : BraidGroup (m + 1)} (hx : toPerm x (Fin.last m) = Fin.last m) : C x := by
  obtain ⟨f, b, rfl⟩ := exists_lastLoops_mul_inclusion hx
  have hL : ∀ f, toPerm (lastLoops m f) (Fin.last m) = Fin.last m := fun f => by
    rw [toPerm_lastLoops]; rfl
  refine mul _ _ (hL f) (toPerm_inclusion_last m b) ?_ (incl b)
  have hk : ∀ k, C (lastLoop m k) := fun k => by
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by have := k.isLt; omega⟩
    obtain ⟨b, hb, -⟩ := exists_loopAction_of_le (Fin.le_last k)
    have e := lastLoops_loopAction b⁻¹ (FreeGroup.of (Fin.last n))
    rw [← hb, ← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply, hb] at e
    simp only [lastLoops, FreeGroup.lift_apply_of, lastLoop_last] at e
    have hc : toPerm (natGen (n + 2) n ^ 2) (Fin.last (n + 1)) = Fin.last (n + 1) := by
      rw [toPerm_natGen_sq]; rfl
    rw [e, ← map_inv]
    refine mul _ _ ?_ (toPerm_inclusion_last (n + 1) _)
      (mul _ _ (toPerm_inclusion_last (n + 1) _) hc (incl _) (clasp (by omega))) (incl _)
    rw [map_mul, Equiv.Perm.mul_apply, hc, toPerm_inclusion_last]
  clear hx
  induction f using FreeGroup.induction_on with
  | C1 => rw [map_one, ← map_one (inclusion m.le_succ)]; exact incl 1
  | of k => simpa [lastLoops] using hk k
  | inv_of k ih => rw [map_inv]; exact inv _ (hL _) ih
  | mul a b iha ihb => rw [map_mul]; exact mul _ _ (hL a) (hL b) iha ihb

/-- The excess is a loop of the last strand. -/
theorem doublingExcess_mem_range {x : BraidGroup (m + 1)}
    (hx : toPerm x (Fin.last m) = Fin.last m) :
    doublingExcess m x ∈ (lastLoops (m + 1)).range := by
  refine keepLast_induction (C := fun x => doublingExcess m x ∈ (lastLoops (m + 1)).range)
    (fun b => by rw [doublingExcess_inclusion]; exact one_mem _) (fun hm => ?_)
    (fun x y _ hy hx' hy' => by
      rw [doublingExcess_mul x hy]
      exact mul_mem hx' (conj_inclusion_mem_range hy' x))
    (fun x hx hx' => by
      rw [doublingExcess_inv hx, ← map_inv]
      simpa using conj_inclusion_mem_range (inv_mem hx') x⁻¹) hx
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel, doublingExcess_natGen_sq, ← lastLoop_last,
    ← inclusion_natGen (k + 2).le_succ (show k < k + 2 - 1 by omega)]
  exact conj_inclusion_mem_range ⟨FreeGroup.of (Fin.last (k + 1)), by simp [lastLoops]⟩ _

/-! ### A straight strand before the last one -/

theorem insertBeforeLast_apply (z : BraidGroup (k + 1)) :
    insertBeforeLast (k + 1) z = natGen (k + 2) k * inclusion (k + 1).le_succ z *
      (natGen (k + 2) k)⁻¹ :=
  rfl

theorem inclusion_insertBeforeLast (z : BraidGroup (k + 1)) :
    inclusion (k + 2).le_succ (insertBeforeLast (k + 1) z) =
      natGen (k + 3) k * natGen (k + 3) (k + 1) *
        inclusion (k + 2).le_succ (inclusion (k + 1).le_succ z) *
        (natGen (k + 3) k * natGen (k + 3) (k + 1))⁻¹ := by
  have hc : Commute (inclusion (k + 2).le_succ (inclusion (k + 1).le_succ z))
      (natGen (k + 3) (k + 1)) := by
    rw [inclusion_inclusion]
    rcases eq_or_ne k 0 with rfl | hk
    · exact commute_inclusion _ (fun a ha => by omega) z
    · exact commute_inclusion _ (fun a ha => commute_natGen (Or.inl (by omega))) z
  rw [insertBeforeLast_apply, map_mul, map_mul, map_inv,
    inclusion_natGen (k + 2).le_succ (show k < k + 2 - 1 by omega), mul_inv_rev,
    mul_assoc (natGen (k + 3) k) (natGen (k + 3) (k + 1)), ← hc.eq]
  group

theorem toPerm_insertBeforeLast {z : BraidGroup (k + 1)}
    (hz : toPerm z (Fin.last k) = Fin.last k) :
    toPerm (insertBeforeLast (k + 1) z) (Fin.last (k + 1)) = Fin.last (k + 1) := by
  have hl : Fin.last k = ⟨k, by omega⟩ := rfl
  rw [insertBeforeLast_apply, map_mul, map_mul, map_inv, toPerm_natGen (k + 1) (by omega),
    Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_inv,
    show (Equiv.swap (⟨k, by omega⟩ : Fin (k + 2)) ⟨k + 1, by omega⟩) (Fin.last (k + 1)) =
      (Fin.last k).castSucc from Equiv.swap_apply_right _ _,
    toPerm_inclusion_castSucc, hz]
  exact Equiv.swap_apply_left _ _

/-- The double of a braid with a straight strand inserted before the last. -/
theorem doubleLast_insertBeforeLast {y : BraidGroup (k + 1)}
    (hy : toPerm y (Fin.last k) = Fin.last k) :
    doubleLast (k + 1) (insertBeforeLast (k + 1) y) =
      natGen (k + 3) k * natGen (k + 3) (k + 1) * inclusion (k + 2).le_succ (doubleLast k y) *
        (natGen (k + 3) k * natGen (k + 3) (k + 1))⁻¹ := by
  refine keepLast_induction (C := fun y => doubleLast (k + 1) (insertBeforeLast (k + 1) y) =
      natGen (k + 3) k * natGen (k + 3) (k + 1) * inclusion (k + 2).le_succ (doubleLast k y) *
        (natGen (k + 3) k * natGen (k + 3) (k + 1))⁻¹) (fun b => ?_) (fun hk => ?_)
    (fun x y _ hy hx' hy' => ?_) (fun x hx hx' => ?_) hy
  · have hc : Commute (natGen (k + 2) k) (inclusion (k + 1).le_succ (inclusion k.le_succ b)) := by
      rw [inclusion_inclusion]
      exact (commute_inclusion _ (fun a ha => commute_natGen (Or.inl (by omega))) b).symm
    have e : insertBeforeLast (k + 1) (inclusion k.le_succ b) =
        inclusion (k + 1).le_succ (inclusion k.le_succ b) := by
      rw [insertBeforeLast_apply, hc.eq, mul_inv_cancel_right]
    rw [doubleLast_inclusion, e, doubleLast_inclusion, ← inclusion_insertBeforeLast, e]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, doubleLast_natGen_sq]
    set a := natGen (j + 4) j with ha
    set s := natGen (j + 4) (j + 1) with hs
    set u := natGen (j + 4) (j + 2) with hu
    have b₁ : a * s * a = s * a * s := natGen_braid (by omega)
    have b₂ : s * u * s = u * s * u := natGen_braid (by omega)
    have c : Commute a u := commute_natGen (Or.inl (by omega))
    have hb : natGen (j + 3) j = inclusion (j + 2).le_succ (natGen (j + 2) j) :=
      (inclusion_natGen _ (by omega)).symm
    have e : insertBeforeLast (j + 1 + 1) (natGen (j + 2) j ^ 2) =
        (inclusion (j + 2).le_succ (natGen (j + 2) j))⁻¹ * natGen (j + 3) (j + 1) ^ 2 *
          inclusion (j + 2).le_succ (natGen (j + 2) j) := by
      have b : natGen (j + 3) j * natGen (j + 3) (j + 1) * natGen (j + 3) j =
          natGen (j + 3) (j + 1) * natGen (j + 3) j * natGen (j + 3) (j + 1) :=
        natGen_braid (by omega)
      rw [insertBeforeLast_apply, map_pow, ← hb]
      set p := natGen (j + 3) j
      set q := natGen (j + 3) (j + 1)
      have e : q * p * q⁻¹ = p⁻¹ * q * p := by
        calc q * p * q⁻¹ = p⁻¹ * (p * q * p) * q⁻¹ := by group
          _ = _ := by rw [b]; group
      calc q * p ^ 2 * q⁻¹ = (q * p * q⁻¹) ^ 2 := conj_pow.symm
        _ = (p⁻¹ * q * p) ^ 2 := by rw [e]
        _ = _ := by simp [pow_two, mul_assoc]
    have hp : ∀ (N : ℕ) (a : ℕ), toPerm (natGen N a ^ 2) = 1 := toPerm_natGen_sq
    rw [e, doubleLast_mul _ (toPerm_inclusion_last _ _), ← map_inv, doubleLast_mul _ (by
      rw [hp]; rfl), doubleLast_inclusion, doubleLast_inclusion, doubleLast_natGen_sq,
      map_inv, map_inv, ← hb, inclusion_natGen (j + 3).le_succ (show j < j + 3 - 1 by omega)]
    simp only [map_mul, map_pow, inclusion_natGen (j + 3).le_succ (show j < j + 3 - 1 by omega),
      inclusion_natGen (j + 3).le_succ (show j + 1 < j + 3 - 1 by omega)]
    show a⁻¹ * (s * u ^ 2 * s) * a = s * u * (a * s ^ 2 * a) * (s * u)⁻¹
    have e₁ : u * s ^ 2 * u⁻¹ = s⁻¹ * u ^ 2 * s := by
      calc u * s ^ 2 * u⁻¹ = (u * s * u⁻¹) ^ 2 := conj_pow.symm
        _ = (s⁻¹ * (s * u * s) * u⁻¹) ^ 2 := by group
        _ = (s⁻¹ * u * s) ^ 2 := by rw [b₂]; group
        _ = _ := by simp [pow_two, mul_assoc]
    have e₂ : s * a * s⁻¹ = a⁻¹ * s * a := by
      calc s * a * s⁻¹ = a⁻¹ * (a * s * a) * s⁻¹ := by group
        _ = _ := by rw [b₁]; group
    symm
    calc s * u * (a * s ^ 2 * a) * (s * u)⁻¹
        = s * (u * a) * s ^ 2 * (a * u⁻¹) * s⁻¹ := by group
      _ = s * a * (u * s ^ 2 * u⁻¹) * a * s⁻¹ := by rw [← c.eq, c.inv_right.eq]; group
      _ = (s * a * s⁻¹) * u ^ 2 * (s * a * s⁻¹) := by rw [e₁]; group
      _ = a⁻¹ * s * (a * u ^ 2) * a⁻¹ * s * a := by rw [e₂]; group
      _ = _ := by rw [(c.pow_right 2).eq]; group
  · rw [map_mul, doubleLast_mul _ (toPerm_insertBeforeLast hy), hx', hy', doubleLast_mul _ hy,
      map_mul]
    group
  · rw [map_inv, doubleLast_inv (toPerm_insertBeforeLast hx), hx', doubleLast_inv hx, map_inv]
    group

theorem doublingExcess_insertBeforeLast {y : BraidGroup (k + 1)}
    (hy : toPerm y (Fin.last k) = Fin.last k) :
    doublingExcess (k + 1) (insertBeforeLast (k + 1) y) =
      natGen (k + 3) k * natGen (k + 3) (k + 1) * inclusion (k + 2).le_succ (doublingExcess k y) *
        (natGen (k + 3) k * natGen (k + 3) (k + 1))⁻¹ := by
  rw [doublingExcess, doubleLast_insertBeforeLast hy, inclusion_insertBeforeLast, doublingExcess,
    map_mul, map_inv]
  group

/-! ### The loops of a strand before the last -/

/-- The loops of the last of `k + 3` strands, carried to the position `k`. -/
def shiftedLoops (k : ℕ) : Subgroup (BraidGroup (k + 3)) :=
  (lastLoops (k + 2)).range.map
    (MulAut.conj (natGen (k + 3) k * natGen (k + 3) (k + 1))).toMonoidHom

theorem mem_shiftedLoops {x : BraidGroup (k + 3)} :
    x ∈ shiftedLoops k ↔ (natGen (k + 3) k * natGen (k + 3) (k + 1))⁻¹ * x *
      (natGen (k + 3) k * natGen (k + 3) (k + 1)) ∈ (lastLoops (k + 2)).range := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    simpa [mul_assoc] using hg
  · exact fun h => ⟨_, h, by simp [mul_assoc]⟩

theorem conj_mem_shiftedLoops {x p : BraidGroup (k + 3)} (hx : x ∈ shiftedLoops k)
    (hp : toPerm p = 1) : p * x * p⁻¹ ∈ shiftedLoops k := by
  rw [mem_shiftedLoops] at hx ⊢
  set τ := natGen (k + 3) k * natGen (k + 3) (k + 1)
  have := conj_mem_loopTerm (d := 0) hx (x := τ⁻¹ * p * τ) (by simp [hp])
  convert (show _ ∈ (lastLoops (k + 2)).range from this) using 1
  group

theorem conj_inclusion_mem_range_of_shifted {f : BraidGroup (k + 2)}
    (hf : f ∈ (lastLoops (k + 1)).range) :
    natGen (k + 3) k * natGen (k + 3) (k + 1) * inclusion (k + 2).le_succ f *
      (natGen (k + 3) k * natGen (k + 3) (k + 1))⁻¹ ∈ (lastLoops (k + 2)).range := by
  suffices h : natGen (k + 3) (k + 1) * inclusion (k + 2).le_succ f * (natGen (k + 3) (k + 1))⁻¹ ∈
      (lastLoops (k + 2)).range by
    have := conj_inclusion_mem_range h (natGen (k + 2) k)
    rw [inclusion_natGen (k + 2).le_succ (show k < k + 2 - 1 by omega)] at this
    convert this using 1
    group
  suffices h : (lastLoops (k + 1)).range ≤ Subgroup.comap
    ((MulAut.conj (natGen (k + 3) (k + 1))).toMonoidHom.comp (inclusion (k + 2).le_succ))
      (lastLoops (k + 2)).range from h hf
  rw [lastLoops, FreeGroup.range_lift_eq_closure, Subgroup.closure_le]
  rintro _ ⟨j, rfl⟩
  exact ⟨FreeGroup.of j.castSucc, by simp [lastLoops, lastLoop_castSucc]⟩

/-- A loop turned to the position `k` lies among the shifted loops. -/
theorem inclusion_turned_mem_shiftedLoops {f : BraidGroup (k + 2)}
    (hf : f ∈ (lastLoops (k + 1)).range) :
    inclusion (k + 2).le_succ (natGen (k + 2) k * f * (natGen (k + 2) k)⁻¹) ∈ shiftedLoops k := by
  rw [mem_shiftedLoops, map_mul, map_mul, map_inv,
    inclusion_natGen (k + 2).le_succ (show k < k + 2 - 1 by omega)]
  have hu : natGen (k + 3) (k + 1) ^ 2 ∈ (lastLoops (k + 2)).range :=
    ⟨FreeGroup.of (Fin.last (k + 1)), by simp [lastLoops, lastLoop_last]⟩
  have h : natGen (k + 3) (k + 1) * inclusion (k + 2).le_succ f * (natGen (k + 3) (k + 1))⁻¹ ∈
      (lastLoops (k + 2)).range := by
    have := conj_inclusion_mem_range (conj_inclusion_mem_range_of_shifted hf) (natGen (k + 2) k)⁻¹
    rw [map_inv, inclusion_natGen (k + 2).le_succ (show k < k + 2 - 1 by omega)] at this
    convert this using 1
    group
  convert mul_mem (mul_mem (inv_mem hu) h) hu using 1
  group

/-- The excess of a loop turned to the position `k` lies among the shifted loops. -/
theorem doublingExcess_turned_mem_shiftedLoops {f : BraidGroup (k + 2)}
    (hf : f ∈ (lastLoops (k + 1)).range) :
    doublingExcess (k + 1) (natGen (k + 2) k * f * (natGen (k + 2) k)⁻¹) ∈ shiftedLoops k := by
  set σ' := natGen (k + 2) k
  have hpure : ∀ f ∈ (lastLoops (k + 1)).range, toPerm (σ' * f * σ'⁻¹) = 1 := fun f hf => by
    simp [MonoidHom.mem_ker.1 (lastLoops_range_le_pure hf)]
  suffices h : doubleLast (k + 1) (σ' * f * σ'⁻¹) ∈ shiftedLoops k by
    rw [doublingExcess]
    exact mul_mem h (inv_mem (inclusion_turned_mem_shiftedLoops hf))
  have ht : doubleLast (k + 1) (σ' ^ 2) ∈ shiftedLoops k := by
    have e : doubleLast (k + 1) (σ' ^ 2) =
        doublingExcess (k + 1) (σ' ^ 2) * inclusion (k + 2).le_succ (σ' ^ 2) := by
      simp [doublingExcess]
    rw [e]
    refine mul_mem ?_ ?_
    · rw [doublingExcess_natGen_sq, mem_shiftedLoops]
      exact ⟨FreeGroup.of (Fin.last (k + 1)), by
        simp [lastLoops, lastLoop_last, mul_assoc, pow_two]⟩
    · have := inclusion_turned_mem_shiftedLoops (k := k) (f := σ' ^ 2)
        ⟨FreeGroup.of (Fin.last k), by simp [lastLoops, lastLoop_last, σ']⟩
      convert this using 2
      simp only [σ']
      group
  have keep : ∀ x : BraidGroup (k + 2), toPerm x = 1 →
      toPerm x (Fin.last (k + 1)) = Fin.last (k + 1) := fun x hx => by rw [hx]; rfl
  have gen : ∀ j, doubleLast (k + 1) (σ' * lastLoop (k + 1) j * σ'⁻¹) ∈ shiftedLoops k := by
    intro j
    induction j using Fin.lastCases with
    | last =>
      rw [lastLoop_last]
      convert ht using 2
      simp [σ', pow_two, mul_assoc]
    | cast j =>
      set l := inclusion (k + 1).le_succ (lastLoop k j)
      have e : σ' * lastLoop (k + 1) j.castSucc * σ'⁻¹ = σ' ^ 2 * l * (σ' ^ 2)⁻¹ := by
        rw [lastLoop_castSucc]; simp [σ', l, pow_two, mul_assoc]
      have hl : toPerm l = 1 := toPerm_inclusion _ _ (toPerm_lastLoop k j)
      have hs : toPerm (σ' ^ 2) = 1 := toPerm_natGen_sq _ _
      rw [e, doubleLast_mul _ (keep _ (by rw [map_inv, hs, inv_one])),
        doubleLast_mul _ (keep _ hl), doubleLast_inv (keep _ hs), doubleLast_inclusion]
      refine mul_mem (mul_mem ht ?_) (inv_mem ht)
      have := inclusion_turned_mem_shiftedLoops (k := k) (f := σ'⁻¹ * l * σ')
        (by
          have h₁ : σ' * l * σ'⁻¹ ∈ (lastLoops (k + 1)).range :=
            ⟨FreeGroup.of j.castSucc, by simp [lastLoops, lastLoop_castSucc, σ', l]⟩
          have h₂ : σ' ^ 2 ∈ (lastLoops (k + 1)).range :=
            ⟨FreeGroup.of (Fin.last k), by simp [lastLoops, lastLoop_last, σ']⟩
          convert mul_mem (mul_mem (inv_mem h₂) h₁) h₂ using 1
          group)
      convert this using 2
      simp only [σ', l]
      group
  obtain ⟨φ, rfl⟩ := hf
  induction φ using FreeGroup.induction_on with
  | C1 => rw [map_one, mul_one, mul_inv_cancel, doubleLast_one]; exact one_mem _
  | of j => simpa [lastLoops] using gen j
  | inv_of j ih =>
    rw [map_inv, show ∀ x : BraidGroup (k + 2), σ' * x⁻¹ * σ'⁻¹ = (σ' * x * σ'⁻¹)⁻¹ from
        fun x => by group,
      doubleLast_inv (keep _ (hpure _ ⟨_, rfl⟩))]
    exact inv_mem ih
  | mul a b iha ihb =>
    rw [map_mul, show σ' * (lastLoops (k + 1) a * lastLoops (k + 1) b) * σ'⁻¹ =
        (σ' * lastLoops (k + 1) a * σ'⁻¹) * (σ' * lastLoops (k + 1) b * σ'⁻¹) by group,
      doubleLast_mul _ (keep _ (hpure _ ⟨_, rfl⟩))]
    exact mul_mem iha ihb

/-- A loop of the last strand among the shifted loops is a product of conjugates of one of them by
turned loops. -/
theorem loops_inf_shiftedLoops_le (k : ℕ) :
    (lastLoops (k + 2)).range ⊓ shiftedLoops k ≤ Subgroup.closure
      {x | ∃ f ∈ (lastLoops (k + 1)).range,
        x = inclusion (k + 2).le_succ (natGen (k + 2) k * f * (natGen (k + 2) k)⁻¹) *
          (natGen (k + 3) k * natGen (k + 3) (k + 1) ^ 2 * (natGen (k + 3) k)⁻¹) *
          (inclusion (k + 2).le_succ (natGen (k + 2) k * f * (natGen (k + 2) k)⁻¹))⁻¹} := by
  set σ' := natGen (k + 2) k
  set ι := inclusion (k + 2).le_succ
  set t := natGen (k + 3) k * natGen (k + 3) (k + 1) ^ 2 * (natGen (k + 3) k)⁻¹
  set S := {x | ∃ f ∈ (lastLoops (k + 1)).range,
    x = ι (σ' * f * σ'⁻¹) * t * (ι (σ' * f * σ'⁻¹))⁻¹}
  set H₀ := Subgroup.closure S
  have hnorm : ∀ f ∈ (lastLoops (k + 1)).range, ∀ h ∈ H₀,
      ι (σ' * f * σ'⁻¹) * h * (ι (σ' * f * σ'⁻¹))⁻¹ ∈ H₀ := by
    intro f hf h hh
    suffices e : H₀ ≤ Subgroup.comap (MulAut.conj (ι (σ' * f * σ'⁻¹))).toMonoidHom H₀ from e hh
    rw [Subgroup.closure_le]
    rintro _ ⟨g, hg, rfl⟩
    refine Subgroup.subset_closure ⟨f * g, mul_mem hf hg, ?_⟩
    simp [mul_assoc]
  have htm : t ∈ H₀ := Subgroup.subset_closure ⟨1, one_mem _, by simp⟩
  let P : Subgroup (BraidGroup (k + 3)) :=
    { carrier := {x | ∃ h ∈ H₀, ∃ f ∈ (lastLoops (k + 1)).range, x = h * ι (σ' * f * σ'⁻¹)}
      one_mem' := ⟨1, one_mem _, 1, one_mem _, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨h, hh, f, hf, rfl⟩ ⟨h', hh', f', hf', rfl⟩
        refine ⟨_, mul_mem hh (hnorm f hf h' hh'), _, mul_mem hf hf', ?_⟩
        simp [mul_assoc]
      inv_mem' := by
        rintro _ ⟨h, hh, f, hf, rfl⟩
        refine ⟨_, hnorm f⁻¹ (inv_mem hf) h⁻¹ (inv_mem hh), _, inv_mem hf, ?_⟩
        simp [mul_assoc] }
  have hP : shiftedLoops k ≤ P := by
    rw [shiftedLoops, Subgroup.map_le_iff_le_comap, lastLoops, FreeGroup.range_lift_eq_closure,
      Subgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    induction j using Fin.lastCases with
    | last => exact ⟨t, htm, 1, one_mem _, by simp [lastLoop_last, t, pow_two, mul_assoc]⟩
    | cast j =>
      have hf : lastLoop (k + 1) j ∈ (lastLoops (k + 1)).range :=
        ⟨FreeGroup.of j, by simp [lastLoops]⟩
      refine ⟨_, mul_mem htm (inv_mem (hnorm _ hf t htm)), _, hf, ?_⟩
      simp [lastLoop_castSucc, t, ι, σ',
        inclusion_natGen (k + 2).le_succ (show k < k + 2 - 1 by omega), pow_two, mul_assoc]
  rintro x ⟨hx₁, hx₂⟩
  obtain ⟨h, hh, f, hf, rfl⟩ := hP hx₂
  have hloop : h ∈ (lastLoops (k + 2)).range := by
    suffices e : H₀ ≤ (lastLoops (k + 2)).range from e hh
    rw [Subgroup.closure_le]
    rintro _ ⟨g, -, rfl⟩
    refine conj_inclusion_mem_range ?_ _
    have := conj_inclusion_mem_range (m := k + 2)
      (show natGen (k + 3) (k + 1) ^ 2 ∈ (lastLoops (k + 2)).range from
        ⟨FreeGroup.of (Fin.last (k + 1)), by simp [lastLoops, lastLoop_last]⟩) σ'
    rwa [show inclusion (k + 2).le_succ σ' = natGen (k + 3) k from
      inclusion_natGen (k + 2).le_succ (show k < k + 2 - 1 by omega)] at this
  have := eq_one_of_mem_range_of_eq_inclusion (b := σ' * f * σ'⁻¹)
    (show ι (σ' * f * σ'⁻¹) ∈ (lastLoops (k + 2)).range by
      simpa using mul_mem (inv_mem hloop) hx₁) rfl
  show h * ι (σ' * f * σ'⁻¹) ∈ H₀
  rwa [show ι (σ' * f * σ'⁻¹) = 1 from this, mul_one]

/-! ### The excess -/

theorem toPerm_of_mem_treeSubgroup {x : BraidGroup m} (hx : x ∈ treeSubgroup d m) :
    toPerm x = 1 :=
  MonoidHom.mem_ker.1 (treeSubgroup_le_pure d m hx)

theorem fixes_last_of_toPerm_eq_one {x : BraidGroup (m + 1)} (hx : toPerm x = 1) :
    toPerm x (Fin.last m) = Fin.last m := by
  rw [hx]; rfl

/-- The excess of a turned generator, from the statement one strand below. -/
theorem doublingExcess_turned_commutator {y : BraidGroup (k + 1)}
    (hy : y ∈ treeSubgroup d (k + 1)) (ih : doublingExcess k y ∈ loopTerm d (k + 1))
    {f : BraidGroup (k + 2)} (hf : f ∈ (lastLoops (k + 1)).range) :
    doublingExcess (k + 1)
        ⁅insertBeforeLast (k + 1) y, natGen (k + 2) k * f * (natGen (k + 2) k)⁻¹⁆ ∈
      loopTerm (d + 1) (k + 2) := by
  set ι := inclusion (k + 2).le_succ with hι
  set σ' := natGen (k + 2) k
  set τ := natGen (k + 3) k * natGen (k + 3) (k + 1) with hτ
  set R := loopTerm (d + 1) (k + 2)
  set g := σ' * f * σ'⁻¹
  set y' := insertBeforeLast (k + 1) y
  set Λ := (lastLoops (k + 2)).range
  set H := Λ ⊓ shiftedLoops k
  set a := doublingExcess (k + 1) y' with ha
  set b := doublingExcess (k + 1) g with hb
  have hy' : y' ∈ treeSubgroup d (k + 2) := insertBeforeLast_mem_treeSubgroup hy
  have hg : toPerm g = 1 := by simp [g, MonoidHom.mem_ker.1 (lastLoops_range_le_pure hf)]
  have hy₁ := toPerm_of_mem_treeSubgroup hy'
  have keep := fun {x : BraidGroup (k + 2)} (hx : toPerm x = 1) => fixes_last_of_toPerm_eq_one hx
  have conjR : ∀ {r : BraidGroup (k + 3)}, r ∈ R → ∀ {x}, toPerm x = 1 → x * r * x⁻¹ ∈ R :=
    fun hr _ hx => conj_mem_loopTerm hr (fixes_last_of_toPerm_eq_one hx)
  have hΛ : ∀ {x}, x ∈ Λ → toPerm x = 1 := fun hx =>
    MonoidHom.mem_ker.1 (lastLoops_range_le_pure hx)
  have haΛ : a ∈ Λ := doublingExcess_mem_range (keep hy₁)
  have hbΛ : b ∈ Λ := doublingExcess_mem_range (keep hg)
  have hbH : b ∈ H := ⟨hbΛ, doublingExcess_turned_mem_shiftedLoops hf⟩
  have ha' : a = τ * ι (doublingExcess k y) * τ⁻¹ :=
    doublingExcess_insertBeforeLast
      (fixes_last_of_toPerm_eq_one (toPerm_of_mem_treeSubgroup hy))
  obtain ⟨hab, hga⟩ : ⁅a, b⁆ ∈ R ∧ ⁅ι g, a⁆ ∈ R := by
    cases d with
    | zero =>
      exact ⟨commutator_range_le_loopTerm (Subgroup.commutator_mem_commutator haΛ hbΛ),
        commutator_mem_loopTerm (MonoidHom.mem_ker.2 hg) haΛ⟩
    | succ e =>
      -- both properties pass to products
      suffices key : ∀ r ∈ loopTerm (e + 1) (k + 1),
          (∀ h ∈ H, ⁅τ * ι r * τ⁻¹, h⁆ ∈ R) ∧ ⁅ι g, τ * ι r * τ⁻¹⁆ ∈ R by
        rw [ha']
        exact ⟨(key _ ih).1 b hbH, (key _ ih).2⟩
      let C : Subgroup (BraidGroup (k + 2)) :=
        { carrier := {r | toPerm r = 1 ∧
            (∀ h ∈ H, ⁅τ * ι r * τ⁻¹, h⁆ ∈ R) ∧ ⁅ι g, τ * ι r * τ⁻¹⁆ ∈ R}
          one_mem' := by simp [one_mem]
          mul_mem' := by
            rintro r s ⟨pr, hr, gr⟩ ⟨ps, hs, gs⟩
            have hp : toPerm (τ * ι r * τ⁻¹) = 1 := by
              simp [toPerm_inclusion _ _ pr, ι]
            refine ⟨by rw [map_mul, pr, ps, mul_one], fun h hh => ?_, ?_⟩
            · rw [show ⁅τ * ι (r * s) * τ⁻¹, h⁆ = (τ * ι r * τ⁻¹) * ⁅τ * ι s * τ⁻¹, h⁆ *
                  (τ * ι r * τ⁻¹)⁻¹ * ⁅τ * ι r * τ⁻¹, h⁆ by
                simp only [commutatorElement_def, map_mul]; group]
              exact mul_mem (conjR (hs h hh) hp) (hr h hh)
            · rw [show ⁅ι g, τ * ι (r * s) * τ⁻¹⁆ = ⁅ι g, τ * ι r * τ⁻¹⁆ *
                  ((τ * ι r * τ⁻¹) * ⁅ι g, τ * ι s * τ⁻¹⁆ * (τ * ι r * τ⁻¹)⁻¹) by
                simp only [commutatorElement_def, map_mul]; group]
              exact mul_mem gr (conjR gs hp)
          inv_mem' := by
            rintro r ⟨pr, hr, gr⟩
            have hp : toPerm (τ * ι r * τ⁻¹)⁻¹ = 1 := by simp [toPerm_inclusion _ _ pr, ι]
            refine ⟨by rw [map_inv, pr, inv_one], fun h hh => ?_, ?_⟩
            · rw [show ⁅τ * ι r⁻¹ * τ⁻¹, h⁆ = (τ * ι r * τ⁻¹)⁻¹ * ⁅τ * ι r * τ⁻¹, h⁆⁻¹ *
                  ((τ * ι r * τ⁻¹)⁻¹)⁻¹ by simp only [commutatorElement_def, map_inv]; group]
              exact conjR (inv_mem (hr h hh)) hp
            · rw [show ⁅ι g, τ * ι r⁻¹ * τ⁻¹⁆ = (τ * ι r * τ⁻¹)⁻¹ * ⁅ι g, τ * ι r * τ⁻¹⁆⁻¹ *
                  ((τ * ι r * τ⁻¹)⁻¹)⁻¹ by simp only [commutatorElement_def, map_inv]; group]
              exact conjR (inv_mem gr) hp }
      suffices hC : loopTerm (e + 1) (k + 1) ≤ C from fun r hr => (hC hr).2
      refine Subgroup.commutator_le.2 fun _ hz F₀ hF₀ => ?_
      obtain ⟨z, hz, rfl⟩ := hz
      set F := τ * ι F₀ * τ⁻¹
      have hFΛ : F ∈ Λ := conj_inclusion_mem_range_of_shifted hF₀
      have hZ : ∀ z ∈ treeSubgroup e (k + 1), toPerm (ι (insertBeforeLast (k + 1) z)) = 1 :=
        fun z hz => toPerm_inclusion _ _
          (toPerm_of_mem_treeSubgroup (insertBeforeLast_mem_treeSubgroup hz))
      have hW : ∀ z ∈ treeSubgroup e (k + 1), ∀ f' ∈ (lastLoops (k + 1)).range, ∀ h ∈ Λ,
          ⁅ι ⁅insertBeforeLast (k + 1) z, σ' * f' * σ'⁻¹⁆, h⁆ ∈ R := by
        intro z hz f' hf' h hh
        refine commutator_mem_loopTerm ?_ hh
        obtain ⟨φ, rfl⟩ := hf'
        rw [insertBeforeLast_apply, ← conjugate_commutatorElement]
        exact (treeSubgroup_normal _ _).conj_mem _ (commutator_mem_treeSubgroup hz φ) _
      have hA : ∀ z ∈ treeSubgroup e (k + 1), ∀ h ∈ H,
          ⁅ι (insertBeforeLast (k + 1) z), h⁆ ∈ R := by
        intro z hz h hh
        refine Subgroup.closure_induction (p := fun h _ =>
          toPerm h = 1 ∧ ⁅ι (insertBeforeLast (k + 1) z), h⁆ ∈ R) ?_ ⟨map_one _, by simp⟩ ?_ ?_
          (loops_inf_shiftedLoops_le k hh) |>.2
        · rintro _ ⟨f', hf', rfl⟩
          set t := natGen (k + 3) k * natGen (k + 3) (k + 1) ^ 2 * (natGen (k + 3) k)⁻¹
          set G := ι (σ' * f' * σ'⁻¹)
          set Z := ι (insertBeforeLast (k + 1) z)
          have hG : toPerm G = 1 := toPerm_inclusion _ _
            (by simp [MonoidHom.mem_ker.1 (lastLoops_range_le_pure hf')])
          have htΛ : t ∈ Λ := by
            have := conj_inclusion_mem_range (m := k + 2)
              (show natGen (k + 3) (k + 1) ^ 2 ∈ Λ from
                ⟨FreeGroup.of (Fin.last (k + 1)), by simp [lastLoops, lastLoop_last]⟩) σ'
            rwa [show inclusion (k + 2).le_succ σ' = natGen (k + 3) k from
              inclusion_natGen (k + 2).le_succ (show k < k + 2 - 1 by omega)] at this
          have hc : Commute Z t := by
            have hI : Commute (ι (inclusion (k + 1).le_succ z)) (natGen (k + 3) (k + 1)) := by
              simp only [hι, inclusion_inclusion]
              exact commute_inclusion _ (fun a ha => commute_natGen (Or.inl (by omega))) z
            have e₂ : t = τ * natGen (k + 3) (k + 1) ^ 2 * τ⁻¹ := by
              simp [t, τ, pow_two, mul_assoc]
            rw [show Z = τ * ι (inclusion (k + 1).le_succ z) * τ⁻¹ from
              inclusion_insertBeforeLast z, e₂]
            exact (Commute.conj_iff τ).2 (hI.pow_right 2)
          refine ⟨by simp [hG, hΛ htΛ], ?_⟩
          have hw := hW z hz f'⁻¹ (inv_mem hf') t htΛ
          have hWp : toPerm (ι ⁅insertBeforeLast (k + 1) z, σ' * f'⁻¹ * σ'⁻¹⁆) = 1 :=
            toPerm_inclusion _ _ (by
              simp [commutatorElement_def, MonoidHom.mem_ker.1 (lastLoops_range_le_pure hf')])
          have hw₂ := inv_mem hw
          rw [commutatorElement_inv] at hw₂
          have hconj : G⁻¹ * Z * G = (ι ⁅insertBeforeLast (k + 1) z, σ' * f'⁻¹ * σ'⁻¹⁆)⁻¹ * Z := by
            simp [G, Z, commutatorElement_def, mul_assoc]
          rw [show ⁅Z, G * t * G⁻¹⁆ = G * ⁅G⁻¹ * Z * G, t⁆ * G⁻¹ by
            simp only [commutatorElement_def]; group, hconj]
          set W := ι ⁅insertBeforeLast (k + 1) z, σ' * f'⁻¹ * σ'⁻¹⁆
          rw [show ⁅W⁻¹ * Z, t⁆ = W⁻¹ * ⁅Z, t⁆ * W * (W⁻¹ * ⁅t, W⁆ * (W⁻¹)⁻¹) by
            simp only [commutatorElement_def]; group,
            commutatorElement_eq_one_iff_commute.2 hc, mul_one, inv_mul_cancel, one_mul]
          exact conjR (conjR hw₂ (by rw [map_inv, hWp, inv_one])) hG
        · intro p q _ _ hp hq
          refine ⟨by rw [map_mul, hp.1, hq.1, mul_one], ?_⟩
          rw [show ⁅ι (insertBeforeLast (k + 1) z), p * q⁆ =
            ⁅ι (insertBeforeLast (k + 1) z), p⁆ * (p * ⁅ι (insertBeforeLast (k + 1) z), q⁆ * p⁻¹)
            by simp only [commutatorElement_def]; group]
          exact mul_mem hp.2 (conjR hq.2 hp.1)
        · intro p _ hp
          refine ⟨by rw [map_inv, hp.1, inv_one], ?_⟩
          rw [show ⁅ι (insertBeforeLast (k + 1) z), p⁻¹⁆ =
            p⁻¹ * ⁅ι (insertBeforeLast (k + 1) z), p⁆⁻¹ * (p⁻¹)⁻¹
            by simp only [commutatorElement_def]; group]
          exact conjR (inv_mem hp.2) (by rw [map_inv, hp.1, inv_one])
      set Z := ι (insertBeforeLast (k + 1) z) with hZdef
      have hc : τ * ι ⁅inclusion (k + 1).le_succ z, F₀⁆ * τ⁻¹ = ⁅Z, F⁆ := by
        rw [show Z = τ * ι (inclusion (k + 1).le_succ z) * τ⁻¹ from inclusion_insertBeforeLast z,
          map_commutatorElement, conjugate_commutatorElement]
      have hZp : toPerm Z = 1 := hZ z hz
      have hFp := hΛ hFΛ
      refine ⟨?_, fun h hh => ?_, ?_⟩
      · simp [commutatorElement_def, MonoidHom.mem_ker.1 (lastLoops_range_le_pure hF₀)]
      · rw [hc]
        have hh₁ : F⁻¹ * h * F ∈ H :=
          Subgroup.mem_inf.2 ⟨mul_mem (mul_mem (inv_mem hFΛ) hh.1) hFΛ, by
          simpa using conj_mem_shiftedLoops hh.2 (p := F⁻¹) (by rw [map_inv, hFp, inv_one])⟩
        have r₁ : ⁅Z⁻¹, F⁻¹ * h * F⁆ ∈ R := by
          simpa [Z] using hA z⁻¹ (inv_mem hz) _ hh₁
        rw [show ⁅⁅Z, F⁆, h⁆ = Z * (F * ⁅Z⁻¹, F⁻¹ * h * F⁆ * F⁻¹) * Z⁻¹ * ⁅Z, h⁆ by
          simp only [commutatorElement_def]; group]
        exact mul_mem (conjR (conjR r₁ hFp) hZp) (hA z hz h hh)
      · rw [hc]
        set k' := F⁻¹ * (ι g * F * (ι g)⁻¹)
        have hgp : toPerm (ι g) = 1 := toPerm_inclusion _ _ hg
        have hgS : ι g ∈ shiftedLoops k := inclusion_turned_mem_shiftedLoops hf
        have hk' : k' ∈ H := by
          refine Subgroup.mem_inf.2 ⟨mul_mem (inv_mem hFΛ) (conj_inclusion_mem_range hFΛ g), ?_⟩
          have := mul_mem (conj_mem_shiftedLoops hgS (p := F⁻¹) (by rw [map_inv, hFp, inv_one]))
            (inv_mem hgS)
          simpa [k', mul_assoc] using this
        set W := (ι ⁅insertBeforeLast (k + 1) z, g⁆)⁻¹
        have hWp : toPerm W = 1 := by
          rw [map_inv, inv_eq_one]
          exact toPerm_inclusion _ _ (by simp [commutatorElement_def, hg])
        have hWR : ∀ h ∈ Λ, ⁅W, h⁆ ∈ R := fun h hh => by
          rw [show W = ι ⁅insertBeforeLast (k + 1) z, g⁆⁻¹ from (map_inv ι _).symm]
          refine commutator_mem_loopTerm (inv_mem ?_) hh
          obtain ⟨φ, rfl⟩ := hf
          rw [show g = σ' * lastLoops (k + 1) φ * σ'⁻¹ from rfl, insertBeforeLast_apply,
            ← conjugate_commutatorElement]
          exact (treeSubgroup_normal _ _).conj_mem _ (commutator_mem_treeSubgroup hz φ) _
        have hkΛ : F * k' ∈ Λ := mul_mem hFΛ hk'.1
        have hcΛ : ⁅Z, F⁆ ∈ Λ := mul_mem (conj_inclusion_mem_range hFΛ _) (inv_mem hFΛ)
        have e₁ : ⁅ι g, ⁅Z, F⁆⁆ = ⁅W, ⁅Z, F⁆⁆ *
            (⁅Z, F⁆ * (W * (F * ⁅Z, k'⁆ * F⁻¹) * W⁻¹ * ⁅W, F * k'⁆) * ⁅Z, F⁆⁻¹) := by
          simp only [W, k', hZdef, commutatorElement_def, map_mul, map_inv]
          group
        rw [e₁]
        exact mul_mem (hWR _ hcΛ) (conjR (mul_mem (conjR (conjR (hA z hz k' hk') hFp) hWp)
          (hWR _ hkΛ)) (hΛ hcΛ))
  -- the excess of the commutator is the commutator of the excesses up to the term
  set Q := ι ⁅y', g⁆
  have hQT : ⁅y', g⁆ ∈ treeSubgroup d (k + 2) := by
    rw [commutatorElement_def, mul_assoc, mul_assoc, ← mul_assoc g]
    exact mul_mem hy' ((treeSubgroup_normal _ _).conj_mem _ (inv_mem hy') g)
  have r₁ : ⁅ι y', b⁆ ∈ R := commutator_mem_loopTerm hy' hbΛ
  have r₂ : ⁅ι g, a⁆⁻¹ ∈ R := inv_mem hga
  have r₃ : ⁅Q, a⁻¹ * ⁅ι g, a⁆⁻¹ * b⁻¹⁆ ∈ R :=
    commutator_mem_loopTerm hQT
      (mul_mem (mul_mem (inv_mem haΛ) (loopTerm_le_range _ _ r₂)) (inv_mem hbΛ))
  have e : doublingExcess (k + 1) ⁅y', g⁆ =
      (a * ⁅ι y', b⁆ * a⁻¹) * ((a * b) * ⁅Q, a⁻¹ * ⁅ι g, a⁆⁻¹ * b⁻¹⁆ * (a * b)⁻¹) *
        ((a * b * a⁻¹) * ⁅ι g, a⁆⁻¹ * (a * b * a⁻¹)⁻¹) * ⁅a, b⁆ := by
    rw [doublingExcess, commutatorElement_def y' g,
      doubleLast_mul _ (keep (by rw [map_inv, hg, inv_one])),
      doubleLast_mul _ (keep (by rw [map_inv, hy₁, inv_one])), doubleLast_mul _ (keep hg),
      doubleLast_inv (keep hy₁), doubleLast_inv (keep hg),
      show doubleLast (k + 1) y' = a * ι y' by simp [ha, doublingExcess, ι],
      show doubleLast (k + 1) g = b * ι g by simp [hb, doublingExcess, ι]]
    simp only [Q, commutatorElement_def, map_mul, map_inv, ι]
    group
  rw [e]
  exact mul_mem (mul_mem (mul_mem (conjR r₁ (hΛ haΛ))
    (conjR r₃ (hΛ (mul_mem haΛ hbΛ))))
      (conjR r₂ (hΛ (mul_mem (mul_mem haΛ hbΛ) (inv_mem haΛ))))) hab

/-- The excess of a braid of degree `d` lies in the part of degree `d` on the loops. -/
theorem doublingExcess_mem_loopTerm : ∀ {d m : ℕ} {x : BraidGroup (m + 1)},
    x ∈ treeSubgroup d (m + 1) → doublingExcess m x ∈ loopTerm d (m + 1)
  | 0, m, x, hx => doublingExcess_mem_range (fixes_last_of_toPerm_eq_one (MonoidHom.mem_ker.1 hx))
  | d + 1, m, x, hx => by
    set R := loopTerm (d + 1) (m + 1)
    set ι := inclusion (m + 1).le_succ
    have conjR : ∀ {r}, r ∈ R → ∀ {c}, toPerm c (Fin.last (m + 1)) = Fin.last (m + 1) →
        c * r * c⁻¹ ∈ R := fun hr _ hc => conj_mem_loopTerm hr hc
    let S : Subgroup (BraidGroup (m + 1)) :=
      { carrier := {z | z ∈ treeSubgroup d (m + 1) ∧
          ∀ u, doublingExcess m (u * z * u⁻¹) ∈ R}
        one_mem' := ⟨one_mem _, fun u => by
          simp [doublingExcess, doubleLast_one, one_mem]⟩
        mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, fun u => by
          rw [show u * (a * b) * u⁻¹ = (u * a * u⁻¹) * (u * b * u⁻¹) by group,
            doublingExcess_mul _ (fixes_last_of_toPerm_eq_one (by
              simp [toPerm_of_mem_treeSubgroup hb.1]))]
          exact mul_mem (ha.2 u) (conjR (hb.2 u) (toPerm_inclusion_last _ _))⟩
        inv_mem' := fun {a} ha => ⟨inv_mem ha.1, fun u => by
          rw [show u * a⁻¹ * u⁻¹ = (u * a * u⁻¹)⁻¹ by group,
            doublingExcess_inv (fixes_last_of_toPerm_eq_one (by
              simp [toPerm_of_mem_treeSubgroup ha.1])), ← map_inv]
          simpa using conjR (inv_mem (ha.2 u))
            (toPerm_inclusion_last (m + 1) (u * a * u⁻¹)⁻¹)⟩ }
    have hS : S.Normal := ⟨fun z hz c => ⟨(treeSubgroup_normal _ _).conj_mem _ hz.1 c, fun u => by
      rw [show u * (c * z * c⁻¹) * u⁻¹ = (u * c) * z * (u * c)⁻¹ by group]
      exact hz.2 _⟩⟩
    suffices h : treeSubgroup (d + 1) (m + 1) ≤ S by simpa using (h hx).2 1
    refine Subgroup.normalClosure_le_normal (Subgroup.commutator_le.2 fun _ hY g hg => ?_)
    obtain ⟨y, hy, rfl⟩ := hY
    obtain ⟨φ, rfl⟩ := hg
    set X := ⁅inclusion m.le_succ y, lastLoops m φ⁆
    have hXT : X ∈ treeSubgroup d (m + 1) :=
      treeSubgroup_succ_le d (m + 1) (commutator_mem_treeSubgroup hy φ)
    refine ⟨hXT, fun u => ?_⟩
    have conjugated : ∀ c Y, toPerm c (Fin.last m) = Fin.last m → Y ∈ treeSubgroup d (m + 1) →
        doublingExcess m Y ∈ R → doublingExcess m (c * Y * c⁻¹) ∈ R := by
      intro c Y hc hY hYR
      have hY' := (treeSubgroup_normal _ _).conj_mem _ hY c
      have hci : toPerm c⁻¹ (Fin.last m) = Fin.last m := by
        rw [map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_eq, hc]
      have hρ : toPerm (doublingExcess m c) (Fin.last (m + 1)) = Fin.last (m + 1) :=
        fixes_last_of_toPerm_eq_one (MonoidHom.mem_ker.1
          (lastLoops_range_le_pure (doublingExcess_mem_range hc)))
      have e : doublingExcess m (c * Y * c⁻¹) = doublingExcess m c *
          ((ι c * doublingExcess m Y * (ι c)⁻¹) *
            ⁅ι (c * Y * c⁻¹), (doublingExcess m c)⁻¹⁆) * (doublingExcess m c)⁻¹ := by
        rw [doublingExcess, doubleLast_mul _ hci,
          doubleLast_mul _ (fixes_last_of_toPerm_eq_one (toPerm_of_mem_treeSubgroup hY)),
          doubleLast_inv hc,
          show doubleLast m c = doublingExcess m c * ι c by simp [doublingExcess, ι],
          show doubleLast m Y = doublingExcess m Y * ι Y by simp [doublingExcess, ι]]
        simp only [commutatorElement_def, map_mul, map_inv, ι]
        group
      rw [e]
      exact conjR (mul_mem (conjR hYR (toPerm_inclusion_last _ _))
        (commutator_mem_loopTerm hY' (inv_mem (doublingExcess_mem_range hc)))) hρ
    by_cases hu : toPerm u (Fin.last m) = Fin.last m
    · refine conjugated u X hu hXT ?_
      have hy₁ : toPerm (inclusion m.le_succ y) = 1 :=
        toPerm_inclusion _ _ (toPerm_of_mem_treeSubgroup hy)
      have hf : toPerm (lastLoops m φ) = 1 := toPerm_lastLoops φ
      set b := doublingExcess m (lastLoops m φ) with hb
      have hbΛ := doublingExcess_mem_range (fixes_last_of_toPerm_eq_one hf)
      have keep := fun {x : BraidGroup (m + 1)} (hx : toPerm x = 1) =>
        fixes_last_of_toPerm_eq_one hx
      have r₂ := inv_mem (commutator_mem_loopTerm (d := d) hXT hbΛ)
      rw [commutatorElement_inv] at r₂
      have e : doublingExcess m X = ⁅ι (inclusion m.le_succ y), b⁆ * ⁅b, ι X⁆ := by
        rw [doublingExcess, show X = inclusion m.le_succ y * lastLoops m φ *
            (inclusion m.le_succ y)⁻¹ * (lastLoops m φ)⁻¹ from commutatorElement_def _ _,
          doubleLast_mul _ (keep (by rw [map_inv, hf, inv_one])),
          doubleLast_mul _ (keep (by rw [map_inv, hy₁, inv_one])), doubleLast_mul _ (keep hf),
          doubleLast_inv (keep hy₁), doubleLast_inv (keep hf), doubleLast_inclusion,
          show doubleLast m (lastLoops m φ) = b * ι (lastLoops m φ) by
            simp [hb, doublingExcess, ι]]
        simp only [commutatorElement_def, map_mul, map_inv, ι]
        group
      rw [e]
      exact mul_mem (commutator_mem_loopTerm (inclusion_mem_treeSubgroup hy) hbΛ) r₂
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := by
        refine ⟨m - 1, ?_⟩
        rcases m with _ | m
        · exact absurd (Fin.ext (by omega)) hu
        · omega
      set j := (toPerm u).symm (Fin.last (k + 1))
      have hj : j ≠ Fin.last (k + 1) := fun h => hu (by
        conv_lhs => rw [← h]
        exact (toPerm u).apply_symm_apply _)
      obtain ⟨j', hj'⟩ := Fin.exists_castSucc_eq.2 hj
      set σ' := natGen (k + 2) k
      set τ₀ := toLast k j'
      set w := σ' * inclusion (k + 1).le_succ τ₀
      have hw : toPerm w j = Fin.last (k + 1) := by
        rw [map_mul, Equiv.Perm.mul_apply, ← hj', toPerm_inclusion_castSucc, toPerm_toLast,
          toPerm_natGen (k + 1) (by omega)]
        exact Equiv.swap_apply_left _ _
      have hc : toPerm (u * w⁻¹) (Fin.last (k + 1)) = Fin.last (k + 1) := by
        rw [map_mul, Equiv.Perm.mul_apply, map_inv, Equiv.Perm.inv_def,
          show (toPerm w).symm (Fin.last (k + 1)) = j by rw [Equiv.symm_apply_eq, hw]]
        exact (toPerm u).apply_symm_apply _
      have hY : w * X * w⁻¹ = ⁅insertBeforeLast (k + 1) (τ₀ * y * τ₀⁻¹),
          σ' * lastLoops (k + 1) (loopAction τ₀ φ) * σ'⁻¹⁆ := by
        rw [lastLoops_loopAction, insertBeforeLast_apply]
        simp only [X, w, σ', commutatorElement_def, map_mul, map_inv]
        group
      have hy' : τ₀ * y * τ₀⁻¹ ∈ treeSubgroup d (k + 1) :=
        (treeSubgroup_normal _ _).conj_mem _ hy τ₀
      have hYR : doublingExcess (k + 1) (w * X * w⁻¹) ∈ R := by
        rw [hY]
        exact doublingExcess_turned_commutator hy' (doublingExcess_mem_loopTerm hy') ⟨_, rfl⟩
      have := conjugated (u * w⁻¹) (w * X * w⁻¹) hc
        ((treeSubgroup_normal _ _).conj_mem _ hXT w) hYR
      convert this using 2
      group

end Canon.BraidGroup
