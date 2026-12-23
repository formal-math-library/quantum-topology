import Canon.Other.Proofs.Lemmas.FiniteType.BandCalculus.TreeDoubling

/-!
# Any leaf of a tree may be the root

The braids of degree `d` on `d + 2` strands are loops of the last strand in that degree: when the
last strand is forgotten they become trivial, and doubling it shows that they are what the excess
leaves when it is forgotten. So every conjugate of the braid of a tree is such a loop.

## Main definitions

* `Canon.BraidGroup.forgetLastStrand`: the last strand forgotten.

## Main results

* `Canon.BraidGroup.conj_treeWord_mem_loopTerm`
-/

noncomputable section

namespace Canon.BraidGroup

open scoped commutatorElement

variable {d m k : ℕ}

/-! ### Forgetting the last strand -/

/-- The braid on the other strands that is left when the last strand is forgotten; a homomorphism
on the braids that keep the last position. -/
def forgetLastStrand (m : ℕ) (x : BraidGroup (m + 1)) : BraidGroup m :=
  (coordinates m x).1.right

theorem forgetLastStrand_lastLoops_mul (f : FreeGroup (Fin m)) (b : BraidGroup m) :
    forgetLastStrand m (lastLoops m f * inclusion m.le_succ b) = b := by
  rw [lastLoops, ← ofCombed_inl, ← ofCombed_inr, ← map_mul, forgetLastStrand, coordinates_ofCombed]
  simp

theorem forgetLastStrand_of_mem_range {g : BraidGroup (m + 1)} (hg : g ∈ (lastLoops m).range) :
    forgetLastStrand m g = 1 := by
  obtain ⟨f, rfl⟩ := hg
  simpa using forgetLastStrand_lastLoops_mul f 1

theorem forgetLastStrand_inclusion (b : BraidGroup m) :
    forgetLastStrand m (inclusion m.le_succ b) = b := by
  simpa using forgetLastStrand_lastLoops_mul 1 b

theorem forgetLastStrand_mul {x y : BraidGroup (m + 1)}
    (hx : toPerm x (Fin.last m) = Fin.last m) (hy : toPerm y (Fin.last m) = Fin.last m) :
    forgetLastStrand m (x * y) = forgetLastStrand m x * forgetLastStrand m y := by
  obtain ⟨a, rfl⟩ := exists_ofCombed_of_fixes_last m hx
  obtain ⟨b, rfl⟩ := exists_ofCombed_of_fixes_last m hy
  simp [forgetLastStrand, ← map_mul, coordinates_ofCombed]

theorem forgetLastStrand_inv {x : BraidGroup (m + 1)} (hx : toPerm x (Fin.last m) = Fin.last m) :
    forgetLastStrand m x⁻¹ = (forgetLastStrand m x)⁻¹ := by
  obtain ⟨a, rfl⟩ := exists_ofCombed_of_fixes_last m hx
  simp [forgetLastStrand, ← map_inv, coordinates_ofCombed]

theorem forgetLastStrand_commutator {x y : BraidGroup (m + 1)} (hx : toPerm x = 1)
    (hy : toPerm y = 1) :
    forgetLastStrand m ⁅x, y⁆ = ⁅forgetLastStrand m x, forgetLastStrand m y⁆ := by
  simp only [commutatorElement_def]
  rw [forgetLastStrand_mul, forgetLastStrand_mul, forgetLastStrand_mul, forgetLastStrand_inv,
    forgetLastStrand_inv] <;> exact fixes_last_of_toPerm_eq_one (by simp [hx, hy])

theorem insertBeforeLast_mem_range {g : BraidGroup (k + 1)} (hg : g ∈ (lastLoops k).range) :
    insertBeforeLast (k + 1) g ∈ (lastLoops (k + 1)).range := by
  suffices h : (lastLoops k).range ≤ Subgroup.comap (insertBeforeLast (k + 1))
      (lastLoops (k + 1)).range from h hg
  rw [lastLoops, FreeGroup.range_lift_eq_closure, Subgroup.closure_le]
  rintro _ ⟨j, rfl⟩
  exact ⟨FreeGroup.of j.castSucc, by simp [lastLoops, lastLoop_castSucc, insertBeforeLast_apply]⟩

theorem forgetLastStrand_insertBeforeLast {x : BraidGroup (k + 1)}
    (hx : toPerm x (Fin.last k) = Fin.last k) :
    forgetLastStrand (k + 1) (insertBeforeLast (k + 1) x) =
      inclusion k.le_succ (forgetLastStrand k x) := by
  obtain ⟨f, b, rfl⟩ := exists_lastLoops_mul_inclusion hx
  obtain ⟨f', hf'⟩ := insertBeforeLast_mem_range (g := lastLoops k f) ⟨f, rfl⟩
  have e : insertBeforeLast (k + 1) (inclusion k.le_succ b) =
      inclusion (k + 1).le_succ (inclusion k.le_succ b) := by
    have hc : Commute (natGen (k + 2) k) (inclusion (k + 1).le_succ (inclusion k.le_succ b)) := by
      rw [inclusion_inclusion]
      exact (commute_inclusion _ (fun a ha => commute_natGen (Or.inl (by omega))) b).symm
    rw [insertBeforeLast_apply, hc.eq, mul_inv_cancel_right]
  rw [map_mul, ← hf', e, forgetLastStrand_lastLoops_mul, forgetLastStrand_lastLoops_mul]

/-- A loop turned to the position before the last becomes a loop when the last strand is
forgotten. -/
theorem forgetLastStrand_turned_mem_range {g : BraidGroup (k + 2)}
    (hg : g ∈ (lastLoops (k + 1)).range) :
    forgetLastStrand (k + 1) (natGen (k + 2) k * g * (natGen (k + 2) k)⁻¹) ∈
      (lastLoops k).range := by
  set s := natGen (k + 2) k
  suffices h : toPerm (s * g * s⁻¹) = 1 ∧
      forgetLastStrand (k + 1) (s * g * s⁻¹) ∈ (lastLoops k).range from h.2
  rw [lastLoops, FreeGroup.range_lift_eq_closure] at hg
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨j, rfl⟩ := hg
    refine ⟨by simp [toPerm_lastLoop], ?_⟩
    induction j using Fin.lastCases with
    | last =>
      rw [lastLoop_last, show s * s ^ 2 * s⁻¹ = s ^ 2 by group,
        forgetLastStrand_of_mem_range ⟨FreeGroup.of (Fin.last k), by
          simp [lastLoops, lastLoop_last, s]⟩]
      exact one_mem _
    | cast j =>
      have hs : toPerm (s ^ 2) (Fin.last (k + 1)) = Fin.last (k + 1) := by simp [s]
      have hr : forgetLastStrand (k + 1) (s ^ 2) = 1 :=
        forgetLastStrand_of_mem_range ⟨FreeGroup.of (Fin.last k), by
          simp [lastLoops, lastLoop_last, s]⟩
      have hi := toPerm_inclusion_last (k + 1) (lastLoop k j)
      rw [lastLoop_castSucc, show s * (s * inclusion (k + 1).le_succ (lastLoop k j) * s⁻¹) * s⁻¹ =
          s ^ 2 * inclusion (k + 1).le_succ (lastLoop k j) * (s ^ 2)⁻¹ by
        simp [pow_two, mul_assoc],
        forgetLastStrand_mul (by rw [map_mul, Equiv.Perm.mul_apply, hi, hs]) (by simp [s]),
        forgetLastStrand_mul hs hi, forgetLastStrand_inv hs, forgetLastStrand_inclusion, hr]
      exact ⟨FreeGroup.of j, by simp [lastLoops]⟩
  | one => exact ⟨by simp, by simp [forgetLastStrand_of_mem_range (one_mem _), one_mem]⟩
  | mul a b _ _ ha hb =>
    rw [show s * (a * b) * s⁻¹ = (s * a * s⁻¹) * (s * b * s⁻¹) by group]
    refine ⟨by rw [map_mul, ha.1, hb.1, one_mul], ?_⟩
    rw [forgetLastStrand_mul (fixes_last_of_toPerm_eq_one ha.1) (fixes_last_of_toPerm_eq_one hb.1)]
    exact mul_mem ha.2 hb.2
  | inv a _ ha =>
    rw [show s * a⁻¹ * s⁻¹ = (s * a * s⁻¹)⁻¹ by group]
    refine ⟨by rw [map_inv, ha.1, inv_one], ?_⟩
    rw [forgetLastStrand_inv (fixes_last_of_toPerm_eq_one ha.1)]
    exact inv_mem ha.2

/-! ### Forgetting keeps the degree -/

/-- A braid of positive degree on too few strands is trivial. -/
theorem treeSubgroup_eq_bot : ∀ {d m : ℕ}, m ≤ d + 1 → treeSubgroup d m = ⊥
  | 0, m, h => by
    refine (Subgroup.eq_bot_iff_forall _).2 fun x _ => ?_
    induction x using induction_on with
    | one => rfl
    | σ_mul i x ih => exact absurd i.isLt (by omega)
    | inv_σ_mul i x ih => exact absurd i.isLt (by omega)
  | d + 1, 0, _ => rfl
  | d + 1, m + 1, h => by
    rw [treeSubgroup, treeSubgroup_eq_bot (show m ≤ d + 1 by omega)]
    simp

/-- Forgetting the last strand keeps the degree. -/
theorem forgetLastStrand_mem_treeSubgroup : ∀ {d m : ℕ} {x : BraidGroup (m + 1)},
    x ∈ treeSubgroup d (m + 1) → forgetLastStrand m x ∈ treeSubgroup d m
  | 0, m, x, hx => by
    obtain ⟨f, b, rfl⟩ :=
      exists_lastLoops_mul_inclusion (fixes_last_of_toPerm_eq_one (MonoidHom.mem_ker.1 hx))
    rw [forgetLastStrand_lastLoops_mul]
    refine MonoidHom.mem_ker.2 (Equiv.ext fun j => Fin.castSucc_injective m ?_)
    rw [← toPerm_inclusion_castSucc]
    simpa [toPerm_lastLoops] using congrArg (· j.castSucc) (MonoidHom.mem_ker.1 hx)
  | d + 1, m, x, hx => by
    let S : Subgroup (BraidGroup (m + 1)) :=
      { carrier := {z | z ∈ treeSubgroup (d + 1) (m + 1) ∧
          ∀ u, forgetLastStrand m (u * z * u⁻¹) ∈ treeSubgroup (d + 1) m}
        one_mem' := ⟨one_mem _, fun u => by simp [forgetLastStrand_of_mem_range (one_mem _)]⟩
        mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, fun u => by
          rw [show u * (a * b) * u⁻¹ = (u * a * u⁻¹) * (u * b * u⁻¹) by group,
            forgetLastStrand_mul
              (fixes_last_of_toPerm_eq_one (by simp [toPerm_of_mem_treeSubgroup ha.1]))
              (fixes_last_of_toPerm_eq_one (by simp [toPerm_of_mem_treeSubgroup hb.1]))]
          exact mul_mem (ha.2 u) (hb.2 u)⟩
        inv_mem' := fun {a} ha => ⟨inv_mem ha.1, fun u => by
          rw [show u * a⁻¹ * u⁻¹ = (u * a * u⁻¹)⁻¹ by group, forgetLastStrand_inv
            (fixes_last_of_toPerm_eq_one (by simp [toPerm_of_mem_treeSubgroup ha.1]))]
          exact inv_mem (ha.2 u)⟩ }
    have hS : S.Normal := ⟨fun z hz c => ⟨(treeSubgroup_normal _ _).conj_mem _ hz.1 c, fun u => by
      rw [show u * (c * z * c⁻¹) * u⁻¹ = (u * c) * z * (u * c)⁻¹ by group]
      exact hz.2 _⟩⟩
    suffices h : treeSubgroup (d + 1) (m + 1) ≤ S by simpa using (h hx).2 1
    refine Subgroup.normalClosure_le_normal (Subgroup.commutator_le.2 fun _ hY g hg => ?_)
    obtain ⟨y, hy, rfl⟩ := hY
    obtain ⟨φ, rfl⟩ := hg
    set X := ⁅inclusion m.le_succ y, lastLoops m φ⁆
    refine ⟨commutator_mem_treeSubgroup hy φ, fun u => ?_⟩
    have hy₁ := toPerm_inclusion m.le_succ y (toPerm_of_mem_treeSubgroup hy)
    have hX : toPerm X = 1 := toPerm_of_mem_treeSubgroup (commutator_mem_treeSubgroup hy φ)
    by_cases hu : toPerm u (Fin.last m) = Fin.last m
    · have hui : toPerm u⁻¹ (Fin.last m) = Fin.last m := by
        rw [map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_eq, hu]
      rw [forgetLastStrand_mul (by
          rw [map_mul, hX, mul_one, hu]) hui,
        forgetLastStrand_mul hu (fixes_last_of_toPerm_eq_one hX), forgetLastStrand_inv hu,
        forgetLastStrand_commutator hy₁ (toPerm_lastLoops φ),
        forgetLastStrand_of_mem_range ⟨φ, rfl⟩]
      simp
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
      have hci : toPerm (u * w⁻¹)⁻¹ (Fin.last (k + 1)) = Fin.last (k + 1) := by
        rw [map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_eq, hc]
      have hY : w * X * w⁻¹ = ⁅insertBeforeLast (k + 1) (τ₀ * y * τ₀⁻¹),
          σ' * lastLoops (k + 1) (loopAction τ₀ φ) * σ'⁻¹⁆ := by
        rw [lastLoops_loopAction, insertBeforeLast_apply]
        simp only [X, w, σ', commutatorElement_def, map_mul, map_inv]
        group
      have hy' : τ₀ * y * τ₀⁻¹ ∈ treeSubgroup d (k + 1) :=
        (treeSubgroup_normal _ _).conj_mem _ hy τ₀
      have hwX : toPerm (w * X * w⁻¹) = 1 := by simp [hX]
      rw [show u * X * u⁻¹ = (u * w⁻¹) * (w * X * w⁻¹) * (u * w⁻¹)⁻¹ by group,
        forgetLastStrand_mul (by rw [map_mul, hwX, mul_one, hc]) hci,
        forgetLastStrand_mul hc (fixes_last_of_toPerm_eq_one hwX), forgetLastStrand_inv hc]
      refine (treeSubgroup_normal _ _).conj_mem _ ?_ _
      rw [hY, forgetLastStrand_commutator
          (toPerm_of_mem_treeSubgroup (insertBeforeLast_mem_treeSubgroup hy'))
          (by simp [toPerm_lastLoops]),
        forgetLastStrand_insertBeforeLast
          (fixes_last_of_toPerm_eq_one (toPerm_of_mem_treeSubgroup hy'))]
      obtain ⟨ψ, hψ⟩ := forgetLastStrand_turned_mem_range
        (g := lastLoops (k + 1) (loopAction τ₀ φ)) ⟨_, rfl⟩
      rw [← hψ]
      exact commutator_mem_treeSubgroup (forgetLastStrand_mem_treeSubgroup hy') ψ

/-! ### Loops in a degree -/

/-- The double of the last strand commutes with the turn of the two strands made of it. -/
theorem commute_natGen_doubleLast {x : BraidGroup (m + 1)}
    (hx : toPerm x (Fin.last m) = Fin.last m) :
    Commute (natGen (m + 2) m) (doubleLast m x) := by
  refine keepLast_induction (C := fun x => Commute (natGen (m + 2) m) (doubleLast m x))
    (fun b => ?_) (fun hm => ?_) (fun x y _ hy hx' hy' => ?_) (fun x hx hx' => ?_) hx
  · rw [doubleLast_inclusion, inclusion_inclusion]
    exact (commute_inclusion _ (fun a ha => commute_natGen (Or.inl (by omega))) b).symm
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel, doubleLast_natGen_sq]
    set a := natGen (k + 3) k
    set u := natGen (k + 3) (k + 1)
    have b : a * u * a = u * a * u := natGen_braid (by omega)
    show u * (a * u ^ 2 * a) = a * u ^ 2 * a * u
    calc u * (a * u ^ 2 * a) = (u * a * u) * u * a := by simp [pow_two, mul_assoc]
      _ = a * u * (a * u * a) := by rw [← b]; group
      _ = _ := by rw [b]; simp [pow_two, mul_assoc]
  · rw [doubleLast_mul _ hy]
    exact hx'.mul_right hy'
  · rw [doubleLast_inv hx]
    exact hx'.inv_right

/-- A braid of some degree on the loops of the last strand lies in that degree on them. -/
theorem mem_loopTerm_of_mem_treeSubgroup : ∀ {d m : ℕ} {x : BraidGroup (m + 1)},
    x ∈ treeSubgroup d (m + 1) → x ∈ (lastLoops m).range → x ∈ loopTerm d m
  | 0, _, _, _, hx => hx
  | d + 1, m, x, hx, hxΛ => by
    set s := natGen (m + 2) m
    set e := doublingExcess m x
    have he : e ∈ loopTerm (d + 1) (m + 1) := doublingExcess_mem_loopTerm hx
    have hx₁ := toPerm_of_mem_treeSubgroup hx
    have he₁ : toPerm e = 1 := toPerm_doublingExcess hx₁
    have hkeep := fixes_last_of_toPerm_eq_one hx₁
    have key : e * inclusion (m + 1).le_succ x = s * e * s⁻¹ * insertBeforeLast (m + 1) x := by
      have h := (commute_natGen_doubleLast hkeep).eq
      rw [show doubleLast m x = e * inclusion (m + 1).le_succ x by simp [e, doublingExcess]] at h
      show _ = s * e * s⁻¹ * (s * inclusion (m + 1).le_succ x * s⁻¹)
      change s * _ = _ * s at h
      calc _ = s * (e * inclusion (m + 1).le_succ x) * s⁻¹ := by rw [h, mul_inv_cancel_right]
        _ = _ := by group
    have hse : toPerm (s * e * s⁻¹) = 1 := by simp [he₁]
    have key' := congrArg (forgetLastStrand (m + 1)) key
    rw [forgetLastStrand_mul (fixes_last_of_toPerm_eq_one he₁) (toPerm_inclusion_last _ _),
      forgetLastStrand_mul (fixes_last_of_toPerm_eq_one hse) (toPerm_insertBeforeLast hkeep),
      forgetLastStrand_inclusion, forgetLastStrand_insertBeforeLast hkeep,
      forgetLastStrand_of_mem_range (loopTerm_le_range _ _ he),
      forgetLastStrand_of_mem_range hxΛ, map_one, one_mul, mul_one] at key'
    rw [key']
    let K : Subgroup (BraidGroup (m + 2)) :=
      { carrier := {r | toPerm r = 1 ∧
          forgetLastStrand (m + 1) (s * r * s⁻¹) ∈ loopTerm (d + 1) m}
        one_mem' := ⟨map_one _, by simp [forgetLastStrand_of_mem_range (one_mem _), one_mem]⟩
        mul_mem' := fun {a b} ha hb => ⟨by rw [map_mul, ha.1, hb.1, one_mul], by
          rw [show s * (a * b) * s⁻¹ = (s * a * s⁻¹) * (s * b * s⁻¹) by group,
            forgetLastStrand_mul (fixes_last_of_toPerm_eq_one (by simp [ha.1]))
              (fixes_last_of_toPerm_eq_one (by simp [hb.1]))]
          exact mul_mem ha.2 hb.2⟩
        inv_mem' := fun {a} ha => ⟨by rw [map_inv, ha.1, inv_one], by
          rw [show s * a⁻¹ * s⁻¹ = (s * a * s⁻¹)⁻¹ by group,
            forgetLastStrand_inv (fixes_last_of_toPerm_eq_one (by simp [ha.1]))]
          exact inv_mem ha.2⟩ }
    suffices h : loopTerm (d + 1) (m + 1) ≤ K from (h he).2
    refine Subgroup.commutator_le.2 fun _ hY g hg => ?_
    obtain ⟨y, hy, rfl⟩ := hY
    have hy₁ := toPerm_of_mem_treeSubgroup hy
    have hg₁ : toPerm g = 1 := MonoidHom.mem_ker.1 (lastLoops_range_le_pure hg)
    refine ⟨by simp [commutatorElement_def, toPerm_inclusion _ _ hy₁, hg₁], ?_⟩
    rw [conjugate_commutatorElement, ← insertBeforeLast_apply, forgetLastStrand_commutator
        (toPerm_of_mem_treeSubgroup (insertBeforeLast_mem_treeSubgroup hy)) (by simp [hg₁]),
      forgetLastStrand_insertBeforeLast (fixes_last_of_toPerm_eq_one hy₁)]
    exact commutator_mem_loopTerm (forgetLastStrand_mem_treeSubgroup hy)
      (forgetLastStrand_turned_mem_range hg)

/-- A braid of degree `d` on `d + 2` strands is a loop of the last one in that degree. -/
theorem treeSubgroup_le_loopTerm (d : ℕ) : treeSubgroup d (d + 2) ≤ loopTerm d (d + 1) := by
  intro x hx
  refine mem_loopTerm_of_mem_treeSubgroup hx ?_
  obtain ⟨f, b, rfl⟩ :=
    exists_lastLoops_mul_inclusion (fixes_last_of_toPerm_eq_one (toPerm_of_mem_treeSubgroup hx))
  have hb := forgetLastStrand_mem_treeSubgroup hx
  rw [forgetLastStrand_lastLoops_mul, treeSubgroup_eq_bot le_rfl, Subgroup.mem_bot] at hb
  rw [hb, map_one, mul_one]
  exact ⟨f, rfl⟩

/-- Every conjugate of the braid of a tree is a loop of the last strand in the degree of the
tree: any leaf may be the root. -/
theorem conj_treeWord_mem_loopTerm {N : ℕ} {t : BraidWord (N + 2)}
    (ht : BraidWord.IsTreeWord N t) (u : BraidGroup (N + 2)) :
    u * ofWord t * u⁻¹ ∈ loopTerm N (N + 1) :=
  treeSubgroup_le_loopTerm N
    ((treeSubgroup_normal _ _).conj_mem _ (ofWord_mem_treeSubgroup ht) u)

end Canon.BraidGroup
