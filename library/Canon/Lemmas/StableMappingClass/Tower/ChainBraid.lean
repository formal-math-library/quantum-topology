/-
Braid automorphisms of the standard chain.
-/
import Canon.Lemmas.StableMappingClass.Tower.StandardChain
import Canon.Lemmas.StableMappingClass.Tower.FirstHandles

/-!
# The braid automorphisms of the standard chain

For neighbouring loops `c t, c (t + 1)` of the chain the automorphism `c t ↦ c (t + 1)`,
`c (t + 1) ↦ c (t + 1) * (c t)⁻¹ * c (t + 1)`, fixing the other loops, fixes the relator.  Inside
one handle it is the twist `a ↦ a b⁻¹`.  It commutes with every automorphism that fixes the relator
and the loops from `t` on, because those preserve the part of the group that it fixes.

## Main definitions

* `StableMappingClass.Tower.handleBraid`, `StableMappingClass.Tower.bridgeBraid`.

## Main results

* `StableMappingClass.Tower.exists_chainBraid`.
-/

open scoped commutatorElement
open Surface Surface.Johnson

noncomputable section

namespace StableMappingClass.Tower

variable {g : ℕ}

/-- An automorphism that fixes the handles `< m` fixes the factor on them pointwise. -/
theorem map_eq_self_of_mem_firstHandles {α : MulAut (FreeGroup (Fin g ⊕ Fin g))} {m : ℕ}
    (h : ∀ j : Fin g, j.1 < m → α (genA j) = genA j ∧ α (genB j) = genB j)
    {u : FreeGroup (Fin g ⊕ Fin g)} (hu : u ∈ firstHandles g m) : α u = u := by
  induction hu using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨x, hx, rfl⟩ := hy
    rcases x with j | j
    exacts [(h j hx).1, (h j hx).2]
  | one => exact map_one α
  | mul y z _ _ hy hz => rw [map_mul, hy, hz]
  | inv y _ hy => rw [map_inv, hy]

/-- An automorphism that fixes the tail at `m` and the handles `< m` fixes the earlier tails. -/
theorem map_chainTail_of_le {α : MulAut (FreeGroup (Fin g ⊕ Fin g))} {m : ℕ} (hm : m ≤ g)
    (hT : α (chainTail g m) = chainTail g m)
    (hlow : ∀ j : Fin g, j.1 < m → α (genA j) = genA j ∧ α (genB j) = genB j) :
    ∀ i ≤ m, α (chainTail g i) = chainTail g i := by
  suffices key : ∀ d i, i + d = m → α (chainTail g i) = chainTail g i from
    fun i hi => key (m - i) i (by omega)
  intro d
  induction d with
  | zero => intro i hi; obtain rfl : i = m := by omega
            exact hT
  | succ d ih =>
    intro i hi
    obtain ⟨ha, hb⟩ := hlow ⟨i, by omega⟩ (by change i < m; omega)
    rw [show chainTail g i = chainTail g (⟨i, by omega⟩ : Fin g).1 from rfl, chainTail_eq,
      map_mul, map_mul, map_mul, map_inv, ha, hb, ih (i + 1) (by omega)]

/-- An automorphism fixing handles and tails fixes the loops of the chain. -/
theorem map_chainLoop_eq_self {α : MulAut (FreeGroup (Fin g ⊕ Fin g))} {i : Fin (2 * g)}
    (hT : α (chainTail g (i.1 / 2 + 1)) = chainTail g (i.1 / 2 + 1))
    (ha : α (genA ⟨i / 2, by omega⟩) = genA ⟨i / 2, by omega⟩)
    (hb : i.1 % 2 = 0 → α (genB ⟨i / 2, by omega⟩) = genB ⟨i / 2, by omega⟩) :
    α (chainLoop g i) = chainLoop g i := by
  rw [chainLoop]
  split_ifs with h
  · rw [map_mul, map_mul, hT, ha, hb h]
  · rw [map_mul, hT, ha]

/-! ### Inside one handle -/

/-- The twist `a j ↦ a j (b j)⁻¹`. -/
def handleBraid (j : Fin g) : MulAut (FreeGroup (Fin g ⊕ Fin g)) :=
  autOfImages (fun x => if x = .inl j then genA j * (genB j)⁻¹ else FreeGroup.of x)
    (fun x => if x = .inl j then genA j * genB j else FreeGroup.of x)
    (fun x => by by_cases hx : x = .inl j <;> simp [hx])
    (fun x => by by_cases hx : x = .inl j <;> simp [hx])

/-- The twist fixes the relator. -/
theorem handleBraid_mem (j : Fin g) : handleBraid j ∈ wordStabilizer g := by
  refine mem_wordStabilizer ?_
  congr 1
  refine List.ofFn_inj.2 (funext fun i => ?_)
  by_cases hi : i = j <;> simp [handleBraid, hi, commutatorElement_def, mul_assoc]

/-- The twist fixes the other handles and `b j`. -/
theorem handleBraid_fix (j : Fin g) :
    handleBraid j (genA j) = genA j * (genB j)⁻¹ ∧ handleBraid j (genB j) = genB j ∧
      ∀ i, i ≠ j → handleBraid j (genA i) = genA i ∧ handleBraid j (genB i) = genB i := by
  refine ⟨by simp [handleBraid], by simp [handleBraid], fun i hi => ?_⟩
  simp [handleBraid, hi]

/-- The twist on the chain, and what it commutes with. -/
theorem handleBraid_spec (j : Fin g) :
    (∀ i : Fin (2 * g), i.1 ≠ 2 * j → i.1 ≠ 2 * j + 1 →
        handleBraid j (chainLoop g i) = chainLoop g i) ∧
      handleBraid j (chainLoop g ⟨2 * j, by omega⟩) = chainLoop g ⟨2 * j + 1, by omega⟩ ∧
      ∀ θ ∈ wordStabilizer g,
        (∀ i : Fin (2 * g), 2 * (j : ℕ) ≤ i.1 → θ (chainLoop g i) = chainLoop g i) →
          Commute (handleBraid j) θ := by
  obtain ⟨hA, hB, hne⟩ := handleBraid_fix j
  have hT : ∀ m : ℕ, handleBraid j (chainTail g m) = chainTail g m := by
    have hhigh : ∀ m, (j : ℕ) < m → handleBraid j (chainTail g m) = chainTail g m := fun m hm =>
      map_chainTail fun i hi => hne i (by rintro rfl; omega)
    have hj : handleBraid j (chainTail g j) = chainTail g j := by
      rw [chainTail_eq, map_mul, map_mul, map_mul, map_inv, hA, hB, hhigh _ (Nat.lt_succ_self _)]
      group
    intro m
    rcases Nat.lt_or_ge (j : ℕ) m with hm | hm
    · exact hhigh m hm
    · exact map_chainTail_of_le j.isLt.le hj (fun i hi => hne i (by rintro rfl; omega)) m hm
  refine ⟨fun i h h' => ?_, ?_, fun θ hθ hfix => ?_⟩
  · have hij : (⟨i / 2, by omega⟩ : Fin g) ≠ j := fun e => by
      have := congrArg Fin.val e
      simp only at this
      omega
    exact map_chainLoop_eq_self (hT _) (hne _ hij).1 fun _ => (hne _ hij).2
  · rw [chainLoop_two_mul, chainLoop_two_mul_add_one, map_mul, map_mul, hA, hB, hT]
    group
  · have hh := fixes_of_fixes_chainLoop (m := (j : ℕ)) (θ := θ) hfix
    refine MulEquiv.ext fun u => DFunLike.congr_fun
      (FreeGroup.ext_hom (((handleBraid j) * θ).toMonoidHom) ((θ * handleBraid j).toMonoidHom)
        fun x => ?_) u
    simp only [MulEquiv.coe_toMonoidHom, MulAut.mul_apply]
    rcases lt_or_ge (Sum.elim id id x).1 j.1 with hx | hx
    · have hxj : Sum.elim id id x ≠ j := fun e => by rw [e] at hx; omega
      have hbx : handleBraid j (FreeGroup.of x) = FreeGroup.of x := by
        rcases x with i | i
        exacts [(hne i hxj).1, (hne i hxj).2]
      rw [hbx, map_eq_self_of_mem_firstHandles (fun i hi => hne i (by rintro rfl; omega))
        (map_mem_firstHandles j.isLt.le hθ hh (of_mem_firstHandles hx))]
    · have hθx : θ (FreeGroup.of x) = FreeGroup.of x := by
        rcases x with i | i
        exacts [(hh i hx).1, (hh i hx).2]
      rw [hθx]
      rcases x with i | i <;> by_cases hi : i = j
      · subst hi
        rw [hA, map_mul, map_inv, (hh i hx).1, (hh i hx).2]
      · rw [(hne i hi).1, hθx]
      · subst hi
        rw [hB, hθx]
      · rw [(hne i hi).2, hθx]

/-! ### Between two handles -/

/-- The conjugate `u a u⁻¹` of `a q` by `u = a q b q (a q)⁻¹`. -/
abbrev bridgeWord (q : Fin g) : FreeGroup (Fin g ⊕ Fin g) :=
  genA q * genB q * genA q * (genB q)⁻¹ * (genA q)⁻¹

/-- The images of the braid between the handles `p` and `q`. -/
def bridgeGen (p q : Fin g) (x : Fin g ⊕ Fin g) : FreeGroup (Fin g ⊕ Fin g) :=
  if x = .inl p then bridgeWord q * genA p * (bridgeWord q)⁻¹
  else if x = .inr p then
    bridgeWord q * (genA p)⁻¹ * (bridgeWord q)⁻¹ * genA p * genB p * genA p * (bridgeWord q)⁻¹
  else if x = .inr q then
    genB q * genA q * (genB q)⁻¹ * (genA q)⁻¹ * (genA p)⁻¹ * genA q * genB q
  else FreeGroup.of x

/-- The images of the inverse braid. -/
def bridgeInvGen (p q : Fin g) (x : Fin g ⊕ Fin g) : FreeGroup (Fin g ⊕ Fin g) :=
  if x = .inl p then genA p * (bridgeWord q)⁻¹ * genA p * bridgeWord q * (genA p)⁻¹
  else if x = .inr p then
    genA p * (bridgeWord q)⁻¹ * (genA p)⁻¹ * bridgeWord q * genB p * bridgeWord q * (genA p)⁻¹
  else if x = .inr q then (genA q)⁻¹ * genA p * genA q * genB q * (genA q)⁻¹
  else FreeGroup.of x

/-- The braid between two handles. -/
def bridgeBraid {p q : Fin g} (h : p ≠ q) : MulAut (FreeGroup (Fin g ⊕ Fin g)) :=
  autOfImages (bridgeGen p q) (bridgeInvGen p q)
    (fun x => by
      rcases (by tauto : x = .inl p ∨ x = .inr p ∨ x = .inr q ∨
        (x ≠ .inl p ∧ x ≠ .inr p ∧ x ≠ .inr q)) with rfl | rfl | rfl | ⟨h₁, h₂, h₃⟩
      all_goals simp [bridgeGen, bridgeInvGen, bridgeWord, h.symm, *]
      all_goals group)
    (fun x => by
      rcases (by tauto : x = .inl p ∨ x = .inr p ∨ x = .inr q ∨
        (x ≠ .inl p ∧ x ≠ .inr p ∧ x ≠ .inr q)) with rfl | rfl | rfl | ⟨h₁, h₂, h₃⟩
      all_goals simp [bridgeGen, bridgeInvGen, bridgeWord, h.symm, *]
      all_goals group)

/-- The values of the braid. -/
theorem bridgeBraid_apply {p q : Fin g} (h : p ≠ q) :
    bridgeBraid h (genA p) = bridgeWord q * genA p * (bridgeWord q)⁻¹ ∧
      bridgeBraid h (genB p) =
        bridgeWord q * (genA p)⁻¹ * (bridgeWord q)⁻¹ * genA p * genB p * genA p *
          (bridgeWord q)⁻¹ ∧
      bridgeBraid h (genA q) = genA q ∧
      bridgeBraid h (genB q) =
        genB q * genA q * (genB q)⁻¹ * (genA q)⁻¹ * (genA p)⁻¹ * genA q * genB q ∧
      ∀ i, i ≠ p → i ≠ q →
        bridgeBraid h (genA i) = genA i ∧ bridgeBraid h (genB i) = genB i := by
  refine ⟨?_, ?_, ?_, ?_, fun i h₁ h₂ => ⟨?_, ?_⟩⟩ <;>
    simp [bridgeBraid, bridgeGen, h.symm, *]

/-- The braid fixes the relator. -/
theorem bridgeBraid_mem {n : ℕ} (k : Fin n) :
    bridgeBraid (Fin.castSucc_lt_succ (i := k)).ne ∈ wordStabilizer (n + 1) := by
  obtain ⟨hAp, hBp, hAq, hBq, hne⟩ := bridgeBraid_apply (Fin.castSucc_lt_succ (i := k)).ne
  refine mem_wordStabilizer_of_adjacent k hne ?_
  rw [hAp, hBp, hAq, hBq]
  simp only [bridgeWord, commutatorElement_def]
  group

/-- The braid on the chain, and what it commutes with. -/
theorem bridgeBraid_spec {p q : Fin g} (h : p ≠ q) (hq : (q : ℕ) = p + 1) :
    (∀ i : Fin (2 * g), i.1 ≠ 2 * p + 1 → i.1 ≠ 2 * q →
        bridgeBraid h (chainLoop g i) = chainLoop g i) ∧
      bridgeBraid h (chainLoop g ⟨2 * p + 1, by omega⟩) = chainLoop g ⟨2 * q, by omega⟩ ∧
      ∀ θ ∈ wordStabilizer g,
        (∀ i : Fin (2 * g), 2 * (p : ℕ) + 1 ≤ i.1 → θ (chainLoop g i) = chainLoop g i) →
          Commute (bridgeBraid h) θ := by
  obtain ⟨hAp, hBp, hAq, hBq, hne⟩ := bridgeBraid_apply h
  set β := bridgeBraid h
  have hhigh : ∀ m, (q : ℕ) < m → β (chainTail g m) = chainTail g m := fun m hm =>
    map_chainTail fun i hi => hne i (by rintro rfl; omega) (by rintro rfl; omega)
  have hlow : ∀ i : Fin g, i.1 < p.1 → β (genA i) = genA i ∧ β (genB i) = genB i := fun i hi =>
    hne i (by rintro rfl; omega) (by rintro rfl; omega)
  have hTq : β (chainTail g (p + 1)) = bridgeWord q * (genA p)⁻¹ * chainTail g (p + 1) := by
    rw [← hq, chainTail_eq, map_mul, map_mul, map_mul, map_inv, hAq, hBq,
      hhigh _ (Nat.lt_succ_self _)]
    simp only [bridgeWord]
    group
  have hTp : β (chainTail g p) = chainTail g p := by
    rw [chainTail_eq, map_mul, map_mul, map_mul, map_inv, hAp, hBp, hTq]
    simp only [bridgeWord]
    group
  have hT : ∀ m, m ≠ (q : ℕ) → β (chainTail g m) = chainTail g m := fun m hm => by
    rcases Nat.lt_or_ge (q : ℕ) m with hlt | hge
    · exact hhigh m hlt
    · exact map_chainTail_of_le p.isLt.le hTp hlow m (by omega)
  refine ⟨fun i h₁ h₂ => ?_, ?_, fun θ hθ hfix => ?_⟩
  · by_cases hp : i.1 = 2 * p
    · rw [show i = ⟨2 * p, by omega⟩ from Fin.ext hp, chainLoop_two_mul, map_mul, map_mul, hAp, hBp,
          hTq]
      simp only [bridgeWord]
      group
    · by_cases hq' : i.1 = 2 * q + 1
      · rw [show i = ⟨2 * q + 1, by omega⟩ from Fin.ext hq', chainLoop_two_mul_add_one, map_mul,
            hAq, hhigh _ (Nat.lt_succ_self _)]
      · have hip : (⟨i / 2, by omega⟩ : Fin g) ≠ p := fun e => by
          have := congrArg Fin.val e
          simp only at this
          omega
        have hiq : (⟨i / 2, by omega⟩ : Fin g) ≠ q := fun e => by
          have := congrArg Fin.val e
          simp only at this
          omega
        exact map_chainLoop_eq_self (hT _ (by omega)) (hne _ hip hiq).1
          fun _ => (hne _ hip hiq).2
  · rw [chainLoop_two_mul_add_one, chainLoop_two_mul, map_mul, hAp, hTq, ← hq, chainTail_eq]
    simp only [bridgeWord]
    group
  · have hh := fixes_of_fixes_chainLoop (m := (p : ℕ) + 1) (θ := θ)
      fun i hi => hfix i (by omega)
    have hTθ : θ (chainTail g (p + 1)) = chainTail g (p + 1) := map_chainTail hh
    have hθA : θ (genA p) = genA p := by
      have := hfix ⟨2 * p + 1, by omega⟩ le_rfl
      rwa [chainLoop_two_mul_add_one, map_mul, hTθ, mul_left_inj] at this
    obtain ⟨hH, hM⟩ := map_mem_cutFactor hθ hθA hh
    have hz : θ (bridgeWord q * (genA p)⁻¹) = bridgeWord q * (genA p)⁻¹ := by
      simp only [bridgeWord, map_mul, map_inv, hθA, (hh q hq.ge).1, (hh q hq.ge).2]
    have hloop : β (midLoop p) = midLoop p * (bridgeWord q * (genA p)⁻¹)⁻¹ := by
      rw [midLoop, map_mul, map_mul, map_inv, hAp, hBp]
      simp only [bridgeWord]
      group
    have hfixH : ∀ v ∈ cutFactor p, β v = v := fun v hv => by
      rw [cutFactor, firstHandles, Subgroup.zpowers_eq_closure, ← Subgroup.closure_union] at hv
      induction hv using Subgroup.closure_induction with
      | mem y hy =>
        rcases hy with ⟨x, hx, rfl⟩ | rfl
        · rcases x with i | i
          exacts [(hlow i hx).1, (hlow i hx).2]
        · rw [map_mul, map_mul, map_inv, hloop, hAp]
          group
      | one => exact map_one β
      | mul y z _ _ hy hz => rw [map_mul, hy, hz]
      | inv y _ hy => rw [map_inv, hy]
    have hA' : β (θ (genA p)) = θ (β (genA p)) := by
      rw [hθA, hAp]
      simp only [bridgeWord, map_mul, map_inv, hθA, (hh q hq.ge).1, (hh q hq.ge).2]
    have hmid : β (θ (midLoop p)) = θ (β (midLoop p)) := by
      rw [show θ (midLoop p) = θ (midLoop p) * (midLoop p)⁻¹ * midLoop p by group, map_mul,
        hfixH _ hM, hloop, map_mul, map_inv, hz]
      group
    refine MulEquiv.ext fun u => DFunLike.congr_fun
      (FreeGroup.ext_hom ((β * θ).toMonoidHom) ((θ * β).toMonoidHom) fun x => ?_) u
    simp only [MulEquiv.coe_toMonoidHom, MulAut.mul_apply]
    rcases lt_trichotomy (Sum.elim id id x).1 p.1 with hx | hx | hx
    · have hmem : FreeGroup.of x ∈ cutFactor p :=
        Subgroup.mem_sup_left (of_mem_firstHandles hx)
      rw [hfixH _ hmem, hfixH _ (hH _ hmem)]
    · rcases x with i | i
      · obtain rfl : i = p := Fin.ext hx
        exact hA'
      · obtain rfl : i = p := Fin.ext hx
        rw [show FreeGroup.of (Sum.inr i) = (genA i)⁻¹ * midLoop i * genA i by
          simp [midLoop, mul_assoc]]
        simp only [map_mul, map_inv, hA', hmid]
    · have hθx : θ (FreeGroup.of x) = FreeGroup.of x := by
        rcases x with i | i
        exacts [(hh i hx).1, (hh i hx).2]
      rw [hθx]
      rcases x with i | i <;> by_cases hi : i = q
      · subst hi
        rw [hAq, hθx]
      · rw [(hne i (by rintro rfl; exact lt_irrefl _ hx) hi).1, hθx]
      · subst hi
        rw [hBq]
        simp only [map_mul, map_inv, hθA, (hh i hx).1, (hh i hx).2]
      · rw [(hne i (by rintro rfl; exact lt_irrefl _ hx) hi).2, hθx]

/-- For neighbouring loops of the chain there is an automorphism fixing the relator, the other
loops and the handles below, that carries the first to the second and commutes with every
automorphism fixing the relator and the loops from the first on. -/
theorem exists_chainBraid (t : Fin (2 * g)) (ht : t.1 + 1 < 2 * g) :
    ∃ β ∈ wordStabilizer g,
      β (chainLoop g t) = chainLoop g ⟨t + 1, ht⟩ ∧
      (∀ i : Fin (2 * g), i.1 < t.1 ∨ t.1 + 1 < i.1 → β (chainLoop g i) = chainLoop g i) ∧
      (∀ j : Fin g, 2 * j.1 + 1 < t.1 → β (genA j) = genA j ∧ β (genB j) = genB j) ∧
      ∀ θ ∈ wordStabilizer g,
        (∀ i : Fin (2 * g), t.1 ≤ i.1 → θ (chainLoop g i) = chainLoop g i) → Commute β θ := by
  obtain ⟨t, ht'⟩ := t
  rcases Nat.even_or_odd' t with ⟨j, rfl | rfl⟩
  · obtain ⟨hfix, hval, hcomm⟩ := handleBraid_spec (⟨j, by omega⟩ : Fin g)
    refine ⟨_, handleBraid_mem _, hval, fun i hi => hfix i ?_ ?_, fun i hi => ?_, hcomm⟩
    · simp only at hi ⊢; omega
    · simp only at hi ⊢; omega
    · exact (handleBraid_fix _).2.2 i fun e => by
        subst e
        simp only at hi
        omega
  · obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k : Fin n, (k : ℕ) = j := ⟨⟨j, by simp only at ht; omega⟩, rfl⟩
    have h := (Fin.castSucc_lt_succ (i := k)).ne
    obtain ⟨hfix, hval, hcomm⟩ := bridgeBraid_spec h (by simp)
    refine ⟨_, bridgeBraid_mem k, ?_, fun i hi => hfix i ?_ ?_, fun i hi => ?_, hcomm⟩
    · exact hval.trans (congrArg _ (Fin.ext (by simp; omega)))
    · simp at hi ⊢; omega
    · simp at hi ⊢; omega
    · refine (bridgeBraid_apply h).2.2.2.2 i (fun e => ?_) (fun e => ?_) <;>
        (subst e; simp only [Fin.val_castSucc, Fin.val_succ] at hi; omega)

end StableMappingClass.Tower
