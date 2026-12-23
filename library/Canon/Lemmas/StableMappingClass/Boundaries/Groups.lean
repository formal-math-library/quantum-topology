/-
Stabilisers of protected handles in the stabiliser of the surface word.
-/
import Canon.Lemmas.GroupTheory.SurfaceWordAutomorphisms

/-!
# Protected handles

The automorphisms of the free group on `a i, b i`, `i < g`, that fix the surface word and the
generators `a i`, `i < k`, model the mapping classes of a surface of genus `g - k` with `k + 1`
boundary circles: the loops `a i` cut such a surface out of one of genus `g` with one circle.
Fixing also the last `a` is, up to conjugation by an element of the group, the same as protecting
one handle more.

## Main definitions

* `StableMappingClass.Boundaries.protectedStabilizer g k`: the group for `k` protected handles.
* `StableMappingClass.Boundaries.lastStabilizer n k`: its subgroup that also fixes the last `a`.

## Main results

* `StableMappingClass.Boundaries.exists_conj_lastStabilizer`: the conjugation.
-/

open scoped commutatorElement

noncomputable section

namespace StableMappingClass.Boundaries

open Surface.Johnson

variable {g n k : ℕ}

variable (g k) in
/-- The automorphisms that fix the surface word and the generators `a i` for `i < k`. -/
def protectedStabilizer : Subgroup (MulAut (FreeGroup (Fin g ⊕ Fin g))) :=
  wordStabilizer g ⊓ ⨅ i : {i : Fin g // i.1 < k},
    MulAction.stabilizer (MulAut (FreeGroup (Fin g ⊕ Fin g))) (genA i.1)

/-- An automorphism is in the group exactly when it fixes the word and each protected `a i`. -/
theorem mem_protectedStabilizer {θ : MulAut (FreeGroup (Fin g ⊕ Fin g))} :
    θ ∈ protectedStabilizer g k ↔
      θ ∈ wordStabilizer g ∧ ∀ i : Fin g, i.1 < k → θ (genA i) = genA i := by
  simp [protectedStabilizer, Subgroup.mem_iInf, MulAction.mem_stabilizer_iff, MulAut.smul_def]

/-- With no protected handle the group is the whole stabiliser of the word. -/
@[simp]
theorem protectedStabilizer_zero : protectedStabilizer g 0 = wordStabilizer g := by
  ext θ; simp [mem_protectedStabilizer]

/-- Protecting more handles gives a smaller group. -/
theorem protectedStabilizer_anti {k l : ℕ} (h : k ≤ l) :
    protectedStabilizer g l ≤ protectedStabilizer g k := fun θ hθ => by
  rw [mem_protectedStabilizer] at hθ ⊢
  exact ⟨hθ.1, fun i hi => hθ.2 i (hi.trans_le h)⟩

variable (n k) in
/-- The automorphisms in the group that also fix the last generator `a`. -/
def lastStabilizer : Subgroup (MulAut (FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)))) :=
  protectedStabilizer (n + 1) k ⊓
    MulAction.stabilizer (MulAut (FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)))) (genA (Fin.last n))

/-- An automorphism is in the subgroup exactly when it also fixes the last `a`. -/
theorem mem_lastStabilizer {θ : MulAut (FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)))} :
    θ ∈ lastStabilizer n k ↔
      θ ∈ protectedStabilizer (n + 1) k ∧ θ (genA (Fin.last n)) = genA (Fin.last n) := by
  simp [lastStabilizer, MulAction.mem_stabilizer_iff, MulAut.smul_def]

/-- The subgroup lies in the group. -/
theorem lastStabilizer_le : lastStabilizer n k ≤ protectedStabilizer (n + 1) k :=
  inf_le_left

/-- The exchange of neighbouring handles sends the second `a` to the first exactly, and fixes
the handles away from the two. -/
theorem exists_lower (i : Fin n) :
    ∃ β ∈ wordStabilizer (n + 1), β (genA i.succ) = genA i.castSucc ∧
      ∀ j, j ≠ i.castSucc → j ≠ i.succ → β (genA j) = genA j := by
  obtain ⟨β, hAp, hBp, hAq, hBq, hne⟩ := exists_exchange (Fin.castSucc_lt_succ (i := i)).ne
  refine ⟨β, mem_wordStabilizer_of_adjacent i hne ?_, hAq, fun j h h' => (hne j h h').1⟩
  rw [hAp, hBp, hAq, hBq]
  simp [commutatorElement_def, mul_assoc]

/-- Exchanges move the `a` of any handle `j` down to that of a handle `k ≤ j`, exactly, fixing
the handles before `k`. -/
theorem exists_moveDown {k : ℕ} (j : Fin (n + 1)) (hkj : k ≤ j.1) :
    ∃ β ∈ protectedStabilizer (n + 1) k, β (genA j) = genA ⟨k, hkj.trans_lt j.2⟩ := by
  induction j using Fin.induction with
  | zero =>
    obtain rfl : k = 0 := by simpa using hkj
    exact ⟨1, one_mem _, rfl⟩
  | succ i ih =>
    rcases hkj.eq_or_lt with h | h
    · refine ⟨1, one_mem _, ?_⟩
      subst h
      rfl
    · have hki : k ≤ i.castSucc.1 := by
        simp only [Fin.val_succ] at h
        simpa using Nat.lt_succ_iff.1 h
      obtain ⟨β, hβ, hval⟩ := ih hki
      obtain ⟨σ, hσ, hlow, hfix⟩ := exists_lower i
      refine ⟨β * σ, mul_mem hβ (mem_protectedStabilizer.2 ⟨hσ, fun l hl => hfix l ?_ ?_⟩), ?_⟩
      · intro e; rw [e] at hl; exact absurd hl (not_lt.2 hki)
      · intro e; rw [e] at hl; exact absurd hl (not_lt.2 hkj)
      · rw [MulAut.mul_apply, hlow, hval]

/-- Fixing the last `a` is conjugate, inside the group, to protecting one handle more. -/
theorem exists_conj_lastStabilizer (hk : k ≤ n) :
    ∃ ψ ∈ protectedStabilizer (n + 1) k, ∀ θ,
      ψ * θ * ψ⁻¹ ∈ protectedStabilizer (n + 1) (k + 1) ↔ θ ∈ lastStabilizer n k := by
  obtain ⟨ψ, hψ, hval⟩ := exists_moveDown (k := k) (Fin.last n) (by simpa using hk)
  refine ⟨ψ, hψ, fun θ => ?_⟩
  have hψ' : ψ⁻¹ (genA ⟨k, Nat.lt_succ_of_le hk⟩) = genA (Fin.last n) := by
    rw [← hval, MulAut.inv_apply, MulEquiv.symm_apply_apply]
  constructor
  · intro h
    have hk' := protectedStabilizer_anti (Nat.le_succ k) h
    refine mem_lastStabilizer.2 ⟨?_, ?_⟩
    · have h' := mul_mem (mul_mem (inv_mem hψ) hk') hψ
      simpa [mul_assoc] using h'
    · have h' := (mem_protectedStabilizer.1 h).2 ⟨k, Nat.lt_succ_of_le hk⟩ (by simp)
      rw [MulAut.mul_apply, MulAut.mul_apply, hψ', ← hval] at h'
      exact ψ.injective h'
  · intro h
    obtain ⟨hθ, hlast⟩ := mem_lastStabilizer.1 h
    have h' := mem_protectedStabilizer.1 (mul_mem (mul_mem hψ hθ) (inv_mem hψ))
    refine mem_protectedStabilizer.2 ⟨h'.1, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | heq
    · exact h'.2 i hlt
    · obtain rfl : i = ⟨k, Nat.lt_succ_of_le hk⟩ := Fin.ext heq
      rw [MulAut.mul_apply, MulAut.mul_apply, hψ', hlast, hval]

end StableMappingClass.Boundaries
