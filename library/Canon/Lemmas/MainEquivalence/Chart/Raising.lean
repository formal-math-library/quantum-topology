import Canon.Lemmas.ConformalBlock.Coordinates.LocallyNilpotentExp
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Endomorphisms that raise integral eigenvalues

Let the eigenvectors with integral eigenvalues of an endomorphism `e` span a vector space. The
endomorphisms that raise these eigenvalues by at least a given integer are compatible with products.
The exponential of a locally nilpotent endomorphism that raises them by `r` is the sum of the first
two terms up to endomorphisms that raise them by `2 * r`.

## Main definitions

* `Module.End.eigenspaceGE`: sums of eigenvectors with eigenvalues at least `m`.
* `Module.End.raising`: endomorphisms that raise the eigenvalues by at least `r`.
* `Module.End.commutator`: the commutator with an endomorphism.

## Main results

* `Module.End.locExp_sub_one_sub_mem_raising`: the exponential.
* `Module.End.sub_sub_smul_mem_raising`: conjugation by unipotent automorphisms.
* `Module.End.mem_of_add_mem`: leading terms of elements of invariant subspaces.
* `Module.End.mem_eigenspaceGE_of_mem_raising`: raising endomorphisms and commutators.
-/

noncomputable section

namespace Module.End

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (e : Module.End k V)

/-- The sums of eigenvectors with integral eigenvalues at least `m`. -/
def eigenspaceGE (m : ℤ) : Submodule k V := ⨆ i : Set.Ici m, e.eigenspace ((i : ℤ) : k)

/-- The endomorphisms that raise the integral eigenvalues of `e` by at least `r`. -/
def raising (r : ℤ) : Submodule k (Module.End k V) where
  carrier := {f | ∀ m, ∀ v ∈ e.eigenspaceGE m, f v ∈ e.eigenspaceGE (m + r)}
  add_mem' hf hg m v hv := add_mem (hf m v hv) (hg m v hv)
  zero_mem' _ _ _ := zero_mem _
  smul_mem' c _ hf m v hv := Submodule.smul_mem _ c (hf m v hv)

variable {e}

theorem eigenspace_le_eigenspaceGE {m i : ℤ} (h : m ≤ i) :
    e.eigenspace (i : k) ≤ e.eigenspaceGE m :=
  le_iSup (fun i : Set.Ici m => e.eigenspace ((i : ℤ) : k)) ⟨i, h⟩

theorem eigenspaceGE_anti {m i : ℤ} (h : m ≤ i) : e.eigenspaceGE i ≤ e.eigenspaceGE m :=
  iSup_le fun j => eigenspace_le_eigenspaceGE (h.trans j.2)

theorem mem_raising_iff {r : ℤ} {f : Module.End k V} :
    f ∈ e.raising r ↔ ∀ m : ℤ, ∀ v ∈ e.eigenspace (m : k), f v ∈ e.eigenspaceGE (m + r) := by
  refine ⟨fun h m v hv => h m v (eigenspace_le_eigenspaceGE le_rfl hv), fun h m v hv => ?_⟩
  refine Submodule.iSup_induction _ (motive := fun v => f v ∈ e.eigenspaceGE (m + r)) hv
    (fun i v hv => eigenspaceGE_anti (by have := i.2; simp only [Set.mem_Ici] at this; omega)
      (h i v hv)) ?_ fun x y hx hy => ?_
  · rw [map_zero]
    exact zero_mem _
  · rw [map_add]
    exact add_mem hx hy

theorem raising_anti {r s : ℤ} (h : r ≤ s) : e.raising s ≤ e.raising r :=
  fun _ hf m v hv => eigenspaceGE_anti (by omega) (hf m v hv)

theorem mul_mem_raising {r s : ℤ} {f g : Module.End k V} (hf : f ∈ e.raising r)
    (hg : g ∈ e.raising s) : f * g ∈ e.raising (r + s) := fun m v hv => by
  have h := hf _ _ (hg m v hv)
  rwa [show m + s + r = m + (r + s) by ring] at h

theorem one_mem_raising : (1 : Module.End k V) ∈ e.raising 0 := fun m v hv => by
  rwa [add_zero]

theorem self_mem_raising : e ∈ e.raising 0 := mem_raising_iff.2 fun m v hv => by
  rw [mem_eigenspace_iff.1 hv, add_zero]
  exact Submodule.smul_mem _ _ (eigenspace_le_eigenspaceGE le_rfl hv)

/-- An endomorphism with a commutator that is a multiple of it raises the eigenvalues. -/
theorem mem_raising_of_commutator {r : ℤ} {f : Module.End k V}
    (h : ∀ v, e (f v) - f (e v) = (r : k) • f v) : f ∈ e.raising r :=
  mem_raising_iff.2 fun m v hv => eigenspace_le_eigenspaceGE le_rfl <| mem_eigenspace_iff.2 <| by
    have h1 := h v
    rw [mem_eigenspace_iff.1 hv, map_smul, sub_eq_iff_eq_add] at h1
    rw [h1, ← add_smul, Int.cast_add, add_comm]

theorem pow_mem_raising {r : ℤ} {f : Module.End k V} (hf : f ∈ e.raising r) (n : ℕ) :
    f ^ n ∈ e.raising (n * r) := by
  induction n with
  | zero => simpa using one_mem_raising
  | succ n ih =>
    rw [pow_succ]
    convert mul_mem_raising ih hf using 2
    push_cast
    ring

/-- **The exponential** of an endomorphism that raises the eigenvalues, up to terms that raise them
twice as much. -/
theorem locExp_sub_one_sub_mem_raising {r : ℤ} (hr : 0 ≤ r) {f : Module.End k V}
    (hf : f ∈ e.raising r) (h : ∀ v, ∃ n, (f ^ n) v = 0) :
    locExp f h - 1 - f ∈ e.raising (2 * r) := fun m v hv => by
  obtain ⟨N, hN⟩ := h v
  have h1 : locExp f h v = ∑ n ∈ Finset.range (N + 2), (n.factorial : k)⁻¹ • (f ^ n) v := by
    rw [locExp_apply_eq_truncExp h hN (show N ≤ N + 2 by omega), truncExp_apply]
  rw [Finset.sum_range_succ', Finset.sum_range_succ'] at h1
  simp only [zero_add, pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
    inv_one, one_smul, one_apply] at h1
  rw [LinearMap.sub_apply, LinearMap.sub_apply, one_apply, h1, add_sub_cancel_right,
    add_sub_cancel_right]
  refine sum_mem fun n _ => Submodule.smul_mem _ _ (eigenspaceGE_anti ?_
    (pow_mem_raising hf (n + 1 + 1) m v hv))
  have : (2 : ℤ) * r ≤ ((n + 1 + 1 : ℕ) : ℤ) * r := by
    push_cast
    nlinarith
  omega

variable (e) in
/-- The commutator with an endomorphism. -/
def commutator : Module.End k (Module.End k V) :=
  LinearMap.mulLeft k e - LinearMap.mulRight k e

theorem commutator_apply (f : Module.End k V) (v : V) :
    e.commutator f v = e (f v) - f (e v) := rfl

theorem mem_raising_of_mem_eigenspaceGE {r : ℤ} {f : Module.End k V}
    (hf : f ∈ e.commutator.eigenspaceGE r) : f ∈ e.raising r := by
  refine (iSup_le fun i f hf => raising_anti i.2 (mem_raising_of_commutator fun v => ?_) :
    e.commutator.eigenspaceGE r ≤ _) hf
  exact LinearMap.congr_fun (mem_eigenspace_iff.1 hf) v

/-- An endomorphism that differs less and less from one that raises the eigenvalues by `m` does so. -/
theorem mem_raising_of_forall {x y : Module.End k V} {m : ℤ} (hx : x ∈ e.raising m)
    (h : ∀ s ≤ m, y ∈ e.raising s → y - x ∈ e.raising (s + 1)) (hy : ∃ s, y ∈ e.raising s) :
    y ∈ e.raising m := by
  obtain ⟨s, hs⟩ := hy
  obtain ⟨n, hn⟩ : ∃ n : ℕ, m - n ≤ s := ⟨(m - s).toNat, by omega⟩
  replace hs := raising_anti hn hs
  clear hn
  induction n with
  | zero => simpa using hs
  | succ n ih =>
    refine ih ?_
    rw [← sub_add_cancel y x]
    exact add_mem (raising_anti (by push_cast; omega) (h _ (by push_cast; omega) hs))
      (raising_anti (by omega) hx)

/-- Conjugation by a unipotent automorphism. -/
theorem sub_mem_raising {x y θ : Module.End k V} {r m : ℤ} (hr : 1 ≤ r)
    (hθ : θ - 1 ∈ e.raising r) (h : y * θ = θ * x) (hx : x ∈ e.raising m)
    (hy : ∃ s, y ∈ e.raising s) : y - x ∈ e.raising (m + r) := by
  have h₁ : y - x = (θ - 1) * x - y * (θ - 1) := by
    rw [sub_mul, mul_sub, h]
    noncomm_ring
  have hy' : y ∈ e.raising m := mem_raising_of_forall hx (fun s hs hy ↦ h₁ ▸ sub_mem
    (raising_anti (by omega) (mul_mem_raising hθ hx))
    (raising_anti (by omega) (mul_mem_raising hy hθ))) hy
  exact h₁ ▸ sub_mem (raising_anti (by omega) (mul_mem_raising hθ hx)) (mul_mem_raising hy' hθ)

/-- Conjugation by a unipotent automorphism to first order in the weights. -/
theorem sub_sub_smul_mem_raising {x y θ D : Module.End k V} {r : ℤ} (hr : 1 ≤ r)
    (hD : D ∈ e.raising r) (hDe : e * D - D * e = (r : k) • D) (hθ : θ - 1 - D ∈ e.raising (r + 1))
    (hx : x - e ∈ e.raising 1) (h : x * θ = θ * y) (hy : ∃ s, y ∈ e.raising s) :
    y - x - (r : k) • D ∈ e.raising (r + 1) := by
  set N := θ - 1
  have hN : N ∈ e.raising r := by
    rw [← sub_add_cancel N D]
    exact add_mem (raising_anti (by omega) hθ) hD
  have hx₀ : x ∈ e.raising 0 := by
    rw [← sub_add_cancel x e]
    exact add_mem (raising_anti (by omega) hx) self_mem_raising
  have h₁ : y - x = x * N - N * y := by
    have : x * (N + 1) = (N + 1) * y := by rw [sub_add_cancel, h]
    rw [mul_add, add_mul, mul_one, one_mul] at this
    rw [sub_eq_sub_iff_add_eq_add, add_comm y, ← this, add_comm]
  have hy₀ : y ∈ e.raising 0 := mem_raising_of_forall hx₀ (fun s hs hy ↦ h₁ ▸ sub_mem
    (raising_anti (by omega) (mul_mem_raising hx₀ hN))
    (raising_anti (by omega) (mul_mem_raising hN hy))) hy
  have hy₁ : y - e ∈ e.raising 1 := by
    rw [← sub_add_sub_cancel y x e, h₁]
    exact add_mem (sub_mem (raising_anti (by omega) (mul_mem_raising hx₀ hN))
      (raising_anti (by omega) (mul_mem_raising hN hy₀))) hx
  have h₂ {A : Type _} [Ring A] (x y e N D : A) : x * N - N * y - (e * D - D * e) =
      x * (N - D) - (N - D) * y + (x - e) * D - D * (y - e) := by
    noncomm_ring
  rw [h₁, ← hDe, h₂]
  refine sub_mem (add_mem (sub_mem ?_ ?_) ?_) ?_
  · exact raising_anti (by omega) (mul_mem_raising hx₀ hθ)
  · exact raising_anti (by omega) (mul_mem_raising hθ hy₀)
  · exact raising_anti (by omega) (mul_mem_raising hx hD)
  · exact raising_anti (by omega) (mul_mem_raising hD hy₁)

theorem exists_mem_eigenspaceGE {v : V} (hv : v ∈ ⨆ m : ℤ, e.eigenspace (m : k)) :
    ∃ m, v ∈ e.eigenspaceGE m := by
  induction hv using Submodule.iSup_induction' with
  | mem m v hv => exact ⟨m, eigenspace_le_eigenspaceGE le_rfl hv⟩
  | zero => exact ⟨0, zero_mem _⟩
  | add v w _ _ hv hw =>
    obtain ⟨m, hm⟩ := hv
    obtain ⟨n, hn⟩ := hw
    exact ⟨min m n, add_mem (eigenspaceGE_anti (min_le_left _ _) hm)
      (eigenspaceGE_anti (min_le_right _ _) hn)⟩

variable [CharZero k]

theorem disjoint_eigenspaceGE (m : ℤ) :
    Disjoint (e.eigenspace (m : k)) (e.eigenspaceGE (m + 1)) := by
  refine (e.eigenspaces_iSupIndep (m : k)).mono_right (iSup_le fun i => ?_)
  have h : ((i : ℤ) : k) ≠ m := fun h => by
    have := i.2
    rw [Int.cast_inj.1 h, Set.mem_Ici] at this
    omega
  exact le_iSup₂_of_le _ h le_rfl

/-- **The leading term** of an element of an invariant subspace lies in it. -/
theorem mem_of_add_mem {W : Submodule k V} (hW : ∀ v ∈ W, e v ∈ W) {r : ℤ} {v y : V}
    (hv : v ∈ e.eigenspace (r : k)) (hy : y ∈ e.eigenspaceGE (r + 1)) (h : v + y ∈ W) : v ∈ W := by
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hy
  have key (s : Finset (Set.Ici (r + 1))) : ∀ g : Set.Ici (r + 1) → V,
      (∀ i : Set.Ici (r + 1), g i ∈ e.eigenspace ((i : ℤ) : k)) → ∀ v ∈ e.eigenspace (r : k),
        v + ∑ i ∈ s, g i ∈ W → v ∈ W := by
    induction s using Finset.cons_induction with
    | empty => exact fun g _ v _ h => by simpa using h
    | cons j s hj ih =>
      intro g hg v hv h
      have hr : (r : k) - ((j : ℤ) : k) ≠ 0 := sub_ne_zero.2 fun h => by
        have := j.2
        rw [← Int.cast_inj.1 h, Set.mem_Ici] at this
        omega
      have h₁ := W.sub_mem (hW _ h) (W.smul_mem ((j : ℤ) : k) h)
      have h₂ : e (v + ∑ i ∈ s.cons j hj, g i) - ((j : ℤ) : k) • (v + ∑ i ∈ s.cons j hj, g i) =
          ((r : k) - ((j : ℤ) : k)) • v + ∑ i ∈ s, (((i : ℤ) : k) - ((j : ℤ) : k)) • g i := by
        simp only [Finset.sum_cons, map_add, map_sum, mem_eigenspace_iff.1 hv, smul_add,
          fun i => mem_eigenspace_iff.1 (hg i), Finset.smul_sum, sub_smul, Finset.sum_sub_distrib]
        abel
      rw [h₂] at h₁
      have h₃ := ih (fun i => (((i : ℤ) : k) - ((j : ℤ) : k)) • g i)
        (fun i => Submodule.smul_mem _ _ (hg i)) _ (Submodule.smul_mem _ _ hv) h₁
      exact (Submodule.smul_mem_iff _ hr).1 h₃
  exact key f.support f hf v hv h

/-- Endomorphisms that raise the eigenvalues are sums of eigenvectors of the commutator with
eigenvalues that are large enough. -/
theorem mem_eigenspaceGE_of_mem_raising (he : ⨆ m : ℤ, e.eigenspace (m : k) = ⊤) {r : ℤ}
    {f : Module.End k V} (hf : f ∈ ⨆ m : ℤ, e.commutator.eigenspace (m : k))
    (hr : f ∈ e.raising r) : f ∈ e.commutator.eigenspaceGE r := by
  obtain ⟨g, hg, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hf
  have key (n : ℕ) : ∀ s : Finset ℤ, s.card = n → ∑ i ∈ s, g i ∈ e.raising r →
      ∑ i ∈ s, g i ∈ e.commutator.eigenspaceGE r := by
    induction n with
    | zero =>
      intro s hs _
      rw [Finset.card_eq_zero.1 hs, Finset.sum_empty]
      exact zero_mem _
    | succ n ih =>
      intro s hs h
      have hne : s.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨j, hj, hmin⟩ : ∃ j ∈ s, ∀ i ∈ s, j ≤ i := ⟨s.min' hne, s.min'_mem hne, s.min'_le⟩
      obtain hjr | hjr := le_or_gt r j
      · exact sum_mem fun i hi => eigenspace_le_eigenspaceGE (hjr.trans (hmin i hi)) (hg i)
      have h₀ : ∑ i ∈ s.erase j, g i ∈ e.raising (j + 1) := sum_mem fun i hi => by
        have h₁ := hmin i (Finset.mem_of_mem_erase hi)
        have h₂ := Finset.ne_of_mem_erase hi
        exact raising_anti (by omega) (mem_raising_of_commutator fun v =>
          LinearMap.congr_fun (mem_eigenspace_iff.1 (hg i)) v)
      have h₁ : g j = 0 := by
        have h₂ : g j ∈ e.raising (j + 1) := by
          rw [← Finset.add_sum_erase _ _ hj] at h
          have h₃ := sub_mem (raising_anti (show j + 1 ≤ r by omega) h) h₀
          rwa [add_sub_cancel_right] at h₃
        refine LinearMap.ext fun v => ?_
        refine Submodule.iSup_induction _ (motive := fun v => g j v = 0)
          (he ▸ Submodule.mem_top : v ∈ ⨆ m : ℤ, e.eigenspace (m : k)) (fun m v hv => ?_)
          (map_zero _) fun x y hx hy => by rw [map_add, hx, hy, add_zero]
        have h₃ := h₂ m v (eigenspace_le_eigenspaceGE le_rfl hv)
        have h₄ : g j v ∈ e.eigenspace ((m + j : ℤ) : k) := mem_eigenspace_iff.2 <| by
          have h₅ := LinearMap.congr_fun (mem_eigenspace_iff.1 (hg j)) v
          rw [commutator_apply, mem_eigenspace_iff.1 hv, map_smul, sub_eq_iff_eq_add] at h₅
          rw [h₅, LinearMap.smul_apply, ← add_smul, Int.cast_add, add_comm]
        exact Submodule.disjoint_def.1 (disjoint_eigenspaceGE (m + j)) _ h₄ (by rwa [← add_assoc] at h₃)
      rw [← Finset.add_sum_erase _ _ hj, h₁, zero_add] at h ⊢
      exact ih _ (by rw [Finset.card_erase_of_mem hj, hs]; rfl) h
  exact key _ _ rfl hr

end Module.End

end
