import Canon.Lemmas.Soergel.Rasmussen.Wedge

/-!
# The image in the row of the top exterior degree

For two families `θ`, `π` of endomorphisms of a module, indexed by `Fin n`, the submodule
`Soergel.rowImage θ π` consists of the sums `∑ i, π i (z i)` over the families `z` with
`θ i (z j) = θ j (z i)`. These families are, up to the signs of the positions, the cycles of the
contraction with `θ` on the sets of all the indices but one, so `rowImage θ π` is the image of
these cycles under the exterior multiplication by `π`, read at the set of all the indices.

## Main results

* `Soergel.map_mem_rowImage`: maps that intertwine the two families carry it along.
* `Soergel.mem_rowImage_of_init`, `Soergel.apply_last_mem_rowImage`: its elements that come from
  the rows of the first `n` indices and from the last one.
* `Soergel.apply_eq_zero_of_mem_rowImage`: when `∑ θ i π i = 0` it is killed by every `θ i`.
* `Soergel.theta_smul_erase_comm`: the family of a cycle.
-/

noncomputable section

namespace Soergel

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {V W : Type} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- The sums `∑ i, π i (z i)` over the families `z` with `θ i (z j) = θ j (z i)`. -/
def rowImage (θ π : Fin n → V →ₗ[k] V) : Submodule k V where
  carrier := {v | ∃ z : Fin n → V, (∀ i j, θ i (z j) = θ j (z i)) ∧ ∑ i, π i (z i) = v}
  add_mem' := by
    rintro _ _ ⟨z, hz, rfl⟩ ⟨z', hz', rfl⟩
    exact ⟨z + z', fun i j => by simp only [Pi.add_apply, map_add, hz i j, hz' i j],
      by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]⟩
  zero_mem' := ⟨0, fun i j => by simp, by simp⟩
  smul_mem' := by
    rintro c _ ⟨z, hz, rfl⟩
    exact ⟨c • z, fun i j => by simp only [Pi.smul_apply, map_smul, hz i j],
      by simp only [Pi.smul_apply, map_smul, Finset.smul_sum]⟩

/-- A map that intertwines the two families carries the image of the one pair into that of the
other. -/
theorem map_mem_rowImage {θ π : Fin n → V →ₗ[k] V} {θ' π' : Fin n → W →ₗ[k] W} (f : V →ₗ[k] W)
    (hθ : ∀ i v, f (θ i v) = θ' i (f v)) (hπ : ∀ i v, f (π i v) = π' i (f v)) {v : V}
    (hv : v ∈ rowImage θ π) : f v ∈ rowImage θ' π' := by
  obtain ⟨z, hz, rfl⟩ := hv
  exact ⟨fun i => f (z i), fun i j => by rw [← hθ, ← hθ, hz i j],
    by simp only [map_sum, hπ]⟩

/-- A map into the kernel of the last operator that intertwines the other operators carries the
image of the first rows into the image of all rows. -/
theorem mem_rowImage_of_init {θ π : Fin (n + 1) → V →ₗ[k] V} {θ' π' : Fin n → W →ₗ[k] W}
    (f : W →ₗ[k] V) (hθ : ∀ i w, f (θ' i w) = θ i.castSucc (f w))
    (hπ : ∀ i w, f (π' i w) = π i.castSucc (f w)) (hlast : ∀ w, θ (Fin.last n) (f w) = 0)
    {w : W} (hw : w ∈ rowImage θ' π') : f w ∈ rowImage θ π := by
  obtain ⟨z, hz, rfl⟩ := hw
  refine ⟨Fin.snoc (fun i => f (z i)) 0, fun i j => ?_, ?_⟩
  · induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j => rw [Fin.snoc_castSucc, Fin.snoc_last, hlast, map_zero]
    | cast i =>
      induction j using Fin.lastCases with
      | last => rw [Fin.snoc_castSucc, Fin.snoc_last, hlast, map_zero]
      | cast j => rw [Fin.snoc_castSucc, Fin.snoc_castSucc, ← hθ, ← hθ, hz i j]
  · rw [Fin.sum_univ_castSucc, Fin.snoc_last, map_zero, add_zero]
    simp only [Fin.snoc_castSucc, map_sum, hπ]

/-- The last operator `π` carries the elements killed by all `θ i` into the image. -/
theorem apply_last_mem_rowImage {θ π : Fin (n + 1) → V →ₗ[k] V} {v : V}
    (hv : ∀ i, θ i v = 0) : π (Fin.last n) v ∈ rowImage θ π := by
  refine ⟨Fin.snoc (0 : Fin n → V) v, fun i j => ?_, ?_⟩
  · induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j => rw [Fin.snoc_castSucc, Fin.snoc_last, hv, Pi.zero_apply, map_zero]
    | cast i =>
      induction j using Fin.lastCases with
      | last => rw [Fin.snoc_castSucc, Fin.snoc_last, hv, Pi.zero_apply, map_zero]
      | cast j => simp only [Fin.snoc_castSucc, Pi.zero_apply, map_zero]
  · rw [Fin.sum_univ_castSucc, Fin.snoc_last]
    simp only [Fin.snoc_castSucc, Pi.zero_apply, map_zero, Finset.sum_const_zero, zero_add]

/-- If the `θ i` commute with the `π j` and `∑ θ i π i = 0`, every `θ i` kills the image. -/
theorem apply_eq_zero_of_mem_rowImage {θ π : Fin n → V →ₗ[k] V}
    (hc : ∀ i j, θ i ∘ₗ π j = π j ∘ₗ θ i) (hsum : ∑ i, θ i ∘ₗ π i = 0) {v : V}
    (hv : v ∈ rowImage θ π) (i : Fin n) : θ i v = 0 := by
  obtain ⟨z, hz, rfl⟩ := hv
  calc θ i (∑ j, π j (z j)) = ∑ j, π j (θ i (z j)) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun j _ => LinearMap.congr_fun (hc i j) (z j)
    _ = ∑ j, θ j (π j (z i)) := Finset.sum_congr rfl fun j _ => by
        rw [hz i j]
        exact (LinearMap.congr_fun (hc j j) (z i)).symm
    _ = (∑ j, θ j ∘ₗ π j) (z i) := by simp
    _ = 0 := by rw [hsum, LinearMap.zero_apply]

/-- The number of indices before an index is its value. -/
theorem card_filter_univ_lt (s : Fin n) :
    ((Finset.univ : Finset (Fin n)).filter fun i => i < s).card = (s : ℕ) := by
  rw [show (Finset.univ.filter fun i => i < s) = Finset.Iio s by ext i; simp, Fin.card_Iio]

/-- The values of a cycle of the contraction at the sets of all the indices but one, with the
signs of the missing indices, satisfy the relations of `rowImage`. -/
theorem theta_smul_erase_comm (θ : Fin n → V →ₗ[k] V) {φ : Finset (Fin n) → V}
    (hφ : koszulDiff θ φ = 0) (s t : Fin n) :
    θ s (((-1 : ℤ) ^ (t : ℕ)) • φ (Finset.univ.erase t)) =
      θ t (((-1 : ℤ) ^ (s : ℕ)) • φ (Finset.univ.erase s)) := by
  suffices h : ∀ s t : Fin n, s < t →
      θ s (((-1 : ℤ) ^ (t : ℕ)) • φ (Finset.univ.erase t)) =
        θ t (((-1 : ℤ) ^ (s : ℕ)) • φ (Finset.univ.erase s)) by
    rcases lt_trichotomy s t with hst | rfl | hst
    · exact h s t hst
    · rfl
    · exact (h t s hst).symm
  intro s t hst
  have hc : ((Finset.univ.erase s).erase t)ᶜ = {s, t} := by
    ext x
    simp only [Finset.mem_compl, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
      Finset.mem_singleton, not_and, not_not]
    tauto
  have h1 : insert s ((Finset.univ.erase s).erase t) = Finset.univ.erase t := by
    rw [Finset.erase_right_comm, Finset.insert_erase]
    exact Finset.mem_erase.2 ⟨hst.ne, Finset.mem_univ s⟩
  have h2 : insert t ((Finset.univ.erase s).erase t) = Finset.univ.erase s :=
    Finset.insert_erase (Finset.mem_erase.2 ⟨hst.ne', Finset.mem_univ t⟩)
  have hn1 : BimoduleComplex.koszulSign ((Finset.univ.erase s).erase t) s =
      (-1 : ℤ) ^ (s : ℕ) := by
    rw [BimoduleComplex.koszulSign, Finset.filter_erase, Finset.filter_erase,
      Finset.erase_eq_of_notMem (s := Finset.univ.filter fun j => j < s) (by simp),
      Finset.erase_eq_of_notMem (by simp [hst.le]), card_filter_univ_lt]
  have hn2 : BimoduleComplex.koszulSign ((Finset.univ.erase s).erase t) t =
      -((-1 : ℤ) ^ (t : ℕ)) := by
    have h : (((Finset.univ.erase s).erase t).filter fun j => j < t).card + 1 = (t : ℕ) := by
      rw [Finset.filter_erase, Finset.filter_erase, Finset.erase_eq_of_notMem (a := t) (by simp),
        Finset.card_erase_add_one (by simp [hst]), card_filter_univ_lt]
    rw [BimoduleComplex.koszulSign, ← h, pow_succ, mul_neg_one, neg_neg]
  have h0 := congrFun hφ ((Finset.univ.erase s).erase t)
  rw [koszulDiff_apply', hc, Finset.sum_pair hst.ne, h1, h2, hn1, hn2, neg_smul,
    ← sub_eq_add_neg, Pi.zero_apply, sub_eq_zero] at h0
  have hsq : ∀ a b : ℕ, ((-1 : ℤ) ^ a * (-1 : ℤ) ^ b) * (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := fun a b => by
    rw [mul_right_comm, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  have h3 := congrArg (fun x => ((-1 : ℤ) ^ (s : ℕ) * (-1 : ℤ) ^ (t : ℕ)) • x) h0
  simp only [smul_smul] at h3
  rw [hsq, mul_comm ((-1 : ℤ) ^ (s : ℕ)) ((-1 : ℤ) ^ (t : ℕ)), hsq] at h3
  rw [map_zsmul, map_zsmul]
  exact h3

end Soergel
