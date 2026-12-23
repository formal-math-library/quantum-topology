/-
The lattice of the boundary of a bordered Seifert group with a meridian.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.FibreDegree
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Meridian

/-!
# The meridian and the fibre in the boundary lattice

Let a group be that of a disc with two cones and let a lattice map one to one onto its boundary
subgroup, with a primitive vector over a power of the fibre and one that normally generates.  Then
the two vectors are a basis, and a class that is one or minus one on the second is bounded on the
first by the values of any class that is not trivial on short generators with short relators.

## Main results

* `LowDimensionalTopology.SeifertBordered.abs_det_eq_one_and_natAbs_fibre_le`: the basis and the bound.
-/

open Multiplicative NormalSurfaces.SeifertClass

namespace LowDimensionalTopology.SeifertBordered

variable {α : Fin 2 → ℕ} {β : Fin 2 → ℤ} {G : Type*} [Group G]

/-- The Euler characteristic of a disc with two cones of coprime orders is at most a sixth below
zero. -/
theorem sixth_le_coneSum (hα : ∀ i, 2 ≤ α i) (hcop : Nat.Coprime (α 0) (α 1)) :
    (1 / 6 : ℚ) ≤ -1 + ∑ i, (1 - 1 / (α i : ℚ)) := by
  have key : ∀ a b : ℕ, 2 ≤ a → 3 ≤ b → 1 / (a : ℚ) + 1 / b ≤ 5 / 6 := fun a b ha hb => by
    have h1 := one_div_le_one_div_of_le (by norm_num) (show (2 : ℚ) ≤ a by exact_mod_cast ha)
    have h2 := one_div_le_one_div_of_le (by norm_num) (show (3 : ℚ) ≤ b by exact_mod_cast hb)
    linarith
  rw [Fin.sum_univ_two]
  rcases (by
    by_contra! h
    rw [show α 0 = 2 by have := hα 0; omega, show α 1 = 2 by have := hα 1; omega] at hcop
    exact absurd hcop (by decide) : 3 ≤ α 0 ∨ 3 ≤ α 1) with h | h
  · linarith [key _ _ (hα 1) h]
  · linarith [key _ _ (hα 0) h]

/-- **The basis and the bound.**  The fibre's vector `v` and the vector `k` of a normal generator
are a basis of the lattice, and a class that is one or minus one on `k` is on `v` at most six
times the bound of the degree that the values of another class on generators give. -/
theorem abs_det_eq_one_and_natAbs_fibre_le (hα : ∀ i, 2 ≤ α i)
    (hco : ∀ i, IsCoprime (α i : ℤ) (β i)) (E : G ≃* BorderedGroup true 0 1 α β)
    (Λ : Multiplicative (ℤ × ℤ) →* G) (hinj : Function.Injective Λ)
    (hrange : Λ.range.map E.toMonoidHom = peripheralSubgroup 0) {v k : ℤ × ℤ}
    (hv : IsCoprime v.1 v.2) {q : ℤ} (hq : E (Λ (ofAdd v)) = fibre ^ q)
    (hk : Subgroup.normalClosure {Λ (ofAdd k)} = ⊤) (F : G →* Multiplicative ℤ)
    (hF : (F (Λ (ofAdd k))).toAdd.natAbs = 1) :
    |k.1 * v.2 - k.2 * v.1| = 1 ∧
      ∀ {κ : Type} [Fintype κ] (π : FreeGroup κ →* G), Function.Surjective π →
        ∀ (R : Set (FreeGroup κ)), π.ker ≤ Subgroup.normalClosure R →
        ∀ (ψ : G →* Multiplicative ℤ), ψ ≠ 1 → ∀ M ℓ : ℕ,
          (∀ s, (ψ (π (FreeGroup.of s))).toAdd.natAbs ≤ M) →
          (∀ w ∈ R, π w = 1 ∧ ∃ L, FreeGroup.mk L = w ∧ L.length ≤ ℓ) →
          (F (Λ (ofAdd v))).toAdd.natAbs ≤ 6 * (Fintype.card κ * (2 * (ℓ * M) + 1)) := by
  have hx : E (Λ (ofAdd k)) ∈ (peripheralSubgroup 0 : Subgroup (BorderedGroup true 0 1 α β)) :=
    hrange ▸ ⟨_, ⟨_, rfl⟩, rfl⟩
  have htop : Subgroup.normalClosure {E (Λ (ofAdd k))} = ⊤ := by
    rw [← Subgroup.map_top_of_surjective E.toMonoidHom E.surjective, ← hk,
      Subgroup.map_normalClosure _ _ E.surjective, Set.image_singleton]
    rfl
  obtain ⟨-, -, -, htwo, hdeg⟩ := exists_meridian_data hα hco (fun h => by simp at h) hx htop
  obtain ⟨⟨a, b, hab⟩, hcop⟩ := htwo le_rfl
  -- the preimages of the circle and the fibre
  have hmem : ∀ y ∈ (peripheralSubgroup 0 : Subgroup (BorderedGroup true 0 1 α β)),
      ∃ z, E (Λ (ofAdd z)) = y := fun y hy => by
    obtain ⟨_, ⟨z, rfl⟩, rfl⟩ := hrange.symm ▸ hy
    exact ⟨z.toAdd, rfl⟩
  obtain ⟨W, hW⟩ := hmem (periph 0) (Subgroup.subset_closure (Set.mem_insert _ _))
  obtain ⟨U, hU⟩ := hmem fibre (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl))
  have hlat : ∀ m n : ℤ, E (Λ (ofAdd (m • W + n • U))) = periph 0 ^ m * fibre ^ n := fun m n => by
    rw [ofAdd_add, ofAdd_zsmul, ofAdd_zsmul, map_mul, map_mul, map_zpow, map_zpow, map_zpow,
      map_zpow, hW, hU]
  have hEinj : ∀ {z z' : ℤ × ℤ}, E (Λ (ofAdd z)) = E (Λ (ofAdd z')) → z = z' := fun h =>
    ofAdd.injective (hinj (E.injective h))
  have hvU : v = q • U := hEinj (by
    have h := hlat 0 q
    rw [zero_zsmul, zero_add, zpow_zero, one_mul] at h
    rw [h, hq])
  have hkW : k = (a : ℤ) • W + b • U := hEinj (hab.trans (hlat _ _).symm)
  have hq1 : q * q = 1 := by
    rw [hvU, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul] at hv
    exact Int.isUnit_mul_self
      (hv.isUnit_of_dvd' (dvd_mul_right q U.1) (dvd_mul_right q U.2))
  have ha : (a : ℤ) * a = 1 := Int.isUnit_mul_self a.isUnit
  -- so the vectors are a basis
  have hspan : ∀ z : ℤ × ℤ, ∃ m n : ℤ, m • k + n • v = z := fun z => by
    obtain ⟨m, n, hmn⟩ := mem_peripheralSubgroup.1
      (show E (Λ (ofAdd z)) ∈ (peripheralSubgroup 0 : Subgroup (BorderedGroup true 0 1 α β)) from
        hrange ▸ ⟨_, ⟨_, rfl⟩, rfl⟩)
    obtain rfl : z = m • W + n • U := hEinj (hmn.symm.trans (hlat m n).symm)
    refine ⟨m * a, (n - m * a * b) * q, ?_⟩
    rw [hkW, hvU]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · linear_combination m * W.1 * ha + (n - m * a * b) * U.1 * hq1
    · linear_combination m * W.2 * ha + (n - m * a * b) * U.2 * hq1
  refine ⟨?_, fun {κ} _ π hπ R hker ψ hψ M ℓ hM hR => ?_⟩
  · obtain ⟨m, n, h1⟩ := hspan (1, 0)
    obtain ⟨m', n', h2⟩ := hspan (0, 1)
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at h1 h2
    have hone : (m * n' - n * m') * (k.1 * v.2 - k.2 * v.1) = 1 := by
      linear_combination (m' * k.2 + n' * v.2) * h1.1 + h2.2 - (m' * k.1 + n' * v.1) * h1.2
    exact Int.isUnit_iff_abs_eq.1 (IsUnit.of_mul_eq_one_right _ hone)
  -- the class that is one on the normal generator
  obtain ⟨φ, hφx, hFφ⟩ : ∃ φ : BorderedGroup true 0 1 α β →* Multiplicative ℤ,
      φ (E (Λ (ofAdd k))) = ofAdd 1 ∧ ∀ g, (F g).toAdd.natAbs = (φ (E g)).toAdd.natAbs := by
    rcases Int.natAbs_eq_iff.1 hF with h | h
    · exact ⟨F.comp E.symm.toMonoidHom, toAdd.injective (by simpa using h), fun g => by simp⟩
    · exact ⟨(F.comp E.symm.toMonoidHom)⁻¹, toAdd.injective (by simp [h]), fun g => by simp⟩
  have hp : (φ fibre).toAdd.natAbs = α 0 * α 1 := by
    rw [hdeg φ hφx, Fin.prod_univ_two]
  have hsur : Function.Surjective φ := fun z => ⟨E (Λ (ofAdd k)) ^ z.toAdd, by
    rw [map_zpow, hφx, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]⟩
  have hd : φ fibre ≠ 1 := fun h => by
    rw [h, toAdd_one, Int.natAbs_zero] at hp
    have := Nat.mul_pos (two_pos.trans_le (hα 0)) (two_pos.trans_le (hα 1))
    omega
  -- every class is a multiple of it
  set ψ' := ψ.comp E.symm.toMonoidHom
  set m := (ψ' (E (Λ (ofAdd k)))).toAdd
  have hψφ : ∀ y, ψ' y = φ y ^ m := fun y => by
    have h := map_eq_one_of_normalClosure htop (ψ' * ((zpowGroupHom m).comp φ)⁻¹) (by
      simp [hφx, m, ← ofAdd_zsmul]) y
    rwa [MonoidHom.mul_apply, MonoidHom.inv_apply, ← div_eq_mul_inv, div_eq_one] at h
  have hm : m ≠ 0 := fun h0 => hψ (MonoidHom.ext fun g => by
    have := hψφ (E g)
    rw [h0, zpow_zero] at this
    simpa [ψ'] using this)
  have hb := natAbs_fibre_mul_le (n := 0) (fun i => two_pos.trans_le (hα i)) hco hsur hd
    (π := E.toMonoidHom.comp π) (E.surjective.comp hπ) (R := R) (M := M) (ℓ := ℓ)
    (fun x hx => hker (MonoidHom.mem_ker.2 (E.injective (by
      simpa using MonoidHom.mem_ker.1 hx)))) (fun s => ?_)
    fun w hw => ⟨by simp [(hR w hw).1], (hR w hw).2⟩
  · set B : ℕ := Fintype.card κ * (2 * (ℓ * M) + 1)
    have hχ := sixth_le_coneSum hα (hcop (by decide))
    have h0 : (0 : ℚ) ≤ ((φ fibre).toAdd.natAbs : ℚ) := Nat.cast_nonneg _
    have h6 : ((φ fibre).toAdd.natAbs : ℚ) ≤ (6 * B : ℕ) := by
      push_cast at hb ⊢
      nlinarith [mul_le_mul_of_nonneg_left hχ h0]
    have hq' : q.natAbs = 1 := by
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 hq1 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
    rw [hFφ, hq, map_zpow, toAdd_zpow, smul_eq_mul, Int.natAbs_mul, hq', one_mul]
    exact_mod_cast h6
  · refine le_trans ?_ (hM s)
    have h := congrArg (fun z => z.toAdd.natAbs) (hψφ (E (π (FreeGroup.of s))))
    simp only [ψ', MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply,
      toAdd_zpow, smul_eq_mul, Int.natAbs_mul] at h
    rw [h]
    exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.2 hm)

end LowDimensionalTopology.SeifertBordered
