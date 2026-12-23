/-
The data of a braiding for a covering group.
-/
import Canon.Lemmas.ShortProofs.CharacterVariety.FactorisablePair
import Canon.Lemmas.ShortProofs.CharacterVariety.StandardBraiding
import Canon.Lemmas.StatementNotions.SmallHopf.Factorizable

/-!
# The data of a braiding for a covering group

The weights of a covering group of a reductive group with weight lattice `Λ` are given by their
multiple `M ⊆ Λ` with the degree `N` of the covering, as in `SimplyConnectedLattice.lean`.  If the
group satisfies the standing assumption for a root of unity `q` of an order prime to `N`, then the
covering group has data of a factorisable braiding, too.  All data of a braiding at `q` extend to
the covering group.

## Main results

* `StatementNotions.GenusOne.exists_isFactorisableBraiding_covering`
* `StatementNotions.GenusOne.exists_ribbonDatum_covering`
-/

open QuantumGroup ChainFactorization ShortProofs

namespace StatementNotions.GenusOne

/-- **Factorisable braidings for covering groups.** -/
theorem exists_isFactorisableBraiding_covering {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}
    (hGq : SatisfiesRootOfUnityAssumption G q) {N : ℕ} (hN : 0 < N) (hNq : N.Coprime (orderOf q))
    {M : Submodule ℤ Λ} (hM : ∀ x : Λ, N • x ∈ M) {G' : ReductiveDatum I M}
    (hC : G'.cartan = G.cartan) (hroot : ∀ i, (G'.root i : Λ) = N • G.root i)
    (hcoroot : ∀ i x, N * G'.coroot i x = G.coroot i x) :
    ∃ D : RibbonDatum G' ℂ q, IsFactorisableBraiding D := by
  obtain ⟨D, hD⟩ := exists_isStandardBraiding hGq
  obtain ⟨a, b, hab⟩ : IsCoprime ((N ^ 2 : ℕ) : ℤ) (orderOf q : ℤ) :=
    Nat.isCoprime_iff_coprime.2 (hNq.pow_left 2)
  have hq (n : ℤ) : D.qRoot ^ (n * orderOf q) = 1 := by
    rw [mul_comm, zpow_mul, zpow_natCast, hD.qRoot_pow, one_zpow]
  let D' : RibbonDatum G' ℂ q :=
    { denom := (N ^ 2 : ℕ) * D.denom
      denom_ne_zero := mul_ne_zero (by positivity) D.denom_ne_zero
      form := (D.form.comp M.subtype.toAddMonoidHom).flip.comp M.subtype.toAddMonoidHom
      form_symm := fun x y => D.form_symm _ _
      form_root := fun x i => by
        change D.form (G'.root i : Λ) (x : Λ) = _
        rw [D.form_symm, hroot, map_nsmul, D.form_root, nsmul_eq_mul]
        change N * (D.denom * (G.cartan.d i * G.coroot i x)) =
          (N ^ 2 : ℕ) * D.denom * (G'.cartan.d i * G'.coroot i x)
        rw [hC, ← hcoroot]
        push_cast
        ring
      qRoot := D.qRoot ^ a
      qRoot_zpow := by
        rw [← zpow_mul, ← mul_assoc, eq_sub_of_add_eq hab, sub_mul, one_mul, zpow_sub,
          D.qRoot_zpow, mul_right_comm, hq, inv_one, mul_one]
      parity := 0
      parity_root := fun i => rfl }
  have hr : D'.qRoot ^ orderOf q = 1 := by
    change (D.qRoot ^ a) ^ orderOf q = 1
    rw [← zpow_natCast, ← zpow_mul, hq]
  have hG' : G'.IsFrobeniusOrder q := by
    rw [ReductiveDatum.IsFrobeniusOrder, hC]
    exact hGq.isFrobeniusOrder
  refine ⟨D', isFactorisableBraiding_of_mugerLattice hG' hr fun x hx => ?_⟩
  rw [mem_mugerLattice_iff hr] at hx
  obtain ⟨c, d, hcd⟩ : IsCoprime (N : ℤ) (orderOf q : ℤ) := Nat.isCoprime_iff_coprime.2 hNq
  obtain ⟨z, hz⟩ : ∃ z : Λ, (x : Λ) = orderOf q • z := by
    rw [← hD.mem_mugerLattice_iff, mem_mugerLattice_iff hD.qRoot_pow]
    intro y
    have h : (orderOf q : ℤ) ∣ 2 * D.form (N • y) x := hx ⟨_, hM y⟩
    rw [map_nsmul, AddMonoidHom.nsmul_apply, nsmul_eq_mul, mul_left_comm, D.form_symm] at h
    exact (Nat.isCoprime_iff_coprime.2 hNq.symm).dvd_of_dvd_mul_left h
  have hzM : z ∈ M := by
    have h : z = c • N • z + d • (x : Λ) := by
      rw [hz, ← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, hcd, one_smul]
    rw [h]
    exact M.add_mem (M.smul_mem c (hM z)) (M.smul_mem d x.2)
  exact ⟨⟨z, hzM⟩, Subtype.ext hz⟩

/-- **The data of a braiding extend to a covering group** of index prime to the order of `q`. -/
theorem exists_ribbonDatum_covering {I : Type*} [Fintype I] {Λ M : Type*} [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    {G : ReductiveDatum I Λ} {G' : ReductiveDatum I M} (hC : G'.cartan = G.cartan) {f : Λ →+ M}
    (hf : Function.Injective f) (hroot : ∀ i, f (G.root i) = G'.root i)
    (hcoroot : ∀ i x, G'.coroot i (f x) = G.coroot i x) {q : ℂˣ} (hq : 1 < orderOf q) {N : ℕ}
    (hN : N.Coprime (orderOf q)) (hM : ∀ y, N • y ∈ f.range) (D : RibbonDatum G ℂ q)
    (hD : ∀ x y, D.bicharacter (orderOf q • x) y = 1) :
    ∃ D' : RibbonDatum G' ℂ q, (∀ x y, D'.bicharacter (f x) (f y) = D.bicharacter x y) ∧
      ∀ x y, D'.bicharacter (orderOf q • x) y = 1 := by
  obtain ⟨a, b, hab⟩ : IsCoprime ((N ^ 2 : ℕ) : ℤ) (orderOf q : ℤ) :=
    Nat.isCoprime_iff_coprime.2 (hN.pow_left 2)
  have hN0 : N ≠ 0 := fun h => hq.ne' (by simpa [h] using hN)
  have ha : a ≠ 0 := fun h => by
    rw [h, zero_mul, zero_add] at hab
    have := Int.isUnit_iff.1 (IsUnit.of_mul_eq_one_right b hab)
    omega
  choose g hg using hM
  have hg' (x y) : g (x + y) = g x + g y := hf (by rw [map_add, hg, hg, hg, smul_add])
  let g' : M →+ Λ := AddMonoidHom.mk' g hg'
  have hgf (x) : g' (f x) = N • x := hf ((hg _).trans (map_nsmul f N x).symm)
  have hpow (x y) : D.bicharacter x y ^ (a * (N ^ 2 : ℕ)) = D.bicharacter x y := by
    have h1 : D.bicharacter x y ^ (orderOf q : ℤ) = 1 := by
      rw [← hD x y, RibbonDatum.bicharacter, RibbonDatum.bicharacter, ← zpow_mul, map_nsmul,
        AddMonoidHom.nsmul_apply, nsmul_eq_mul, mul_comm]
    rw [eq_sub_of_add_eq hab, zpow_sub, zpow_one, mul_comm b, zpow_mul, h1, one_zpow, inv_one,
      mul_one]
  let D' : RibbonDatum G' ℂ q :=
    { denom := a * (N ^ 2 : ℕ) * D.denom
      denom_ne_zero := mul_ne_zero (mul_ne_zero ha (by positivity)) D.denom_ne_zero
      form := a • (D.form.comp g').flip.comp g'
      form_symm := fun x y => congrArg (a • ·) (D.form_symm _ _)
      form_root := fun x i => by
        change a * D.form (g' (G'.root i)) (g' x) = _
        have h1 : N * G'.coroot i x = G.coroot i (g' x) := by
          rw [← hcoroot, ← nsmul_eq_mul, ← map_nsmul, ← hg]
          rfl
        rw [D.form_symm, ← hroot, hgf, map_nsmul, D.form_root, nsmul_eq_mul]
        change a * (N * (D.denom * (G.cartan.d i * G.coroot i (g' x)))) =
          a * (N ^ 2 : ℕ) * D.denom * (G'.cartan.d i * G'.coroot i x)
        rw [hC, ← h1]
        push_cast
        ring
      qRoot := D.qRoot
      qRoot_zpow := by
        rw [mul_comm, zpow_mul, D.qRoot_zpow, eq_sub_of_add_eq hab, zpow_sub, zpow_one, mul_comm b,
          zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, inv_one, mul_one]
      parity := 0
      parity_root := fun i => rfl }
  have key (x y) : D'.bicharacter x y = D.bicharacter (g' y) (g' x) ^ a := by
    rw [RibbonDatum.bicharacter, RibbonDatum.bicharacter, ← zpow_mul, mul_comm]
    rfl
  refine ⟨D', fun x y => ?_, fun x y => ?_⟩
  · have h1 : D.bicharacter (N • y) (N • x) = D.bicharacter x y ^ (N ^ 2 : ℕ) := by
      rw [RibbonDatum.bicharacter, RibbonDatum.bicharacter, ← zpow_natCast, ← zpow_mul, map_nsmul,
        map_nsmul, AddMonoidHom.nsmul_apply, D.form_symm, nsmul_eq_mul, nsmul_eq_mul]
      congr 1
      push_cast
      ring
    rw [key, hgf, hgf, h1, ← zpow_natCast, ← zpow_mul, mul_comm, hpow]
  · rw [key, map_nsmul, RibbonDatum.bicharacter, D.form_symm]
    exact (congrArg (· ^ a) (hD _ _)).trans (one_zpow a)

end StatementNotions.GenusOne
