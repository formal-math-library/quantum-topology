/-
Factorisable data of the braiding through the bicharacter on the weights modulo ℓ.
-/
import Canon.ChainFactorization.CharacterVariety.BraidingData
import Canon.Lemmas.StatementNotions.SmallHopf.Factorizable

/-!
# Factorisable data and the bicharacter

Let the order `ℓ` of `q` be allowed and let the root of `q` that the data `D` of the braiding use
have `ℓ`-th power one.  The data are factorisable exactly when the lattice `X^M` of the weights of
the transparent objects is `ℓ Λ`, that is, when the bicharacter `q^B` on `Λ / ℓ Λ`, the weights of
the small quantum group, has non-degenerate double braiding.  Every such bicharacter is that of
factorisable data, after a change of the denominator of the form.

## Main results

* `ShortProofs.isFactorisableBraiding_iff`: factorisability is the non-degeneracy of the double
  braiding on weights.
* `ShortProofs.exists_isFactorisableBraiding_of_bicharacter`: every such bicharacter occurs.
* `ShortProofs.IsFactorisableBraiding.exists_rMatrix_eq`: the roots of `q` of `ℓ`-th power one give
  all R-matrices.
-/

open QuantumGroup ChainFactorization Supplements

namespace ShortProofs

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}

/-- Data with a root of `q` of `ℓ`-th power one are factorisable if all weights of transparent
objects are in `ℓ Λ`. -/
theorem isFactorisableBraiding_of_mugerLattice (hq : G.IsFrobeniusOrder q)
    (hr : D.qRoot ^ orderOf q = 1) (h : ∀ x ∈ mugerLattice D, ∃ z : Λ, x = orderOf q • z) :
    IsFactorisableBraiding D := by
  have : Fact (G.IsFrobeniusOrder q) := ⟨hq⟩
  obtain ⟨R, hR, -⟩ :=
    SmallHopf.existsUnique_forall_map_eq_rMatrix (RibbonDatum.bicharacter_nsmul_left hr)
  exact ⟨⟨R, hR, SmallHopf.isFactorizable_of_mugerLattice h hR⟩⟩

/-- For factorisable data `q^B` is trivial between `ℓ Λ` and `Λ`. -/
theorem IsFactorisableBraiding.bicharacter_nsmul_left (hD : IsFactorisableBraiding D)
    (hq : G.IsFrobeniusOrder q) (x y : Λ) : D.bicharacter (orderOf q • x) y = 1 := by
  have : Fact (G.IsFrobeniusOrder q) := ⟨hq⟩
  obtain ⟨R, hR, -⟩ := hD.exists_isFactorizable
  exact SmallHopf.bicharacter_nsmul_left_of_forall_map_eq hR x y

/-- For factorisable data the weights of the transparent objects are those in `ℓ Λ`. -/
theorem IsFactorisableBraiding.mem_mugerLattice_iff (hD : IsFactorisableBraiding D)
    (hq : G.IsFrobeniusOrder q) (x : Λ) : x ∈ mugerLattice D ↔ ∃ z : Λ, x = orderOf q • z := by
  have : Fact (G.IsFrobeniusOrder q) := ⟨hq⟩
  obtain ⟨R, hR, hF⟩ := hD.exists_isFactorizable
  refine ⟨(SmallHopf.isFactorizable_iff hR).1 hF x, ?_⟩
  rintro ⟨z, rfl⟩
  exact nsmul_mem_mugerLattice (hD.bicharacter_nsmul_left hq) z

/-- For factorisable data only the weights in `ℓ Λ` have trivial double braiding with every
weight. -/
theorem IsFactorisableBraiding.doubleBraiding_eq_one_iff (hD : IsFactorisableBraiding D)
    (hq : G.IsFrobeniusOrder q) (x : Λ) :
    (∀ y : Λ, D.bicharacter x y * D.bicharacter y x = 1) ↔ ∃ z : Λ, x = orderOf q • z :=
  (mem_mugerLattice_iff_doubleBraiding x).symm.trans (hD.mem_mugerLattice_iff hq x)

/-- For a root of `q` of `ℓ`-th power one, data are factorisable exactly when only the weights in
`ℓ Λ` have trivial double braiding with every weight. -/
theorem isFactorisableBraiding_iff (hq : G.IsFrobeniusOrder q) (hr : D.qRoot ^ orderOf q = 1) :
    IsFactorisableBraiding D ↔ ∀ x : Λ, (∀ y : Λ, D.bicharacter x y * D.bicharacter y x = 1) →
      ∃ z : Λ, x = orderOf q • z :=
  ⟨fun h x => (h.doubleBraiding_eq_one_iff hq x).1, fun h =>
    isFactorisableBraiding_of_mugerLattice hq hr fun x hx =>
      h x ((mem_mugerLattice_iff_doubleBraiding x).1 hx)⟩

/-- **Every non-degenerate bicharacter on `Λ / ℓ Λ` is that of factorisable data**: if `q^B` is
trivial between `ℓ Λ` and `Λ` and only the weights in `ℓ Λ` have trivial double braiding with every
weight, there are factorisable data with the same bicharacter and the same signs, in which the root
of `q` has `ℓ`-th power one. -/
theorem exists_isFactorisableBraiding_of_bicharacter (hq : G.IsFrobeniusOrder q)
    (h : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    (h' : ∀ x : Λ, (∀ y : Λ, D.bicharacter x y * D.bicharacter y x = 1) →
      ∃ z : Λ, x = orderOf q • z) :
    ∃ D' : RibbonDatum G ℂ q, IsFactorisableBraiding D' ∧
      (∀ x y, D'.bicharacter x y = D.bicharacter x y) ∧ D'.parity = D.parity ∧
      D'.qRoot ^ orderOf q = 1 := by
  -- the exponents of the root that give a root of unity of order dividing `ℓ`
  let A : AddSubgroup ℤ :=
    { carrier := {n | (D.qRoot ^ n) ^ orderOf q = 1}
      add_mem' := fun {a b} ha hb => by
        rw [Set.mem_ofPred_eq] at ha hb ⊢
        rw [zpow_add, mul_pow, ha, hb, one_mul]
      zero_mem' := by simp
      neg_mem' := fun {a} ha => by
        rw [Set.mem_ofPred_eq] at ha ⊢
        rw [zpow_neg, inv_pow, ha, inv_one] }
  obtain ⟨n, hn⟩ := Int.subgroup_cyclic A
  rw [← AddSubgroup.zmultiples_eq_closure] at hn
  have hdvd : ∀ {m : ℤ}, m ∈ A → n ∣ m := fun {m} hm => by
    rw [hn] at hm
    exact Int.mem_zmultiples_iff.1 hm
  have hd : n ∣ D.denom := hdvd <| show (D.qRoot ^ D.denom) ^ orderOf q = 1 by
    rw [D.qRoot_zpow, pow_orderOf_eq_one]
  have hf : ∀ x y, n ∣ D.form x y := fun x y => hdvd <| by
    have hxy := h x y
    rw [RibbonDatum.bicharacter, map_nsmul, AddMonoidHom.nsmul_apply, nsmul_eq_mul, mul_comm,
      zpow_mul, zpow_natCast] at hxy
    exact hxy
  have hn0 : n ≠ 0 := fun h0 => D.denom_ne_zero (zero_dvd_iff.1 (h0 ▸ hd))
  have hnA : (D.qRoot ^ n) ^ orderOf q = 1 := show n ∈ A by
    rw [hn]
    exact AddSubgroup.mem_zmultiples n
  let D' : RibbonDatum G ℂ q :=
    { denom := D.denom / n
      denom_ne_zero := fun h0 => D.denom_ne_zero (by rw [← Int.mul_ediv_cancel' hd, h0, mul_zero])
      form := AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => D.form x y / n) fun y y' => by
          rw [map_add, Int.add_ediv_of_dvd_left (hf x y)])
        fun x x' => AddMonoidHom.ext fun y => by
          simp only [AddMonoidHom.mk'_apply, map_add, AddMonoidHom.add_apply,
            Int.add_ediv_of_dvd_left (hf x y)]
      form_symm := fun x y => congrArg (· / n) (D.form_symm x y)
      form_root := fun x i => by
        simp only [AddMonoidHom.mk'_apply]
        rw [D.form_root, Int.mul_ediv_assoc' _ hd]
      qRoot := D.qRoot ^ n
      qRoot_zpow := by rw [← zpow_mul, Int.mul_ediv_cancel' hd, D.qRoot_zpow]
      parity := D.parity
      parity_root := D.parity_root }
  have hb : ∀ x y, D'.bicharacter x y = D.bicharacter x y := fun x y => by
    change (D.qRoot ^ n) ^ (D.form x y / n) = D.qRoot ^ D.form x y
    rw [← zpow_mul, Int.mul_ediv_cancel' (hf x y)]
  exact ⟨D', (isFactorisableBraiding_iff hq hnA).2 fun x hx => h' x fun y => by
    rw [← hb, ← hb]; exact hx y, hb, rfl, hnA⟩

/-- **Roots of `q` of `ℓ`-th power one give every R-matrix**: factorisable data have the R-matrices
of factorisable data with the same signs in which the root of `q` has `ℓ`-th power one. -/
theorem IsFactorisableBraiding.exists_rMatrix_eq (hD : IsFactorisableBraiding D)
    (hq : G.IsFrobeniusOrder q) :
    ∃ D' : RibbonDatum G ℂ q, IsFactorisableBraiding D' ∧ D'.qRoot ^ orderOf q = 1 ∧
      D'.parity = D.parity ∧
      ∀ V W : FreeLusztigRep G ℂ q, rMatrix D' V W = rMatrix D V W := by
  obtain ⟨D', hD', hb, hp, hr⟩ := exists_isFactorisableBraiding_of_bicharacter hq
    (hD.bicharacter_nsmul_left hq) fun x => (hD.doubleBraiding_eq_one_iff hq x).1
  exact ⟨D', hD', hr, hp, fun V W => by simp only [rMatrix, hb]⟩

end ShortProofs
