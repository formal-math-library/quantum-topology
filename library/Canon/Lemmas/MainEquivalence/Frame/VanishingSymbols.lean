/-
Operators of smaller order on the generator of a cyclic module, and denominators.
-/
import Canon.Lemmas.MainEquivalence.Frame.CharacteristicPrimes

/-!
# Operators whose symbols vanish on the characteristic variety

If the symbol of an operator vanishes on the characteristic variety of a cyclic module, a power of
the operator acts on the generator like an operator of smaller order. On a localisation this gives a
relation between elements of the module, once denominators are cleared.

## Main results

* `DifferentialFrame.exists_pow_smul_eq`: powers act like operators of smaller order.
* `DifferentialFrame.exists_coeff_smul_eq`: operators of bounded order up to denominators.
-/

noncomputable section

open MvPolynomial

namespace DifferentialFrame

variable {R D : Type*} [CommRing R] [Ring D] {n : ℕ} {Φ : DifferentialFrame R D n}

/-- The symbol of a product of operators. -/
theorem prod_mem_orderLT {I : Type*} {P : I → D} (hP : ∀ i, P i ∈ Φ.orderLT 2) (l : List I) :
    (l.map P).prod ∈ Φ.orderLT (l.length + 1) ∧
      Φ.symbol l.length (l.map P).prod = (l.map fun i => Φ.symbol 1 (P i)).prod := by
  induction l with
  | nil =>
    refine ⟨Φ.one_mem_orderLT, ?_⟩
    rw [List.map_nil, List.prod_nil, ← Φ.nf_one]
    exact Φ.symbol_nf (isHomogeneous_one _ _)
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, List.map_cons, List.prod_cons,
      add_comm l.length 1]
    exact ⟨Φ.mul_mem_orderLT (a := 1) (b := l.length + 1) (hP i) ih.1,
      (Φ.symbol_mul (a := 1) (hP i) ih.1).trans (by rw [ih.2])⟩

/-- The symbol of a power of an operator. -/
theorem pow_mem_orderLT {a : ℕ} {P : D} (hP : P ∈ Φ.orderLT (a + 1)) (q : ℕ) :
    P ^ q ∈ Φ.orderLT (a * q + 1) ∧ Φ.symbol (a * q) (P ^ q) = Φ.symbol a P ^ q := by
  induction q with
  | zero =>
    refine ⟨by simpa using Φ.one_mem_orderLT, ?_⟩
    rw [pow_zero, pow_zero, mul_zero, ← Φ.nf_one]
    exact Φ.symbol_nf (isHomogeneous_one _ _)
  | succ q ih =>
    rw [pow_succ, Nat.mul_succ, pow_succ, add_assoc]
    exact ⟨Φ.mul_mem_orderLT ih.1 hP, (Φ.symbol_mul ih.1 hP).trans (by rw [ih.2])⟩

/-- **An operator whose symbol vanishes on the characteristic variety** of a cyclic module: one of
its powers acts on the generator like an operator of smaller order. -/
theorem exists_pow_smul_eq [IsNoetherianRing R] {M : Type*} [AddCommGroup M] [Module D M] {x : M}
    {a : ℕ} {P : D} (hP : P ∈ Φ.orderLT (a + 1))
    (h : ∀ θ ∈ Φ.characteristicPrimes (Submodule.span D {x}), Φ.symbol a P ∈ θ.asIdeal) :
    ∃ q, ∃ Q ∈ Φ.orderLT (a * q), P ^ q • x = Q • x := by
  have hs : Submodule.span D (({⟨x, Submodule.mem_span_singleton_self x⟩} :
      Finset (Submodule.span D {x})) : Set (Submodule.span D {x})) = ⊤ := by
    rw [Finset.coe_singleton, eq_top_iff]
    rintro ⟨y, hy⟩ -
    obtain ⟨P, rfl⟩ := Submodule.mem_span_singleton.1 hy
    exact Submodule.mem_span_singleton.2 ⟨P, rfl⟩
  have hG := spanFiltration_isGood (Φ := Φ) _ hs
  set G := Φ.spanFiltration _ hs
  have h1 : Φ.symbol a P ∈ (Module.annihilator (MvPolynomial (Fin n) R) G.Gr).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro J ⟨hJ, hJ'⟩
    exact h ⟨J, hJ'⟩ (hG.characteristicPrimes_eq ▸ hJ)
  obtain ⟨q, hq⟩ := h1
  have h2 := pow_mem_orderLT hP q
  rw [← h2.2] at hq
  have h3 := (G.mem_annihilator_iff (Φ.symbol_isHomogeneous _ _)).1 hq 0
    ⟨x, Submodule.mem_span_singleton_self x⟩ (AddSubgroup.subset_closure
      ⟨1, Φ.one_mem_orderLT, _, Finset.mem_coe.2 (Finset.mem_singleton_self _),
        (one_smul D _).symm⟩)
  have h4 : ∀ y ∈ G.level (a * q), ∃ Q ∈ Φ.orderLT (a * q), (y : M) = Q • x := fun y hy => by
    induction hy using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨Q, hQ, g, hg, rfl⟩ := hy
      obtain rfl := Finset.mem_singleton.1 (Finset.mem_coe.1 hg)
      exact ⟨Q, hQ, rfl⟩
    | zero => exact ⟨0, zero_mem _, (zero_smul D x).symm⟩
    | add y z _ _ hy hz =>
      obtain ⟨Q, hQ, hy⟩ := hy
      obtain ⟨Q', hQ', hz⟩ := hz
      exact ⟨Q + Q', add_mem hQ hQ', by rw [add_smul, ← hy, ← hz]; rfl⟩
    | neg y _ hy =>
      obtain ⟨Q, hQ, hy⟩ := hy
      exact ⟨-Q, neg_mem hQ, by rw [neg_smul, ← hy]; rfl⟩
  obtain ⟨Q, hQ, h5⟩ := h4 _ h3
  refine ⟨q, _, add_mem hQ (Φ.sub_nf_symbol_mem h2.1), ?_⟩
  rw [add_smul, ← h5, sub_smul]
  exact (add_sub_cancel _ _).symm

/-- **Denominators.** Let a module over operators be a localisation of `L`, and let `T` be an
increasing family of submodules of `L` such that functions keep them and fields raise the index by
one, up to denominators. Then operators of order less than `m` carry the first submodule to the
`m`th one, up to denominators. -/
theorem exists_coeff_smul_eq {R D M S L : Type*} [CommRing R] [Ring D] {n : ℕ}
    {Φ : DifferentialFrame R D n} [AddCommGroup M] [Module D M] [CommRing S] [AddCommGroup L]
    [Module S L] (U : Submonoid S) {i : S →+* R} {u : L →+ M}
    (hi : ∀ s x, Φ.coeff (i s) • u x = u (s • x)) {T : ℕ → Submodule S L} (hT : Monotone T)
    (hf : ∀ (f : R) (m), ∀ x ∈ T m, ∃ s ∈ U, ∃ y ∈ T m, Φ.coeff (i s * f) • u x = u y)
    (hop : ∀ l, ∃ s ∈ U, ∃ (d : S → S) (δ : L → L), (∀ r, i s * Φ.der l (i r) = i (d r)) ∧
      (∀ x, Φ.coeff (i s) • Φ.op l • u x = u (δ x)) ∧ ∀ m, ∀ x ∈ T m, δ x ∈ T (m + 1))
    {x : L} (hx : x ∈ T 1) {m : ℕ} {P : D} (hP : P ∈ Φ.orderLT m) :
    ∃ s ∈ U, ∃ y ∈ T m, Φ.coeff (i s) • P • u x = u y := by
  let p (m : ℕ) (z : M) : Prop := ∃ s ∈ U, ∃ y ∈ T m, Φ.coeff (i s) • z = u y
  have hc (a b : R) (z : M) : Φ.coeff a • Φ.coeff b • z = Φ.coeff b • Φ.coeff a • z := by
    rw [smul_smul, smul_smul, ← map_mul, ← map_mul, mul_comm]
  have hadd {m : ℕ} {z z' : M} (hz : p m z) (hz' : p m z') : p m (z + z') := by
    obtain ⟨s, hs, y, hy, h⟩ := hz
    obtain ⟨s', hs', y', hy', h'⟩ := hz'
    refine ⟨s' * s, mul_mem hs' hs, s' • y + s • y', add_mem ((T m).smul_mem _ hy)
      ((T m).smul_mem _ hy'), ?_⟩
    rw [map_mul, map_mul, mul_smul, smul_add, smul_add, h, hc, h', hi, hi, map_add]
  have hmul {m : ℕ} {z : M} (f : R) (hz : p m z) : p m (Φ.coeff f • z) := by
    obtain ⟨s, hs, y, hy, h⟩ := hz
    obtain ⟨s', hs', y', hy', h'⟩ := hf f m y hy
    refine ⟨s' * s, mul_mem hs' hs, y', hy', ?_⟩
    rw [← h', ← h, map_mul, map_mul, map_mul, mul_smul, mul_smul, hc (i s) f]
  have hder {m : ℕ} {z : M} (l) (hz : p m z) : p (m + 1) (Φ.op l • z) := by
    obtain ⟨s, hs, y, hy, h⟩ := hz
    obtain ⟨t, ht, d, δ, hd, hδ, hT'⟩ := hop l
    refine ⟨t * s * s, mul_mem (mul_mem ht hs) hs, s • δ y - d s • y, sub_mem
      ((T _).smul_mem _ (hT' m y hy)) ((T _).smul_mem _ (hT m.le_succ hy)), ?_⟩
    have h1 : Φ.coeff (i s) • Φ.op l • z = Φ.op l • u y - Φ.coeff (Φ.der l (i s)) • z := by
      rw [← h, smul_smul, smul_smul, Φ.op_coeff, add_smul, add_sub_cancel_right]
    rw [map_mul, map_mul, map_mul, map_mul, mul_smul, mul_smul, h1, smul_sub, smul_sub, hc (i s),
      hc (i t), hδ, hi, h, smul_smul, ← map_mul, hd, hi, map_sub]
  have hmon (α : Fin n →₀ ℕ) : p (α.degree + 1) (Φ.opMonomial α • u x) := by
    induction h : α.degree generalizing α with
    | zero =>
      rw [(Finsupp.degree_eq_zero_iff α).1 h, opMonomial_zero, one_smul]
      exact ⟨1, one_mem _, x, hx, by rw [map_one, map_one, one_smul]⟩
    | succ a ih =>
      obtain ⟨β, l, rfl⟩ := exists_eq_add_single (α := α) (by rintro rfl; simp at h)
      rw [add_comm β, opMonomial_add, opMonomial_single, mul_smul]
      rw [map_add, Finsupp.degree_single] at h
      exact hder l (ih β (by omega))
  obtain ⟨q, hq, rfl⟩ := hP
  refine polyLT_induction (P := fun q => p m (Φ.nf q • u x)) ?_ (fun q q' hq hq' => ?_)
    (fun α c hα => ?_) hq
  · exact ⟨1, one_mem _, 0, zero_mem _, by rw [map_zero, zero_smul, smul_zero, map_zero]⟩
  · rw [map_add, add_smul]
    exact hadd hq hq'
  · rw [nf_monomial, mul_smul]
    obtain ⟨s, hs, y, hy, h⟩ := hmul c (hmon α)
    exact ⟨s, hs, y, hT hα hy, h⟩

end DifferentialFrame
