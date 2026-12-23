/-
Standard data of the braiding exist and are factorisable.
-/
import Canon.ChainFactorization.CharacterVariety.BraidingData
import Canon.Lemmas.ChainFactorization.RootOfUnityChoice
import Canon.Lemmas.ShortProofs.CharacterVariety.FactorisablePair

/-!
# The standard braiding at a root of unity

Under the standing assumption on `(G, q)` standard data of the braiding exist, and standard data
are factorisable: this is the computation in the proof of Theorem 3.2 of
Ganev–Jordan–Safronov.

## Main results

* `ShortProofs.IsStandardBraiding.isFactorisableBraiding`: standard data are factorisable.
* `ShortProofs.exists_isStandardBraiding`: standard data exist.
-/

open QuantumGroup ChainFactorization

namespace ShortProofs

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}

/-- For a root of `q` with trivial `ℓ`-th power the denominator of the form is prime to `ℓ`. -/
theorem isCoprime_denom (hG : G.IsFrobeniusOrder q) (hr : D.qRoot ^ orderOf q = 1) :
    IsCoprime (orderOf q : ℤ) D.denom := by
  refine isCoprime_order_of_coprime ?_
  have hroot := orderOf_qRoot_eq hr
  have h1 : orderOf (D.qRoot ^ D.denom.natAbs) = orderOf D.qRoot := by
    rw [hroot]
    rcases Int.natAbs_eq D.denom with h | h
    · rw [← zpow_natCast, ← h, D.qRoot_zpow]
    · rw [← orderOf_inv, ← zpow_natCast, ← zpow_neg, ← h, D.qRoot_zpow]
  rcases Nat.eq_zero_or_pos D.denom.natAbs with h0 | h0
  · exact absurd (Int.natAbs_eq_zero.1 h0) D.denom_ne_zero
  rw [orderOf_pow' _ h0.ne', Nat.div_eq_self, hroot] at h1
  exact h1.resolve_left (by have := hG.one_lt; omega)

/-- In a simple factor a weight whose pairings with the coroots are divisible by `ℓ` is a multiple
of `ℓ` in the factor. -/
theorem exists_nsmul_of_isSimpleFactor {P : Submodule ℤ Λ} {S : Set I}
    (hroot : ∀ i ∈ S, G.root i ∈ P) (h : IsSimpleFactor G (orderOf q) P S) (x : P)
    (hx : ∀ i ∈ S, (orderOf q : ℤ) ∣ G.coroot i x) : ∃ z : P, x = orderOf q • z := by
  classical
  obtain ⟨-, -, hsep, hdet⟩ := h
  obtain ⟨T, rfl⟩ : ∃ T : Finset I, ↑T = S := ⟨S.toFinset, Set.coe_toFinset S⟩
  set A : Matrix T T ℤ := G.cartan.cartan.submatrix (↑) (↑) with hA
  have hN : IsCoprime (orderOf q : ℤ) A.det := isCoprime_order_of_coprime (hdet T rfl)
  choose m hm using fun i : T => hx i i.2
  let w : P := ∑ j : T, (A.adjugate.mulVec m) j • (⟨G.root j, hroot j j.2⟩ : P)
  have hk : A.det • x = orderOf q • w := by
    refine sub_eq_zero.1 (Subtype.ext (hsep _ (Submodule.coe_mem _) fun i hi => ?_))
    have h2 := congrFun (show A.mulVec (A.adjugate.mulVec m) = A.det • m by
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec])
      ⟨i, hi⟩
    have hw : G.coroot i w = A.det * m ⟨i, hi⟩ := by
      rw [← smul_eq_mul, ← Pi.smul_apply, ← h2]
      simp only [w, Submodule.coe_sum, Submodule.coe_smul, map_sum, map_zsmul, G.coroot_root,
        Matrix.mulVec, dotProduct, hA, Matrix.submatrix_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [AddSubgroupClass.coe_sub, map_sub, Submodule.coe_smul, map_zsmul]
    rw [show ((orderOf q • w : P) : Λ) = orderOf q • (w : Λ) from rfl, map_nsmul, hw, hm ⟨i, hi⟩,
      smul_eq_mul, nsmul_eq_mul]
    ring
  obtain ⟨u, v, huv⟩ := hN
  refine ⟨u • x + v • w, ?_⟩
  rw [smul_add, smul_comm (orderOf q) v, ← hk, smul_smul v, ← natCast_zsmul, smul_smul,
    ← add_smul, mul_comm _ u, huv, one_smul]

/-- **For standard data `X^M` is `ℓ Λ`**: the weights of transparent objects are the multiples of
`ℓ`. -/
theorem IsStandardBraiding.mem_mugerLattice_iff (hD : IsStandardBraiding D) (x : Λ) :
    x ∈ mugerLattice D ↔ ∃ z : Λ, x = orderOf q • z := by
  classical
  have hG := hD.isFrobeniusOrder
  refine ⟨fun hx => ?_, fun ⟨z, hz⟩ => hz ▸
    nsmul_mem_mugerLattice (RibbonDatum.bicharacter_nsmul_left hD.qRoot_pow) z⟩
  obtain ⟨m, c, P, hP, hr, -, hf, horth⟩ := hD.exists_orthogonal_factors
  have hmem : x ∈ ⨆ t, P t := hP.submodule_iSup_eq_top ▸ Submodule.mem_top
  obtain ⟨f, hf'⟩ := (Submodule.mem_iSup_iff_exists_finsupp P x).1 hmem
  obtain ⟨hfP, hsum⟩ := hf'
  rw [f.sum_fintype _ fun _ => rfl] at hsum
  have hdvd : ∀ (t : Fin m) (y : Λ), y ∈ P t → (orderOf q : ℤ) ∣ D.form (f t) y := by
    intro t y hy
    have h1 := dvd_of_dvd_two_mul hG ((ShortProofs.mem_mugerLattice_iff hD.qRoot_pow x).1 hx y)
    rwa [← hsum, map_sum, AddMonoidHom.finsetSum_apply, Finset.sum_eq_single t
      (fun s _ hs => horth s t hs _ (hfP s) y hy)
      (fun hn => absurd (Finset.mem_univ t) hn)] at h1
  have hd := isCoprime_denom hG hD.qRoot_pow
  have hz : ∀ t, ∃ z : P t, (⟨f t, hfP t⟩ : P t) = orderOf q • z := by
    intro t
    rcases hf t with ⟨n, ε, e, -, hB⟩ | hs
    · have ha : ∀ a, (orderOf q : ℤ) ∣ ε.repr ⟨f t, hfP t⟩ a := fun a => by
        have h1 := hdvd t (ε a) (ε a).2
        have h2 : (f t : Λ) = ∑ b, ε.repr ⟨f t, hfP t⟩ b • (ε b : Λ) :=
          (congrArg Subtype.val (ε.sum_repr ⟨f t, hfP t⟩)).symm.trans (Submodule.coe_sum _ _ _)
        rw [h2] at h1
        simp only [map_sum, map_zsmul, AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply, hB,
          smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
        exact hd.dvd_of_dvd_mul_right h1
      choose k hk using ha
      refine ⟨∑ a, k a • ε a, ?_⟩
      conv_lhs => rw [← ε.sum_repr ⟨f t, hfP t⟩]
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [hk a, ← natCast_zsmul, smul_smul]
    · refine exists_nsmul_of_isSimpleFactor (fun i hi => hi ▸ hr i) hs _ fun i hi => ?_
      have h1 := hdvd t (G.root i) (hi ▸ hr i)
      rw [D.form_root, ReductiveDatum.rootPairing, AddMonoidHom.smul_apply, smul_eq_mul] at h1
      exact (isCoprime_order_of_coprime (a := (G.cartan.d i : ℤ))
        (by simpa using hG.coprime i)).dvd_of_dvd_mul_left (hd.dvd_of_dvd_mul_left h1)
  choose z hz using hz
  refine ⟨∑ t, (z t : Λ), ?_⟩
  rw [← hsum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun t _ => congrArg Subtype.val (hz t)

/-- **Standard data are factorisable.** -/
theorem IsStandardBraiding.isFactorisableBraiding {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}
    (hD : IsStandardBraiding D) : IsFactorisableBraiding D :=
  isFactorisableBraiding_of_mugerLattice hD.isFrobeniusOrder hD.qRoot_pow fun x =>
    (hD.mem_mugerLattice_iff x).1

/-- In a general linear factor of a product all symmetrizers are one. -/
theorem d_eq_one_of_isGLFactor {m : ℕ} {c : I → Fin m} {P : Fin m → Submodule ℤ Λ}
    (hr : ∀ i, G.root i ∈ P (c i)) (hc : ∀ i t, t ≠ c i → ∀ x ∈ P t, G.coroot i x = 0)
    (hG : G.IsFrobeniusOrder q) (t : Fin m) {n : ℕ} (ε : Module.Basis (Fin n) ℤ (P t))
    (e : Fin (n - 1) ≃ {i | c i = t})
    (he : ∀ p : Fin (n - 1), G.root (e p) = (ε ⟨p, by omega⟩ : Λ) - ε ⟨p + 1, by omega⟩ ∧
      ∀ a, G.coroot (e p) (ε a) = (if a = ⟨p, by omega⟩ then 1 else 0) -
        if a = ⟨p + 1, by omega⟩ then 1 else 0)
    (p : Fin (n - 1)) : G.cartan.d (e p) = 1 := by
  classical
  obtain ⟨k, -, hk⟩ := exists_d_eq_of_isGLFactor ε e he hG
  obtain ⟨j, hj, hj1⟩ := G.isNormalized (Finset.univ.filter fun i => c i = t)
    ⟨e p, Finset.mem_filter.2 ⟨Finset.mem_univ _, (e p).2⟩⟩ fun i hi j hj hlink => by
      rw [Finset.mem_filter] at hi hj
      rw [CartanDatum.IsLinked, ← G.coroot_root,
        hc i (c j) (fun h => hj ⟨Finset.mem_univ _, h.trans hi.2⟩) _ (hr j)] at hlink
      exact lt_irrefl _ hlink
  obtain ⟨p', hp'⟩ := e.surjective ⟨j, (Finset.mem_filter.1 hj).2⟩
  rw [hk p, ← hk p', hp']
  exact hj1

/-- **Standard data exist** for every pair that satisfies the standing assumption. -/
theorem exists_isStandardBraiding (h : SatisfiesRootOfUnityAssumption G q) :
    ∃ D : RibbonDatum G ℂ q, IsStandardBraiding D := by
  classical
  have hG := h.isFrobeniusOrder
  obtain ⟨m, c, P, hP, hr, hc, hf⟩ := h.isAllowedProduct
  have hex : ∀ t, ∃ (N : ℤ) (B : P t →ₗ[ℤ] P t →ₗ[ℤ] ℤ), IsCoprime (orderOf q : ℤ) N ∧
      (∀ x y, B x y = B y x) ∧
      (∀ i ∈ {i | c i = t}, ∀ (hi : G.root i ∈ P t) (x : P t),
        B x ⟨G.root i, hi⟩ = N * (G.cartan.d i * G.coroot i x)) ∧
      ((∃ (n : ℕ) (ε : Module.Basis (Fin n) ℤ (P t)) (e : Fin (n - 1) ≃ {i | c i = t}),
          (∀ p : Fin (n - 1), G.root (e p) = (ε ⟨p, by omega⟩ : Λ) - ε ⟨p + 1, by omega⟩ ∧
            ∀ a, G.coroot (e p) (ε a) = (if a = ⟨p, by omega⟩ then 1 else 0) -
              if a = ⟨p + 1, by omega⟩ then 1 else 0) ∧
          ∀ a b, B (ε a) (ε b) = if a = b then N else 0) ∨
        IsSimpleFactor G (orderOf q) (P t) {i | c i = t}) := by
    intro t
    rcases hf t with ⟨n, ε, e, he⟩ | hs
    · let B : P t →ₗ[ℤ] P t →ₗ[ℤ] ℤ :=
        LinearMap.mk₂ ℤ (fun x y => ∑ a, ε.repr x a * ε.repr y a)
          (fun x x' y => by simp [add_mul, Finset.sum_add_distrib])
          (fun r x y => by simp [mul_assoc, ← Finset.mul_sum])
          (fun x y y' => by simp [mul_add, Finset.sum_add_distrib])
          (fun r x y => by simp [← Finset.mul_sum, mul_left_comm])
      have hB : ∀ x a, B x (ε a) = ε.repr x a := fun x a => by
        simp [B, Finsupp.single_apply]
      refine ⟨1, B, isCoprime_one_right, fun x y => by simp [B, mul_comm],
        fun i hi hroot x => ?_, Or.inl ⟨n, ε, e, he, fun a b => ?_⟩⟩
      · obtain ⟨p, hp⟩ := e.surjective ⟨i, hi⟩
        obtain rfl : (e p : I) = i := congrArg Subtype.val hp
        have hr' : (⟨G.root (e p), hroot⟩ : P t) = ε ⟨p, by omega⟩ - ε ⟨p + 1, by omega⟩ :=
          Subtype.ext (he p).1
        have hx : G.coroot (e p) x = ε.repr x ⟨p, by omega⟩ - ε.repr x ⟨p + 1, by omega⟩ := by
          have h1 : ∀ y : P t, G.coroot (e p) y =
              ((G.coroot (e p)).comp (P t).subtype.toAddMonoidHom) y := fun _ => rfl
          have h2 : ∀ a, ((G.coroot (e p)).comp (P t).subtype.toAddMonoidHom) (ε a) =
              (if a = ⟨p, by omega⟩ then 1 else 0) - if a = ⟨p + 1, by omega⟩ then 1 else 0 :=
            fun a => (he p).2 a
          conv_lhs => rw [h1, ← ε.sum_repr x]
          simp only [map_sum, map_zsmul, h2, smul_eq_mul]
          simp [mul_sub, Finset.sum_sub_distrib]
        rw [hr', map_sub, hB, hB, hx, d_eq_one_of_isGLFactor hr hc hG t ε e he p]
        simp
      · rw [hB, Module.Basis.repr_self, Finsupp.single_apply]
    · obtain ⟨N, B, hN, hsymm, hroot⟩ := exists_form_of_isSimpleFactor hG hs
      exact ⟨N, B, hN, hsymm, hroot, Or.inr hs⟩
  choose N B hN hsymm hroot hfac using hex
  let Φ : (DirectSum (Fin m) fun t => P t) ≃ₗ[ℤ] Λ :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap P) hP
  let π : ∀ t, Λ →ₗ[ℤ] P t := fun t =>
    DirectSum.component ℤ (Fin m) (fun t => P t) t ∘ₗ Φ.symm.toLinearMap
  have hπ : ∀ (s t : Fin m) (x : P s), π t x = DirectSum.component ℤ (Fin m) (fun t => P t) t
      (DirectSum.lof ℤ (Fin m) (fun t => P t) s x) := fun s t x => by
    change DirectSum.component ℤ (Fin m) (fun t => P t) t (Φ.symm x) = _
    congr 1
    rw [LinearEquiv.symm_apply_eq]
    exact (DirectSum.coeLinearMap_lof _ _ _).symm
  have hπ_self : ∀ (t : Fin m) (x : P t), π t x = x := fun t x => by
    rw [hπ, DirectSum.component.lof_self]
  have hπ_ne : ∀ (s t : Fin m) (x : P s), s ≠ t → π t x = 0 := fun s t x hst => by
    rw [hπ, DirectSum.component.of, dif_neg hst]
  have hsum : ∀ x : Λ, ∑ t, (π t x : Λ) = x := fun x => by
    conv_rhs => rw [← Φ.apply_symm_apply x, ← DirectSum.sum_univ_of (Φ.symm x)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun t _ => (DirectSum.coeLinearMap_of P t _).symm
  have hcoroot : ∀ i x, G.coroot i x = G.coroot i (π (c i) x) := fun i x => by
    conv_lhs => rw [← hsum x, map_sum]
    exact Finset.sum_eq_single (c i) (fun t _ ht => hc i t ht _ (π t x).2)
      (fun hn => absurd (Finset.mem_univ _) hn)
  let N' : Fin m → ℤ := fun t => ∏ s ∈ Finset.univ.erase t, N s
  have hNN : ∀ t, N' t * N t = ∏ s, N s := fun t =>
    Finset.prod_erase_mul _ _ (Finset.mem_univ t)
  let form : Λ →+ Λ →+ ℤ :=
    AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => ∑ t, N' t * B t (π t x) (π t y))
      (fun y y' => by simp [mul_add, Finset.sum_add_distrib]))
      (fun x x' => AddMonoidHom.ext fun y => by simp [mul_add, Finset.sum_add_distrib])
  have hform : ∀ (t : Fin m) (x y : P t), form x y = N' t * B t x y := fun t x y => by
    change ∑ s, N' s * B s (π s x) (π s y) = _
    rw [Finset.sum_eq_single t (fun s _ hs => by
      rw [hπ_ne t s y (Ne.symm hs), map_zero, mul_zero])
      (fun hn => absurd (Finset.mem_univ _) hn), hπ_self, hπ_self]
  have hprod : IsCoprime (orderOf q : ℤ) (∏ s, N s) := IsCoprime.prod_right fun s _ => hN s
  obtain ⟨u, v, huv⟩ := id hprod
  let D : RibbonDatum G ℂ q :=
    { denom := ∏ s, N s
      denom_ne_zero := fun h0 => by
        rw [h0, Int.isCoprime_iff_nat_coprime] at hprod
        simp at hprod
        exact absurd hG.one_lt (by simp [hprod])
      form := form
      form_symm := fun x y => by
        change ∑ t, N' t * B t (π t x) (π t y) = ∑ t, N' t * B t (π t y) (π t x)
        exact Finset.sum_congr rfl fun t _ => by rw [hsymm]
      form_root := fun x i => by
        change ∑ t, N' t * B t (π t x) (π t (G.root i)) = _
        rw [Finset.sum_eq_single (c i) (fun t _ ht => by
          rw [hπ_ne (c i) t ⟨_, hr i⟩ (Ne.symm ht), map_zero, mul_zero])
          (fun hn => absurd (Finset.mem_univ _) hn), hπ_self (c i) ⟨_, hr i⟩,
          hroot (c i) i rfl (hr i), ← mul_assoc, hNN, ← hcoroot, ReductiveDatum.rootPairing,
          AddMonoidHom.smul_apply, smul_eq_mul]
      qRoot := q ^ v
      qRoot_zpow := by
        have hv : v * ∏ s, N s = 1 + -u * orderOf q := by linarith
        rw [← zpow_mul, hv, zpow_add, zpow_one, mul_comm (-u), zpow_mul, zpow_natCast,
          pow_orderOf_eq_one, one_zpow, mul_one]
      parity := 0
      parity_root := fun _ => rfl }
  refine ⟨D, ⟨hG, ?_, m, c, P, hP, hr, hc, fun t => ?_, fun s t hst x hx y hy => ?_⟩⟩
  · change (q ^ v) ^ orderOf q = 1
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, pow_orderOf_eq_one,
      one_zpow]
  · refine (hfac t).imp_left ?_
    rintro ⟨n, ε, e, he, hB⟩
    refine ⟨n, ε, e, he, fun a b => ?_⟩
    change form (ε a) (ε b) = _
    rw [hform, hB, mul_ite, mul_zero, hNN]
  · change ∑ r, N' r * B r (π r x) (π r y) = 0
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hs : s = r
    · rw [hπ_ne t r ⟨y, hy⟩ (fun h => hst (hs.trans h.symm)), map_zero, mul_zero]
    · rw [hπ_ne s r ⟨x, hx⟩ hs, map_zero, LinearMap.zero_apply, mul_zero]

end ShortProofs
