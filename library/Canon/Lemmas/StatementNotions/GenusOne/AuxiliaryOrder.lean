/-
Roots of unity of large prime order for a reductive group, and the roots of the points of its torus.
-/
import Canon.Lemmas.ShortProofs.CharacterVariety.FactorisablePair
import Canon.Lemmas.StatementNotions.GenusOne.RegularRoot
import Canon.Lemmas.StatementNotions.SmallHopf.Factorizable

/-!
# Roots of unity of large prime order

Let a reductive group and a root of unity satisfy the standing assumption.  Then the group and any
root of unity of large prime order `p` satisfy it too, and above each point `s` of the torus there
are two kinds of points `c` with `c ^ p = s`: regular ones, which no element of the Weyl group other
than `1` fixes, and ones that every element of the Weyl group fixes that fixes `s`.

## Main results

* `StatementNotions.GenusOne.exists_prime_order`: the root of unity, with data of a braiding of the
  same form.
* `StatementNotions.GenusOne.exists_trivial_stabiliser`: the regular points.
* `StatementNotions.GenusOne.exists_equal_stabiliser`: the points with the stabiliser of `s`.
-/

open ChainFactorization QuantumGroup FurtherNotions.QuantumGroup.ReductiveDatum ShortProofs

namespace StatementNotions.GenusOne

section Order

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}

/-- The standing assumption holds at all large prime orders if it holds at one order. -/
theorem exists_forall_satisfiesRootOfUnityAssumption (h : SatisfiesRootOfUnityAssumption G q) :
    ∃ B : ℕ, ∀ q' : ℂˣ, (orderOf q').Prime → B < orderOf q' →
      SatisfiesRootOfUnityAssumption G q' := by
  classical
  obtain ⟨m, c, P, hP, hr, hc, hf⟩ := h.isAllowedProduct
  let a (t : Fin m) : ℕ := (G.cartan.cartan.submatrix
    ((↑) : Finset.univ.filter (c · = t) → I) ((↑) : Finset.univ.filter (c · = t) → I)).det.natAbs
  refine ⟨2 + ∑ i, G.cartan.d i + ∑ t, a t, fun q' hq' hB => ?_⟩
  have hcop {n : ℕ} (hn : 0 < n) (hn' : n ≤ ∑ i, G.cartan.d i + ∑ t, a t) :
      (orderOf q').Coprime n :=
    hq'.coprime_iff_not_dvd.2 fun h' => absurd (Nat.le_of_dvd hn h') (by omega)
  refine ⟨⟨hq'.one_lt, hq'.odd_of_ne_two (by omega), fun i => hcop (G.cartan.d_pos i) ?_⟩,
    m, c, P, hP, hr, hc, fun t => (hf t).imp_right fun ht => ⟨ht.1, ht.2.1, ht.2.2.1, ?_⟩⟩
  · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (Nat.le_add_right _ _)
  · intro T inst hT
    obtain rfl : inst = fun _ _ => Classical.propDecidable _ := Subsingleton.elim _ _
    obtain rfl : T = Finset.univ.filter (c · = t) := Finset.coe_injective (hT.trans (by simp))
    refine hcop (Nat.pos_of_ne_zero fun h0 => ?_) ((Finset.single_le_sum (f := a)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)).trans (Nat.le_add_left _ _))
    have h1 := ht.2.2.2 _ hT
    rw [h0, Nat.coprime_zero_right] at h1
    exact h.isFrobeniusOrder.one_lt.ne' h1

/-- A form without kernel has none modulo the numbers prime to its determinant. -/
theorem exists_forall_coprime_exists_eq_nsmul {B : Λ →+ Λ →+ ℤ} (hB : ∀ x, B x = 0 → x = 0) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ p : ℕ, N.Coprime p → ∀ x, (∀ y, (p : ℤ) ∣ B x y) → ∃ z, x = p • z := by
  classical
  let b := Module.Free.chooseBasis ℤ Λ
  let A : Matrix _ _ ℤ := .of fun i j => B (b i) (b j)
  have hA (v : _ → ℤ) (j) : A.vecMul v j = B (∑ i, v i • b i) (b j) := by
    simp [A, Matrix.vecMul, dotProduct, AddMonoidHom.finsetSum_apply]
  have hdet : A.det ≠ 0 := fun h => by
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
    have h0 : B (∑ i, v i • b i) = 0 := AddMonoidHom.toIntLinearMap_injective
      (b.ext fun j => (hA v j).symm.trans (congrFun hv0 j))
    exact hv (funext (Fintype.linearIndependent_iff.1 b.linearIndependent v (hB _ h0)))
  refine ⟨A.det.natAbs, Int.natAbs_ne_zero.2 hdet, fun p hp x hx => ?_⟩
  choose m hm using fun j => hx (b j)
  have h1 (i) : (p : ℤ) ∣ b.repr x i := by
    have h2 : A.vecMul (b.repr x) = (p : ℤ) • m := funext fun j => by
      rw [hA, b.sum_repr, hm, Pi.smul_apply, smul_eq_mul]
    have h3 := congrFun (congrArg A.adjugate.vecMul h2) i
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one,
      Matrix.smul_vecMul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at h3
    exact (Int.isCoprime_iff_nat_coprime.2 (by simpa using hp.symm)).dvd_of_dvd_mul_left
      (Dvd.intro _ h3.symm)
  choose z hz using h1
  refine ⟨∑ i, z i • b i, ?_⟩
  conv_lhs => rw [← b.sum_repr x]
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hz, mul_smul, natCast_zsmul]

/-- **Roots of unity of large prime order** with data of a braiding of the same form. -/
theorem exists_prime_order (h : SatisfiesRootOfUnityAssumption G q) (hD : IsFactorisableBraiding D)
    (B : ℕ) : ∃ (q' : ℂˣ) (D' : RibbonDatum G ℂ q'), (orderOf q').Prime ∧ B < orderOf q' ∧
      SatisfiesRootOfUnityAssumption G q' ∧ D'.form = D.form ∧ D'.denom = D.denom ∧
      IsFactorisableBraiding D' := by
  obtain ⟨B', hB'⟩ := exists_forall_satisfiesRootOfUnityAssumption h
  -- the form has no kernel
  have hdvd (n : ℕ) : ∀ x, D.form x = 0 → ∃ z, x = orderOf q ^ n • z := by
    induction n with
    | zero => exact fun x _ => ⟨x, by simp⟩
    | succ n ih =>
      intro x hx
      have hx' : ∀ y : Λ, (orderOf D.qRoot : ℤ) ∣ 2 * D.form x y := fun y => by simp [hx]
      obtain ⟨z, rfl⟩ := (hD.mem_mugerLattice_iff h.isFrobeniusOrder x).1 hx'
      obtain ⟨t, rfl⟩ := ih z (AddMonoidHom.ext fun y => by
        have h1 := DFunLike.congr_fun hx y
        rw [map_nsmul, AddMonoidHom.nsmul_apply, nsmul_eq_mul] at h1
        exact (mul_eq_zero.1 h1).resolve_left
          (Nat.cast_ne_zero.2 (Nat.zero_lt_one.trans h.isFrobeniusOrder.one_lt).ne'))
      exact ⟨t, by rw [smul_smul, pow_succ']⟩
  have hform (x : Λ) (hx : D.form x = 0) : x = 0 := by
    let b := Module.Free.chooseBasis ℤ Λ
    refine b.ext_elem fun i => ?_
    obtain ⟨z, hz⟩ := hdvd (b.repr x i).natAbs x hx
    rw [map_zero]
    refine Int.eq_zero_of_abs_lt_dvd (m := (orderOf q ^ (b.repr x i).natAbs : ℕ)) ?_ ?_
    · conv_rhs => rw [hz, map_nsmul, Finsupp.smul_apply, nsmul_eq_mul]
      exact dvd_mul_right _ _
    · rw [Int.abs_eq_natAbs]
      exact_mod_cast Nat.lt_pow_self h.isFrobeniusOrder.one_lt
  obtain ⟨N, hN0, hN⟩ := exists_forall_coprime_exists_eq_nsmul hform
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (B + B' + N + D.denom.natAbs + 3)
  have hζ := (Complex.isPrimitiveRoot_exp p hprime.ne_zero).isUnit_unit hprime.ne_zero
  set ζ := ((Complex.isPrimitiveRoot_exp p hprime.ne_zero).isUnit hprime.ne_zero).unit
  have hcop {n : ℕ} (hn : n ≠ 0) (hn' : n < p) : n.Coprime p :=
    (hprime.coprime_iff_not_dvd.2 fun hd => absurd (Nat.le_of_dvd (by omega) hd) (by omega)).symm
  have hζ' : IsPrimitiveRoot (ζ ^ D.denom) p :=
    hζ.zpow_of_gcd_eq_one _ (hcop (Int.natAbs_ne_zero.2 D.denom_ne_zero) (by omega))
  have hq' : orderOf (ζ ^ D.denom) = p := hζ'.eq_orderOf.symm
  have hGq' := hB' (ζ ^ D.denom) (hq'.symm ▸ hprime) (by omega)
  let D' : RibbonDatum G ℂ (ζ ^ D.denom) := { D with qRoot := ζ, qRoot_zpow := rfl }
  have hr : D'.qRoot ^ orderOf (ζ ^ D.denom) = 1 := by
    change ζ ^ orderOf (ζ ^ D.denom) = 1
    rw [hq', hζ.pow_eq_one]
  refine ⟨ζ ^ D.denom, D', hq'.symm ▸ hprime, by omega, hGq', rfl, rfl,
    isFactorisableBraiding_of_mugerLattice hGq'.isFrobeniusOrder hr fun x hx => ?_⟩
  have hx' : ∀ y : Λ, (orderOf ζ : ℤ) ∣ 2 * D.form x y := hx
  rw [hq']
  refine hN p (hcop hN0 (by omega)) x fun y => ?_
  have h1 := hx' y
  rw [← hζ.eq_orderOf] at h1
  exact ((Nat.prime_iff_prime_int.1 hprime).dvd_or_dvd h1).resolve_left fun h2 => by
    have := Int.le_of_dvd two_pos h2
    omega

end Order

section Points

variable {M : Type*} [AddCommGroup M] [Module.Free ℤ M] {W : Subgroup (M ≃ₗ[ℤ] M)} [Finite W]

omit [Finite W] in
/-- The points of a torus are divisible. -/
theorem exists_forall_pow_eq {p : ℕ} (hp : p ≠ 0) (s : Multiplicative M →* ℂˣ) :
    ∃ c : Multiplicative M →* ℂˣ, ∀ x, c x ^ p = s x := by
  obtain ⟨c, hc⟩ := Module.projective_lifting_property
    (p • LinearMap.id : Additive ℂˣ →ₗ[ℤ] Additive ℂˣ) (MonoidHom.toAdditiveRight s).toIntLinearMap
    fun z => by
      obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (z.toMul : ℂ) (Nat.pos_of_ne_zero hp)
      have ha0 : a ≠ 0 := fun h => z.toMul.ne_zero (by rw [← ha, h, zero_pow hp])
      exact ⟨.ofMul (Units.mk0 a ha0), congrArg Additive.ofMul (Units.ext ha)⟩
  exact ⟨AddMonoidHom.toMultiplicativeLeft c.toAddMonoidHom,
    fun x => congrArg Additive.toMul (LinearMap.congr_fun hc x.toAdd)⟩

/-- **Points with the same stabiliser**: for `p` prime to the order of a finite group each point of
a torus is the `p`-th power of a point with the same stabiliser in this group. -/
theorem exists_equal_stabiliser {p : ℕ} (hp : p ≠ 0) (hW : (Nat.card W).Coprime p)
    (s : Multiplicative M →* ℂˣ) : ∃ c : Multiplicative M →* ℂˣ, (∀ x, c x ^ p = s x) ∧
      ∀ w ∈ W, (∀ x, s (.ofAdd (w x)) = s (.ofAdd x)) → ∀ x, c (.ofAdd (w x)) = c (.ofAdd x) := by
  obtain ⟨c, hc⟩ := exists_forall_pow_eq hp s
  let V : Subgroup W :=
    { carrier := {w | ∀ x, s (.ofAdd (w.1 x)) = s (.ofAdd x)}
      one_mem' := fun _ => rfl
      mul_mem' := fun hv hw x => (hv _).trans (hw x)
      inv_mem' := fun {w} hw x => by
        rw [← hw]
        exact congrArg (fun x => s (.ofAdd x)) (w.1.apply_symm_apply x) }
  have := Fintype.ofFinite V
  have hn : (Nat.card V).Coprime p := hW.coprime_dvd_left V.card_subgroup_dvd_card
  set n := Nat.card V with hn'
  -- the average over the stabiliser
  let a : Multiplicative M →* ℂˣ :=
    ∏ v : V, c.comp (AddMonoidHom.toMultiplicative v.1.1.toLinearMap.toAddMonoidHom)
  have ha (x : M) : a (.ofAdd x) = ∏ v : V, c (.ofAdd (v.1.1 x)) := MonoidHom.finsetProd_apply ..
  have hap (x : M) : a (.ofAdd x) ^ p = s (.ofAdd x) ^ n := by
    rw [ha, ← Finset.prod_pow, Finset.prod_congr rfl fun v _ => (hc _).trans (v.2 x),
      Finset.prod_const, Finset.card_univ, hn', Nat.card_eq_fintype_card]
  refine ⟨a ^ n.gcdA p * s ^ n.gcdB p, fun x => ?_, fun w hw hsw x => ?_⟩
  · have hbez : (n : ℤ) * n.gcdA p + p * n.gcdB p = 1 := by
      rw [← Nat.gcd_eq_gcd_ab, hn.gcd_eq_one, Nat.cast_one]
    have h : a x ^ p = s x ^ n := hap x.toAdd
    change (a x ^ n.gcdA p * s x ^ n.gcdB p) ^ p = s x
    rw [mul_pow, ← zpow_natCast, zpow_comm, zpow_natCast, h, ← zpow_natCast, ← zpow_natCast,
      ← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm (n.gcdB p), hbez, zpow_one]
  · change a _ ^ n.gcdA p * s _ ^ n.gcdB p = a _ ^ n.gcdA p * s _ ^ n.gcdB p
    rw [hsw, ha, ha]
    congr 2
    exact Fintype.prod_equiv (Equiv.mulRight ⟨⟨w, hw⟩, hsw⟩) _ _ fun v => rfl

/-- **Regular points**: for a large prime `p` each point of a torus is the `p`-th power of a point
that no element of a given finite group other than `1` fixes. -/
theorem exists_trivial_stabiliser [Module.Finite ℤ M] :
    ∃ B : ℕ, ∀ p, p.Prime → B < p → ∀ s : Multiplicative M →* ℂˣ, ∃ c : Multiplicative M →* ℂˣ,
      (∀ x, c x ^ p = s x) ∧ ∀ w ∈ W, (∀ x, c (.ofAdd (w x)) = c (.ofAdd x)) → w = 1 := by
  -- a function that no element of the group fixes
  have h (w : {w : W // w ≠ 1}) : ∃ x, w.1.1 x - x ≠ 0 := by
    by_contra! h
    exact w.2 (Subtype.ext (LinearEquiv.ext fun x => sub_eq_zero.1 (h x)))
  choose a ha using h
  obtain ⟨f, -, hf⟩ := exists_mem_forall_apply_ne_zero (⊤ : AddSubgroup (M →+ ℤ))
    (fun w => w.1.1 (a w) - a w) fun w => by
      by_contra! h
      exact ha w ((Module.forall_dual_apply_eq_zero_iff ℤ _).1
        fun g => h g.toAddMonoidHom (AddSubgroup.mem_top _))
  obtain ⟨B, hB⟩ := exists_pow_eq_one_forall_mul_zpow_ne_one hf
  refine ⟨B, fun p hp hBp s => ?_⟩
  obtain ⟨c, hc⟩ := exists_forall_pow_eq hp.ne_zero s
  obtain ⟨ζ, hζp, hζ⟩ := hB p hp hBp fun w => c (.ofAdd (w.1.1 (a w) - a w))
  refine ⟨c * cocharacterPoint f ζ, fun x => ?_, fun w hw h => ?_⟩
  · refine (mul_pow _ _ _).trans ((congrArg₂ (· * ·) (hc x) ?_).trans (mul_one _))
    change (ζ ^ f x.toAdd) ^ p = 1
    rw [← zpow_natCast, zpow_comm, zpow_natCast, hζp, one_zpow]
  · by_contra hw1
    refine hζ ⟨⟨w, hw⟩, fun h => hw1 (congrArg Subtype.val h)⟩ ?_
    have h1 := h (a ⟨⟨w, hw⟩, fun h => hw1 (congrArg Subtype.val h)⟩)
    rw [← div_eq_one, ← map_div, ← ofAdd_sub] at h1
    exact h1

end Points

/-- **The auxiliary order**: a root of unity of large prime order `p` with data of a braiding of the
same form, such that above every point of the torus there are a regular point and a point with the
same stabiliser in the Weyl group. -/
theorem exists_auxiliary_order {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}
    (h : SatisfiesRootOfUnityAssumption G q) (hD : IsFactorisableBraiding D) (B : ℕ) :
    ∃ (q' : ℂˣ) (D' : RibbonDatum G ℂ q'), (orderOf q').Prime ∧ B < orderOf q' ∧
      SatisfiesRootOfUnityAssumption G q' ∧ D'.form = D.form ∧ D'.denom = D.denom ∧
      IsFactorisableBraiding D' ∧ ∀ s : Multiplicative Λ →* ℂˣ,
        (∃ c : Multiplicative Λ →* ℂˣ, (∀ x, c x ^ orderOf q' = s x) ∧
          ∀ w ∈ Subgroup.closure (Set.range (rootDatum G).reflection),
            (∀ x, c (.ofAdd (w x)) = c (.ofAdd x)) → w = 1) ∧
        ∃ c : Multiplicative Λ →* ℂˣ, (∀ x, c x ^ orderOf q' = s x) ∧
          ∀ w ∈ Subgroup.closure (Set.range (rootDatum G).reflection),
            (∀ x, s (.ofAdd (w x)) = s (.ofAdd x)) → ∀ x, c (.ofAdd (w x)) = c (.ofAdd x) := by
  have : Finite G.cartan.roots := G.isFiniteType.finite_roots
  have := finite_closure_reflection (P := rootDatum G)
  obtain ⟨B', hB'⟩ := exists_trivial_stabiliser
    (W := Subgroup.closure (Set.range (rootDatum G).reflection))
  obtain ⟨q', D', hp, hB, h', hf, hd, hD'⟩ := exists_prime_order h hD
    (B + B' + Nat.card (Subgroup.closure (Set.range (rootDatum G).reflection)))
  refine ⟨q', D', hp, by omega, h', hf, hd, hD', fun s => ⟨hB' _ hp (by omega) s,
    exists_equal_stabiliser hp.ne_zero
      (Nat.Coprime.symm (hp.coprime_iff_not_dvd.2 fun hd => ?_)) s⟩⟩
  have := Nat.le_of_dvd Nat.card_pos hd
  omega

end StatementNotions.GenusOne
