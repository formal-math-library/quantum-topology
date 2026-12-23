/-
The quantum trace of a torus braid through an Adams operation.
-/
import Canon.Lemmas.QuantumInvariant.ClassicalLimitEval
import Canon.Lemmas.QuantumInvariant.TorusKnot.Decomposition
import Canon.Lemmas.QuantumInvariant.TorusKnot.FiniteOrderTrace
import Canon.Lemmas.QuantumInvariant.TorusKnot.FullTwist
import Canon.Lemmas.QuantumInvariant.TorusKnot.WeightTrace

/-!
# The quantum trace of a torus braid

Let `V` be the irreducible module of dominant highest weight `l` of the quantum group of a Cartan
datum of finite type over `ℚ(X)` at the parameter `s = X ^ m`, and `m`, `n` coprime.  The braid
`(σ₁ ⋯ σ_(m-1)) ^ n` acts on the `m`-th tensor power of `V`, and its quantum trace is
`∑ μ, c μ X ^ (n (cas μ - m cas l)) dim_q V_μ`, where the integers `c` are the coefficients of
the Adams operation `e^ν ↦ e^(m ν)` of the character of `V` in the Weyl characters
(`QuantumInvariant.exists_adams_trace_torusBraid`).

On the singular vectors of weight `μ` the `m`-th power of the operator of `σ₁ ⋯ σ_(m-1)` is a
scalar, so the trace of its `n`-th power is a power of `X` times an integer.  At `X = 1` the
braidings are flips and the trace on each weight space is a weight multiplicity of `V`; the
integers are therefore the coefficients of the Adams operation.
-/

namespace QuantumInvariant

open IsLinkValue QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- The variable of `ℚ(X)` as a unit. -/
private noncomputable abbrev Xu : (RatFunc ℚ)ˣ :=
  Units.mk0 RatFunc.X RatFunc.X_ne_zero

/-- The restriction to a stable subspace of an integer power of an automorphism. -/
theorem restrict_zpow_of_stable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : (Module.End K V)ˣ) {S : Submodule K V}
    (hT : ∀ k : ℤ, ∀ x ∈ S, ((T ^ k : (Module.End K V)ˣ) : Module.End K V) x ∈ S) :
    ∃ g : (Module.End K S)ˣ, ∀ (k : ℤ) (x : S),
      ((((g ^ k : (Module.End K S)ˣ) : Module.End K S) x : S) : V) =
        ((T ^ k : (Module.End K V)ˣ) : Module.End K V) x := by
  let φ : Multiplicative ℤ →* Module.End K S :=
    { toFun := fun k =>
        (((T ^ k.toAdd : (Module.End K V)ˣ) : Module.End K V)).restrict (hT k.toAdd)
      map_one' := LinearMap.ext fun x => Subtype.ext (by simp)
      map_mul' := fun a b => LinearMap.ext fun x => Subtype.ext (by simp [zpow_add]) }
  refine ⟨φ.toHomUnits (Multiplicative.ofAdd 1), fun k x => ?_⟩
  rw [← map_zpow, MonoidHom.coe_toHomUnits, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  rfl

section WeightMultiplicity

variable {K : Type*} [Field K] {s : Kˣ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K}

/-- The trace of a weight projection is the dimension of the weight space. -/
theorem trace_weightProj (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (μ : I → ℤ) :
    (weightProj C s ρ μ).trace = (Module.finrank K (weightVectors C s ρ μ) : K) := by
  have h : ∀ x ∈ weightVectors C s ρ μ,
      Matrix.toLin' (1 : Matrix ι ι K) x ∈ weightVectors C s ρ μ := fun x hx => by
    rwa [Matrix.toLin'_one]
  rw [← mul_one (weightProj C s ρ μ), trace_weightProj_mul_eq_traceOn hq hW h, traceOn, dif_pos h,
    ← LinearMap.trace_id K (weightVectors C s ρ μ)]
  congr 1
  exact LinearMap.ext fun x => Subtype.ext (by simp [LinearMap.restrict_apply])

end WeightMultiplicity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {m : ℕ}
  {ρ : Uq (RatFunc ℚ) ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ m) ^ C.index)
    (RootDatum.rootLattice C) →ₐ[RatFunc ℚ] Matrix ι ι (RatFunc ℚ)}

/-- **The quantum trace of a torus braid.**  For coprime `m ≥ 1` and `n`, with `s = X ^ m`, the
trace of `K_{-2ρ} ^ ⊗m` followed by the operator of a word of the torus braid is
`∑ μ, c μ X ^ (n (cas μ - m cas l)) dim_q V_μ`, with `c` the integers of the expansion of the
image of the character of `V_l` under `e^ν ↦ e^(m ν)` in Weyl characters. -/
theorem exists_adams_trace_torusBraid (hC : C.IsFiniteType) {l : I → ℤ} (hl : C.IsDominant l)
    (hρ : IsHighestWeightSum C (Xu ^ m) ρ fun _ => l) {w₀ : List I} (hw₀ : C.IsLongestWord w₀)
    (hm : 0 < m) {n : ℤ} (hmn : Int.gcd m n = 1) (w : List (Fin (m - 1) × Bool))
    (hw : Braid.BraidGroup.mk m (FreeGroup.mk w) = Braid.torusBraid m n) :
    ∃ c : (I → ℤ) →₀ ℤ, (∀ μ ∈ c.support, C.IsDominant μ) ∧
      AddMonoidAlgebra.mapDomain (fun ν : I → ℤ => m • ν) (C.weylCharacter l) =
        (c.sum fun μ a => a • C.weylCharacter μ) ∧
      (powOp (ρ (Uq.K (RatFunc ℚ) ((Xu ^ m) ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) *
          wordOp (braiding C (Xu ^ m) ρ ρ w₀) w :
        Matrix (Fin m → ι) (Fin m → ι) (RatFunc ℚ)).trace =
      c.sum fun μ a => (a : RatFunc ℚ) *
        ((Xu ^ (n * (IsKnotValue.scaledCasimir C μ -
          (m : ℤ) * IsKnotValue.scaledCasimir C l)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
        weylQuantumDim C (Xu ^ m) μ := by
  classical
  have hs : ¬ IsOfFinOrder (Xu ^ m) := by
    intro h
    obtain ⟨k, hk, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    have h2 := ratFuncX_zpow_eq_one (F := ℚ) ((m * k : ℕ) : ℤ) (by rw [zpow_natCast, pow_mul, h1])
    rw [Int.natCast_eq_zero, mul_eq_zero] at h2
    omega
  have h2 : (2 : RatFunc ℚ) ≠ 0 := two_ne_zero
  have hq := pow_index_pow_ne_one C (Xu ^ m) hC hs
  have hW : ⨆ μ, weightVectors C (Xu ^ m) ρ μ = ⊤ := hρ.iSup_weightVectors_eq_top hq
  have hW' := iSup_weightVectors_tensorPowRep hW m
  set cb := braiding C (Xu ^ m) ρ ρ w₀ with hcb
  have hbr := isBraiding_braiding C (Xu ^ m) hq ρ (fun _ => l) hρ w₀ hw₀
  have hcu := isUnit_det_braiding C (Xu ^ m) ρ hq (fun _ => l) hρ w₀ hw₀
  have hybe := IsBraiding.yangBaxter C (Xu ^ m) ρ hq _ hρ hbr
  -- the operator of one twist and its powers
  set T : (Matrix (Fin m → ι) (Fin m → ι) (RatFunc ℚ))ˣ :=
    (braidUnit cb hcu hybe m (Braid.torusBraid m 1))⁻¹ with hT
  have hword : ∀ (k : ℤ) (v : List (Fin (m - 1) × Bool)),
      Braid.BraidGroup.mk m (FreeGroup.mk v) = Braid.torusBraid m k →
        wordOp cb v = ((T ^ k : (Matrix (Fin m → ι) (Fin m → ι) (RatFunc ℚ))ˣ) :
          Matrix (Fin m → ι) (Fin m → ι) (RatFunc ℚ)) := fun k v hv => by
    rw [← val_inv_braidUnit_mk cb hcu hybe v, hv, hT, inv_zpow, ← map_zpow, ← map_inv]
    simp [Braid.torusBraid]
  have hcomm : ∀ (k : ℤ) u, Commute ((T ^ k : (Matrix (Fin m → ι) (Fin m → ι) (RatFunc ℚ))ˣ) :
      Matrix (Fin m → ι) (Fin m → ι) (RatFunc ℚ)) (tensorPowRep C (Xu ^ m) ρ m u) := fun k u => by
    obtain ⟨y, hy⟩ := Braid.BraidGroup.mk_surjective m (Braid.torusBraid m k)
    obtain ⟨v, rfl⟩ := Quot.exists_rep y
    rw [← hword k v hy]
    exact (isIntertwiner_wordOp hbr.1 hbr.2.1 hbr.2.2.1 v).commute_tensorPowRep u
  -- the traces on the singular vectors
  have hsing : ∀ μ, ∃ r : ℤ,
      singularTrace C (Xu ^ m) (tensorPowRep C (Xu ^ m) ρ m) μ
          ((T ^ n : (Matrix (Fin m → ι) (Fin m → ι) (RatFunc ℚ))ˣ) :
            Matrix (Fin m → ι) (Fin m → ι) (RatFunc ℚ)) =
        ((Xu ^ (n * (IsKnotValue.scaledCasimir C μ -
          (m : ℤ) * IsKnotValue.scaledCasimir C l)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) * r := by
    intro μ
    have hval : ∀ k : ℤ, (((Units.map Matrix.toLinAlgEquiv'.toAlgHom.toMonoidHom T) ^ k :
        (Module.End (RatFunc ℚ) ((Fin m → ι) → RatFunc ℚ))ˣ) :
          Module.End (RatFunc ℚ) ((Fin m → ι) → RatFunc ℚ)) =
        Matrix.toLin' ((T ^ k : (Matrix (Fin m → ι) (Fin m → ι) (RatFunc ℚ))ˣ) :
          Matrix (Fin m → ι) (Fin m → ι) (RatFunc ℚ)) := fun k => by
      rw [← map_zpow]
      rfl
    obtain ⟨g, hg⟩ := restrict_zpow_of_stable
      (S := singularVectors C (Xu ^ m) (tensorPowRep C (Xu ^ m) ρ m) μ)
      (Units.map Matrix.toLinAlgEquiv'.toAlgHom.toMonoidHom T) fun k x hx => by
        rw [hval, Matrix.toLin'_apply]
        exact mulVec_mem_singularVectors (hcomm k) hx
    have hgm : g.val ^ m =
        (((Xu ^ (IsKnotValue.scaledCasimir C μ - (m : ℤ) * IsKnotValue.scaledCasimir C l)) ^ m :
          (RatFunc ℚ)ˣ) : RatFunc ℚ) • 1 := by
      have e : ∀ k : ℤ, (Xu ^ k) ^ m = (Xu ^ m) ^ k := fun k => by
        rw [← zpow_natCast, ← zpow_natCast, zpow_comm]
      refine LinearMap.ext fun x => Subtype.ext ?_
      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast g, hg, hval, Matrix.toLin'_apply]
      obtain ⟨y, hy⟩ := Braid.BraidGroup.mk_surjective m (Braid.torusBraid m m)
      obtain ⟨v, rfl⟩ := Quot.exists_rep y
      obtain ⟨hx1, hx2⟩ := mem_singularVectors.1 x.2
      rw [← hword m v hy, wordOp_torusBraid_self_mulVec hq hρ hw₀ hm v hy hx1 hx2, e]
      rfl
    obtain ⟨r, hr⟩ := RatFunc.exists_intCast_trace_zpow_of_pow_eq_smul g hm
      (Xu ^ (IsKnotValue.scaledCasimir C μ - (m : ℤ) * IsKnotValue.scaledCasimir C l)) hgm n
    refine ⟨r, ?_⟩
    rw [singularTrace_eq_trace_restrict fun x hx => by
        rw [Matrix.toLin'_apply]
        exact mulVec_mem_singularVectors (hcomm n) hx,
      mul_comm n, zpow_mul, ← hr]
    congr 1
    refine LinearMap.ext fun x => Subtype.ext ?_
    rw [hg, hval]
    rfl
  choose r hr using hsing
  obtain ⟨S, hSdom, hSbot, hStr⟩ := exists_trace_weightProj_mul h2 hC hq hW'
  set c : (I → ℤ) →₀ ℤ := ∑ μ ∈ S, Finsupp.single μ (r μ) with hc
  have hcsum : ∀ {M : Type} [AddCommGroup M] (h : (I → ℤ) → ℤ → M), (∀ μ, h μ 0 = 0) →
      (∀ μ a b, h μ (a + b) = h μ a + h μ b) → c.sum h = ∑ μ ∈ S, h μ (r μ) := by
    intro M _ h h0 hadd
    rw [hc, ← Finsupp.sum_finsetSum_index h0 hadd]
    exact Finset.sum_congr rfl fun μ _ => Finsupp.sum_single_index (h0 μ)
  refine ⟨c, fun μ hμ => ?_, ?_, ?_⟩
  · obtain ⟨μ', hμ', h⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hμ)
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h)]
    exact hSdom μ' hμ'
  · -- the classical limit
    apply AddMonoidAlgebra.coeff_injective
    refine Finsupp.ext fun ν => ?_
    set W := (finite_setOf_weightProj_ne_zero (ρ := ρ) hq hW).toFinset with hWdef
    have hWmem : ∀ μ, weightProj C (Xu ^ m) ρ μ ≠ 0 → μ ∈ W := fun μ hμ => by
      rw [hWdef, Set.Finite.mem_toFinset]
      exact hμ
    have hπ : (RatFunc.X : RatFunc ℚ) - 1 ∈ laurentRing ℚ :=
      Subring.sub_mem _ (by simpa using zpow_mem_laurentRing 1) (Subring.one_mem _)
    have hsA : ∀ e : ℤ, ∃ a : ↥(laurentRing ℚ), (((Xu ^ m) ^ e : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
        1 + algebraMap ↥(laurentRing ℚ) (RatFunc ℚ) (⟨RatFunc.X - 1, hπ⟩ * a) := fun e => by
      obtain ⟨a, ha⟩ := exists_zpow_eq_one_add_mul (F := ℚ) ((m : ℤ) * e)
      refine ⟨a, ?_⟩
      rw [← zpow_natCast, ← zpow_mul, Units.val_zpow_eq_zpow_val]
      exact ha
    have hcyc : ∀ a b, (Braid.strandPerm w).SameCycle a b := fun a b => by
      rw [Braid.strandPerm_eq_toPerm_inv, hw, Equiv.Perm.sameCycle_inv,
        Braid.sameCycle_toPerm_torusBraid_iff, hmn]
      exact Nat.modEq_one
    let i₀ : Fin m := ⟨0, hm⟩
    choose a ha using fun μ : Fin m → I → ℤ =>
      exists_trace_permTensor_weightProj_mul_wordOp_eq (A := ↥(laurentRing ℚ))
        Subtype.val_injective hq (π := ⟨RatFunc.X - 1, hπ⟩) hsA hρ hw₀ w hcyc μ i₀
    have hmult : ∀ κ, (weightProj C (Xu ^ m) ρ κ).trace =
        ((C.weylCharacter l).coeff κ : RatFunc ℚ) := fun κ => by
      rw [trace_weightProj hq hW, ← finrank_weightVectors_eq_coeff_weylCharacter hC hq hl hρ κ,
        Int.cast_natCast]
    have key : ∑ μ ∈ S, ((Xu ^ (n * (IsKnotValue.scaledCasimir C μ -
        (m : ℤ) * IsKnotValue.scaledCasimir C l)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) * (r μ : RatFunc ℚ) *
          ((C.weylCharacter μ).coeff ν : RatFunc ℚ) =
        (((∑ μ ∈ (Fintype.piFinset fun _ : Fin m => W).filter (fun μ => ∑ j, μ j = ν),
          if ∀ j, μ j = μ i₀ then (C.weylCharacter l).coeff (μ i₀) else 0) : ℤ) : RatFunc ℚ) +
        ((⟨RatFunc.X - 1, hπ⟩ * ∑ μ ∈ (Fintype.piFinset fun _ : Fin m => W).filter
          (fun μ => ∑ j, μ j = ν), a μ : ↥(laurentRing ℚ)) : RatFunc ℚ) := by
      simp only [← hr]
      rw [← hStr _ (hcomm n) ν, weightProj_tensorPowRep hq hW hWmem, Finset.sum_mul,
        Matrix.trace_sum, ← hword n w hw, Finset.mul_sum, AddSubmonoidClass.coe_finsetSum,
        Int.cast_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [ha μ, hmult]
      split_ifs <;> simp <;> rfl
    -- evaluate at `X = 1`
    set L : ↥(laurentRing ℚ) := ∑ μ ∈ S, ⟨_, zpow_mem_laurentRing (n *
      (IsKnotValue.scaledCasimir C μ - (m : ℤ) * IsKnotValue.scaledCasimir C l))⟩ *
        (r μ : ↥(laurentRing ℚ)) * ((C.weylCharacter μ).coeff ν : ↥(laurentRing ℚ)) with hL
    set z := ∑ μ ∈ (Fintype.piFinset fun _ : Fin m => W).filter (fun μ => ∑ j, μ j = ν),
      (if ∀ j, μ j = μ i₀ then (C.weylCharacter l).coeff (μ i₀) else 0) with hz
    have hLeq : L = (z : ↥(laurentRing ℚ)) + ⟨RatFunc.X - 1, hπ⟩ *
        ∑ μ ∈ (Fintype.piFinset fun _ : Fin m => W).filter (fun μ => ∑ j, μ j = ν), a μ := by
      refine Subtype.ext ?_
      rw [Subring.coe_add, SubringClass.coe_intCast, ← key, hL, AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      simp [Units.val_zpow_eq_zpow_val]
    have h1 := congrArg (laurentEval (1 : ℚ) one_ne_zero) hLeq
    have hπ0 : laurentEval (1 : ℚ) one_ne_zero ⟨RatFunc.X - 1, hπ⟩ = 0 := by
      rw [laurentEval_apply]
      change RatFunc.eval (RingHom.id ℚ) 1 (RatFunc.X - 1) = 0
      rw [show (RatFunc.X : RatFunc ℚ) - 1 =
          algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X - 1) by
        rw [map_sub, map_one, RatFunc.algebraMap_X], RatFunc.eval_algebraMap]
      simp
    have hpow : ∀ e : ℤ,
        laurentEval (1 : ℚ) one_ne_zero ⟨_, zpow_mem_laurentRing (F := ℚ) e⟩ = 1 := fun e => by
      obtain ⟨b, hb⟩ := exists_zpow_eq_one_add_mul (F := ℚ) e
      have hb' : (⟨_, zpow_mem_laurentRing (F := ℚ) e⟩ : ↥(laurentRing ℚ)) =
          1 + ⟨RatFunc.X - 1, hπ⟩ * b := Subtype.ext hb
      rw [hb', map_add, map_one, map_mul, hπ0, zero_mul, add_zero]
    rw [map_add, map_mul, hπ0, zero_mul, add_zero, map_intCast, hL, map_sum] at h1
    simp only [map_mul, hpow, one_mul, map_intCast] at h1
    have h3 : ∑ μ ∈ S, r μ * (C.weylCharacter μ).coeff ν = z := by exact_mod_cast h1
    have hRHS : (c.sum fun μ a => a • C.weylCharacter μ).coeff ν =
        ∑ μ ∈ S, r μ * (C.weylCharacter μ).coeff ν := by
      rw [hc, ← Finsupp.sum_finsetSum_index (h := fun μ a => a • C.weylCharacter μ)
        (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _,
        AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finsupp.sum_single_index (zero_smul ℤ (C.weylCharacter μ)), AddMonoidAlgebra.coeff_smul,
        Finsupp.smul_apply, smul_eq_mul]
    have hsupp : (C.weylCharacter l).coeff.support ⊆ W := fun κ hκ => hWmem κ fun h0 => by
      have hne : ((C.weylCharacter l).coeff κ : RatFunc ℚ) ≠ 0 :=
        Int.cast_ne_zero.2 (Finsupp.mem_support_iff.1 hκ)
      rw [← hmult κ, h0, Matrix.trace_zero] at hne
      exact hne rfl
    rw [hRHS, h3, hz, AddMonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain,
      Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ => Finsupp.single_zero _),
      Finsupp.finsetSum_apply, ← Finset.sum_filter]
    refine (Finset.sum_congr rfl fun κ _ => Finsupp.single_apply).trans ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_bij' (fun κ _ _ => κ) (fun μ _ => μ i₀) ?_ ?_ ?_ ?_ ?_
    · intro κ hκ
      obtain ⟨hκW, hκν⟩ := Finset.mem_filter.1 hκ
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun _ => hκW, ?_⟩,
        fun _ => rfl⟩
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hκν]
    · intro μ hμ
      obtain ⟨hμ', hconst⟩ := Finset.mem_filter.1 hμ
      obtain ⟨hμW, hμν⟩ := Finset.mem_filter.1 hμ'
      refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.1 hμW i₀, ?_⟩
      rw [← hμν, Finset.sum_congr rfl fun j _ => hconst j, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin]
    · exact fun κ _ => rfl
    · exact fun μ hμ => funext fun j => ((Finset.mem_filter.1 hμ).2 j).symm
    · exact fun κ _ => rfl
  · -- the quantum trace
    rw [hword n w hw, ← tensorPowRep_K,
      trace_K_neg_twoRho_mul_eq_finsum h2 hC hs hW' (hcomm n),
      finsum_eq_sum_of_support_subset _ (s := S) fun μ hμ => ?_,
      hcsum _ (fun μ => by simp) (fun μ a b => by push_cast; ring)]
    · refine Finset.sum_congr rfl fun μ _ => ?_
      rw [hr]
      ring
    · by_contra hμS
      exact hμ (by simp only; rw [singularTrace, hSbot μ hμS, traceOn_bot, zero_mul])

end QuantumInvariant
