/-
Elements of top degree in the finite-dimensional small quantum group.
-/
import Canon.Lemmas.QuantumGroup.ReductiveTwoRho
import Canon.Lemmas.QuantumGroup.SmallFrobenius.SteinbergSmall
import Canon.Lemmas.StatementNotions.SmallHopf.Irreducible
import Canon.Lemmas.StatementNotions.SmallHopf.RootWeight
import Canon.Lemmas.StatementNotions.SmallHopf.TopDegree
import Canon.Lemmas.Tilting.Modular.WordWeight

/-!
# Elements of top degree

The irreducible object of highest weight `(ℓ - 1) ρ`, where `ℓ` is the order of `q`, is generated
by its highest vector under the `F_i` alone, and its lowest weight is `-(ℓ - 1) ρ`.  So there are a
product `F'` of the `F_i` and a multiple `E'` of a product of the `E_i`, both of degree
`(ℓ - 1) 2ρ`, with `E' F' v = v` for the highest vector `v`.

## Main results

* `StatementNotions.SmallHopf.weightSpace_neg_ne_bot`: with a multiple of `2ρ` its opposite is a
  weight.
* `StatementNotions.SmallHopf.exists_top`: the object and the elements.
-/

open QuantumGroup ChainFactorization

noncomputable section

namespace StatementNotions.SmallHopf

section RootLattice

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]
  {ζ : kˣ} {V : Type*} [AddCommGroup V] [Module k V]
  {σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V} {y : I → ℤ} {v : V}

omit [Fintype I] in
/-- The number of occurrences of the letters in a longer word. -/
theorem count_cons_eq_add_single (j : I) (l : List I) :
    (fun i ↦ ((j :: l).count i : ℤ)) = (fun i ↦ (l.count i : ℤ)) + Pi.single j 1 := by
  funext i
  rcases eq_or_ne j i with rfl | h
  · simp
  · rw [List.count_cons_of_ne h, Pi.add_apply, Pi.single_eq_of_ne h.symm, add_zero]

/-- A product of the `E_i` raises the weight by the sum of the roots. -/
theorem prod_E_apply_mem_weightSpace (hv : v ∈ RestrictedUq.weightSpace σ y) (l : List I) :
    (l.map fun i ↦ σ (RestrictedUq.E _ k ζ i 1)).prod v ∈
      RestrictedUq.weightSpace σ (y + C.toWeight fun i ↦ l.count i) := by
  induction l with
  | nil =>
    have h : (fun i ↦ (([] : List I).count i : ℤ)) = 0 := rfl
    rwa [h, CartanDatum.toWeight_zero, add_zero]
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, count_cons_eq_add_single,
      CartanDatum.toWeight_add, CartanDatum.toWeight_single, ← add_assoc]
    convert RestrictedUq.E_apply_mem_weightSpace_add ih j 1 using 2
    funext i
    simp [CartanDatum.simpleRoot]

/-- A product of the `F_i` lowers the weight by the sum of the roots. -/
theorem prod_F_apply_mem_weightSpace (hv : v ∈ RestrictedUq.weightSpace σ y) (l : List I) :
    (l.map fun i ↦ σ (RestrictedUq.F _ k ζ i 1)).prod v ∈
      RestrictedUq.weightSpace σ (y - C.toWeight fun i ↦ l.count i) := by
  induction l with
  | nil =>
    have h : (fun i ↦ (([] : List I).count i : ℤ)) = 0 := rfl
    rwa [h, CartanDatum.toWeight_zero, sub_zero]
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, count_cons_eq_add_single,
      CartanDatum.toWeight_add, CartanDatum.toWeight_single, ← sub_sub]
    convert RestrictedUq.F_apply_mem_weightSpace_sub ih j 1 using 2
    funext i
    simp [CartanDatum.simpleRoot]

/-- Products of the `E_i` raise a weight vector to one that all `E_i` kill. -/
theorem exists_prod_E_apply_ne_zero [Module.Finite k V] (hC : C.IsFiniteType)
    (hv : v ∈ RestrictedUq.weightSpace σ y) (hv0 : v ≠ 0) :
    ∃ l : List I, (l.map fun i ↦ σ (RestrictedUq.E _ k ζ i 1)).prod v ≠ 0 ∧
      ∀ i, σ (RestrictedUq.E _ k ζ i 1)
        ((l.map fun i ↦ σ (RestrictedUq.E _ k ζ i 1)).prod v) = 0 := by
  by_contra! h
  have h1 (n : ℕ) : ∃ l : List I, l.length = n ∧
      (l.map fun i ↦ σ (RestrictedUq.E _ k ζ i 1)).prod v ≠ 0 := by
    induction n with
    | zero => exact ⟨[], rfl, hv0⟩
    | succ n ih =>
      obtain ⟨l, hl, h0⟩ := ih
      obtain ⟨i, hi⟩ := h l h0
      exact ⟨i :: l, by rw [List.length_cons, hl], hi⟩
  choose f hf h0 using h1
  refine Set.infinite_of_injective_forall_mem (f := fun n ↦ y + C.toWeight fun i ↦ (f n).count i)
    (fun m n hmn ↦ ?_) (fun n ↦ (Submodule.ne_bot_iff _).2
      ⟨_, prod_E_apply_mem_weightSpace hv (f n), h0 n⟩)
    (RestrictedUq.finite_setOf_weightSpace_ne_bot σ)
  rw [← hf m, ← hf n]
  exact (List.perm_iff_count.2 fun i ↦ by
    exact_mod_cast congrFun (hC.toWeight_injective (add_left_cancel hmn)) i).length_eq

omit [Fintype I] [DecidableEq I] in
/-- A nonzero vector has at most one weight. -/
theorem eq_of_mem_weightSpace {z : I → ℤ} (hv0 : v ≠ 0) (hy : v ∈ RestrictedUq.weightSpace σ y)
    (hz : v ∈ RestrictedUq.weightSpace σ z) : y = z := by
  by_contra h
  exact hv0 (Submodule.disjoint_def.1
    ((RestrictedUq.iSupIndep_weightSpace σ).pairwiseDisjoint h) v hy hz)

end RootLattice

/-- With a multiple of the sum of the positive roots its opposite is a weight. -/
theorem weightSpace_neg_ne_bot {I : Type*} [Fintype I] {C : CartanDatum I} (hC : C.IsFiniteType)
    {q : ℂˣ} {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    {σ : RestrictedUq (RootDatum.rootLattice C) ℂ q →ₐ[ℂ] Module.End ℂ V}
    (hσ : RestrictedUq.IsTypeOne σ) (m : ℤ)
    (h : RestrictedUq.weightSpace σ (m • C.toWeight C.twoRho) ≠ ⊥) :
    RestrictedUq.weightSpace σ (-(m • C.toWeight C.twoRho)) ≠ ⊥ := by
  classical
  obtain ⟨s, rfl⟩ : ∃ s : ℂˣ, s ^ C.index = q := by
    have hn : 0 < C.index := hC.det_cartan_pos
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (q : ℂ) (n := C.index.toNat) (by omega)
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega)] at hz
      exact q.ne_zero hz.symm
    refine ⟨Units.mk0 z hz0, Units.ext ?_⟩
    rw [← Int.toNat_of_nonneg hn.le, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_mk0, hz]
  obtain ⟨w, hw⟩ := hC.exists_isLongestWord
  have h1 := RestrictedUq.weightSpace_weightWord_ne_bot hC hσ w h
  have h2 := C.toWeight_wordProd w (m • C.twoRho)
  rw [map_zsmul, CartanDatum.IsLongestWord.wordProd_twoRho C hw] at h2
  have h3 : C.toWeight (m • -C.twoRho : I →₀ ℤ) = -(m • C.toWeight C.twoRho) := by
    rw [Finsupp.coe_smul, C.toWeight_smul, Finsupp.coe_neg, C.toWeight_neg, smul_neg]
  have h4 : C.toWeight (m • C.twoRho : I →₀ ℤ) = m • C.toWeight C.twoRho := by
    rw [Finsupp.coe_smul, C.toWeight_smul]
  rwa [← h3, h2, h4]

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- The relation between `K_μ` and a product of the `E_i`. -/
theorem K_mul_prod_E (μ : Λ →+ ℤ) (l : List I) : K G q μ * (l.map (E G q)).prod =
    ((q ^ μ (l.map G.root).sum : ℂˣ) : ℂ) • ((l.map (E G q)).prod * K G q μ) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, ← mul_assoc, K_mul_E, smul_mul_assoc, mul_assoc, ih,
      mul_smul_comm, smul_smul, mul_assoc, List.map_cons, List.sum_cons, map_add, zpow_add,
      Units.val_mul]

/-- The relation between `K_μ` and a product of the `F_i`. -/
theorem prod_F_mul_K (μ : Λ →+ ℤ) (l : List I) : (l.map (F G q)).prod * K G q μ =
    ((q ^ μ (l.map G.root).sum : ℂˣ) : ℂ) • (K G q μ * (l.map (F G q)).prod) := by
  have h (i : I) : F G q i * K G q μ =
      ((q ^ μ (G.root i) : ℂˣ) : ℂ) • (K G q μ * F G q i) := by
    rw [K_mul_F, smul_smul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one,
      one_smul]
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, mul_assoc, ih, mul_smul_comm, ← mul_assoc, h, smul_mul_assoc,
      smul_smul, mul_assoc, List.map_cons, List.sum_cons, map_add, zpow_add, Units.val_mul,
      mul_comm]

variable [hq : Fact (G.IsFrobeniusOrder q)]

/-- **The Steinberg object**: it is generated by a vector `v`, and there are elements `E'` and `F'`
of top degree with `E' F' v = v`. -/
theorem exists_top : ∃ (L : FreeLusztigRep G ℂ q) (x : Λ) (v : L.obj.V) (E' F' : SmallHopf G q),
    v ≠ 0 ∧ v ∈ L.obj.weight x ∧ (∀ w, ∃ h, rep L h v = w) ∧ rep L (E' * F') v = v ∧
      (∀ i, E G q i * E' = 0) ∧ (∀ i, F' * F G q i = 0) ∧
      ∀ μ, ∃ c : ℂˣ, K G q μ * E' = (c : ℂ) • (E' * K G q μ) ∧
        F' * K G q μ = (c : ℂ) • (K G q μ * F') := by
  classical
  have hq := hq.1
  have hC := G.isFiniteType
  obtain ⟨m, hm⟩ := hq.odd
  set β := G.cartan.twoRho with hβ
  let x : Λ := (m : ℤ) • ∑ i, β i • G.root i
  have hx (i : I) : G.coroot i x = 2 * m := by
    rw [map_zsmul, G.coroot_sum_twoRho_smul_root, smul_eq_mul, mul_comm]
  have hx' : (fun i ↦ G.coroot i x) = (m : ℤ) • G.cartan.toWeight β := by
    funext i
    rw [hx, Pi.smul_apply, hC.toWeight_twoRho_apply, smul_eq_mul, mul_comm]
  obtain ⟨L, v, hv0, hv, hE, hirr⟩ := exists_irreducible (G := G) q (x := x) fun i ↦ by
    rw [hx]
    positivity
  have : Module.Finite ℂ L.obj.V := L.property.1
  set σ := L.obj.ρ.comp (RestrictedUq.ofRootLattice G.latticeDatum ℂ q) with hσ
  have hv' := weight_le_weightSpace L.obj x hv
  have htype : RestrictedUq.IsTypeOne σ := eq_top_iff.2 (L.obj.iSup_weight.ge.trans
    (iSup_le fun y ↦ (weight_le_weightSpace L.obj y).trans
      (le_iSup (RestrictedUq.weightSpace σ) _)))
  have hE' (i : I) (r : ℕ) (hr : r ≠ 0) : σ (RestrictedUq.E _ ℂ q i r) v = 0 := by
    rw [hσ, AlgHom.comp_apply, RestrictedUq.ofRootLattice_E, hE i r hr]
  have htop := RestrictedUq.eq_top_of_F_one_mem_of_restricted hC hirr hv' hv0 hE' hq.odd
    hq.isPrimitiveRoot_pow_d (fun i j h ↦ hq.serreExp_le h) (fun i ↦ by rw [hx]; omega)
  have hspan (w : L.obj.V) := RestrictedUq.mem_span_of_E_one_apply_eq_zero hC hirr hv' hv0 hE'
    hq.one_lt hq.odd hq.isPrimitiveRoot_pow_d (fun i j h ↦ hq.serreExp_le h)
    (fun i ↦ by rw [hx]; omega) (w := w)
  have hrE (l : List I) : rep L (l.map (E G q)).prod =
      (l.map fun i ↦ σ (RestrictedUq.E _ ℂ q i 1)).prod := by
    rw [map_list_prod, List.map_map]
    exact congrArg (fun f ↦ (l.map f).prod) (funext fun i ↦
      congrArg L.obj.ρ (RestrictedUq.ofRootLattice_E G.latticeDatum ℂ q i 1).symm)
  have hrF (l : List I) : rep L (l.map (F G q)).prod =
      (l.map fun i ↦ σ (RestrictedUq.F _ ℂ q i 1)).prod := by
    rw [map_list_prod, List.map_map]
    exact congrArg (fun f ↦ (l.map f).prod) (funext fun i ↦
      congrArg L.obj.ρ (RestrictedUq.ofRootLattice_F G.latticeDatum ℂ q i 1).symm)
  set T := Submodule.span ℂ (Set.range fun l : List I ↦ rep L (l.map (F G q)).prod v)
  have hT : T = ⊤ := by
    refine htop _ (Submodule.subset_span ⟨[], by simp⟩) fun i ↦ (Submodule.span_le
      (p := T.comap (σ (RestrictedUq.F _ ℂ q i 1)))).2 ?_
    rintro _ ⟨l, rfl⟩
    refine Submodule.subset_span ⟨i :: l, ?_⟩
    change rep L ((i :: l).map (F G q)).prod v = σ _ (rep L (l.map (F G q)).prod v)
    rw [hrF, hrF, List.map_cons, List.prod_cons, Module.End.mul_apply]
  have hgen (w : L.obj.V) : ∃ h, rep L h v = w := by
    have h : T ≤ LinearMap.range ((rep L).toLinearMap.flip v) := by
      rw [Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      exact ⟨_, rfl⟩
    exact h (hT ▸ Submodule.mem_top)
  rw [hx'] at hv'
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 (weightSpace_neg_ne_bot hC htype m
    ((Submodule.ne_bot_iff _).2 ⟨v, hv', hv0⟩))
  obtain ⟨l, hl0, hl⟩ := exists_prod_E_apply_ne_zero hC hu hu0
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hspan _ hl)
  have hy := eq_of_mem_weightSpace hl0 (prod_E_apply_mem_weightSpace hu l)
    (hc ▸ Submodule.smul_mem _ c hv')
  have hcount : (fun i ↦ (l.count i : ℤ)) = (2 * m : ℤ) • β := hC.toWeight_injective (by
    rw [CartanDatum.toWeight_smul, mul_smul, two_smul]
    exact (neg_add_eq_iff_eq_add.1 hy))
  have hperm {l' : List I} (h : G.cartan.toWeight (fun i ↦ l'.count i) =
      G.cartan.toWeight fun i ↦ l.count i) : l'.Perm l := List.perm_iff_count.2 fun i ↦ by
    exact_mod_cast congrFun (hC.toWeight_injective h) i
  obtain ⟨l', hl', h0⟩ : ∃ l' : List I, l'.Perm l ∧
      rep L ((l.map (E G q)).prod * (l'.map (F G q)).prod) v ≠ 0 := by
    by_contra! h
    set M := ⨆ z, ⨆ _ : z ≠ (m : ℤ) • G.cartan.toWeight β, RestrictedUq.weightSpace σ z
    have hM : T ≤ M.comap (rep L (l.map (E G q)).prod) := by
      rw [Submodule.span_le]
      rintro _ ⟨l', rfl⟩
      by_cases hl' : l'.Perm l
      · have h1 := h l' hl'
        rw [map_mul, Module.End.mul_apply] at h1
        exact (Submodule.mem_comap.2 (h1 ▸ M.zero_mem) :)
      · have h1 := prod_E_apply_mem_weightSpace (prod_F_apply_mem_weightSpace hv' l') l
        rw [← hrE, ← hrF] at h1
        refine Submodule.mem_comap.2 (le_iSup₂
          (f := fun z (_ : z ≠ (m : ℤ) • G.cartan.toWeight β) ↦ RestrictedUq.weightSpace σ z) _
          (fun h2 ↦ ?_) h1)
        rw [sub_add_eq_add_sub, sub_eq_iff_eq_add] at h2
        exact hl' (hperm (add_left_cancel h2).symm)
    have h1 : rep L (l.map (E G q)).prod u ∈ M := hM (hT ▸ Submodule.mem_top)
    rw [hrE] at h1
    exact hl0 (Submodule.disjoint_def.1 (RestrictedUq.iSupIndep_weightSpace σ _) _
      (hc ▸ Submodule.smul_mem _ c hv') h1)
  have h1 := prod_E_apply_mem_weightSpace (prod_F_apply_mem_weightSpace hv' l') l
  rw [funext fun i ↦ congrArg Nat.cast (hl'.count_eq i), sub_add_cancel, ← hx',
    RestrictedUq.weightSpace_eq_span_of_irreducible hC hirr (hx' ▸ hv') hv0 hE', ← hrE, ← hrF,
    ← Module.End.mul_apply, ← map_mul] at h1
  obtain ⟨c', hc'⟩ := Submodule.mem_span_singleton.1 h1
  have hc0 : c' ≠ 0 := by
    rintro rfl
    exact h0 (by rw [← hc', zero_smul])
  have hc2 (i : I) : (orderOf q - 1 : ℤ) * β i < l.count i + 1 := by
    rw [show (l.count i : ℤ) = 2 * m * β i from congrFun hcount i, hm]
    push_cast
    linarith
  refine ⟨L, x, v, c'⁻¹ • (l.map (E G q)).prod, (l'.map (F G q)).prod, hv0, hv, hgen, ?_,
    fun i ↦ ?_, fun i ↦ ?_, fun μ ↦ ⟨q ^ μ (l.map G.root).sum, ?_, ?_⟩⟩
  · rw [smul_mul_assoc, map_smul, LinearMap.smul_apply, ← hc', smul_smul, inv_mul_cancel₀ hc0,
      one_smul]
  · have h2 := (prod_map_eq_zero (G := G) (q := q) (l := i :: l) (i := i) (by
      rw [List.count_cons_self]
      exact_mod_cast hc2 i)).1
    rw [List.map_cons, List.prod_cons] at h2
    rw [mul_smul_comm, h2, smul_zero]
  · have h2 := (prod_map_eq_zero (G := G) (q := q) (l := l' ++ [i]) (i := i) (by
      rw [List.count_append, List.count_singleton_self, hl'.count_eq]
      exact_mod_cast hc2 i)).2
    rwa [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton] at h2
  · rw [mul_smul_comm, K_mul_prod_E, smul_mul_assoc, smul_comm]
  · rw [prod_F_mul_K, (hl'.map G.root).sum_eq]

end StatementNotions.SmallHopf

end
