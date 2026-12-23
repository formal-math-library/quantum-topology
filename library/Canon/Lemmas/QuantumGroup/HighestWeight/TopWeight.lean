/-
Representations of a quantum group with a top weight of multiplicity one.
-/
import Canon.Lemmas.QuantumGroup.GenericCategory.TypeOne
import Canon.Lemmas.QuantumGroup.QuantumWeyl.SemisimpleDescent

/-!
# Representations with a top weight

Let `C` be a Cartan datum of finite type and let `q` not be a root of unity.  A representation of
the quantum group has the top weight `x` when it has a basis of weight vectors whose weights are
`x` less sums of simple roots, and exactly one of them has the weight `x`.

* `QuantumGroup.HasTopWeight`: the property; `QuantumGroup.HasTopWeight.tensor`: top weights of a
  tensor product add.
* `QuantumGroup.HasTopWeight.exists_equiv_pi`: such a representation is the direct sum of the
  simple representation of highest weight `x` and of simple ones of smaller highest weights.
* `QuantumGroup.HasTopWeight.exists_sub_of_ne_zero`: a representation with top weight `x` only has
  non-zero maps to the simple representation of highest weight `y` if `y` is `x` less a sum of
  simple roots.
-/

open scoped TensorProduct

namespace QuantumGroup

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {q : kˣ}

/-- An eigenvector of the `K i` of the root lattice is a weight vector. -/
theorem mem_weightSpace_of_single {V : Type*} [AddCommGroup V] [Module k V]
    [Module (Uq k q (RootDatum.rootLattice C)) V]
    [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) V] {wt : (I →₀ ℤ) →+ ℤ} {v : V}
    (h : ∀ i, Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1) • v =
      ((q ^ wt (Finsupp.single i 1) : kˣ) : k) • v) :
    v ∈ weightSpace q (RootDatum.rootLattice C) V wt := by
  let S : AddSubgroup (I →₀ ℤ) :=
    { carrier := {μ | Uq.K k q (RootDatum.rootLattice C) μ • v = ((q ^ wt μ : kˣ) : k) • v}
      zero_mem' := by simp [Uq.K_zero]
      add_mem' := fun {a b} ha hb => by
        change _ • v = _
        rw [← Uq.K_mul_K, mul_smul, show Uq.K k q _ b • v = _ from hb, smul_algebra_smul_comm,
          show Uq.K k q _ a • v = _ from ha, smul_smul, map_add, add_comm, zpow_add, Units.val_mul]
      neg_mem' := fun {a} ha => by
        have h1 : Uq.K k q (RootDatum.rootLattice C) (-a) •
            Uq.K k q (RootDatum.rootLattice C) a • v = v := by
          rw [← mul_smul, Uq.K_mul_K, neg_add_cancel, Uq.K_zero, one_smul]
        change _ • v = _
        rw [show Uq.K k q _ a • v = _ from ha, smul_algebra_smul_comm] at h1
        rw [map_neg, zpow_neg]
        conv_rhs => rw [← h1]
        rw [smul_smul, Units.inv_mul, one_smul] }
  have hS : S = ⊤ := by
    rw [eq_top_iff, ← addSubgroup_closure_range_single_one I, AddSubgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact h i
  intro μ
  exact (hS ▸ AddSubgroup.mem_top μ : μ ∈ S)

variable [Fintype I]

/-- The representation `M` has a basis of weight vectors whose weights are `x` less sums of simple
roots, and its vectors of weight `x` form a line. -/
def HasTopWeight (M : Hopf.FDRep k (Uq k q (RootDatum.rootLattice C))) (x : I → ℤ) : Prop :=
  Module.finrank k (weightSpace q (RootDatum.rootLattice C) (RepModule M.ρ) (C.weight x)) = 1 ∧
    ∃ (ι : Type) (_ : Fintype ι) (b : Module.Basis ι k (RepModule M.ρ)) (ν : ι → I → ℤ),
      (∀ j, 0 ≤ ν j) ∧ ∀ j, b j ∈ weightSpace q (RootDatum.rootLattice C) (RepModule M.ρ)
        (C.weight (x - C.toWeight (ν j)))

namespace HasTopWeight

variable {M N : Hopf.FDRep k (Uq k q (RootDatum.rootLattice C))} {x y : I → ℤ}

/-- If `q` is not a root of unity, exactly one of the sums of simple roots is empty. -/
theorem iff_existsUnique_eq_zero (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    HasTopWeight M x ↔ ∃ (ι : Type) (_ : Fintype ι) (b : Module.Basis ι k (RepModule M.ρ))
      (ν : ι → I → ℤ), (∀ j, 0 ≤ ν j) ∧ (∃! j, ν j = 0) ∧ ∀ j, b j ∈ weightSpace q
        (RootDatum.rootLattice C) (RepModule M.ρ) (C.weight (x - C.toWeight (ν j))) := by
  have key : ∀ ν, C.weight (x - C.toWeight ν) = C.weight x ↔ ν = 0 := fun ν => by
    rw [C.weight_injective.eq_iff, sub_eq_self, hC.toWeight_injective.eq_iff' C.toWeight_zero]
  simp only [HasTopWeight, ← exists_and_left, and_left_comm (a := _ = 1)]
  refine exists_congr fun ι => exists_congr fun _ => exists_congr fun b => exists_congr fun ν =>
    and_congr_right fun _ => and_congr_left fun hb => ?_
  rw [finrank_weightSpace_of_basis hq b _ hb, Nat.card_eq_one_iff_unique,
    ← unique_iff_subsingleton_and_nonempty, unique_subtype_iff_existsUnique]
  simp only [key]

/-- The top weight read off from eigenvectors of the `K i`. -/
theorem of_basis (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {ι : Type} [Fintype ι]
    (b : Module.Basis ι k M.V) (ν : ι → I → ℤ) (h0 : ∀ j, 0 ≤ ν j) (h1 : ∃! j, ν j = 0)
    (h : ∀ j i, M.ρ (Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1)) (b j) =
      ((q ^ ((C.d i : ℤ) * (x - C.toWeight (ν j)) i) : kˣ) : k) • b j) : HasTopWeight M x := by
  refine (iff_existsUnique_eq_zero hC hq).2 ⟨ι, inferInstance, b.map (RepModule.of M.ρ), ν, h0, h1,
    fun j => mem_weightSpace_of_single fun i => ?_⟩
  rw [Module.Basis.map_apply, RepModule.smul_of, h, map_smul, CartanDatum.weight_single, one_mul]

/-- The trivial representation has the top weight zero. -/
theorem trivial : HasTopWeight (Hopf.FDRep.trivial k (Uq k q (RootDatum.rootLattice C))) 0 := by
  have h : weightSpace q (RootDatum.rootLattice C) (RepModule (Hopf.FDRep.trivial k
      (Uq k q (RootDatum.rootLattice C))).ρ) (C.weight 0) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun v μ => ?_
    have h : Coalgebra.counit (R := k) (Uq.K k q (RootDatum.rootLattice C) μ) = (1 : k) :=
      Uq.counit_K μ
    rw [C.weight_zero, AddMonoidHom.zero_apply, zpow_zero, Units.val_one, one_smul]
    exact (congrArg (· * (RepModule.of _).symm v) h).trans (one_mul _)
  refine ⟨by rw [h, finrank_top]; exact Module.finrank_self k, Unit, inferInstance,
    (Module.Basis.singleton Unit k).map (RepModule.of _), 0, fun _ => le_rfl, fun _ => ?_⟩
  rw [Pi.zero_apply, C.toWeight_zero, sub_zero, h]
  exact Submodule.mem_top

/-- The top weights of a tensor product add. -/
theorem tensor (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (hM : HasTopWeight M x)
    (hN : HasTopWeight N y) : HasTopWeight (Hopf.FDRep.tensor M N) (x + y) := by
  rw [iff_existsUnique_eq_zero hC hq] at hM hN ⊢
  obtain ⟨ι, _, b, ν, hν, ⟨i, hi, hi'⟩, hb⟩ := hM
  obtain ⟨κ, _, b', ν', hν', ⟨j, hj, hj'⟩, hb'⟩ := hN
  let c : Module.Basis ι k M.V := b
  let c' : Module.Basis κ k N.V := b'
  refine ⟨ι × κ, inferInstance, (c.tensorProduct c').map (RepModule.of (Hopf.tensorRep M.ρ N.ρ)),
    fun p => ν p.1 + ν' p.2, fun p => add_nonneg (hν _) (hν' _),
    ⟨(i, j), by simp [hi, hj], fun p hp => ?_⟩, fun p => ?_⟩
  · obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (hν p.1) (hν' p.2)).1 hp
    exact Prod.ext (hi' _ h1) (hj' _ h2)
  · have h := tmul_mem_weightSpace_tensorRep (hb p.1) (hb' p.2)
    rw [← CartanDatum.weight_add] at h
    have e : x + y - C.toWeight (ν p.1 + ν' p.2) =
        x - C.toWeight (ν p.1) + (y - C.toWeight (ν' p.2)) := by
      rw [C.toWeight_add]
      abel
    rw [e, Module.Basis.map_apply, Module.Basis.tensorProduct_apply]
    exact h

/-- A representation with a top weight is of type 1. -/
theorem isTypeOne (h : HasTopWeight M x) :
    IsTypeOne q (RootDatum.rootLattice C) (RepModule M.ρ) := by
  obtain ⟨-, ι, _, b, ν, -, hb⟩ := h
  rw [IsTypeOne, eq_top_iff, ← b.span_eq, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  refine Submodule.subset_span ⟨_, fun i => ?_, hb j⟩
  rw [LatticeDatum.weight_rootLattice_root]
  exact dvd_mul_right _ _

/-- The weights of a representation with top weight `x` are `x` less sums of simple roots. -/
theorem exists_of_finrank_ne_zero (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (h : HasTopWeight M x)
    (hy : Module.finrank k (weightSpace q (RootDatum.rootLattice C) (RepModule M.ρ)
      (C.weight y)) ≠ 0) : ∃ ν : I → ℤ, 0 ≤ ν ∧ y = x - C.toWeight ν := by
  obtain ⟨-, ι, _, b, ν, hν, hb⟩ := h
  rw [finrank_weightSpace_of_basis hq b _ hb] at hy
  obtain ⟨⟨j, hj⟩⟩ := (Nat.card_ne_zero.1 hy).1
  exact ⟨ν j, hν j, (C.weight_injective hj).symm⟩

/-- A representation with the top weight `x` is the direct sum of the simple representation of
highest weight `x` and of simple ones whose highest weights are `x` less non-zero sums of simple
roots. -/
theorem exists_equiv_pi (h2 : (2 : k) ≠ 0) (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (h : HasTopWeight M x) :
    ∃ (n : ℕ) (z : Fin n → I → ℤ) (i : Fin n), z i = x ∧ (∀ j, C.IsDominant (z j)) ∧
      (∀ j, j ≠ i → ∃ ν : I → ℤ, 0 ≤ ν ∧ ν ≠ 0 ∧ z j = x - C.toWeight ν) ∧
      Nonempty (RepModule M.ρ ≃ₗ[Uq k q (RootDatum.rootLattice C)]
        ((j : Fin n) → SimpleModule q (RootDatum.rootLattice C) (C.weight (z j)))) := by
  classical
  have hfin : FiniteDimensional k (RepModule M.ρ) := inferInstanceAs (FiniteDimensional k M.V)
  have hss : IsSemisimpleModule (Uq k q (RootDatum.rootLattice C)) (RepModule M.ρ) :=
    Uq.isSemisimpleModule_of_two_ne_zero h2 hC hq (addSubgroup_closure_range_single_one I)
  obtain ⟨n, z, hz, ⟨e⟩⟩ := exists_equiv_pi_simpleModule hC hq h.isTypeOne
  have hfz : ∀ j, FiniteDimensional k
      (SimpleModule q (RootDatum.rootLattice C) (C.weight (z j))) :=
    fun j => finiteDimensional_simpleModule hC hq (hz j)
  have hdim : ∀ y, Module.finrank k (weightSpace q (RootDatum.rootLattice C) (RepModule M.ρ)
      (C.weight y)) = ∑ j, Module.finrank k (weightSpace q (RootDatum.rootLattice C)
        (SimpleModule q (RootDatum.rootLattice C) (C.weight (z j))) (C.weight y)) := fun y => by
    rw [finrank_weightSpace_congr e, (weightSpacePiEquiv _ _).finrank_eq,
      Module.finrank_pi_fintype]
  have hself := finrank_weightSpace_simpleModule_self (k := k) hC hq
  have hlow : ∀ j, ∃ ν : I → ℤ, 0 ≤ ν ∧ z j = x - C.toWeight ν := fun j =>
    h.exists_of_finrank_ne_zero hq fun h0 => by
      rw [hdim, Finset.sum_eq_zero_iff] at h0
      exact one_ne_zero ((hself (z j)).symm.trans (h0 j (Finset.mem_univ j)))
  have hone := (hdim x).symm.trans h.1
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hone.trans_ne one_ne_zero)
  have hix : z i = x := by
    obtain ⟨ν, hν, h1⟩ := exists_of_finrank_weightSpace_simpleModule_ne_zero hq hi
    obtain ⟨ν', hν', h3⟩ := hlow i
    have h4 : C.toWeight (ν + ν') = C.toWeight 0 := by
      rw [C.toWeight_add, C.toWeight_zero]
      rw [h3, sub_sub, eq_comm, sub_eq_self, add_comm] at h1
      exact h1
    have h5 := (add_eq_zero_iff_of_nonneg hν hν').1 (hC.toWeight_injective h4)
    rw [h3, h5.2, C.toWeight_zero, sub_zero]
  refine ⟨n, z, i, hix, hz, fun j hj => ?_, ⟨e⟩⟩
  obtain ⟨ν, hν, h1⟩ := hlow j
  refine ⟨ν, hν, ?_, h1⟩
  rintro rfl
  have h3 := Finset.add_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j) (Finset.mem_univ i) hj
    |>.trans_eq hone
  rw [h1, C.toWeight_zero, sub_zero, hix, hself] at h3
  omega

/-- A representation with the top weight `x` has a non-zero map to the simple representation of
highest weight `y` only if `y` is `x` less a sum of simple roots. -/
theorem exists_sub_of_ne_zero (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (h : HasTopWeight M x) {f : RepModule M.ρ →ₗ[Uq k q (RootDatum.rootLattice C)]
      SimpleModule q (RootDatum.rootLattice C) (C.weight y)} (hf : f ≠ 0) :
    ∃ ν : I → ℤ, 0 ≤ ν ∧ y = x - C.toWeight ν := by
  classical
  have hsep := Uq.serreDatum_wt_ne_one (k := k) hq (LatticeDatum.separates_rootLattice C hC)
  have := isSimpleModule_simpleModule (wt := C.weight y) hsep
  have hfs := (LinearMap.surjective_or_eq_zero f).resolve_right hf
  obtain ⟨-, ι, _, b, ν, hν, hb⟩ := h
  by_contra hy
  have htop : ⨆ wt ∈ Set.range fun j => C.weight (x - C.toWeight (ν j)),
      weightSpace q (RootDatum.rootLattice C)
        (SimpleModule q (RootDatum.rootLattice C) (C.weight y)) wt = ⊤ := by
    have hr : LinearMap.range (f.restrictScalars k) = ⊤ := LinearMap.range_eq_top.2 hfs
    rw [eq_top_iff, ← hr, LinearMap.range_eq_map, ← b.span_eq, Submodule.map_span,
      Submodule.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem ⟨j, rfl⟩
      (map_mem_weightSpace f (hb j)))
  have hbot := weightSpace_eq_bot_of_notMem hq htop (wt := C.weight y) (by
    rintro ⟨j, hj⟩
    exact hy ⟨ν j, hν j, (C.weight_injective hj).symm⟩)
  have h1 := finrank_weightSpace_simpleModule_self (k := k) hC hq y
  rw [hbot, finrank_bot] at h1
  exact zero_ne_one h1

end HasTopWeight

end QuantumGroup
