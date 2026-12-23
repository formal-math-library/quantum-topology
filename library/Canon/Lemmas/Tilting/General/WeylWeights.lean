/-
The weights of a Weyl module lie below its highest weight.
-/
import Canon.Lemmas.QuantumGroup.RestrictedCrossRelations
import Canon.Lemmas.RootSystem.FiniteType
import Canon.Lemmas.Tilting.Ribbon.WeylSpan
import Canon.Lemmas.Tilting.WeightSeparation

/-!
# The weights of a Weyl module

Let `U` be the restricted quantum group of a Cartan datum at a unit `ζ` of a field, and write
`y ≤ x` for two weights when `x - y` is a sum of simple roots.

* `QuantumGroup.CartanDatum.IsFiniteType.eq_zero_of_mem_closure_of_neg_mem`: in finite type
  this relation is antisymmetric.
* `Tilting.WeylModule.sub_mem_closure_of_weightSpace_ne_bot`: the weights of the Weyl module of
  highest weight `x` lie below `x`.
* `Tilting.WeylModule.weightSpace_self_eq_span`: in finite type its weight space of weight `x`
  is spanned by the highest weight vector.

The Weyl module is spanned by the divided powers `F_i^(r)` applied to the highest weight vector
(`Tilting.WeylModule.eq_top_of_forall_F_apply_mem`), and `F_i^(r)` lowers the weight by
`r α_i`.
-/

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- A sum of simple roots is the weight of an element of the root lattice with nonnegative
coefficients. -/
theorem exists_toWeight_eq_of_mem_closure {d : I → ℤ}
    (hd : d ∈ AddSubmonoid.closure (Set.range C.simpleRoot)) :
    ∃ β : I → ℤ, 0 ≤ β ∧ C.toWeight β = d := by
  classical
  induction hd using AddSubmonoid.closure_induction with
  | mem d hd =>
    obtain ⟨i, rfl⟩ := hd
    exact ⟨Pi.single i 1, Pi.single_nonneg.2 zero_le_one, C.toWeight_single i⟩
  | zero => exact ⟨0, le_rfl, C.toWeight_zero⟩
  | add d d' _ _ ih ih' =>
    obtain ⟨β, hβ, rfl⟩ := ih
    obtain ⟨β', hβ', rfl⟩ := ih'
    exact ⟨β + β', add_nonneg hβ hβ', C.toWeight_add β β'⟩

/-- In finite type the order of the weights by sums of simple roots is antisymmetric: a sum of
simple roots whose negative is a sum of simple roots is zero. -/
theorem IsFiniteType.eq_zero_of_mem_closure_of_neg_mem (hC : C.IsFiniteType) {d : I → ℤ}
    (hd : d ∈ AddSubmonoid.closure (Set.range C.simpleRoot))
    (hd' : -d ∈ AddSubmonoid.closure (Set.range C.simpleRoot)) : d = 0 := by
  obtain ⟨β, hβ, rfl⟩ := exists_toWeight_eq_of_mem_closure hd
  obtain ⟨β', hβ', h'⟩ := exists_toWeight_eq_of_mem_closure hd'
  have h0 : C.toWeight (β + β') = C.toWeight 0 := by
    rw [C.toWeight_add, h', add_neg_cancel, C.toWeight_zero]
  have hsum : β + β' = 0 := hC.toWeight_injective h0
  have hβ0 : β = 0 := by
    funext i
    have h1 := congrFun hsum i
    have h2 := hβ i
    have h3 := hβ' i
    simp only [Pi.add_apply, Pi.zero_apply] at h1 h2 h3 ⊢
    omega
  rw [hβ0, C.toWeight_zero]

end QuantumGroup.CartanDatum

namespace Tilting.WeylModule

open QuantumGroup

variable {I : Type*} (C : CartanDatum I) {k : Type*} [Field k] (ζ : kˣ)

/-- The weights of the Weyl module of highest weight `x` lie below `x`. -/
theorem sub_mem_closure_of_weightSpace_ne_bot {x y : I → ℤ}
    (hy : RestrictedUq.weightSpace (WeylModule.action C k ζ x) y ≠ ⊥) :
    x - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot) := by
  classical
  -- the sum of the weight spaces of the weights below `x` is the whole module
  have hS : (⨆ z : {z : I → ℤ // x - z ∈ AddSubmonoid.closure (Set.range C.simpleRoot)},
      RestrictedUq.weightSpace (WeylModule.action C k ζ x) z.1) = ⊤ := by
    refine WeylModule.eq_top_of_forall_F_apply_mem C ζ x ?_ fun i r w hw => ?_
    · exact Submodule.mem_iSup_of_mem ⟨x, by rw [sub_self]; exact zero_mem _⟩
        (WeylModule.highestWeightVector_mem_weightSpace C k ζ x)
    · refine Submodule.iSup_induction _ (motive := fun w =>
        WeylModule.action C k ζ x (RestrictedUq.F (RootDatum.rootLattice C) k ζ i r) w ∈
          ⨆ z : {z : I → ℤ // x - z ∈ AddSubmonoid.closure (Set.range C.simpleRoot)},
            RestrictedUq.weightSpace (WeylModule.action C k ζ x) z.1) hw ?_ ?_ ?_
      · rintro ⟨z, hz⟩ u hu
        refine Submodule.mem_iSup_of_mem ⟨fun l => z l - C.cartan l i * (r : ℤ), ?_⟩
          (RestrictedUq.F_apply_mem_weightSpace_sub hu i r)
        have hsub : (x - fun l => z l - C.cartan l i * (r : ℤ)) = x - z + r • C.simpleRoot i := by
          funext l
          rw [Pi.add_apply, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, CartanDatum.simpleRoot,
            nsmul_eq_mul]
          ring
        rw [hsub]
        exact add_mem hz
          (AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self i)) r)
      · rw [map_zero]
        exact zero_mem _
      · intro a b ha hb
        rw [map_add]
        exact add_mem ha hb
  by_contra hxy
  apply hy
  have hdis : Disjoint (RestrictedUq.weightSpace (WeylModule.action C k ζ x) y)
      (⨆ z : {z : I → ℤ // z ≠ y}, RestrictedUq.weightSpace (WeylModule.action C k ζ x) z.1) := by
    have hi := RestrictedUq.iSupIndep_weightSpace (WeylModule.action C k ζ x) y
    rwa [iSup_subtype'] at hi
  have hle : (⨆ z : {z : I → ℤ // x - z ∈ AddSubmonoid.closure (Set.range C.simpleRoot)},
      RestrictedUq.weightSpace (WeylModule.action C k ζ x) z.1) ≤
      ⨆ z : {z : I → ℤ // z ≠ y}, RestrictedUq.weightSpace (WeylModule.action C k ζ x) z.1 :=
    iSup_le fun z => le_iSup
      (fun z : {z : I → ℤ // z ≠ y} => RestrictedUq.weightSpace (WeylModule.action C k ζ x) z.1)
      ⟨z.1, fun h => hxy (h ▸ z.2)⟩
  exact eq_bot_iff.2 fun w hw => hdis.le_bot ⟨hw, hle (hS ▸ Submodule.mem_top)⟩

/-- In finite type, the weight space of the highest weight of a Weyl module is spanned by the
highest weight vector. -/
theorem weightSpace_self_eq_span [Fintype I] (hC : C.IsFiniteType) (x : I → ℤ) :
    RestrictedUq.weightSpace (WeylModule.action C k ζ x) x =
      Submodule.span k {WeylModule.highestWeightVector C k ζ x} := by
  classical
  -- the highest weight vector and the weight spaces of the weights strictly below `x` span
  have hS : Submodule.span k {WeylModule.highestWeightVector C k ζ x} ⊔
      (⨆ z : {z : I → ℤ // z ≠ x}, RestrictedUq.weightSpace (WeylModule.action C k ζ x) z.1) =
        ⊤ := by
    -- first with the weights strictly below `x` only
    have hS' : Submodule.span k {WeylModule.highestWeightVector C k ζ x} ⊔
        (⨆ z : {z : I → ℤ // x - z ∈ AddSubmonoid.closure (Set.range C.simpleRoot) ∧ z ≠ x},
          RestrictedUq.weightSpace (WeylModule.action C k ζ x) z.1) = ⊤ := by
      refine WeylModule.eq_top_of_forall_F_apply_mem C ζ x
        (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) fun i r w hw => ?_
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hw
      rw [map_add]
      refine add_mem ?_ ?_
      · -- the highest weight vector
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
        rw [map_smul]
        refine Submodule.smul_mem _ c ?_
        rcases Nat.eq_zero_or_pos r with rfl | hr
        · rw [RestrictedUq.F_zero, map_one, Module.End.one_apply]
          exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
        · refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem
            ⟨fun l => x l - C.cartan l i * (r : ℤ), ?_, ?_⟩
            (RestrictedUq.F_apply_mem_weightSpace_sub
              (WeylModule.highestWeightVector_mem_weightSpace C k ζ x) i r))
          · have hsub : (x - fun l => x l - C.cartan l i * (r : ℤ)) = r • C.simpleRoot i := by
              funext l
              simp only [Pi.sub_apply, Pi.smul_apply, CartanDatum.simpleRoot, nsmul_eq_mul]
              ring
            rw [hsub]
            exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self i)) r
          · intro h
            have hi := congrFun h i
            simp only [C.cartan_diag] at hi
            have : (0 : ℤ) < r := by exact_mod_cast hr
            omega
      · -- the weights strictly below `x`
        refine Submodule.iSup_induction _ (motive := fun w =>
          WeylModule.action C k ζ x (RestrictedUq.F (RootDatum.rootLattice C) k ζ i r) w ∈
            Submodule.span k {WeylModule.highestWeightVector C k ζ x} ⊔
              ⨆ z : {z : I → ℤ // x - z ∈ AddSubmonoid.closure (Set.range C.simpleRoot) ∧
                z ≠ x}, RestrictedUq.weightSpace (WeylModule.action C k ζ x) z.1) hb ?_ ?_ ?_
        · rintro ⟨z, hz, hzx⟩ u hu
          have hsub : (x - fun l => z l - C.cartan l i * (r : ℤ)) =
              x - z + r • C.simpleRoot i := by
            funext l
            rw [Pi.add_apply, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, CartanDatum.simpleRoot,
              nsmul_eq_mul]
            ring
          have hr : r • C.simpleRoot i ∈ AddSubmonoid.closure (Set.range C.simpleRoot) :=
            AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self i)) r
          refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem
            ⟨fun l => z l - C.cartan l i * (r : ℤ), ?_, ?_⟩
            (RestrictedUq.F_apply_mem_weightSpace_sub hu i r))
          · rw [hsub]
            exact add_mem hz hr
          · intro h
            -- then `x - z = -(r α_i)`, so `r α_i = 0` and `z = x`
            have hneg : -(r • C.simpleRoot i) = x - z := by
              have h0 : x - z + r • C.simpleRoot i = 0 := by rw [← hsub, h, sub_self]
              exact (eq_neg_of_add_eq_zero_left h0).symm
            have hzero := hC.eq_zero_of_mem_closure_of_neg_mem hr (hneg ▸ hz)
            apply hzx
            have hxz : x - z = 0 := by rw [← hneg, hzero, neg_zero]
            exact (sub_eq_zero.1 hxz).symm
        · rw [map_zero]
          exact zero_mem _
        · intro a b ha hb
          rw [map_add]
          exact add_mem ha hb
    have hle' : (⨆ z : {z : I → ℤ // x - z ∈ AddSubmonoid.closure (Set.range C.simpleRoot) ∧
        z ≠ x}, RestrictedUq.weightSpace (WeylModule.action C k ζ x) z.1) ≤
        ⨆ z : {z : I → ℤ // z ≠ x}, RestrictedUq.weightSpace (WeylModule.action C k ζ x) z.1 :=
      iSup_le fun z => le_iSup
        (fun z : {z : I → ℤ // z ≠ x} => RestrictedUq.weightSpace (WeylModule.action C k ζ x) z.1)
        ⟨z.1, z.2.2⟩
    exact top_unique (hS'.symm.le.trans (sup_le_sup_left hle' _))
  have hdis : Disjoint (RestrictedUq.weightSpace (WeylModule.action C k ζ x) x)
      (⨆ z : {z : I → ℤ // z ≠ x}, RestrictedUq.weightSpace (WeylModule.action C k ζ x) z.1) := by
    have hi := RestrictedUq.iSupIndep_weightSpace (WeylModule.action C k ζ x) x
    rwa [iSup_subtype'] at hi
  have hle : Submodule.span k {WeylModule.highestWeightVector C k ζ x} ≤
      RestrictedUq.weightSpace (WeylModule.action C k ζ x) x :=
    (Submodule.span_singleton_le_iff_mem _ _).2
      (WeylModule.highestWeightVector_mem_weightSpace C k ζ x)
  refine le_antisymm (fun w hw => ?_) hle
  have hw' : w ∈ Submodule.span k {WeylModule.highestWeightVector C k ζ x} ⊔
      (⨆ z : {z : I → ℤ // z ≠ x}, RestrictedUq.weightSpace (WeylModule.action C k ζ x) z.1) := by
    rw [hS]
    exact Submodule.mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hw'
  have hb0 : b = 0 := by
    have hbx : b ∈ RestrictedUq.weightSpace (WeylModule.action C k ζ x) x := by
      have := Submodule.sub_mem _ hw (hle ha)
      rwa [add_sub_cancel_left] at this
    exact (Submodule.mem_bot k).1 (hdis.le_bot ⟨hbx, hb⟩)
  rw [hb0, add_zero]
  exact ha

end Tilting.WeylModule
