/-
The objects with integer weights of the category of a quantum group at a root of unity form a
fusion subcategory, whose simple objects are the weights of the alcove in the root lattice.
-/
import Canon.Lemmas.Tilting.LowRank.WeightLattice
import Canon.Tilting.QuantumGroupIntegerWeight

/-!
# The subcategory of integer weights of the category of a quantum group

Let `C` be the Cartan datum of a simple Lie algebra and `ζ` a complex root of unity at which
`Tilting.quantumGroupCategory C ζ` is the fusion category of the Weyl alcove
(`Tilting.quantumGroupCategory.isFusion`).  The objects with integer weights,
`Tilting.quantumGroupCategory.integerWeight C ζ`, are the objects isomorphic to the class of a
tensor product of tilting modules whose weights lie in the root lattice.  This file shows that
they form a fusion subcategory and identifies its simple objects.

## Main statements

* `Tilting.quantumGroupCategory.integerWeight.representation_iff`: for a datum of finite type, a
  representation is a tensor product of tilting modules with integer weights exactly when it is
  a tilting module all of whose weights lie in the root lattice.
* `Tilting.quantumGroupCategory.integerWeight_functor_obj_iff`: the class of the indecomposable
  tilting module of a weight `x` of the alcove has integer weights exactly when `x` lies in the
  root lattice.
* `Tilting.quantumGroupCategory.isThickMonoidal_integerWeight`: the objects with integer weights
  are closed under direct sums and retracts, so they form a fusion subcategory
  (`TensorCat.IsThickMonoidal`), the case of the root lattice of
  `Tilting.quantumGroupCategory.isThickMonoidal_of_forall_iff`; it contains the duals of its
  objects and is a fusion category by `TensorCat.IsThickMonoidal.prop_rightDual` and
  `TensorCat.IsThickMonoidal.isFusion_fullSubcategory`.
* `Tilting.quantumGroupCategory.exists_equiv_simpleClass`: the classes of simple objects of the
  category of the quantum group correspond to the weights of the alcove.
* `Tilting.quantumGroupCategory.exists_equiv_simpleClass_integerWeight`,
  `Tilting.quantumGroupCategory.rank_integerWeight`: the classes of simple objects of the
  subcategory of integer weights correspond to the weights of the alcove that lie in the root
  lattice, and its rank is their number.
-/

open QuantumGroup CategoryTheory MonoidalCategory

universe v u

namespace Tilting

open CategoryTheory.Limits TensorCat

section Weights

variable {I : Type v} (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k] (ζ : kˣ)

/-- Every weight of an indecomposable tilting module whose highest weight lies in the root
lattice lies in the root lattice. -/
theorem mem_closure_simpleRoot_of_weightSpace_ne_bot {x : I → ℤ}
    {T : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)}
    (hT : IsIndecomposableTilting C ζ x T)
    (hx : x ∈ AddSubgroup.closure (Set.range C.simpleRoot)) {y : I → ℤ}
    (hy : RestrictedUq.weightSpace T.ρ y ≠ ⊥) :
    y ∈ AddSubgroup.closure (Set.range C.simpleRoot) :=
  mem_of_weightSpace_ne_bot (fun _ => AddSubgroup.subset_closure (Set.mem_range_self _)) hT hx hy

end Weights

section Objects

variable {I : Type v} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k]
  (ζ : kˣ)

/-- For a Cartan datum of finite type, a representation is a tensor product of tilting modules
with integer weights exactly when it is a tilting module all of whose weights lie in the root
lattice: the tilting modules are closed under tensor products, the weights of a tensor product
are sums of weights of the factors, and `0` is the only weight of the trivial representation. -/
theorem quantumGroupCategory.integerWeight.representation_iff (hC : C.IsFiniteType)
    (M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)) :
    quantumGroupCategory.integerWeight.representation C ζ M ↔
      isTilting C ζ M ∧ ∀ y : I → ℤ, RestrictedUq.weightSpace M.ρ y ≠ ⊥ →
        y ∈ AddSubgroup.closure (Set.range C.simpleRoot) := by
  refine ⟨fun h => ?_, fun h _ _ hP => hP M h.1 h.2⟩
  have hmon := isMonoidal_isTilting_of_isFiniteType C ζ hC
  refine h (fun M => isTilting C ζ M ∧ ∀ y : I → ℤ, RestrictedUq.weightSpace M.ρ y ≠ ⊥ →
    y ∈ AddSubgroup.closure (Set.range C.simpleRoot))
    { prop_unit := ⟨hmon.prop_unit, fun y hy => ?_⟩
      prop_tensor := fun X Y hX hY => ⟨hmon.prop_tensor X Y hX.1 hY.1, fun y hy => ?_⟩ }
    (fun T hT hw => ⟨hT, hw⟩)
  · rw [eq_zero_of_weightSpace_trivialRep_ne_bot C ζ hy]
    exact zero_mem _
  · obtain ⟨a, b, ha, hb, rfl⟩ :=
      RestrictedUq.exists_add_eq_of_weightSpace_tensorRep_ne_bot hX.1.1 hY.1.1 hy
    exact add_mem (hX.2 a ha) (hY.2 b hb)

/-- The class of an indecomposable tilting module whose highest weight lies in the root lattice
is an object with integer weights of the category of the quantum group. -/
theorem quantumGroupCategory.integerWeight_functor_obj {x : I → ℤ}
    (T : (quantumGroupCategory.tilting C ζ).FullSubcategory)
    (hT : IsIndecomposableTilting C ζ x T.obj)
    (hx : x ∈ AddSubgroup.closure (Set.range C.simpleRoot)) :
    quantumGroupCategory.integerWeight C ζ ((quantumGroupCategory.functor C ζ).obj T) :=
  ⟨_, fun _ _ h => h T.obj hT.1 fun _ hy =>
    mem_closure_simpleRoot_of_weightSpace_ne_bot C ζ hT hx hy, ⟨Iso.refl _⟩⟩

/-- For a Cartan datum of finite type, an object of the category of the quantum group has integer
weights exactly when it is isomorphic to the class of a tilting module all of whose weights lie in
the root lattice. -/
theorem quantumGroupCategory.integerWeight_iff (hC : C.IsFiniteType)
    (Y : quantumGroupCategory C ζ) : quantumGroupCategory.integerWeight C ζ Y ↔
      ∃ Z : quantumGroupCategory C ζ, (∀ y, RestrictedUq.weightSpace Z.as.obj.ρ y ≠ ⊥ →
        y ∈ AddSubgroup.closure (Set.range C.simpleRoot)) ∧ Nonempty (Y ≅ Z) :=
  exists_congr fun Z => and_congr_left' <|
    (quantumGroupCategory.integerWeight.representation_iff C ζ hC _).trans <| and_iff_right <|
      (quantumGroupCategory.tilting_eq_isTilting_of_isFiniteType C ζ hC).le _ Z.as.property

/-- For a Cartan datum of finite type, if the class of an indecomposable tilting module of
highest weight `x` has a nonzero morphism to an object with integer weights of the category of
the quantum group, then `x` lies in the root lattice. -/
theorem quantumGroupCategory.mem_closure_simpleRoot_of_integerWeight (hC : C.IsFiniteType)
    {x : I → ℤ} (T : (quantumGroupCategory.tilting C ζ).FullSubcategory)
    (hT : IsIndecomposableTilting C ζ x T.obj) {Y : quantumGroupCategory C ζ}
    (hY : quantumGroupCategory.integerWeight C ζ Y)
    (f : (quantumGroupCategory.functor C ζ).obj T ⟶ Y) (hf : f ≠ 0) :
    x ∈ AddSubgroup.closure (Set.range C.simpleRoot) :=
  quantumGroupCategory.mem_of_functor_obj_hom_ne_zero
    (fun _ => AddSubgroup.subset_closure (Set.mem_range_self _))
    (fun Y => (quantumGroupCategory.integerWeight_iff C ζ hC Y).1) T hT hY f hf

end Objects

section Fusion

variable {I : Type v} [Fintype I] (C : CartanDatum I) (ζ : ℂˣ)

/-- **The objects with integer weights form a fusion subcategory.**  Let `C` be the Cartan datum
of a simple Lie algebra and `ζ` a complex unit as in `Tilting.quantumGroupCategory.isFusion`.
The objects with integer weights of `Tilting.quantumGroupCategory C ζ` contain the unit object
and are closed under tensor products, direct sums and retracts. -/
theorem quantumGroupCategory.isThickMonoidal_integerWeight (hC : C.IsSimple)
    (h1 : ¬ C.lacingNumber ∣ orderOf (ζ ^ 2) → C.coxeterNumber ≤ orderOf (ζ ^ 2))
    (h2 : C.lacingNumber ∣ orderOf (ζ ^ 2) →
      C.dualCoxeterNumber ≤ orderOf (ζ ^ 2) / C.lacingNumber) :
    IsThickMonoidal (quantumGroupCategory.integerWeight C ζ) :=
  quantumGroupCategory.isThickMonoidal_of_forall_iff hC h1 h2
    (fun _ => AddSubgroup.subset_closure (Set.mem_range_self _))
    (quantumGroupCategory.integerWeight_iff C ζ hC.1)

/-- **The simple objects of the category of a quantum group at a root of unity.**  Under the
hypotheses of `Tilting.quantumGroupCategory.isFusion`, the classes of simple objects of
`Tilting.quantumGroupCategory C ζ` correspond to the weights of the Weyl alcove at the order of
`ζ ^ 2`: the chosen representative of the class of a weight `x` is isomorphic to the class of
every indecomposable tilting module of highest weight `x`. -/
theorem quantumGroupCategory.exists_equiv_simpleClass (hC : C.IsSimple)
    (h1 : ¬ C.lacingNumber ∣ orderOf (ζ ^ 2) → C.coxeterNumber ≤ orderOf (ζ ^ 2))
    (h2 : C.lacingNumber ∣ orderOf (ζ ^ 2) →
      C.dualCoxeterNumber ≤ orderOf (ζ ^ 2) / C.lacingNumber) :
    ∃ φ : C.alcove (orderOf (ζ ^ 2)) ≃ SimpleClass (quantumGroupCategory C ζ),
      ∀ (x : C.alcove (orderOf (ζ ^ 2)))
        (T : (quantumGroupCategory.tilting C ζ).FullSubcategory),
        IsIndecomposableTilting C ζ x.1 T.obj →
          Nonempty ((φ x).out ≅ (quantumGroupCategory.functor C ζ).obj T) := by
  obtain ⟨-, hS, hI, hE⟩ := quantumGroupCategory.isFusion C ζ hC h1 h2
  choose T hT using fun x : C.alcove (orderOf (ζ ^ 2)) => (hS x.1 x.2).1
  have hs : ∀ x, Simple ((quantumGroupCategory.functor C ζ).obj (T x)) :=
    fun x => (hS x.1 x.2).2 _ (hT x)
  let φ : C.alcove (orderOf (ζ ^ 2)) → SimpleClass (quantumGroupCategory C ζ) :=
    fun x => @SimpleClass.mk _ _ _ _ (hs x)
  have hφ : Function.Bijective φ := by
    refine ⟨fun x y h => Subtype.ext
      (hI x.1 x.2 y.1 y.2 (T x) (T y) (hT x) (hT y)
        ((@SimpleClass.mk_eq_mk_iff _ _ _ _ _ (hs x) (hs y)).1 h)), fun a => ?_⟩
    obtain ⟨x, hx, T', hT', ⟨e⟩⟩ := hE a.out inferInstance
    obtain ⟨e'⟩ := nonempty_iso_of_isIndecomposableTilting_of_isFiniteType C ζ hC.1
      (hT ⟨x, hx⟩) hT'
    obtain ⟨e''⟩ := @SimpleClass.nonempty_out_mk_iso _ _ _ _ (hs ⟨x, hx⟩)
    exact ⟨⟨x, hx⟩, SimpleClass.eq_of_nonempty_out_iso ⟨e'' ≪≫
      (quantumGroupCategory.functor C ζ).mapIso ((quantumGroupCategory.tilting C ζ).isoMk e') ≪≫
        e.symm⟩⟩
  refine ⟨Equiv.ofBijective φ hφ, fun x T' hT' => ?_⟩
  obtain ⟨e'⟩ := nonempty_iso_of_isIndecomposableTilting_of_isFiniteType C ζ hC.1 (hT x) hT'
  obtain ⟨e''⟩ := @SimpleClass.nonempty_out_mk_iso _ _ _ _ (hs x)
  exact ⟨e'' ≪≫
    (quantumGroupCategory.functor C ζ).mapIso ((quantumGroupCategory.tilting C ζ).isoMk e')⟩

/-- **Which simple objects have integer weights.**  Under the hypotheses of
`Tilting.quantumGroupCategory.isFusion`, the class of an indecomposable tilting module whose
highest weight `x` lies in the Weyl alcove is an object with integer weights if and only if `x`
lies in the root lattice. -/
theorem quantumGroupCategory.integerWeight_functor_obj_iff (hC : C.IsSimple)
    (h1 : ¬ C.lacingNumber ∣ orderOf (ζ ^ 2) → C.coxeterNumber ≤ orderOf (ζ ^ 2))
    (h2 : C.lacingNumber ∣ orderOf (ζ ^ 2) →
      C.dualCoxeterNumber ≤ orderOf (ζ ^ 2) / C.lacingNumber)
    {x : I → ℤ} (hx : x ∈ C.alcove (orderOf (ζ ^ 2)))
    (T : (quantumGroupCategory.tilting C ζ).FullSubcategory)
    (hT : IsIndecomposableTilting C ζ x T.obj) :
    quantumGroupCategory.integerWeight C ζ ((quantumGroupCategory.functor C ζ).obj T) ↔
      x ∈ AddSubgroup.closure (Set.range C.simpleRoot) := by
  obtain ⟨-, hS, -, -⟩ := quantumGroupCategory.isFusion C ζ hC h1 h2
  have hs : Simple ((quantumGroupCategory.functor C ζ).obj T) := (hS x hx).2 T hT
  exact ⟨fun h => quantumGroupCategory.mem_closure_simpleRoot_of_integerWeight C ζ hC.1 T hT h
    (𝟙 _) (id_nonzero _), quantumGroupCategory.integerWeight_functor_obj C ζ T hT⟩

/-- **The simple objects of the subcategory of integer weights.**  Under the hypotheses of
`Tilting.quantumGroupCategory.isFusion`, the classes of simple objects of the full subcategory
of `Tilting.quantumGroupCategory C ζ` on the objects with integer weights correspond to the
weights of the Weyl alcove that lie in the root lattice: the chosen representative of the class
of such a weight `x` is the class of every indecomposable tilting module of highest weight
`x`. -/
theorem quantumGroupCategory.exists_equiv_simpleClass_integerWeight (hC : C.IsSimple)
    (h1 : ¬ C.lacingNumber ∣ orderOf (ζ ^ 2) → C.coxeterNumber ≤ orderOf (ζ ^ 2))
    (h2 : C.lacingNumber ∣ orderOf (ζ ^ 2) →
      C.dualCoxeterNumber ≤ orderOf (ζ ^ 2) / C.lacingNumber) :
    ∃ e : SimpleClass (quantumGroupCategory.integerWeight C ζ).FullSubcategory ≃
        {x : I → ℤ // x ∈ C.alcove (orderOf (ζ ^ 2)) ∧
          x ∈ AddSubgroup.closure (Set.range C.simpleRoot)},
      ∀ (a : SimpleClass (quantumGroupCategory.integerWeight C ζ).FullSubcategory)
        (T : (quantumGroupCategory.tilting C ζ).FullSubcategory),
        IsIndecomposableTilting C ζ (e a).1 T.obj →
          Nonempty (a.out.obj ≅ (quantumGroupCategory.functor C ζ).obj T) := by
  obtain ⟨hF, hS, -, -⟩ := quantumGroupCategory.isFusion C ζ hC h1 h2
  have := quantumGroupCategory.isThickMonoidal_integerWeight C ζ hC h1 h2
  obtain ⟨e₀, he₀⟩ := SimpleClass.exists_equiv_fullSubcategory ℂ
    (quantumGroupCategory.integerWeight C ζ)
  obtain ⟨φ, hφ⟩ := quantumGroupCategory.exists_equiv_simpleClass C ζ hC h1 h2
  have hiff : ∀ x : C.alcove (orderOf (ζ ^ 2)),
      quantumGroupCategory.integerWeight C ζ (φ x).out ↔
        x.1 ∈ AddSubgroup.closure (Set.range C.simpleRoot) := by
    intro x
    obtain ⟨T, hT⟩ := (hS x.1 x.2).1
    obtain ⟨e⟩ := hφ x T hT
    rw [← quantumGroupCategory.integerWeight_functor_obj_iff C ζ hC h1 h2 x.2 T hT]
    exact ⟨fun h => (quantumGroupCategory.integerWeight C ζ).prop_of_iso e h,
      fun h => (quantumGroupCategory.integerWeight C ζ).prop_of_iso e.symm h⟩
  let e₁ : {a : SimpleClass (quantumGroupCategory C ζ) //
        quantumGroupCategory.integerWeight C ζ a.out} ≃
      {x : C.alcove (orderOf (ζ ^ 2)) //
        x.1 ∈ AddSubgroup.closure (Set.range C.simpleRoot)} :=
    (φ.subtypeEquiv fun x => (hiff x).symm).symm
  let e₂ : {x : C.alcove (orderOf (ζ ^ 2)) //
        x.1 ∈ AddSubgroup.closure (Set.range C.simpleRoot)} ≃
      {x : I → ℤ // x ∈ C.alcove (orderOf (ζ ^ 2)) ∧
        x ∈ AddSubgroup.closure (Set.range C.simpleRoot)} :=
    Equiv.subtypeSubtypeEquivSubtypeInter _ _
  refine ⟨(e₀.trans e₁).trans e₂, fun a T hT => ?_⟩
  obtain ⟨ε⟩ := he₀ a
  have hx : φ (e₁ (e₀ a)).1 = (e₀ a).1 := congrArg Subtype.val (e₁.symm_apply_apply (e₀ a))
  obtain ⟨ε'⟩ := hφ (e₁ (e₀ a)).1 T hT
  exact ⟨ε ≪≫ eqToIso (by rw [hx]) ≪≫ ε'⟩

/-- **The rank of the subcategory of integer weights.**  Under the hypotheses of
`Tilting.quantumGroupCategory.isFusion`, the number of isomorphism classes of simple objects of
the full subcategory of `Tilting.quantumGroupCategory C ζ` on the objects with integer weights
is the number of weights of the Weyl alcove that lie in the root lattice. -/
theorem quantumGroupCategory.rank_integerWeight (hC : C.IsSimple)
    (h1 : ¬ C.lacingNumber ∣ orderOf (ζ ^ 2) → C.coxeterNumber ≤ orderOf (ζ ^ 2))
    (h2 : C.lacingNumber ∣ orderOf (ζ ^ 2) →
      C.dualCoxeterNumber ≤ orderOf (ζ ^ 2) / C.lacingNumber) :
    TensorCat.rank (quantumGroupCategory.integerWeight C ζ).FullSubcategory =
      {x : I → ℤ | x ∈ C.alcove (orderOf (ζ ^ 2)) ∧
        x ∈ AddSubgroup.closure (Set.range C.simpleRoot)}.ncard := by
  obtain ⟨e, -⟩ := quantumGroupCategory.exists_equiv_simpleClass_integerWeight C ζ hC h1 h2
  rw [TensorCat.rank, Nat.card_congr e]
  exact Nat.card_coe_set_eq _

end Fusion

end Tilting
