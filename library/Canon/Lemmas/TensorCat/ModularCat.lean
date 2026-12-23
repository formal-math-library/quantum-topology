/-
Modular categories as data and the equivalence of modular categories with square roots of
their anomalies: first properties.
-/
import Canon.Lemmas.TensorCat.UnitFactor.Equivalence
import Canon.Lemmas.TensorCat.UnitFactor.SimpleUnit
import Canon.TensorCat.ModularCat

/-!
# Modular categories as data: first properties

* A modular category with a simple unit object is a `TensorCat.ModularCat`
  (`TensorCat.ModularCat.ofIsModular`).
* In a modular category two factors with isomorphic underlying objects are equal
  (`TensorCat.ModularCat.unitFactor_eq_of_iso`), so that the factor matching a given one under
  an equivalence is unique.
* The equivalence of modular categories with a square root of the anomaly in each factor is
  reflexive, symmetric and transitive (`TensorCat.AnomalyRootedModularCat.IsEquivalent.refl`,
  `symm`, `trans`); it implies ribbon equivalence of the underlying categories
  (`TensorCat.AnomalyRootedModularCat.IsEquivalent.isRibbonEquivalent`), the anomalies of
  matching factors agree, and equivalent pairs have the same set of square roots
  (`TensorCat.AnomalyRootedModularCat.IsEquivalent.range_root_eq`).
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v v₁ v₂ v₃ u u₁ u₂ u₃

namespace ModularCat

variable {k : Type w} [Field k] [IsAlgClosed k]

/-- The underlying category of a modular category is a multifusion category. -/
theorem isMultifusion (C : ModularCat.{w, v, u} k) : IsMultifusion k C.carrier :=
  C.isMultimodular.1

/-- The twist of a modular category is a ribbon structure. -/
theorem isRibbon (C : ModularCat.{w, v, u} k) : IsRibbon C.twist :=
  C.isMultimodular.2.1

/-- The twist of a modular category satisfies the balancing axiom. -/
theorem isTwist (C : ModularCat.{w, v, u} k) : IsTwist C.twist :=
  C.isRibbon.1

/-- The unit object of a modular category is a direct sum of finitely many simple objects. -/
theorem exists_bicone_simple_unit (C : ModularCat.{w, v, u} k) :
    ∃ (n : ℕ) (T : Fin n → C.carrier) (b : Bicone T),
      (∀ i, Simple (T i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (𝟙_ C.carrier ≅ b.pt) :=
  have := C.isMultifusion
  exists_bicone_simple k _

/-- In a modular category two factors whose underlying objects are isomorphic are equal. -/
theorem unitFactor_eq_of_iso (C : ModularCat.{w, v, u} k) {s s' : UnitFactor C.carrier}
    (e : (s.subobject : C.carrier) ≅ (s'.subobject : C.carrier)) : s = s' :=
  have := C.isMultifusion
  have := IsLocallyFinite.hasKernels k C.carrier
  UnitFactor.eq_of_iso C.exists_bicone_simple_unit e

variable (k) in
/-- A modular category with a simple unit object, as a modular category whose unit object
need not be simple. -/
def ofIsModular {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) :
    ModularCat.{w, v, u} k where
  carrier := C
  twist := θ
  isMultimodular := h.isMultimodular

/-- Under a braided tensor equivalence of modular categories that preserves the twists,
matching factors have the same anomaly. -/
theorem anomaly_eq_of_iso {C : ModularCat.{w, v₁, u₁} k} {D : ModularCat.{w, v₂, u₂} k}
    (F : C.carrier ⥤ D.carrier) [F.Braided] (hF : IsTensorFunctor k F) [F.IsEquivalence]
    (hθ : PreservesTwist F C.twist D.twist) {s : UnitFactor C.carrier}
    {s' : UnitFactor D.carrier} (e : F.obj (s.subobject : C.carrier) ≅ (s'.subobject : D.carrier)) :
    s'.anomaly k D.twist = s.anomaly k C.twist := by
  have := hF.additive
  have := hF.linear
  have := D.isMultifusion
  have := IsLocallyFinite.hasKernels k D.carrier
  rw [UnitFactor.eq_map_of_iso F D.exists_bicone_simple_unit s e, UnitFactor.anomaly_map k F hθ]

end ModularCat

namespace AnomalyRootedModularCat

variable {k : Type w} [Field k] [IsAlgClosed k]

/-- Every modular category with square roots of its anomalies is equivalent to itself. -/
theorem IsEquivalent.refl (P : AnomalyRootedModularCat.{w, v, u} k) : P.IsEquivalent P :=
  ⟨𝟭 P.carrier, inferInstance, IsTensorFunctor.id k P.carrier, inferInstance,
    PreservesTwist.id P.twist, fun _ _ ⟨e⟩ =>
      congrArg P.root (P.toModularCat.unitFactor_eq_of_iso e)⟩

/-- The equivalence of modular categories with square roots of their anomalies is symmetric. -/
theorem IsEquivalent.symm {P : AnomalyRootedModularCat.{w, v₁, u₁} k}
    {Q : AnomalyRootedModularCat.{w, v₂, u₂} k} (h : P.IsEquivalent Q) : Q.IsEquivalent P := by
  obtain ⟨F, hB, hF, hE, hθ, hroot⟩ := h
  let e := F.asEquivalence
  have : e.functor.Additive := hF.additive
  have : e.functor.Linear k := hF.linear
  let _ : e.functor.Braided := hB
  let _ := inverseBraided e
  refine ⟨e.inverse, inferInstance, IsTensorFunctor.of_isEquivalence e.inverse, inferInstance,
    PreservesTwist.inverse e hθ, fun s' s ⟨f⟩ => (hroot s s' ⟨?_⟩).symm⟩
  exact F.mapIso f.symm ≪≫ e.counitIso.app _

/-- An equivalence of modular categories with square roots of their anomalies is a ribbon
equivalence of the underlying categories. -/
theorem IsEquivalent.isRibbonEquivalent {P : AnomalyRootedModularCat.{w, v₁, u₁} k}
    {Q : AnomalyRootedModularCat.{w, v₂, u₂} k} (h : P.IsEquivalent Q) :
    IsRibbonEquivalent k P.twist Q.twist := by
  obtain ⟨F, hB, hF, hE, hθ, -⟩ := h
  exact ⟨P.toModularCat.isRibbon, Q.toModularCat.isRibbon, F, hB, hF, hE, hθ⟩

/-- The equivalence of modular categories with square roots of their anomalies is
transitive. -/
theorem IsEquivalent.trans {P : AnomalyRootedModularCat.{w, v, u₁} k}
    {Q : AnomalyRootedModularCat.{w, v, u₂} k} {R : AnomalyRootedModularCat.{w, v, u₃} k}
    (h₁ : P.IsEquivalent Q) (h₂ : Q.IsEquivalent R) : P.IsEquivalent R := by
  obtain ⟨F, hB, hF, hE, hθ, hroot⟩ := h₁
  obtain ⟨G, hB', hG, hE', hθ', hroot'⟩ := h₂
  refine ⟨F ⋙ G, inferInstance, hF.comp hG, inferInstance, PreservesTwist.comp hθ hθ',
    fun s s'' ⟨f⟩ => ?_⟩
  exact (hroot s (UnitFactor.map F s) ⟨(UnitFactor.mapIso F s).symm⟩).trans
    (hroot' (UnitFactor.map F s) s'' ⟨G.mapIso (UnitFactor.mapIso F s) ≪≫ f⟩)

/-- Every square root of an anomaly of a modular category is one of every equivalent one. -/
theorem IsEquivalent.range_root_subset {P : AnomalyRootedModularCat.{w, v₁, u₁} k}
    {Q : AnomalyRootedModularCat.{w, v₂, u₂} k} (h : P.IsEquivalent Q) :
    Set.range P.root ⊆ Set.range Q.root := by
  obtain ⟨F, hB, hF, hE, hθ, hroot⟩ := h
  rintro _ ⟨s, rfl⟩
  exact ⟨UnitFactor.map F s, (hroot s _ ⟨(UnitFactor.mapIso F s).symm⟩).symm⟩

/-- Equivalent modular categories with square roots of their anomalies have the same set of
square roots. -/
theorem IsEquivalent.range_root_eq {P : AnomalyRootedModularCat.{w, v₁, u₁} k}
    {Q : AnomalyRootedModularCat.{w, v₂, u₂} k} (h : P.IsEquivalent Q) :
    Set.range P.root = Set.range Q.root :=
  Set.Subset.antisymm h.range_root_subset h.symm.range_root_subset

/-- Every Gauss sum of a factor of a modular category is one of every equivalent one. -/
theorem IsEquivalent.range_gaussSum_subset {P : AnomalyRootedModularCat.{w, v₁, u₁} k}
    {Q : AnomalyRootedModularCat.{w, v₂, u₂} k} (h : P.IsEquivalent Q) (ε : ℤˣ) :
    (Set.range fun s : UnitFactor P.carrier => s.gaussSum k P.twist ε) ⊆
      Set.range fun s : UnitFactor Q.carrier => s.gaussSum k Q.twist ε := by
  obtain ⟨F, hB, hF, hE, hθ, -⟩ := h
  have := hF.additive
  have := hF.linear
  rintro _ ⟨s, rfl⟩
  exact ⟨UnitFactor.map F s, UnitFactor.gaussSum_map k F hθ s ε⟩

/-- Equivalent modular categories with square roots of their anomalies have the same Gauss
sums of factors. -/
theorem IsEquivalent.range_gaussSum_eq {P : AnomalyRootedModularCat.{w, v₁, u₁} k}
    {Q : AnomalyRootedModularCat.{w, v₂, u₂} k} (h : P.IsEquivalent Q) (ε : ℤˣ) :
    (Set.range fun s : UnitFactor P.carrier => s.gaussSum k P.twist ε) =
      Set.range fun s : UnitFactor Q.carrier => s.gaussSum k Q.twist ε :=
  Set.Subset.antisymm (h.range_gaussSum_subset ε) (h.symm.range_gaussSum_subset ε)

/-- When both unit objects are simple, two modular categories with a square root of the
anomaly are equivalent exactly when they are ribbon equivalent and the two square roots are
equal. -/
theorem isEquivalent_iff_of_simple_unit (P : AnomalyRootedModularCat.{w, v₁, u₁} k)
    (Q : AnomalyRootedModularCat.{w, v₂, u₂} k) [Simple (𝟙_ P.carrier)]
    [Simple (𝟙_ Q.carrier)] :
    P.IsEquivalent Q ↔
      IsRibbonEquivalent k P.twist Q.twist ∧
        P.root (UnitFactor.unit P.carrier) = Q.root (UnitFactor.unit Q.carrier) := by
  constructor
  · intro h
    refine ⟨h.isRibbonEquivalent, ?_⟩
    obtain ⟨F, hB, hF, hE, hθ, hroot⟩ := h
    exact hroot _ _ ⟨F.mapIso (UnitFactor.ofMonoIso (𝟙 (𝟙_ P.carrier))) ≪≫
      (Functor.Monoidal.εIso F).symm ≪≫ (UnitFactor.ofMonoIso (𝟙 (𝟙_ Q.carrier))).symm⟩
  · rintro ⟨⟨-, -, F, hB, hF, hE, hθ⟩, hroot⟩
    refine ⟨F, hB, hF, hE, hθ, fun s s' _ => ?_⟩
    rw [s.eq_unit, s'.eq_unit, hroot]

/-- Over an algebraically closed field every modular category carries a square root of the
anomaly in each factor. -/
theorem exists_toModularCat_eq (C : ModularCat.{w, v, u} k) :
    ∃ P : AnomalyRootedModularCat.{w, v, u} k, P.toModularCat = C :=
  ⟨{ C with
      root := fun s => (IsAlgClosed.exists_pow_nat_eq (s.anomaly k C.twist) two_pos).choose
      root_sq := fun s =>
        (IsAlgClosed.exists_pow_nat_eq (s.anomaly k C.twist) two_pos).choose_spec }, rfl⟩

end AnomalyRootedModularCat

end TensorCat
