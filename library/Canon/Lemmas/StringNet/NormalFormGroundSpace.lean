/-
The ground space of the Levin–Wen model for string nets in normal form.
-/
import Canon.CombinatorialMap.Surface
import Canon.Lemmas.StringNet.Transition
import Canon.Lemmas.StringNet.TransitionConnect
import Canon.StringNet.Cylinder
import Canon.StringNet.DualGraphMap
import Canon.StringNet.Loop
import Canon.StringNet.Plaquette
import Canon.StringNet.Transition
import Canon.TensorCat.SphericalFusion

/-!
# The ground space theorem for graphs in normal form

Kirillov's Theorem 3.9, Lemmas 5.2–5.4 and Theorem 5.1 for the presentations of his Lemmas 5.5
and 3.7: string nets in normal form on the graph dual to a combinatorial map
(`StringNet.space`, `StringNet.closedSpace`). The theorem on string nets of a surface,
`StringNet.bijective_dualGraphMap_and_groundSpace_and_comp_cylinderOperator`, is drawn from
this one in `Canon.StringNet.Proofs` through the comparison of these presentations with the spaces
of all coloured graphs.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat

/-- The ground space of the Levin–Wen model for string nets in normal form: the map from the
state space is bijective, the operators `B_p` are commuting idempotents whose product is the
state sum of the cylinder and whose common fixed vectors map bijectively to the space of the
closed surface, and the maps to the closed spaces are compatible with every sequence of moves. -/
theorem normalForm_groundSpace
    {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
    [IsSphericalFusion k C]
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      ∀ i, r (SimpleClass.dual k i) = r i})
    (Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
      ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out})
    {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F)
    (o : {o : D → Bool // ∀ x, o (M.flip x) = !o x}) (base : F → D)
    (hbase : ∀ f, M.face (base f) = f) :
    Function.Bijective (puncturedDualGraphMap k (C := C) M o ⟨base, hbase⟩ r) ∧
    ((∀ p, IsIdempotentElem (plaquette k (C := C) M o base p)) ∧
      (∀ p q, Commute (plaquette k (C := C) M o base p) (plaquette k M o base q)) ∧
      (∀ L : List V, L.Nodup → (∀ p, p ∈ L) →
        puncturedDualGraphMap k (C := C) M o ⟨base, hbase⟩ r ∘ₗ
            cylinderStateSum k M o ⟨base, hbase⟩ r =
          (L.map (plaquette k M o base)).prod ∘ₗ
              puncturedDualGraphMap k (C := C) M o ⟨base, hbase⟩ r) ∧
      ⨅ p, LinearMap.ker (plaquette k (C := C) M o base p - 1) =
        (LinearMap.range (cylinderStateSum k M o ⟨base, hbase⟩ r)).map
          (puncturedDualGraphMap k (C := C) M o ⟨base, hbase⟩ r)) ∧
    Function.Bijective (toClosed k C M o base ∘ₗ
      (⨅ p, LinearMap.ker (plaquette k (C := C) M o base p - 1)).subtype) ∧
    (Dg.1⁻¹ ^ Nat.card V • dualGraphMap k (C := C) M o ⟨base, hbase⟩ r) ∘ₗ
        cylinderStateSum k M o ⟨base, hbase⟩ r =
      Dg.1⁻¹ ^ Nat.card V • dualGraphMap k (C := C) M o ⟨base, hbase⟩ r ∧
    ∀ {D' V' E' F' : Type t} [Finite D'] (M' : CombinatorialMapB D' V' E' F')
      (o' : {o : D' → Bool // ∀ x, o (M'.flip x) = !o x}) (base' : F' → D')
      (hbase' : ∀ f, M'.face (base' f) = f),
      (Nonempty D → M.HaveHomeomorphicSurfaces M' → ∃ f R,
        IsTransition k (C := C) r Dg M o ⟨base, hbase⟩ M' o' ⟨base', hbase'⟩ f R) ∧
      ∀ (f : stateSpace k C M o ⟨base, hbase⟩ →ₗ[k] stateSpace k C M' o' ⟨base', hbase'⟩)
        (R : space k C M o base → space k C M' o' base' → Prop),
      IsTransition k r Dg M o ⟨base, hbase⟩ M' o' ⟨base', hbase'⟩ f R →
        (∀ a, ∃ b, R a b) ∧
        (∀ g, IsTransition k r Dg M o ⟨base, hbase⟩ M' o' ⟨base', hbase'⟩ g R → g = f) ∧
        ∃ T : closedSpace k C M o base ≃ₗ[k] closedSpace k C M' o' base',
          (∀ a b, R a b → T (toClosed k C M o base a) = toClosed k C M' o' base' b) ∧
          (∀ T' : closedSpace k C M o base ≃ₗ[k] closedSpace k C M' o' base',
            (∀ a b, R a b → T' (toClosed k C M o base a) = toClosed k C M' o' base' b) → T' = T) ∧
          (Dg.1⁻¹ ^ Nat.card V' • dualGraphMap k (C := C) M' o' ⟨base', hbase'⟩ r) ∘ₗ f =
            T.toLinearMap ∘ₗ
                (Dg.1⁻¹ ^ Nat.card V • dualGraphMap k (C := C) M o ⟨base, hbase⟩ r) := by
  have hr2 : ∀ i, r.1 i ^ 2 = PivotalCategoryB.scalarDim k i.out := fun i =>
    sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)
  have hr0 : ∀ i, r.1 i ≠ 0 := fun i => ne_zero_of_sq_smul_id_eq_dim k (r.2.1 i)
  refine ⟨bijective_weightedDualGraphMap k M o base hbase r.1 hr0,
    ⟨isIdempotentElem_plaquette k M o base hbase, commute_plaquette k M o base,
      fun L hL hmem => weightedDualGraphMap_comp_weightedCylinderSum_eq_list_prod_plaquette_comp k M
        o base hbase r.1 hr2 L hL hmem,
      (map_range_weightedCylinderSum k M o base hbase r.1 hr2).symm⟩,
    bijective_toClosed_comp_subtype_plaquette k C M o base hbase, ?_, ?_⟩
  · rw [LinearMap.smul_comp, dualGraphMap, LinearMap.comp_assoc]
    exact congrArg _ (toClosed_comp_weightedDualGraphMap_comp_weightedCylinderSum k M o base hbase
        r.1 hr2)
  · intro D' V' E' F' _ M' o' base' hbase'
    refine ⟨fun ⟨d⟩ h =>
      exists_isTransition_of_haveHomeomorphicSurfaces k r Dg d h o o' ⟨base, hbase⟩
        ⟨base', hbase'⟩,
      fun f R h => ⟨h.exists_rel k r Dg M o ⟨base, hbase⟩,
        fun g hg => hg.eq k r Dg M o ⟨base, hbase⟩ h, ?_⟩⟩
    obtain ⟨T, hT, hρ⟩ := h.exists_linearEquiv k r Dg M o ⟨base, hbase⟩
    refine ⟨T, hT, fun T' hT' => LinearEquiv.ext fun z => ?_, hρ⟩
    obtain ⟨a, rfl⟩ : ∃ a, toClosed k C M o base a = z := Submodule.mkQ_surjective _ z
    obtain ⟨b, hb⟩ := h.exists_rel k r Dg M o ⟨base, hbase⟩ a
    rw [hT a b hb, hT' a b hb]

end StringNet
