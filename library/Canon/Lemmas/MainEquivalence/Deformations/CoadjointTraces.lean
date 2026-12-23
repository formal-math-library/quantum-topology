import Canon.Lemmas.Comodule.Covectors
import Canon.Lemmas.MainEquivalence.ConstantRank.TensorOperators
import Canon.Lemmas.MainEquivalence.Deformations.FiltrationTraces
import Canon.Lemmas.MainEquivalence.Deformations.UniversalDerivation
import Canon.Lemmas.MainEquivalence.LeviTwist.OppositeRadical

/-!
# Traces see the sections of the coadjoint representation

Let `V` be a faithful representation of a connected reductive group.  By the trace form of `V` the
linear forms on the Lie algebra act on `V`.  For a braided functor `W` on the representations, a
section of `W` of the coadjoint representation gives an operator on `W V`, and the trace of this
operator, followed by the universal derivation, is the section.

## Main definitions and results

* `SatakeTheory.MainEquivalence.partialTrace`: the trace over one factor.
* `SatakeTheory.MainEquivalence.apply_partialTrace`: its values for representations.
* `SatakeTheory.MainEquivalence.NaturalDerivation.IsUniversal.exists_coefficientTrace_eq`: sections of
  the coadjoint representation as traces.
-/

universe v₁ u₁ u

open CategoryTheory Category MonoidalCategory HopfAlgebra FDComod Functor.LaxMonoidal
  Functor.OplaxMonoidal
open _root_.MainEquivalence.LeviTwist (lieAction_dual_apply)
open scoped TensorProduct

noncomputable section

namespace SatakeTheory.MainEquivalence

section PartialTrace

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] {N V E L : C} (V' : C)
  [ExactPairing V V']

/-- The trace over `V` of a map `N ⊗ V ⟶ V ⊗ E`. -/
def partialTrace (u : N ⊗ V ⟶ V ⊗ E) : N ⟶ E :=
  (ρ_ N).inv ≫ N ◁ η_ V V' ≫ (α_ N V V').inv ≫ u ▷ V' ≫ (β_ (V ⊗ E) V').hom ≫
    (α_ V' V E).inv ≫ ε_ V V' ▷ E ≫ (λ_ E).hom

/-- The trace of the map that a vector of `N` gives. -/
theorem coefficientTrace_comp_partialTrace (s : 𝟙_ C ⟶ N) (u : N ⊗ V ⟶ V ⊗ E) :
    coefficientTrace V' ((λ_ V).inv ≫ s ▷ V ≫ u) = s ≫ partialTrace V' u := by
  have h : s ≫ (ρ_ N).inv ≫ N ◁ η_ V V' ≫ (α_ N V V').inv =
      η_ V V' ≫ (λ_ V).inv ▷ V' ≫ (s ▷ V) ▷ V' := by
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left,
      ← unitors_inv_equal]
    simp
  rw [partialTrace, reassoc_of% h, coefficientTrace, comp_whiskerRight, comp_whiskerRight, assoc,
    assoc]

/-- Maps of the coefficients. -/
theorem partialTrace_comp_whiskerLeft (u : N ⊗ V ⟶ V ⊗ E) (a : E ⟶ L) :
    partialTrace V' (u ≫ V ◁ a) = partialTrace V' u ≫ a := by
  simp only [partialTrace, comp_whiskerRight, assoc]
  rw [BraidedCategory.braiding_naturality_left_assoc, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc, MonoidalCategory.leftUnitor_naturality]

/-- Braided functors keep partial traces. -/
theorem map_partialTrace {D : Type*} [Category* D] [MonoidalCategory D] [BraidedCategory D]
    (W : C ⥤ D) [W.Braided] (u : N ⊗ V ⟶ V ⊗ E) :
    letI := Functor.Monoidal.mapExactPairing W V V'
    W.map (partialTrace V' u) = partialTrace (W.obj V') (μ W N V ≫ W.map u ≫ δ W V E) := by
  let := Functor.Monoidal.mapExactPairing W V V'
  have h₁ : η_ (W.obj V) (W.obj V') = ε W ≫ W.map (η_ V V') ≫ δ W V V' := rfl
  have h₂ : ε_ (W.obj V) (W.obj V') = μ W V' V ≫ W.map (ε_ V V') ≫ η W := rfl
  simp only [partialTrace, h₁, h₂, Functor.map_comp, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_leftUnitor, Functor.Monoidal.map_rightUnitor_inv, Functor.map_braiding,
    assoc, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Functor.Monoidal.μ_δ_assoc]
  rw [BraidedCategory.braiding_naturality_left_assoc (δ W V E)]

/-- **The trace of the map of a section** comes from the trace over the representation. -/
theorem coefficientTrace_sectionMap {D : Type*} [Category* D] [MonoidalCategory D]
    [BraidedCategory D] (W : C ⥤ D) [W.Braided] {M : C} {L : D} (s : 𝟙_ D ⟶ W.obj N)
    (t : N ⊗ V ⟶ M) (h : M ⟶ V ⊗ E) (a : W.obj E ⟶ L) (Y : D) [ExactPairing (W.obj V) Y] :
    coefficientTrace Y (sectionMap s t ≫ withCoefficients W h a) =
      s ≫ W.map (partialTrace V' (t ≫ h)) ≫ a := by
  let := Functor.Monoidal.mapExactPairing W V V'
  have h₁ : sectionMap s t ≫ withCoefficients W h a = (λ_ (W.obj V)).inv ≫ s ▷ W.obj V ≫
      (μ W N V ≫ W.map (t ≫ h) ≫ δ W V E) ≫ W.obj V ◁ a := by
    simp [sectionMap, withCoefficients]
  refine (coefficientTrace_eq_of_iso Y (W.obj V') (Iso.refl _)
    (g := sectionMap s t ≫ withCoefficients W h a) (by simp)).trans ?_
  rw [h₁, coefficientTrace_comp_partialTrace, partialTrace_comp_whiskerLeft, ← map_partialTrace]

end PartialTrace

section Comodules

variable {k A : Type*} [Field k] [CommRing A] [HopfAlgebra k A] {N V E : FDComod k A}
  (V' : FDComod k A) [ExactPairing V V']

/-- The values of linear forms at the trace over `V` of a map of representations. -/
theorem apply_partialTrace (u : N ⊗ V ⟶ V ⊗ E) (φ : Module.Dual k E) (n : N) :
    φ (Hom.toLinearMap (partialTrace V' u) n) = LinearMap.trace k V
      ((TensorProduct.rid k V).toLinearMap ∘ₗ φ.lTensor V ∘ₗ Hom.toLinearMap u ∘ₗ
        TensorProduct.mk k N V n) := by
  let T : V →ₗ[k] V := (TensorProduct.rid k V).toLinearMap ∘ₗ φ.lTensor V ∘ₗ Hom.toLinearMap u ∘ₗ
    TensorProduct.mk k N V n
  let Φ : V ⊗[k] V' →ₗ[k] V →ₗ[k] V := dualTensorHom k V V ∘ₗ
    (evalForm V V').rTensor V ∘ₗ (TensorProduct.comm k V V').toLinearMap
  let c : V ⊗[k] V' := Hom.toLinearMap (η_ V V') (1 : k)
  have h₁ : Φ c = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    have h : (Hom.toLinearMap (ε_ V V')).lTensor V
        (TensorProduct.assoc k _ _ _ (c ⊗ₜ[k] x)) = ((1 : k) • x) ⊗ₜ[k] (1 : k) :=
      congrArg (fun f => Hom.toLinearMap f ((1 : k) ⊗ₜ[k] x))
        (ExactPairing.evaluation_coevaluation V V')
    refine Eq.trans ?_ ((congrArg (TensorProduct.rid k V) h).trans (by simp))
    generalize c = c
    induction c using TensorProduct.induction_on with
    | zero => simp
    | tmul v y => rfl
    | add a b ha hb => rw [map_add, LinearMap.add_apply, ha, hb, TensorProduct.add_tmul, map_add,
        map_add, map_add]
  have h₂ (c : V ⊗[k] V') : LinearMap.trace k V (T ∘ₗ Φ c) = φ (TensorProduct.lid k E
      ((Hom.toLinearMap (ε_ V V')).rTensor E ((TensorProduct.assoc k V' V E).symm
        (TensorProduct.comm k _ V' ((Hom.toLinearMap u).rTensor V'
          ((TensorProduct.assoc k N V V').symm (n ⊗ₜ[k] c))))))) := by
    induction c using TensorProduct.induction_on with
    | zero => simp
    | tmul v y =>
      have h₃ : T ∘ₗ Φ (v ⊗ₜ[k] y) = (evalForm V V' y).smulRight (T v) :=
        LinearMap.ext fun x => map_smul T _ _
      have h₄ (z : V ⊗[k] E) : evalForm V V' y (TensorProduct.rid k V (φ.lTensor V z)) =
          φ (TensorProduct.lid k E ((Hom.toLinearMap (ε_ V V')).rTensor E
            ((TensorProduct.assoc k V' V E).symm (y ⊗ₜ[k] z)))) := by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul x e =>
          refine (map_smul (evalForm V V' y) (φ e) x).trans ((mul_comm _ _).trans ?_)
          exact (map_smul φ (evalForm V V' y x) e).symm
        | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, TensorProduct.tmul_add, map_add,
            map_add, map_add, map_add]
      rw [h₃, LinearMap.trace_smulRight]
      exact h₄ _
    | add a b ha hb =>
      rw [map_add, LinearMap.comp_add, map_add, ha, hb, TensorProduct.tmul_add]
      simp only [map_add]
  refine Eq.trans ?_ ((h₂ c).symm.trans (congrArg (fun f => LinearMap.trace k V (T ∘ₗ f)) h₁))
  rfl

end Comodules

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] lieActionLieRingModule lieActionLieModule

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]

/-- A non-degenerate invariant form on the Lie algebra makes the adjoint representation the
coadjoint one. -/
theorem exists_iso_coadjointComodule {B : LinearMap.BilinForm k (PointDerivation k H)}
    (hB : Function.Injective B)
    (hB' : ∀ x y z : PointDerivation k H, B ⁅x, y⁆ z = -B y ⁅x, z⁆) :
    ∃ f : adjointComodule k H ≅ coadjointComodule k H, ∀ ξ, Hom.toLinearMap f.hom ξ = B ξ := by
  have : Module.Finite k (PointDerivation k H) := (adjointComodule k H).isFinite
  let κ : PointDerivation k H ≃ₗ[k] Module.Dual k (PointDerivation k H) := .ofBijective B
    ⟨hB, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).1 hB⟩
  exact ⟨isoOfLinearEquiv (N := coadjointComodule k H) κ
    (mem_homSubmodule_of_forall_lieAction fun ξ η ↦ LinearMap.ext fun ζ ↦
      (congrArg (fun x ↦ B x ζ) (lieAction_adjointComodule ξ η)).trans ((hB' ξ η ζ).trans
        ((congrArg (fun x ↦ -B η x) (lieAction_adjointComodule ξ ζ).symm).trans
          (lieAction_dual_apply (adjointComodule k H) ξ (B η) ζ).symm))), fun _ => rfl⟩

/-- **Traces see the sections of the coadjoint representation**: for one representation the trace of
the map of a section, followed by the universal derivation, is the section. -/
theorem NaturalDerivation.IsUniversal.exists_coefficientTrace_eq (hH : IsReductive k H)
    {w : NaturalDerivation (𝟭 (FDComod.{u, u} k H)) (coadjointComodule k H)} (hw : w.IsUniversal) :
    ∃ (V : FDComod.{u, u} k H) (t : coadjointComodule k H ⊗ V ⟶ V),
      ∀ {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
        (W : FDComod.{u, u} k H ⥤ C) [W.Braided] {L : C}
        (κ : W.obj (coadjointComodule k H) ⟶ L) (s : 𝟙_ C ⟶ W.obj (coadjointComodule k H)) (Y : C)
        [ExactPairing (W.obj V) Y],
        coefficientTrace Y (sectionMap s t ≫ withCoefficients W (w.app V) κ) = s ≫ κ := by
  obtain ⟨V, hV⟩ := exists_comodule_adjoin_coeffSpan_eq_top (k := k) (H := H)
  obtain ⟨X, _, _, _, φ, hφ, hmax⟩ := exists_minimal_isTorus_ker (k := k) (H := H)
  let B := LieModule.traceForm k (PointDerivation k H) V
  obtain ⟨f, hf⟩ := exists_iso_coadjointComodule (B := B)
    ((injective_iff_map_eq_zero _).2 fun ξ hξ ↦ hH.eq_zero_of_forall_traceForm hφ hV
      (fun _ ↦ hH.mem_range_torusLieHom_of_forall_lie_eq_zero hφ hmax) (LinearMap.congr_fun hξ))
    fun x y z => by
      rw [← lie_skew, map_neg, LinearMap.neg_apply, LieModule.traceForm_apply_lie_apply]
  let t : coadjointComodule k H ⊗ V ⟶ V := f.inv ▷ V ≫ adjointAction V
  obtain ⟨V', ⟨_⟩⟩ : ∃ V', Nonempty (ExactPairing V V') :=
    let ⟨h⟩ := FDComod.nonempty_hasRightDual V
    ⟨h.rightDual, ⟨h.exact⟩⟩
  have ht : partialTrace V' (t ≫ w.app V) = 𝟙 _ := by
    refine hom_ext (LinearMap.ext fun l => LinearMap.ext fun ζ => ?_)
    obtain ⟨ξ, rfl⟩ : ∃ ξ : PointDerivation k H, Hom.toLinearMap f.hom ξ = l :=
      ⟨Hom.toLinearMap f.inv l, LinearMap.congr_fun (congrArg Hom.toLinearMap f.inv_hom_id) l⟩
    refine (apply_partialTrace V' (t ≫ w.app V) (Module.Dual.eval k _ ζ)
      (Hom.toLinearMap f.hom ξ)).trans ?_
    have h : Hom.toLinearMap f.inv (Hom.toLinearMap f.hom ξ) = ξ :=
      LinearMap.congr_fun (congrArg Hom.toLinearMap f.hom_inv_id) ξ
    refine Eq.trans (congrArg (LinearMap.trace k V) (LinearMap.ext fun v => (hw V ζ _).trans ?_))
      ((LieModule.traceForm_comm k (PointDerivation k H) V ζ ξ).trans
        (LinearMap.congr_fun (hf ξ) ζ).symm)
    exact congrArg (fun x => V.lieAction ζ (V.lieAction x v)) h
  refine ⟨V, t, fun {C} _ _ _ W _ {L} κ s Y _ => ?_⟩
  exact (coefficientTrace_sectionMap V' W s t (w.app V) κ Y).trans
    (by rw [ht, W.map_id, id_comp])

end SatakeTheory.MainEquivalence
