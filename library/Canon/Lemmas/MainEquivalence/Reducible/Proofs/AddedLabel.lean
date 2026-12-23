import Canon.Lemmas.LanglandsSpectral.RK1.Component.Proofs.KernelRigidity
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.PushedClasses
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.Edges
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.RationalPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.PowerParts
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.KernelParts

/-!
# Colours with one more label

The product of a colour with the value of a sheaf at a fixed point is a colour with one more label:
the crystal on the tuples is multiplied with the delta crystal of the point at the new entry.

## Main results

* `SatakeTheory.MainEquivalence.isColour_hoObj_iff`: colours as homology of classes.
* `SatakeTheory.MainEquivalence.IsColour.exists_tensor_value`: values at a fixed point.
* `SatakeTheory.MainEquivalence.IsWeightColour.tensor_value`: weights add.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Opposite SSet Simplicial InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral SatakeTheory.CoarseFunctor
  SatakeTheory.Tori _root_.MainEquivalence

open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {T Z : Prestack k} {κ μ : Type u} [Fintype κ] [Fintype μ] {σ : prod T (schemeDeRham X) ⟶ Z}
  {v : κ → SheafClasses Z}

/-- Colours are the homology of the values of the family along the tuples of points. -/
theorem isColour_hoObj_iff {N : (QCoh (tuplesDeRham X κ) : SSet.{u + 1}) _⦋0⦌}
    {E : (QCoh T : SSet.{u + 1}) _⦋0⦌} :
    IsColour σ v (hoObj N) (hoObj E) ↔ IsPushedClass (prod.fst T (tuplesDeRham X κ))
      (valuesClass σ v * pullbackClass (prod.snd _ _) (sheafClass N)) (sheafClass E) := by
  obtain ⟨x, hx⟩ := exists_sheafClass_eq
    (valuesClass σ v * pullbackClass (prod.snd T (tuplesDeRham X κ)) (sheafClass N))
  obtain ⟨i⟩ := Tori.nonempty_tensorClass_obj_iso
    (a := (underlyingPullback (prod.snd T (tuplesDeRham X κ))).app _ N)
      (hx.trans ((mul_comm _ _).trans (congrArg (· * _) (pullbackClass_sheafClass _ N))))
  rw [← hx, isPushedClass_sheafClass_iff]
  exact exists_isUniversalArrowTo_iff i (Iso.refl _)

/-- **A colour times the value at a fixed point** is a colour with one more label. -/
theorem IsColour.exists_tensor_value [IsProper X.hom] {c : SheafClasses Z}
    {N : qcohHo.obj (op (tuplesDeRham X κ))} {E : qcohHo.obj (op T)} (h : IsColour σ v N E)
    (x : point k ⟶ schemeDeRham X) (e : Option κ ≃ μ) :
    ∃ N', IsColour σ (fun i => (e.symm i).elim c v) N'
      ((tensorClass (pullbackClass (prod.lift (𝟙 T) (toPoint T ≫ x) ≫ σ) c)).obj E) := by
  have := quasicategory_dgAlgebra k
  let w (i : μ) : SheafClasses Z := (e.symm i).elim c v
  let φ (i : κ) : μ := e (some i)
  let ψ (_ : PUnit.{u + 1}) : μ := e none
  have hB : Function.Bijective (Sum.elim φ ψ) := by
    have h : Sum.elim φ ψ = e ∘ (Equiv.optionEquivSumPUnit κ).symm :=
      funext fun i => by cases i <;> rfl
    exact h ▸ e.bijective.comp (Equiv.bijective _)
  have hφ : w ∘ φ = v := funext fun i => by simp [w, φ]
  have hψ : w ∘ ψ = fun _ => c := funext fun i => by simp [w, ψ]
  obtain ⟨z, -, hz, -⟩ := exists_withConstant_entryPoint (ι := PUnit.{u + 1}) x
  obtain ⟨D, hD⟩ := exists_isPushedClass (isUniversallyLeftAdjointable_toTuples X z) 1
  obtain ⟨n, rfl⟩ : ∃ n, hoObj n = N := ⟨N.as.as, rfl⟩
  obtain ⟨a, rfl⟩ : ∃ a, hoObj a = E := ⟨E.as.as, rfl⟩
  let p := prod.lift (𝟙 T) (toPoint T ≫ z)
  let C : SheafClasses (prod T (tuplesDeRham X PUnit.{u + 1})) := valuesClass σ fun _ => c
  let cx := pullbackClass (prod.lift (𝟙 T) (toPoint T ≫ x) ≫ σ) c
  have h₁ := hD.mul_pullback (isUniversallyLeftAdjointable_toTuples X z)
    (leftFibrations_toTuples X z) (isPullback_toPoint_lift (Y := T) z)
      (pullbackClass (prod.fst _ _) (sheafClass a) * C)
  have h₂ := (isColour_hoObj_iff.1 h).mul_pullback
    (isUniversallyLeftAdjointable_prodFst_tuplesDeRham (S := T) X κ)
    (leftFibrations_points_prodFst T _) (isPullback_prodMap_tuplesDiagonal T hB)
    (C * pullbackClass (prod.snd _ _) D)
  have hC : pullbackClass p C = cx := by
    rw [show C = _ from Fintype.prod_unique _, pullbackClass_pullbackClass, ← Category.assoc,
      Prestack.prod.lift_map, Category.id_comp, Category.assoc, hz]
  have h₃ : pullbackClass (toPoint T) 1 * pullbackClass p
      (pullbackClass (prod.fst _ _) (sheafClass a) * C) = sheafClass a * cx := by
    rw [map_one, one_mul, map_mul, hC, pullbackClass_pullbackClass, Prestack.prod.lift_fst,
      RankOne.DerivedPoint.pullbackClass_id_apply]
  rw [h₃] at h₁
  have h₄ : IsPushedClass (prod.fst T _) (pullbackClass (prod.fst _ _) (sheafClass a) *
      (C * pullbackClass (prod.snd _ _) D)) (sheafClass a * cx) := by
    rw [← mul_assoc, mul_comm]
    refine h₁.comp_iff.1 ?_
    rw [Prestack.prod.lift_fst]
    exact isPushedClass_id _
  obtain ⟨m, hm⟩ := exists_sheafClass_eq (pullbackClass (tuplesDiagonal X φ) (sheafClass n) *
    pullbackClass (tuplesDiagonal X ψ) D)
  obtain ⟨b, hb⟩ := exists_sheafClass_eq (sheafClass a * cx)
  obtain ⟨i⟩ := Tori.nonempty_tensorClass_obj_iso hb
  have h₅ : IsColour σ w (hoObj m) (hoObj b) := by
    rw [isColour_hoObj_iff, hm, hb, valuesClass_eq_mul hB, map_mul, pullbackClass_pullbackClass,
      pullbackClass_pullbackClass, mul_mul_mul_comm, hφ, hψ]
    have h₆ := h₂.comp_iff.2 h₄
    rw [Prestack.prod.map_fst, Category.comp_id, map_mul, map_mul, pullbackClass_pullbackClass,
      pullbackClass_pullbackClass, Prestack.prod.map_snd, Prestack.prod.map_snd] at h₆
    exact h₆
  exact ⟨_, (exists_isUniversalArrowTo_iff (Iso.refl _) i).2 h₅⟩

omit [CharZero k] in
/-- The value at a point in terms of the universal local system. -/
theorem lift_comp_universalMap (x : point k ⟶ schemeDeRham X) (Z : Prestack k) :
    prod.lift (𝟙 (localSystems X Z)) (toPoint _ ≫ x) ≫ universalMap X Z = evaluationAt x Z := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  refine congrArg (· ≫ (universalLocalSystem X Z).left) (Limits.pullback.hom_ext ?_ ?_)
  · exact (Limits.pullback.lift_fst _ _ _).trans (Limits.pullback.lift_fst _ _ _).symm
  · exact (Limits.pullback.lift_snd _ _ _).trans (Limits.pullback.lift_snd _ _ _).symm

variable {B : Type u} [CommRing B] [HopfAlgebra k B] {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ}
  {BM : Prestack k} {ηM : classifyingPoints k B ⟶ BM.obj}

/-- **Weights add** under products with the value at a fixed point. -/
theorem IsWeightColour.tensor_value [IsProper X.hom] {d w : ℤ}
    {E : StableHomotopy (isStableCategory_qcoh (localSystems X BM))}
    (h : IsWeightColour X ηM ζ d E) {V : FDComod.{u, u} k B} [Simple V] (hw : HasWeight ζ w V)
    {c : SheafClasses BM} (hc : IsRepresentationClass ηM (degreeZero V) c)
    (x : point k ⟶ schemeDeRham X) :
    IsWeightColour X ηM ζ (d + w) ((tensorClass (pullbackClass (evaluationAt x BM) c)).obj E) := by
  obtain ⟨m, U, u, v, N, hU, rfl, h⟩ := h
  let e : Option (Labels.{u} m) ≃ Labels.{u} (m + 1) :=
    (Equiv.optionCongr Equiv.ulift).trans ((finSuccEquiv (m + 1)).symm.trans Equiv.ulift.symm)
  obtain ⟨N', h'⟩ := h.exists_tensor_value (c := c) x e
  rw [lift_comp_universalMap] at h'
  have h₁ : ∀ o : Option (Labels.{u} m), Simple (o.elim V U) ∧ HasWeight ζ (o.elim w u)
      (o.elim V U) ∧ IsRepresentationClass ηM (degreeZero (o.elim V U)) (o.elim c v) :=
    Option.forall.2 ⟨⟨‹_›, hw, hc⟩, hU⟩
  refine ⟨m + 1, fun i => (e.symm i).elim V U, fun i => (e.symm i).elim w u, _, N',
    fun i => h₁ (e.symm i), ?_, h'⟩
  rw [e.symm.sum_comp fun i => i.elim w u, Fintype.sum_option, add_comm]
  rfl

end SatakeTheory.MainEquivalence
