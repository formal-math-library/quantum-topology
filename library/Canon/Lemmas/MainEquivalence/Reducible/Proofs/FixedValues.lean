import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ClassData
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.AddedLabel
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.TensorSummands

/-!
# Values at a fixed point as integrals

The value of a sheaf at a fixed point of the curve is an integral over one moving point, and the
product of an integral of values at moving points with it is an integral with one more moving point.
For a product of two groups the values are exterior products of representations.

## Main results

* `SatakeTheory.MainEquivalence.exists_isPushedClass_value`: the value at a fixed point.
* `SatakeTheory.MainEquivalence.IsPushedClass.exists_mul_value`: products with it.
* `SatakeTheory.MainEquivalence.exists_isPushedClass_tensorPow`: exterior products of representations.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite SSet Simplicial DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsStatement LanglandsSpectral SatakeTheory
  LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor SatakeTheory.Tori _root_.MainEquivalence BraidRep
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Values

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {T Z : Prestack k} {σ : prod T (schemeDeRham X) ⟶ Z} (x : point k ⟶ schemeDeRham X)

/-- **The value at a fixed point** is the homology of the values at one moving point. -/
theorem exists_isPushedClass_value (c : SheafClasses Z) (ι : Type u) [Fintype ι]
    [Unique ι] :
    ∃ d, IsPushedClass (prod.fst T (tuplesDeRham X ι)) (valuesClass σ (fun _ : ι => c) *
      pullbackClass (prod.snd _ _) d) (pullbackClass (prod.lift (𝟙 T) (toPoint T ≫ x) ≫ σ) c) := by
  obtain ⟨z, -, hz, -⟩ := exists_withConstant_entryPoint (ι := ι) x
  obtain ⟨D, hD⟩ := exists_isPushedClass (isUniversallyLeftAdjointable_toTuples X z) 1
  let C := valuesClass σ fun _ : ι => c
  have h := hD.mul_pullback (isUniversallyLeftAdjointable_toTuples X z)
    (leftFibrations_toTuples X z) (isPullback_toPoint_lift (Y := T) z) C
  have hC : pullbackClass (prod.lift (𝟙 T) (toPoint T ≫ z)) C =
      pullbackClass (prod.lift (𝟙 T) (toPoint T ≫ x) ≫ σ) c := by
    rw [show C = _ from Fintype.prod_unique _, pullbackClass_pullbackClass, ← Category.assoc,
      Prestack.prod.lift_map, Category.id_comp, Category.assoc, hz]
  rw [map_one, one_mul, hC, mul_comm] at h
  refine ⟨D, h.comp_iff.1 ?_⟩
  rw [Prestack.prod.lift_fst]
  exact isPushedClass_id _

/-- **Values at a fixed point** are one more label. -/
theorem IsPushedClass.exists_mul_value {κ μ : Type u} [Fintype κ] [Fintype μ]
    {v : κ → SheafClasses Z} {d : SheafClasses (tuplesDeRham X κ)} {a : SheafClasses T}
    (h : IsPushedClass (prod.fst T (tuplesDeRham X κ))
      (valuesClass σ v * pullbackClass (prod.snd _ _) d) a) (c : SheafClasses Z)
    (e : Option κ ≃ μ) :
    ∃ d', IsPushedClass (prod.fst T (tuplesDeRham X μ)) (valuesClass σ
      (fun i => (e.symm i).elim c v) * pullbackClass (prod.snd _ _) d')
        (a * pullbackClass (prod.lift (𝟙 T) (toPoint T ≫ x) ≫ σ) c) := by
  obtain ⟨n, rfl⟩ := exists_sheafClass_eq d
  obtain ⟨y, rfl⟩ := exists_sheafClass_eq a
  obtain ⟨N', h'⟩ := (isColour_hoObj_iff.2 h).exists_tensor_value x e (c := c)
  obtain ⟨b, hb⟩ := exists_sheafClass_eq (sheafClass y *
    pullbackClass (prod.lift (𝟙 T) (toPoint T ≫ x) ≫ σ) c)
  obtain ⟨i⟩ := Tori.nonempty_tensorClass_obj_iso hb
  obtain ⟨m, rfl⟩ : ∃ m, hoObj m = N' := ⟨N'.as.as, rfl⟩
  exact ⟨sheafClass m, hb ▸ isColour_hoObj_iff.1
    ((exists_isUniversalArrowTo_iff (Iso.refl _) i).1 h')⟩

end Values

variable {k H : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {L : Prestack k}
  {η : classifyingPoints k H ⟶ L.obj} {V : FDComod.{u, u} k H ⥤ sheafColours L}

/-- **Products with the values of the powers of a sheaf** `O` at a fixed point, on the local systems
with values in a product: they are integrals if the first factor is the structure sheaf or an
integral. -/
theorem exists_isPushedClass_tensorPow (hη : IsClassifyingStack k H η)
    (hV : ∀ U, IsRepresentationClass η (degreeZero U) (toSkeleton (V.obj U)))
    (x : point k ⟶ schemeDeRham X) {U₁ U₂ C₁ C₂ : FDComod.{u, u} k H}
    {O : ColoursQCoh hm (prod L L)} (hO : toSkeleton O =
      pullbackClass (prod.fst L L) (toSkeleton (V.obj C₁)) *
        pullbackClass (prod.snd L L) (toSkeleton (V.obj C₂)))
    {E : ColoursQCoh hm (localSystems X (prod L L))}
    (h : Nonempty (E ≅ 𝟙_ _) ∨ ∃ m : ℕ, IsPushedClass (prod.fst _ (tuplesDeRham X (Labels.{u} m)))
      (valuesClass (universalMap X _) fun _ =>
        pullbackClass (prod.fst L L) (toSkeleton (V.obj U₁)) *
          pullbackClass (prod.snd L L) (toSkeleton (V.obj U₂))) (toSkeleton E)) (n : ℕ) :
    ∃ (m : ℕ) (U : Labels.{u} m → FDComod.{u, u} k H) (w : Labels.{u} m → SheafClasses L)
      (d : SheafClasses (tuplesDeRham X (Labels.{u} m))),
      IsPushedClass (prod.fst _ _) (valuesClass (universalMap X _) (fun i =>
        pullbackClass (prod.fst L L) (toSkeleton (V.obj (U i))) *
          pullbackClass (prod.snd L L) (w i)) * pullbackClass (prod.snd _ _) d)
        (toSkeleton (E ⊗ (pullbackColourMap hm (evaluationAt x _)).obj (tensorPow O n))) := by
  have hV' (C : FDComod.{u, u} k H) (n : ℕ) :
      toSkeleton (V.obj C) ^ n = toSkeleton (V.obj (tensorPow C n)) :=
    (isRepresentationClass_tensorPow hη (hV C) n).unique hη (hV _)
  have hO' : toSkeleton (tensorPow O n) =
      pullbackClass (prod.fst L L) (toSkeleton (V.obj (tensorPow C₁ n))) *
        pullbackClass (prod.snd L L) (toSkeleton (V.obj (tensorPow C₂ n))) := by
    have h : toSkeleton (tensorPow O n) = toSkeleton O ^ n := by
      induction n with
      | zero => rfl
      | succ n ih => exact (Skeleton.toSkeleton_tensorObj _ _).trans (by rw [ih, pow_succ'])
    rw [h, hO, mul_pow, ← map_pow, ← map_pow, hV', hV']
  rw [Skeleton.toSkeleton_tensorObj, RK1.toSkeleton_pullbackColourMap, hO',
    ← lift_comp_universalMap]
  let c := pullbackClass (prod.fst L L) (toSkeleton (V.obj (tensorPow C₁ n))) *
    pullbackClass (prod.snd L L) (toSkeleton (V.obj (tensorPow C₂ n)))
  obtain ⟨⟨i⟩⟩ | ⟨m, hm⟩ := h
  · have : Unique (Labels.{u} 0) := inferInstanceAs (Unique (ULift (Fin 1)))
    obtain ⟨d, hd⟩ := exists_isPushedClass_value (σ := universalMap X (prod L L)) x c (Labels.{u} 0)
    rw [CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨i⟩]
    exact ⟨0, fun _ => tensorPow C₁ n, fun _ => toSkeleton (V.obj (tensorPow C₂ n)), d,
      (one_mul (pullbackClass _ c)).symm ▸ hd⟩
  · let e : Option (Labels.{u} m) ≃ Labels.{u} (m + 1) :=
      (Equiv.optionCongr Equiv.ulift).trans ((finSuccEquiv (m + 1)).symm.trans Equiv.ulift.symm)
    obtain ⟨d, hd⟩ := IsPushedClass.exists_mul_value x (d := 1)
      (by rw [map_one, mul_one]; exact hm) c e
    refine ⟨m + 1, fun i => (e.symm i).elim (tensorPow C₁ n) fun _ => U₁, fun i => (e.symm i).elim
      (toSkeleton (V.obj (tensorPow C₂ n))) fun _ => toSkeleton (V.obj U₂), d, ?_⟩
    have h (i) : pullbackClass (prod.fst L L) (toSkeleton (V.obj ((e.symm i).elim (tensorPow C₁ n)
        fun _ => U₁))) * pullbackClass (prod.snd L L) ((e.symm i).elim
          (toSkeleton (V.obj (tensorPow C₂ n))) fun _ => toSkeleton (V.obj U₂)) = (e.symm i).elim c
            fun _ => pullbackClass (prod.fst L L) (toSkeleton (V.obj U₁)) *
              pullbackClass (prod.snd L L) (toSkeleton (V.obj U₂)) := by
      cases e.symm i <;> rfl
    rw [funext h]
    exact hd

end SatakeTheory.MainEquivalence
