import Canon.Models.EuclideanStrictFraming
import Canon.Topology.Stratified.VariFraming

open CategoryTheory MonoidalCategory Simplicial Opposite TopologicalSpace
open scoped NNReal

namespace OneLoopModel

/-- The single object of the free category on one loop.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.
-/
structure OneLoop : Type

/-- The free category on one loop as a discrete topological category: endomorphisms `ℕ`, the
loop `1`, composition `+`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.
-/
noncomputable instance instEnrichedCategory : EnrichedCategory TopCat.{0} OneLoop where
  Hom _ _ := TopCat.of ℕ
  id _ := TopCat.ofHom ⟨fun _ => (0 : ℕ), continuous_const⟩
  comp _ _ _ := TopCat.ofHom ⟨fun p : ℕ × ℕ => p.1 + p.2, continuous_of_discreteTopology⟩
  id_comp _ _ := ConcreteCategory.hom_ext _ _ fun n => zero_add (n : ℕ)
  comp_id _ _ := ConcreteCategory.hom_ext _ _ fun n => add_zero (n : ℕ)
  assoc _ _ _ _ := ConcreteCategory.hom_ext _ _ fun x => add_assoc x.1 x.2.1 x.2.2

/-- `2ⁿ • id` is injective on `ℝ¹`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.
-/
theorem twoPow_injective (n : ℕ) :
    Function.Injective ((2 : ℝ) ^ n • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) :=
  fun x y h => smul_right_injective _ (pow_ne_zero n (two_ne_zero (α := ℝ)))
    (show (2 : ℝ) ^ n • x = (2 : ℝ) ^ n • y from h)

/-- The tangent functor `scale` (topological level): the object goes to `ℝ¹`, the `n`-th power of
the loop to `2ⁿ • id`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.
-/
noncomputable def scaleTop : EnrichedFunctor TopCat.{0} OneLoop VectInj where
  obj _ := ⟨1⟩
  map _ _ := TopCat.ofHom ⟨fun n : ℕ =>
    (⟨(2 : ℝ) ^ n • ContinuousLinearMap.id ℝ _, twoPow_injective n⟩ :
      {f : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) // Function.Injective f}),
    continuous_of_discreteTopology⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext (by
    change (2 : ℝ) ^ 0 • ContinuousLinearMap.id ℝ _ = ContinuousLinearMap.id ℝ _
    simp)
  map_comp _ _ _ := ConcreteCategory.hom_ext _ _ fun (x : ℕ × ℕ) => Subtype.ext (by
    change (2 : ℝ) ^ (x.1 + x.2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) =
      ((2 : ℝ) ^ x.2 • ContinuousLinearMap.id ℝ _).comp
        ((2 : ℝ) ^ x.1 • ContinuousLinearMap.id ℝ _)
    ext v
    simp [pow_add, smul_smul])

/-- The tangent functor `scale` on the simplicial free category on one loop.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.
-/
noncomputable abbrev scale :
    EnrichedFunctor SSet.{0} (TransportEnrichment TopCat.toSSet.{0} OneLoop) VectInj.Simplicial :=
  EnrichedFunctor.transport TopCat.toSSet scaleTop

open VectInj VectInj.Framed

/-- The scalar `1 + min t 1` of the loop path is continuous in `t`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.
-/
theorem continuous_loopScalar :
    Continuous fun t : ℝ≥0 => (1 + min (t : ℝ) 1 : ℝ) :=
  continuous_const.add (continuous_subtype_val.min continuous_const)

/-- The scalar `1 + min t 1` of the loop path is not zero.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.
-/
theorem loopScalar_ne_zero (t : ℝ≥0) : (1 + min (t : ℝ) 1 : ℝ) ≠ 0 := by
  have : (0 : ℝ) ≤ min (t : ℝ) 1 := le_min t.2 zero_le_one
  linarith

/-- The loop path, a morphism `(1, id) → (1, id)` of the Moore-path model: `t ↦ (1 + t) • id` for
`0 ≤ t ≤ 1`, of length `1`, from `id` to `2 • id`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.
-/
noncomputable def loopPath : HomSpace (unitTop.obj ⟨1⟩) (unitTop.obj ⟨1⟩) :=
  ⟨⟨(1, ⟨fun t => ⟨(1 + min (t : ℝ) 1) • ContinuousLinearMap.id ℝ _,
        fun x y h => smul_right_injective _ (loopScalar_ne_zero t)
          (show (1 + min (t : ℝ) 1) • x = (1 + min (t : ℝ) 1) • y from h)⟩,
      ((continuous_loopScalar.smul continuous_const)).subtype_mk _⟩),
    fun t ht => by
      apply Subtype.ext
      change (1 + min (t : ℝ) 1) • ContinuousLinearMap.id ℝ _ =
        (1 + min ((1 : ℝ≥0) : ℝ) 1) • ContinuousLinearMap.id ℝ _
      rw [min_eq_right (show (1 : ℝ) ≤ t from ht)]
      simp⟩, by
    change (1 + min ((0 : ℝ≥0) : ℝ) 1) • ContinuousLinearMap.id ℝ _ = base _ _
    rw [base_self]
    simp⟩

/-- The loop path ends at `2 • id`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.
-/
theorem endpoint_loopPath :
    (endpoint loopPath).1 = (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  change (1 + min ((1 : ℝ≥0) : ℝ) 1) • ContinuousLinearMap.id ℝ _ = _
  norm_num
  rfl

/-- The `n`-fold composite of the loop path in the model (the identity path for `n = 0`).
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.
-/
noncomputable def loopPow (n : ℕ) : HomSpace (unitTop.obj ⟨1⟩) (unitTop.obj ⟨1⟩) :=
  Nat.rec (idPath _) (fun _ p => compFun (p, loopPath)) n

/-- Powers of the loop path compose: `loopPow (m + n)` is `loopPow m` followed by `loopPow n`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.
-/
theorem loopPow_add (m n : ℕ) : loopPow (m + n) = compFun (loopPow m, loopPow n) := by
  induction n with
  | zero => exact (compFun_idPath_right _).symm
  | succ n ih =>
    change compFun (loopPow (m + n), loopPath) =
      compFun (loopPow m, compFun (loopPow n, loopPath))
    rw [ih, compFun_assoc]

/-- The `n`-fold loop path ends at `2ⁿ • id`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.
-/
theorem endpoint_loopPow (n : ℕ) :
    (endpoint (loopPow n)).1 =
      (2 : ℝ) ^ n • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    change (endpoint (compFun (loopPow n, loopPath))).1 = _
    rw [endpoint_compFun]
    change (endpoint loopPath).1.comp (endpoint (loopPow n)).1 = _
    rw [ih, endpoint_loopPath]
    change ((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).comp
        ((2 : ℝ) ^ n • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) =
      (2 : ℝ) ^ (n + 1) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp, smul_smul, pow_succ,
      mul_comm]

/-- The lifted functor (topological level): the object goes to `(1, id)`, the `n`-th power of the
loop to the `n`-fold loop path.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.
-/
noncomputable def liftTop : EnrichedFunctor TopCat.{0} OneLoop Framed where
  obj _ := unitTop.obj ⟨1⟩
  map _ _ := TopCat.ofHom ⟨loopPow, continuous_of_discreteTopology⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ => rfl
  map_comp _ _ _ := ConcreteCategory.hom_ext _ _ fun (x : ℕ × ℕ) => loopPow_add x.1 x.2

/-- The lifted functor followed by the endpoint functor is `scale`, on hom-objects.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.
-/
theorem comp_liftTop_map (X Y : TransportEnrichment TopCat.toSSet.{0} OneLoop) :
    (EnrichedFunctor.comp SSet.{0} (EnrichedFunctor.transport TopCat.toSSet liftTop :
      EnrichedFunctor SSet.{0} (TransportEnrichment TopCat.toSSet.{0} OneLoop)
        VectInj.Framed.Simplicial)
      tangential.toVectInj).map X Y = scale.map X Y := by
  show TopCat.toSSet.map (liftTop.map X Y) ≫ TopCat.toSSet.map (endpointTop.map _ _) =
    TopCat.toSSet.map (scaleTop.map X Y)
  rw [← Functor.map_comp]
  congr 1
  exact ConcreteCategory.hom_ext _ _ fun (n : ℕ) => Subtype.ext (endpoint_loopPow n)

/-- The lift of `scale` along the Moore-path model: the lifted functor sends the loop to the path
`t ↦ (1 + t) • id`, and the identification is the identity.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.
-/
noncomputable def scaleLift : TangentialStructure.Lift tangential scale :=
  TangentialStructure.Lift.ofStrict (τ := tangential)
    (EnrichedFunctor.transport TopCat.toSSet liftTop :
      EnrichedFunctor SSet.{0} (TransportEnrichment TopCat.toSSet.{0} OneLoop)
        VectInj.Framed.Simplicial)
    { app X := eId SSet.{0} (scale.obj X)
      naturality X Y := (EuclideanStrictFraming.unitBraiding_tensorHom_eId_eComp _).trans
        ((congrArg ((λ_ _).hom ≫ ·) (comp_liftTop_map X Y)).trans
          (EuclideanStrictFraming.eId_tensorHom_eComp _).symm) }
    { app X := eId SSet.{0} (scale.obj X)
      naturality X Y := (EuclideanStrictFraming.unitBraiding_tensorHom_eId_eComp _).trans
        ((congrArg ((λ_ _).hom ≫ ·) (comp_liftTop_map X Y).symm).trans
          (EuclideanStrictFraming.eId_tensorHom_eComp _).symm) }
    (fun _ => EuclideanStrictFraming.leftUnitor_inv_eId_tensorHom_eId_eComp _)
    (fun _ => EuclideanStrictFraming.leftUnitor_inv_eId_tensorHom_eId_eComp _)

end OneLoopModel
