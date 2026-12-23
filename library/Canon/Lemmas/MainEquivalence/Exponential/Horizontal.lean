import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Tower.CrystalMaps
import Canon.Lemmas.MainEquivalence.Exponential.FrameOfCrystal

/-!
# Horizontal frames

If the exponential crystal, pulled back along a function `ψ` on a smooth affine scheme, is the
crystal of a module over the differential operators, then this module has a basis `m` with
`D m = (D ψ) m` for all vector fields `D`: the frame of `ψ` is moved by exponentials, and to first
order this is the action of vector fields.

## Main definitions and results

* `DerivedGeometry.SmoothCrystals.PointModels.augClass`: the classes of the model of a point.
* `DerivedGeometry.SmoothCrystals.firstOrderMap`: vector fields, as maps of points.
* `LanglandsStatement.exists_moving_frame`: the frame at all points.
* `LanglandsStatement.exists_horizontal_frame`: the basis.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory
open TensorProduct
open InfinityCat DerivedGeometry DerivedGeometry.SmoothCrystals CommDGAlgCat

namespace DerivedGeometry.SmoothCrystals.PointModels

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] (Q : PointModels k R)

/-- The homology of the model of a point maps to the algebra of the point. -/
def augClass (z : ClassicalPoint k R) : (Q.alg.obj z).1.zeroHomology →ₐ[k] z.alg :=
  Ideal.Quotient.liftₐ (zeroBoundaries (Q.alg.obj z).1)
    ((show (Q.alg.obj z).1.obj.carrier →ₐ[k] z.alg from (Q.aug z).toAlgHom).comp
      (zeroCycles (Q.alg.obj z).1).val) fun _ ⟨b, _, e⟩ =>
    (congrArg (Q.aug z).toAlgHom e.symm).trans (((Q.aug z).map_d b).trans rfl)

/-- The class of a cycle. -/
theorem augClass_toZeroHomology (z : ClassicalPoint k R) (a : zeroCycles (Q.alg.obj z).1) :
    Q.augClass z (CommDGAlgCat.toZeroHomology _ a) = (Q.aug z).toAlgHom a.1 :=
  rfl

variable {Q}

/-- In a resolution the homology is the algebra of the point. -/
theorem bijective_augClass (hQ : Q.IsResolved) (z : ClassicalPoint k R) :
    Function.Bijective (Q.augClass z) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun b => ?_⟩
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
    obtain ⟨b, hb, -, e⟩ := hQ.acyclic_kernel z 1 a.1 (by simpa using a.2.1) hc a.2.2
    exact Ideal.Quotient.eq_zero_iff_mem.2 ⟨b, hb, e⟩
  · obtain ⟨a, ha, hd, e⟩ := exists_modelCycle hQ z b
    exact ⟨CommDGAlgCat.toZeroHomology _ ⟨a, ha, hd⟩, e⟩

end DerivedGeometry.SmoothCrystals.PointModels

namespace LanglandsStatement

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- Two lifts of a class differ by a nilpotent. -/
theorem LiftsClass.isNilpotent_sub {p : (semifreeClasses k).Elements} {a b : zeroCycles p.1.1}
    (ha : LiftsClass p a) (hb : LiftsClass p b) :
    IsNilpotent (CommDGAlgCat.toZeroHomology p.1.1 (b - a)) := by
  obtain ⟨n, hn⟩ := mem_nilradical.1 (Ideal.Quotient.eq.1 (hb.trans ha.symm))
  refine ⟨n, (map_pow _ _ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 ?_)⟩
  rw [← RanContractible.ker_cycleClass, RingHom.mem_ker]
  refine Eq.trans (map_pow _ _ _) ?_
  exact (congrArg (· ^ n) (map_sub (RanContractible.cycleClass p.1) b a)).trans hn

end LanglandsStatement

namespace DerivedGeometry.SmoothCrystals

variable (k R : Type u) [CommRing k] [CommRing R] [Algebra k R]

/-- The constant point of the dual numbers. -/
def firstOrderPoint : ClassicalPoint k R :=
  ⟨CommAlgCat.of k (TrivSqZeroExt R R), TrivSqZeroExt.inlAlgHom k R R⟩

/-- The element of square zero. -/
def firstOrderUnit : (firstOrderPoint k R).alg :=
  show TrivSqZeroExt R R from TrivSqZeroExt.inr 1

variable {k R}

/-- A derivation, as a map of points. -/
def firstOrderMap (D : Derivation k R R) : ClassicalPoint.universal k R ⟶ firstOrderPoint k R :=
  ⟨D.toSection, fun r => ⟨2, by
    change (TrivSqZeroExt.inl r + TrivSqZeroExt.inr (D r) - TrivSqZeroExt.inl r) ^ 2 = 0
    rw [add_sub_cancel_left, sq, TrivSqZeroExt.inr_mul_inr]⟩⟩

/-- The map of a vector field, on functions. -/
theorem firstOrderMap_apply (D : Derivation k R R) (r : R) :
    (firstOrderMap D).toAlgHom r = algebraMap R (firstOrderPoint k R).alg r +
      firstOrderUnit k R * algebraMap R (firstOrderPoint k R).alg (D r) := by
  change TrivSqZeroExt.inl r + TrivSqZeroExt.inr (D r) =
    (TrivSqZeroExt.inl r + TrivSqZeroExt.inr 1 * TrivSqZeroExt.inl (D r) : TrivSqZeroExt R R)
  refine congrArg _ (TrivSqZeroExt.ext ?_ ?_) <;> simp

/-- The coefficient of first order. -/
def firstOrderPart (M : Type*) [AddCommGroup M] [Module R M] :
    (firstOrderPoint k R).alg ⊗[R] M →+ M :=
  ((TensorProduct.lid R M).toLinearMap.comp (LinearMap.rTensor M
    ({ toFun := fun x => TrivSqZeroExt.snd (show TrivSqZeroExt R R from x)
       map_add' := fun _ _ => rfl
       map_smul' := fun r x => congrArg TrivSqZeroExt.snd
        (TrivSqZeroExt.inl_mul_eq_smul r (show TrivSqZeroExt R R from x)) } :
      (firstOrderPoint k R).alg →ₗ[R] R))).toAddMonoidHom

/-- The part of a multiple of the element of square zero. -/
theorem firstOrderPart_unit_tmul {M : Type*} [AddCommGroup M] [Module R M] (m : M) :
    firstOrderPart M (firstOrderUnit k R ⊗ₜ[R] m) = m :=
  one_smul R m

attribute [local instance] functionsModule

variable [Algebra.FiniteType k R] [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)]

/-- A derivation moves the fibres of a module by its action. -/
theorem fibreHom_firstOrderMap (M : ModuleCat.{u} (differentialOperators k R))
    {D : Derivation k R R} {T : differentialOperators k R}
    (hT : ∀ r, (T : Module.End k R) r = D r) (m : M) :
    fibreHom (firstOrderMap D) (𝟙 M) (1 ⊗ₜ[R] m) =
      1 ⊗ₜ[R] m + firstOrderUnit k R ⊗ₜ[R] (T • m) := by
  rw [fibreHom_apply, show functionsMap (𝟙 M) = LinearMap.id from rfl, LinearMap.lTensor_id_apply]
  refine transport_first_order M (mulOperator_smul M) (firstOrderMap D).toAlgHom
    (firstOrderMap D).finiteOrder _ T (fun r => ?_) m
  rw [hT]
  exact firstOrderMap_apply D r

end DerivedGeometry.SmoothCrystals

namespace LanglandsStatement

variable {k R : Type u} [CommRing k] [Algebra ℚ k]

/-- The exponential of an element of square zero. -/
theorem nilpotentExp_of_sq [CommRing R] [Algebra k R] {a : R} (h : a ^ 2 = 0) :
    nilpotentExp (k := k) a = 1 + a := by
  let : Module ℚ R := Module.compHom R (algebraMap ℚ k)
  refine (IsNilpotent.exp_eq_sum h).trans ?_
  simp [Finset.sum_range_succ]

attribute [local instance] functionsModule

variable [CommRing R] [Algebra k R]
  [Algebra.FiniteType k R] [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)]
  {e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
  {Q : PointModels k R} {N : ModuleCat.{u} (differentialOperators k R)}
  {P : ObjectProperty (ClassicalPoint k R)}
  {x : ∀ c, (semifreeClasses k).obj ((P.ι ⋙ Q.alg ⋙ algebraConstantForms k).obj c)}
  {hx : ∀ {c d} (g : c ⟶ d),
    (semifreeClasses k).map ((P.ι ⋙ Q.alg ⋙ algebraConstantForms k).map g) (x c) = x d}
  {H : nerve P.FullSubcategory ⊗ Δ[1] ⟶ moduleFamily k}
  (hH₀ : ι₀ ≫ H = nerveMap (elementsLift (P.ι ⋙ Q.alg ⋙ algebraConstantForms k) x hx) ≫
    classesFamily e)
  (hH₁ : ι₁ ≫ H = nerveMap (P.ι ⋙ crystalPairs Q N) ≫ SemifreePair.toFamily k)
  (hN : H ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1))
  (hA : H ≫ moduleFamilyToAlgebra k = fst _ _ ≫
    nerveMap (P.ι ⋙ Q.alg ⋙ algebraConstantForms k) ≫
      CoherentNerve.ofNerve (semifreeAlgebras k).Obj)
  (hI : IsInvertibleTransformation H)

include hH₀ hH₁ hN in
/-- Comparisons are natural on values. -/
theorem classValue_naturality {z w : P.FullSubcategory} (g : z ⟶ w)
    {tz : classesPair e ((elementsLift (P.ι ⋙ Q.alg ⋙ algebraConstantForms k) x hx).obj z) ⟶
      Q.crystalPair N z.obj}
    {tw : classesPair e ((elementsLift (P.ι ⋙ Q.alg ⋙ algebraConstantForms k) x hx).obj w) ⟶
      Q.crystalPair N w.obj}
    (htz : SemifreePair.edge tz =
      SSet.yonedaEquiv (lift (const (nerveEquiv.symm z)) (𝟙 Δ[1]) ≫ H))
    (htw : SemifreePair.edge tw =
      SSet.yonedaEquiv (lift (const (nerveEquiv.symm w)) (𝟙 Δ[1]) ≫ H))
    (v : (classesPair e ((elementsLift (P.ι ⋙ Q.alg ⋙ algebraConstantForms k) x hx).obj
      z)).module.toDGModule.homology 0) :
    Q.classValue N w.obj (SemifreePair.pushClass tw
      (classesPush e ((elementsLift (P.ι ⋙ Q.alg ⋙ algebraConstantForms k) x hx).map g) v)) =
      fibreMap g.hom (𝟙 (PointModels.singleComplex N)) (-0)
        (Q.classValue N z.obj (SemifreePair.pushClass tz v)) := by
  refine Eq.trans (congrArg _ ?_) (Q.classValue_push N g.hom _)
  refine SemifreePair.pushClass_naturality hN g (a := classesEdge e _)
    (b := Q.crystalPairMap N g.hom) ?_ ?_ htz htw v
  · refine (edge_classesEdge e _).trans (Eq.trans ?_
      (ConcreteCategory.congr_hom (NatTrans.congr_app hH₀ (op ⦋1⦌)) _).symm)
    exact congrArg ((classesFamily e).app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
  · refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hH₁ (op ⦋1⦌)) _).symm
    exact congrArg ((SemifreePair.toFamily k).app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm)

omit [Algebra.FiniteType k R] [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)] in
/-- Comparisons over the algebra are linear on values. -/
theorem classValue_smul_of_comparison {z : P.FullSubcategory}
    {t : classesPair e ((elementsLift (P.ι ⋙ Q.alg ⋙ algebraConstantForms k) x hx).obj z) ⟶
      Q.crystalPair N z.obj}
    (ht : ∀ a, zeroHomologyMap (SemifreePair.algMap t) a = a)
    (c : (classesPair e ((elementsLift (P.ι ⋙ Q.alg ⋙ algebraConstantForms k) x hx).obj
      z)).alg.1.zeroHomology)
    (v : (classesPair e ((elementsLift (P.ι ⋙ Q.alg ⋙ algebraConstantForms k) x hx).obj
      z)).module.toDGModule.homology 0) :
    Q.classValue N z.obj (SemifreePair.pushClass t (c • v)) =
      Q.augClass z.obj c • Q.classValue N z.obj (SemifreePair.pushClass t v) := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective c
  refine (congrArg (Q.classValue N z.obj)
    (((SemifreePair.pushClass t).map_smulₛₗ _ v).trans (congrArg (· • _) (ht _)))).trans ?_
  exact Q.classValue_smul N b _

omit [Algebra.FiniteType k R] [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)] in
/-- At the universal point the value of a basis is a basis. -/
theorem bijective_smul_classValue (hQ : Q.IsResolved) {z : P.FullSubcategory}
    (hz : z.obj = ClassicalPoint.universal k R)
    {t : classesPair e ((elementsLift (P.ι ⋙ Q.alg ⋙ algebraConstantForms k) x hx).obj z) ⟶
      Q.crystalPair N z.obj}
    (ht : ∀ a, zeroHomologyMap (SemifreePair.algMap t) a = a)
    (hb : Function.Bijective (SemifreePair.pushClass t))
    {v : (classesPair e ((elementsLift (P.ι ⋙ Q.alg ⋙ algebraConstantForms k) x hx).obj
      z)).module.toDGModule.homology 0}
    (hv : Function.Bijective fun c : (classesPair e ((elementsLift
      (P.ι ⋙ Q.alg ⋙ algebraConstantForms k) x hx).obj z)).alg.1.zeroHomology => c • v) :
    Function.Bijective fun r : z.obj.alg =>
      r • Q.classValue N z.obj (SemifreePair.pushClass t v) := by
  refine (Function.Bijective.of_comp_iff _ (PointModels.bijective_augClass hQ z.obj)).1 ?_
  have h : (fun r : z.obj.alg => r • Q.classValue N z.obj (SemifreePair.pushClass t v)) ∘
      Q.augClass z.obj = Q.classValue N z.obj ∘ SemifreePair.pushClass t ∘
        fun c : (classesPair e ((elementsLift (P.ι ⋙ Q.alg ⋙ algebraConstantForms k) x hx).obj
          z)).alg.1.zeroHomology => c • v :=
    funext fun c => (classValue_smul_of_comparison ht c v).symm
  rw [h]
  obtain ⟨z, hz'⟩ := z
  subst hz
  exact (Q.bijective_classValue_universal N).comp (hb.comp hv)

omit [Algebra ℚ k] [Algebra.FiniteType k R] [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)] in
/-- The maps to the algebras of points are natural on cycles. -/
theorem augClass_map {u w : P.FullSubcategory} (g : u ⟶ w) (a : zeroCycles (Q.alg.obj u.obj).1) :
    Q.augClass w.obj (CommDGAlgCat.toZeroHomology _ (zeroCyclesMap (underlyingAlgMap
      ((P.ι ⋙ Q.alg ⋙ algebraConstantForms k).map g)) a)) =
      g.hom.toAlgHom (Q.augClass u.obj (CommDGAlgCat.toZeroHomology _ a)) := by
  have h : underlyingAlgMap ((P.ι ⋙ Q.alg ⋙ algebraConstantForms k).map g) =
      (Q.alg.map g.hom).hom := underlyingAlgMap_algebraMapHom _
  rw [h]
  exact congrArg (fun φ => φ.toAlgHom a.1) (Q.aug_natural g.hom)

include hH₀ hH₁ hN in
/-- **Maps of points move the frame by exponentials.** -/
theorem fibreMap_classValue_eq {s : ∀ (p : (semifreeClasses k).Elements) (a : zeroCycles p.1.1)
      (_ : LiftsClass p a), (classesPair e p).module.toDGModule.cycles 0}
    (hexp : ∀ (p : (semifreeClasses k).Elements) (a b : zeroCycles p.1.1) (ha : LiftsClass p a)
      (hb : LiftsClass p b), IsNilpotent (CommDGAlgCat.toZeroHomology p.1.1 (b - a)) →
      (QuotientAddGroup.mk (s p b hb) : (classesPair e p).module.toDGModule.homology 0) =
        nilpotentExp (k := k) (CommDGAlgCat.toZeroHomology p.1.1 (b - a)) •
          (QuotientAddGroup.mk (s p a ha) : (classesPair e p).module.toDGModule.homology 0))
    (hpush : ∀ {p q : (semifreeClasses k).Elements} (f : p ⟶ q) (a : zeroCycles p.1.1)
      (ha : LiftsClass p a) (hb : LiftsClass q (zeroCyclesMap (underlyingAlgMap f.val) a)),
      classesPush e f (QuotientAddGroup.mk (s p a ha)) = QuotientAddGroup.mk (s q _ hb))
    {u w : P.FullSubcategory} (g g₀ : u ⟶ w)
    {tu : classesPair e ((elementsLift (P.ι ⋙ Q.alg ⋙ algebraConstantForms k) x hx).obj u) ⟶
      Q.crystalPair N u.obj}
    {tw : classesPair e ((elementsLift (P.ι ⋙ Q.alg ⋙ algebraConstantForms k) x hx).obj w) ⟶
      Q.crystalPair N w.obj}
    (htu : SemifreePair.edge tu =
      SSet.yonedaEquiv (lift (const (nerveEquiv.symm u)) (𝟙 Δ[1]) ≫ H))
    (htw : SemifreePair.edge tw =
      SSet.yonedaEquiv (lift (const (nerveEquiv.symm w)) (𝟙 Δ[1]) ≫ H))
    (haw : ∀ a, zeroHomologyMap (SemifreePair.algMap tw) a = a)
    {a : zeroCycles (Q.alg.obj u.obj).1}
    (ha : LiftsClass ((elementsLift (P.ι ⋙ Q.alg ⋙ algebraConstantForms k) x hx).obj u) a) :
    fibreMap g.hom (𝟙 (PointModels.singleComplex N)) (-0) (Q.classValue N u.obj
        (SemifreePair.pushClass tu (QuotientAddGroup.mk (s _ a ha)))) =
      nilpotentExp (k := k) (g.hom.toAlgHom (Q.augClass u.obj (CommDGAlgCat.toZeroHomology _ a)) -
          g₀.hom.toAlgHom (Q.augClass u.obj (CommDGAlgCat.toZeroHomology _ a))) •
        fibreMap g₀.hom (𝟙 (PointModels.singleComplex N)) (-0) (Q.classValue N u.obj
          (SemifreePair.pushClass tu (QuotientAddGroup.mk (s _ a ha)))) := by
  let E := elementsLift (P.ι ⋙ Q.alg ⋙ algebraConstantForms k) x hx
  have hb := toReduction_cycleClass_map _ _ ha (E.map g)
  have hb₀ := toReduction_cycleClass_map _ _ ha (E.map g₀)
  have hn := LiftsClass.isNilpotent_sub hb₀ hb
  rw [← classValue_naturality hH₀ hH₁ hN g htu htw, ← classValue_naturality hH₀ hH₁ hN g₀ htu htw,
    hpush (E.map g) a ha hb, hpush (E.map g₀) a ha hb₀, hexp _ _ _ hb₀ hb hn,
    classValue_smul_of_comparison haw]
  refine congrArg (· • _) ((map_nilpotentExp (Q.augClass w.obj) hn).trans
    (congrArg (nilpotentExp (k := k)) ?_))
  exact (congrArg (Q.augClass w.obj) (map_sub (CommDGAlgCat.toZeroHomology _) _ _)).trans
    ((map_sub (Q.augClass w.obj) _ _).trans (congrArg₂ (· - ·) (augClass_map g a)
      (augClass_map g₀ a)))

omit [Algebra ℚ k] [Algebra.FiniteType k R] [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)] in
/-- The part of a multiple. -/
theorem firstOrderPart_smul (M : Type*) [AddCommGroup M] [Module R M] (r : R) (m : M) :
    firstOrderPart M ((1 + firstOrderUnit k R * algebraMap R (firstOrderPoint k R).alg r) •
      ((1 : (firstOrderPoint k R).alg) ⊗ₜ[R] m)) =
        firstOrderPart M ((1 : (firstOrderPoint k R).alg) ⊗ₜ[R] m) + r • m := by
  rw [add_smul, one_smul, map_add, TensorProduct.smul_tmul', smul_eq_mul, mul_one, mul_comm,
    ← Algebra.smul_def, TensorProduct.smul_tmul, firstOrderPart_unit_tmul]

omit [Algebra.FiniteType k R] [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)] in
/-- The exponential of a multiple of the element of square zero. -/
theorem nilpotentExp_firstOrder (r : R) :
    nilpotentExp (k := k) (firstOrderUnit k R * algebraMap R (firstOrderPoint k R).alg r) =
      1 + firstOrderUnit k R * algebraMap R (firstOrderPoint k R).alg r := by
  refine nilpotentExp_of_sq ?_
  have h : firstOrderUnit k R * firstOrderUnit k R = 0 := TrivSqZeroExt.inr_mul_inr R 1 1
  rw [mul_pow, sq, h, zero_mul]

/-- A vector that is moved by exponentials is horizontal for the twisted connection. -/
theorem smul_eq_of_fibreHom_eq (M : ModuleCat.{u} (differentialOperators k R))
    {D : Derivation k R R} {T : differentialOperators k R}
    (hT : ∀ r, (T : Module.End k R) r = D r) {ψ : R} {m : M}
    (h : fibreHom (firstOrderMap D) (𝟙 M) (1 ⊗ₜ[R] m) =
      nilpotentExp (k := k) ((firstOrderMap D).toAlgHom ψ -
          (firstOrderMap (0 : Derivation k R R)).toAlgHom ψ) •
        fibreHom (firstOrderMap 0) (𝟙 M) (1 ⊗ₜ[R] m)) : T • m = D ψ • m := by
  rw [fibreHom_firstOrderMap M hT, fibreHom_firstOrderMap M (T := 0) fun _ => rfl, zero_smul,
    TensorProduct.tmul_zero, add_zero, firstOrderMap_apply, firstOrderMap_apply,
    Derivation.zero_apply, map_zero, mul_zero, add_zero, add_sub_cancel_left,
    nilpotentExp_firstOrder] at h
  have h' := congrArg (firstOrderPart M) h
  rw [firstOrderPart_smul, map_add, firstOrderPart_unit_tmul] at h'
  exact add_left_cancel h'

include hH₀ hH₁ hN hA hI in
/-- **The crystal of an exponential has a frame** moved by exponentials. -/
theorem exists_moving_frame (he : IsExponentialDModule e) (hQ : Q.IsResolved)
    {u w : P.FullSubcategory} (hu : u.obj = ClassicalPoint.universal k R)
    {a : zeroCycles (Q.alg.obj u.obj).1}
    (ha : LiftsClass ((elementsLift (P.ι ⋙ Q.alg ⋙ algebraConstantForms k) x hx).obj u) a) :
    ∃ y : (fibreComplex u.obj (PointModels.singleComplex N)).X (-0),
      Function.Bijective (fun r : u.obj.alg => r • y) ∧ ∀ g g₀ : u ⟶ w,
        fibreMap g.hom (𝟙 (PointModels.singleComplex N)) (-0) y =
          nilpotentExp (k := k)
              (g.hom.toAlgHom (Q.augClass u.obj (CommDGAlgCat.toZeroHomology _ a)) -
                g₀.hom.toAlgHom (Q.augClass u.obj (CommDGAlgCat.toZeroHomology _ a))) •
            fibreMap g₀.hom (𝟙 (PointModels.singleComplex N)) (-0) y := by
  let p := (elementsLift (P.ι ⋙ Q.alg ⋙ algebraConstantForms k) x hx).obj u
  obtain ⟨s, hs, hexp, hpush⟩ := he.exists_frames
  obtain ⟨tu, su, htu, hau, hsu, hus⟩ := exists_pair_comparison hH₀ hH₁ hN hA hI u
  obtain ⟨tw, sw, htw, haw, -, -⟩ := exists_pair_comparison hH₀ hH₁ hN hA hI w
  refine ⟨_, bijective_smul_classValue hQ hu hau
    (Function.bijective_iff_has_inverse.2 ⟨SemifreePair.pushClass su, hsu, hus⟩)
      (IsFrame.bijective_smul_class (R := (classesPair e p).alg.1)
        (N := (classesPair e p).module.toDGModule) (v := s p a ha) (hs p a ha)), fun g g₀ => ?_⟩
  exact fibreMap_classValue_eq hH₀ hH₁ hN hexp hpush g g₀ htu htw haw ha

include hH₀ hH₁ hN hA hI in
/-- **The crystal of an exponential has a horizontal frame** for the twisted connection. -/
theorem exists_horizontal_frame (he : IsExponentialDModule e) (hQ : Q.IsResolved)
    (hu : P (ClassicalPoint.universal k R)) (hw : P (firstOrderPoint k R))
    {a : zeroCycles (Q.alg.obj (ClassicalPoint.universal k R)).1}
    (ha : LiftsClass ((elementsLift (P.ι ⋙ Q.alg ⋙ algebraConstantForms k) x hx).obj ⟨_, hu⟩) a) :
    ∃ m : (PointModels.singleComplex N).X (-0), Function.Bijective (fun r : R => r • m) ∧
      ∀ (D : Derivation k R R) (T : differentialOperators k R),
        (∀ r, (T : Module.End k R) r = D r) →
          T • m = D (Q.augClass _ (CommDGAlgCat.toZeroHomology _ a)) • m := by
  obtain ⟨y, hy, h⟩ := exists_moving_frame (w := ⟨_, hw⟩) hH₀ hH₁ hN hA hI he hQ rfl ha
  let M := (PointModels.singleComplex N).X (-0)
  obtain ⟨m, rfl⟩ : ∃ m : M, 1 ⊗ₜ[R] m = y :=
    ⟨TensorProduct.lid R M y, (TensorProduct.lid R M).symm_apply_apply y⟩
  refine ⟨m, ?_, fun D T hT => smul_eq_of_fibreHom_eq M hT
    (h (ObjectProperty.homMk (firstOrderMap D)) (ObjectProperty.homMk (firstOrderMap 0)))⟩
  have h' := (TensorProduct.lid R M).bijective.comp hy
  refine Eq.mp (congrArg Function.Bijective (funext fun r => ?_)) h'
  exact ((TensorProduct.lid R M).map_smul r _).trans (congrArg (r • ·) (one_smul R m))

end LanglandsStatement

end
