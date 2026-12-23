import Canon.Lemmas.WebsterWilliamson.GaloisDescent.ExtensionOfScalars
import Canon.Lemmas.WebsterWilliamson.GaloisDescent.FiniteExtensions
import Canon.Lemmas.WebsterWilliamson.GaloisDescent.Smooth
import Mathlib.RingTheory.Extension.Presentation.Core

/-!
# Models of charts over finite fields

Let `F` be an algebraic extension of a finite field `k`. A chart over `F` of an algebraic quotient
stack is the extension of scalars of a scheme over a finite extension of `k`, its model.

## Main definitions

* `WebsterWilliamson.QuotientStack.Chart.Model P`: the models of a chart `P`.
* `WebsterWilliamson.QuotientStack.Chart.Model.hom`: the map from a chart to its model.

## Main results

* `WebsterWilliamson.QuotientStack.Chart.nonempty_model`: every chart has a model.
* `WebsterWilliamson.QuotientStack.Chart.Model.exists_factor`: a map from a chart to a scheme over
  `k` factors through a larger model.
* `WebsterWilliamson.QuotientStack.Chart.Model.isEtale`: a map from a model is étale, if it is étale
  on the chart.
* `WebsterWilliamson.QuotientStack.Chart.Model.exists_lift`: the maps to a chart are the maps to a
  model together with a suitable power of the Frobenius automorphism.
-/

open CategoryTheory TensorProduct

noncomputable section

namespace WebsterWilliamson.QuotientStack.Chart

open LisseEtale

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]

/-- A model of a chart over `F`: a scheme over a finite extension of `k` in `F` whose extension of
scalars to `F` is the chart. -/
structure Model (P : Chart S F) where
  /-- The finite extension of `k`. -/
  field : Type
  [instField : Field field]
  [instAlgebra : Algebra k field]
  [instFinite : FiniteDimensional k field]
  [instAlgebraField : Algebra field F]
  [instTowerField : IsScalarTower k field F]
  /-- The algebra of functions on the scheme. -/
  ring : Type
  [instRing : CommRing ring]
  [instAlgebraRing : Algebra k ring]
  [instAlgebraFieldRing : Algebra field ring]
  [instTowerRing : IsScalarTower k field ring]
  [instFiniteType : Algebra.FiniteType field ring]
  /-- The map from the scheme to the space. -/
  point : S.Points ring
  isSmooth : IsSmooth point
  /-- The chart is the extension of scalars. -/
  equiv : F ⊗[field] ring ≃ₐ[F] P.ring
  mapPoint_point : mapPoint ((equiv.toAlgHom.restrictScalars k).comp
    (Algebra.TensorProduct.includeRight.restrictScalars k)) point = P.point

namespace Model

variable {P : Chart S F}

section OfTensor

variable {L K B : Type} [Field L] [Field K] [CommRing B] [Algebra k L] [Algebra k K] [Algebra L K]
  [Algebra L F] [Algebra K F] [Algebra L B] [IsScalarTower L K F] [IsScalarTower k L K]
  [IsScalarTower k L F] [IsScalarTower k K F] (e : F ⊗[L] B ≃ₐ[F] P.ring)

variable (K) in
theorem cancelBaseChange_comp_includeRight :
    (((Algebra.TensorProduct.cancelBaseChange L K F F B).trans e).toAlgHom.restrictScalars k).comp
      (Algebra.TensorProduct.includeRight.restrictScalars k) =
        (e.toAlgHom.restrictScalars k).comp (tensorMap k L K F B) := by
  refine AlgHom.ext fun x ↦ congrArg e ?_
  change Algebra.TensorProduct.cancelBaseChange L K F F B (1 ⊗ₜ x) = tensorMap k L K F B x
  induction x with
  | zero => simp
  | add x y hx hy => rw [tmul_add, map_add, map_add, hx, hy]
  | tmul c b => simp [tensorMap, Algebra.smul_def]

variable [S.IsAlgebraic] [FiniteDimensional k K] [Algebra.IsSeparable k K] [Algebra.FiniteType L B]
  {x : S.Points (K ⊗[L] B)}
  (hx : mapPoint ((e.toAlgHom.restrictScalars k).comp (tensorMap k L K F B)) x = P.point)

/-- Let the functions on a chart be the extension of scalars of an algebra `B` over a field `L`. A
point with values in the extension of scalars of `B` to a finite extension of `L` gives a model, if
it becomes the point of the chart. -/
def ofTensor : P.Model where
  field := K
  ring := K ⊗[L] B
  point := x
  isSmooth := by
    let e' := (Algebra.TensorProduct.cancelBaseChange L K F F B).trans e
    have h := P.isSmooth.mapPoint (e'.symm.toAlgHom.restrictScalars k)
      (RingHom.Etale.of_bijective e'.symm.bijective).formallyEtale
    rw [← hx, ← cancelBaseChange_comp_includeRight, ← mapPoint_comp, ← AlgHom.comp_assoc] at h
    refine .of_includeRight (L := K) (F := F) ?_
    convert h
    exact AlgHom.ext fun b ↦ (e'.symm_apply_apply (1 ⊗ₜ b)).symm
  equiv := (Algebra.TensorProduct.cancelBaseChange L K F F B).trans e
  mapPoint_point := by rw [cancelBaseChange_comp_includeRight, hx]

end OfTensor

variable (M : P.Model)

instance : Field M.field := M.instField
instance : Algebra k M.field := M.instAlgebra
instance : FiniteDimensional k M.field := M.instFinite
instance : Algebra M.field F := M.instAlgebraField
instance : IsScalarTower k M.field F := M.instTowerField
instance : CommRing M.ring := M.instRing
instance : Algebra k M.ring := M.instAlgebraRing
instance : Algebra M.field M.ring := M.instAlgebraFieldRing
instance : IsScalarTower k M.field M.ring := M.instTowerRing
instance : Algebra.FiniteType M.field M.ring := M.instFiniteType

/-- A model as a scheme over `k`. -/
def scheme : LisseEtale S k :=
  ⟨⟨.of k M.ring, Algebra.ofId k M.ring, M.point⟩, RingHom.finiteType_algebraMap.2
    (.trans (S := M.field) inferInstance inferInstance), M.isSmooth⟩

/-- The functions on a model as functions on the chart. -/
def functions : M.ring →ₐ[k] P.ring :=
  (M.equiv.toAlgHom.restrictScalars k).comp (Algebra.TensorProduct.includeRight.restrictScalars k)

theorem functions_injective : Function.Injective M.functions :=
  M.equiv.injective.comp
    (Algebra.TensorProduct.includeRight_injective (algebraMap M.field F).injective)

/-- The map from a chart to its model is surjective. -/
theorem comap_surjective : Function.Surjective (PrimeSpectrum.comap M.functions.toRingHom) :=
  fun x ↦ by
    obtain ⟨T, -, hT⟩ := exists_primeSpectrum_tensorProduct (R := M.field) (⊥ : PrimeSpectrum F) x
      (Subsingleton.elim _ _)
    exact ⟨T.comap M.equiv.symm.toAlgHom.toRingHom, .trans (PrimeSpectrum.ext (Ideal.ext fun b ↦
      iff_of_eq (congrArg (· ∈ T.asIdeal) (M.equiv.symm_apply_apply _)))) hT⟩

variable [Fintype k] [Algebra.IsAlgebraic k F]

/-- The map from a chart to its model. -/
def hom : (toAffine S F).obj P ⟶ (LisseEtale.toAffine S k).obj M.scheme where
  algHom := M.functions
  translation := 1
  translation_smul := (one_smul _ _).trans M.mapPoint_point.symm

variable {m : ℕ} {q : LisseEtale S k}

/-- A map from a model is determined by its restriction to the chart. -/
theorem hom_ext [S.IsAlgebraic] {e e' : M.scheme ⟶ q}
    (h : M.hom ≫ (LisseEtale.toAffine S k).map e = M.hom ≫ (LisseEtale.toAffine S k).map e') :
    e = e' := by
  refine LisseEtale.Hom.ext (AlgHom.ext fun b ↦ M.functions_injective congr(($h).algHom b)) ?_
  have h' : mapGroup M.functions e.translation * 1 = mapGroup M.functions e'.translation * 1 :=
    congr(($h).translation)
  exact mapGroup_injective M.functions_injective (mul_right_cancel h')

/-- A map from a model to a scheme `q` over `k` is étale, if the map from the chart to the extension
of scalars of `q` is étale. -/
theorem isEtale {e : M.scheme ⟶ q} {f : P ⟶ q.extend F m} (hf : IsEtale f)
    (h : (toAffine S F).map f ≫ extendProj m q = M.hom ≫ (LisseEtale.toAffine S k).map e) :
    LisseEtale.IsEtale e := by
  let e' : q.ring →ₐ[k] M.ring := e.algHom
  let f' : F ⊗[k] q.ring →ₐ[k] P.ring := f.algHom
  have h₁ (c : F) (b : q.ring) : f' (c ⊗ₜ b) = M.equiv (c ⊗ₜ e' b) := by
    have h₂ : f' (c ⊗ₜ 1) = algebraMap F P.ring c := by
      have := f.algHom_frobenius c
      rwa [hf.power_eq, zpow_zero] at this
    have h₃ : f' (1 ⊗ₜ b) = M.equiv (1 ⊗ₜ e' b) := congr(($h).algHom b)
    rw [← mul_one c, ← one_mul b, ← Algebra.TensorProduct.tmul_mul_tmul, map_mul, h₂, h₃, mul_one,
      one_mul, ← Algebra.smul_def, ← map_smul, smul_tmul', smul_eq_mul, mul_one]
  let u : M.field ⊗[k] q.ring →ₐ[M.field] M.ring :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _) e' fun _ _ ↦ Commute.all _ _
  have hu : u.toRingHom.Etale := by
    refine .of_tensorProduct_map F ?_
    let i := (Algebra.TensorProduct.comm M.field (M.field ⊗[k] q.ring) F).toRingEquiv.trans
      (Algebra.TensorProduct.cancelBaseChange k M.field F F q.ring).toRingEquiv
    let j := M.equiv.symm.toRingEquiv.trans
      (Algebra.TensorProduct.comm M.field F M.ring).toRingEquiv
    have : (Algebra.TensorProduct.map u (AlgHom.id M.field F)).toRingHom =
        (j.toRingHom.comp f'.toRingHom).comp i.toRingHom := by
      refine RingHom.ext fun x ↦ ?_
      induction x with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | tmul x c =>
        induction x with
        | zero => simp
        | add x y hx hy => rw [add_tmul, map_add, map_add, hx, hy]
        | tmul l b => simp [i, j, u, h₁, ← Algebra.smul_def, smul_tmul']
    rw [this]
    exact RingHom.Etale.stableUnderComposition _ _ (.of_bijective (f := i.toRingHom) i.bijective)
      (RingHom.Etale.stableUnderComposition _ _ hf.etale
        (.of_bijective (f := j.toRingHom) j.bijective))
  have : Algebra.Etale k M.field :=
    ⟨.of_isSeparable k M.field, Algebra.FinitePresentation.of_finiteType.1 inferInstance⟩
  have h₂ : e'.toRingHom = u.toRingHom.comp
      (Algebra.TensorProduct.includeRight : q.ring →ₐ[k] M.field ⊗[k] q.ring).toRingHom := by
    ext b
    simp [u]
  change e'.toRingHom.Etale
  rw [h₂]
  exact RingHom.Etale.stableUnderComposition _ _ .includeRight hu

/-- A map from a chart to a scheme over `k` factors through a larger model: the extension of scalars
of the model to a finite extension of its field. -/
theorem exists_factor [S.IsAlgebraic]
    (a : (toAffine S F).obj P ⟶ (LisseEtale.toAffine S k).obj q) :
    ∃ (M' : P.Model) (b : M'.scheme ⟶ M.scheme) (e : M'.scheme ⟶ q), LisseEtale.IsEtale b ∧
      M'.hom ≫ (LisseEtale.toAffine S k).map b = M.hom ∧
        M'.hom ≫ (LisseEtale.toAffine S k).map e = a := by
  let ε := M.equiv.symm.toAlgHom.restrictScalars k
  let a' : q.ring →ₐ[k] P.ring := a.algHom
  let t : S.Group P.ring := a.translation
  have := preservesFilteredColimits_group (S := S)
  have := preservesFilteredColimits_coyoneda q.ring
  obtain ⟨s₁, h₁⟩ := exists_map_tensorMap (k := k) (S.group ⋙ forget GrpCat) (mapGroup ε t)
  obtain ⟨s₂, h₂⟩ := exists_map_tensorMap (coyoneda.obj (.op q.ring))
    (CommAlgCat.ofHom (ε.comp a'))
  let K := IntermediateField.adjoin M.field (s₁ ∪ s₂ : Set F)
  have hK : (s₁ ∪ s₂ : Set F) ⊆ K := IntermediateField.subset_adjoin ..
  obtain ⟨(g : S.Group (K ⊗[M.field] M.ring)), hg⟩ := h₁ K (Set.subset_union_left.trans hK)
  obtain ⟨φ, hφ⟩ := h₂ K (Set.subset_union_right.trans hK)
  have : Algebra.IsAlgebraic M.field F := .tower_top (K := k) M.field
  have : FiniteDimensional M.field K :=
    IntermediateField.finiteDimensional_adjoin fun c _ ↦ Algebra.IsIntegral.isIntegral c
  have : FiniteDimensional k K := .trans k M.field K
  have : IsScalarTower k K F := .of_algebraMap_eq fun _ ↦ rfl
  let i : M.ring →ₐ[k] K ⊗[M.field] M.ring := Algebra.TensorProduct.includeRight.restrictScalars k
  let j := (M.equiv.toAlgHom.restrictScalars k).comp (tensorMap k M.field K F M.ring)
  have hj : j.comp i = M.functions := AlgHom.ext fun b ↦
    congrArg M.equiv ((Algebra.TensorProduct.map_tmul ..).trans (by rw [map_one]; rfl))
  have hg' : mapGroup j g = t := by
    refine (mapGroup_comp ..).trans ((congrArg (mapGroup _) hg).trans ?_)
    rw [← mapGroup_comp]
    exact congr(mapGroup $(AlgHom.ext M.equiv.apply_symm_apply) t).trans (mapGroup_id t)
  have hφ' : j.comp φ.hom = a' := AlgHom.ext fun c ↦
    (congrArg M.equiv congr(($hφ).hom c)).trans (M.equiv.apply_symm_apply _)
  have h₃ : g • mapPoint i M.point = mapPoint φ.hom q.point := by
    refine mapPoint_injective (f := j) (M.equiv.injective.comp
      (tensorMap_injective k M.field K F M.ring)) ?_
    rw [mapPoint_smul, hg', ← mapPoint_comp, ← mapPoint_comp, hj, hφ']
    exact congr(t • $(M.mapPoint_point)).trans a.translation_smul
  let M' : P.Model := ofTensor M.equiv (x := mapPoint i M.point) (by
    rw [← mapPoint_comp]
    exact congr(mapPoint $hj _).trans M.mapPoint_point)
  have hM' : M'.functions = j := cancelBaseChange_comp_includeRight K M.equiv
  let b : M'.scheme ⟶ M.scheme :=
    .mk (p := M'.scheme) (q := M.scheme) i (Subsingleton.elim _ _) 1 (one_smul _ _)
  let e : M'.scheme ⟶ q := .mk (p := M'.scheme) φ.hom (Subsingleton.elim _ _) g h₃
  have : Finite M.field := Module.finite_of_finite k
  have : Algebra.Etale M.field K :=
    ⟨.of_isSeparable M.field K, Algebra.FinitePresentation.of_finiteType.1 inferInstance⟩
  have hb : LisseEtale.IsEtale b := RingHom.Etale.includeRight (R := M.field) (A := K) (B := M.ring)
  refine ⟨M', b, e, hb, AffineScheme.hom_ext ?_ ?_, AffineScheme.hom_ext ?_ ?_⟩
  · exact (congrArg (AlgHom.comp · i) hM').trans hj
  · exact (mul_one _).trans (map_one _)
  · exact (congrArg (AlgHom.comp · φ.hom) hM').trans hφ'
  · exact (mul_one _).trans (congr(mapGroup $hM' g).trans hg')

theorem frobenius_zpow_algebraMap (i : ℤ) (c : M.field) :
    (frobenius k F ^ i) (algebraMap M.field F c) =
      algebraMap M.field F ((FiniteField.frobeniusAlgEquivOfAlgebraic k M.field ^ i) c) := by
  have key (i : ℕ) (c : M.field) : (frobenius k F ^ i) (algebraMap M.field F c) =
      algebraMap M.field F ((FiniteField.frobeniusAlgEquivOfAlgebraic k M.field ^ i) c) := by
    rw [AlgEquiv.coe_pow, AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
      FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
    exact (map_pow (algebraMap M.field F) c _).symm
  obtain ⟨i, rfl | rfl⟩ := i.eq_nat_or_neg
  · exact_mod_cast key i c
  · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    refine (AlgEquiv.symm_apply_eq (frobenius k F ^ i)).2 ?_
    rw [key]
    exact congrArg _ (AlgEquiv.apply_symm_apply
      (FiniteField.frobeniusAlgEquivOfAlgebraic k M.field ^ i) c).symm

/-- A map from a chart `Q` to a model of a chart `P` and a power of the Frobenius automorphism give
a map from `Q` to `P`, if they agree on the field of the model. -/
theorem exists_lift {Q : Chart S F}
    (a : (toAffine S F).obj Q ⟶ (LisseEtale.toAffine S k).obj M.scheme) (i : ℤ)
    (h : Q.level ≤ P.level) (ha : ∀ c : M.field, a.algHom (algebraMap M.field M.ring c) =
      algebraMap F Q.ring ((frobenius k F ^ i).symm (algebraMap M.field F c))) :
    ∃ f : Q ⟶ P, f.power = i ∧ (toAffine S F).map f ≫ M.hom = a := by
  let φ := frobenius k F ^ i
  let a' : M.ring →ₐ[k] Q.ring := a.algHom
  let g : S.Group Q.ring := a.translation
  let : Algebra M.field Q.ring := (a'.toRingHom.comp (algebraMap M.field M.ring)).toAlgebra
  let a₁ : F →ₐ[M.field] Q.ring := ⟨(algebraMap F Q.ring).comp φ.symm.toAlgHom.toRingHom,
    fun c ↦ (ha c).symm⟩
  let a₂ : M.ring →ₐ[M.field] Q.ring := ⟨a'.toRingHom, fun _ ↦ rfl⟩
  let f₀ : P.ring →+* Q.ring := (Algebra.TensorProduct.productMap a₁ a₂).toRingHom.comp
    M.equiv.symm.toRingEquiv.toRingHom
  have h₁ (c : F) (b : M.ring) :
      f₀ (M.equiv (c ⊗ₜ b)) = algebraMap F Q.ring (φ.symm c) * a' b :=
    (congrArg (Algebra.TensorProduct.productMap a₁ a₂) (M.equiv.symm_apply_apply _)).trans
      (Algebra.TensorProduct.productMap_apply_tmul ..)
  have h₂ (c : F) : f₀ (algebraMap F P.ring c) = algebraMap F Q.ring (φ.symm c) :=
    (congrArg f₀ (M.equiv.commutes c).symm).trans ((h₁ c 1).trans (by rw [map_one, mul_one]))
  let f : P.ring →ₐ[k] Q.ring := ⟨f₀, fun c ↦ by
    change f₀ (algebraMap k P.ring c) = _
    rw [IsScalarTower.algebraMap_apply k F P.ring, h₂, AlgEquiv.commutes,
      ← IsScalarTower.algebraMap_apply]⟩
  have hf : f.comp M.functions = a' :=
    AlgHom.ext fun b ↦ (h₁ 1 b).trans (by rw [map_one, map_one, one_mul])
  have hg : g • Q.point = mapPoint f P.point := by
    refine a.translation_smul.trans ?_
    rw [← M.mapPoint_point]
    exact (congrArg (mapPoint · M.point) hf.symm).trans (mapPoint_comp ..)
  exact ⟨.mk f i (fun c ↦ (h₂ _).trans (congrArg _ (φ.symm_apply_apply c))) g hg h, rfl,
    AffineScheme.hom_ext hf ((congrArg (· * g) (map_one (mapGroup f))).trans (one_mul g))⟩

/-- The powers of the Frobenius automorphism whose exponents are multiples of the degree of the
field of a model act on the chart over the model. -/
theorem exists_frobenius (i : ℤ) : ∃ ψ : P ⟶ P, ψ.power = i * Module.finrank k M.field ∧
    (toAffine S F).map ψ ≫ M.hom = M.hom := by
  refine M.exists_lift M.hom _ le_rfl fun c ↦ ?_
  have h : M.functions (algebraMap M.field M.ring c) =
      algebraMap F P.ring (algebraMap M.field F c) :=
    (congrArg M.equiv (Algebra.TensorProduct.tmul_one_eq_one_tmul c).symm).trans
      (M.equiv.commutes (algebraMap M.field F c))
  refine h.trans (congrArg _ ((AlgEquiv.eq_symm_apply _).2 ?_))
  have : Finite M.field := Module.finite_of_finite k
  rw [frobenius_zpow_algebraMap, mul_comm, zpow_mul, zpow_natCast,
    ← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic k M.field, pow_orderOf_eq_one, one_zpow]
  rfl

end Model

/-- Every chart of an algebraic quotient stack over a finite field has a model. -/
theorem nonempty_model [Fintype k] [Algebra.IsAlgebraic k F] [S.IsAlgebraic] (P : Chart S F) :
    Nonempty P.Model := by
  have : Algebra.FinitePresentation F P.ring :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  let T := Algebra.Presentation.ofFinitePresentation F P.ring
  let L := IntermediateField.adjoin k T.coeffs
  have : T.HasCoeffs L := ⟨fun c hc ↦ ⟨⟨c, IntermediateField.subset_adjoin _ _ hc⟩, rfl⟩⟩
  let B := T.ModelOfHasCoeffs L
  let e : F ⊗[L] B ≃ₐ[F] P.ring := T.tensorModelOfHasCoeffsEquiv L
  have := preservesFilteredColimits_space (S := S)
  obtain ⟨s, h⟩ := exists_map_tensorMap (k := k) S.space
    (mapPoint (e.symm.toAlgHom.restrictScalars k) P.point)
  let K := IntermediateField.adjoin L (s : Set F)
  obtain ⟨(x : S.Points (K ⊗[L] B)), hx⟩ := h K (IntermediateField.subset_adjoin ..)
  have : Finite T.coeffs := T.finite_coeffs
  have : FiniteDimensional k L :=
    IntermediateField.finiteDimensional_adjoin fun c _ ↦ Algebra.IsIntegral.isIntegral c
  have : Algebra.IsAlgebraic L F := .tower_top (K := k) L
  have : FiniteDimensional L K :=
    IntermediateField.finiteDimensional_adjoin fun c _ ↦ Algebra.IsIntegral.isIntegral c
  have : FiniteDimensional k K := .trans k L K
  have : IsScalarTower k K F := .of_algebraMap_eq fun _ ↦ rfl
  refine ⟨Model.ofTensor e (x := x) ?_⟩
  rw [mapPoint_comp]
  refine (congrArg (mapPoint _) hx).trans ?_
  rw [← mapPoint_comp]
  exact congr(mapPoint $(AlgHom.ext e.apply_symm_apply) P.point).trans (mapPoint_id _)

end WebsterWilliamson.QuotientStack.Chart
