/-
Families of topological vector spaces over the complexification of a supermanifold.
-/
import Canon.Lemmas.FurtherTheory.StolzTeichner.Families
import Canon.Lemmas.Published5.Complexification
import Canon.Lemmas.Published5.ComplexSupermanifold
import Canon.Lemmas.Supergeometry.FunctionsSheaf.Topology
import Canon.Supergeometry.ModuleSheaf

/-!
# Families over the complexification of a supermanifold

The complexification of a real supermanifold has the complex combinations of its functions as
functions. The families of topological vector spaces over it are the families over the real
supermanifold with a square root of `-1`.

## Main definitions

* `FurtherNotions.ComplexFamilies.complexification S`: the complexification of `S`.
* `FurtherNotions.ComplexFamilies.realFamily V`: a family over it as a family over `S`, with the
  multiplication by `i` as the operator `imaginaryUnit V`.
* `FurtherNotions.ComplexFamilies.complexFamily J`: a family over `S` with a square root `J` of `-1` as
  a family over the complexification.

## Main results

* `FurtherNotions.ComplexFamilies.continuous_one_tmul`, `FurtherNotions.ComplexFamilies.continuous_re`: the
  real functions have the topology of a subspace of the complex ones.
-/

open TopologicalSpace TensorProduct Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace FurtherNotions.ComplexFamilies

open Published5 Published5.ComplexTensor FurtherTheory

/-- The complexification of a real superalgebra. -/
def algebra (A : SuperCommAlgebra.{u}) : ComplexSuperalgebra.{u} where
  toSuperCommAlgebra := Complexification.algebra A
  complexAlgebra := Algebra.TensorProduct.leftAlgebra
  coe_smul := algebraMap_smul (R := ℝ) (M := ℂ ⊗[ℝ] A) ℂ
  parity_smul := map_smul (Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) A.parity.toAlgHom)

/-- The complexification of a homomorphism. -/
def hom {A B : SuperCommAlgebra.{u}} (f : SuperCommAlgebra.Hom A B) :
    ComplexSuperalgebra.Hom (algebra A) (algebra B) where
  toAlgHom := Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) f.toAlgHom
  map_parity := (Complexification.hom f).map_parity

variable {S : Supermanifold.{u}}

open Complexification in
theorem grassmannEquiv_triv (t : S.Trivialization) {V : Opens (EuclideanSpace ℝ (Fin S.evenDim))}
    (hV : V ≤ t.image) (z : ℂ ⊗[ℝ] S.functions (Supermanifold.chartPreimage t.chart V)) (y : V) :
    (grassmannEquiv _ _ V (Algebra.TensorProduct.congr (.refl : ℂ ≃ₐ[ℂ] ℂ) (t.triv V hV) z)).1 y =
      ofRealExterior _ ((t.triv V hV (re z)).1 y) +
        Complex.I • ofRealExterior _ ((t.triv V hV (im z)).1 y) :=
  (grassmannHom_apply _ y).trans (congrArg₂ (fun a b => ofRealExterior S.oddDim (a.1 y) +
    Complex.I • ofRealExterior S.oddDim (b.1 y)) (re_map (t.triv V hV).toAlgHom z)
      (im_map (t.triv V hV).toAlgHom z))

open Complexification in
/-- A trivialisation of the functions also trivialises the complexified functions. -/
def complexTriv (t : S.Trivialization) :
    SuperTrivialization (fun U => algebra (S.functions U)) (fun h => hom (S.restrict h))
      S.evenDim S.oddDim where
  domain := t.domain
  image := t.image
  chart := t.chart
  triv V hV := (Algebra.TensorProduct.congr AlgEquiv.refl (t.triv V hV)).trans
    (grassmannEquiv _ _ V)
  triv_parity V hV z y := by
    have hp : ∀ a, ofRealExterior S.oddDim ((t.triv V hV ((S.functions _).parity a)).1 y) =
        CliffordAlgebra.involute (ofRealExterior S.oddDim ((t.triv V hV a).1 y)) := fun a =>
      (congrArg _ (congrFun (t.triv_parity V hV a) y)).trans (involute_ofRealExterior _).symm
    refine (grassmannEquiv_triv t hV _ y).trans
      (Eq.trans ?_ (congrArg _ (grassmannEquiv_triv t hV z y)).symm)
    refine (congrArg₂ (fun a b => ofRealExterior S.oddDim ((t.triv V hV a).1 y) +
      Complex.I • ofRealExterior S.oddDim ((t.triv V hV b).1 y))
      (re_map (S.functions _).parity.toAlgHom z)
      (im_map (S.functions _).parity.toAlgHom z)).trans ?_
    refine (congrArg₂ (fun a b => a + Complex.I • b) (hp (re z)) (hp (im z))).trans ?_
    rw [map_add, map_smul]
  triv_restrict V V' h h' z y := by
    refine (grassmannEquiv_triv t _ _ y).trans
      (Eq.trans ?_ (grassmannEquiv_triv t h' z ⟨y.1, h y.2⟩).symm)
    refine (congrArg₂ (fun a b => ofRealExterior S.oddDim ((t.triv V (h.trans h') a).1 y) +
      Complex.I • ofRealExterior S.oddDim ((t.triv V (h.trans h') b).1 y))
      (re_map (S.restrict _).toAlgHom z) (im_map (S.restrict _).toAlgHom z)).trans ?_
    exact congrArg₂ (fun a b => ofRealExterior S.oddDim a + Complex.I • ofRealExterior S.oddDim b)
      (t.triv_restrict V V' h h' (re z) y) (t.triv_restrict V V' h h' (im z) y)

variable (S) in
/-- The complexification of a real supermanifold: the same space, with the complex combinations of
the functions. -/
abbrev complexification : CSManifold.{u} where
  space := S.space
  functions U := algebra (S.functions U)
  restrict h := hom (S.restrict h)
  restrict_refl := (Complexification.complexification S).restrict_refl
  restrict_restrict := (Complexification.complexification S).restrict_restrict
  glue := (Complexification.complexification S).glue
  evenDim := S.evenDim
  oddDim := S.oddDim
  locallyTrivial x := ⟨complexTriv (.ofChart S x), S.mem_chartDomain x⟩

variable (S) in
theorem forget_complexification : ComplexSupermanifold.forget (complexification S) =
    Complexification.complexification S :=
  rfl

section Topology

variable {U : Opens S.space} {V : Opens (EuclideanSpace ℝ (Fin S.evenDim))} {X : Type*}
  {l : Filter X}

open CSManifold (coefficient)

theorem coefficient_complexTriv (t : S.Trivialization) (hV : V ≤ t.image)
    (hU : Supermanifold.chartPreimage t.chart V ≤ U) (s : Finset (Fin S.oddDim))
    (z : ℂ ⊗[ℝ] S.functions U) (y : EuclideanSpace ℝ (Fin S.evenDim)) :
    coefficient (S := complexification S) (complexTriv t) hV hU s z y =
      ⟨t.coefficient hV hU s (re z) y, t.coefficient hV hU s (im z) y⟩ := by
  by_cases hy : y ∈ V
  · rw [Supermanifold.Trivialization.coefficient, dif_pos hy,
      Supermanifold.Trivialization.coefficient, dif_pos hy]
    refine (dif_pos hy).trans ((Complexification.repr_grassmannHom _ ⟨y, hy⟩ s).trans ?_)
    have h₁ := (re_map (t.triv V hV).toAlgHom _).trans
      (congrArg (t.triv V hV) (re_map (S.restrict hU).toAlgHom z))
    have h₂ := (im_map (t.triv V hV).toAlgHom _).trans
      (congrArg (t.triv V hV) (im_map (S.restrict hU).toAlgHom z))
    exact congrArg₂ (fun a b : Supermanifold.grassmannFunctions S.evenDim S.oddDim V =>
      (⟨(Supermanifold.grassmannBasis S.oddDim).repr (a.1 ⟨y, hy⟩) s,
        (Supermanifold.grassmannBasis S.oddDim).repr (b.1 ⟨y, hy⟩) s⟩ : ℂ)) h₁ h₂
  · rw [Supermanifold.Trivialization.coefficient, dif_neg hy,
      Supermanifold.Trivialization.coefficient, dif_neg hy]
    exact dif_neg hy

theorem tendstoUniformlyOn_coefficient {M : CSManifold.{u}} {U : Opens M.space}
    {F : X → M.functions U} {a : M.functions U}
    (h : Tendsto F l (@nhds _ (M.functionsTopology U) a))
    (t : M.Trivialization M.evenDim M.oddDim) {V : Opens (EuclideanSpace ℝ (Fin M.evenDim))}
    (hV : V ≤ t.image) (hU : Supermanifold.chartPreimage t.chart V ≤ U)
    (s : Finset (Fin M.oddDim)) (k : ℕ) {K : Set (EuclideanSpace ℝ (Fin M.evenDim))}
    (hK : IsCompact K) (hKV : K ⊆ V) :
    TendstoUniformlyOn (fun x => iteratedFDeriv ℝ k (coefficient t hV hU s (F x)))
      (iteratedFDeriv ℝ k (coefficient t hV hU s a)) l K := by
  let := M.functionsTopology U
  have hc : Continuous fun a => UniformFun.ofFun fun z : K =>
      iteratedFDeriv ℝ k (coefficient t hV hU s a) z.1 :=
    continuous_iff_le_induced.2 (iInf_le_of_le t (iInf_le_of_le V (iInf_le_of_le hV
      (iInf_le_of_le hU (iInf_le_of_le s (iInf_le_of_le k (iInf_le_of_le K (iInf_le_of_le hK
        (iInf_le_of_le hKV le_rfl)))))))))
  exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.2
    (UniformFun.tendsto_iff_tendstoUniformly.1 ((hc.tendsto a).comp h))

/-- Taking real parts of functions is continuous. -/
theorem continuous_re : Continuous[(complexification S).functionsTopology U,
    Supermanifold.functionsTopology S U] (re : ℂ ⊗[ℝ] S.functions U → S.functions U) := by
  let := (complexification S).functionsTopology U
  let := Supermanifold.functionsTopology S U
  refine continuous_iff_continuousAt.2 fun a => Supermanifold.tendsto_functions_iff.2 fun i =>
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.2 ?_
  have h := tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.1
    ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ
      (fun _ : Fin i.order => EuclideanSpace ℝ (Fin S.evenDim)) ℂ ℝ
        Complex.reCLM).uniformContinuous.comp_tendstoUniformlyOn
          (tendstoUniformlyOn_coefficient (M := complexification S) (tendsto_id (x := 𝓝 a))
            (complexTriv i.triv) i.region_le i.preimage_le i.monomial i.order i.isCompact i.subset))
  have key : ∀ (b : ℂ ⊗[ℝ] S.functions U) (z : i.compactSet), i.deriv (re b) z =
      Complex.reCLM.compContinuousMultilinearMap (iteratedFDeriv ℝ i.order
        (coefficient (S := complexification S) (complexTriv i.triv) i.region_le i.preimage_le
          i.monomial b) z.1) := fun b z => by
    rw [← ContinuousLinearMap.iteratedFDeriv_comp_left (n := i.order) _ ?_ le_rfl]
    · refine congrArg (iteratedFDeriv ℝ i.order · z.1) (funext fun y => ?_)
      rw [Function.comp_apply, coefficient_complexTriv]
      rfl
    · rw [funext (coefficient_complexTriv i.triv i.region_le i.preimage_le i.monomial b)]
      exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp _
        ((i.triv.contDiffAt_coefficient _ _ _ (re b) (i.subset z.2)).prodMk
          (i.triv.contDiffAt_coefficient _ _ _ (im b) (i.subset z.2)))
  exact (congrArg₂ (fun F f => TendstoUniformly F f (𝓝 a)) (funext fun b => funext (key b))
    (funext (key a))).mpr h

theorem im_eq_re {A : Type*} [Ring A] [Algebra ℝ A] (z : ℂ ⊗[ℝ] A) :
    im z = re (-Complex.I • z) := by
  induction z with
  | zero => simp
  | tmul c a => simp [TensorProduct.smul_tmul']
  | add z w hz hw => rw [map_add, hz, hw, smul_add, map_add]

/-- Taking imaginary parts of functions is continuous. -/
theorem continuous_im : Continuous[(complexification S).functionsTopology U,
    Supermanifold.functionsTopology S U] (im : ℂ ⊗[ℝ] S.functions U → S.functions U) := by
  let := (complexification S).functionsTopology U
  let := Supermanifold.functionsTopology S U
  have h := (CSManifold.continuousSMul_functions (S := complexification S) U).continuous_smul.comp
    (continuous_const (y := -Complex.I) |>.prodMk continuous_id)
  rw [show (im : ℂ ⊗[ℝ] S.functions U → S.functions U) = re ∘ fun z => -Complex.I • z from
    funext im_eq_re]
  exact continuous_re.comp h

theorem coefficient_one_tmul (t : S.Trivialization) (hV : V ≤ t.image)
    (hU : Supermanifold.chartPreimage t.chart V ≤ U) (s : Finset (Fin S.oddDim))
    (a : S.functions U) :
    coefficient (S := complexification S) (complexTriv t) hV hU s ((1 : ℂ) ⊗ₜ[ℝ] a) =
      Complex.ofRealCLM ∘ t.coefficient hV hU s a := by
  funext y
  rw [coefficient_complexTriv, re_tmul, im_tmul, Supermanifold.Trivialization.coefficient_smul,
    Supermanifold.Trivialization.coefficient_smul]
  simp [Complex.ext_iff]

/-- The real functions are a subspace of the complex ones. -/
theorem continuous_one_tmul : Continuous[Supermanifold.functionsTopology S U,
    (complexification S).functionsTopology U]
      fun a : S.functions U => ((1 : ℂ) ⊗ₜ[ℝ] a : ℂ ⊗[ℝ] S.functions U) := by
  let := Supermanifold.functionsTopology S U
  let := (complexification S).functionsTopology U
  refine continuous_iff_continuousAt.2 fun a => CSManifold.tendsto_functions_of_local
    fun x hx => ?_
  let t := Supermanifold.Trivialization.ofChart S x
  let t' : (complexification S).Trivialization S.evenDim S.oddDim := complexTriv t
  let V : Opens S.space := U ⊓ t.domain
  have hV : V ≤ U := inf_le_left
  refine ⟨V, hV, ⟨hx, S.mem_chartDomain x⟩, ?_⟩
  let := Supermanifold.functionsTopology S V
  have hF : Tendsto (fun b => S.restrict hV b) (𝓝 a) (𝓝 (S.restrict hV a)) :=
    (Supermanifold.continuous_restrict_functions hV).tendsto a
  have e : ∀ b, (complexification S).restrict hV ((1 : ℂ) ⊗ₜ[ℝ] b) =
      (1 : ℂ) ⊗ₜ[ℝ] S.restrict hV b := fun b =>
    Algebra.TensorProduct.map_tmul (AlgHom.id ℂ ℂ) (S.restrict hV).toAlgHom 1 b
  rw [funext e, e]
  refine CSManifold.tendsto_pullback_of_le (.id (complexification S)) t' (U := V) inf_le_right
    (F := fun b => (1 : ℂ) ⊗ₜ[ℝ] S.restrict hV b) (a := (1 : ℂ) ⊗ₜ[ℝ] S.restrict hV a)
      fun (s : Finset (Fin S.oddDim)) (w : List (Fin S.evenDim)) =>
        ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.2 fun K hK => ?_
  let i : S.DerivIndex V :=
    { triv := t
      region := t'.coords V
      region_le := t'.coords_le V
      preimage_le := t'.preimage_coords_le V
      monomial := s
      order := w.length
      compactSet := Subtype.val '' K
      isCompact := hK.image continuous_subtype_val
      subset := Subtype.coe_image_subset _ K }
  let L : S.JetSpace w.length →L[ℝ] ℂ := Complex.ofRealCLM ∘L ContinuousMultilinearMap.apply ℝ
    (fun _ => EuclideanSpace ℝ (Fin S.evenDim)) ℝ fun j => EuclideanSpace.single (w.get j) 1
  have key : ∀ (b : S.functions V) z (hz : z ∈ K), L (i.deriv b ⟨z.1, z, hz, rfl⟩) =
      toContinuousMap (derivative w (coeffFunction s (t'.onCoords V ((1 : ℂ) ⊗ₜ[ℝ] b)))) z :=
    fun b z hz => by
    have h := iteratedFDeriv_extendZero
      (coeffFunction s (t'.onCoords V ((1 : ℂ) ⊗ₜ[ℝ] b))) w.get z
    rw [List.ofFn_get] at h
    have h₁ := CSManifold.iteratedFDeriv_coefficient (S := complexification S) t' (t'.coords_le V)
      (t'.preimage_coords_le V) s ((1 : ℂ) ⊗ₜ[ℝ] b) w.length z.2
    have h₂ := (congrArg (iteratedFDeriv ℝ w.length · z.1) (coefficient_one_tmul t i.region_le
      i.preimage_le s b)).trans (ContinuousLinearMap.iteratedFDeriv_comp_left (n := w.length) _
        (t.contDiffAt_coefficient i.region_le i.preimage_le s b z.2) le_rfl)
    exact ((congrArg (fun M => M fun j => EuclideanSpace.single (w.get j) 1)
      (h₂.symm.trans h₁) :)).trans h
  intro u hu
  filter_upwards [L.uniformContinuous.comp_tendstoUniformly
    (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1
      (Supermanifold.tendsto_functions_iff.1 hF i)) u hu] with b hb z hz
  have := hb ⟨z.1, z, hz, rfl⟩
  rw [Function.comp_apply, Function.comp_apply, key _ z hz, key _ z hz] at this
  exact this

end Topology

instance (V : FurtherTheory.ModuleSheaf (complexification S)) (U : Opens S.space) :
    Module ((complexification S).functions U) (V.sections U) :=
  V.module U

instance (V : FurtherTheory.ModuleSheaf (complexification S)) (U : Opens S.space) :
    IsScalarTower ℂ ((complexification S).functions U) (V.sections U) :=
  V.isScalarTower U

/-- The real functions in the complex ones. -/
def ofReal (U : Opens S.space) : S.functions U →+* (complexification S).functions U :=
  (Algebra.TensorProduct.includeRight : S.functions U →ₐ[ℝ] ℂ ⊗[ℝ] S.functions U).toRingHom

theorem ofReal_smul (U : Opens S.space) (r : ℝ) (a : S.functions U) :
    ofReal U (r • a) = (r : ℂ) • ofReal U a := by
  change (1 : ℂ) ⊗ₜ[ℝ] (r • a) = (r : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] a : ℂ ⊗[ℝ] S.functions U)
  rw [TensorProduct.smul_tmul', ← TensorProduct.smul_tmul, Complex.real_smul, smul_eq_mul]

section RealFamily

variable (V : FurtherTheory.ModuleSheaf (complexification S))

/-- A family over the complexification of `S` as a family over `S`. -/
def realFamily : Supermanifold.ModuleSheaf S where
  sections := V.sections
  module U := Module.compHom (V.sections U) (ofReal U)
  realModule U := Module.complexToReal (V.sections U)
  isScalarTower U :=
    @IsScalarTower.mk _ _ _ _ (_) (_) fun r a x => (congrArg (· • x) (ofReal_smul U r a)).trans
      (smul_assoc (r : ℂ) (ofReal U a) x)
  continuousRealSMul U := ⟨(Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd⟩
  continuous_smul U := by
    let := Supermanifold.functionsTopology S U
    let := (complexification S).functionsTopology U
    exact (V.continuous_smul U).comp (continuous_one_tmul.prodMap continuous_id)
  parity U := (V.parity U).restrictScalars ℝ
  parity_parity := V.parity_parity
  parity_smul U a := V.parity_smul U (ofReal U a)
  continuous_parity := V.continuous_parity
  restrict h := (V.restrict h).restrictScalars ℝ
  restrict_refl := V.restrict_refl
  restrict_restrict := V.restrict_restrict
  restrict_smul h a x :=
    (V.restrict_smul h (ofReal _ a) x).trans (congrArg (· • V.restrict h x)
      (Algebra.TensorProduct.map_tmul (AlgHom.id ℂ ℂ) (S.restrict h).toAlgHom 1 a))
  restrict_parity := V.restrict_parity
  continuous_restrict := V.continuous_restrict
  glue := V.glue
  isInducing_restrict := V.isInducing_restrict

/-- The multiplication of its sections by `i`. -/
def imaginaryUnit : (realFamily V).Operator (realFamily V) where
  app U := (Complex.I • (LinearMap.id : V.sections U →ₗ[ℂ] V.sections U)).restrictScalars ℝ
  continuous U := continuous_const_smul (T := V.sections U) Complex.I
  natural h x := ((V.restrict h).map_smul Complex.I x).symm
  map_smul U a := SMulCommClass.smul_comm (α := V.sections U) Complex.I (ofReal U a)
  map_parity U x := ((V.parity U).map_smul Complex.I x).symm

end RealFamily

section ComplexFamily

variable {W : Supermanifold.ModuleSheaf S} (J : W.Operator W)
  (hJJ : ∀ U x, J.app U (J.app U x) = -x)

/-- The action of the complex numbers by an operator of square `-1`. -/
def scalars (U : Opens S.space) : ℂ →ₐ[ℝ] Module.End ℝ (W.sections U) :=
  Complex.lift ⟨J.app U, LinearMap.ext (hJJ U)⟩

theorem scalars_apply (U : Opens S.space) (c : ℂ) (x : W.sections U) :
    scalars J hJJ U c x = c.re • x + c.im • J.app U x := by
  simp [scalars, Complex.lift_apply, Complex.liftAux_apply]

theorem scalars_smul (U : Opens S.space) (c : ℂ) (a : S.functions U) (x : W.sections U) :
    scalars J hJJ U c (a • x) = a • scalars J hJJ U c x := by
  rw [scalars_apply, scalars_apply, J.map_smul, smul_add, smul_comm a c.re, smul_comm a c.im]

/-- The action of the complex functions. -/
def action (U : Opens S.space) :
    ℂ ⊗[ℝ] S.functions U →ₐ[ℝ] Module.End ℝ (W.sections U) :=
  Algebra.TensorProduct.lift (scalars J hJJ U) (Algebra.lsmul ℝ ℝ (W.sections U)) fun c a =>
    LinearMap.ext fun x => scalars_smul J hJJ U c a x

theorem action_apply (U : Opens S.space) (z : ℂ ⊗[ℝ] S.functions U) (x : W.sections U) :
    action J hJJ U z x = re z • x + J.app U (im z • x) := by
  induction z with
  | zero => simp
  | tmul c a =>
    refine (LinearMap.congr_fun (Algebra.TensorProduct.lift_tmul _ _ _ c a) x).trans ?_
    rw [re_tmul, im_tmul, smul_assoc, smul_assoc, map_smul]
    exact scalars_apply J hJJ U c (a • x)
  | add z w hz hw =>
    rw [map_add, LinearMap.add_apply, hz, hw, map_add, map_add, add_smul, add_smul, map_add]
    abel

theorem action_smul (U : Opens S.space) (c : ℂ) (z : ℂ ⊗[ℝ] S.functions U) :
    action J hJJ U (c • z) = scalars J hJJ U c * action J hJJ U z := by
  induction z with
  | zero => simp
  | tmul d a =>
    refine ((congrArg (action J hJJ U) (TensorProduct.smul_tmul' c d a)).trans
      (Algebra.TensorProduct.lift_tmul _ _ _ (c * d) a)).trans ?_
    rw [map_mul, mul_assoc]
    exact congrArg _ (Algebra.TensorProduct.lift_tmul _ _ _ d a).symm
  | add z w hz hw => rw [smul_add, map_add, hz, hw, map_add, mul_add]

/-- The sections as a module over the complex functions. -/
abbrev functionsModule (U : Opens S.space) :
    Module ((complexification S).functions U) (W.sections U) :=
  Module.compHom (W.sections U) (action J hJJ U).toRingHom

/-- The sections as a complex vector space. -/
abbrev complexModule (U : Opens S.space) : Module ℂ (W.sections U) :=
  Module.compHom (W.sections U) (scalars J hJJ U).toRingHom

/-- A family over `S` with an operator of square `-1` as a family over the complexification. -/
def complexFamily : FurtherTheory.ModuleSheaf (complexification S) where
  sections := W.sections
  module := functionsModule J hJJ
  complexModule := complexModule J hJJ
  isScalarTower U :=
    let := complexModule J hJJ U
    let := functionsModule J hJJ U
    ⟨fun c z x => LinearMap.congr_fun (action_smul J hJJ U c z) x⟩
  locallyConvexSpace U := by
    have h : @Module.complexToReal _ _ (complexModule J hJJ U) = W.realModule U :=
      Module.ext' _ _ fun r x => by
        refine (scalars_apply J hJJ U r x).trans ?_
        rw [Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero]
    rw [h]
    exact W.locallyConvexSpace U
  continuous_smul U := by
    let := Supermanifold.functionsTopology S U
    let := (complexification S).functionsTopology U
    refine Continuous.congr ?_ fun p => (action_apply J hJJ U p.1 p.2).symm
    exact ((W.continuous_smul U).comp (continuous_re.prodMap continuous_id)).add
      ((J.continuous U).comp ((W.continuous_smul U).comp (continuous_im.prodMap continuous_id)))
  parity U :=
    let := complexModule J hJJ U
    { toFun := W.parity U
      map_add' := map_add (W.parity U)
      map_smul' := fun c x => by
        change W.parity U (scalars J hJJ U c x) = scalars J hJJ U c (W.parity U x)
        rw [scalars_apply, scalars_apply, map_add, map_smul, map_smul, J.map_parity] }
  parity_parity := W.parity_parity
  parity_smul U z x := by
    refine (congrArg (W.parity U) (action_apply J hJJ U z x)).trans (Eq.trans ?_
      (action_apply J hJJ U _ (W.parity U x)).symm)
    rw [map_add, W.parity_smul, ← J.map_parity, W.parity_smul]
    exact (congrArg₂ (fun a b => a • W.parity U x + J.app U (b • W.parity U x))
      (re_map (S.functions U).parity.toAlgHom z) (im_map (S.functions U).parity.toAlgHom z)).symm
  continuous_parity := W.continuous_parity
  restrict {U U'} h :=
    let := complexModule J hJJ U
    let := complexModule J hJJ U'
    { toFun := W.restrict h
      map_add' := map_add (W.restrict h)
      map_smul' := fun c x => by
        change W.restrict h (scalars J hJJ U' c x) = scalars J hJJ U c (W.restrict h x)
        rw [scalars_apply, scalars_apply, map_add, map_smul, map_smul, J.natural] }
  restrict_refl := W.restrict_refl
  restrict_restrict := W.restrict_restrict
  restrict_smul {U U'} h z x := by
    refine (congrArg (W.restrict h) (action_apply J hJJ U' z x)).trans (Eq.trans ?_
      (action_apply J hJJ U _ (W.restrict h x)).symm)
    rw [map_add, W.restrict_smul, ← J.natural, W.restrict_smul]
    exact (congrArg₂ (fun a b => a • W.restrict h x + J.app U (b • W.restrict h x))
      (re_map (S.restrict h).toAlgHom z) (im_map (S.restrict h).toAlgHom z)).symm
  restrict_parity := W.restrict_parity
  glue := W.glue
  isInducing_restrict := W.isInducing_restrict

end ComplexFamily

end FurtherNotions.ComplexFamilies
