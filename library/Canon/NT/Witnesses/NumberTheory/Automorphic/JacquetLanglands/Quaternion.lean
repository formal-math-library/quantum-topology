import Canon.NumberTheory.Automorphic.JacquetLanglands.Quaternion
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.MatrixAlgebra
import Mathlib.Topology.Instances.Matrix

noncomputable section

open MeasureTheory Filter QuaternionAlgebra TensorProduct AutomorphicForm.Quaternion
open scoped RestrictedProduct

namespace NT.Witnesses.NumberTheory.Automorphic.JacquetLanglands.Quaternion

section Hecke

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (Kc : Subgroup G)
  [hK : Fact (IsOpen (Kc : Set G) ∧ IsCompact (Kc : Set G))]

theorem isOpen_K : IsOpen (Kc : Set G) := hK.out.1

theorem isCompact_K : IsCompact (Kc : Set G) := hK.out.2

/-- `K` as a compact set with non-empty interior. -/
def Kpos : TopologicalSpace.PositiveCompacts G :=
  ⟨⟨Kc, isCompact_K Kc⟩, by
    show (interior (Kc : Set G)).Nonempty
    rw [(isOpen_K Kc).interior_eq]
    exact ⟨1, Kc.one_mem⟩⟩

/-- The Haar measure `dg` on `G` with `vol(K) = 1`. -/
def haarK : Measure G := Measure.haarMeasure (Kpos Kc)

instance instIsHaarMeasureHaarK : (haarK Kc).IsHaarMeasure := by
  unfold haarK; infer_instance

theorem haarK_K : haarK Kc Kc = 1 := Measure.haarMeasure_self

/-- `ρ(f)φ(g) = ∫ φ(g ι(h)) f(h) dμ(h)` for `ι : G → X`. -/
def localAct {X : Type*} [Group X] (ι : G →* X) (μ : Measure G) (f : G → ℂ) (φ : X → ℂ)
    (g : X) : ℂ :=
  ∫ h, φ (g * ι h) * f h ∂μ

/-- `vol(K)`. -/
def volK : ℝ := (haarK Kc).real Kc

theorem volK_pos : 0 < volK Kc :=
  ENNReal.toReal_pos ((isOpen_K Kc).measure_ne_zero (haarK Kc) ⟨1, Kc.one_mem⟩)
    (isCompact_K Kc).measure_lt_top.ne

theorem volK_ne_zero : (volK Kc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (volK_pos Kc).ne'

/-- The coset space `G/K`. -/
abbrev Qc : Type _ := G ⧸ Kc

/-- A representative of a coset. -/
def rep (q : Qc Kc) : G := Quotient.out q

theorem mk_rep (q : Qc Kc) : (QuotientGroup.mk (rep Kc q) : Qc Kc) = q := Quotient.out_eq q

theorem smul_mk (h g : G) :
    (h • (QuotientGroup.mk g : Qc Kc)) = QuotientGroup.mk (h * g) := rfl

/-- The left `K`-invariant finitely supported functions on `G/K`: `C_c(K\G/K)`. -/
def heckeSub : Submodule ℂ (Qc Kc →₀ ℂ) where
  carrier := {f | ∀ k ∈ Kc, ∀ q, f (k • q) = f q}
  add_mem' {f g} hf hg k hk q := by
    simp only [Finsupp.add_apply, hf k hk q, hg k hk q]
  zero_mem' _ _ _ := rfl
  smul_mem' c f hf k hk q := by simp only [Finsupp.smul_apply, hf k hk q]

/-- The spherical Hecke algebra `H(G, K)`. -/
abbrev HeckeG : Type _ := heckeSub Kc

variable {Kc}

theorem sum_smul_eq {M : Type*} [AddCommMonoid M] {f : Qc Kc →₀ ℂ} (hf : f ∈ heckeSub Kc)
    {k : G} (hk : k ∈ Kc) (F : Qc Kc → ℂ → M) :
    (f.sum fun q c => F (k • q) c) = f.sum F := by
  unfold Finsupp.sum
  refine Finset.sum_nbij' (k • ·) (k⁻¹ • ·) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    simp only [Finsupp.mem_support_iff] at hq ⊢
    rwa [hf k hk]
  · intro q hq
    simp only [Finsupp.mem_support_iff] at hq ⊢
    rwa [hf k⁻¹ (inv_mem hk)]
  · intro q _; exact inv_smul_smul k q
  · intro q _; exact smul_inv_smul k q
  · intro q _; rw [hf k hk]

theorem apply_inv_smul_of_mk {f : Qc Kc →₀ ℂ} (hf : f ∈ heckeSub Kc) {h : G}
    {q : Qc Kc} (hq : (QuotientGroup.mk h : Qc Kc) = q) (r : Qc Kc) :
    f (h⁻¹ • r) = f ((rep Kc q)⁻¹ • r) := by
  have hk : h⁻¹ * rep Kc q ∈ Kc := QuotientGroup.eq.1 (hq.trans (mk_rep Kc q).symm)
  rw [show rep Kc q = h * (h⁻¹ * rep Kc q) by group, mul_inv_rev, mul_smul, hf _ (inv_mem hk)]

theorem mapDomain_smul_apply (h : G) (f : Qc Kc →₀ ℂ) (r : Qc Kc) :
    Finsupp.mapDomain (h • ·) f r = f (h⁻¹ • r) := by
  conv_lhs => rw [← smul_inv_smul h r]
  exact Finsupp.mapDomain_apply (MulAction.injective h) f _

variable (Kc) in
/-- `(f * f')(r) = vol(K) ∑_q f(q) f'(q̄⁻¹ r)`. -/
def convFun (f f' : Qc Kc →₀ ℂ) : Qc Kc →₀ ℂ :=
  f.sum fun q c => ((volK Kc : ℂ) * c) • Finsupp.mapDomain (rep Kc q • ·) f'

theorem convFun_apply (f f' : Qc Kc →₀ ℂ) (r : Qc Kc) :
    convFun Kc f f' r = f.sum fun q c => (volK Kc : ℂ) * c * f' ((rep Kc q)⁻¹ • r) := by
  simp only [convFun, Finsupp.sum_apply, Finsupp.smul_apply, mapDomain_smul_apply, smul_eq_mul]

theorem convFun_mem {f f' : Qc Kc →₀ ℂ} (hf : f ∈ heckeSub Kc) (hf' : f' ∈ heckeSub Kc) :
    convFun Kc f f' ∈ heckeSub Kc := by
  intro k hk r
  have key := sum_smul_eq hf (inv_mem hk)
    (fun q c => (volK Kc : ℂ) * c * f' ((rep Kc q)⁻¹ • r))
  rw [convFun_apply, convFun_apply, ← key]
  refine Finsupp.sum_congr fun q _ => ?_
  have hq : (QuotientGroup.mk (k⁻¹ * rep Kc q) : Qc Kc) = k⁻¹ • q := by
    rw [← smul_mk, mk_rep]
  rw [← apply_inv_smul_of_mk hf' hq, mul_inv_rev, inv_inv, mul_smul]

variable (Kc) in
/-- `∫_K φ(h y) dy`. -/
def avgK (φ : G → ℂ) (h : G) : ℂ :=
  ∫ y in (Kc : Set (G)), φ (h * y) ∂haarK Kc

theorem avgK_mul_right (φ : G → ℂ) (h : G) {k : G}
    (hk : k ∈ Kc) : avgK Kc φ (h * k) = avgK Kc φ h := by
  have hK := (isOpen_K Kc).measurableSet
  unfold avgK
  rw [← integral_indicator hK, ← integral_indicator hK]
  refine Eq.trans ?_ (integral_mul_left_eq_self _ k)
  congr 1
  funext y
  classical
  simp only [Set.indicator_apply, SetLike.mem_coe, Subgroup.mul_mem_cancel_left _ hk, mul_assoc]

theorem avgK_of_mul_right {ψ : G → ℂ}
    (hψ : ∀ g, ∀ k ∈ Kc, ψ (g * k) = ψ g) (h : G) :
    avgK Kc ψ h = (volK Kc : ℂ) * ψ h := by
  unfold avgK
  rw [setIntegral_congr_fun (isOpen_K Kc).measurableSet (fun y hy => hψ h y hy), setIntegral_const,
    Complex.real_smul]
  rfl

theorem avgK_rep_smul (φ : G → ℂ) (g h : G) (s : Qc Kc) :
    avgK Kc φ (g * rep Kc (h • s)) = avgK Kc φ (g * h * rep Kc s) := by
  have hk : (h * rep Kc s)⁻¹ * rep Kc (h • s) ∈ Kc :=
    QuotientGroup.eq.1 (by rw [← smul_mk, mk_rep, mk_rep])
  rw [← avgK_mul_right φ (g * h * rep Kc s) hk]
  congr 1
  group

theorem continuous_of_mul_right {ψ : G → ℂ}
    (hψ : ∀ g, ∀ k ∈ Kc, ψ (g * k) = ψ g) : Continuous ψ := by
  refine continuous_iff_continuousAt.2 fun g => ?_
  have hU : {x | g⁻¹ * x ∈ Kc} ∈ nhds g :=
    ((isOpen_K Kc).preimage (continuous_const.mul continuous_id)).mem_nhds
      (by simp [Kc.one_mem])
  refine (continuousAt_const (y := ψ g)).congr ?_
  filter_upwards [hU] with x hx
  rw [← hψ g _ hx, mul_inv_cancel_left]

variable (Kc) in
/-- `ρ(f)φ(g) = ∑_q f(q) ∫_K φ(g q̄ y) dy`. -/
def Tfun (f : Qc Kc →₀ ℂ) (φ : G → ℂ) (g : G) : ℂ :=
  f.sum fun q c => c * avgK Kc φ (g * rep Kc q)

theorem Tfun_mul_right {f : Qc Kc →₀ ℂ} (hf : f ∈ heckeSub Kc) (φ : G → ℂ)
    (g : G) {k : G} (hk : k ∈ Kc) :
    Tfun Kc f φ (g * k) = Tfun Kc f φ g := by
  unfold Tfun
  have key := sum_smul_eq hf hk (fun q c => c * avgK Kc φ (g * rep Kc q))
  rw [← key]
  refine Finsupp.sum_congr fun q _ => ?_
  rw [avgK_rep_smul, mul_assoc]

theorem continuous_Tfun {f : Qc Kc →₀ ℂ} (hf : f ∈ heckeSub Kc) (φ : G → ℂ) :
    Continuous (Tfun Kc f φ) :=
  continuous_of_mul_right fun g _ hk => Tfun_mul_right hf φ g hk

theorem Tfun_conv (f f' : Qc Kc →₀ ℂ) (φ : G → ℂ) (g : G) :
    Tfun Kc (convFun Kc f f') φ g =
      f.sum fun q c => c * ((volK Kc : ℂ) * Tfun Kc f' φ (g * rep Kc q)) := by
  unfold Tfun convFun
  rw [Finsupp.sum_sum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  refine Finsupp.sum_congr fun q _ => ?_
  rw [Finsupp.sum_smul_index' (fun _ => zero_mul _),
    Finsupp.sum_mapDomain_index (fun _ => by rw [smul_zero, zero_mul])
      (fun _ _ _ => by rw [smul_add, add_mul]),
    Finsupp.mul_sum, Finsupp.mul_sum]
  refine Finsupp.sum_congr fun s _ => ?_
  rw [avgK_rep_smul, smul_eq_mul]
  ring

theorem Tfun_conv_eq (f : Qc Kc →₀ ℂ) {f' : Qc Kc →₀ ℂ} (hf' : f' ∈ heckeSub Kc)
    (φ : G → ℂ) (g : G) :
    Tfun Kc (convFun Kc f f') φ g = Tfun Kc f (Tfun Kc f' φ) g := by
  rw [Tfun_conv]
  show _ = f.sum fun q c => c * avgK Kc (Tfun Kc f' φ) (g * rep Kc q)
  refine Finsupp.sum_congr fun q _ => ?_
  rw [avgK_of_mul_right (fun g' k hk => Tfun_mul_right hf' φ g' hk)]

variable (Kc) in
open Classical in
/-- The indicator of the coset `r`. -/
def cosetInd (r : Qc Kc) (x : G) : ℂ :=
  if (QuotientGroup.mk x : Qc Kc) = r then 1 else 0

theorem cosetInd_mul_right (r : Qc Kc) (h : G) {k : G}
    (hk : k ∈ Kc) : cosetInd Kc r (h * k) = cosetInd Kc r h := by
  unfold cosetInd
  rw [show (QuotientGroup.mk (h * k) : Qc Kc) = QuotientGroup.mk h from
    QuotientGroup.eq.2 (by simpa using hk)]

theorem Tfun_cosetInd (f : Qc Kc →₀ ℂ) (r : Qc Kc) :
    Tfun Kc f (cosetInd Kc r) 1 = (volK Kc : ℂ) * f r := by
  classical
  unfold Tfun
  simp only [one_mul, avgK_of_mul_right (fun g k hk => cosetInd_mul_right r g hk)]
  simp only [cosetInd, mk_rep]
  rw [Finsupp.sum, Finset.sum_eq_single r (fun q _ hq => by simp [hq])
    (fun hr => by simp [Finsupp.notMem_support_iff.1 hr])]
  simp [mul_comm]

variable (G) in
/-- The continuous functions on `G`. -/
def contSub : Submodule ℂ (G → ℂ) where
  carrier := {φ | Continuous φ}
  add_mem' hφ hψ := hφ.add hψ
  zero_mem' := continuous_const
  smul_mem' c _ hφ := hφ.const_smul c

theorem integrableOn_K {φ : G → ℂ} (hφ : Continuous φ) (h : G) :
    IntegrableOn (fun y => φ (h * y)) (Kc : Set (G)) (haarK Kc) :=
  (hφ.comp (continuous_const.mul continuous_id)).continuousOn.integrableOn_compact (isCompact_K Kc)

variable (Kc) in
/-- `ρ(f)` on continuous functions. -/
def Top (f : HeckeG Kc) : contSub G →ₗ[ℂ] (G → ℂ) where
  toFun φ := Tfun Kc f.1 φ.1
  map_add' φ ψ := funext fun g => by
    simp only [Tfun, Submodule.coe_add, Pi.add_apply, ← Finsupp.sum_add]
    refine Finsupp.sum_congr fun q _ => ?_
    rw [← mul_add]
    congr 1
    unfold avgK
    simp only [Pi.add_apply]
    exact integral_add (integrableOn_K φ.2 _) (integrableOn_K ψ.2 _)
  map_smul' c φ := funext fun g => by
    simp only [Tfun, Submodule.coe_smul, RingHom.id_apply, Pi.smul_apply, Finsupp.smul_sum]
    refine Finsupp.sum_congr fun q _ => ?_
    unfold avgK
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
    ring

variable (Kc) in
/-- `f ↦ ρ(f)` on continuous functions, linearly. -/
def Tlin : HeckeG Kc →ₗ[ℂ] (contSub G →ₗ[ℂ] (G → ℂ)) where
  toFun := Top Kc
  map_add' f f' := LinearMap.ext fun φ => funext fun g => by
    change Tfun Kc (f.1 + f'.1) φ.1 g = Tfun Kc f.1 φ.1 g + Tfun Kc f'.1 φ.1 g
    exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
  map_smul' c f := LinearMap.ext fun φ => funext fun g => by
    change Tfun Kc (c • f.1) φ.1 g = c * Tfun Kc f.1 φ.1 g
    unfold Tfun
    rw [Finsupp.sum_smul_index' (fun _ => zero_mul _), Finsupp.mul_sum]
    refine Finsupp.sum_congr fun q _ => ?_
    rw [smul_eq_mul, mul_assoc]

variable (Kc) in
/-- `ρ(f)` as an endomorphism of the continuous functions. -/
def TendL : HeckeG Kc →ₗ[ℂ] Module.End ℂ (contSub G) where
  toFun f := (Tlin Kc f).codRestrict (contSub G) fun φ => continuous_Tfun f.2 φ.1
  map_add' f f' := LinearMap.ext fun φ => Subtype.ext (by
    simp only [LinearMap.codRestrict_apply, map_add, LinearMap.add_apply, Submodule.coe_add]; rfl)
  map_smul' c f := LinearMap.ext fun φ => Subtype.ext (by
    simp only [LinearMap.codRestrict_apply, map_smul, LinearMap.smul_apply, Submodule.coe_smul,
      RingHom.id_apply]; rfl)

instance : Mul (HeckeG Kc) := ⟨fun f f' => ⟨convFun Kc f.1 f'.1, convFun_mem f.2 f'.2⟩⟩

theorem mul_val (f f' : HeckeG Kc) : (f * f').1 = convFun Kc f.1 f'.1 := rfl

theorem TendL_mul (f f' : HeckeG Kc) : TendL Kc (f * f') = TendL Kc f * TendL Kc f' :=
  LinearMap.ext fun φ => Subtype.ext (funext fun g => Tfun_conv_eq f.1 f'.2 φ.1 g)

theorem TendL_injective : Function.Injective (TendL Kc) := fun f f' h => by
  have hr : ∀ r, (volK Kc : ℂ) * f.1 r = volK Kc * f'.1 r := fun r => by
    rw [← Tfun_cosetInd, ← Tfun_cosetInd]
    exact congrFun (congrArg Subtype.val (LinearMap.congr_fun h
      ⟨cosetInd Kc r, continuous_of_mul_right fun g _ hk => cosetInd_mul_right r g hk⟩)) 1
  exact Subtype.ext (Finsupp.ext fun r => mul_left_cancel₀ (volK_ne_zero Kc) (hr r))

instance : NonUnitalSemiring (HeckeG Kc) where
  toAddCommMonoid := inferInstance
  mul := (· * ·)
  left_distrib f g h := TendL_injective (by
    change TendL Kc (f * (g + h)) = TendL Kc (f * g + f * h)
    rw [TendL_mul, map_add, map_add, TendL_mul, TendL_mul, mul_add])
  right_distrib f g h := TendL_injective (by
    change TendL Kc ((f + g) * h) = TendL Kc (f * h + g * h)
    rw [TendL_mul, map_add, map_add, TendL_mul, TendL_mul, add_mul])
  zero_mul f := TendL_injective (by
    change TendL Kc (0 * f) = TendL Kc 0
    rw [TendL_mul, map_zero, zero_mul])
  mul_zero f := TendL_injective (by
    change TendL Kc (f * 0) = TendL Kc 0
    rw [TendL_mul, map_zero, mul_zero])
  mul_assoc f g h := TendL_injective (by
    change TendL Kc (f * g * h) = TendL Kc (f * (g * h))
    rw [TendL_mul, TendL_mul, TendL_mul, TendL_mul, mul_assoc])

instance : IsScalarTower ℂ (HeckeG Kc) (HeckeG Kc) := ⟨fun c f f' => by
  rw [smul_eq_mul, smul_eq_mul]
  apply TendL_injective
  rw [TendL_mul, map_smul, map_smul, TendL_mul, smul_mul_assoc]⟩

instance : SMulCommClass ℂ (HeckeG Kc) (HeckeG Kc) := ⟨fun c f f' => by
  rw [smul_eq_mul, smul_eq_mul]
  apply TendL_injective
  rw [map_smul, TendL_mul, TendL_mul, map_smul, mul_smul_comm]⟩

theorem smul_eq_mk_one {k : G} (hk : k ∈ Kc) (q : Qc Kc) :
    k • q = QuotientGroup.mk 1 ↔ q = QuotientGroup.mk 1 := by
  have h : k • (QuotientGroup.mk 1 : Qc Kc) = QuotientGroup.mk 1 := by
    rw [smul_mk, mul_one]
    exact QuotientGroup.eq.2 (by simpa using hk)
  constructor
  · intro hq
    rw [← h] at hq
    exact MulAction.injective k hq
  · rintro rfl
    exact h

variable (Kc) in
/-- `ε = vol(K)⁻¹ 1_K`. -/
def epsK : HeckeG Kc :=
  ⟨((volK Kc : ℂ))⁻¹ • Finsupp.single (QuotientGroup.mk 1) 1, fun k hk q => by
    classical
    simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    congr 1
    exact if_congr (eq_comm.trans ((smul_eq_mk_one hk q).trans eq_comm)) rfl rfl⟩

variable (Kc) in
/-- `ε` at the one place. -/
def epsU : Unit → HeckeG Kc := fun _ => epsK Kc

instance : Fact (∀ᶠ v in Filter.cofinite, IsIdempotentElem (epsU Kc v)) :=
  ⟨by rw [Filter.cofinite_eq_bot]; exact Filter.eventually_bot⟩

variable (Kc) in
/-- `H = ⊗_ε H_v` (one place) `→ H_v`. -/
def evalU : GlobalHeckeAlgebra (fun _ : Unit => HeckeG Kc) (epsU Kc) →ₗ[ℂ] HeckeG Kc :=
  RestrictedTensorProduct.lift (R := ℂ) (M := HeckeG Kc)
    { toFun := fun x => x.1 ()
      map_relation' := fun x y z μ a b _ hμ => by cases μ; exact hμ }

theorem evalU_tprod (x : RestrictedTensorProduct.Tuple (epsU Kc)) :
    evalU Kc (RestrictedTensorProduct.tprod ℂ (epsU Kc) x) = x.1 () :=
  RestrictedTensorProduct.lift_tprod _ _

theorem evalU_tprod_mul (x y : RestrictedTensorProduct.Tuple (epsU Kc)) :
    evalU Kc (RestrictedTensorProduct.tprod ℂ (epsU Kc) x *
        RestrictedTensorProduct.tprod ℂ (epsU Kc) y) =
      evalU Kc (RestrictedTensorProduct.tprod ℂ (epsU Kc) x) *
        evalU Kc (RestrictedTensorProduct.tprod ℂ (epsU Kc) y) := by
  simp only [RestrictedTensorProduct.mul_def, RestrictedTensorProduct.lmul,
    RestrictedTensorProduct.map₂, RestrictedTensorProduct.map₂Aux,
    RestrictedTensorProduct.lift_tprod, RestrictedMultilinearMap.coe_mk, LinearMap.mul_apply',
    evalU_tprod]

theorem globalHecke_induction
    (P : GlobalHeckeAlgebra (fun _ : Unit => HeckeG Kc) (epsU Kc) → Prop) (h0 : P 0)
    (hadd : ∀ a b, P a → P b → P (a + b))
    (hs : ∀ (c : ℂ) x, P (c • RestrictedTensorProduct.tprod ℂ (epsU Kc) x)) : ∀ a, P a := by
  intro a
  induction a using Submodule.Quotient.induction_on with
  | H z =>
    induction z using Finsupp.induction_linear with
    | zero => exact h0
    | add f g hf hg => rw [Submodule.Quotient.mk_add]; exact hadd _ _ hf hg
    | single x c =>
      have := hs c x
      rwa [show Finsupp.single x c = c • Finsupp.single x (1 : ℂ) by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one], Submodule.Quotient.mk_smul]

theorem evalU_mul (a b : GlobalHeckeAlgebra (fun _ : Unit => HeckeG Kc) (epsU Kc)) :
    evalU Kc (a * b) = evalU Kc a * evalU Kc b := by
  revert b
  refine globalHecke_induction (fun a => ∀ b, evalU Kc (a * b) = evalU Kc a * evalU Kc b)
    ?_ ?_ ?_ a
  · intro b; rw [zero_mul, map_zero, zero_mul]
  · intro a a' ha ha' b; rw [add_mul, map_add, map_add, ha, ha', add_mul]
  · intro c x b
    refine globalHecke_induction
      (fun b => evalU Kc (c • RestrictedTensorProduct.tprod ℂ (epsU Kc) x * b) =
        evalU Kc (c • RestrictedTensorProduct.tprod ℂ (epsU Kc) x) * evalU Kc b) ?_ ?_ ?_ b
    · rw [mul_zero, map_zero, mul_zero]
    · intro b b' hb hb'; rw [mul_add, map_add, map_add, hb, hb', mul_add]
    · intro d y
      rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, evalU_tprod_mul, map_smul, map_smul,
        smul_mul_assoc, mul_smul_comm]

variable (Kc) in
/-- The density `f ↦ (h ↦ f(hK))` of `f ∈ H_v` against `μ`. -/
def densityL : HeckeG Kc →ₗ[ℂ] G → ℂ where
  toFun f x := f.1 (QuotientGroup.mk x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The densities are bi-`K`-invariant, so `K`-finite on both sides: all their `K`-translates
are the density itself. -/
theorem densityL_mem_translationFinite (f : HeckeG Kc) :
    densityL Kc f ∈ Function.translationFinite
      ((fun k (h : G) => k * h) '' (Kc : Set G) ∪ (fun k (h : G) => h * k) '' (Kc : Set G)) := by
  change FiniteDimensional ℂ (Submodule.span ℂ ((densityL Kc f ∘ ·) '' _))
  refine FiniteDimensional.span_of_finite ℂ ((Set.finite_singleton (densityL Kc f)).subset ?_)
  rintro _ ⟨t, ht, rfl⟩
  rcases ht with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · refine Set.mem_singleton_iff.2 (funext fun x => ?_)
    change f.1 (QuotientGroup.mk (k * x)) = f.1 (QuotientGroup.mk x)
    rw [← smul_mk]
    exact f.2 k hk _
  · refine Set.mem_singleton_iff.2 (funext fun x => ?_)
    change f.1 (QuotientGroup.mk (x * k)) = f.1 (QuotientGroup.mk x)
    rw [QuotientGroup.mk_mul_of_mem x hk]

/-- The densities are right `K`-invariant, hence continuous. -/
theorem continuous_densityL (f : HeckeG Kc) : Continuous (densityL Kc f) :=
  continuous_of_mul_right fun x k hk => by
    change f.1 (QuotientGroup.mk (x * k)) = f.1 (QuotientGroup.mk x)
    rw [QuotientGroup.mk_mul_of_mem x hk]

/-- The densities vanish off the finitely many cosets `q̄ K`, `q` in the support. -/
theorem hasCompactSupport_densityL (f : HeckeG Kc) : HasCompactSupport (densityL Kc f) := by
  refine HasCompactSupport.intro (K := ⋃ q ∈ f.1.support, (rep Kc q * ·) '' (Kc : Set G))
    (f.1.support.finite_toSet.isCompact_biUnion fun q _ =>
      (isCompact_K Kc).image (continuous_const.mul continuous_id)) ?_
  intro x hx
  by_contra h
  refine hx (Set.mem_biUnion (x := (QuotientGroup.mk x : Qc Kc)) (Finsupp.mem_support_iff.2 h) ?_)
  refine ⟨(rep Kc (QuotientGroup.mk x))⁻¹ * x, QuotientGroup.eq.1 (mk_rep Kc _), ?_⟩
  simp only [mul_inv_cancel_left]

/-- The densities are integrable against the Haar measure. -/
theorem integrable_densityL (f : HeckeG Kc) : Integrable (densityL Kc f) (haarK Kc) :=
  (continuous_densityL f).integrable_of_hasCompactSupport (hasCompactSupport_densityL f)

/-- On continuous `φ`, `∫ φ(gh) f(h) dμ(h)` is the finite sum `Tfun`. -/
theorem localHeckeAction_eq (f : HeckeG Kc) {φ : G → ℂ} (hφ : Continuous φ)
    (g : G) :
    localAct (MonoidHom.id _) (haarK Kc) (densityL Kc f) φ g = Tfun Kc f.1 φ g := by
  classical
  have hK := (isOpen_K Kc).measurableSet
  have hpt : ∀ h, φ (g * (MonoidHom.id _) h) * densityL Kc f h = ∑ q ∈ f.1.support,
      (Kc : Set (G)).indicator (fun y => f.1 q * φ (g * rep Kc q * y))
        ((rep Kc q)⁻¹ * h) := by
    intro h
    rw [Finset.sum_eq_single (QuotientGroup.mk h : Qc Kc)]
    · have hmem : (rep Kc (QuotientGroup.mk h))⁻¹ * h ∈ Kc :=
        QuotientGroup.eq.1 (mk_rep Kc _)
      rw [Set.indicator_of_mem (show (rep Kc (QuotientGroup.mk h))⁻¹ * h ∈
        (Kc : Set (G)) from hmem)]
      simp only [MonoidHom.id_apply, densityL, mul_assoc, mul_inv_cancel_left]
      exact mul_comm _ _
    · intro q _ hq
      rw [Set.indicator_apply, if_neg]
      intro hmem
      exact hq ((mk_rep Kc q).symm.trans (QuotientGroup.eq.2 hmem))
    · intro hn
      simp [Finsupp.notMem_support_iff.1 hn]
  unfold localAct
  rw [funext hpt, integral_finsetSum _ fun q _ => ?_]
  · unfold Tfun
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [integral_mul_left_eq_self
      (fun y => (Kc : Set (G)).indicator
        (fun y => f.1 q * φ (g * rep Kc q * y)) y) (rep Kc q)⁻¹,
      integral_indicator hK, integral_const_mul]
    rfl
  · exact ((integrable_indicator_iff hK).2 ((continuous_const.mul
      (hφ.comp (continuous_const.mul continuous_id))).continuousOn.integrableOn_compact
        (isCompact_K Kc))).comp_mul_left (rep Kc q)⁻¹

variable (G) in
/-- A linear projection of all functions onto the continuous ones. -/
def projCont : (G → ℂ) →ₗ[ℂ] contSub G :=
  (LinearMap.exists_leftInverse_of_injective (contSub G).subtype
    (Submodule.ker_subtype _)).choose

theorem projCont_of (φ : contSub G) : projCont G φ.1 = φ :=
  LinearMap.congr_fun (LinearMap.exists_leftInverse_of_injective (contSub G).subtype
    (Submodule.ker_subtype _)).choose_spec φ

variable (Kc) in
/-- `ρ(f)` extended linearly from the continuous functions to all functions. -/
def ExtT : HeckeG Kc →ₗ[ℂ] Module.End ℂ (G → ℂ) where
  toFun f := (Tlin Kc f).comp (projCont G)
  map_add' f f' := by rw [map_add, LinearMap.add_comp]
  map_smul' c f := by rw [map_smul, LinearMap.smul_comp]; rfl

theorem ExtT_of_cont (f : HeckeG Kc) {φ : G → ℂ} (hφ : Continuous φ) :
    ExtT Kc f φ = Tfun Kc f.1 φ := by
  change Tlin Kc f (projCont G ((⟨φ, hφ⟩ : contSub G) : G → ℂ)) = _
  rw [projCont_of]
  rfl

section Transport

variable (Kc) {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] (ι : G →* X)

/-- `h ↦ φ(g ι(h))`. -/
def pullAt (φ : X → ℂ) (g : X) : G → ℂ :=
  fun h => φ (g * ι h)

/-- `ρ(f)φ(g) = ∑_q f(q) ∫_K φ(g ι(q̄ y)) dy`. -/
def TfunI (f : Qc Kc →₀ ℂ) (φ : X → ℂ) (g : X) : ℂ :=
  Tfun Kc f (pullAt ι φ g) 1

theorem pullAt_TfunI (f : Qc Kc →₀ ℂ) (φ : X → ℂ) (g : X) :
    pullAt ι (TfunI Kc ι f φ) g = Tfun Kc f (pullAt ι φ g) := by
  funext h
  simp only [pullAt, TfunI, Tfun, avgK, one_mul, map_mul, mul_assoc]

theorem TfunI_mul_right {f : Qc Kc →₀ ℂ} (hf : f ∈ heckeSub Kc) (φ : X → ℂ)
    (g : X) {k : G} (hk : k ∈ Kc) :
    TfunI Kc ι f φ (g * ι k) = TfunI Kc ι f φ g := by
  have h := congrFun (pullAt_TfunI Kc ι f φ g) k
  simp only [pullAt] at h
  rw [h, ← one_mul k, Tfun_mul_right hf _ 1 hk]
  rfl

theorem TfunI_conv_eq (f : Qc Kc →₀ ℂ) {f' : Qc Kc →₀ ℂ} (hf' : f' ∈ heckeSub Kc)
    (φ : X → ℂ) (g : X) :
    TfunI Kc ι (convFun Kc f f') φ g = TfunI Kc ι f (TfunI Kc ι f' φ) g := by
  show _ = Tfun Kc f (pullAt ι (TfunI Kc ι f' φ) g) 1
  rw [pullAt_TfunI]
  exact Tfun_conv_eq f hf' _ 1

/-- The functions `φ` with `y ↦ φ(g ι(y))` integrable on `K` for every `g`. -/
def WsubI : Submodule ℂ (X → ℂ) where
  carrier := {φ | ∀ g, IntegrableOn (pullAt ι φ g) (Kc : Set (G)) (haarK Kc)}
  add_mem' hφ hψ g := (hφ g).add (hψ g)
  zero_mem' _ := integrableOn_zero
  smul_mem' c _ hφ g := (hφ g).smul c

theorem pullAt_rep (φ : X → ℂ) (g : X) (q : Qc Kc) :
    (fun y => pullAt ι φ g (1 * rep Kc q * y)) = pullAt ι φ (g * ι (rep Kc q)) := by
  funext y
  simp only [pullAt, one_mul, map_mul, mul_assoc]

theorem TfunI_mem (f : HeckeG Kc) (φ : X → ℂ) : TfunI Kc ι f.1 φ ∈ WsubI Kc ι := fun g =>
  (integrableOn_const (C := TfunI Kc ι f.1 φ g) (isCompact_K Kc).measure_lt_top.ne).congr_fun
    (fun y hy => (TfunI_mul_right Kc ι f.2 φ g hy).symm) (isOpen_K Kc).measurableSet

variable {ι} in
theorem mem_WsubI_of_continuous (hι : Continuous ι) {φ : X → ℂ} (hφ : Continuous φ) :
    φ ∈ WsubI Kc ι := fun g =>
  (hφ.comp (continuous_const.mul hι)).continuousOn.integrableOn_compact (isCompact_K Kc)

/-- `ρ(f)` on `WsubI`. -/
def TopI (f : HeckeG Kc) : WsubI Kc ι →ₗ[ℂ] (X → ℂ) where
  toFun φ := TfunI Kc ι f.1 φ.1
  map_add' φ ψ := funext fun g => by
    simp only [TfunI, Tfun, Submodule.coe_add, Pi.add_apply, ← Finsupp.sum_add]
    refine Finsupp.sum_congr fun q _ => ?_
    rw [← mul_add]
    congr 1
    unfold avgK
    have hφ := φ.2 (g * ι (rep Kc q))
    have hψ := ψ.2 (g * ι (rep Kc q))
    rw [← pullAt_rep] at hφ hψ
    exact integral_add hφ hψ
  map_smul' c φ := funext fun g => by
    simp only [TfunI, Tfun, Submodule.coe_smul, RingHom.id_apply, Pi.smul_apply,
      Finsupp.smul_sum]
    refine Finsupp.sum_congr fun q _ => ?_
    unfold avgK
    simp only [pullAt, Pi.smul_apply, smul_eq_mul, integral_const_mul]
    ring

/-- `f ↦ ρ(f)` on `WsubI`, linearly. -/
def TlinI : HeckeG Kc →ₗ[ℂ] (WsubI Kc ι →ₗ[ℂ] (X → ℂ)) where
  toFun := TopI Kc ι
  map_add' f f' := LinearMap.ext fun φ => funext fun g => by
    change Tfun Kc (f.1 + f'.1) _ 1 = Tfun Kc f.1 _ 1 + Tfun Kc f'.1 _ 1
    exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
  map_smul' c f := LinearMap.ext fun φ => funext fun g => by
    change Tfun Kc (c • f.1) _ 1 = c * Tfun Kc f.1 _ 1
    unfold Tfun
    rw [Finsupp.sum_smul_index' (fun _ => zero_mul _), Finsupp.mul_sum]
    refine Finsupp.sum_congr fun q _ => ?_
    rw [smul_eq_mul, mul_assoc]

/-- A linear projection of all functions onto `WsubI`. -/
def projW : (X → ℂ) →ₗ[ℂ] WsubI Kc ι :=
  (LinearMap.exists_leftInverse_of_injective (WsubI Kc ι).subtype
    (Submodule.ker_subtype _)).choose

theorem projW_of (φ : WsubI Kc ι) : projW Kc ι φ.1 = φ :=
  LinearMap.congr_fun (LinearMap.exists_leftInverse_of_injective (WsubI Kc ι).subtype
    (Submodule.ker_subtype _)).choose_spec φ

/-- `ρ(f)` extended linearly from `WsubI` to all functions. -/
def ExtTI : HeckeG Kc →ₗ[ℂ] Module.End ℂ (X → ℂ) where
  toFun f := (TlinI Kc ι f).comp (projW Kc ι)
  map_add' f f' := by rw [map_add, LinearMap.add_comp]
  map_smul' c f := by rw [map_smul, LinearMap.smul_comp]; rfl

theorem ExtTI_of_mem (f : HeckeG Kc) {φ : X → ℂ} (hφ : φ ∈ WsubI Kc ι) :
    ExtTI Kc ι f φ = TfunI Kc ι f.1 φ := by
  change TlinI Kc ι f (projW Kc ι ((⟨φ, hφ⟩ : WsubI Kc ι) : X → ℂ)) = _
  rw [projW_of]
  rfl

theorem ExtTI_mul (f f' : HeckeG Kc) (φ : X → ℂ) :
    ExtTI Kc ι (f * f') φ = ExtTI Kc ι f (ExtTI Kc ι f' φ) := by
  have h' : ExtTI Kc ι f' φ = TfunI Kc ι f'.1 (projW Kc ι φ).1 := rfl
  rw [h', ExtTI_of_mem Kc ι f (TfunI_mem Kc ι f' _)]
  funext g
  exact TfunI_conv_eq Kc ι f.1 f'.2 _ g

theorem localHeckeAction_eqI (f : HeckeG Kc) {φ : X → ℂ} (g : X)
    (hφ : Continuous (pullAt ι φ g)) :
    localAct ι (haarK Kc) (densityL Kc f) φ g = TfunI Kc ι f.1 φ g := by
  have h := localHeckeAction_eq f hφ 1
  simp only [localAct, pullAt, MonoidHom.id_apply, one_mul] at h
  exact h

end Transport

end Hecke

/-- `x ↦ ∫_s ψ(x, y) dμ(y)` is continuous for `ψ` jointly continuous and `s` compact. -/
theorem continuous_setIntegral_of_continuous {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] {μ : Measure Y}
    [IsFiniteMeasureOnCompacts μ] {s : Set Y} (hs : IsCompact s) (hsm : MeasurableSet s)
    (hμ : μ s ≠ ⊤) {ψ : X → Y → ℂ}
    (hψ : Continuous (Function.uncurry ψ)) : Continuous fun x => ∫ y in s, ψ x y ∂μ := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  have hc : ∀ x, Continuous (ψ x) := fun x => hψ.comp (continuous_const.prodMk continuous_id)
  have hint : ∀ x, IntegrableOn (ψ x) s μ := fun x => (hc x).continuousOn.integrableOn_compact hs
  refine Metric.continuousAt_iff'.2 fun ε hε => ?_
  have hm : 0 ≤ μ.real s := measureReal_nonneg
  have hδ : 0 < ε / (μ.real s + 1) := div_pos hε (by linarith)
  have hev : ∀ᶠ x in nhds x₀, ∀ y ∈ s, ‖ψ x y - ψ x₀ y‖ < ε / (μ.real s + 1) :=
    hs.eventually_forall_of_forall_eventually fun y _ =>
      ((hψ.sub ((hc x₀).comp continuous_snd)).norm.continuousAt (x := (x₀, y))).eventually_lt
        continuousAt_const (by simpa using hδ)
  filter_upwards [hev] with x hx
  rw [dist_eq_norm, ← integral_sub (hint x) (hint x₀)]
  calc ‖∫ y in s, (ψ x y - ψ x₀ y) ∂μ‖ ≤ ε / (μ.real s + 1) * μ.real s :=
        norm_setIntegral_le_of_norm_le_const (lt_top_iff_ne_top.2 hμ) fun y hy => (hx y hy).le
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith

section Indicator

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (Kc : Subgroup G)
  [hK : Fact (IsOpen (Kc : Set G) ∧ IsCompact (Kc : Set G))]

theorem cosetInd_one_mul (F : G → ℂ) :
    (fun y => cosetInd Kc (QuotientGroup.mk 1) y * F y) = (Kc : Set G).indicator F := by
  funext y
  by_cases hy : y ∈ Kc
  · rw [Set.indicator_of_mem (show y ∈ (Kc : Set G) from hy), cosetInd,
      if_pos (QuotientGroup.eq.2 (by simpa using hy)), one_mul]
  · rw [Set.indicator_of_notMem (show y ∉ (Kc : Set G) from hy), cosetInd,
      if_neg (fun h => hy (by simpa using QuotientGroup.eq.1 h)), zero_mul]

theorem continuous_cosetInd (r : Qc Kc) : Continuous (cosetInd Kc r) :=
  continuous_of_mul_right fun g _ hk => cosetInd_mul_right r g hk

theorem setIntegral_eq_integral_cosetInd (F : G → ℂ) :
    ∫ y in (Kc : Set G), F y ∂haarK Kc =
      ∫ y, cosetInd Kc (QuotientGroup.mk 1) y * F y ∂haarK Kc := by
  rw [cosetInd_one_mul, integral_indicator (isOpen_K Kc).measurableSet]

theorem cosetInd_one_eq_zero {y : G} (hy : y ∉ Kc) : cosetInd Kc (QuotientGroup.mk 1) y = 0 := by
  have h := congrFun (cosetInd_one_mul Kc (fun _ => 1)) y
  simp only [mul_one] at h
  rw [h, Set.indicator_of_notMem (show y ∉ (Kc : Set G) from hy)]

theorem Tfun_epsK_of_mul_right {ψ : G → ℂ} (hψ : ∀ g, ∀ k ∈ Kc, ψ (g * k) = ψ g) :
    Tfun Kc (epsK Kc).1 ψ = ψ := by
  funext g
  change ((volK Kc : ℂ)⁻¹ • Finsupp.single (QuotientGroup.mk 1 : Qc Kc) (1 : ℂ)).sum
      (fun q c => c * avgK Kc ψ (g * rep Kc q)) = ψ g
  rw [Finsupp.smul_single, Finsupp.sum_single_index (zero_mul _), avgK_of_mul_right hψ]
  have h1 : rep Kc (QuotientGroup.mk 1) ∈ Kc := by
    simpa using QuotientGroup.eq.1 (mk_rep Kc (QuotientGroup.mk 1))
  rw [hψ g _ h1, smul_eq_mul, mul_one, ← mul_assoc, inv_mul_cancel₀ (volK_ne_zero Kc), one_mul]

/-- `ε = vol(K)⁻¹ 1_K` is idempotent. -/
theorem epsK_idem : IsIdempotentElem (epsK Kc) := TendL_injective (by
  rw [TendL_mul]
  refine LinearMap.ext fun φ => Subtype.ext (funext fun g => ?_)
  change Tfun Kc (epsK Kc).1 (Tfun Kc (epsK Kc).1 φ.1) g = Tfun Kc (epsK Kc).1 φ.1 g
  rw [Tfun_epsK_of_mul_right Kc (fun g' _ hk => Tfun_mul_right (epsK Kc).2 φ.1 g' hk)])

end Indicator

/-- Fubini on `K × K'` for a continuous integrand. -/
theorem setIntegral_setIntegral_swap {G G' : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (Kc : Subgroup G)
    [Fact (IsOpen (Kc : Set G) ∧ IsCompact (Kc : Set G))] [Group G'] [TopologicalSpace G']
    [IsTopologicalGroup G'] [T2Space G'] [MeasurableSpace G'] [BorelSpace G'] (Kc' : Subgroup G')
    [Fact (IsOpen (Kc' : Set G') ∧ IsCompact (Kc' : Set G'))] {Φ : G → G' → ℂ}
    (hΦ : Continuous (Function.uncurry Φ)) :
    ∫ y in (Kc : Set G), ∫ z in (Kc' : Set G'), Φ y z ∂haarK Kc' ∂haarK Kc =
      ∫ z in (Kc' : Set G'), ∫ y in (Kc : Set G), Φ y z ∂haarK Kc ∂haarK Kc' := by
  simp only [setIntegral_eq_integral_cosetInd, ← integral_const_mul]
  have h := integral_integral_swap_of_hasCompactSupport (μ := haarK Kc) (ν := haarK Kc')
    (f := fun y z => cosetInd Kc (QuotientGroup.mk 1) y *
      (cosetInd Kc' (QuotientGroup.mk 1) z * Φ y z))
    (((continuous_cosetInd Kc _).comp continuous_fst).mul
      (((continuous_cosetInd Kc' _).comp continuous_snd).mul hΦ))
    (HasCompactSupport.intro ((isCompact_K Kc).prod (isCompact_K Kc')) fun p hp => by
      rcases not_and_or.1 (show ¬ (p.1 ∈ (Kc : Set G) ∧ p.2 ∈ (Kc' : Set G')) from hp) with h | h
      · simp only [Function.uncurry, cosetInd_one_eq_zero Kc h, zero_mul]
      · simp only [Function.uncurry, cosetInd_one_eq_zero Kc' h, zero_mul, mul_zero])
  rw [h]
  congr 1; funext z; congr 1; funext y; ring

section Global

variable {V : Type*} [DecidableEq V] {G : V → Type*} [∀ v, Group (G v)]
  [∀ v, TopologicalSpace (G v)] [∀ v, IsTopologicalGroup (G v)] [∀ v, T2Space (G v)]
  [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)] (Kc : ∀ v, Subgroup (G v))
  [∀ v, Fact (IsOpen (Kc v : Set (G v)) ∧ IsCompact (Kc v : Set (G v)))]
  {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] (ι : ∀ v, G v →* X)

/-- `φ` is right `ι_v(K_v)`-invariant. -/
def RInv (v : V) (φ : X → ℂ) : Prop := ∀ g, ∀ k ∈ Kc v, φ (g * ι v k) = φ g

/-- The continuous functions right `ι_v(K_v)`-invariant for almost all `v`. -/
def Wsp : Submodule ℂ (X → ℂ) where
  carrier := {φ | Continuous φ ∧ {v | ¬ RInv Kc ι v φ}.Finite}
  add_mem' {φ ψ} hφ hψ := ⟨hφ.1.add hψ.1, (hφ.2.union hψ.2).subset fun v hv => by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hv fun g k hk => by simp only [Pi.add_apply, h.1 g k hk, h.2 g k hk]⟩
  zero_mem' := ⟨continuous_const, by simp [RInv]⟩
  smul_mem' c φ hφ := ⟨hφ.1.const_smul c, hφ.2.subset fun v hv h =>
    hv fun g k hk => by simp only [Pi.smul_apply, h g k hk]⟩

variable {Kc ι}

theorem TfunI_apply (v : V) (f : Qc (Kc v) →₀ ℂ) (φ : X → ℂ) (g : X) :
    TfunI (Kc v) (ι v) f φ g = ∑ q ∈ f.support,
      f q * ∫ y in (Kc v : Set (G v)), φ (g * ι v (rep (Kc v) q * y)) ∂haarK (Kc v) := by
  simp only [TfunI, Tfun, avgK, pullAt, one_mul, Finsupp.sum]

theorem continuous_TfunI {v : V} (hι : Continuous (ι v)) (f : Qc (Kc v) →₀ ℂ) {φ : X → ℂ}
    (hφ : Continuous φ) : Continuous (TfunI (Kc v) (ι v) f φ) := by
  have h : TfunI (Kc v) (ι v) f φ = fun g => ∑ q ∈ f.support,
      f q * ∫ y in (Kc v : Set (G v)), φ (g * ι v (rep (Kc v) q * y)) ∂haarK (Kc v) :=
    funext (TfunI_apply v f φ)
  rw [h]
  refine continuous_finsetSum _ fun q _ => continuous_const.mul ?_
  exact continuous_setIntegral_of_continuous (ψ := fun g y => φ (g * ι v (rep (Kc v) q * y)))
    (isCompact_K (Kc v)) (isOpen_K (Kc v)).measurableSet (isCompact_K (Kc v)).measure_lt_top.ne
    (hφ.comp (continuous_fst.mul (hι.comp (continuous_const.mul continuous_snd))))

theorem rinv_TfunI (v : V) (f : HeckeG (Kc v)) (φ : X → ℂ) :
    RInv Kc ι v (TfunI (Kc v) (ι v) f.1 φ) := fun g _ hk =>
  TfunI_mul_right (Kc v) (ι v) f.2 φ g hk

theorem rinv_TfunI_of_ne
    (hcomm : ∀ v w, v ≠ w → ∀ (a : G v) (b : G w), ι v a * ι w b = ι w b * ι v a)
    {v w : V} (hvw : w ≠ v) (f : Qc (Kc v) →₀ ℂ) {φ : X → ℂ} (hφ : RInv Kc ι w φ) :
    RInv Kc ι w (TfunI (Kc v) (ι v) f φ) := by
  intro g k hk
  rw [TfunI_apply, TfunI_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 2
  funext y
  rw [mul_assoc, hcomm w v hvw, ← mul_assoc, hφ _ _ hk]

theorem TfunI_epsK_of_rinv (v : V) {φ : X → ℂ} (hφ : RInv Kc ι v φ) :
    TfunI (Kc v) (ι v) (epsK (Kc v)).1 φ = φ := by
  funext g
  have hv : (volK (Kc v) : ℂ) ≠ 0 := volK_ne_zero (Kc v)
  change ((volK (Kc v) : ℂ)⁻¹ • Finsupp.single (QuotientGroup.mk 1 : Qc (Kc v)) (1 : ℂ)).sum
      (fun q c => c * avgK (Kc v) (pullAt (ι v) φ g) (1 * rep (Kc v) q)) = φ g
  rw [Finsupp.smul_single, Finsupp.sum_single_index (zero_mul _),
    avgK_of_mul_right (fun g' k hk => by simp only [pullAt, map_mul, ← mul_assoc, hφ _ k hk])]
  have h1 : rep (Kc v) (QuotientGroup.mk 1) ∈ Kc v := by
    simpa using QuotientGroup.eq.1 (mk_rep (Kc v) (QuotientGroup.mk 1))
  simp only [pullAt, one_mul, hφ g _ h1, smul_eq_mul, mul_one]
  rw [← mul_assoc, inv_mul_cancel₀ hv, one_mul]

variable (hι : ∀ v, Continuous (ι v))
  (hcomm : ∀ v w, v ≠ w → ∀ (a : G v) (b : G w), ι v a * ι w b = ι w b * ι v a)

include hι hcomm

theorem TfunI_mem_Wsp (v : V) (f : HeckeG (Kc v)) (φ : Wsp Kc ι) :
    TfunI (Kc v) (ι v) f.1 φ.1 ∈ Wsp Kc ι :=
  ⟨continuous_TfunI (hι v) f.1 φ.2.1, φ.2.2.subset fun w hw h => hw (by
    by_cases hwv : w = v
    · subst hwv; exact rinv_TfunI w f φ.1
    · exact rinv_TfunI_of_ne hcomm hwv f.1 h)⟩

/-- The local operator `ρ_v(f)` on `Wsp`. -/
def locOp (v : V) (f : HeckeG (Kc v)) : Module.End ℂ (Wsp Kc ι) where
  toFun φ := ⟨TfunI (Kc v) (ι v) f.1 φ.1, TfunI_mem_Wsp hι hcomm v f φ⟩
  map_add' φ ψ := Subtype.ext ((TopI (Kc v) (ι v) f).map_add
    ⟨φ.1, mem_WsubI_of_continuous (Kc v) (hι v) φ.2.1⟩
    ⟨ψ.1, mem_WsubI_of_continuous (Kc v) (hι v) ψ.2.1⟩)
  map_smul' c φ := Subtype.ext ((TopI (Kc v) (ι v) f).map_smul c
    ⟨φ.1, mem_WsubI_of_continuous (Kc v) (hι v) φ.2.1⟩)

theorem locOp_apply (v : V) (f : HeckeG (Kc v)) (φ : Wsp Kc ι) :
    (locOp hι hcomm v f φ).1 = TfunI (Kc v) (ι v) f.1 φ.1 := rfl

theorem locOp_mul (v : V) (f f' : HeckeG (Kc v)) :
    locOp hι hcomm v (f * f') = locOp hι hcomm v f * locOp hι hcomm v f' :=
  LinearMap.ext fun φ => Subtype.ext (funext fun g => TfunI_conv_eq (Kc v) (ι v) f.1 f'.2 φ.1 g)

theorem locOp_eps (v : V) (φ : Wsp Kc ι) (hφ : RInv Kc ι v φ.1) :
    locOp hι hcomm v (epsK (Kc v)) φ = φ :=
  Subtype.ext (TfunI_epsK_of_rinv v hφ)

theorem locOp_comm {v w : V} (hvw : v ≠ w) (f : HeckeG (Kc v)) (f' : HeckeG (Kc w)) :
    Commute (locOp hι hcomm v f) (locOp hι hcomm w f') := by
  refine LinearMap.ext fun φ => Subtype.ext (funext fun g => ?_)
  change TfunI (Kc v) (ι v) f.1 (TfunI (Kc w) (ι w) f'.1 φ.1) g =
    TfunI (Kc w) (ι w) f'.1 (TfunI (Kc v) (ι v) f.1 φ.1) g
  have hφ := φ.2.1
  have hc : ∀ (a : G v) (b : G w), Continuous fun p : G v × G w =>
      φ.1 (g * ι v (a * p.1) * ι w (b * p.2)) := fun a b =>
    hφ.comp ((continuous_const.mul ((hι v).comp (continuous_const.mul continuous_fst))).mul
      ((hι w).comp (continuous_const.mul continuous_snd)))
  have hint : ∀ (a : G v) (b : G w), IntegrableOn (fun y => ∫ z in (Kc w : Set (G w)),
      φ.1 (g * ι v (a * y) * ι w (b * z)) ∂haarK (Kc w)) (Kc v : Set (G v)) (haarK (Kc v)) :=
    fun a b => (continuous_setIntegral_of_continuous
      (ψ := fun y z => φ.1 (g * ι v (a * y) * ι w (b * z))) (isCompact_K (Kc w))
      (isOpen_K (Kc w)).measurableSet (isCompact_K (Kc w)).measure_lt_top.ne
      (hc a b)).continuousOn.integrableOn_compact (isCompact_K (Kc v))
  have hint' : ∀ (a : G v) (b : G w), IntegrableOn (fun z => ∫ y in (Kc v : Set (G v)),
      φ.1 (g * ι v (a * y) * ι w (b * z)) ∂haarK (Kc v)) (Kc w : Set (G w)) (haarK (Kc w)) :=
    fun a b => (continuous_setIntegral_of_continuous
      (ψ := fun z y => φ.1 (g * ι v (a * y) * ι w (b * z))) (isCompact_K (Kc v))
      (isOpen_K (Kc v)).measurableSet (isCompact_K (Kc v)).measure_lt_top.ne
      ((hc a b).comp continuous_swap)).continuousOn.integrableOn_compact (isCompact_K (Kc w))
  simp only [TfunI_apply]
  have e1 : ∀ q, ∫ y in (Kc v : Set (G v)), ∑ r ∈ f'.1.support, f'.1 r *
      ∫ z in (Kc w : Set (G w)), φ.1 (g * ι v (rep (Kc v) q * y) * ι w (rep (Kc w) r * z))
        ∂haarK (Kc w) ∂haarK (Kc v) = ∑ r ∈ f'.1.support, f'.1 r *
      ∫ y in (Kc v : Set (G v)), ∫ z in (Kc w : Set (G w)),
        φ.1 (g * ι v (rep (Kc v) q * y) * ι w (rep (Kc w) r * z)) ∂haarK (Kc w) ∂haarK (Kc v) :=
    fun q => by
      rw [integral_finsetSum _ fun r _ => (hint _ _).const_mul _]
      simp only [integral_const_mul]
  have e2 : ∀ r, ∫ z in (Kc w : Set (G w)), ∑ q ∈ f.1.support, f.1 q *
      ∫ y in (Kc v : Set (G v)), φ.1 (g * ι w (rep (Kc w) r * z) * ι v (rep (Kc v) q * y))
        ∂haarK (Kc v) ∂haarK (Kc w) = ∑ q ∈ f.1.support, f.1 q *
      ∫ y in (Kc v : Set (G v)), ∫ z in (Kc w : Set (G w)),
        φ.1 (g * ι v (rep (Kc v) q * y) * ι w (rep (Kc w) r * z)) ∂haarK (Kc w) ∂haarK (Kc v) :=
    fun r => by
      simp only [mul_assoc, ← hcomm v w hvw]
      simp only [← mul_assoc]
      rw [integral_finsetSum _ fun q _ => (hint' _ _).const_mul _]
      simp only [integral_const_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [setIntegral_setIntegral_swap (Kc v) (Kc w) (Φ := fun y z =>
        φ.1 (g * ι v (rep (Kc v) q * y) * ι w (rep (Kc w) r * z))) (hc _ _)]
  simp only [e1, e2, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => ?_
  ring

theorem locOp_add (v : V) (f f' : HeckeG (Kc v)) :
    locOp hι hcomm v (f + f') = locOp hι hcomm v f + locOp hι hcomm v f' :=
  LinearMap.ext fun φ => Subtype.ext (LinearMap.congr_fun ((TlinI (Kc v) (ι v)).map_add f f')
    ⟨φ.1, mem_WsubI_of_continuous (Kc v) (hι v) φ.2.1⟩)

theorem locOp_smul (v : V) (c : ℂ) (f : HeckeG (Kc v)) :
    locOp hι hcomm v (c • f) = c • locOp hι hcomm v f :=
  LinearMap.ext fun φ => Subtype.ext (LinearMap.congr_fun ((TlinI (Kc v) (ι v)).map_smul c f)
    ⟨φ.1, mem_WsubI_of_continuous (Kc v) (hι v) φ.2.1⟩)

/-- `∏_{v ∈ T} ρ_v(x_v)` on `Wsp`. -/
def PT (T : Finset V) (x : ∀ v, HeckeG (Kc v)) : Module.End ℂ (Wsp Kc ι) :=
  T.noncommProd (fun v => locOp hι hcomm v (x v)) fun _ _ _ _ hab => locOp_comm hι hcomm hab _ _

theorem noncommProd_eps_apply (D : Finset V) (x : ∀ v, HeckeG (Kc v)) (φ : Wsp Kc ι)
    (hx : ∀ v ∈ D, x v = epsK (Kc v)) (hφ : ∀ v ∈ D, RInv Kc ι v φ.1) (comm) :
    D.noncommProd (fun v => locOp hι hcomm v (x v)) comm φ = φ := by
  induction D using Finset.induction_on with
  | empty => rw [Finset.noncommProd_empty]; rfl
  | insert a D ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, Module.End.mul_apply,
      ih (fun v hv => hx v (Finset.mem_insert_of_mem hv))
        (fun v hv => hφ v (Finset.mem_insert_of_mem hv)),
      hx a (Finset.mem_insert_self a D)]
    exact locOp_eps hι hcomm a φ (hφ a (Finset.mem_insert_self a D))

variable (Kc) in
/-- `ε = (ε_v)_v`. -/
def epsG : ∀ v, HeckeG (Kc v) := fun v => epsK (Kc v)

omit hι hcomm in
theorem epsG_eventually :
    ∀ᶠ v in Filter.cofinite, IsIdempotentElem (epsG Kc v) :=
  Eventually.of_forall fun v => epsK_idem (Kc v)

instance instFactEpsG : Fact (∀ᶠ v in Filter.cofinite, IsIdempotentElem (epsG Kc v)) :=
  ⟨epsG_eventually⟩

omit hι hcomm in
/-- The places where `x_v ≠ ε_v`. -/
def supp (x : RestrictedTensorProduct.Tuple (epsG Kc)) : Finset V :=
  (Filter.eventually_cofinite.1 x.2).toFinset

omit hι hcomm in
/-- The places where `φ` is not right `ι_v(K_v)`-invariant. -/
def bad (φ : Wsp Kc ι) : Finset V := φ.2.2.toFinset

theorem PT_stable (x : RestrictedTensorProduct.Tuple (epsG Kc)) (φ : Wsp Kc ι) {T T' : Finset V}
    (hT : supp x ∪ bad φ ⊆ T) (hT' : supp x ∪ bad φ ⊆ T') :
    PT hι hcomm T x.1 φ = PT hι hcomm T' x.1 φ := by
  have key : ∀ T, supp x ∪ bad φ ⊆ T →
      PT hι hcomm T x.1 φ = PT hι hcomm (supp x ∪ bad φ) x.1 φ := by
    intro T hT
    obtain ⟨B, hAB, hTeq, hnot⟩ : ∃ B, Disjoint (supp x ∪ bad φ) B ∧ T = (supp x ∪ bad φ) ∪ B ∧
        ∀ v ∈ B, x.1 v = epsK (Kc v) ∧ RInv Kc ι v φ.1 := by
      refine ⟨T \ (supp x ∪ bad φ), Finset.disjoint_sdiff,
        (Finset.union_sdiff_of_subset hT).symm, fun v hv => ?_⟩
      simp only [Finset.mem_sdiff, Finset.mem_union, supp, bad, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq, not_or, not_not] at hv
      exact ⟨hv.2.1, hv.2.2⟩
    subst hTeq
    unfold PT
    have e := Finset.noncommProd_union_of_disjoint hAB (fun v => locOp hι hcomm v (x.1 v))
      (fun _ _ _ _ hab => locOp_comm hι hcomm hab _ _)
    rw [e, Module.End.mul_apply,
      noncommProd_eps_apply hι hcomm _ _ _ (fun v hv => (hnot v hv).1) (fun v hv => (hnot v hv).2)]
  rw [key T hT, key T' hT']

/-- `ρ(⊗x_v)` on `Wsp`: `∏_{v ∈ T} ρ_v(x_v)` for any finite `T` containing the places where
`x_v ≠ ε_v` or `φ` is not invariant. -/
def Aop (x : RestrictedTensorProduct.Tuple (epsG Kc)) : Module.End ℂ (Wsp Kc ι) where
  toFun φ := PT hι hcomm (supp x ∪ bad φ) x.1 φ
  map_add' φ ψ := by
    have h := fun (χ : Wsp Kc ι) (hχ : supp x ∪ bad χ ⊆
        supp x ∪ (bad φ ∪ bad ψ ∪ bad (φ + ψ))) => PT_stable hι hcomm x χ subset_rfl hχ
    rw [h φ (by intro v; simp only [Finset.mem_union]; tauto),
      h ψ (by intro v; simp only [Finset.mem_union]; tauto),
      h (φ + ψ) (by intro v; simp only [Finset.mem_union]; tauto), map_add]
  map_smul' c φ := by
    have h := fun (χ : Wsp Kc ι) (hχ : supp x ∪ bad χ ⊆ supp x ∪ (bad φ ∪ bad (c • φ))) =>
      PT_stable hι hcomm x χ subset_rfl hχ
    rw [h φ (by intro v; simp only [Finset.mem_union]; tauto),
      h (c • φ) (by intro v; simp only [Finset.mem_union]; tauto), map_smul]
    rfl

theorem Aop_apply (x : RestrictedTensorProduct.Tuple (epsG Kc)) (φ : Wsp Kc ι) {T : Finset V}
    (hT : supp x ∪ bad φ ⊆ T) : Aop hι hcomm x φ = PT hι hcomm T x.1 φ :=
  PT_stable hι hcomm x φ subset_rfl hT

theorem PT_erase (T : Finset V) {μ : V} (hμ : μ ∈ T) (x : ∀ v, HeckeG (Kc v)) :
    PT hι hcomm T x = locOp hι hcomm μ (x μ) * PT hι hcomm (T.erase μ) x := by
  obtain ⟨T', hT', rfl⟩ : ∃ T', μ ∉ T' ∧ T = insert μ T' :=
    ⟨T.erase μ, Finset.notMem_erase μ T, (Finset.insert_erase hμ).symm⟩
  rw [Finset.erase_insert hT']
  unfold PT
  have e := Finset.noncommProd_insert_of_notMem T' μ (fun v => locOp hι hcomm v (x v))
    (fun _ _ _ _ hab => locOp_comm hι hcomm hab _ _) hT'
  rw [e]

/-- `x ↦ ρ(⊗x_v)` is a restricted multilinear map. -/
def Amul : RestrictedMultilinearMap ℂ (epsG Kc) (Module.End ℂ (Wsp Kc ι)) where
  toFun := Aop hι hcomm
  map_relation' x y z μ a b h hμ := LinearMap.ext fun φ => by
    let T := insert μ (supp x ∪ supp y ∪ supp z ∪ bad φ)
    have hs : ∀ w : RestrictedTensorProduct.Tuple (epsG Kc), supp w ⊆ supp x ∪ supp y ∪ supp z →
        supp w ∪ bad φ ⊆ T := fun w hw v hv => by
      simp only [Finset.mem_union] at hv
      rcases hv with hv | hv
      · have := hw hv
        simp only [T, Finset.mem_insert, Finset.mem_union] at this ⊢; tauto
      · simp only [T, Finset.mem_insert, Finset.mem_union]; tauto
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      Aop_apply hι hcomm x φ (hs x (by intro v; simp only [Finset.mem_union]; tauto)),
      Aop_apply hι hcomm y φ (hs y (by intro v; simp only [Finset.mem_union]; tauto)),
      Aop_apply hι hcomm z φ (hs z (by intro v; simp only [Finset.mem_union]; tauto)),
      PT_erase hι hcomm T (Finset.mem_insert_self _ _), PT_erase hι hcomm T
        (Finset.mem_insert_self _ _), PT_erase hι hcomm T (Finset.mem_insert_self _ _), hμ,
      locOp_add, locOp_smul, locOp_smul]
    have ey : PT hι hcomm (T.erase μ) x.1 = PT hι hcomm (T.erase μ) y.1 := by
      unfold PT
      exact Finset.noncommProd_congr rfl (fun v hv => by
        show locOp hι hcomm v (x.1 v) = locOp hι hcomm v (y.1 v)
        rw [(h v (Finset.ne_of_mem_erase hv)).1]) _
    have ez : PT hι hcomm (T.erase μ) x.1 = PT hι hcomm (T.erase μ) z.1 := by
      unfold PT
      exact Finset.noncommProd_congr rfl (fun v hv => by
        show locOp hι hcomm v (x.1 v) = locOp hι hcomm v (z.1 v)
        rw [(h v (Finset.ne_of_mem_erase hv)).2]) _
    rw [← ey, ← ez]
    rfl

/-- `ρ` on `Wsp`: the linear extension of `⊗x_v ↦ ρ(⊗x_v)`. -/
def Aglob : GlobalHeckeAlgebra (fun v => HeckeG (Kc v)) (epsG Kc) →ₗ[ℂ]
    Module.End ℂ (Wsp Kc ι) :=
  RestrictedTensorProduct.lift (Amul hι hcomm)

theorem Aglob_tprod (x : RestrictedTensorProduct.Tuple (epsG Kc)) :
    Aglob hι hcomm (RestrictedTensorProduct.tprod ℂ (epsG Kc) x) = Aop hι hcomm x :=
  RestrictedTensorProduct.lift_tprod _ _

theorem Aop_mul (x y z : RestrictedTensorProduct.Tuple (epsG Kc))
    (hz : ∀ v, z.1 v = x.1 v * y.1 v) : Aop hι hcomm z = Aop hι hcomm x * Aop hι hcomm y := by
  refine LinearMap.ext fun φ => ?_
  let T := supp x ∪ supp y ∪ supp z ∪ bad φ ∪ bad (Aop hι hcomm y φ)
  rw [Module.End.mul_apply,
    Aop_apply hι hcomm x (Aop hι hcomm y φ) (T := T) (by
      intro v; simp only [T, Finset.mem_union]; tauto),
    Aop_apply hι hcomm z φ (T := T) (by intro v; simp only [T, Finset.mem_union]; tauto),
    Aop_apply hι hcomm y φ (T := T) (by intro v; simp only [T, Finset.mem_union]; tauto)]
  rw [← Module.End.mul_apply]
  congr 1
  unfold PT
  have e := Finset.noncommProd_mul_distrib (s := T) (fun v => locOp hι hcomm v (x.1 v))
    (fun v => locOp hι hcomm v (y.1 v)) (fun _ _ _ _ hab => locOp_comm hι hcomm hab _ _)
    (fun _ _ _ _ hab => locOp_comm hι hcomm hab _ _)
    (fun _ _ _ _ hab => locOp_comm hι hcomm hab _ _)
  rw [← e]
  · exact Finset.noncommProd_congr rfl (fun v _ => by
      show locOp hι hcomm v (z.1 v) = locOp hι hcomm v (x.1 v) * locOp hι hcomm v (y.1 v)
      rw [hz v, locOp_mul]) _

omit hι hcomm in
theorem globalHecke_induction'
    (P : GlobalHeckeAlgebra (fun v => HeckeG (Kc v)) (epsG Kc) → Prop) (h0 : P 0)
    (hadd : ∀ a b, P a → P b → P (a + b))
    (hs : ∀ (c : ℂ) x, P (c • RestrictedTensorProduct.tprod ℂ (epsG Kc) x)) : ∀ a, P a := by
  intro a
  induction a using Submodule.Quotient.induction_on with
  | H z =>
    induction z using Finsupp.induction_linear with
    | zero => exact h0
    | add f g hf hg => rw [Submodule.Quotient.mk_add]; exact hadd _ _ hf hg
    | single x c =>
      have := hs c x
      rwa [show Finsupp.single x c = c • Finsupp.single x (1 : ℂ) by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one], Submodule.Quotient.mk_smul]

theorem Aglob_tprod_mul (x y : RestrictedTensorProduct.Tuple (epsG Kc)) :
    Aglob hι hcomm (RestrictedTensorProduct.tprod ℂ (epsG Kc) x *
        RestrictedTensorProduct.tprod ℂ (epsG Kc) y) =
      Aglob hι hcomm (RestrictedTensorProduct.tprod ℂ (epsG Kc) x) *
        Aglob hι hcomm (RestrictedTensorProduct.tprod ℂ (epsG Kc) y) := by
  simp only [RestrictedTensorProduct.mul_def, RestrictedTensorProduct.lmul,
    RestrictedTensorProduct.map₂, RestrictedTensorProduct.map₂Aux,
    RestrictedTensorProduct.lift_tprod, RestrictedMultilinearMap.coe_mk, LinearMap.mul_apply',
    Aglob_tprod]
  exact Aop_mul hι hcomm x y _ fun v => rfl

theorem Aglob_mul (a b : GlobalHeckeAlgebra (fun v => HeckeG (Kc v)) (epsG Kc)) :
    Aglob hι hcomm (a * b) = Aglob hι hcomm a * Aglob hι hcomm b := by
  revert b
  refine globalHecke_induction' (fun a => ∀ b, Aglob hι hcomm (a * b) =
    Aglob hι hcomm a * Aglob hι hcomm b) ?_ ?_ ?_ a
  · intro b; rw [zero_mul, map_zero, zero_mul]
  · intro a a' ha ha' b; rw [add_mul, map_add, map_add, ha, ha', add_mul]
  · intro c x b
    refine globalHecke_induction' (fun b => Aglob hι hcomm
      (c • RestrictedTensorProduct.tprod ℂ (epsG Kc) x * b) =
        Aglob hι hcomm (c • RestrictedTensorProduct.tprod ℂ (epsG Kc) x) * Aglob hι hcomm b)
      ?_ ?_ ?_ b
    · rw [mul_zero, map_zero, mul_zero]
    · intro b b' hb hb'; rw [mul_add, map_add, map_add, hb, hb', mul_add]
    · intro d y
      rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, Aglob_tprod_mul, map_smul, map_smul,
        smul_mul_assoc, mul_smul_comm]

omit hι hcomm in
/-- A linear projection of all functions onto `Wsp`. -/
def projWsp : (X → ℂ) →ₗ[ℂ] Wsp Kc ι :=
  (LinearMap.exists_leftInverse_of_injective (Wsp Kc ι).subtype
    (Submodule.ker_subtype _)).choose

omit hι hcomm in
theorem projWsp_of (φ : Wsp Kc ι) : projWsp φ.1 = φ :=
  LinearMap.congr_fun (LinearMap.exists_leftInverse_of_injective (Wsp Kc ι).subtype
    (Submodule.ker_subtype _)).choose_spec φ

/-- `ρ` on all functions on `X`, through the projection onto `Wsp`. -/
def actG : GlobalHeckeAlgebra (fun v => HeckeG (Kc v)) (epsG Kc) →ₗ[ℂ]
    Module.End ℂ (X → ℂ) where
  toFun a := (Wsp Kc ι).subtype ∘ₗ Aglob hι hcomm a ∘ₗ projWsp
  map_add' a b := by rw [map_add, LinearMap.add_comp, LinearMap.comp_add]
  map_smul' c a := by rw [map_smul, LinearMap.smul_comp, LinearMap.comp_smul]; rfl

theorem actG_mul (a b : GlobalHeckeAlgebra (fun v => HeckeG (Kc v)) (epsG Kc)) (φ : X → ℂ) :
    actG hι hcomm (a * b) φ = actG hι hcomm a (actG hι hcomm b φ) := by
  change (Aglob hι hcomm (a * b) (projWsp φ)).1 =
    (Aglob hι hcomm a (projWsp (Aglob hι hcomm b (projWsp φ)).1)).1
  rw [projWsp_of, Aglob_mul]
  rfl

theorem actG_of_mem (a : GlobalHeckeAlgebra (fun v => HeckeG (Kc v)) (epsG Kc)) (φ : Wsp Kc ι) :
    actG hι hcomm a φ.1 = (Aglob hι hcomm a φ).1 := by
  change (Aglob hι hcomm a (projWsp φ.1)).1 = _
  rw [projWsp_of]

theorem PT_list_apply (l : List V) (x : ∀ v, HeckeG (Kc v)) (φ : Wsp Kc ι) :
    (((l.map fun v => locOp hι hcomm v (x v)).prod φ).1 =
      (l.map fun v => fun ψ g => localAct (ι v) (haarK (Kc v)) (densityL (Kc v) (x v)) ψ g).foldr
        (· ∘ ·) id φ.1) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, List.map_cons, List.foldr_cons,
      Function.comp_apply, ← ih, locOp_apply]
    funext g
    exact (localHeckeAction_eqI (Kc a) (ι a) (x a) g
      ((((l.map fun v => locOp hι hcomm v (x v)).prod φ).2.1).comp
        (continuous_const.mul (hι a)))).symm

theorem actG_tprod (x : RestrictedTensorProduct.Tuple (epsG Kc)) (S : Finset V)
    (hS : ∀ v ∉ S, x.1 v = epsG Kc v) (φ : X → ℂ) (hφ : Continuous φ)
    (hfix : ∀ v ∉ S, (fun g => localAct (ι v) (haarK (Kc v)) (densityL (Kc v) (epsG Kc v)) φ g)
      = φ) :
    actG hι hcomm (RestrictedTensorProduct.tprod ℂ (epsG Kc) x) φ =
      (S.toList.map fun v => fun ψ g =>
        localAct (ι v) (haarK (Kc v)) (densityL (Kc v) (x.1 v)) ψ g).foldr (· ∘ ·) id φ := by
  have hfix' : ∀ v ∉ S, TfunI (Kc v) (ι v) (epsK (Kc v)).1 φ = φ := fun v hv => by
    conv_rhs => rw [← hfix v hv]
    funext g
    exact (localHeckeAction_eqI (Kc v) (ι v) _ g (hφ.comp (continuous_const.mul (hι v)))).symm
  have hmem : φ ∈ Wsp Kc ι := ⟨hφ, (S.finite_toSet).subset fun v hv => by
    by_contra h
    exact hv (hfix' v h ▸ rinv_TfunI v (epsK (Kc v)) φ)⟩
  have hsub : supp x ∪ bad ⟨φ, hmem⟩ ⊆ S := by
    intro v hv
    by_contra h
    simp only [Finset.mem_union, supp, bad, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hv
    rcases hv with hv | hv
    · exact hv (hS v h)
    · exact hv (hfix' v h ▸ rinv_TfunI v (epsK (Kc v)) φ)
  rw [show φ = (⟨φ, hmem⟩ : Wsp Kc ι).1 from rfl, actG_of_mem, Aglob_tprod,
    Aop_apply hι hcomm x _ hsub, ← PT_list_apply hι hcomm]
  have e := Finset.noncommProd_toFinset S.toList (fun v => locOp hι hcomm v (x.1 v))
    (fun _ _ _ _ hab => locOp_comm hι hcomm hab _ _) S.nodup_toList
  rw [← e]
  unfold PT
  congr 2
  exact Finset.noncommProd_congr (Finset.toList_toFinset S).symm (fun _ _ => rfl) _

omit hι hcomm in
/-- The constant function `1` in `Wsp`. -/
def oneW : Wsp Kc ι :=
  ⟨fun _ => 1, show Continuous (fun _ : X => (1 : ℂ)) ∧ {v | ¬ RInv Kc ι v fun _ => 1}.Finite from
    ⟨continuous_const, by simp [RInv]⟩⟩

theorem locOp_oneW (v : V) (f : HeckeG (Kc v)) :
    ∃ c : ℂ, locOp hι hcomm v f oneW = c • oneW :=
  ⟨∑ q ∈ f.1.support, f.1 q * ((haarK (Kc v)).real (Kc v : Set (G v)) : ℂ),
    Subtype.ext (funext fun g => by
      rw [locOp_apply, TfunI_apply]
      simp only [oneW, setIntegral_const, Complex.real_smul, mul_one, Submodule.coe_smul,
        Pi.smul_apply, smul_eq_mul])⟩

theorem noncommProd_oneW (T : Finset V) (x : ∀ v, HeckeG (Kc v)) (comm) :
    ∃ c : ℂ, T.noncommProd (fun v => locOp hι hcomm v (x v)) comm oneW = c • oneW := by
  induction T using Finset.induction_on with
  | empty =>
    have e := Finset.noncommProd_empty (fun v => locOp hι hcomm v (x v)) comm
    exact ⟨1, by rw [e, one_smul]; rfl⟩
  | insert a T ha ih =>
    have e := Finset.noncommProd_insert_of_notMem T a (fun v => locOp hι hcomm v (x v)) comm ha
    obtain ⟨c, hc⟩ := ih (comm.mono fun _ => Finset.mem_insert_of_mem)
    obtain ⟨d, hd⟩ := locOp_oneW hι hcomm a (x a)
    refine ⟨c * d, ?_⟩
    rw [e, Module.End.mul_apply, hc, map_smul, hd, smul_smul]

theorem Aglob_oneW (a : GlobalHeckeAlgebra (fun v => HeckeG (Kc v)) (epsG Kc)) :
    ∃ c : ℂ, Aglob hι hcomm a oneW = c • oneW := by
  refine globalHecke_induction' (fun a => ∃ c : ℂ, Aglob hι hcomm a oneW = c • oneW)
    ⟨0, by simp⟩ ?_ ?_ a
  · rintro a b ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c + d, by rw [map_add, LinearMap.add_apply, hc, hd, add_smul]⟩
  · intro c x
    obtain ⟨d, hd⟩ := noncommProd_oneW hι hcomm (supp x ∪ bad (oneW : Wsp Kc ι)) x.1
      (fun _ _ _ _ hab => locOp_comm hι hcomm hab _ _)
    refine ⟨c * d, ?_⟩
    rw [map_smul, LinearMap.smul_apply, Aglob_tprod]
    change c • PT hι hcomm (supp x ∪ bad (oneW : Wsp Kc ι)) x.1 oneW = _
    unfold PT
    rw [hd, smul_smul]

/-- `H'` maps the constant `1` into the line `ℂ · 1`. -/
theorem actG_one_mem (a : GlobalHeckeAlgebra (fun v => HeckeG (Kc v)) (epsG Kc)) :
    actG hι hcomm a (fun _ => 1) ∈ Submodule.span ℂ {(fun _ : X => (1 : ℂ))} := by
  obtain ⟨c, hc⟩ := Aglob_oneW hι hcomm a
  rw [show (fun _ : X => (1 : ℂ)) = (oneW : Wsp Kc ι).1 from rfl, actG_of_mem, hc]
  exact Submodule.smul_mem _ c (Submodule.subset_span rfl)

end Global

section Split

variable (F : Type*) [Field F]

/-- The standard basis `E₁₁, E₁₂, E₂₁, E₂₂` of `M(2, F)`, indexed by `Fin 4`. -/
def matrixBasis : Module.Basis (Fin 4) F (Matrix (Fin 2) (Fin 2) F) :=
  (Matrix.stdBasis F (Fin 2) (Fin 2)).reindex finProdFinEquiv

/-- The coordinates of `m` in the standard basis are its entries. -/
theorem stdBasis_repr_apply (m : Matrix (Fin 2) (Fin 2) F) (i j : Fin 2) :
    (Matrix.stdBasis F (Fin 2) (Fin 2)).repr m (i, j) = m i j := by
  simp [Matrix.stdBasis]

/-- The standard splitting `θ : L ⊗[F] M(2, F) ≃ₐ[L] M(2, L)`, `a ⊗ m ↦ a · m`. -/
def matrixSplit (L : Type*) [Field L] [Algebra F L] :
    L ⊗[F] Matrix (Fin 2) (Fin 2) F ≃ₐ[L] Matrix (Fin 2) (Fin 2) L :=
  { (matrixEquivTensor (Fin 2) F L).symm with
    commutes' := fun a => by
      change (matrixEquivTensor (Fin 2) F L).symm (a ⊗ₜ 1) = _
      rw [matrixEquivTensor_apply_symm]
      simp [Algebra.algebraMap_eq_smul_one] }

/-- The entries of `θ(x)` are the coordinates of `x` in the `L`-basis `1 ⊗ B`. -/
theorem matrixSplit_apply (L : Type*) [Field L] [Algebra F L]
    (x : L ⊗[F] Matrix (Fin 2) (Fin 2) F) (i j : Fin 2) :
    matrixSplit F L x i j =
      (Algebra.TensorProduct.basis L (matrixBasis F)).repr x (finProdFinEquiv (i, j)) := by
  induction x with
  | zero => simp
  | tmul a m =>
    change (matrixEquivTensor (Fin 2) F L).symm (a ⊗ₜ m) i j = _
    rw [matrixEquivTensor_apply_symm, Algebra.TensorProduct.basis_repr_tmul]
    simp [matrixBasis, stdBasis_repr_apply]
  | add x y hx hy => simp [map_add, hx, hy]

/-- A condition on the four indices `Fin 4 ≃ Fin 2 × Fin 2`, read entrywise. -/
theorem forall_fin_four_iff (P : Fin 4 → Prop) :
    (∀ k, P k) ↔ ∀ i j : Fin 2, P (finProdFinEquiv (i, j)) := by
  refine ⟨fun h i j => h _, fun h k => ?_⟩
  simpa using h (finProdFinEquiv (m := 2) (n := 2) |>.symm k).1
    (finProdFinEquiv (m := 2) (n := 2) |>.symm k).2

/-- The split quaternion algebra `M(2, F)` with `B = {E₁₁, E₁₂, E₂₁, E₂₂}` and the standard
`θ_v : F_v ⊗ M(2, F) ≃ M(2, F_v)` at every place: `θ_v(L_v) = M(2, O_v)` at every `v`. -/
def matrixSplittingFamily {V : Type*} (K : V → Type*) [∀ v, Field (K v)] [∀ v, Algebra F (K v)]
    (O : ∀ v, Subring (K v)) : SplittingFamily F (Matrix (Fin 2) (Fin 2) F) K O where
  basis := matrixBasis F
  iso v _ := matrixSplit F (K v)
  integral := Eventually.of_forall fun v => ⟨⟨matrixSplit F (K v)⟩, fun x => by
    simp only [QuaternionAlgebra.localLattice, Set.mem_ofPred_eq, matrixSplit_apply]
    exact forall_fin_four_iff _⟩

end Split

section GLTwo

variable (p : ℕ) [Fact p.Prime]

instance instCompactMatrixZp : CompactSpace (Matrix (Fin 2) (Fin 2) ℤ_[p]) :=
  inferInstanceAs (CompactSpace (Fin 2 → Fin 2 → ℤ_[p]))

/-- `M₂(ℤ_p) → M₂(ℚ_p)`. -/
def intMat : Matrix (Fin 2) (Fin 2) ℤ_[p] →* Matrix (Fin 2) (Fin 2) ℚ_[p] :=
  ((PadicInt.Coe.ringHom (p := p)).mapMatrix :
    Matrix (Fin 2) (Fin 2) ℤ_[p] →+* Matrix (Fin 2) (Fin 2) ℚ_[p]).toMonoidHom

/-- `K = GL(2, ℤ_p) ≤ GL(2, ℚ_p)`. -/
def Kp : Subgroup (GL (Fin 2) ℚ_[p]) := (Units.map (intMat p)).range

theorem isCompact_Kp : IsCompact (Kp p : Set (GL (Fin 2) ℚ_[p])) :=
  isCompact_range (Continuous.units_map (intMat p)
    (continuous_id.matrix_map continuous_subtype_val))

theorem intMat_injective : Function.Injective (intMat p) := fun _ _ h =>
  Matrix.ext fun i j => Subtype.ext (congrFun (congrFun h i) j)

theorem mem_Kp_iff (g : GL (Fin 2) ℚ_[p]) : g ∈ Kp p ↔
    ∀ i j, ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ ≤ 1 ∧
      ‖((g⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ ≤ 1 := by
  constructor
  · rintro ⟨u, rfl⟩ i j
    refine ⟨(PadicInt.norm_le_one ((u : Matrix (Fin 2) (Fin 2) ℤ_[p]) i j) :), ?_⟩
    rw [← map_inv]
    exact (PadicInt.norm_le_one (((u⁻¹ : GL (Fin 2) ℤ_[p]) : Matrix (Fin 2) (Fin 2) ℤ_[p]) i j) :)
  · intro h
    let M : Matrix (Fin 2) (Fin 2) ℤ_[p] := fun i j =>
      ⟨(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j, (h i j).1⟩
    let N : Matrix (Fin 2) (Fin 2) ℤ_[p] := fun i j =>
      ⟨((g⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j, (h i j).2⟩
    have hM : intMat p M = g := rfl
    have hN : intMat p N = ((g⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) := rfl
    refine ⟨⟨M, N, intMat_injective p ?_, intMat_injective p ?_⟩, Units.ext hM⟩
    · rw [map_mul, hM, hN, map_one]; exact g.mul_inv
    · rw [map_mul, hM, hN, map_one]; exact g.inv_mul

theorem isOpen_Kp : IsOpen (Kp p : Set (GL (Fin 2) ℚ_[p])) := by
  have h : (Kp p : Set (GL (Fin 2) ℚ_[p])) = ⋂ i, ⋂ j,
      ((fun g : GL (Fin 2) ℚ_[p] => (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j) ⁻¹'
          Metric.closedBall 0 1 ∩
        (fun g : GL (Fin 2) ℚ_[p] =>
          ((g⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j) ⁻¹'
          Metric.closedBall 0 1) := by
    ext g
    simp only [SetLike.mem_coe, mem_Kp_iff, Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage,
      mem_closedBall_zero_iff]
  rw [h]
  have hb : IsOpen (Metric.closedBall (0 : ℚ_[p]) 1) :=
    IsUltrametricDist.isOpen_closedBall (0 : ℚ_[p]) one_ne_zero
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => IsOpen.inter ?_ ?_
  · exact hb.preimage ((Units.continuous_val (M := Matrix (Fin 2) (Fin 2) ℚ_[p])).matrix_elem i j)
  · exact hb.preimage (((Units.continuous_val (M := Matrix (Fin 2) (Fin 2) ℚ_[p])).comp
      continuous_inv).matrix_elem i j)

end GLTwo

section Place

attribute [local instance] localUnitTopology localUnitMeasurableSpace

/-- `M' = M(2, ℚ)` at the one place `2`: `F_2 = ℚ_2`, `O_2 = ℤ_2`. -/
def splitTwo : SplittingFamily ℚ (Matrix (Fin 2) (Fin 2) ℚ) (fun _ : Unit => ℚ_[2])
    (fun _ => PadicInt.subring 2) :=
  matrixSplittingFamily ℚ _ _

/-- `K_2 = GL(2, ℤ_2)`. -/
abbrev KstTwo : Unit → Subgroup (GL (Fin 2) ℚ_[2]) := fun _ => Kp 2

/-- The `2`-adic absolute value. -/
def abvTwo : Unit → AbsoluteValue ℚ_[2] ℝ :=
  fun _ => IsAbsoluteValue.toAbsoluteValue (norm : ℚ_[2] → ℝ)

/-- `G'_2 = (ℚ_2 ⊗ M(2, ℚ))ˣ`. -/
abbrev GTwo : Type := (ℚ_[2] ⊗[ℚ] Matrix (Fin 2) (Fin 2) ℚ)ˣ

/-- `K'_2`, the standard maximal compact subgroup of `G'_2`. -/
abbrev KTwo : Subgroup GTwo := splitTwo.maximalCompact KstTwo abvTwo ()

/-- `θ_2 : G'_2 → GL(2, ℚ_2)`. -/
abbrev thetaTwo : GTwo →* GL (Fin 2) ℚ_[2] :=
  Units.map (matrixSplit ℚ ℚ_[2] : ℚ_[2] ⊗[ℚ] Matrix (Fin 2) (Fin 2) ℚ →* _)

theorem KTwo_eq : KTwo = (Kp 2).comap thetaTwo :=
  splitTwo.maximalCompact_of_isSplit KstTwo abvTwo (v := ()) ⟨matrixSplit ℚ ℚ_[2]⟩

instance instIsModuleTopologyMatrixTwo : IsModuleTopology ℚ_[2] (Matrix (Fin 2) (Fin 2) ℚ_[2]) :=
  inferInstanceAs (IsModuleTopology ℚ_[2] (Fin 2 → Fin 2 → ℚ_[2]))

/-- `θ_2 : G'_2 ≃ GL(2, ℚ_2)` is a homeomorphism. -/
def thetaHomeo : GTwo ≃ₜ GL (Fin 2) ℚ_[2] :=
  letI : TopologicalSpace (ℚ_[2] ⊗[ℚ] Matrix (Fin 2) (Fin 2) ℚ) :=
    moduleTopology ℚ_[2] (ℚ_[2] ⊗[ℚ] Matrix (Fin 2) (Fin 2) ℚ)
  haveI : IsModuleTopology ℚ_[2] (ℚ_[2] ⊗[ℚ] Matrix (Fin 2) (Fin 2) ℚ) := ⟨rfl⟩
  haveI : ContinuousAdd (ℚ_[2] ⊗[ℚ] Matrix (Fin 2) (Fin 2) ℚ) :=
    IsModuleTopology.toContinuousAdd ℚ_[2] _
  { toEquiv := (Units.mapEquiv (matrixSplit ℚ ℚ_[2]).toMulEquiv).toEquiv
    continuous_toFun := Continuous.units_map _
      (IsModuleTopology.continuous_of_linearMap (matrixSplit ℚ ℚ_[2]).toLinearMap)
    continuous_invFun := Continuous.units_map _
      (IsModuleTopology.continuous_of_linearMap (matrixSplit ℚ ℚ_[2]).symm.toLinearMap) }

theorem coe_thetaHomeo : (thetaHomeo : GTwo → GL (Fin 2) ℚ_[2]) = thetaTwo := rfl

theorem coe_KTwo : (KTwo : Set GTwo) = thetaHomeo ⁻¹' (Kp 2 : Set (GL (Fin 2) ℚ_[2])) := by
  rw [KTwo_eq, coe_thetaHomeo]; rfl

instance instT2SpaceGTwo : T2Space GTwo := thetaHomeo.symm.t2Space

instance instBorelSpaceGTwo : BorelSpace GTwo := ⟨rfl⟩

instance instFactKTwo : Fact (IsOpen (KTwo : Set GTwo) ∧ IsCompact (KTwo : Set GTwo)) :=
  ⟨⟨coe_KTwo ▸ (isOpen_Kp 2).preimage thetaHomeo.continuous,
    coe_KTwo ▸ thetaHomeo.isCompact_preimage.2 (isCompact_Kp 2)⟩⟩

instance instFactKTwoOpen : Fact (∀ v : Unit, IsOpen
    (splitTwo.maximalCompact KstTwo abvTwo v : Set GTwo)) :=
  ⟨fun _ => (isOpen_K KTwo)⟩

/-- `G'_A` for the one place `2`. -/
abbrev AdTwo : Type := splitTwo.adeleGroup KstTwo abvTwo

/-- `ι_2 : G'_2 → G'_A`, `RestrictedProduct.mulSingle`. -/
def iotaTwo : GTwo →* AdTwo where
  toFun := RestrictedProduct.mulSingle (splitTwo.maximalCompact KstTwo abvTwo) ()
  map_one' := RestrictedProduct.mulSingle_one _ _
  map_mul' x y := RestrictedProduct.mulSingle_mul (splitTwo.maximalCompact KstTwo abvTwo) () x y

theorem continuous_iotaTwo : Continuous iotaTwo := by
  have h1 : Continuous (Y := Πʳ v : Unit, [GTwo, (splitTwo.maximalCompact KstTwo abvTwo v :
      Set GTwo)]_[⊥]) fun x => ⟨Pi.mulSingle () x, Filter.eventually_bot⟩ :=
    RestrictedProduct.continuous_rng_of_bot.2 (by
      show Continuous fun x : GTwo => (Pi.mulSingle () x : Unit → GTwo)
      exact continuous_mulSingle (A := fun _ : Unit => GTwo) ())
  exact (RestrictedProduct.continuous_inclusion (Filter.cofinite_eq_bot.le)).comp h1

/-- The functions on `G'_A` on which `ρ` acts. -/
abbrev FunAd : Type := AdTwo → ℂ

/-- `ρ(x)φ(g) = ∫_{G'_2} φ(g ι_2(h)) f_x(h) dg(h)` on continuous `φ`, linearly extended. -/
def actTwo : GlobalHeckeAlgebra (fun _ : Unit => HeckeG KTwo) (epsU KTwo) →ₗ[ℂ]
    Module.End ℂ FunAd :=
  (ExtTI KTwo iotaTwo).comp (evalU KTwo)

/-- The spherical Hecke action of `H' = H(G'_2, K'_2)` on functions on `G'_A` (one place `2`,
`M' = M(2, ℚ)`): `dg` the Haar measure with `vol(K'_2) = 1`, `f ∈ H'_2` the density
`h ↦ f(hK'_2)`, `ε_2 = 1_{K'_2}`, `ρ(f)φ(g) = ∫ φ(g ι_2(h)) f(h) dg(h)` on continuous `φ`.
Jacquet–Langlands, *Automorphic Forms on GL(2)*, §14, p. 240 (with §9, p. 155). -/
def sphericalHeckeActionTwo :
    HeckeAction splitTwo KstTwo abvTwo (fun _ : Unit => HeckeG KTwo) (epsU KTwo) where
  μ _ := haarK KTwo
  measurableSet_maximalCompact _ := (isOpen_K KTwo).measurableSet
  integral_mul_left _ k _ f := integral_mul_left_eq_self f k
  measure_ne_zero _ := by rw [haarK_K]; exact one_ne_zero
  measure_ne_top _ := by rw [haarK_K]; exact ENNReal.one_ne_top
  density _ := densityL KTwo
  density_mem_translationFinite _ f := densityL_mem_translationFinite f
  density_hasCompactSupport _ f := hasCompactSupport_densityL f
  density_integrable _ f := integrable_densityL f
  density_ε _ := by
    funext x
    classical
    change ((volK KTwo : ℂ)⁻¹ • Finsupp.single (QuotientGroup.mk 1 : Qc KTwo) (1 : ℂ))
      (QuotientGroup.mk x) = _
    rw [Finsupp.smul_apply, Finsupp.single_apply, Set.indicator_apply]
    have hx1 : ((QuotientGroup.mk 1 : Qc KTwo) = QuotientGroup.mk x) ↔
        x ∈ (KTwo : Set GTwo) := by
      rw [QuotientGroup.eq, inv_one, one_mul]; rfl
    by_cases hx : x ∈ (KTwo : Set GTwo)
    · rw [if_pos (hx1.2 hx), if_pos hx, smul_eq_mul, mul_one]; rfl
    · rw [if_neg (fun h => hx (hx1.1 h)), if_neg hx, smul_zero]
  act := actTwo
  act_tprod x S hS φ hφ hfix := by
    change ExtTI KTwo iotaTwo (evalU KTwo (RestrictedTensorProduct.tprod ℂ (epsU KTwo) x)) φ = _
    rw [evalU_tprod, ExtTI_of_mem KTwo iotaTwo _
      (mem_WsubI_of_continuous KTwo continuous_iotaTwo hφ)]
    have hc : ∀ g, Continuous (pullAt iotaTwo φ g) := fun g =>
      hφ.comp (continuous_const.mul continuous_iotaTwo)
    by_cases h : () ∈ S
    · rw [show S = {()} from Finset.eq_singleton_iff_unique_mem.2 ⟨h, fun _ _ => rfl⟩]
      simp only [Finset.toList_singleton, List.map_cons, List.map_nil, List.foldr_cons,
        List.foldr_nil, Function.comp_apply, id]
      funext g
      exact (localHeckeAction_eqI KTwo iotaTwo _ g (hc g)).symm
    · have h1 := hfix () h
      rw [show S = ∅ from Finset.eq_empty_of_forall_notMem fun v => by cases v; exact h]
      simp only [Finset.toList_empty, List.map_nil, List.foldr_nil, id]
      rw [hS () h]
      funext g
      rw [← localHeckeAction_eqI KTwo iotaTwo _ g (hc g)]
      exact congrFun h1 g
  act_mul f f' φ _ := by
    change ExtTI KTwo iotaTwo (evalU KTwo (f * f')) φ =
      ExtTI KTwo iotaTwo (evalU KTwo f) (ExtTI KTwo iotaTwo (evalU KTwo f') φ)
    rw [evalU_mul, ExtTI_mul]

/-- On the constant function, `ρ(x)` is multiplication by the scalar `∑_q f_x(q) vol(K'_2)`. -/
theorem actTwo_one (a : GlobalHeckeAlgebra (fun _ : Unit => HeckeG KTwo) (epsU KTwo)) :
    sphericalHeckeActionTwo.act a (fun _ => 1) =
      Tfun KTwo (evalU KTwo a).1 (fun _ => 1) 1 • (fun _ : AdTwo => (1 : ℂ)) := by
  change ExtTI KTwo iotaTwo (evalU KTwo a) (fun _ => 1) = _
  rw [ExtTI_of_mem KTwo iotaTwo _
    (mem_WsubI_of_continuous KTwo continuous_iotaTwo continuous_const)]
  funext g
  rw [Pi.smul_apply, smul_eq_mul, mul_one]
  rfl

/-- The unit `⊗ ε_v = 1_{K'_2}` fixes the constant function: `ρ` is not the zero action. -/
theorem actTwo_eps_one :
    sphericalHeckeActionTwo.act (RestrictedTensorProduct.tprod ℂ (epsU KTwo)
      ⟨epsU KTwo, Eventually.of_forall fun _ => rfl⟩) (fun _ => 1) = fun _ => 1 := by
  rw [actTwo_one, evalU_tprod]
  have hv : (volK KTwo : ℂ) ≠ 0 := volK_ne_zero KTwo
  have h : Tfun KTwo (epsK KTwo).1 (fun _ => 1) 1 = 1 := by
    change ((volK KTwo : ℂ)⁻¹ • Finsupp.single (QuotientGroup.mk 1 : Qc KTwo) (1 : ℂ)).sum
      (fun q c => c * avgK KTwo (fun _ => 1) (1 * rep KTwo q)) = 1
    rw [Finsupp.smul_single, Finsupp.sum_single_index (zero_mul _),
      avgK_of_mul_right (fun _ _ _ => rfl), smul_eq_mul, mul_one, mul_one, inv_mul_cancel₀ hv]
  simp only [epsU, h, one_smul]

/-- The constant function `1` on `G'_F\G'_A` is an automorphic form (for `M' = M(2, ℚ)` at the
one place `2`, `ρ` the spherical Hecke action, the elementary idempotents read as idempotents):
continuous, left invariant, and every `{ρ(ξf)1}` lies in the line `ℂ · 1`.
Jacquet–Langlands, *Automorphic Forms on GL(2)*, §14, p. 240. -/
theorem isAutomorphicForm_one :
    IsAutomorphicForm splitTwo KstTwo abvTwo (fun _ f => IsIdempotentElem f)
      sphericalHeckeActionTwo (fun _ => 1) where
  continuous := continuous_const
  map_rational_mul _ _ _ _ := rfl
  eventually_mul_mulSingle := Eventually.of_forall fun _ _ _ _ => rfl
  finiteDimensional_hecke ξ _ := by
    refine Submodule.finiteDimensional_of_le (Submodule.span_le.2 ?_ :
      _ ≤ Submodule.span ℂ {(fun _ : AdTwo => (1 : ℂ))})
    rintro _ ⟨f, rfl⟩
    show sphericalHeckeActionTwo.act (ξ * f) (fun _ => 1) ∈ _
    rw [actTwo_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

end Place

section AllPrimes

attribute [local instance] localUnitTopology localUnitMeasurableSpace

instance instFactPrimes (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

/-- `M' = M(2, ℚ)` at every finite place `p`: `F_p = ℚ_p`, `O_p = ℤ_p`. -/
def splitA : SplittingFamily ℚ (Matrix (Fin 2) (Fin 2) ℚ) (fun p : Nat.Primes => ℚ_[p])
    (fun p => PadicInt.subring p) :=
  matrixSplittingFamily ℚ _ _

/-- `K_p = GL(2, ℤ_p)`. -/
abbrev KstA : ∀ p : Nat.Primes, Subgroup (GL (Fin 2) ℚ_[p]) := fun p => Kp p

/-- The `p`-adic absolute values. -/
def abvA : ∀ p : Nat.Primes, AbsoluteValue ℚ_[p] ℝ :=
  fun _ => IsAbsoluteValue.toAbsoluteValue (norm : ℚ_[_] → ℝ)

/-- `G'_p = (ℚ_p ⊗ M(2, ℚ))ˣ`. -/
abbrev GP (p : Nat.Primes) : Type := (ℚ_[p] ⊗[ℚ] Matrix (Fin 2) (Fin 2) ℚ)ˣ

/-- `K'_p`. -/
abbrev KP (p : Nat.Primes) : Subgroup (GP p) := splitA.maximalCompact KstA abvA p

/-- `θ_p : G'_p → GL(2, ℚ_p)`. -/
abbrev thetaP (p : Nat.Primes) : GP p →* GL (Fin 2) ℚ_[p] :=
  Units.map (matrixSplit ℚ ℚ_[p] : ℚ_[p] ⊗[ℚ] Matrix (Fin 2) (Fin 2) ℚ →* _)

theorem KP_eq (p : Nat.Primes) : KP p = (Kp p).comap (thetaP p) :=
  splitA.maximalCompact_of_isSplit KstA abvA (v := p) ⟨matrixSplit ℚ ℚ_[p]⟩

instance instIsModuleTopologyMatrixP (p : Nat.Primes) :
    IsModuleTopology ℚ_[p] (Matrix (Fin 2) (Fin 2) ℚ_[p]) :=
  inferInstanceAs (IsModuleTopology ℚ_[p] (Fin 2 → Fin 2 → ℚ_[p]))

/-- `θ_p : G'_p ≃ GL(2, ℚ_p)` is a homeomorphism. -/
def thetaHomeoP (p : Nat.Primes) : GP p ≃ₜ GL (Fin 2) ℚ_[p] :=
  letI : TopologicalSpace (ℚ_[p] ⊗[ℚ] Matrix (Fin 2) (Fin 2) ℚ) :=
    moduleTopology ℚ_[p] (ℚ_[p] ⊗[ℚ] Matrix (Fin 2) (Fin 2) ℚ)
  haveI : IsModuleTopology ℚ_[p] (ℚ_[p] ⊗[ℚ] Matrix (Fin 2) (Fin 2) ℚ) := ⟨rfl⟩
  haveI : ContinuousAdd (ℚ_[p] ⊗[ℚ] Matrix (Fin 2) (Fin 2) ℚ) :=
    IsModuleTopology.toContinuousAdd ℚ_[p] _
  { toEquiv := (Units.mapEquiv (matrixSplit ℚ ℚ_[p]).toMulEquiv).toEquiv
    continuous_toFun := Continuous.units_map _
      (IsModuleTopology.continuous_of_linearMap (matrixSplit ℚ ℚ_[p]).toLinearMap)
    continuous_invFun := Continuous.units_map _
      (IsModuleTopology.continuous_of_linearMap (matrixSplit ℚ ℚ_[p]).symm.toLinearMap) }

theorem coe_KP (p : Nat.Primes) :
    (KP p : Set (GP p)) = thetaHomeoP p ⁻¹' (Kp p : Set (GL (Fin 2) ℚ_[p])) := by
  rw [KP_eq]; rfl

instance instT2SpaceGP (p : Nat.Primes) : T2Space (GP p) := (thetaHomeoP p).symm.t2Space

instance instBorelSpaceGP (p : Nat.Primes) : BorelSpace (GP p) := ⟨rfl⟩

instance instFactKP (p : Nat.Primes) :
    Fact (IsOpen (KP p : Set (GP p)) ∧ IsCompact (KP p : Set (GP p))) :=
  ⟨⟨coe_KP p ▸ (isOpen_Kp p).preimage (thetaHomeoP p).continuous,
    coe_KP p ▸ (thetaHomeoP p).isCompact_preimage.2 (isCompact_Kp p)⟩⟩

instance instFactKPOpen : Fact (∀ p : Nat.Primes, IsOpen
    (splitA.maximalCompact KstA abvA p : Set (GP p))) :=
  ⟨fun p => isOpen_K (KP p)⟩

/-- `G'_A = GL(2, A_f)`: the restricted product over all primes. -/
abbrev AdA : Type := splitA.adeleGroup KstA abvA

/-- `ι_p : G'_p → G'_A`, `RestrictedProduct.mulSingle`. -/
def iotaA (p : Nat.Primes) : GP p →* AdA where
  toFun := RestrictedProduct.mulSingle (splitA.maximalCompact KstA abvA) p
  map_one' := RestrictedProduct.mulSingle_one _ _
  map_mul' x y := RestrictedProduct.mulSingle_mul (splitA.maximalCompact KstA abvA) p x y

theorem continuous_iotaA (p : Nat.Primes) : Continuous (iotaA p) := by
  have hle : Filter.cofinite ≤ Filter.principal ({p}ᶜ : Set Nat.Primes) :=
    Filter.le_principal_iff.2 (Set.finite_singleton p).compl_mem_cofinite
  have h1 : Continuous (Y := Πʳ q : Nat.Primes, [GP q, (splitA.maximalCompact KstA abvA q :
      Set (GP q))]_[Filter.principal ({p}ᶜ : Set Nat.Primes)]) fun x =>
      ⟨Pi.mulSingle p x, Filter.mem_principal.2 fun q hq => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hq
        simp only [Set.mem_ofPred_eq, Pi.mulSingle_eq_of_ne hq, SetLike.mem_coe, one_mem]⟩ :=
    RestrictedProduct.continuous_rng_of_principal.2 (by
      show Continuous fun x : GP p => (Pi.mulSingle p x : ∀ q, GP q)
      exact continuous_mulSingle p)
  exact (RestrictedProduct.continuous_inclusion hle).comp h1

theorem iotaA_comm (p q : Nat.Primes) (hpq : p ≠ q) (a : GP p) (b : GP q) :
    iotaA p a * iotaA q b = iotaA q b * iotaA p a :=
  Subtype.ext (Pi.mulSingle_commute hpq a b).eq

/-- The spherical Hecke action of `H' = ⊗_{ε_p} H(G'_p, K'_p)` on functions on
`G'_A = GL(2, A_f)` (`M' = M(2, ℚ)`, all primes): `dg_p` the Haar measure with `vol(K'_p) = 1`,
`f ∈ H'_p` the density `h ↦ f(hK'_p)`, `ε_p = 1_{K'_p}`,
`ρ(⊗f_p)φ(g) = ∏_p ∫ φ(g ι_p(h)) f_p(h) dg_p(h)` on continuous `φ` right `K'_p`-invariant for almost
all `p` (a finite product there).
Jacquet–Langlands, *Automorphic Forms on GL(2)*, §14, p. 240 (with §9, p. 155). -/
def sphericalHeckeActionA :
    HeckeAction splitA KstA abvA (fun p => HeckeG (KP p)) (epsG KP) where
  μ p := haarK (KP p)
  measurableSet_maximalCompact p := (isOpen_K (KP p)).measurableSet
  integral_mul_left _ k _ f := integral_mul_left_eq_self f k
  measure_ne_zero p := by rw [haarK_K]; exact one_ne_zero
  measure_ne_top p := by rw [haarK_K]; exact ENNReal.one_ne_top
  density p := densityL (KP p)
  density_ε p := by
    funext x
    classical
    change ((volK (KP p) : ℂ)⁻¹ • Finsupp.single (QuotientGroup.mk 1 : Qc (KP p)) (1 : ℂ))
      (QuotientGroup.mk x) = _
    rw [Finsupp.smul_apply, Finsupp.single_apply, Set.indicator_apply]
    have hx1 : ((QuotientGroup.mk 1 : Qc (KP p)) = QuotientGroup.mk x) ↔
        x ∈ (KP p : Set (GP p)) := by
      rw [QuotientGroup.eq, inv_one, one_mul]; rfl
    by_cases hx : x ∈ (KP p : Set (GP p))
    · rw [if_pos (hx1.2 hx), if_pos hx, smul_eq_mul, mul_one]; rfl
    · rw [if_neg (fun h => hx (hx1.1 h)), if_neg hx, smul_zero]
  density_mem_translationFinite _ f := densityL_mem_translationFinite f
  density_hasCompactSupport _ f := hasCompactSupport_densityL f
  density_integrable _ f := integrable_densityL f
  act := actG continuous_iotaA iotaA_comm
  act_tprod x S hS φ hφ hfix := actG_tprod continuous_iotaA iotaA_comm x S hS φ hφ hfix
  act_mul f f' φ _ := actG_mul continuous_iotaA iotaA_comm f f' φ

/-- The trivial automorphic form: the constant function `1` on `G'_F\G'_A = GL(2, ℚ)\GL(2, A_f)`
(`M' = M(2, ℚ)`, all finite places, `ρ` the spherical Hecke action `sphericalHeckeActionA`, the
elementary idempotents read as idempotents); it is `χ(ν(g))` for `χ = 1`. Continuous, left
`G'_F`-invariant, right `K'_p`-invariant at every `p`, and every `{ρ(ξf)1}` lies in `ℂ · 1`.
Jacquet–Langlands, *Automorphic Forms on GL(2)*, §14, p. 240. -/
theorem isAutomorphicForm_oneA :
    IsAutomorphicForm splitA KstA abvA (fun _ f => IsIdempotentElem f)
      sphericalHeckeActionA (fun _ => 1) where
  continuous := continuous_const
  map_rational_mul _ _ _ _ := rfl
  eventually_mul_mulSingle := Eventually.of_forall fun _ _ _ _ => rfl
  finiteDimensional_hecke ξ _ := by
    refine Submodule.finiteDimensional_of_le (Submodule.span_le.2 ?_ :
      _ ≤ Submodule.span ℂ {(fun _ : AdA => (1 : ℂ))})
    rintro _ ⟨f, rfl⟩
    exact actG_one_mem continuous_iotaA iotaA_comm (ξ * f)

end AllPrimes

instance instFactFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- The quadratic character of `(ℤ/5)ˣ`: `1` on the squares `±1`, `-1` on `±2`. -/
def psiFive : (ZMod 5)ˣ →* ℤˣ where
  toFun u := if (u : ZMod 5) ^ 2 = 1 then 1 else -1
  map_one' := by simp
  map_mul' u w := by
    have key : ∀ x y : ZMod 5, x ≠ 0 → y ≠ 0 →
        (if (x * y) ^ 2 = 1 then (1 : ℤˣ) else -1) =
          (if x ^ 2 = 1 then 1 else -1) * (if y ^ 2 = 1 then 1 else -1) := by decide
    simpa using key u w u.ne_zero w.ne_zero

/-- `ψ(n)` for `n ∈ ℕ`: `ψ(n mod 5)` when `5 ∤ n`, and `1` when `5 ∣ n`. -/
def psiNat (n : ℕ) : ℤˣ :=
  if ((n : ZMod 5)) ^ 2 = 1 then 1 else if (n : ZMod 5) = 0 then 1 else -1

theorem psiNat_five : psiNat 5 = 1 := by decide

/-- The `p`-adic valuation `ℚ_pˣ → ℤ`. -/
def valHom (p : ℕ) [Fact p.Prime] : ℚ_[p]ˣ →* Multiplicative ℤ where
  toFun a := Multiplicative.ofAdd (Padic.valuation (a : ℚ_[p]))
  map_one' := by simp
  map_mul' a b := by
    rw [Units.val_mul, Padic.valuation_mul a.ne_zero b.ne_zero, ofAdd_add]

/-- The unramified factor `χ_p(a) = ψ(p)^{v_p(a)}` (trivial at `p = 5`). -/
def facP (p : ℕ) [Fact p.Prime] : ℚ_[p]ˣ →* ℤˣ where
  toFun a := psiNat p ^ Padic.valuation (a : ℚ_[p])
  map_one' := by simp
  map_mul' a b := by
    rw [Units.val_mul, Padic.valuation_mul a.ne_zero b.ne_zero, zpow_add]

theorem norm_unitPart (a : ℚ_[5]ˣ) :
    ‖(a : ℚ_[5]) * (5 : ℚ_[5]) ^ (-Padic.valuation (a : ℚ_[5]))‖ = 1 := by
  rw [norm_mul, Padic.norm_eq_zpow_neg_valuation a.ne_zero]
  have h5 : ‖(5 : ℚ_[5])‖ = 5⁻¹ := by simpa using Padic.norm_p (p := 5)
  rw [norm_zpow, h5, inv_zpow', neg_neg, Nat.cast_ofNat,
    ← zpow_add₀ (by norm_num : (5 : ℝ) ≠ 0)]
  simp

/-- The unit part `a · 5^{-v_5(a)} ∈ ℤ_5ˣ` of `a ∈ ℚ_5ˣ`. -/
def unitPart : ℚ_[5]ˣ →* ℤ_[5]ˣ where
  toFun a := PadicInt.mkUnits (norm_unitPart a)
  map_one' := Units.ext (Subtype.ext (by simp))
  map_mul' a b := Units.ext (Subtype.ext (by
    show (a * b : ℚ_[5]) * (5 : ℚ_[5]) ^ (-Padic.valuation ((a * b : ℚ_[5]ˣ) : ℚ_[5])) =
      ((a : ℚ_[5]) * (5 : ℚ_[5]) ^ (-Padic.valuation (a : ℚ_[5]))) *
        ((b : ℚ_[5]) * (5 : ℚ_[5]) ^ (-Padic.valuation (b : ℚ_[5])))
    rw [Units.val_mul, Padic.valuation_mul a.ne_zero b.ne_zero, neg_add,
      zpow_add₀ (by norm_num)]
    ring))

/-- The ramified factor at `5`: `χ_5(a) = ψ(a · 5^{-v_5(a)} mod 5)`. -/
def chiFive : ℚ_[5]ˣ →* ℤˣ :=
  psiFive.comp ((Units.map (PadicInt.toZMod : ℤ_[5] →+* ZMod 5).toMonoidHom).comp unitPart)

/-- `ℚˣ → ℚ_pˣ`. -/
def castU (p : ℕ) [Fact p.Prime] : ℚˣ →* ℚ_[p]ˣ := Units.map (algebraMap ℚ ℚ_[p]).toMonoidHom

theorem valuation_castU (p : ℕ) [Fact p.Prime] (q : ℚˣ) :
    Padic.valuation ((castU p q : ℚ_[p]ˣ) : ℚ_[p]) = padicValRat p q := by
  rw [← Padic.valuation_ratCast]; rfl

theorem finite_padicValRat_ne (q : ℚˣ) :
    {p : Nat.Primes | padicValRat p q ≠ 0}.Finite := by
  have hn : (q : ℚ).num.natAbs * (q : ℚ).den ≠ 0 :=
    Nat.mul_ne_zero (Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 q.ne_zero)) (q : ℚ).den_ne_zero
  refine ((Set.finite_Iic ((q : ℚ).num.natAbs * (q : ℚ).den)).preimage
    (Nat.Primes.coe_nat_injective.injOn)).subset fun p hp => ?_
  simp only [Set.mem_preimage, Set.mem_Iic]
  refine Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ?_
  by_contra h
  apply hp
  have h1 : ¬ (p : ℕ) ∣ (q : ℚ).num.natAbs := fun h' => h (Dvd.dvd.mul_right h' _)
  have h2 : ¬ (p : ℕ) ∣ (q : ℚ).den := fun h' => h (Dvd.dvd.mul_left h' _)
  rw [padicValRat, padicValInt, padicValNat.eq_zero_of_not_dvd h1,
    padicValNat.eq_zero_of_not_dvd h2]
  rfl

theorem mulSupport_facP_castU (q : ℚˣ) :
    (Function.mulSupport fun p : Nat.Primes => facP p (castU p q)).Finite :=
  (finite_padicValRat_ne q).subset fun p hp => by
    simp only [Function.mem_mulSupport] at hp
    simp only [Set.mem_ofPred_eq]
    intro h
    apply hp
    change psiNat p ^ Padic.valuation ((castU p q : ℚ_[p]ˣ) : ℚ_[p]) = 1
    rw [valuation_castU, h, zpow_zero]

/-- `χ(q) = χ_5(q) ∏_p χ_p(q)` on `ℚˣ`. -/
def chiRat (q : ℚˣ) : ℤˣ := chiFive (castU 5 q) * ∏ᶠ p : Nat.Primes, facP p (castU p q)

theorem chiRat_mul (q r : ℚˣ) : chiRat (q * r) = chiRat q * chiRat r := by
  simp only [chiRat, map_mul]
  rw [finprod_mul_distrib (mulSupport_facP_castU q) (mulSupport_facP_castU r)]
  exact mul_mul_mul_comm _ _ _ _

theorem chiFive_eq (a : ℚ_[5]ˣ) (z : ℤ_[5])
    (hz : (z : ℚ_[5]) = (a : ℚ_[5]) * (5 : ℚ_[5]) ^ (-Padic.valuation (a : ℚ_[5]))) :
    chiFive a = if (PadicInt.toZMod z) ^ 2 = 1 then 1 else -1 := by
  have e : ((unitPart a : ℤ_[5]ˣ) : ℤ_[5]) = z := Subtype.ext hz.symm
  change (if ((PadicInt.toZMod ((unitPart a : ℤ_[5]ˣ) : ℤ_[5])) : ZMod 5) ^ 2 = 1 then 1 else -1)
    = _
  rw [e]

theorem facP_castU (p : ℕ) [Fact p.Prime] (q : ℚˣ) :
    facP p (castU p q) = psiNat p ^ padicValRat p q := by
  change psiNat p ^ Padic.valuation ((castU p q : ℚ_[p]ˣ) : ℚ_[p]) = _
  rw [valuation_castU]

theorem coe_castU (p : ℕ) [Fact p.Prime] (q : ℚˣ) : ((castU p q : ℚ_[p]ˣ) : ℚ_[p]) = (q : ℚ) :=
  eq_ratCast (algebraMap ℚ ℚ_[p]) _

theorem chiRat_neg_one : chiRat (-1) = 1 := by
  have hf : ∀ p : Nat.Primes, facP p (castU p (-1)) = 1 := fun p => by
    rw [facP_castU, Units.val_neg, Units.val_one, padicValRat.neg, padicValRat.one, zpow_zero]
  rw [chiRat, finprod_congr hf, finprod_one, mul_one,
    chiFive_eq _ (-1) (by rw [valuation_castU, coe_castU]; simp)]
  simp only [map_neg, map_one, even_two, Even.neg_pow, one_pow, if_true]

theorem chiRat_prime {l : ℕ} (hl : l.Prime) :
    chiRat (Units.mk0 (l : ℚ) (Nat.cast_ne_zero.2 hl.ne_zero)) = 1 := by
  have : Fact l.Prime := ⟨hl⟩
  have hv : ∀ p : Nat.Primes, padicValRat p (l : ℚ) = if (p : ℕ) = l then 1 else 0 := fun p => by
    rw [padicValRat.of_nat]
    split_ifs with h
    · subst h; simp
    · rw [padicValNat_primes h]; rfl
  have hprod : ∏ᶠ p : Nat.Primes, facP p (castU p (Units.mk0 (l : ℚ)
      (Nat.cast_ne_zero.2 hl.ne_zero))) = psiNat l := by
    rw [finprod_eq_single _ ⟨l, hl⟩ fun p hp => by
      rw [facP_castU, Units.val_mk0, hv p, if_neg (fun h => hp (Subtype.ext h)), zpow_zero]]
    rw [facP_castU, Units.val_mk0, hv ⟨l, hl⟩, if_pos rfl, zpow_one]
  rw [chiRat, hprod]
  by_cases h5 : l = 5
  · subst h5
    rw [chiFive_eq _ 1 (by
      rw [valuation_castU, coe_castU, Units.val_mk0, hv ⟨5, hl⟩, if_pos rfl]
      simp), psiNat_five]
    simp
  · have hz : ((l : ℕ) : ZMod 5) ≠ 0 := fun h => h5 ((Nat.prime_dvd_prime_iff_eq
      Nat.prime_five hl).1 ((ZMod.natCast_eq_zero_iff l 5).1 h)).symm
    rw [chiFive_eq _ (l : ℤ_[5]) (by
      rw [valuation_castU, coe_castU, Units.val_mk0, hv ⟨5, Nat.prime_five⟩,
        if_neg (Ne.symm h5)]
      simp), map_natCast, psiNat, if_neg hz]
    split_ifs <;> rfl

theorem chiRat_nat (n : ℕ) (hn : (n : ℚ) ≠ 0) : chiRat (Units.mk0 (n : ℚ) hn) = 1 := by
  induction n using Nat.recOnMul with
  | zero => exact absurd rfl hn
  | one => rw [show Units.mk0 ((1 : ℕ) : ℚ) hn = 1 from Units.ext (by simp)]; simp [chiRat]
  | prime p hp => exact chiRat_prime hp
  | mul a b ha hb =>
    have ha0 : (a : ℚ) ≠ 0 := fun h => hn (by push_cast; rw [h, zero_mul])
    have hb0 : (b : ℚ) ≠ 0 := fun h => hn (by push_cast; rw [h, mul_zero])
    rw [show Units.mk0 ((a * b : ℕ) : ℚ) hn = Units.mk0 (a : ℚ) ha0 * Units.mk0 (b : ℚ) hb0 from
      Units.ext (by simp), chiRat_mul, ha ha0, hb hb0, mul_one]

theorem chiRat_int (n : ℤ) (hn : (n : ℚ) ≠ 0) : chiRat (Units.mk0 (n : ℚ) hn) = 1 := by
  have hn' : ((n.natAbs : ℕ) : ℚ) ≠ 0 := by
    rw [Nat.cast_natAbs]; exact_mod_cast abs_ne_zero.2 (by exact_mod_cast hn)
  rcases Int.natAbs_eq n with h | h
  · rw [show Units.mk0 (n : ℚ) hn = Units.mk0 ((n.natAbs : ℕ) : ℚ) hn' from
      Units.ext (by
        rw [Units.val_mk0, Units.val_mk0]
        conv_lhs => rw [h]
        exact Int.cast_natCast _)]
    exact chiRat_nat _ hn'
  · rw [show Units.mk0 (n : ℚ) hn = -1 * Units.mk0 ((n.natAbs : ℕ) : ℚ) hn' from
      Units.ext (by
        rw [Units.val_mk0, Units.val_mul, Units.val_mk0, Units.val_neg, Units.val_one,
          neg_one_mul]
        exact_mod_cast h), chiRat_mul, chiRat_neg_one, chiRat_nat _ hn', mul_one]

/-- `χ` is trivial on `ℚˣ`. -/
theorem chiRat_eq_one (q : ℚˣ) : chiRat q = 1 := by
  have hd : ((q : ℚ).den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (q : ℚ).den_ne_zero
  have hn : ((q : ℚ).num : ℚ) ≠ 0 := Int.cast_ne_zero.2 (Rat.num_ne_zero.2 q.ne_zero)
  have e : q * Units.mk0 _ hd = Units.mk0 _ hn :=
    Units.ext (by simp only [Units.val_mul, Units.val_mk0]; exact Rat.mul_den_eq_num _)
  have := congrArg chiRat e
  rwa [chiRat_mul, chiRat_nat, chiRat_int, mul_one] at this

section Adelic

attribute [local instance] localUnitTopology localUnitMeasurableSpace

/-- `det_p : G'_A → ℚ_pˣ`, `g ↦ det θ_p(g_p)`. -/
def detP (p : Nat.Primes) : AdA →* ℚ_[p]ˣ where
  toFun g := Matrix.GeneralLinearGroup.det (thetaP p (g p))
  map_one' := by
    show Matrix.GeneralLinearGroup.det (thetaP p 1) = 1
    rw [map_one, map_one]
  map_mul' g h := by
    show Matrix.GeneralLinearGroup.det (thetaP p (g p * h p)) = _
    rw [map_mul, map_mul]

theorem valuation_det_of_mem (p : Nat.Primes) {k : GP p} (hk : k ∈ KP p) :
    Padic.valuation ((Matrix.GeneralLinearGroup.det (thetaP p k) : ℚ_[p]ˣ) : ℚ_[p]) = 0 := by
  rw [KP_eq, Subgroup.mem_comap] at hk
  obtain ⟨m, hm⟩ := hk
  have e : ((Matrix.GeneralLinearGroup.det (thetaP p k) : ℚ_[p]ˣ) : ℚ_[p]) =
      (((Matrix.GeneralLinearGroup.det m : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) := by
    rw [← hm, Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.val_det_apply]
    exact (RingHom.map_det (PadicInt.Coe.ringHom (p := p)) _).symm
  have hn : ‖((Matrix.GeneralLinearGroup.det (thetaP p k) : ℚ_[p]ˣ) : ℚ_[p])‖ = 1 := by
    rw [e]; exact PadicInt.isUnit_iff.1 (Units.isUnit _)
  have h := Padic.norm_eq_zpow_neg_valuation (Units.ne_zero _) (p := p)
    (x := ((Matrix.GeneralLinearGroup.det (thetaP p k) : ℚ_[p]ˣ) : ℚ_[p]))
  rw [hn, eq_comm, zpow_eq_one_iff_right₀ (Nat.cast_nonneg _)
    (by exact_mod_cast (p.2.one_lt).ne')] at h
  exact neg_eq_zero.1 h

theorem facP_detP_of_mem {p : Nat.Primes} {g : AdA} (hg : g p ∈ KP p) :
    facP p (detP p g) = 1 := by
  change psiNat p ^ Padic.valuation ((Matrix.GeneralLinearGroup.det (thetaP p (g p)) :
    ℚ_[p]ˣ) : ℚ_[p]) = 1
  rw [valuation_det_of_mem p hg, zpow_zero]

theorem mulSupport_facP_detP (g : AdA) :
    (Function.mulSupport fun p : Nat.Primes => facP p (detP p g)).Finite :=
  (Filter.eventually_cofinite.1 g.2).subset fun _ hp hk =>
    (Function.mem_mulSupport.1 hp) (facP_detP_of_mem hk)

/-- The place `5`. -/
def pFive : Nat.Primes := ⟨5, Nat.prime_five⟩

/-- `det_5 : G'_A → ℚ_5ˣ`. -/
def detFive : AdA →* ℚ_[5]ˣ := detP pFive

/-- `χ(det g) = χ_5(det g_5) ∏_p χ_p(det g_p)` on `G'_A = GL(2, A_f)`, with values `±1`. -/
def chiA : AdA →* ℤˣ where
  toFun g := chiFive (detFive g) * ∏ᶠ p : Nat.Primes, facP p (detP p g)
  map_one' := by simp
  map_mul' g h := by
    simp only [map_mul]
    rw [finprod_mul_distrib (mulSupport_facP_detP g) (mulSupport_facP_detP h)]
    exact mul_mul_mul_comm _ _ _ _

theorem detP_rational (p : Nat.Primes) (x : (Matrix (Fin 2) (Fin 2) ℚ)ˣ) {γ : AdA}
    (hγ : γ p = Units.map (Algebra.TensorProduct.includeRight :
      Matrix (Fin 2) (Fin 2) ℚ →ₐ[ℚ] ℚ_[p] ⊗[ℚ] Matrix (Fin 2) (Fin 2) ℚ).toMonoidHom x) :
    detP p γ = castU p (Matrix.GeneralLinearGroup.det x) := by
  refine Units.ext ?_
  change ((thetaP p (γ p) : Matrix (Fin 2) (Fin 2) ℚ_[p])).det =
    algebraMap ℚ ℚ_[p] (x : Matrix (Fin 2) (Fin 2) ℚ).det
  rw [hγ, RingHom.map_det]
  change ((matrixEquivTensor (Fin 2) ℚ ℚ_[p]).symm
    ((1 : ℚ_[p]) ⊗ₜ (x : Matrix (Fin 2) (Fin 2) ℚ))).det = _
  rw [matrixEquivTensor_apply_symm, one_smul]
  rfl

/-- `χ(det γ) = 1` for `γ ∈ G'_F`. -/
theorem chiA_rational (x : (Matrix (Fin 2) (Fin 2) ℚ)ˣ) {γ : AdA}
    (hγ : ∀ p : Nat.Primes, γ p = Units.map (Algebra.TensorProduct.includeRight :
      Matrix (Fin 2) (Fin 2) ℚ →ₐ[ℚ] ℚ_[p] ⊗[ℚ] Matrix (Fin 2) (Fin 2) ℚ).toMonoidHom x) :
    chiA γ = 1 := by
  have h5 : detFive γ = castU 5 (Matrix.GeneralLinearGroup.det x) :=
    detP_rational pFive x (hγ pFive)
  change chiFive (detFive γ) * ∏ᶠ p : Nat.Primes, facP p (detP p γ) = 1
  rw [h5, finprod_congr fun p : Nat.Primes => congrArg (facP p) (detP_rational p x (hγ p))]
  exact chiRat_eq_one _

theorem valuation_eq_zero_of_norm (p : ℕ) [Fact p.Prime] {x : ℚ_[p]} (hx : x ≠ 0)
    (h : ‖x‖ = 1) : Padic.valuation x = 0 := by
  have h' := Padic.norm_eq_zpow_neg_valuation hx
  rw [h, eq_comm, zpow_eq_one_iff_right₀ (Nat.cast_nonneg _)
    (by exact_mod_cast (Fact.out : p.Prime).one_lt.ne')] at h'
  exact neg_eq_zero.1 h'

theorem chiFive_of_norm_sub_one_lt {a : ℚ_[5]ˣ} (ha : ‖(a : ℚ_[5]) - 1‖ < 1) : chiFive a = 1 := by
  have hn : ‖(a : ℚ_[5])‖ = 1 := by
    have e : (a : ℚ_[5]) = ((a : ℚ_[5]) - 1) + 1 := by ring
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact ha.ne),
      norm_one, max_eq_right ha.le]
  have hv := valuation_eq_zero_of_norm 5 a.ne_zero hn
  let z : ℤ_[5] := ⟨a, hn.le⟩
  rw [chiFive_eq a z (by rw [hv, neg_zero, zpow_zero, mul_one])]
  have hm : z - 1 ∈ RingHom.ker (PadicInt.toZMod : ℤ_[5] →+* ZMod 5) := by
    rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
    show ‖((z - 1 : ℤ_[5]) : ℚ_[5])‖ < 1
    rw [PadicInt.coe_sub, PadicInt.coe_one]
    exact ha
  rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hm
  rw [hm, one_pow, if_pos rfl]

theorem chiA_of_forall_mem {g : AdA} (hg : ∀ p, g p ∈ KP p) (h5 : chiFive (detFive g) = 1) :
    chiA g = 1 := by
  change chiFive (detFive g) * ∏ᶠ p : Nat.Primes, facP p (detP p g) = 1
  rw [h5, finprod_congr fun p => facP_detP_of_mem (hg p), finprod_one, one_mul]

theorem iotaA_apply_mem (p q : Nat.Primes) {k : GP p} (hk : k ∈ KP p) : iotaA p k q ∈ KP q := by
  change (Pi.mulSingle p k : ∀ q, GP q) q ∈ KP q
  by_cases h : q = p
  · subst h; rw [Pi.mulSingle_eq_same]; exact hk
  · rw [Pi.mulSingle_eq_of_ne h]; exact one_mem _

theorem chiA_iotaA {p : Nat.Primes} (hp : p ≠ pFive) {k : GP p} (hk : k ∈ KP p) :
    chiA (iotaA p k) = 1 := by
  refine chiA_of_forall_mem (iotaA_apply_mem p · hk) ?_
  have e : detFive (iotaA p k) = 1 := by
    change Matrix.GeneralLinearGroup.det (thetaP pFive ((Pi.mulSingle p k : ∀ q, GP q) pFive)) = 1
    rw [Pi.mulSingle_eq_of_ne (Ne.symm hp), map_one, map_one]
  rw [e, map_one]

/-- The open subgroup `∏_{p ≠ 5} K'_p × {k ∈ K'_5 : det k ≡ 1 mod 5}` on which `χ ∘ det = 1`. -/
def UA : Set AdA := {g | (∀ p, g.1 p ∈ (KP p : Set (GP p))) ∧
  ‖((detFive g : ℚ_[5]ˣ) : ℚ_[5]) - 1‖ < 1}

theorem continuous_detP (p : Nat.Primes) :
    Continuous fun g : AdA => ((detP p g : ℚ_[p]ˣ) : ℚ_[p]) := by
  have h : (fun g : AdA => ((detP p g : ℚ_[p]ˣ) : ℚ_[p])) = fun g =>
      ((thetaHomeoP p (g p) : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]).det :=
    funext fun g => Matrix.GeneralLinearGroup.val_det_apply _
  rw [h]
  exact (Units.continuous_val.comp ((thetaHomeoP p).continuous.comp
    (RestrictedProduct.continuous_eval p))).matrix_det

theorem continuous_detFive : Continuous fun g : AdA => ((detFive g : ℚ_[5]ˣ) : ℚ_[5]) :=
  continuous_detP pFive

theorem isOpen_UA : IsOpen UA :=
  (RestrictedProduct.isOpen_forall_mem fun p => isOpen_K (KP p)).inter
    (isOpen_lt (continuous_detFive.sub continuous_const).norm continuous_const)

theorem one_mem_UA : (1 : AdA) ∈ UA :=
  ⟨fun p => one_mem (KP p), by
    rw [map_one, Units.val_one, sub_self, norm_zero]; exact one_pos⟩

theorem chiA_of_mem_UA {u : AdA} (hu : u ∈ UA) : chiA u = 1 :=
  chiA_of_forall_mem hu.1 (chiFive_of_norm_sub_one_lt hu.2)

/-- `φ = χ ∘ det : G'_A → ℂ`. -/
def chiDet (g : AdA) : ℂ := ((chiA g : ℤ) : ℂ)

theorem chiDet_mul (g h : AdA) : chiDet (g * h) = chiDet g * chiDet h := by
  simp only [chiDet, map_mul, Units.val_mul, Int.cast_mul]

theorem continuous_chiDet : Continuous chiDet := by
  refine continuous_iff_continuousAt.2 fun g => ?_
  have hU : {x | g⁻¹ * x ∈ UA} ∈ nhds g :=
    (isOpen_UA.preimage (continuous_const.mul continuous_id)).mem_nhds
      (by simpa using one_mem_UA)
  refine (continuousAt_const (y := chiDet g)).congr ?_
  filter_upwards [hU] with x hx
  rw [← mul_inv_cancel_left g x, chiDet_mul, chiDet, chiDet, chiA_of_mem_UA hx, Units.val_one,
    Int.cast_one, mul_one]

theorem chiDet_of_chiA {g : AdA} (h : chiA g = 1) : chiDet g = 1 := by
  rw [chiDet, h, Units.val_one, Int.cast_one]

theorem rinv_chiDet {p : Nat.Primes} (hp : p ≠ pFive) : RInv KP iotaA p chiDet := fun g k hk => by
  rw [chiDet_mul, chiDet_of_chiA (chiA_iotaA hp hk), mul_one]

/-- `χ ∘ det` in `Wsp`: continuous and right `K'_p`-invariant for `p ≠ 5`. -/
def chiW : Wsp KP iotaA :=
  ⟨chiDet, continuous_chiDet, (Set.finite_singleton pFive).subset fun p hp => by
    by_contra h; exact hp (rinv_chiDet h)⟩

theorem locOp_chiW (v : Nat.Primes) (f : HeckeG (KP v)) :
    ∃ c : ℂ, locOp continuous_iotaA iotaA_comm v f chiW = c • chiW :=
  ⟨∑ q ∈ f.1.support, f.1 q * ∫ y in (KP v : Set (GP v)),
      chiDet (iotaA v (rep (KP v) q * y)) ∂haarK (KP v),
    Subtype.ext (funext fun g => by
      rw [locOp_apply, TfunI_apply]
      show _ = (∑ q ∈ f.1.support, f.1 q * ∫ y in (KP v : Set (GP v)),
        chiDet (iotaA v (rep (KP v) q * y)) ∂haarK (KP v)) * chiDet g
      simp only [chiW, chiDet_mul, MeasureTheory.integral_const_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun q _ => by ring)⟩

theorem noncommProd_chiW (T : Finset Nat.Primes) (x : ∀ v, HeckeG (KP v)) (comm) :
    ∃ c : ℂ, T.noncommProd (fun v => locOp continuous_iotaA iotaA_comm v (x v)) comm chiW =
      c • chiW := by
  induction T using Finset.induction_on with
  | empty =>
    have e := Finset.noncommProd_empty (fun v => locOp continuous_iotaA iotaA_comm v (x v)) comm
    exact ⟨1, by rw [e, one_smul]; rfl⟩
  | insert a T ha ih =>
    have e := Finset.noncommProd_insert_of_notMem T a
      (fun v => locOp continuous_iotaA iotaA_comm v (x v)) comm ha
    obtain ⟨c, hc⟩ := ih (comm.mono fun _ => Finset.mem_insert_of_mem)
    obtain ⟨d, hd⟩ := locOp_chiW a (x a)
    refine ⟨c * d, ?_⟩
    rw [e, Module.End.mul_apply, hc, map_smul, hd, smul_smul]

theorem Aglob_chiW (a : GlobalHeckeAlgebra (fun v => HeckeG (KP v)) (epsG KP)) :
    ∃ c : ℂ, Aglob continuous_iotaA iotaA_comm a chiW = c • chiW := by
  refine globalHecke_induction'
    (fun a => ∃ c : ℂ, Aglob continuous_iotaA iotaA_comm a chiW = c • chiW) ⟨0, by simp⟩ ?_ ?_ a
  · rintro a b ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c + d, by rw [map_add, LinearMap.add_apply, hc, hd, add_smul]⟩
  · intro c x
    obtain ⟨d, hd⟩ := noncommProd_chiW (supp x ∪ bad (chiW : Wsp KP iotaA)) x.1
      (fun _ _ _ _ hab => locOp_comm continuous_iotaA iotaA_comm hab _ _)
    refine ⟨c * d, ?_⟩
    rw [map_smul, LinearMap.smul_apply, Aglob_tprod]
    change c • PT continuous_iotaA iotaA_comm (supp x ∪ bad (chiW : Wsp KP iotaA)) x.1 chiW = _
    unfold PT
    rw [hd, smul_smul]

/-- `H'` maps `χ ∘ det` into the line `ℂ · (χ ∘ det)`. -/
theorem actG_chiDet_mem (a : GlobalHeckeAlgebra (fun v => HeckeG (KP v)) (epsG KP)) :
    actG continuous_iotaA iotaA_comm a chiDet ∈ Submodule.span ℂ {chiDet} := by
  obtain ⟨c, hc⟩ := Aglob_chiW a
  rw [show chiDet = (chiW : Wsp KP iotaA).1 from rfl, actG_of_mem, hc]
  exact Submodule.smul_mem _ c (Submodule.subset_span rfl)

theorem facP_five (a : ℚ_[5]ˣ) : facP 5 a = 1 := by
  rw [facP, MonoidHom.coe_mk, OneHom.coe_mk, psiNat_five, one_zpow]

/-- `θ_5⁻¹ diag(2, 1) ∈ G'_5`. -/
def diagTwo : GP pFive :=
  (thetaHomeoP pFive).symm (Matrix.GeneralLinearGroup.mkOfDetNeZero (K := ℚ_[5])
    (Matrix.diagonal ![(2 : ℚ_[5]), 1]) (by simp [Matrix.det_diagonal, Fin.prod_univ_two]))

theorem detFive_iotaA_diagTwo : ((detFive (iotaA pFive diagTwo) : ℚ_[5]ˣ) : ℚ_[5]) = 2 := by
  change ((thetaHomeoP pFive ((Pi.mulSingle pFive diagTwo : ∀ q, GP q) pFive) :
    GL (Fin 2) ℚ_[(pFive : ℕ)]) : Matrix (Fin 2) (Fin 2) ℚ_[(pFive : ℕ)]).det = 2
  rw [Pi.mulSingle_eq_same, diagTwo]
  erw [Homeomorph.apply_symm_apply]
  simp only [Matrix.GeneralLinearGroup.mkOfDetNeZero]
  erw [Matrix.det_diagonal, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact mul_one _

/-- `χ ∘ det` is not constant: `φ(ι_5(θ_5⁻¹ diag(2, 1))) = ψ(2) = -1`. -/
theorem chiDet_iotaA_diagTwo : chiDet (iotaA pFive diagTwo) = -1 := by
  have hf : ∀ q : Nat.Primes, facP q (detP q (iotaA pFive diagTwo)) = 1 := fun q => by
    by_cases h : q = pFive
    · subst h
      exact facP_five _
    · refine facP_detP_of_mem ?_
      change (Pi.mulSingle pFive diagTwo : ∀ q, GP q) q ∈ KP q
      rw [Pi.mulSingle_eq_of_ne h]
      exact one_mem _
  have hv : Padic.valuation (((detFive (iotaA pFive diagTwo)) : ℚ_[5]ˣ) : ℚ_[5]) = 0 := by
    rw [detFive_iotaA_diagTwo, show (2 : ℚ_[5]) = ((2 : ℕ) : ℚ_[5]) by norm_num,
      Padic.valuation_natCast,
      padicValNat.eq_zero_of_not_dvd (by norm_num)]
    rfl
  have h5 : chiFive (detFive (iotaA pFive diagTwo)) = -1 := by
    rw [chiFive_eq _ 2 (by rw [hv, neg_zero, zpow_zero, mul_one, detFive_iotaA_diagTwo]; rfl),
      map_ofNat]
    rfl
  change (((chiFive (detFive (iotaA pFive diagTwo)) *
    ∏ᶠ q : Nat.Primes, facP q (detP q (iotaA pFive diagTwo)) : ℤˣ) : ℤ) : ℂ) = -1
  rw [h5, finprod_congr hf, finprod_one, mul_one]
  simp

/-- The automorphic form `φ(g) = χ(ν(g))` on `G'_F\G'_A = GL(2, ℚ)\GL(2, A_f)`
(`M' = M(2, ℚ)`, `ν = det` the reduced norm, all finite places, `ρ` the spherical Hecke action
`sphericalHeckeActionA`, the elementary idempotents read as idempotents), `χ` the quadratic idèle
class character of conductor `5` (`χ(a) = ψ(a_5 5^{-v_5(a_5)} mod 5) ∏_{p ≠ 5} ψ(p)^{v_p(a_p)}`,
`ψ` the Legendre symbol mod `5`; even, so trivial on `ℚˣ`). It is continuous (`1` on an open
subgroup), left `G'_F`-invariant, right `K'_p`-invariant for `p ≠ 5`, and each `ρ(ξf)φ` lies in
`ℂ · φ`; it is not constant (`chiDet_iotaA_diag`).
Jacquet–Langlands, *Automorphic Forms on GL(2)*, §14, p. 240 (`φ(g) = χ(ν(g))`). -/
theorem isAutomorphicForm_chiDet :
    IsAutomorphicForm splitA KstA abvA (fun _ f => IsIdempotentElem f)
      sphericalHeckeActionA chiDet where
  continuous := continuous_chiDet
  map_rational_mul x γ hγ g := by
    rw [chiDet_mul, chiDet_of_chiA (chiA_rational x hγ), one_mul]
  eventually_mul_mulSingle := (Filter.eventually_cofinite_ne pFive).mono fun _ hp k hk g =>
    rinv_chiDet hp g k hk
  finiteDimensional_hecke ξ _ := by
    refine Submodule.finiteDimensional_of_le (Submodule.span_le.2 ?_ :
      _ ≤ Submodule.span ℂ {chiDet})
    rintro _ ⟨f, rfl⟩
    exact actG_chiDet_mem (ξ * f)

end Adelic

end NT.Witnesses.NumberTheory.Automorphic.JacquetLanglands.Quaternion
