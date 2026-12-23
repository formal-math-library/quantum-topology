import Canon.NumberTheory.Automorphic.AutomorphicForm.GLTwo
import Canon.NumberTheory.Automorphic.AutomorphicForm.GLTwo.Sanity
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Matrix.Normed
import Mathlib.NumberTheory.NumberField.ProductFormula

noncomputable section

open MeasureTheory AutomorphicForm.GLTwo AutomorphicForm.GLTwo.Sanity

namespace NT.Witnesses.NumberTheory.Automorphic.AutomorphicForm.GLTwo

variable (p : ℕ) [Fact p.Prime]

instance instLocallyCompactMatrixQp : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℚ_[p]) :=
  inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℚ_[p]))

instance instCompactMatrixZp : CompactSpace (Matrix (Fin 2) (Fin 2) ℤ_[p]) :=
  inferInstanceAs (CompactSpace (Fin 2 → Fin 2 → ℤ_[p]))

/-- The Borel σ-algebra on `GL(2, ℚ_p)`. -/
instance instMeasurableSpaceGLQp : MeasurableSpace (GL (Fin 2) ℚ_[p]) := borel _

instance instBorelSpaceGLQp : BorelSpace (GL (Fin 2) ℚ_[p]) := ⟨rfl⟩

/-- A Haar measure on `GL(2, ℚ_p)`. -/
def haarGL : Measure (GL (Fin 2) ℚ_[p]) := Measure.haar

instance instIsHaarMeasureHaarGL : (haarGL p).IsHaarMeasure := by
  unfold haarGL; infer_instance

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

/-- `vol(K)`. -/
def volK : ℝ := (haarGL p).real (Kp p)

theorem volK_pos : 0 < volK p :=
  ENNReal.toReal_pos ((isOpen_Kp p).measure_ne_zero (haarGL p) ⟨1, (Kp p).one_mem⟩)
    (isCompact_Kp p).measure_lt_top.ne

theorem volK_ne_zero : (volK p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (volK_pos p).ne'

/-- The coset space `G/K`. -/
abbrev Qp : Type := GL (Fin 2) ℚ_[p] ⧸ Kp p

/-- A representative of a coset. -/
def rep (q : Qp p) : GL (Fin 2) ℚ_[p] := Quotient.out q

theorem mk_rep (q : Qp p) : (QuotientGroup.mk (rep p q) : Qp p) = q := Quotient.out_eq q

theorem smul_mk (h g : GL (Fin 2) ℚ_[p]) :
    (h • (QuotientGroup.mk g : Qp p)) = QuotientGroup.mk (h * g) := rfl

/-- The left `K`-invariant finitely supported functions on `G/K`: `C_c(K\G/K)`. -/
def heckeSub : Submodule ℂ (Qp p →₀ ℂ) where
  carrier := {f | ∀ k ∈ Kp p, ∀ q, f (k • q) = f q}
  add_mem' {f g} hf hg k hk q := by
    simp only [Finsupp.add_apply, hf k hk q, hg k hk q]
  zero_mem' _ _ _ := rfl
  smul_mem' c f hf k hk q := by simp only [Finsupp.smul_apply, hf k hk q]

/-- The spherical Hecke algebra `H(GL(2, ℚ_p), GL(2, ℤ_p))`. -/
abbrev HeckeGL : Type := heckeSub p

variable {p}

theorem sum_smul_eq {M : Type*} [AddCommMonoid M] {f : Qp p →₀ ℂ} (hf : f ∈ heckeSub p)
    {k : GL (Fin 2) ℚ_[p]} (hk : k ∈ Kp p) (F : Qp p → ℂ → M) :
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

theorem apply_inv_smul_of_mk {f : Qp p →₀ ℂ} (hf : f ∈ heckeSub p) {h : GL (Fin 2) ℚ_[p]}
    {q : Qp p} (hq : (QuotientGroup.mk h : Qp p) = q) (r : Qp p) :
    f (h⁻¹ • r) = f ((rep p q)⁻¹ • r) := by
  have hk : h⁻¹ * rep p q ∈ Kp p := QuotientGroup.eq.1 (hq.trans (mk_rep p q).symm)
  rw [show rep p q = h * (h⁻¹ * rep p q) by group, mul_inv_rev, mul_smul, hf _ (inv_mem hk)]

theorem mapDomain_smul_apply (h : GL (Fin 2) ℚ_[p]) (f : Qp p →₀ ℂ) (r : Qp p) :
    Finsupp.mapDomain (h • ·) f r = f (h⁻¹ • r) := by
  conv_lhs => rw [← smul_inv_smul h r]
  exact Finsupp.mapDomain_apply (MulAction.injective h) f _

variable (p) in
/-- `(f * f')(r) = vol(K) ∑_q f(q) f'(q̄⁻¹ r)`. -/
def convFun (f f' : Qp p →₀ ℂ) : Qp p →₀ ℂ :=
  f.sum fun q c => ((volK p : ℂ) * c) • Finsupp.mapDomain (rep p q • ·) f'

theorem convFun_apply (f f' : Qp p →₀ ℂ) (r : Qp p) :
    convFun p f f' r = f.sum fun q c => (volK p : ℂ) * c * f' ((rep p q)⁻¹ • r) := by
  simp only [convFun, Finsupp.sum_apply, Finsupp.smul_apply, mapDomain_smul_apply, smul_eq_mul]

theorem convFun_mem {f f' : Qp p →₀ ℂ} (hf : f ∈ heckeSub p) (hf' : f' ∈ heckeSub p) :
    convFun p f f' ∈ heckeSub p := by
  intro k hk r
  have key := sum_smul_eq hf (inv_mem hk)
    (fun q c => (volK p : ℂ) * c * f' ((rep p q)⁻¹ • r))
  rw [convFun_apply, convFun_apply, ← key]
  refine Finsupp.sum_congr fun q _ => ?_
  have hq : (QuotientGroup.mk (k⁻¹ * rep p q) : Qp p) = k⁻¹ • q := by
    rw [← smul_mk, mk_rep]
  rw [← apply_inv_smul_of_mk hf' hq, mul_inv_rev, inv_inv, mul_smul]

variable (p) in
/-- `∫_K φ(h y) dy`. -/
def avgK (φ : GL (Fin 2) ℚ_[p] → ℂ) (h : GL (Fin 2) ℚ_[p]) : ℂ :=
  ∫ y in (Kp p : Set (GL (Fin 2) ℚ_[p])), φ (h * y) ∂haarGL p

theorem avgK_mul_right (φ : GL (Fin 2) ℚ_[p] → ℂ) (h : GL (Fin 2) ℚ_[p]) {k : GL (Fin 2) ℚ_[p]}
    (hk : k ∈ Kp p) : avgK p φ (h * k) = avgK p φ h := by
  have hK := (isOpen_Kp p).measurableSet
  unfold avgK
  rw [← integral_indicator hK, ← integral_indicator hK]
  refine Eq.trans ?_ (integral_mul_left_eq_self _ k)
  congr 1
  funext y
  classical
  simp only [Set.indicator_apply, SetLike.mem_coe, Subgroup.mul_mem_cancel_left _ hk, mul_assoc]

theorem avgK_of_mul_right {ψ : GL (Fin 2) ℚ_[p] → ℂ}
    (hψ : ∀ g, ∀ k ∈ Kp p, ψ (g * k) = ψ g) (h : GL (Fin 2) ℚ_[p]) :
    avgK p ψ h = (volK p : ℂ) * ψ h := by
  unfold avgK
  rw [setIntegral_congr_fun (isOpen_Kp p).measurableSet (fun y hy => hψ h y hy), setIntegral_const,
    Complex.real_smul]
  rfl

theorem avgK_rep_smul (φ : GL (Fin 2) ℚ_[p] → ℂ) (g h : GL (Fin 2) ℚ_[p]) (s : Qp p) :
    avgK p φ (g * rep p (h • s)) = avgK p φ (g * h * rep p s) := by
  have hk : (h * rep p s)⁻¹ * rep p (h • s) ∈ Kp p :=
    QuotientGroup.eq.1 (by rw [← smul_mk, mk_rep, mk_rep])
  rw [← avgK_mul_right φ (g * h * rep p s) hk]
  congr 1
  group

theorem continuous_of_mul_right {ψ : GL (Fin 2) ℚ_[p] → ℂ}
    (hψ : ∀ g, ∀ k ∈ Kp p, ψ (g * k) = ψ g) : Continuous ψ := by
  refine continuous_iff_continuousAt.2 fun g => ?_
  have hU : {x | g⁻¹ * x ∈ Kp p} ∈ nhds g :=
    ((isOpen_Kp p).preimage (continuous_const.mul continuous_id)).mem_nhds
      (by simp [(Kp p).one_mem])
  refine (continuousAt_const (y := ψ g)).congr ?_
  filter_upwards [hU] with x hx
  rw [← hψ g _ hx, mul_inv_cancel_left]

variable (p) in
/-- `ρ(f)φ(g) = ∑_q f(q) ∫_K φ(g q̄ y) dy`. -/
def Tfun (f : Qp p →₀ ℂ) (φ : GL (Fin 2) ℚ_[p] → ℂ) (g : GL (Fin 2) ℚ_[p]) : ℂ :=
  f.sum fun q c => c * avgK p φ (g * rep p q)

theorem Tfun_mul_right {f : Qp p →₀ ℂ} (hf : f ∈ heckeSub p) (φ : GL (Fin 2) ℚ_[p] → ℂ)
    (g : GL (Fin 2) ℚ_[p]) {k : GL (Fin 2) ℚ_[p]} (hk : k ∈ Kp p) :
    Tfun p f φ (g * k) = Tfun p f φ g := by
  unfold Tfun
  have key := sum_smul_eq hf hk (fun q c => c * avgK p φ (g * rep p q))
  rw [← key]
  refine Finsupp.sum_congr fun q _ => ?_
  rw [avgK_rep_smul, mul_assoc]

theorem continuous_Tfun {f : Qp p →₀ ℂ} (hf : f ∈ heckeSub p) (φ : GL (Fin 2) ℚ_[p] → ℂ) :
    Continuous (Tfun p f φ) :=
  continuous_of_mul_right fun g _ hk => Tfun_mul_right hf φ g hk

theorem Tfun_conv (f f' : Qp p →₀ ℂ) (φ : GL (Fin 2) ℚ_[p] → ℂ) (g : GL (Fin 2) ℚ_[p]) :
    Tfun p (convFun p f f') φ g =
      f.sum fun q c => c * ((volK p : ℂ) * Tfun p f' φ (g * rep p q)) := by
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

theorem Tfun_conv_eq (f : Qp p →₀ ℂ) {f' : Qp p →₀ ℂ} (hf' : f' ∈ heckeSub p)
    (φ : GL (Fin 2) ℚ_[p] → ℂ) (g : GL (Fin 2) ℚ_[p]) :
    Tfun p (convFun p f f') φ g = Tfun p f (Tfun p f' φ) g := by
  rw [Tfun_conv]
  show _ = f.sum fun q c => c * avgK p (Tfun p f' φ) (g * rep p q)
  refine Finsupp.sum_congr fun q _ => ?_
  rw [avgK_of_mul_right (fun g' k hk => Tfun_mul_right hf' φ g' hk)]

variable (p) in
open Classical in
/-- The indicator of the coset `r`. -/
def cosetInd (r : Qp p) (x : GL (Fin 2) ℚ_[p]) : ℂ :=
  if (QuotientGroup.mk x : Qp p) = r then 1 else 0

theorem cosetInd_mul_right (r : Qp p) (h : GL (Fin 2) ℚ_[p]) {k : GL (Fin 2) ℚ_[p]}
    (hk : k ∈ Kp p) : cosetInd p r (h * k) = cosetInd p r h := by
  unfold cosetInd
  rw [show (QuotientGroup.mk (h * k) : Qp p) = QuotientGroup.mk h from
    QuotientGroup.eq.2 (by simpa using hk)]

theorem Tfun_cosetInd (f : Qp p →₀ ℂ) (r : Qp p) :
    Tfun p f (cosetInd p r) 1 = (volK p : ℂ) * f r := by
  classical
  unfold Tfun
  simp only [one_mul, avgK_of_mul_right (fun g k hk => cosetInd_mul_right r g hk)]
  simp only [cosetInd, mk_rep]
  rw [Finsupp.sum, Finset.sum_eq_single r (fun q _ hq => by simp [hq])
    (fun hr => by simp [Finsupp.notMem_support_iff.1 hr])]
  simp [mul_comm]

variable (p) in
/-- The continuous functions on `GL(2, ℚ_p)`. -/
def contSub : Submodule ℂ (GL (Fin 2) ℚ_[p] → ℂ) where
  carrier := {φ | Continuous φ}
  add_mem' hφ hψ := hφ.add hψ
  zero_mem' := continuous_const
  smul_mem' c _ hφ := hφ.const_smul c

theorem integrableOn_K {φ : GL (Fin 2) ℚ_[p] → ℂ} (hφ : Continuous φ) (h : GL (Fin 2) ℚ_[p]) :
    IntegrableOn (fun y => φ (h * y)) (Kp p : Set (GL (Fin 2) ℚ_[p])) (haarGL p) :=
  (hφ.comp (continuous_const.mul continuous_id)).continuousOn.integrableOn_compact (isCompact_Kp p)

variable (p) in
/-- `ρ(f)` on continuous functions. -/
def Top (f : HeckeGL p) : contSub p →ₗ[ℂ] (GL (Fin 2) ℚ_[p] → ℂ) where
  toFun φ := Tfun p f.1 φ.1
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

variable (p) in
/-- `f ↦ ρ(f)` on continuous functions, linearly. -/
def Tlin : HeckeGL p →ₗ[ℂ] (contSub p →ₗ[ℂ] (GL (Fin 2) ℚ_[p] → ℂ)) where
  toFun := Top p
  map_add' f f' := LinearMap.ext fun φ => funext fun g => by
    change Tfun p (f.1 + f'.1) φ.1 g = Tfun p f.1 φ.1 g + Tfun p f'.1 φ.1 g
    exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
  map_smul' c f := LinearMap.ext fun φ => funext fun g => by
    change Tfun p (c • f.1) φ.1 g = c * Tfun p f.1 φ.1 g
    unfold Tfun
    rw [Finsupp.sum_smul_index' (fun _ => zero_mul _), Finsupp.mul_sum]
    refine Finsupp.sum_congr fun q _ => ?_
    rw [smul_eq_mul, mul_assoc]

variable (p) in
/-- `ρ(f)` as an endomorphism of the continuous functions. -/
def TendL : HeckeGL p →ₗ[ℂ] Module.End ℂ (contSub p) where
  toFun f := (Tlin p f).codRestrict (contSub p) fun φ => continuous_Tfun f.2 φ.1
  map_add' f f' := LinearMap.ext fun φ => Subtype.ext (by
    simp only [LinearMap.codRestrict_apply, map_add, LinearMap.add_apply, Submodule.coe_add]; rfl)
  map_smul' c f := LinearMap.ext fun φ => Subtype.ext (by
    simp only [LinearMap.codRestrict_apply, map_smul, LinearMap.smul_apply, Submodule.coe_smul,
      RingHom.id_apply]; rfl)

instance : Mul (HeckeGL p) := ⟨fun f f' => ⟨convFun p f.1 f'.1, convFun_mem f.2 f'.2⟩⟩

theorem mul_val (f f' : HeckeGL p) : (f * f').1 = convFun p f.1 f'.1 := rfl

theorem TendL_mul (f f' : HeckeGL p) : TendL p (f * f') = TendL p f * TendL p f' :=
  LinearMap.ext fun φ => Subtype.ext (funext fun g => Tfun_conv_eq f.1 f'.2 φ.1 g)

theorem TendL_injective : Function.Injective (TendL p) := fun f f' h => by
  have hr : ∀ r, (volK p : ℂ) * f.1 r = volK p * f'.1 r := fun r => by
    rw [← Tfun_cosetInd, ← Tfun_cosetInd]
    exact congrFun (congrArg Subtype.val (LinearMap.congr_fun h
      ⟨cosetInd p r, continuous_of_mul_right fun g _ hk => cosetInd_mul_right r g hk⟩)) 1
  exact Subtype.ext (Finsupp.ext fun r => mul_left_cancel₀ (volK_ne_zero p) (hr r))

instance : NonUnitalSemiring (HeckeGL p) where
  toAddCommMonoid := inferInstance
  mul := (· * ·)
  left_distrib f g h := TendL_injective (by
    change TendL p (f * (g + h)) = TendL p (f * g + f * h)
    rw [TendL_mul, map_add, map_add, TendL_mul, TendL_mul, mul_add])
  right_distrib f g h := TendL_injective (by
    change TendL p ((f + g) * h) = TendL p (f * h + g * h)
    rw [TendL_mul, map_add, map_add, TendL_mul, TendL_mul, add_mul])
  zero_mul f := TendL_injective (by
    change TendL p (0 * f) = TendL p 0
    rw [TendL_mul, map_zero, zero_mul])
  mul_zero f := TendL_injective (by
    change TendL p (f * 0) = TendL p 0
    rw [TendL_mul, map_zero, mul_zero])
  mul_assoc f g h := TendL_injective (by
    change TendL p (f * g * h) = TendL p (f * (g * h))
    rw [TendL_mul, TendL_mul, TendL_mul, TendL_mul, mul_assoc])

instance : IsScalarTower ℂ (HeckeGL p) (HeckeGL p) := ⟨fun c f f' => by
  rw [smul_eq_mul, smul_eq_mul]
  apply TendL_injective
  rw [TendL_mul, map_smul, map_smul, TendL_mul, smul_mul_assoc]⟩

instance : SMulCommClass ℂ (HeckeGL p) (HeckeGL p) := ⟨fun c f f' => by
  rw [smul_eq_mul, smul_eq_mul]
  apply TendL_injective
  rw [map_smul, TendL_mul, TendL_mul, map_smul, mul_smul_comm]⟩

theorem smul_eq_mk_one {k : GL (Fin 2) ℚ_[p]} (hk : k ∈ Kp p) (q : Qp p) :
    k • q = QuotientGroup.mk 1 ↔ q = QuotientGroup.mk 1 := by
  have h : k • (QuotientGroup.mk 1 : Qp p) = QuotientGroup.mk 1 := by
    rw [smul_mk, mul_one]
    exact QuotientGroup.eq.2 (by simpa using hk)
  constructor
  · intro hq
    rw [← h] at hq
    exact MulAction.injective k hq
  · rintro rfl
    exact h

variable (p) in
/-- `ε = vol(K)⁻¹ 1_K`. -/
def epsK : HeckeGL p :=
  ⟨((volK p : ℂ))⁻¹ • Finsupp.single (QuotientGroup.mk 1) 1, fun k hk q => by
    classical
    simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    congr 1
    exact if_congr (eq_comm.trans ((smul_eq_mk_one hk q).trans eq_comm)) rfl rfl⟩

variable (p) in
/-- `ε` at the one place. -/
def epsU : Unit → HeckeGL p := fun _ => epsK p

instance : Fact (∀ᶠ v in Filter.cofinite, IsIdempotentElem (epsU p v)) :=
  ⟨by rw [Filter.cofinite_eq_bot]; exact Filter.eventually_bot⟩

variable (p) in
/-- `H = ⊗_ε H_v` (one place) `→ H_v`. -/
def evalU : GlobalHeckeAlgebra (fun _ : Unit => HeckeGL p) (epsU p) →ₗ[ℂ] HeckeGL p :=
  RestrictedTensorProduct.lift (R := ℂ) (M := HeckeGL p)
    { toFun := fun x => x.1 ()
      map_relation' := fun x y z μ a b _ hμ => by cases μ; exact hμ }

theorem evalU_tprod (x : RestrictedTensorProduct.Tuple (epsU p)) :
    evalU p (RestrictedTensorProduct.tprod ℂ (epsU p) x) = x.1 () :=
  RestrictedTensorProduct.lift_tprod _ _

theorem evalU_tprod_mul (x y : RestrictedTensorProduct.Tuple (epsU p)) :
    evalU p (RestrictedTensorProduct.tprod ℂ (epsU p) x *
        RestrictedTensorProduct.tprod ℂ (epsU p) y) =
      evalU p (RestrictedTensorProduct.tprod ℂ (epsU p) x) *
        evalU p (RestrictedTensorProduct.tprod ℂ (epsU p) y) := by
  simp only [RestrictedTensorProduct.mul_def, RestrictedTensorProduct.lmul,
    RestrictedTensorProduct.map₂, RestrictedTensorProduct.map₂Aux,
    RestrictedTensorProduct.lift_tprod, RestrictedMultilinearMap.coe_mk, LinearMap.mul_apply',
    evalU_tprod]

theorem globalHecke_induction
    (P : GlobalHeckeAlgebra (fun _ : Unit => HeckeGL p) (epsU p) → Prop) (h0 : P 0)
    (hadd : ∀ a b, P a → P b → P (a + b))
    (hs : ∀ (c : ℂ) x, P (c • RestrictedTensorProduct.tprod ℂ (epsU p) x)) : ∀ a, P a := by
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

theorem evalU_mul (a b : GlobalHeckeAlgebra (fun _ : Unit => HeckeGL p) (epsU p)) :
    evalU p (a * b) = evalU p a * evalU p b := by
  revert b
  refine globalHecke_induction (fun a => ∀ b, evalU p (a * b) = evalU p a * evalU p b)
    ?_ ?_ ?_ a
  · intro b; rw [zero_mul, map_zero, zero_mul]
  · intro a a' ha ha' b; rw [add_mul, map_add, map_add, ha, ha', add_mul]
  · intro c x b
    refine globalHecke_induction
      (fun b => evalU p (c • RestrictedTensorProduct.tprod ℂ (epsU p) x * b) =
        evalU p (c • RestrictedTensorProduct.tprod ℂ (epsU p) x) * evalU p b) ?_ ?_ ?_ b
    · rw [mul_zero, map_zero, mul_zero]
    · intro b b' hb hb'; rw [mul_add, map_add, map_add, hb, hb', mul_add]
    · intro d y
      rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, evalU_tprod_mul, map_smul, map_smul,
        smul_mul_assoc, mul_smul_comm]

variable (p) in
/-- The density `f ↦ (h ↦ f(hK))` of `f ∈ H_v` against `μ`. -/
def densityL : HeckeGL p →ₗ[ℂ] GL (Fin 2) ℚ_[p] → ℂ where
  toFun f x := f.1 (QuotientGroup.mk x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- On continuous `φ`, `∫ φ(gh) f(h) dμ(h)` is the finite sum `Tfun`. -/
theorem localHeckeAction_eq (f : HeckeGL p) {φ : GL (Fin 2) ℚ_[p] → ℂ} (hφ : Continuous φ)
    (g : GL (Fin 2) ℚ_[p]) :
    localHeckeAction (MonoidHom.id _) (haarGL p) (densityL p f) φ g = Tfun p f.1 φ g := by
  classical
  have hK := (isOpen_Kp p).measurableSet
  have hpt : ∀ h, φ (g * (MonoidHom.id _) h) * densityL p f h = ∑ q ∈ f.1.support,
      (Kp p : Set (GL (Fin 2) ℚ_[p])).indicator (fun y => f.1 q * φ (g * rep p q * y))
        ((rep p q)⁻¹ * h) := by
    intro h
    rw [Finset.sum_eq_single (QuotientGroup.mk h : Qp p)]
    · have hmem : (rep p (QuotientGroup.mk h))⁻¹ * h ∈ Kp p :=
        QuotientGroup.eq.1 (mk_rep p _)
      rw [Set.indicator_of_mem (show (rep p (QuotientGroup.mk h))⁻¹ * h ∈
        (Kp p : Set (GL (Fin 2) ℚ_[p])) from hmem)]
      simp only [MonoidHom.id_apply, densityL, mul_assoc, mul_inv_cancel_left]
      exact mul_comm _ _
    · intro q _ hq
      rw [Set.indicator_apply, if_neg]
      intro hmem
      exact hq ((mk_rep p q).symm.trans (QuotientGroup.eq.2 hmem))
    · intro hn
      simp [Finsupp.notMem_support_iff.1 hn]
  unfold localHeckeAction
  rw [funext hpt, integral_finsetSum _ fun q _ => ?_]
  · unfold Tfun
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [integral_mul_left_eq_self
      (fun y => (Kp p : Set (GL (Fin 2) ℚ_[p])).indicator
        (fun y => f.1 q * φ (g * rep p q * y)) y) (rep p q)⁻¹,
      integral_indicator hK, integral_const_mul]
    rfl
  · exact ((integrable_indicator_iff hK).2 ((continuous_const.mul
      (hφ.comp (continuous_const.mul continuous_id))).continuousOn.integrableOn_compact
        (isCompact_Kp p))).comp_mul_left (rep p q)⁻¹

variable (p) in
/-- A linear projection of all functions onto the continuous ones. -/
def projCont : (GL (Fin 2) ℚ_[p] → ℂ) →ₗ[ℂ] contSub p :=
  (LinearMap.exists_leftInverse_of_injective (contSub p).subtype
    (Submodule.ker_subtype _)).choose

theorem projCont_of (φ : contSub p) : projCont p φ.1 = φ :=
  LinearMap.congr_fun (LinearMap.exists_leftInverse_of_injective (contSub p).subtype
    (Submodule.ker_subtype _)).choose_spec φ

variable (p) in
/-- `ρ(f)` extended linearly from the continuous functions to all functions. -/
def ExtT : HeckeGL p →ₗ[ℂ] Module.End ℂ (GL (Fin 2) ℚ_[p] → ℂ) where
  toFun f := (Tlin p f).comp (projCont p)
  map_add' f f' := by rw [map_add, LinearMap.add_comp]
  map_smul' c f := by rw [map_smul, LinearMap.smul_comp]; rfl

theorem ExtT_of_cont (f : HeckeGL p) {φ : GL (Fin 2) ℚ_[p] → ℂ} (hφ : Continuous φ) :
    ExtT p f φ = Tfun p f.1 φ := by
  change Tlin p f (projCont p ((⟨φ, hφ⟩ : contSub p) : GL (Fin 2) ℚ_[p] → ℂ)) = _
  rw [projCont_of]
  rfl

variable (p) in
/-- The spherical Hecke action at one `p`-adic place: `G_v = GL(2, ℚ_p)` with Haar measure,
`K = GL(2, ℤ_p)`, `H_v = C_c(K\G_v/K)` under convolution, `ε_v = vol(K)⁻¹ 1_K`, and
`ρ(f)φ(g) = ∫ φ(gh) f(h) dμ(h)` on continuous `φ`. -/
def sphericalHeckeAction : HeckeAction ℚ_[p] (fun _ : Unit => HeckeGL p) (epsU p) (Kp p)
    (fun _ => GL (Fin 2) ℚ_[p]) where
  ι _ := MonoidHom.id _
  ι_comm v w h := (h (Subsingleton.elim v w)).elim
  closure_iSup_map := by
    rw [iSup_const, Subgroup.comap_id, Subgroup.map_id]
    exact (isCompact_Kp p).isClosed.closure_eq
  eventually_mem_nhds _ _ := by rw [Filter.cofinite_eq_bot]; exact Filter.eventually_bot
  μ _ := haarGL p
  integral_mul_left _ k _ f := integral_mul_left_eq_self f k
  measure_ne_zero _ := by
    rw [Subgroup.comap_id]
    exact (isOpen_Kp p).measure_ne_zero (haarGL p) ⟨1, (Kp p).one_mem⟩
  measure_ne_top _ := by
    rw [Subgroup.comap_id]
    exact (isCompact_Kp p).measure_lt_top.ne
  density _ := densityL p
  density_ε _ := by
    rw [Subgroup.comap_id]
    funext x
    classical
    change ((volK p : ℂ)⁻¹ • Finsupp.single (QuotientGroup.mk 1 : Qp p) (1 : ℂ))
      (QuotientGroup.mk x) = _
    rw [Finsupp.smul_apply, Finsupp.single_apply, Set.indicator_apply]
    have hx1 : ((QuotientGroup.mk 1 : Qp p) = QuotientGroup.mk x) ↔
        x ∈ (Kp p : Set (GL (Fin 2) ℚ_[p])) := by
      rw [QuotientGroup.eq, inv_one, one_mul]; rfl
    by_cases hx : x ∈ (Kp p : Set (GL (Fin 2) ℚ_[p]))
    · rw [if_pos (hx1.2 hx), if_pos hx, smul_eq_mul, mul_one]; rfl
    · rw [if_neg (fun h => hx (hx1.1 h)), if_neg hx, smul_zero]
  density_mem_translationFinite _ f := by
    change FiniteDimensional ℂ (Submodule.span ℂ _)
    refine Submodule.finiteDimensional_of_le (Submodule.span_le.2 ?_ :
      _ ≤ Submodule.span ℂ {densityL p f})
    rintro _ ⟨t, ht, rfl⟩
    refine Submodule.subset_span (Set.mem_singleton_iff.2 (funext fun h => ?_))
    rcases ht with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · show f.1 (QuotientGroup.mk (k * h)) = f.1 (QuotientGroup.mk h)
      exact f.2 k hk (QuotientGroup.mk h)
    · show f.1 (QuotientGroup.mk (h * k)) = f.1 (QuotientGroup.mk h)
      exact congrArg f.1 (QuotientGroup.eq.2 (by simpa using hk) :
        (QuotientGroup.mk (h * k) : Qp p) = QuotientGroup.mk h)
  act := (ExtT p).comp (evalU p)
  act_tprod x S hS φ hφ hfix := by
    change ExtT p (evalU p (RestrictedTensorProduct.tprod ℂ (epsU p) x)) φ = _
    rw [evalU_tprod, ExtT_of_cont _ hφ]
    by_cases h : () ∈ S
    · rw [show S = {()} from Finset.eq_singleton_iff_unique_mem.2 ⟨h, fun _ _ => rfl⟩]
      simp only [Finset.toList_singleton, List.map_cons, List.map_nil, List.foldr_cons,
        List.foldr_nil, Function.comp_apply, id]
      funext g
      exact (localHeckeAction_eq _ hφ g).symm
    · have h1 := hfix () h
      rw [show S = ∅ from Finset.eq_empty_of_forall_notMem fun v => by cases v; exact h]
      simp only [Finset.toList_empty, List.map_nil, List.foldr_nil, id]
      rw [hS () h]
      funext g
      rw [← localHeckeAction_eq _ hφ g]
      exact congrFun h1 g
  act_mul f f' φ hφ := by
    change ExtT p (evalU p (f * f')) φ = ExtT p (evalU p f) (ExtT p (evalU p f') φ)
    rw [evalU_mul, ExtT_of_cont _ hφ, ExtT_of_cont _ hφ,
      ExtT_of_cont _ (continuous_Tfun (evalU p f').2 φ)]
    funext g
    exact Tfun_conv_eq _ (evalU p f').2 φ g
  actAt := prodActAt fun _ => ExtT p
  actAt_tprod S x φ hφ := by
    rw [prodActAt_tprod]
    by_cases h : () ∈ S
    · rw [show S = {()} from Finset.eq_singleton_iff_unique_mem.2 ⟨h, fun _ _ => rfl⟩]
      simp only [Finset.toList_singleton, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, List.foldr_cons, List.foldr_nil, Function.comp_apply, id]
      rw [ExtT_of_cont _ hφ]
      funext g
      exact (localHeckeAction_eq _ hφ g).symm
    · rw [show S = ∅ from Finset.eq_empty_of_forall_notMem fun v => by cases v; exact h]
      simp

/-- The spherical Hecke action of `H(GL(2, ℚ₂), GL(2, ℤ₂))` on functions on `GL(2, ℚ₂)`. -/
def sphericalHeckeActionTwo : HeckeAction ℚ_[2] (fun _ : Unit => HeckeGL 2) (epsU 2) (Kp 2)
    (fun _ => GL (Fin 2) ℚ_[2]) :=
  sphericalHeckeAction 2

section Transport

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  (ι : GL (Fin 2) ℚ_[p] →* GL (Fin 2) A)

/-- `h ↦ φ(g ι(h))`. -/
def pullAt (φ : GL (Fin 2) A → ℂ) (g : GL (Fin 2) A) : GL (Fin 2) ℚ_[p] → ℂ :=
  fun h => φ (g * ι h)

/-- `ρ(f)φ(g) = ∑_q f(q) ∫_K φ(g ι(q̄ y)) dy`. -/
def TfunI (f : Qp p →₀ ℂ) (φ : GL (Fin 2) A → ℂ) (g : GL (Fin 2) A) : ℂ :=
  Tfun p f (pullAt ι φ g) 1

theorem pullAt_TfunI (f : Qp p →₀ ℂ) (φ : GL (Fin 2) A → ℂ) (g : GL (Fin 2) A) :
    pullAt ι (TfunI ι f φ) g = Tfun p f (pullAt ι φ g) := by
  funext h
  simp only [pullAt, TfunI, Tfun, avgK, one_mul, map_mul, mul_assoc]

theorem TfunI_mul_right {f : Qp p →₀ ℂ} (hf : f ∈ heckeSub p) (φ : GL (Fin 2) A → ℂ)
    (g : GL (Fin 2) A) {k : GL (Fin 2) ℚ_[p]} (hk : k ∈ Kp p) :
    TfunI ι f φ (g * ι k) = TfunI ι f φ g := by
  have h := congrFun (pullAt_TfunI ι f φ g) k
  simp only [pullAt] at h
  rw [h, ← one_mul k, Tfun_mul_right hf _ 1 hk]
  rfl

theorem TfunI_conv_eq (f : Qp p →₀ ℂ) {f' : Qp p →₀ ℂ} (hf' : f' ∈ heckeSub p)
    (φ : GL (Fin 2) A → ℂ) (g : GL (Fin 2) A) :
    TfunI ι (convFun p f f') φ g = TfunI ι f (TfunI ι f' φ) g := by
  show _ = Tfun p f (pullAt ι (TfunI ι f' φ) g) 1
  rw [pullAt_TfunI]
  exact Tfun_conv_eq f hf' _ 1

/-- The functions `φ` with `y ↦ φ(g ι(y))` integrable on `K` for every `g`. -/
def WsubI : Submodule ℂ (GL (Fin 2) A → ℂ) where
  carrier := {φ | ∀ g, IntegrableOn (pullAt ι φ g) (Kp p : Set (GL (Fin 2) ℚ_[p])) (haarGL p)}
  add_mem' hφ hψ g := (hφ g).add (hψ g)
  zero_mem' _ := integrableOn_zero
  smul_mem' c _ hφ g := (hφ g).smul c

theorem pullAt_rep (φ : GL (Fin 2) A → ℂ) (g : GL (Fin 2) A) (q : Qp p) :
    (fun y => pullAt ι φ g (1 * rep p q * y)) = pullAt ι φ (g * ι (rep p q)) := by
  funext y
  simp only [pullAt, one_mul, map_mul, mul_assoc]

theorem TfunI_mem (f : HeckeGL p) (φ : GL (Fin 2) A → ℂ) : TfunI ι f.1 φ ∈ WsubI ι := fun g =>
  (integrableOn_const (C := TfunI ι f.1 φ g) (isCompact_Kp p).measure_lt_top.ne).congr_fun
    (fun y hy => (TfunI_mul_right ι f.2 φ g hy).symm) (isOpen_Kp p).measurableSet

variable {ι} in
theorem mem_WsubI_of_continuous (hι : Continuous ι) {φ : GL (Fin 2) A → ℂ} (hφ : Continuous φ) :
    φ ∈ WsubI ι := fun g =>
  (hφ.comp (continuous_const.mul hι)).continuousOn.integrableOn_compact (isCompact_Kp p)

/-- `ρ(f)` on `WsubI`. -/
def TopI (f : HeckeGL p) : WsubI ι →ₗ[ℂ] (GL (Fin 2) A → ℂ) where
  toFun φ := TfunI ι f.1 φ.1
  map_add' φ ψ := funext fun g => by
    simp only [TfunI, Tfun, Submodule.coe_add, Pi.add_apply, ← Finsupp.sum_add]
    refine Finsupp.sum_congr fun q _ => ?_
    rw [← mul_add]
    congr 1
    unfold avgK
    have hφ := φ.2 (g * ι (rep p q))
    have hψ := ψ.2 (g * ι (rep p q))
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
def TlinI : HeckeGL p →ₗ[ℂ] (WsubI ι →ₗ[ℂ] (GL (Fin 2) A → ℂ)) where
  toFun := TopI ι
  map_add' f f' := LinearMap.ext fun φ => funext fun g => by
    change Tfun p (f.1 + f'.1) _ 1 = Tfun p f.1 _ 1 + Tfun p f'.1 _ 1
    exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
  map_smul' c f := LinearMap.ext fun φ => funext fun g => by
    change Tfun p (c • f.1) _ 1 = c * Tfun p f.1 _ 1
    unfold Tfun
    rw [Finsupp.sum_smul_index' (fun _ => zero_mul _), Finsupp.mul_sum]
    refine Finsupp.sum_congr fun q _ => ?_
    rw [smul_eq_mul, mul_assoc]

/-- A linear projection of all functions onto `WsubI`. -/
def projW : (GL (Fin 2) A → ℂ) →ₗ[ℂ] WsubI ι :=
  (LinearMap.exists_leftInverse_of_injective (WsubI ι).subtype
    (Submodule.ker_subtype _)).choose

theorem projW_of (φ : WsubI ι) : projW ι φ.1 = φ :=
  LinearMap.congr_fun (LinearMap.exists_leftInverse_of_injective (WsubI ι).subtype
    (Submodule.ker_subtype _)).choose_spec φ

/-- `ρ(f)` extended linearly from `WsubI` to all functions. -/
def ExtTI : HeckeGL p →ₗ[ℂ] Module.End ℂ (GL (Fin 2) A → ℂ) where
  toFun f := (TlinI ι f).comp (projW ι)
  map_add' f f' := by rw [map_add, LinearMap.add_comp]
  map_smul' c f := by rw [map_smul, LinearMap.smul_comp]; rfl

theorem ExtTI_of_mem (f : HeckeGL p) {φ : GL (Fin 2) A → ℂ} (hφ : φ ∈ WsubI ι) :
    ExtTI ι f φ = TfunI ι f.1 φ := by
  change TlinI ι f (projW ι ((⟨φ, hφ⟩ : WsubI ι) : GL (Fin 2) A → ℂ)) = _
  rw [projW_of]
  rfl

theorem ExtTI_mul (f f' : HeckeGL p) (φ : GL (Fin 2) A → ℂ) :
    ExtTI ι (f * f') φ = ExtTI ι f (ExtTI ι f' φ) := by
  have h' : ExtTI ι f' φ = TfunI ι f'.1 (projW ι φ).1 := rfl
  rw [h', ExtTI_of_mem ι f (TfunI_mem ι f' _)]
  funext g
  exact TfunI_conv_eq ι f.1 f'.2 _ g

theorem localHeckeAction_eqI (f : HeckeGL p) {φ : GL (Fin 2) A → ℂ} (g : GL (Fin 2) A)
    (hφ : Continuous (pullAt ι φ g)) :
    localHeckeAction ι (haarGL p) (densityL p f) φ g = TfunI ι f.1 φ g := by
  have h := localHeckeAction_eq f hφ 1
  simp only [localHeckeAction, pullAt, MonoidHom.id_apply, one_mul] at h
  exact h

variable {ι} in
/-- The spherical Hecke action at `p` on functions on `GL(2, A)` through a continuous
`ι : GL(2, ℚ_p) → GL(2, A)`, for `K` closed with `ι⁻¹(K) = GL(2, ℤ_p)` and `K = closure ι(K_p)`. -/
def sphericalHeckeActionVia (hι : Continuous ι) (K : Subgroup (GL (Fin 2) A))
    (hK : K.comap ι = Kp p) (hcl : closure (((Kp p).map ι : Subgroup (GL (Fin 2) A)) :
      Set (GL (Fin 2) A)) = K) :
    HeckeAction A (fun _ : Unit => HeckeGL p) (epsU p) K (fun _ => GL (Fin 2) ℚ_[p]) where
  ι _ := ι
  ι_comm v w h := (h (Subsingleton.elim v w)).elim
  closure_iSup_map := by
    rw [iSup_const, hK]
    exact hcl
  eventually_mem_nhds _ _ := by rw [Filter.cofinite_eq_bot]; exact Filter.eventually_bot
  μ _ := haarGL p
  integral_mul_left _ k _ f := integral_mul_left_eq_self f k
  measure_ne_zero _ := by
    rw [hK]
    exact (isOpen_Kp p).measure_ne_zero (haarGL p) ⟨1, (Kp p).one_mem⟩
  measure_ne_top _ := by
    rw [hK]
    exact (isCompact_Kp p).measure_lt_top.ne
  density _ := densityL p
  density_ε _ := by
    rw [hK]
    exact (sphericalHeckeAction p).density_ε ()
  density_mem_translationFinite _ f := by
    rw [hK]
    exact (sphericalHeckeAction p).density_mem_translationFinite () f
  act := (ExtTI ι).comp (evalU p)
  act_tprod x S hS φ hφ hfix := by
    change ExtTI ι (evalU p (RestrictedTensorProduct.tprod ℂ (epsU p) x)) φ = _
    rw [evalU_tprod, ExtTI_of_mem ι _ (mem_WsubI_of_continuous hι hφ)]
    have hc : ∀ g, Continuous (pullAt ι φ g) := fun g => hφ.comp (continuous_const.mul hι)
    by_cases h : () ∈ S
    · rw [show S = {()} from Finset.eq_singleton_iff_unique_mem.2 ⟨h, fun _ _ => rfl⟩]
      simp only [Finset.toList_singleton, List.map_cons, List.map_nil, List.foldr_cons,
        List.foldr_nil, Function.comp_apply, id]
      funext g
      exact (localHeckeAction_eqI ι _ g (hc g)).symm
    · have h1 := hfix () h
      rw [show S = ∅ from Finset.eq_empty_of_forall_notMem fun v => by cases v; exact h]
      simp only [Finset.toList_empty, List.map_nil, List.foldr_nil, id]
      rw [hS () h]
      funext g
      rw [← localHeckeAction_eqI ι _ g (hc g)]
      exact congrFun h1 g
  act_mul f f' φ _ := by
    change ExtTI ι (evalU p (f * f')) φ = ExtTI ι (evalU p f) (ExtTI ι (evalU p f') φ)
    rw [evalU_mul, ExtTI_mul]
  actAt := prodActAt fun _ => ExtTI ι
  actAt_tprod S x φ hφ := by
    rw [prodActAt_tprod]
    have hc : ∀ g, Continuous (pullAt ι φ g) := fun g => hφ.comp (continuous_const.mul hι)
    by_cases h : () ∈ S
    · rw [show S = {()} from Finset.eq_singleton_iff_unique_mem.2 ⟨h, fun _ _ => rfl⟩]
      simp only [Finset.toList_singleton, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, List.foldr_cons, List.foldr_nil, Function.comp_apply, id]
      rw [ExtTI_of_mem ι _ (mem_WsubI_of_continuous hι hφ)]
      funext g
      exact (localHeckeAction_eqI ι _ g (hc g)).symm
    · rw [show S = ∅ from Finset.eq_empty_of_forall_notMem fun v => by cases v; exact h]
      simp

end Transport

section Adelic

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

variable (v : HeightOneSpectrum (𝓞 ℚ))

/-- The `w`-component of an adèle of `ℚ`. -/
def evalFin (w : HeightOneSpectrum (𝓞 ℚ)) : AdQ →+* w.adicCompletion ℚ where
  toFun x := x.2 w
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The archimedean component of an adèle of `ℚ`. -/
def infPart : AdQ →+* InfiniteAdeleRing ℚ where
  toFun x := x.1
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem continuous_evalFin (w : HeightOneSpectrum (𝓞 ℚ)) : Continuous (evalFin w) :=
  (RestrictedProduct.continuous_eval (R := fun w : HeightOneSpectrum (𝓞 ℚ) => w.adicCompletion ℚ)
    (A := fun w => (w.adicCompletionIntegers ℚ : Set (w.adicCompletion ℚ)))
    (𝓕 := Filter.cofinite) w).comp
    (continuous_snd (X := InfiniteAdeleRing ℚ) (Y := FiniteAdeleRing (𝓞 ℚ) ℚ))

theorem matrix_ext_adQ {N N' : Matrix (Fin 2) (Fin 2) AdQ}
    (h₁ : infPart.mapMatrix N = infPart.mapMatrix N')
    (h₂ : ∀ w, (evalFin w).mapMatrix N = (evalFin w).mapMatrix N') : N = N' := by
  ext i j
  exact Prod.ext (congrFun (congrFun h₁ i) j)
    (FiniteAdeleRing.ext ℚ fun w => congrFun (congrFun (h₂ w) i) j)

theorem cofinite_le_compl : (Filter.cofinite : Filter (HeightOneSpectrum (𝓞 ℚ))) ≤
    Filter.principal ({v}ᶜ : Set (HeightOneSpectrum (𝓞 ℚ))) :=
  Filter.le_principal_iff.2 (Set.finite_singleton v).compl_mem_cofinite

open Classical in
/-- The finite adèle with component `x` at `v` and `(1 : M₂) i j` at every other place. -/
def finAt (i j : Fin 2) (x : v.adicCompletion ℚ) : FiniteAdeleRing (𝓞 ℚ) ℚ :=
  RestrictedProduct.inclusion (fun w : HeightOneSpectrum (𝓞 ℚ) => w.adicCompletion ℚ)
    (fun w => (w.adicCompletionIntegers ℚ : Set (w.adicCompletion ℚ))) (cofinite_le_compl v)
    ⟨fun w => Pi.single v (x - (1 : Matrix (Fin 2) (Fin 2) (v.adicCompletion ℚ)) i j) w +
      (1 : Matrix (Fin 2) (Fin 2) (w.adicCompletion ℚ)) i j,
      Filter.eventually_principal.2 fun w hw => by
        beta_reduce
        rw [Pi.single_eq_of_ne (Set.mem_compl_singleton_iff.1 hw), zero_add, Matrix.one_apply]
        split_ifs
        exacts [one_mem _, zero_mem _]⟩

theorem continuous_finAt (i j : Fin 2) : Continuous (finAt v i j) := by
  classical
  refine (RestrictedProduct.continuous_inclusion (cofinite_le_compl v)).comp
    (RestrictedProduct.continuous_rng_of_principal.2 ?_)
  exact ((continuous_single v).comp (continuous_id.sub continuous_const)).add continuous_const

/-- `m ↦ (1_∞, (m at v, 1 elsewhere))`: `M₂(ℚ_v) → M₂(𝔸_ℚ)`. -/
def embA (m : Matrix (Fin 2) (Fin 2) (v.adicCompletion ℚ)) : Matrix (Fin 2) (Fin 2) AdQ :=
  Matrix.of fun i j => (((1 : Matrix (Fin 2) (Fin 2) (InfiniteAdeleRing ℚ)) i j,
    finAt v i j (m i j)) : InfiniteAdeleRing ℚ × FiniteAdeleRing (𝓞 ℚ) ℚ)

theorem infPart_embA (m : Matrix (Fin 2) (Fin 2) (v.adicCompletion ℚ)) :
    infPart.mapMatrix (embA v m) = 1 := by
  ext i j
  rfl

theorem evalFin_embA_self (m : Matrix (Fin 2) (Fin 2) (v.adicCompletion ℚ)) :
    (evalFin v).mapMatrix (embA v m) = m := by
  classical
  refine Matrix.ext fun i j => ?_
  change Pi.single v (m i j - (1 : Matrix (Fin 2) (Fin 2) (v.adicCompletion ℚ)) i j) v +
    (1 : Matrix (Fin 2) (Fin 2) (v.adicCompletion ℚ)) i j = m i j
  rw [Pi.single_eq_same, sub_add_cancel]

theorem evalFin_embA_ne {w : HeightOneSpectrum (𝓞 ℚ)} (h : w ≠ v)
    (m : Matrix (Fin 2) (Fin 2) (v.adicCompletion ℚ)) :
    (evalFin w).mapMatrix (embA v m) = 1 := by
  classical
  refine Matrix.ext fun i j => ?_
  change Pi.single v (m i j - (1 : Matrix (Fin 2) (Fin 2) (v.adicCompletion ℚ)) i j) w +
    (1 : Matrix (Fin 2) (Fin 2) (w.adicCompletion ℚ)) i j = _
  rw [Pi.single_eq_of_ne h, zero_add]

/-- `M₂(ℚ_v) → M₂(𝔸_ℚ)`, multiplicatively. -/
def embHom : Matrix (Fin 2) (Fin 2) (v.adicCompletion ℚ) →* Matrix (Fin 2) (Fin 2) AdQ where
  toFun := embA v
  map_one' := matrix_ext_adQ (by rw [infPart_embA, map_one]) fun w => by
    rcases eq_or_ne w v with rfl | h
    · rw [evalFin_embA_self, map_one]
    · rw [evalFin_embA_ne v h, map_one]
  map_mul' m n := matrix_ext_adQ (by rw [map_mul, infPart_embA, infPart_embA, infPart_embA,
      mul_one]) fun w => by
    rcases eq_or_ne w v with rfl | h
    · rw [map_mul, evalFin_embA_self, evalFin_embA_self, evalFin_embA_self]
    · rw [map_mul, evalFin_embA_ne v h, evalFin_embA_ne v h, evalFin_embA_ne v h, mul_one]

theorem continuous_embA : Continuous (embA v) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact (continuous_const.prodMk ((continuous_finAt v i j).comp
    ((continuous_apply j).comp (continuous_apply i))) :
      Continuous fun m : Matrix (Fin 2) (Fin 2) (v.adicCompletion ℚ) =>
        (((1 : Matrix (Fin 2) (Fin 2) (InfiniteAdeleRing ℚ)) i j, finAt v i j (m i j)) :
          InfiniteAdeleRing ℚ × FiniteAdeleRing (𝓞 ℚ) ℚ))

variable (e : ℚ_[p] ≃A[ℚ] v.adicCompletion ℚ)

/-- `ι_p : GL(2, ℚ_p) → GL(2, 𝔸_ℚ)`, `g ↦ (1_∞, (g at v, 1 elsewhere))`. -/
def iotaA : GL (Fin 2) ℚ_[p] →* GL (Fin 2) AdQ :=
  Units.map ((embHom v).comp ((e : ℚ_[p] ≃ₐ[ℚ] v.adicCompletion ℚ) :
    ℚ_[p] →+* v.adicCompletion ℚ).mapMatrix.toMonoidHom)

theorem continuous_iotaA : Continuous (iotaA v e) :=
  Continuous.units_map _ ((continuous_embA v).comp (continuous_id.matrix_map e.continuous))

theorem evalFin_iotaA (g : GL (Fin 2) ℚ_[p]) (i j : Fin 2) :
    evalFin v (((iotaA v e g : GL (Fin 2) AdQ) : Matrix (Fin 2) (Fin 2) AdQ) i j) =
      e ((g : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j) :=
  congrFun (congrFun (evalFin_embA_self v _) i) j

/-- `K = closure ι_p(GL(2, ℤ_p))`. -/
def KA : Subgroup (GL (Fin 2) AdQ) := ((Kp p).map (iotaA v e)).topologicalClosure

/-- The `g ∈ GL(2, 𝔸_ℚ)` whose `v`-components of `g`, `g⁻¹` are integral. -/
def intLocus : Set (GL (Fin 2) AdQ) :=
  ⋂ i, ⋂ j, ({g | ‖e.symm (evalFin v ((g : Matrix (Fin 2) (Fin 2) AdQ) i j))‖ ≤ 1} ∩
    {g | ‖e.symm (evalFin v (((g⁻¹ : GL (Fin 2) AdQ) : Matrix (Fin 2) (Fin 2) AdQ) i j))‖ ≤ 1})

theorem isClosed_intLocus : IsClosed (intLocus v e) := by
  refine isClosed_iInter fun i => isClosed_iInter fun j => IsClosed.inter ?_ ?_
  · exact isClosed_le (continuous_norm.comp (e.symm.continuous.comp ((continuous_evalFin v).comp
      ((Units.continuous_val (M := Matrix (Fin 2) (Fin 2) AdQ)).matrix_elem i j))))
      continuous_const
  · exact isClosed_le (continuous_norm.comp (e.symm.continuous.comp ((continuous_evalFin v).comp
      (((Units.continuous_val (M := Matrix (Fin 2) (Fin 2) AdQ)).comp continuous_inv).matrix_elem
        i j)))) continuous_const

theorem iotaA_mem_intLocus (g : GL (Fin 2) ℚ_[p]) : iotaA v e g ∈ intLocus v e ↔ g ∈ Kp p := by
  simp only [intLocus, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq, ← map_inv,
    evalFin_iotaA, ContinuousAlgEquiv.symm_apply_apply]
  exact (mem_Kp_iff p g).symm

theorem comap_KA : (KA v e).comap (iotaA v e) = Kp p := by
  refine le_antisymm (fun g hg => ?_) (fun g hg => ?_)
  · have hL : (KA v e : Set (GL (Fin 2) AdQ)) ⊆ intLocus v e := by
      rw [KA, Subgroup.topologicalClosure_coe]
      refine closure_minimal ?_ (isClosed_intLocus v e)
      rintro _ ⟨k, hk, rfl⟩
      exact (iotaA_mem_intLocus v e k).2 hk
    exact (iotaA_mem_intLocus v e g).1 (hL hg)
  · exact Subgroup.le_topologicalClosure _ (Subgroup.mem_map_of_mem _ hg)

variable (p) in
/-- The spherical Hecke action of `H(GL(2, ℚ_p), GL(2, ℤ_p))` on functions on `GL(2, 𝔸_ℚ)`, through
the place-`v` embedding (`e : ℚ_p ≅ ℚ_v`), `K = ι_v(GL(2, ℤ_p))`. -/
def sphericalHeckeActionAdQ :
    HeckeAction AdQ (fun _ : Unit => HeckeGL p) (epsU p) (KA v e) (fun _ => GL (Fin 2) ℚ_[p]) :=
  sphericalHeckeActionVia (continuous_iotaA v e) (KA v e) (comap_KA v e)
    (Subgroup.topologicalClosure_coe).symm

end Adelic

/-- The prime `2`. -/
def primeTwo : Nat.Primes := ⟨2, Nat.prime_two⟩

/-- The place `v₂` of `ℚ`. -/
def placeTwo : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) :=
  Rat.HeightOneSpectrum.primesEquiv.symm primeTwo

/-- `ℚ₂ ≅ ℚ_{v₂}`. -/
def padicTwoEquiv : ℚ_[2] ≃A[ℚ] placeTwo.adicCompletion ℚ :=
  Padic.adicCompletionEquiv (NumberField.RingOfIntegers ℚ) primeTwo

/-- `K = GL(2, ℤ₂) ≤ GL(2, 𝔸_ℚ)`, embedded at the place `2`. -/
def KTwoAdQ : Subgroup (GL (Fin 2) AdQ) := KA placeTwo padicTwoEquiv

/-- The spherical Hecke algebra `H(GL(2, ℚ₂), GL(2, ℤ₂))` acting on functions on `GL(2, 𝔸_ℚ)` by
`ρ(f)φ(g) = ∫_{GL(2, ℚ₂)} φ(g ι₂(h)) f(h) dh`, `ι₂` the inclusion of the `2`-component. -/
def sphericalHeckeActionTwoAdQ :
    HeckeAction AdQ (fun _ : Unit => HeckeGL 2) (epsU 2) KTwoAdQ (fun _ => GL (Fin 2) ℚ_[2]) :=
  sphericalHeckeActionAdQ 2 placeTwo padicTwoEquiv

/-- Every local element of `H(GL(2, ℚ₂), GL(2, ℤ₂))` is ⸢elementary⸣ (the weakest `P`). -/
def allHeckeP : ∀ v : Unit, (fun _ : Unit => HeckeGL 2) v → Prop := fun _ _ => True

theorem TfunI_const {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    (ι : GL (Fin 2) ℚ_[p] →* GL (Fin 2) A) (f : Qp p →₀ ℂ) (c : ℂ) :
    TfunI ι f (fun _ => c) = fun _ => Tfun p f (fun _ => c) 1 :=
  rfl

/-- The trivial automorphic form `1 = χ ∘ det` (`χ = 1`) on `GL(2, 𝔸_ℚ)`: `F = ℚ`, `A = 𝔸_ℚ`, the
idèle norm, `K = GL(2, ℤ₂)` at the place `2`, and the spherical Hecke algebra
`H(GL(2, ℚ₂), GL(2, ℤ₂))` acting by right convolution (Jacquet–Langlands, Definition 10.2,
p. 168). -/
theorem isAutomorphicForm_one_adQ :
    IsAutomorphicForm (ideleNorm ℚ) ℚ KTwoAdQ allHeckeP sphericalHeckeActionTwoAdQ
      fun _ => (1 : ℂ) where
  continuous := continuous_const
  map_rational_mul _ _ := rfl
  kFinite := FiniteDimensional.span_of_finite ℂ ((Set.finite_singleton fun _ => (1 : ℂ)).subset
    (by rintro _ ⟨t, -, rfl⟩; rfl))
  finiteDimensional_hecke ξ _ := by
    refine Submodule.finiteDimensional_of_le (Submodule.span_le.2 ?_ :
      _ ≤ Submodule.span ℂ {fun _ : GL (Fin 2) AdQ => (1 : ℂ)})
    rintro _ ⟨f, rfl⟩
    change ExtTI (iotaA placeTwo padicTwoEquiv) (evalU 2 (ξ * f)) _ ∈ _
    rw [ExtTI_of_mem _ _ (mem_WsubI_of_continuous (continuous_iotaA _ _) continuous_const),
      TfunI_const]
    exact Submodule.mem_span_singleton.2 ⟨Tfun 2 (evalU 2 (ξ * f)).1 (fun _ => 1) 1,
      funext fun _ => by simp⟩
  slowlyIncreasing _ _ _ _ _ := ⟨0, 1, fun _ _ _ _ => by simp⟩

section LieAction

open Filter
open scoped Matrix.Norms.Operator ContDiff Topology

attribute [local instance 100] LieRing.ofAssociativeRing

open Classical in
/-- `ψ : GL(2, ℝ) → ℂ` read on all real `2 × 2` matrices, `0` off `GL(2, ℝ)`. -/
def extGL (ψ : GL (Fin 2) ℝ → ℂ) (m : Matrix (Fin 2) (Fin 2) ℝ) : ℂ :=
  if h : IsUnit m then ψ h.unit else 0

theorem extGL_of_isUnit (ψ : GL (Fin 2) ℝ → ℂ) {m : Matrix (Fin 2) (Fin 2) ℝ} (h : IsUnit m) :
    extGL ψ m = ψ h.unit := by
  rw [extGL, dif_pos h]

theorem extGL_add (ψ ψ' : GL (Fin 2) ℝ → ℂ) : extGL (ψ + ψ') = extGL ψ + extGL ψ' := by
  funext m; simp only [extGL, Pi.add_apply]; split_ifs <;> simp

theorem extGL_smul (c : ℂ) (ψ : GL (Fin 2) ℝ → ℂ) : extGL (c • ψ) = c • extGL ψ := by
  funext m; simp only [extGL, Pi.smul_apply]; split_ifs <;> simp

theorem extGL_zero : extGL (0 : GL (Fin 2) ℝ → ℂ) = 0 := by
  funext m; simp only [extGL, Pi.zero_apply]; split_ifs <;> rfl

theorem extGL_mul_left (ψ : GL (Fin 2) ℝ → ℂ) (k : GL (Fin 2) ℝ) :
    extGL (fun h => ψ (k * h)) = fun m => extGL ψ ((k : Matrix (Fin 2) (Fin 2) ℝ) * m) := by
  funext m
  by_cases hm : IsUnit m
  · rw [extGL_of_isUnit _ hm, extGL_of_isUnit _ (k.isUnit.mul hm)]
    exact congrArg ψ (Units.ext (by simp))
  · rw [extGL, dif_neg hm, extGL, dif_neg (by rwa [Units.isUnit_units_mul])]

variable {A : Type*} [CommRing A] (ι : GL (Fin 2) ℝ →* GL (Fin 2) A)

/-- `φ(g ι(·))`: `φ` seen along `ι` from `g`. -/
def along (φ : GL (Fin 2) A → ℂ) (g : GL (Fin 2) A) : GL (Fin 2) ℝ → ℂ := fun h => φ (g * ι h)

theorem along_mul (φ : GL (Fin 2) A → ℂ) (g : GL (Fin 2) A) (k : GL (Fin 2) ℝ) :
    along ι φ (g * ι k) = fun h => along ι φ g (k * h) := by
  funext h; simp only [along, map_mul, mul_assoc]

/-- The `φ` with `φ(g ι(·))` smooth at `1` for every `g`. -/
def smoothSub : Submodule ℂ (GL (Fin 2) A → ℂ) where
  carrier := {φ | ∀ g, ContDiffAt ℝ ∞ (extGL (along ι φ g)) 1}
  zero_mem' g := by
    rw [show along ι 0 g = 0 from rfl, extGL_zero]; exact contDiffAt_const
  add_mem' {φ ψ} hφ hψ g := by
    rw [show along ι (φ + ψ) g = along ι φ g + along ι ψ g from rfl, extGL_add]
    exact (hφ g).add (hψ g)
  smul_mem' c φ hφ g := by
    rw [show along ι (c • φ) g = c • along ι φ g from rfl, extGL_smul]
    exact (hφ g).const_smul c

theorem contDiffAt_extGL {φ : GL (Fin 2) A → ℂ} (hφ : φ ∈ smoothSub ι) (g : GL (Fin 2) A)
    (k : GL (Fin 2) ℝ) : ContDiffAt ℝ ∞ (extGL (along ι φ g)) (k : Matrix (Fin 2) (Fin 2) ℝ) := by
  have e : extGL (along ι φ g) = (extGL (along ι φ (g * ι k))) ∘
      fun m => ((k⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * m := by
    rw [along_mul, extGL_mul_left]
    funext m; simp only [Function.comp_apply, ← mul_assoc, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, one_mul]
  rw [e]
  refine ContDiffAt.comp _ ?_ (contDiffAt_const.mul contDiffAt_id)
  simpa only [id, ← Units.val_mul, inv_mul_cancel, Units.val_one] using hφ (g * ι k)

/-- `ρ(X)φ(g) = D(φ(g ι(·)))(1) X`. -/
def lieD (X : Matrix (Fin 2) (Fin 2) ℝ) (φ : GL (Fin 2) A → ℂ) (g : GL (Fin 2) A) : ℂ :=
  fderiv ℝ (extGL (along ι φ g)) 1 X

theorem lieD_mul {φ : GL (Fin 2) A → ℂ} (hφ : φ ∈ smoothSub ι) (X : Matrix (Fin 2) (Fin 2) ℝ)
    (g : GL (Fin 2) A) (k : GL (Fin 2) ℝ) :
    lieD ι X φ (g * ι k) = fderiv ℝ (extGL (along ι φ g)) k (k * X) := by
  rw [lieD, along_mul, extGL_mul_left]
  have h1 : HasFDerivAt (fun m : Matrix (Fin 2) (Fin 2) ℝ => (k : Matrix (Fin 2) (Fin 2) ℝ) * m)
      (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℝ) k) 1 :=
    (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℝ) k).hasFDerivAt
  have h2 : HasFDerivAt (extGL (along ι φ g)) (fderiv ℝ (extGL (along ι φ g)) k)
      ((k : Matrix (Fin 2) (Fin 2) ℝ) * 1) := by
    rw [mul_one]
    exact ((contDiffAt_extGL ι hφ g k).differentiableAt (by simp)).hasFDerivAt
  exact congrArg (fun L => L X) (h2.comp (1 : Matrix (Fin 2) (Fin 2) ℝ) h1).fderiv

theorem extGL_along_lieD {φ : GL (Fin 2) A → ℂ} (hφ : φ ∈ smoothSub ι)
    (X : Matrix (Fin 2) (Fin 2) ℝ) (g : GL (Fin 2) A) :
    extGL (along ι (lieD ι X φ) g) =ᶠ[𝓝 1]
      fun m => fderiv ℝ (extGL (along ι φ g)) m (m * X) := by
  filter_upwards [Units.isOpen.mem_nhds (isUnit_one (M := Matrix (Fin 2) (Fin 2) ℝ))] with m hm
  rw [extGL_of_isUnit _ hm]
  exact lieD_mul ι hφ X g hm.unit

theorem lieD_mem {φ : GL (Fin 2) A → ℂ} (hφ : φ ∈ smoothSub ι) (X : Matrix (Fin 2) (Fin 2) ℝ) :
    lieD ι X φ ∈ smoothSub ι := fun g => by
  refine ContDiffAt.congr_of_eventuallyEq ?_ (extGL_along_lieD ι hφ X g)
  have h1 : ContDiffAt ℝ ∞ (extGL (along ι φ g)) 1 := hφ g
  exact (h1.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_id.mul contDiffAt_const)

theorem fderiv_mul_right (Y x Z : Matrix (Fin 2) (Fin 2) ℝ) :
    fderiv ℝ (fun m : Matrix (Fin 2) (Fin 2) ℝ => m * Y) x Z = Z * Y := by
  have h : HasFDerivAt (fun m : Matrix (Fin 2) (Fin 2) ℝ => m * Y)
      ((ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℝ)).flip Y) x :=
    ((ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℝ)).flip Y).hasFDerivAt
  erw [h.fderiv]
  rfl

/-- `ρ(X) ρ(Y) φ - ρ(Y) ρ(X) φ = ρ(XY - YX) φ` on `C^∞`. -/
theorem lieD_bracket {φ : GL (Fin 2) A → ℂ} (hφ : φ ∈ smoothSub ι)
    (X Y : Matrix (Fin 2) (Fin 2) ℝ) (g : GL (Fin 2) A) :
    lieD ι X (lieD ι Y φ) g - lieD ι Y (lieD ι X φ) g = lieD ι (X * Y - Y * X) φ g := by
  have h1 : ContDiffAt ℝ ∞ (extGL (along ι φ g)) 1 := hφ g
  have hb := VectorField.fderiv_apply_lieBracket (V := fun m : Matrix (Fin 2) (Fin 2) ℝ => m * X)
    (W := fun m => m * Y) h1
    (by simp only [minSmoothness_of_isRCLikeNormedField]
        exact (show ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) from
          WithTop.coe_le_coe.2 le_top))
    (differentiableAt_id.mul_const _) (differentiableAt_id.mul_const _)
  simp only [one_mul] at hb
  rw [lieD, lieD, (extGL_along_lieD ι hφ Y g).fderiv_eq, (extGL_along_lieD ι hφ X g).fderiv_eq]
  refine hb.symm.trans ?_
  rw [lieD]
  congr 1
  simp only [VectorField.lieBracket, one_mul]
  erw [fderiv_mul_right, fderiv_mul_right]

theorem lieD_add (X Y : Matrix (Fin 2) (Fin 2) ℝ) (φ : GL (Fin 2) A → ℂ) :
    lieD ι (X + Y) φ = lieD ι X φ + lieD ι Y φ := by
  funext g; simp only [lieD, map_add, Pi.add_apply]

theorem lieD_neg (X : Matrix (Fin 2) (Fin 2) ℝ) (φ : GL (Fin 2) A → ℂ) :
    lieD ι (-X) φ = -lieD ι X φ := by
  funext g; simp only [lieD, map_neg, Pi.neg_apply]

theorem lieD_smul (r : ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ) (φ : GL (Fin 2) A → ℂ) :
    lieD ι (r • X) φ = (r : ℂ) • lieD ι X φ := by
  funext g; simp only [lieD, map_smul, Pi.smul_apply, Complex.real_smul, smul_eq_mul]

/-- `ρ(X)` on `C^∞`. -/
def lieDSub (X : Matrix (Fin 2) (Fin 2) ℝ) : smoothSub ι →ₗ[ℂ] smoothSub ι where
  toFun φ := ⟨lieD ι X φ, lieD_mem ι φ.2 X⟩
  map_add' φ ψ := Subtype.ext <| funext fun g => by
    change fderiv ℝ (extGL (along ι (φ + ψ : GL (Fin 2) A → ℂ) g)) 1 X =
      fderiv ℝ (extGL (along ι φ g)) 1 X + fderiv ℝ (extGL (along ι ψ g)) 1 X
    rw [show along ι (φ + ψ : GL (Fin 2) A → ℂ) g = along ι φ g + along ι ψ g from rfl, extGL_add,
]
    exact congrArg (fun L => L X) (((φ.2 g).differentiableAt (by simp)).hasFDerivAt.add
      ((ψ.2 g).differentiableAt (by simp)).hasFDerivAt).fderiv
  map_smul' c φ := Subtype.ext <| funext fun g => by
    change fderiv ℝ (extGL (along ι (c • φ : GL (Fin 2) A → ℂ) g)) 1 X =
      c * fderiv ℝ (extGL (along ι φ g)) 1 X
    rw [show along ι (c • φ : GL (Fin 2) A → ℂ) g = c • along ι φ g from rfl, extGL_smul,
]
    exact congrArg (fun L => L X)
      ((((φ.2 g).differentiableAt (by simp)).hasFDerivAt.const_smul c).fderiv)

/-- A linear projection of all functions onto `C^∞`. -/
def projS : (GL (Fin 2) A → ℂ) →ₗ[ℂ] smoothSub ι :=
  (LinearMap.exists_leftInverse_of_injective (smoothSub ι).subtype
    (Submodule.ker_subtype _)).choose

theorem projS_of (φ : smoothSub ι) : projS ι φ.1 = φ :=
  LinearMap.congr_fun (LinearMap.exists_leftInverse_of_injective (smoothSub ι).subtype
    (Submodule.ker_subtype _)).choose_spec φ

/-- `ρ(X)` on all functions, through the projection onto `C^∞`. -/
def lieT (X : Matrix (Fin 2) (Fin 2) ℝ) : Module.End ℂ (GL (Fin 2) A → ℂ) :=
  (smoothSub ι).subtype ∘ₗ lieDSub ι X ∘ₗ projS ι

theorem lieT_apply (X : Matrix (Fin 2) (Fin 2) ℝ) (φ : GL (Fin 2) A → ℂ) :
    lieT ι X φ = lieD ι X (projS ι φ) := rfl

theorem lieT_of_mem {φ : GL (Fin 2) A → ℂ} (hφ : φ ∈ smoothSub ι) (X : Matrix (Fin 2) (Fin 2) ℝ) :
    lieT ι X φ = lieD ι X φ := by
  rw [lieT_apply, show φ = ((⟨φ, hφ⟩ : smoothSub ι) : GL (Fin 2) A → ℂ) from rfl, projS_of]

theorem lieT_add (X Y : Matrix (Fin 2) (Fin 2) ℝ) : lieT ι (X + Y) = lieT ι X + lieT ι Y :=
  LinearMap.ext fun φ => by simp only [LinearMap.add_apply, lieT_apply, lieD_add]

theorem lieT_smul (r : ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ) : lieT ι (r • X) = (r : ℂ) • lieT ι X :=
  LinearMap.ext fun φ => by simp only [LinearMap.smul_apply, lieT_apply, lieD_smul]

theorem lieT_neg (X : Matrix (Fin 2) (Fin 2) ℝ) : lieT ι (-X) = -lieT ι X :=
  LinearMap.ext fun φ => by simp only [LinearMap.neg_apply, lieT_apply, lieD_neg]

theorem lieT_sub (X Y : Matrix (Fin 2) (Fin 2) ℝ) : lieT ι (X - Y) = lieT ι X - lieT ι Y := by
  rw [sub_eq_add_neg, lieT_add, lieT_neg, ← sub_eq_add_neg]

theorem lieT_zero : lieT ι (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  simpa using lieT_smul ι 0 0

theorem lieT_bracket (X Y : Matrix (Fin 2) (Fin 2) ℝ) :
    lieT ι X * lieT ι Y - lieT ι Y * lieT ι X = lieT ι (X * Y - Y * X) :=
  LinearMap.ext fun φ => funext fun g => by
    simp only [LinearMap.sub_apply, Module.End.mul_apply, Pi.sub_apply]
    rw [show lieT ι Y φ = (lieDSub ι Y (projS ι φ) : GL (Fin 2) A → ℂ) from rfl,
      show lieT ι X φ = (lieDSub ι X (projS ι φ) : GL (Fin 2) A → ℂ) from rfl,
      lieT_of_mem ι (lieDSub ι Y (projS ι φ)).2, lieT_of_mem ι (lieDSub ι X (projS ι φ)).2]
    exact lieD_bracket ι (projS ι φ).2 X Y g

theorem map_re_mul (Z W : Matrix (Fin 2) (Fin 2) ℂ) : (Z * W).map Complex.re =
    Z.map Complex.re * W.map Complex.re - Z.map Complex.im * W.map Complex.im := by
  ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re]; ring

theorem map_im_mul (Z W : Matrix (Fin 2) (Fin 2) ℂ) : (Z * W).map Complex.im =
    Z.map Complex.re * W.map Complex.im + Z.map Complex.im * W.map Complex.re := by
  ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_im]; ring

/-- `ρ(X + iY) = ρ(X) + i ρ(Y)`: the complexified action of `𝔤𝔩(2, ℂ) = ℂ ⊗ 𝔤𝔩(2, ℝ)`. -/
def lieC : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (GL (Fin 2) A → ℂ) where
  toFun Z := lieT ι (Z.map Complex.re) + Complex.I • lieT ι (Z.map Complex.im)
  map_add' Z W := by
    rw [show (Z + W).map Complex.re = Z.map Complex.re + W.map Complex.re by ext; simp,
      show (Z + W).map Complex.im = Z.map Complex.im + W.map Complex.im by ext; simp,
      lieT_add, lieT_add, smul_add]
    abel
  map_smul' c Z := by
    rw [show (c • Z).map Complex.re = c.re • Z.map Complex.re - c.im • Z.map Complex.im by
        ext; simp [Complex.mul_re],
      show (c • Z).map Complex.im = c.re • Z.map Complex.im + c.im • Z.map Complex.re by
        ext; simp [Complex.mul_im],
      lieT_sub, lieT_add, lieT_smul, lieT_smul, lieT_smul, lieT_smul, RingHom.id_apply]
    conv_rhs => rw [← Complex.re_add_im c]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (norm := module) ((-(c.im : ℂ)) * hI) • lieT ι (Z.map Complex.im)
  map_lie' {Z W} := by
    simp only [Ring.lie_def]
    rw [show (Z * W - W * Z).map Complex.re = (Z * W).map Complex.re - (W * Z).map Complex.re by
        ext; simp,
      show (Z * W - W * Z).map Complex.im = (Z * W).map Complex.im - (W * Z).map Complex.im by
        ext; simp,
      map_re_mul, map_re_mul, map_im_mul, map_im_mul,
      show Z.map Complex.re * W.map Complex.re - Z.map Complex.im * W.map Complex.im -
        (W.map Complex.re * Z.map Complex.re - W.map Complex.im * Z.map Complex.im) =
        (Z.map Complex.re * W.map Complex.re - W.map Complex.re * Z.map Complex.re) -
        (Z.map Complex.im * W.map Complex.im - W.map Complex.im * Z.map Complex.im) by abel,
      show Z.map Complex.re * W.map Complex.im + Z.map Complex.im * W.map Complex.re -
        (W.map Complex.re * Z.map Complex.im + W.map Complex.im * Z.map Complex.re) =
        (Z.map Complex.re * W.map Complex.im - W.map Complex.im * Z.map Complex.re) +
        (Z.map Complex.im * W.map Complex.re - W.map Complex.re * Z.map Complex.im) by abel,
      lieT_sub, lieT_add, ← lieT_bracket, ← lieT_bracket, ← lieT_bracket, ← lieT_bracket]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I,
      neg_smul, one_smul, smul_add, smul_sub]
    abel

/-- `exp` is smooth on real `2 × 2` matrices. -/
theorem contDiff_matrixExp :
    ContDiff ℝ ∞ (NormedSpace.exp : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
  AnalyticOnNhd.contDiff fun x _ => NormedSpace.analyticAt_exp_of_mem_ball (𝕂 := ℝ)
    (𝔸 := Matrix (Fin 2) (Fin 2) ℝ) x
    ((NormedSpace.expSeries_radius_eq_top ℝ (Matrix (Fin 2) (Fin 2) ℝ)).symm ▸ edist_lt_top _ _)

/-- A `φ` smooth in the exponential chart (`Y ↦ φ(g ι(exp Y))` smooth for all `g`) lies in `C^∞`:
the inverse function theorem for `exp` at `0`. -/
theorem mem_smoothSub_of_contDiff (φ : GL (Fin 2) A → ℂ)
    (hφ : ∀ g, ContDiff ℝ ∞ fun Y : Fin 2 → Fin 2 → ℝ =>
      φ (g * ι (Matrix.isUnit_exp (Matrix.of Y)).unit)) : φ ∈ smoothSub ι := fun g => by
  have he : ContDiffAt ℝ ∞
      (NormedSpace.exp : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) 0 :=
    contDiff_matrixExp.contDiffAt
  have hd : HasFDerivAt (NormedSpace.exp : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      ((ContinuousLinearEquiv.refl ℝ (Matrix (Fin 2) (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ)) 0 := by
    rw [ContinuousLinearEquiv.coe_refl, ← ContinuousLinearMap.one_def]
    exact hasFDerivAt_exp_zero
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hL := he.to_localInverse hd hn
  have hR := (he.hasStrictFDerivAt' hd hn).eventually_right_inverse
  rw [NormedSpace.exp_zero] at hL hR
  have hof : ContDiff ℝ ∞
      fun m : Matrix (Fin 2) (Fin 2) ℝ => (Matrix.of.symm m : Fin 2 → Fin 2 → ℝ) :=
    (LinearMap.toContinuousLinearMap ((Matrix.ofLinearEquiv ℝ).symm.toLinearMap :
      Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] (Fin 2 → Fin 2 → ℝ))).contDiff
  refine (((hφ g).contDiffAt.comp _ hof.contDiffAt).comp _ hL).congr_of_eventuallyEq ?_
  filter_upwards [hR, Units.isOpen.mem_nhds (isUnit_one (M := Matrix (Fin 2) (Fin 2) ℝ))]
    with m hm hu
  rw [extGL_of_isUnit _ hu]
  refine congrArg (fun u => φ (g * ι u)) (Units.ext ?_)
  simp only [IsUnit.unit_spec]
  exact hm.symm

/-- `ρ(X)φ = lieDerivative ι X φ` on `C^∞`. -/
theorem lieD_eq_lieDerivative {φ : GL (Fin 2) A → ℂ} (hφ : φ ∈ smoothSub ι)
    (X : Matrix (Fin 2) (Fin 2) ℝ) : lieD ι X φ = lieDerivative ι X φ := by
  funext g
  simp only [lieDerivative, RCLike.ofReal_real_eq_id, id]
  have e : (fun t : ℝ => φ (g * ι (Matrix.isUnit_exp (t • X)).unit)) =
      extGL (along ι φ g) ∘ fun t : ℝ => NormedSpace.exp (t • X) := by
    funext t
    rw [Function.comp_apply, extGL_of_isUnit _ (Matrix.isUnit_exp _)]
    rfl
  have h1 : HasFDerivAt (extGL (along ι φ g)) (fderiv ℝ (extGL (along ι φ g)) 1)
      (NormedSpace.exp ((0 : ℝ) • X)) := by
    rw [zero_smul, NormedSpace.exp_zero]
    exact ((hφ g).differentiableAt (by simp)).hasFDerivAt
  have h2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at h2
  rw [e]
  exact (h1.comp_hasDerivAt (0 : ℝ) h2).deriv.symm

theorem lieC_ofReal_apply {φ : GL (Fin 2) A → ℂ} (hS : φ ∈ smoothSub ι)
    (X : Matrix (Fin 2) (Fin 2) ℝ) : lieC ι (X.map ((↑) : ℝ → ℂ)) φ = lieDerivative ι X φ := by
  change (lieT ι _ + Complex.I • lieT ι _) φ = _
  rw [show (X.map ((↑) : ℝ → ℂ)).map Complex.re = X by ext; simp,
    show (X.map ((↑) : ℝ → ℂ)).map Complex.im = 0 by ext; simp,
    lieT_zero, smul_zero, add_zero, lieT_of_mem ι hS, lieD_eq_lieDerivative ι hS]

/-- The action of `A_v = U(𝔤𝔩(2, ℂ))` at a real place through any `ι : GL(2, ℝ) → GL(2, A)`:
`ρ(X)φ(g) = d/dt φ(g ι(exp tX))|₀` on smooth `φ`, extended to `U(𝔤𝔩(2, ℂ))`. -/
def archLieAction : ArchEnvelopingAction (A := A) true ι where
  act := UniversalEnvelopingAlgebra.lift ℂ (lieC ι)
  act_ι X φ hφ := by
    have h := lieC_ofReal_apply ι (mem_smoothSub_of_contDiff ι φ hφ) X
    rw [← UniversalEnvelopingAlgebra.lift_ι_apply (R := ℂ) (lieC ι)] at h
    exact h

/-- `U(𝔤𝔩(2, ℂ))` acting on functions on `GL(2, ℝ)` by right-invariant differential operators:
`ρ(X)φ(g) = d/dt φ(g exp tX)|₀` for `X ∈ 𝔤𝔩(2, ℝ)` on smooth `φ` (`A = ℝ`, `ι = id`, the
archimedean place of `ℚ`). Jacquet–Langlands, §10, p. 171. -/
def archEnvelopingActionReal :
    ArchEnvelopingAction (A := ℝ) true (MonoidHom.id (GL (Fin 2) ℝ)) :=
  archLieAction (MonoidHom.id (GL (Fin 2) ℝ))

/-- The actions of `A_v` and of `A_S = ⊗_{v ∈ S} A_v` for real places `v ∈ V` with inclusions `ι_v`.
-/
def envelopingLieAction {V : Type*} (ι : V → GL (Fin 2) ℝ →* GL (Fin 2) A) :
    EnvelopingAction (A := A) (fun _ : V => true) ι where
  toArch v := archLieAction (ι v)
  actAt := prodActAt fun v => (archLieAction (A := A) (ι v)).act.toLinearMap
  actAt_tprod S x := prodActAt_tprod _ S x

/-- `A_v = U(𝔤𝔩(2, ℂ))` and `A_S` acting on functions on `GL(2, ℝ)` by right-invariant
differential operators: one real place (`A = ℝ`, `ι = id`, the archimedean place of `ℚ`).
Jacquet–Langlands, §10, p. 171. -/
def envelopingActionReal :
    EnvelopingAction (A := ℝ) (fun _ : Unit => true) fun _ => MonoidHom.id (GL (Fin 2) ℝ) :=
  envelopingLieAction fun _ => MonoidHom.id (GL (Fin 2) ℝ)

end LieAction

section AbsDet

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Filter Topology

theorem finiteIdeleNorm_coe (a : (FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) :
    (finiteIdeleNorm ℚ a : ℝ) = ∏ᶠ v, ‖(a : FiniteAdeleRing (𝓞 ℚ) ℚ) v‖ :=
  NNReal.toRealHom.toMonoidHom.map_finprod (finite_mulSupport_norm ℚ a)

theorem finiteIdeleNorm_eq_one {u : (FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ}
    (h1 : (u : FiniteAdeleRing (𝓞 ℚ) ℚ) ∈
      {x : FiniteAdeleRing (𝓞 ℚ) ℚ | ∀ v, x v ∈ v.adicCompletionIntegers ℚ})
    (h2 : ((u⁻¹ : (FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : FiniteAdeleRing (𝓞 ℚ) ℚ) ∈
      {x : FiniteAdeleRing (𝓞 ℚ) ℚ | ∀ v, x v ∈ v.adicCompletionIntegers ℚ}) :
    finiteIdeleNorm ℚ u = 1 := by
  show ∏ᶠ v, ‖(u : FiniteAdeleRing (𝓞 ℚ) ℚ) v‖₊ = 1
  refine finprod_eq_one_of_forall_eq_one fun v => ?_
  have hv1 : ‖(u : FiniteAdeleRing (𝓞 ℚ) ℚ) v‖ ≤ 1 :=
    (Valued.toNormedField.norm_le_one_iff).2 ((mem_adicCompletionIntegers _ _ _).1 (h1 v))
  have hv2 : ‖((u⁻¹ : (FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : FiniteAdeleRing (𝓞 ℚ) ℚ) v‖ ≤ 1 :=
    (Valued.toNormedField.norm_le_one_iff).2 ((mem_adicCompletionIntegers _ _ _).1 (h2 v))
  have hm : (u : FiniteAdeleRing (𝓞 ℚ) ℚ) v *
      ((u⁻¹ : (FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : FiniteAdeleRing (𝓞 ℚ) ℚ) v = 1 :=
    congrArg (fun x : FiniteAdeleRing (𝓞 ℚ) ℚ => x v) u.mul_inv
  have hn := congrArg norm hm
  rw [norm_mul, norm_one] at hn
  ext
  simp only [coe_nnnorm, NNReal.coe_one]
  nlinarith [norm_nonneg ((u : FiniteAdeleRing (𝓞 ℚ) ℚ) v),
    norm_nonneg (((u⁻¹ : (FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : FiniteAdeleRing (𝓞 ℚ) ℚ) v)]

/-- The finite idèle norm is locally constant, hence continuous. -/
theorem continuous_finiteIdeleNorm :
    Continuous fun a : (FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ => finiteIdeleNorm ℚ a := by
  refine continuous_iff_continuousAt.2 fun a0 => ?_
  set O : Set (FiniteAdeleRing (𝓞 ℚ) ℚ) :=
    {x | ∀ v, x v ∈ v.adicCompletionIntegers ℚ} with hOdef
  have hO : IsOpen O :=
    RestrictedProduct.isOpen_forall_mem fun v => Valued.isOpen_valuationSubring _
  have hU : IsOpen {a : (FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ |
      (a : FiniteAdeleRing (𝓞 ℚ) ℚ) * ↑a0⁻¹ ∈ O ∧ (a0 : FiniteAdeleRing (𝓞 ℚ) ℚ) * ↑a⁻¹ ∈ O} :=
    (hO.preimage (Units.continuous_val.mul continuous_const)).inter
      (hO.preimage (continuous_const.mul Units.continuous_coe_inv))
  have h1O : (1 : FiniteAdeleRing (𝓞 ℚ) ℚ) ∈ O := fun v => (v.adicCompletionIntegers ℚ).one_mem
  have ha0 : a0 ∈ {a : (FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ |
      (a : FiniteAdeleRing (𝓞 ℚ) ℚ) * ↑a0⁻¹ ∈ O ∧ (a0 : FiniteAdeleRing (𝓞 ℚ) ℚ) * ↑a⁻¹ ∈ O} := by
    simp only [Set.mem_setOf_eq, Units.mul_inv]
    exact ⟨h1O, h1O⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hU.mem_nhds ha0] with a ha
  have hu : finiteIdeleNorm ℚ (a * a0⁻¹) = 1 := finiteIdeleNorm_eq_one
    (by rw [Units.val_mul]; exact ha.1) (by rw [mul_inv_rev, inv_inv, Units.val_mul]; exact ha.2)
  rw [show a = a * a0⁻¹ * a0 by group, map_mul, hu, one_mul]

/-- The idèle norm of `𝔸_ℚ` is continuous on the idèles. -/
theorem continuous_ideleNorm : Continuous (ideleNorm ℚ) := by
  have h1 : Continuous fun a : AdQˣ => infiniteIdeleNorm ℚ
      (Units.map (RingHom.fst (InfiniteAdeleRing ℚ) (FiniteAdeleRing (𝓞 ℚ) ℚ)).toMonoidHom a) := by
    have e : (((↑) : NNReal → ℝ) ∘ fun a : AdQˣ => infiniteIdeleNorm ℚ
        (Units.map (RingHom.fst (InfiniteAdeleRing ℚ) (FiniteAdeleRing (𝓞 ℚ) ℚ)).toMonoidHom a)) =
        fun a : AdQˣ => ‖((a : AdQ).1 : InfiniteAdeleRing ℚ)‖ := rfl
    refine (continuous_induced_rng (f := ((↑) : NNReal → ℝ))).2 ?_
    rw [e]
    simp only [InfiniteAdeleRing.norm_def]
    have hv : ∀ v : InfinitePlace ℚ, Continuous fun x : InfiniteAdeleRing ℚ => x v := fun v =>
      continuous_apply (A := fun v : InfinitePlace ℚ => v.Completion) v
    exact continuous_finset_prod _ fun v _ => ((continuous_norm.comp ((hv v).comp
      ((continuous_fst (X := InfiniteAdeleRing ℚ) (Y := FiniteAdeleRing (𝓞 ℚ) ℚ)).comp
        (Units.continuous_val (M := AdQ))))).pow _)
  have h2 : Continuous fun a : AdQˣ => finiteIdeleNorm ℚ
      (Units.map (RingHom.snd (InfiniteAdeleRing ℚ) (FiniteAdeleRing (𝓞 ℚ) ℚ)).toMonoidHom a) :=
    continuous_finiteIdeleNorm.comp (Continuous.units_map _
      (continuous_snd (X := InfiniteAdeleRing ℚ) (Y := FiniteAdeleRing (𝓞 ℚ) ℚ)))
  exact h1.mul h2

/-- The product formula: `|x| = 1` for `x ∈ ℚˣ`. -/
theorem ideleNorm_eq_one_of_rat (a : AdQˣ) {x : ℚ} (hx : x ≠ 0)
    (ha : (a : AdQ) = algebraMap ℚ AdQ x) : ideleNorm ℚ a = 1 := by
  have hpf := NumberField.prod_abs_eq_one (K := ℚ) hx
  apply NNReal.eq
  rw [NNReal.coe_one, ← hpf]
  show ‖(a : AdQ).1‖ * (finiteIdeleNorm ℚ (Units.map (RingHom.snd _ _).toMonoidHom a) : ℝ) = _
  rw [finiteIdeleNorm_coe]
  congr 1
  · rw [InfiniteAdeleRing.norm_def, ha]
    refine Finset.prod_congr rfl fun w _ => ?_
    congr 1
    exact InfinitePlace.Completion.norm_coe (v := w) x
  · rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    refine finprod_congr fun v => ?_
    rw [FinitePlace.equivHeightOneSpectrum_symm_apply]
    show ‖(a : AdQ).2 v‖ = _
    rw [ha]
    rfl

/-- `φ(g) = |det g|` on `GL(2, 𝔸_ℚ)`. -/
def absDetAdQ (g : GL (Fin 2) AdQ) : ℂ :=
  ((ideleNorm ℚ (Matrix.GeneralLinearGroup.det g) : ℝ) : ℂ)

theorem absDetAdQ_mul (g h : GL (Fin 2) AdQ) : absDetAdQ (g * h) = absDetAdQ g * absDetAdQ h := by
  simp only [absDetAdQ, map_mul, NNReal.coe_mul, Complex.ofReal_mul]

theorem continuous_det_GL : Continuous (Matrix.GeneralLinearGroup.det : GL (Fin 2) AdQ → AdQˣ) :=
  Units.continuous_iff.2 ⟨(continuous_id.matrix_det).comp Units.continuous_val,
    (continuous_id.matrix_det).comp Units.continuous_coe_inv⟩

theorem continuous_absDetAdQ : Continuous absDetAdQ :=
  Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp
    (continuous_ideleNorm.comp continuous_det_GL))

theorem absDetAdQ_rational (γ : GL (Fin 2) ℚ) :
    absDetAdQ (Matrix.GeneralLinearGroup.map (algebraMap ℚ AdQ) γ) = 1 := by
  rw [absDetAdQ, ideleNorm_eq_one_of_rat _ (Matrix.GeneralLinearGroup.det γ).ne_zero]
  · simp
  · simp [Matrix.GeneralLinearGroup.map, RingHom.map_det]

/-- `φ = 1` on `ι₂(GL(2, ℤ₂))`: a continuous homomorphism from a compact group to `ℝ_{>0}`. -/
theorem absDetAdQ_iota (h : GL (Fin 2) ℚ_[2]) (hh : h ∈ Kp 2) :
    absDetAdQ (iotaA placeTwo padicTwoEquiv h) = 1 := by
  set χ : GL (Fin 2) ℚ_[2] → ℝ := fun k =>
    (ideleNorm ℚ (Matrix.GeneralLinearGroup.det (iotaA placeTwo padicTwoEquiv k)) : ℝ) with hχ
  have hmul : ∀ k k', χ (k * k') = χ k * χ k' := fun k k' => by
    simp only [hχ, map_mul, NNReal.coe_mul]
  have hone : χ 1 = 1 := by simp only [hχ, map_one, NNReal.coe_one]
  have hcont : Continuous χ := NNReal.continuous_coe.comp (continuous_ideleNorm.comp
    (continuous_det_GL.comp (continuous_iotaA placeTwo padicTwoEquiv)))
  obtain ⟨M, hM⟩ := (isCompact_Kp 2).exists_bound_of_continuousOn hcont.continuousOn
  have e : ∀ (k : GL (Fin 2) ℚ_[2]) (n : ℕ), χ (k ^ n) = χ k ^ n := fun k n => by
    induction n with
    | zero => simp [hone]
    | succ n ih => rw [pow_succ, hmul, ih, pow_succ]
  have hpow : ∀ k ∈ Kp 2, ∀ n : ℕ, χ k ^ n ≤ M := fun k hk n => by
    have := hM (k ^ n) ((Kp 2).pow_mem hk n)
    rw [e, Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  have hinv : χ h * χ h⁻¹ = 1 := by rw [← hmul, mul_inv_cancel, hone]
  have hnn : ∀ k, 0 ≤ χ k := fun k => NNReal.coe_nonneg _
  have key : χ h = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpos : 0 < χ h := lt_of_le_of_ne (hnn h) fun e => by simp [← e] at hinv
      have hgt' : 1 < χ h⁻¹ := by
        by_contra hle; push Not at hle
        nlinarith [mul_le_mul hlt.le hle (hnn _) zero_le_one]
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M hgt'
      exact (hpow _ ((Kp 2).inv_mem hh) n).not_gt hn
    · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M hgt
      exact (hpow _ hh n).not_gt hn
  simp only [absDetAdQ]
  rw [show ((ideleNorm ℚ (Matrix.GeneralLinearGroup.det (iotaA placeTwo padicTwoEquiv h)) : ℝ)) =
    χ h from rfl, key, Complex.ofReal_one]

theorem absDetAdQ_K {k : GL (Fin 2) AdQ} (hk : k ∈ KTwoAdQ) : absDetAdQ k = 1 := by
  have hc : IsClosed {k : GL (Fin 2) AdQ | absDetAdQ k = 1} :=
    isClosed_eq continuous_absDetAdQ continuous_const
  have hsub : ((Kp 2).map (iotaA placeTwo padicTwoEquiv) : Set (GL (Fin 2) AdQ)) ⊆
      {k | absDetAdQ k = 1} := by
    rintro _ ⟨h, hh, rfl⟩
    exact absDetAdQ_iota h hh
  have := closure_minimal hsub hc
  rw [← Subgroup.topologicalClosure_coe] at this
  exact this hk

theorem Tfun_smul (F : Qp 2 →₀ ℂ) (c : ℂ) (ψ : GL (Fin 2) ℚ_[2] → ℂ) (g : GL (Fin 2) ℚ_[2]) :
    Tfun 2 F (c • ψ) g = c * Tfun 2 F ψ g := by
  simp only [Tfun, avgK, Pi.smul_apply, smul_eq_mul, integral_const_mul, Finsupp.sum,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem absDetAdQ_diagLeftUnit (a : AdQˣ) :
    absDetAdQ (Matrix.GeneralLinearGroup.diagLeftUnit a) = ((ideleNorm ℚ a : ℝ) : ℂ) := by
  rw [absDetAdQ]
  congr 3
  ext
  simp [Matrix.GeneralLinearGroup.diagLeftUnit, Matrix.det_diagonal, Fin.prod_univ_two]

/-- The automorphic form `g ↦ |det g| = χ(det g)`, `χ = |·|` the idèle norm, on `GL(2, 𝔸_ℚ)`:
`F = ℚ`, the idèle norm, `K = GL(2, ℤ₂)` at the place `2`, and the spherical Hecke algebra
`H(GL(2, ℚ₂), GL(2, ℤ₂))` acting by right convolution (Jacquet–Langlands, Definition 10.2, p. 168;
the forms `χ(det g)` of p. 169). -/
theorem isAutomorphicForm_absDet_adQ :
    IsAutomorphicForm (ideleNorm ℚ) ℚ KTwoAdQ allHeckeP sphericalHeckeActionTwoAdQ absDetAdQ where
  continuous := continuous_absDetAdQ
  map_rational_mul γ g := by rw [absDetAdQ_mul, absDetAdQ_rational, one_mul]
  kFinite := FiniteDimensional.span_of_finite ℂ ((Set.finite_singleton absDetAdQ).subset
    (by
      rintro _ ⟨t, ⟨k, rfl⟩, rfl⟩
      funext x
      simp only [Function.comp_apply, absDetAdQ_mul, absDetAdQ_K k.2, mul_one]))
  finiteDimensional_hecke ξ _ := by
    refine Submodule.finiteDimensional_of_le (Submodule.span_le.2 ?_ :
      _ ≤ Submodule.span ℂ {absDetAdQ})
    rintro _ ⟨f, rfl⟩
    change ExtTI (iotaA placeTwo padicTwoEquiv) (evalU 2 (ξ * f)) _ ∈ _
    rw [ExtTI_of_mem _ _ (mem_WsubI_of_continuous (continuous_iotaA _ _) continuous_absDetAdQ)]
    refine Submodule.mem_span_singleton.2 ⟨Tfun 2 (evalU 2 (ξ * f)).1
      (pullAt (iotaA placeTwo padicTwoEquiv) absDetAdQ 1) 1, funext fun g => ?_⟩
    have e : pullAt (iotaA placeTwo padicTwoEquiv) absDetAdQ g =
        absDetAdQ g • pullAt (iotaA placeTwo padicTwoEquiv) absDetAdQ 1 := by
      funext h
      simp only [pullAt, Pi.smul_apply, smul_eq_mul, one_mul, absDetAdQ_mul]
    change _ = Tfun 2 _ (pullAt (iotaA placeTwo padicTwoEquiv) absDetAdQ g) 1
    rw [e, Tfun_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  slowlyIncreasing _ Ω hΩ _ _ := by
    obtain ⟨B, hB⟩ := hΩ.exists_bound_of_continuousOn continuous_absDetAdQ.continuousOn
    refine ⟨1, B, fun g hg a _ => ?_⟩
    rw [absDetAdQ_mul, absDetAdQ_diagLeftUnit, norm_mul, Real.rpow_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hB g hg) (NNReal.coe_nonneg _)

end AbsDet

end NT.Witnesses.NumberTheory.Automorphic.AutomorphicForm.GLTwo
