/-
The free families of rank one over the odd line, in coordinates.
-/
import Canon.Lemmas.Supergeometry.SuperDomain
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Constructions

/-!
# Free families of rank one over `ℝ^{0|1}`

A function on `ℝ^{0|1}` is a pair `(c, d)`, standing for `c + d θ`.  Over an open set these pairs
form a module by multiplication, graded by either sign, with the pointwise topology.  The sections
over a union are glued from, and topologised by, those over the pieces.  So are the sections with
values in any vector space on which `θ` acts by an operator of square zero.

## Main definitions

* `Supermanifold.OddPointFamily.Section U`: the sections on an open set.
* `Supermanifold.OddPointFamily.value`: a function on `ℝ^{0|1}` as a pair.
* `Supermanifold.OddPointFamily.evenSign`, `Supermanifold.OddPointFamily.oddSign`: the gradings.
* `Supermanifold.OddPointFamily.fibreModule`: sections with values in another vector space.
-/

open TopologicalSpace Set

noncomputable section

namespace Supermanifold.OddPointFamily

/-- The odd line `ℝ^{0|1}`. -/
abbrev oddLine : Supermanifold.{0} := superDomain 0 1 ⊤

variable {U V : Opens oddLine.space}

/-- The sections on an open set: pairs at each of its points. -/
abbrev Section (U : Opens oddLine.space) : Type :=
  openImage U → ℝ × ℝ

/-- The dual numbers of an element of the exterior algebra on one generator. -/
def dual : ExteriorAlgebra ℝ (Fin 1 → ℝ) →ₐ[ℝ] TrivSqZeroExt ℝ ℝ :=
  ExteriorAlgebra.lift ℝ ⟨(TrivSqZeroExt.inrHom ℝ ℝ).comp (LinearMap.proj 0),
    fun _ => TrivSqZeroExt.inr_mul_inr ℝ _ _⟩

theorem dual_ι (v : Fin 1 → ℝ) : dual (ExteriorAlgebra.ι ℝ v) = TrivSqZeroExt.inr (v 0) :=
  ExteriorAlgebra.lift_ι_apply _ _ _ _

theorem dual_involute (a : ExteriorAlgebra ℝ (Fin 1 → ℝ)) :
    (dual (CliffordAlgebra.involute a)).fst = (dual a).fst ∧
      (dual (CliffordAlgebra.involute a)).snd = -(dual a).snd := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes]
    exact ⟨rfl, neg_zero.symm⟩
  | ι v =>
    rw [show CliffordAlgebra.involute (ExteriorAlgebra.ι ℝ v) = -ExteriorAlgebra.ι ℝ v from
      CliffordAlgebra.involute_ι v, map_neg, dual_ι]
    simp
  | mul a b ha hb =>
    simp only [map_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, ha.1, ha.2, hb.1, hb.2,
      smul_eq_mul, op_smul_eq_smul, true_and]
    ring
  | add a b ha hb =>
    simp only [map_add, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, ha.1, ha.2, hb.1, hb.2,
      true_and]
    ring

/-- A function on the odd line at a point, as a pair. -/
def value (a : oddLine.functions U) (w : openImage U) : ℝ × ℝ :=
  ((dual (a.1 w)).fst, (dual (a.1 w)).snd)

/-- The product of two pairs. -/
def pairMul (a x : ℝ × ℝ) : ℝ × ℝ :=
  (a.1 * x.1, a.1 * x.2 + a.2 * x.1)

theorem value_one : value (1 : oddLine.functions U) = fun _ => ((1, 0) : ℝ × ℝ) :=
  funext fun w => by
  simp only [value]
  rw [show ((1 : oddLine.functions U)).1 w = 1 from rfl, map_one, TrivSqZeroExt.fst_one,
    TrivSqZeroExt.snd_one]

theorem value_add (a b : oddLine.functions U) : value (a + b) = value a + value b :=
  funext fun w => by
    simp only [value, Pi.add_apply]
    rw [show (a + b).1 w = a.1 w + b.1 w from rfl, map_add, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.snd_add]
    rfl

theorem value_mul (a b : oddLine.functions U) (w : openImage U) :
    value (a * b) w = pairMul (value a w) (value b w) := by
  simp only [value, pairMul]
  rw [show (a * b).1 w = a.1 w * b.1 w from rfl, map_mul, TrivSqZeroExt.fst_mul,
    TrivSqZeroExt.snd_mul]
  simp [mul_comm]

theorem value_algebraMap (r : ℝ) (w : openImage U) :
    value (algebraMap ℝ (oddLine.functions U) r) w = (r, 0) := by
  simp only [value]
  rw [show (algebraMap ℝ (oddLine.functions U) r).1 w = algebraMap ℝ _ r from rfl, AlgHom.commutes]
  rfl

theorem value_parity (a : oddLine.functions U) (w : openImage U) :
    value ((oddLine.functions U).parity a) w = ((value a w).1, -(value a w).2) :=
  Prod.ext (dual_involute _).1 (dual_involute _).2

theorem value_restrict (h : U ≤ V) (a : oddLine.functions V) (w : openImage U) :
    value (oddLine.restrict h a) w = value a ⟨w.1, openImage_mono h w.2⟩ :=
  rfl

/-- The sections form a module over the functions by multiplication. -/
@[instance_reducible]
def sectionModule (U : Opens oddLine.space) : Module (oddLine.functions U) (Section U) where
  smul a x := fun w => pairMul (value a w) (x w)
  one_smul x := funext fun w => by
    show pairMul (value 1 w) (x w) = x w
    rw [value_one]
    simp [pairMul]
  mul_smul a b x := funext fun w => by
    show pairMul (value (a * b) w) (x w) = pairMul (value a w) (pairMul (value b w) (x w))
    rw [value_mul]
    simp only [pairMul, Prod.mk.injEq]
    constructor <;> ring
  smul_zero a := funext fun w => by
    show pairMul (value a w) 0 = 0
    simp [pairMul]
  smul_add a x y := funext fun w => by
    show pairMul (value a w) (x w + y w) = pairMul (value a w) (x w) + pairMul (value a w) (y w)
    simp only [pairMul, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> ring
  add_smul a b x := funext fun w => by
    show pairMul (value (a + b) w) (x w) = pairMul (value a w) (x w) + pairMul (value b w) (x w)
    simp only [value_add, Pi.add_apply, pairMul, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk,
      Prod.mk.injEq]
    constructor <;> ring
  zero_smul x := funext fun w => by
    show pairMul (value (0 : oddLine.functions U) w) (x w) = 0
    rw [← map_zero (algebraMap ℝ (oddLine.functions U)), value_algebraMap]
    simp [pairMul]

theorem sectionModule_smul (a : oddLine.functions U) (x : Section U) (w : openImage U) :
    letI := sectionModule U
    (a • x) w = pairMul (value a w) (x w) :=
  rfl

theorem isScalarTower_section (U : Opens oddLine.space) :
    letI := sectionModule U
    IsScalarTower ℝ (oddLine.functions U) (Section U) := by
  let _ := sectionModule U
  refine ⟨fun r a x => funext fun w => ?_⟩
  show pairMul (value (r • a) w) (x w) = r • pairMul (value a w) (x w)
  rw [Algebra.smul_def, value_mul, value_algebraMap]
  simp only [pairMul, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  constructor <;> ring

/-- The grading of the family with an even generator. -/
def evenSign (U : Opens oddLine.space) : Section U →ₗ[ℝ] Section U where
  toFun x w := ((x w).1, -(x w).2)
  map_add' x y := funext fun w => Prod.ext rfl (by simp [add_comm])
  map_smul' r x := funext fun w => by simp

/-- The grading of the family with an odd generator. -/
def oddSign (U : Opens oddLine.space) : Section U →ₗ[ℝ] Section U :=
  -evenSign U

theorem evenSign_evenSign (x : Section U) : evenSign U (evenSign U x) = x :=
  funext fun _ => Prod.ext rfl (neg_neg _)

theorem oddSign_oddSign (x : Section U) : oddSign U (oddSign U x) = x := by
  simp [oddSign, evenSign_evenSign]

theorem evenSign_smul (a : oddLine.functions U) (x : Section U) :
    letI := sectionModule U
    evenSign U (a • x) = (oddLine.functions U).parity a • evenSign U x := by
  funext w
  show ((pairMul (value a w) (x w)).1, -(pairMul (value a w) (x w)).2) =
    pairMul (value ((oddLine.functions U).parity a) w) ((x w).1, -(x w).2)
  rw [value_parity]
  exact Prod.ext rfl (by simp only [pairMul]; ring)

theorem oddSign_smul (a : oddLine.functions U) (x : Section U) :
    letI := sectionModule U
    oddSign U (a • x) = (oddLine.functions U).parity a • oddSign U x := by
  let _ := sectionModule U
  simp only [oddSign, LinearMap.neg_apply, smul_neg, evenSign_smul]

theorem continuous_evenSign (U : Opens oddLine.space) : Continuous (evenSign U) :=
  continuous_pi fun w => (continuous_fst.comp (continuous_apply w)).prodMk
    (continuous_snd.comp (continuous_apply w)).neg

theorem continuous_oddSign (U : Opens oddLine.space) : Continuous (oddSign U) :=
  (continuous_evenSign U).neg

variable {M : Type} [AddCommGroup M] [Module ℝ M] [TopologicalSpace M]

/-- The restriction of sections with values in a vector space. -/
def sectionRestrict (h : U ≤ V) : (openImage V → M) →ₗ[ℝ] (openImage U → M) where
  toFun x w := x ⟨w.1, openImage_mono h w.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem continuous_sectionRestrict (h : U ≤ V) :
    Continuous (sectionRestrict h : (openImage V → M) → openImage U → M) :=
  continuous_pi fun _ => continuous_apply _

theorem exists_mem_openImage {ι : Type} (W : ι → Opens oddLine.space) (w : openImage (iSup W)) :
    ∃ i, w.1 ∈ openImage (W i) := by
  obtain ⟨v, hv, hvw⟩ := w.2
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hv
  exact ⟨i, v, hi, hvw⟩

theorem mem_openImage_inf {a : EuclideanSpace ℝ (Fin 0)} (h₁ : a ∈ openImage U)
    (h₂ : a ∈ openImage V) : a ∈ openImage (U ⊓ V) := by
  obtain ⟨v, hv, hva⟩ := h₁
  obtain ⟨v', hv', hva'⟩ := h₂
  obtain rfl := Subtype.ext (hva.trans hva'.symm)
  exact ⟨v, ⟨hv, hv'⟩, hva⟩

omit [TopologicalSpace M] in
theorem glue_section {ι : Type} (W : ι → Opens oddLine.space) (x : ∀ i, openImage (W i) → M)
    (hx : ∀ i j, sectionRestrict (inf_le_left : W i ⊓ W j ≤ W i) (x i) =
      sectionRestrict (inf_le_right : W i ⊓ W j ≤ W j) (x j)) :
    ∃! y : openImage (iSup W) → M, ∀ i, sectionRestrict (le_iSup W i) y = x i := by
  choose c hc using exists_mem_openImage W
  refine ⟨fun w => x (c w) ⟨w.1, hc w⟩, fun i => funext fun w => ?_,
    fun y hy => funext fun w => ?_⟩
  · exact congrFun (hx _ i) ⟨w.1, mem_openImage_inf (hc _) w.2⟩
  · exact congrFun (hy (c w)) ⟨w.1, hc w⟩

theorem isInducing_section {ι : Type} (W : ι → Opens oddLine.space) :
    Topology.IsInducing fun (y : openImage (iSup W) → M) i =>
      sectionRestrict (le_iSup W i) y := by
  choose c hc using exists_mem_openImage W
  refine Topology.IsInducing.of_comp
    (g := fun (x : ∀ i, openImage (W i) → M) w => x (c w) ⟨w.1, hc w⟩)
    (continuous_pi fun i => continuous_sectionRestrict _) ?_ Topology.IsInducing.id
  exact continuous_pi fun w => (continuous_apply _).comp (continuous_apply _)

theorem continuous_value {τ : TopologicalSpace (oddLine.functions U)}
    (h : ∀ (w : openImage U) s, @Continuous _ _ τ _
      fun a : oddLine.functions U => (grassmannBasis 1).repr (a.1 w) s) (w : openImage U) :
    @Continuous _ _ τ _ fun a : oddLine.functions U => value a w := by
  have e : ∀ (a : oddLine.functions U), value a w =
      ∑ s, (grassmannBasis 1).repr (a.1 w) s •
        ((dual (grassmannBasis 1 s)).fst, (dual (grassmannBasis 1 s)).snd) := fun a => by
    simp only [value]
    conv_lhs => rw [← (grassmannBasis 1).sum_repr (a.1 w)]
    simp only [map_sum, map_smul, TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum,
      TrivSqZeroExt.fst_smul, TrivSqZeroExt.snd_smul, Prod.smul_mk]
    exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
  simp only [e]
  exact continuous_finsetSum _ fun s _ => (h w s).smul continuous_const

theorem continuous_smul_section {τ : TopologicalSpace (oddLine.functions U)}
    (h : ∀ (w : openImage U) s, @Continuous _ _ τ _
      fun a : oddLine.functions U => (grassmannBasis 1).repr (a.1 w) s) :
    letI := sectionModule U
    @Continuous _ _ (@instTopologicalSpaceProd _ _ τ inferInstance) _
      fun p : oddLine.functions U × Section U => p.1 • p.2 := by
  refine continuous_pi fun w => ?_
  have hv := continuous_value h w
  show Continuous fun p : oddLine.functions U × Section U => pairMul (value p.1 w) (p.2 w)
  have h1 : @Continuous _ _ (@instTopologicalSpaceProd _ _ τ inferInstance) _
      fun p : oddLine.functions U × Section U => value p.1 w := hv.comp continuous_fst
  have h2 : @Continuous _ _ (@instTopologicalSpaceProd _ _ τ inferInstance) _
      fun p : oddLine.functions U × Section U => p.2 w :=
    (continuous_apply w).comp continuous_snd
  exact (h1.fst.mul h2.fst).prodMk ((h1.fst.mul h2.snd).add (h1.snd.mul h2.fst))

variable {p q : ℕ}

/-- The chart of a superdomain `ℝ^{p|q}` on the whole space. -/
def topChart : (⊤ : Opens (superDomain p q ⊤).space) ≃ₜ
    (⊤ : Opens (EuclideanSpace ℝ (Fin p))) where
  toFun x := x.1
  invFun w := ⟨w, trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem openImage_chartPreimage (W : Opens (EuclideanSpace ℝ (Fin p))) :
    openImage (chartPreimage topChart W : Opens (superDomain p q ⊤).space) = W := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨w, ⟨v, hv, rfl⟩, rfl⟩; exact hv
  · intro y hy; exact ⟨⟨y, trivial⟩, ⟨⟨⟨y, trivial⟩, trivial⟩, hy, rfl⟩, rfl⟩

theorem chartPreimage_openImage (U : Opens (superDomain p q ⊤).space) :
    chartPreimage topChart (openImage U) = U := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨p, ⟨v, hv, hvp⟩, rfl⟩
    exact (Subtype.ext hvp : v = p.1) ▸ hv
  · intro v hv; exact ⟨⟨v, trivial⟩, ⟨v, hv, rfl⟩, rfl⟩

/-- The functions over the chart are the functions of the coordinates. -/
def topTriv (W : Opens (EuclideanSpace ℝ (Fin p))) :
    (superDomain p q ⊤).functions (chartPreimage topChart W) ≃ₐ[ℝ] grassmannFunctions p q W :=
  AlgEquiv.ofAlgHom (domainRestrict (openImage_chartPreimage W).ge).toAlgHom
    (domainRestrict (openImage_chartPreimage W).le).toAlgHom rfl rfl

theorem topTriv_parity (W : Opens (EuclideanSpace ℝ (Fin p)))
    (a : (superDomain p q ⊤).functions (chartPreimage topChart W)) :
    (topTriv W (((superDomain p q ⊤).functions _).parity a)).1 = grassmannParity (topTriv W a).1 :=
  rfl

theorem topTriv_restrict {W W' : Opens (EuclideanSpace ℝ (Fin p))} (h : W ≤ W')
    (a : (superDomain p q ⊤).functions (chartPreimage topChart W')) (x : W) :
    (topTriv W ((superDomain p q ⊤).restrict (chartPreimage_mono topChart h) a)).1 x =
      (topTriv W' a).1 ⟨x.1, h x.2⟩ :=
  rfl

theorem topTriv_apply (U : Opens (superDomain p q ⊤).space) (a : (superDomain p q ⊤).functions U) (w : openImage U) :
    (topTriv (openImage U)
      ((superDomain p q ⊤).restrict (chartPreimage_openImage U).le a)).1 ⟨w.1, w.2⟩ = a.1 w :=
  rfl

/-- The odd generator, as a function on an open set. -/
def odd (U : Opens oddLine.space) : oddLine.functions U :=
  ⟨fun _ => ExteriorAlgebra.ι ℝ (Pi.single 0 1), fun _ => contMDiff_const⟩

theorem parity_odd (U : Opens oddLine.space) : (oddLine.functions U).parity (odd U) = -odd U :=
  Subtype.ext (funext fun _ => CliffordAlgebra.involute_ι _)

theorem value_odd (w : openImage U) : value (odd U) w = (0, 1) := by
  simp [value, odd, dual_ι]

/-- The module of sections of a vector space on which the odd generator acts by an operator of
square zero. -/
@[instance_reducible]
def fibreModule (N : M →ₗ[ℝ] M) (hN : ∀ m, N (N m) = 0) (U : Opens oddLine.space) :
    Module (oddLine.functions U) (openImage U → M) where
  smul a x := fun w => (value a w).1 • x w + (value a w).2 • N (x w)
  one_smul x := funext fun w => by
    show (value 1 w).1 • x w + (value 1 w).2 • N (x w) = x w
    simp [value_one]
  mul_smul a b x := funext fun w => by
    show (value (a * b) w).1 • x w + (value (a * b) w).2 • N (x w) =
      (value a w).1 • ((value b w).1 • x w + (value b w).2 • N (x w)) +
        (value a w).2 • N ((value b w).1 • x w + (value b w).2 • N (x w))
    simp only [value_mul, pairMul, map_add, map_smul, hN]
    module
  smul_zero a := funext fun w => by
    show (value a w).1 • (0 : M) + (value a w).2 • N 0 = 0
    simp
  smul_add a x y := funext fun w => by
    show (value a w).1 • (x w + y w) + (value a w).2 • N (x w + y w) =
      ((value a w).1 • x w + (value a w).2 • N (x w)) +
        ((value a w).1 • y w + (value a w).2 • N (y w))
    simp only [map_add]
    module
  add_smul a b x := funext fun w => by
    show (value (a + b) w).1 • x w + (value (a + b) w).2 • N (x w) =
      ((value a w).1 • x w + (value a w).2 • N (x w)) +
        ((value b w).1 • x w + (value b w).2 • N (x w))
    simp only [value_add, Pi.add_apply, Prod.fst_add, Prod.snd_add]
    module
  zero_smul x := funext fun w => by
    show (value (0 : oddLine.functions U) w).1 • x w + (value 0 w).2 • N (x w) = 0
    rw [← map_zero (algebraMap ℝ (oddLine.functions U)), value_algebraMap]
    simp

omit [TopologicalSpace M] in
theorem isScalarTower_fibre (N : M →ₗ[ℝ] M) (hN : ∀ m, N (N m) = 0) (U : Opens oddLine.space) :
    letI := fibreModule N hN U
    IsScalarTower ℝ (oddLine.functions U) (openImage U → M) := by
  let _ := fibreModule N hN U
  refine ⟨fun r a x => funext fun w => ?_⟩
  show (value (r • a) w).1 • x w + (value (r • a) w).2 • N (x w) =
    r • ((value a w).1 • x w + (value a w).2 • N (x w))
  rw [Algebra.smul_def, value_mul, value_algebraMap]
  simp only [pairMul, zero_mul, add_zero]
  module

/-- A linear form on real sequences with value one at every unit sequence. -/
theorem exists_form_one : ∃ f : (ℕ → ℝ) →ₗ[ℝ] ℝ, ∀ n, f (Pi.single n 1) = 1 := by
  obtain ⟨g, hg⟩ := (Finsupp.lcoeFun : (ℕ →₀ ℝ) →ₗ[ℝ] ℕ → ℝ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 DFunLike.coe_injective)
  refine ⟨(Finsupp.linearCombination ℝ fun _ => (1 : ℝ)).comp g, fun n => ?_⟩
  have h : g (Pi.single n 1) = Finsupp.single n 1 := by
    rw [← Finsupp.single_eq_pi_single]
    exact DFunLike.congr_fun hg (Finsupp.single n 1)
  simp [h]

/-- The unit sequences tend to zero coordinatewise. -/
theorem tendsto_single_zero :
    Filter.Tendsto (fun n => (Pi.single n 1 : ℕ → ℝ)) Filter.atTop (nhds 0) :=
  tendsto_pi_nhds.2 fun m => tendsto_const_nhds.congr' <|
    (Filter.eventually_gt_atTop m).mono fun _ hn =>
      (Pi.single_eq_of_ne (M := fun _ : ℕ => ℝ) (ne_of_lt hn) (1 : ℝ)).symm

/-- The one point of the odd line, as a point of the image of the whole space. -/
def origin : openImage (⊤ : Opens oddLine.space) :=
  ⟨0, ⟨0, trivial⟩, trivial, rfl⟩

end Supermanifold.OddPointFamily

end
