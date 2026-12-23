/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.CrossingCharts
import Canon.Lemmas.OblomkovRozansky.PushInvariantForms
import Canon.Lemmas.OblomkovRozansky.SectionRetraction
import Canon.Lemmas.OblomkovRozansky.SliceExactness

/-!
# The functions on the charts of a fibre, as spaces with the middle copy of `B`

A stable closed subset `F` of the points with `u'` in the parabolic of two strands and `Y₂ = 0` is
covered by two principal opens stable under the middle copy of `B`. The functions on them that `GL n`
fixes are those on the slice `g₁ = 1`. There, and on the intersection of the two, the
Chevalley–Eilenberg cochains of positive degree of the unipotent radical of the middle copy are
exact.

## Main definitions

* `OblomkovRozansky.chartSpace`: the slice of `F` with some of the bottom entries inverted.
* `OblomkovRozansky.chartFraction`: a fraction on it.

## Main results

* `OblomkovRozansky.exists_ce_eq_chartSpace`: exactness in positive degrees on a chart.
-/

noncomputable section

open Matrix MatrixFactorization

namespace OblomkovRozansky

variable {n : ℕ} {j : Fin (n - 1)}

/-- Translation by the middle copy of `B` is a regular map to the invariant functions. -/
theorem middle_translate_mem {G : (configurationSpace n 3).Point → ℂ}
    (hG : G ∈ (configurationSpace n 3).leftInvariants) :
    ∀ h : EquivGroup Unit n 1, (fun z => G (middleHom n h • z)) ∈
      Subalgebra.toSubmodule (configurationSpace n 3).leftInvariants := fun h => by
  obtain ⟨hreg, hinv⟩ := BorelSpace.mem_leftInvariants.1 hG
  refine BorelSpace.mem_leftInvariants.2
    ⟨section_mem_of_mem_prodRing ((configurationSpace n 3).regular_smul G hreg) (middleHom n h),
      fun g z => ?_⟩
  have hcomm : middleHom n h * ((g, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 3) =
      ((g, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 3) * middleHom n h := by
    simp [middleHom_apply, middleBorel]
  rw [← SemigroupAction.mul_smul, hcomm, SemigroupAction.mul_smul, hinv]

/-- A regular function of the group, along the middle copy. -/
theorem comp_middleHom_mem {a : EquivGroup (GL (Fin n) ℂ) n 3 → ℂ}
    (ha : a ∈ equivGroupRing (LinearAlgebraicGroup.regularFunctions (Fin n) ℂ) n 3) :
    (fun h => a (middleHom n h)) ∈ equivGroupRing unitFunctions n 1 := by
  set E := equivGroupRing unitFunctions n 1
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨b, -, rfl⟩ | ⟨⟨k, p, q⟩, rfl⟩) | ⟨⟨k, p⟩, rfl⟩) | hx
    · exact E.algebraMap_mem (b 1)
    · by_cases hk : k = 1
      · subst hk
        refine Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(0, p, q), funext fun h => ?_⟩)))
        simp [middleHom_apply, middleBorel]
      · convert E.algebraMap_mem ((1 : Matrix (Fin n) (Fin n) ℂ) p q) using 1
        funext h
        simp [middleHom_apply, middleBorel, hk, Pi.algebraMap_apply]
    · by_cases hk : k = 1
      · subst hk
        refine Algebra.subset_adjoin (Or.inl (Or.inr ⟨(0, p), funext fun h => ?_⟩))
        simp [middleHom_apply, middleBorel]
      · convert E.one_mem using 1
        funext h
        simp [middleHom_apply, middleBorel, hk]
    · rcases hx with rfl | rfl | rfl | rfl <;>
        · convert E.one_mem using 1
          funext h
          simp [middleHom_apply, middleBorel]
  | algebraMap c => exact E.algebraMap_mem c
  | add x y _ _ hx hy => exact E.add_mem hx hy
  | mul x y _ _ hx hy => exact E.mul_mem hx hy

/-- Translation by the middle copy depends regularly on the group. -/
theorem middle_translate_mem_regularMaps {G : (configurationSpace n 3).Point → ℂ}
    (hG : G ∈ (configurationSpace n 3).leftInvariants) :
    (fun h => (⟨fun z => G (middleHom n h • z), middle_translate_mem hG h⟩ :
        Subalgebra.toSubmodule (configurationSpace n 3).leftInvariants)) ∈
      regularMaps (equivGroupRing unitFunctions n 1)
        (Subalgebra.toSubmodule (configurationSpace n 3).leftInvariants) :=
  codRestrict_mem_regularMaps
    (comp_mem_regularMaps (middleHom n) (fun _ ha => comp_middleHom_mem ha)
    (curry_mem_regularMaps ((configurationSpace n 3).regular_smul G
      (BorelSpace.mem_leftInvariants.1 hG).1))) _

variable (j) in
/-- The product of some of the bottom entries. -/
def chartProduct (S : Finset (Fin 2)) (z : (configurationSpace n 3).Point) : ℂ :=
  ∏ c ∈ S, chartScalar j c z

theorem chartProduct_mem (S : Finset (Fin 2)) :
    chartProduct j S ∈ (configurationSpace n 3).leftInvariants := by
  convert Subalgebra.prod_mem _ (t := S) fun c _ => chartScalar_mem j c using 1
  funext z
  simp [chartProduct, Finset.prod_apply]

/-- The middle copy scales the products of bottom entries. -/
theorem chartProduct_middle_smul {z : (configurationSpace n 3).Point} (hz : z ∈ fibreAmbient j)
    (b : borelSubgroup n) (S : Finset (Fin 2)) :
    chartProduct j S (middleBorel b • z) =
      (b : GL (Fin n) ℂ).val (rightStrand j) (rightStrand j) ^ S.card * chartProduct j S z := by
  simp [chartProduct, chartScalar_middle_smul hz, Finset.prod_mul_distrib]

variable {F : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 3) (configurationSpace n 3).Point}
  (hF : F ≤ fibreAmbient j) (S : Finset (Fin 2))

variable (j F) in
/-- The points of `F` with `g₁ = 1` where the bottom entries in `S` do not vanish. -/
abbrev ChartPoints : Type :=
  {z : (configurationSpace n 3).Point // z ∈ F ∧ chartProduct j S z ≠ 0 ∧ ConfigPoint.g z 0 = 1}

variable (j F) in
/-- The fractions of invariant functions by the bottom entries in `S`. -/
def chartRing : Subalgebra ℂ (ChartPoints j F S → ℂ) where
  carrier := {f | ∃ (N : ℕ) (G : (configurationSpace n 3).leftInvariants),
    ∀ z, f z * chartProduct j S z.1 ^ N = G.1 z.1}
  mul_mem' := fun {f g} ⟨N, G, hG⟩ ⟨M, H, hH⟩ => ⟨N + M, G * H, fun z => by
    show f z * g z * _ = G.1 z.1 * H.1 z.1
    rw [← hG, ← hH, pow_add]
    ring⟩
  add_mem' := fun {f g} ⟨N, G, hG⟩ ⟨M, H, hH⟩ => ⟨N + M,
    G * ⟨_, chartProduct_mem S⟩ ^ M + H * ⟨_, chartProduct_mem S⟩ ^ N, fun z => by
      show (f z + g z) * _ = G.1 z.1 * chartProduct j S z.1 ^ M + H.1 z.1 * chartProduct j S z.1 ^ N
      rw [← hG, ← hH, pow_add]
      ring⟩
  algebraMap_mem' c := ⟨0, algebraMap ℂ _ c, fun z => by simp⟩

variable (j F) in
/-- The fraction of an invariant function by a power of the bottom entries in `S`. -/
def chartFraction (N : ℕ) :
    Subalgebra.toSubmodule (configurationSpace n 3).leftInvariants →ₗ[ℂ]
      Subalgebra.toSubmodule (chartRing j F S) where
  toFun G := ⟨fun z => G.1 z.1 / chartProduct j S z.1 ^ N,
    N, ⟨G.1, G.2⟩, fun z => div_mul_cancel₀ _ (pow_ne_zero _ z.2.2.1)⟩
  map_add' _ _ := Subtype.ext (funext fun _ => add_div _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => mul_div_assoc _ _ _)

include hF in
/-- The middle copy preserves the points of a chart. -/
theorem middle_smul_mem_chartPoints (h : EquivGroup Unit n 1) (z : ChartPoints j F S) :
    middleHom n h • z.1 ∈ F ∧ chartProduct j S (middleHom n h • z.1) ≠ 0 ∧
      ConfigPoint.g (middleHom n h • z.1) 0 = 1 := by
  refine ⟨F.smul_mem _ z.2.1, ?_, ?_⟩
  · rw [middleHom_apply, chartProduct_middle_smul (hF z.2.1)]
    exact mul_ne_zero (pow_ne_zero _ (left_ne_zero_of_mul_eq_one (borel_diag_mul_inv _ _))) z.2.2.1
  · show (middleHom n h).1 * ConfigPoint.g z.1 0 * ((middleHom n h).2.1 0 : GL (Fin n) ℂ)⁻¹ = 1
    simp [z.2.2.2, middleHom_apply, middleBorel]

/-- The action of the middle copy on the points of a chart. -/
@[reducible] def chartAction : MulAction (EquivGroup Unit n 1) (ChartPoints j F S) where
  smul h z := ⟨middleHom n h • z.1, middle_smul_mem_chartPoints hF S h z⟩
  one_smul z := Subtype.ext (show middleHom n 1 • z.1 = z.1 by rw [map_one, one_smul])
  mul_smul g h z := Subtype.ext (show middleHom n (g * h) • z.1 = _ by
    rw [map_mul, SemigroupAction.mul_smul]; rfl)

include hF in
theorem chartRing_smul {f : ChartPoints j F S → ℂ} (hf : f ∈ chartRing j F S) :
    (fun p : EquivGroup Unit n 1 × ChartPoints j F S =>
        f ⟨middleHom n p.1 • p.2.1, middle_smul_mem_chartPoints hF S p.1 p.2⟩) ∈
      prodRing (equivGroupRing unitFunctions n 1) (chartRing j F S) := by
  obtain ⟨N, G, hG⟩ := hf
  set E := equivGroupRing unitFunctions n 1
  have hd : (fun h : EquivGroup Unit n 1 =>
      ((h.2.1 0 : GL (Fin n) ℂ).val (rightStrand j) (rightStrand j))⁻¹ ^ (S.card * N)) ∈ E := by
    convert Subalgebra.pow_mem E (Algebra.subset_adjoin (Or.inl (Or.inr ⟨(0, rightStrand j), rfl⟩)))
      (S.card * N) using 1
    rfl
  have hu : (fun h => chartFraction j F S N ⟨_, middle_translate_mem G.2 h⟩) ∈
      regularMaps E (Subalgebra.toSubmodule (chartRing j F S)) :=
    linearMap_comp_mem_regularMaps _ (middle_translate_mem_regularMaps G.2)
  have hP : (fun p : EquivGroup Unit n 1 × ChartPoints j F S =>
      (chartFraction j F S N ⟨_, middle_translate_mem G.2 p.1⟩).1 p.2) ∈
      prodRing E (chartRing j F S) :=
    regularMaps_induction (P := fun u => (fun p : EquivGroup Unit n 1 × ChartPoints j F S =>
        (u p.1).1 p.2) ∈ prodRing E (chartRing j F S)) hu
      (fun a ha v => Subalgebra.mul_mem _ (fst_mem_prodRing (R' := chartRing j F S) ha)
        (snd_mem_prodRing (b := v.1) v.2))
      fun _ _ h h' => Subalgebra.add_mem _ h h'
  convert Subalgebra.mul_mem _ (fst_mem_prodRing (R' := chartRing j F S) hd) hP using 1
  funext p
  set b := p.1.2.1 0
  set y : ChartPoints j F S := ⟨middleHom n p.1 • p.2.1, middle_smul_mem_chartPoints hF S p.1 p.2⟩
  have hb : (b : GL (Fin n) ℂ).val (rightStrand j) (rightStrand j) ≠ 0 :=
    left_ne_zero_of_mul_eq_one (borel_diag_mul_inv b _)
  have h := hG y
  rw [show chartProduct j S y.1 = _ from chartProduct_middle_smul (hF p.2.2.1) b S, mul_pow,
    ← pow_mul] at h
  show f y = (_ : ℂ)⁻¹ ^ (S.card * N) * (G.1 y.1 / chartProduct j S p.2.1 ^ N)
  rw [inv_pow, ← h]
  have hb' : (p.1.2.1 0 : GL (Fin n) ℂ).val (rightStrand j) (rightStrand j) ≠ 0 := hb
  simp only [b]
  field_simp [pow_ne_zero N p.2.2.2.1]

variable [hcl : Fact ((configurationSpace n 3).IsClosedLocus F)]

/-- The charts of a closed subset are affine varieties. -/
theorem isCoordinateRing_chartRing : IsCoordinateRing (chartRing j F S) := by
  have key : chartRing j F S = Algebra.adjoin ℂ ((fun a (z : ChartPoints j F S) => a z.1) ''
      ((configurationSpace n 3).ring : Set ((configurationSpace n 3).Point → ℂ)) ∪
        {fun z => (chartProduct j S z.1)⁻¹}) := by
    refine le_antisymm (fun f hf => ?_) (Algebra.adjoin_le ?_)
    · obtain ⟨N, G, hG⟩ := hf
      have e : f = (fun z => G.1 z.1) * (fun z => (chartProduct j S z.1)⁻¹) ^ N := funext fun z => by
        rw [Pi.mul_apply, Pi.pow_apply, inv_pow, ← hG z,
          mul_inv_cancel_right₀ (pow_ne_zero _ z.2.2.1)]
      rw [e]
      refine mul_mem ?_ (pow_mem ?_ N)
      · exact Algebra.subset_adjoin (Or.inl ⟨G.1, G.2.1, rfl⟩)
      · exact Algebra.subset_adjoin (Or.inr rfl)
    · rintro _ (⟨a, ha, rfl⟩ | rfl)
      · refine ⟨0, (coordinateSection 0).retraction ⟨a, ha⟩, fun z => ?_⟩
        have h : (coordinateSection 0).frameInv z.1 = 1 :=
          Prod.ext (inv_eq_one.2 z.2.2.2) rfl
        simp [h]
      · exact ⟨1, 1, fun z => by simpa using inv_mul_cancel₀ z.2.2.1⟩
  rw [key]
  refine IsCoordinateRing.adjoin_union (configurationSpace n 3).variety
    (fun z : ChartPoints j F S => z.1) (Set.finite_singleton _)
    (fun z z' h _ => Subtype.ext h) fun χ z hz => ?_
  have h0 {a : (configurationSpace n 3).Point → ℂ} (ha : a ∈ (configurationSpace n 3).ring)
      (h : ∀ y : ChartPoints j F S, a y.1 = 0) : a z = 0 :=
    (hz a ha).symm.trans ((congrArg χ (Subtype.ext (funext h))).trans (map_zero χ))
  have hmul : chartProduct j S z * χ ⟨_, Algebra.subset_adjoin (Or.inr rfl)⟩ = 1 := by
    rw [← hz _ (chartProduct_mem S).1, ← map_mul]
    exact (congrArg χ (Subtype.ext (funext fun y => mul_inv_cancel₀ y.2.2.1))).trans (map_one χ)
  refine ⟨⟨z, hcl.out z fun a ha h => h0 ha fun y => h y.1 y.2.1, left_ne_zero_of_mul_eq_one hmul,
    Units.ext (Matrix.ext fun i k => sub_eq_zero.1 (h0 (a := fun z =>
      (ConfigPoint.g z 0).val i k - (1 : Matrix (Fin n) (Fin n) ℂ) i k)
        (sub_mem (g_mem_configRing 0 i k) (Subalgebra.algebraMap_mem _ _))
          fun y => by simp [y.2.2.2]))⟩, rfl, ?_⟩
  rintro _ rfl
  exact eq_inv_of_mul_eq_one_right hmul

/-- **A chart of `F` as a space with the middle copy of `B`.** -/
def chartSpace : BorelSpace Unit unitFunctions n 1 where
  Point := ChartPoints j F S
  action := chartAction hF S
  ring := chartRing j F S
  variety := isCoordinateRing_chartRing S
  regular_inv _ := fun ha => ha
  regular_smul _ ha := chartRing_smul hF S ha

/-- Each point of `F` has a translate under `GL n` on the slice. -/
theorem exists_chartPoint {z : (configurationSpace n 3).Point} (hz : z ∈ F) :
    ∃ (g : GL (Fin n) ℂ) (w : (chartSpace hF ∅).Point),
      w.1 = ((g, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 3) • z :=
  ⟨(ConfigPoint.g z 0)⁻¹, ⟨_, F.smul_mem _ hz, by simp [chartProduct], by
    show (ConfigPoint.g z 0)⁻¹ * ConfigPoint.g z 0 * (1 : GL (Fin n) ℂ)⁻¹ = 1
    simp⟩, rfl⟩

/-- An element of the Borel subgroup as one of the group of a single copy. -/
abbrev singleBorel (b : borelSubgroup n) : EquivGroup Unit n 1 :=
  ((), fun _ => b, 1)

theorem coe_singleBorel_smul (b : borelSubgroup n) (z : (chartSpace hF S).Point) :
    (singleBorel b • z).1 = middleBorel b • z.1 :=
  rfl

theorem coe_rootSubgroup_smul (a : Root n 1) (t : ℂ) (z : (chartSpace hF S).Point) :
    (rootSubgroup (G := Unit) a t • z).1 =
      middleBorel (borelTransvection a.row a.col a.row_lt_col t) • z.1 := by
  show middleBorel ((rootSubgroup (G := Unit) a t).2.1 0) • z.1 = _
  rw [show (0 : Fin 1) = a.copy from Subsingleton.elim _ _]
  simp [rootSubgroup]

/-- The restriction of invariant functions to a chart. -/
def chartRestrict : (configurationSpace n 3).leftInvariants →ₐ[ℂ] (chartSpace hF S).ring :=
  AlgHom.mk' { toFun := fun G => ⟨fun z => G.1 z.1, 0, G, fun z => by simp⟩
               map_one' := rfl
               map_mul' := fun _ _ => rfl
               map_zero' := rfl
               map_add' := fun _ _ => rfl } fun _ _ => rfl

/-- The inverse of a bottom entry on a chart. -/
def chartInv {c : Fin 2} (hc : c ∈ S) : (chartSpace hF S).ring :=
  ⟨fun z => (chartScalar j c z.1)⁻¹, 1, ⟨_, chartProduct_mem (j := j) (S.erase c)⟩, fun z => by
    show _ * chartProduct j S z.1 ^ 1 = chartProduct j (S.erase c) z.1
    have h := z.2.2.1
    simp only [chartProduct, pow_one, ← Finset.mul_prod_erase S _ hc] at h ⊢
    rw [inv_mul_cancel_left₀ (left_ne_zero_of_mul h)]⟩

theorem chartScalar_ne_zero {c : Fin 2} (hc : c ∈ S) (z : (chartSpace hF S).Point) :
    chartScalar j c z.1 ≠ 0 := fun h => z.2.2.1 (Finset.prod_eq_zero hc h)

/-- The coordinate of a chart. -/
def chartRatioFraction {c : Fin 2} (hc : c ∈ S) : (chartSpace hF S).ring :=
  chartRestrict hF S ⟨_, chartScalar_mem j c.rev⟩ * chartInv hF S hc

theorem coe_chartRatioFraction {c : Fin 2} (hc : c ∈ S) (z : (chartSpace hF S).Point) :
    (chartRatioFraction hF S hc).1 z = chartRatio j c z.1 :=
  (div_eq_mul_inv _ _).symm

/-- The matrix `u'` on a chart. -/
def chartTransition : Matrix (Fin n) (Fin n) (chartSpace hF S).ring :=
  fun k l => chartRestrict hF S ⟨_, rightTransition_mem k l⟩

/-- The frame of a chart as a matrix of fractions. -/
def frameMatrix {c : Fin 2} (hc : c ∈ S) : Matrix (Fin n) (Fin n) (chartSpace hF S).ring :=
  fun k l =>
    if l = rightStrand j then chartTransition hF S k (![rightStrand j, leftStrand j] c)
    else if l = leftStrand j then
      (if c = 0 then chartTransition hF S k (leftStrand j) -
          chartRatioFraction hF S hc * chartTransition hF S k (rightStrand j)
        else chartRatioFraction hF S hc * chartTransition hF S k (leftStrand j) -
          chartTransition hF S k (rightStrand j))
    else chartTransition hF S k l

theorem coe_frameMatrix {c : Fin 2} (hc : c ∈ S) (k l : Fin n) (z : (chartSpace hF S).Point) :
    (frameMatrix hF S hc k l).1 z = (chartFrame j c z.1).val k l := by
  rw [chartFrame_apply, ← coe_chartRatioFraction hF S hc z, frameMatrix]
  split_ifs <;> rfl

/-- The middle copy multiplies the frame. -/
theorem chartFrame_middle_smul {z : (configurationSpace n 3).Point} (hz : z ∈ fibreAmbient j)
    (b : borelSubgroup n) (c : Fin 2) :
    chartFrame j c (middleBorel b • z) = (b : GL (Fin n) ℂ) * chartFrame j c z := by
  refine Units.ext ?_
  show rightTransition (middleBorel b • z) * _ = _
  rw [chartRatio_middle_smul hz, rightTransition_middle_smul, Matrix.mul_assoc]
  rfl

theorem det_borelTransvection (i k : Fin n) (h : i < k) (t : ℂ) :
    (borelTransvection i k h t : GL (Fin n) ℂ).val.det = 1 := by
  rw [coe_borelTransvection, det_transvection_of_ne _ _ h.ne]

theorem isUnit_det_frameMatrix {c : Fin 2} (hc : c ∈ S) :
    IsUnit (frameMatrix hF S hc).det := by
  refine IsUnit.of_mul_eq_one (chartRestrict hF S ⟨_, detInv_rightTransition_mem⟩)
    (Subtype.ext (funext fun z => ?_))
  show (frameMatrix hF S hc).det.1 z * ((rightTransition z.1).det)⁻¹ = 1
  have he : (frameMatrix hF S hc).det.1 z = (chartFrame j c z.1).val.det := by
    have := RingHom.map_det ((Pi.evalRingHom (fun _ : (chartSpace hF S).Point => ℂ) z).comp
      (chartSpace hF S).ring.val.toRingHom) (frameMatrix hF S hc)
    refine this.trans (congrArg Matrix.det (Matrix.ext fun k l => ?_))
    exact coe_frameMatrix hF S hc k l z
  rw [he, ← det_chartFrame c z.1]
  exact mul_inv_cancel₀ ((Matrix.isUnit_iff_isUnit_det _).1 (chartFrame j c z.1).isUnit).ne_zero

/-- The diagonal of an elementary unipotent matrix. -/
theorem borelTransvection_apply_self (i k : Fin n) (h : i < k) (t : ℂ) (l : Fin n) :
    (borelTransvection i k h t : GL (Fin n) ℂ).val l l = 1 := by
  rw [coe_borelTransvection, transvection, Matrix.add_apply, one_apply_eq,
    Matrix.single_apply_of_ne, add_zero]
  exact fun e => h.ne (e.1.trans e.2.symm)

/-- A bottom entry is fixed by the root subgroups. -/
theorem chartScalar_rootSubgroup_smul (c : Fin 2) (a : Root n 1) (t : ℂ)
    (z : (chartSpace hF S).Point) :
    chartScalar j c (rootSubgroup (G := Unit) a t • z).1 = chartScalar j c z.1 := by
  rw [coe_rootSubgroup_smul, chartScalar_middle_smul (hF z.2.1), borelTransvection_apply_self,
    one_mul]

/-- **The cochains of positive degree on a chart are exact.** -/
theorem exists_ce_eq_chartSpace {c : Fin 2} (hc : c ∈ S)
    {x : Finset (Root n 1) → (chartSpace hF S).Point → ℂ}
    (hxmem : ∀ T, x T ∈ (chartSpace hF S).ring) (hx₀ : x ∅ = 0)
    (hx : (chartSpace hF S).ce (1 : Representation ℂ (EquivGroup Unit n 1) ℂ) x = 0) :
    ∃ y : Finset (Root n 1) → (chartSpace hF S).Point → ℂ,
      (∀ T, y T ∈ (chartSpace hF S).ring) ∧
      (chartSpace hF S).ce (1 : Representation ℂ (EquivGroup Unit n 1) ℂ) y = x := by
  classical
  set R := (chartSpace hF S).ring
  set γ := frameMatrix hF S hc
  have hu : IsUnit γ.det := isUnit_det_frameMatrix hF S hc
  let _ : Invertible γ := invertibleOfIsUnitDet γ hu
  have hγ : γ.BlockTriangular id := fun k l h => Subtype.ext <| funext fun z => by
    rw [coe_frameMatrix]
    exact chartFrame_mem_borel (hF z.2.1) (chartScalar_ne_zero hF S hc z) h
  let ev : (chartSpace hF S).Point → (R →+* ℂ) := fun z =>
    (Pi.evalRingHom (fun _ : (chartSpace hF S).Point => ℂ) z).comp R.val.toRingHom
  have hinv : ∀ z, (γ⁻¹).map (ev z) = ((chartFrame j c z.1)⁻¹).val := fun z => by
    refine Eq.symm (Units.inv_eq_of_mul_eq_one_right ?_)
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) R => M.map (ev z)) (mul_nonsing_inv γ hu)
    simp only [Matrix.map_mul, Matrix.map_one _ (map_zero (ev z)) (map_one (ev z))] at h
    rwa [show γ.map (ev z) = (chartFrame j c z.1).val from
      Matrix.ext fun k l => coe_frameMatrix hF S hc k l z] at h
  set S₀ : Set R := {f | ∀ (a : Root n 1) (t : ℂ) z,
    f.1 (rootSubgroup (G := Unit) a t • z) = f.1 z}
  set A := Algebra.adjoin ℂ (S₀ ∪ Set.range fun p : Fin n × Fin n => γ⁻¹ p.1 p.2)
  refine exists_ce_eq_of_normaliser γ⁻¹ γ (nonsing_inv_mul γ hu)
    (blockTriangular_inv_of_blockTriangular hγ) (fun b z k l => ?_) (S₀ := S₀) (fun _ hf => hf)
    (eq_top_iff.2 fun f _ => ?_) hxmem hx₀ hx
  · have h₁ := congrFun (congrFun (hinv (singleBorel b • z)) k) l
    rw [coe_singleBorel_smul, chartFrame_middle_smul (hF z.2.1), _root_.mul_inv_rev,
      Units.val_mul, ← hinv z] at h₁
    exact h₁
  · -- generation by the entries and the functions fixed by the root subgroups
    have hS₀ : ∀ g : R, (∀ (a : Root n 1) (t : ℂ) z,
        g.1 (rootSubgroup (G := Unit) a t • z) = g.1 z) → g ∈ A := fun g hg =>
      Algebra.subset_adjoin (Or.inl hg)
    have hinvS : chartInv hF S hc ∈ A := hS₀ _ fun a t z => by
      exact congrArg (·⁻¹) (chartScalar_rootSubgroup_smul hF S c a t z)
    have hγA : ∀ k l, γ k l ∈ A := fun k l => by
      have h : γ = (γ⁻¹)⁻¹ := (nonsing_inv_nonsing_inv γ hu).symm
      rw [h, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul]
      refine A.mul_mem ?_ ?_
      · have hd : Ring.inverse (γ⁻¹).det = γ.det := by
          rw [Matrix.det_nonsing_inv, Ring.inverse_inverse hu]
        rw [hd]
        refine hS₀ _ fun a t z => ?_
        have he : ∀ z, γ.det.1 z = (chartFrame j c z.1).val.det := fun z =>
          (RingHom.map_det (ev z) γ).trans
            (congrArg Matrix.det (Matrix.ext fun k l => coe_frameMatrix hF S hc k l z))
        rw [he, he, coe_rootSubgroup_smul, chartFrame_middle_smul (hF z.2.1), Units.val_mul,
          det_mul, det_borelTransvection, one_mul]
      · rw [Matrix.adjugate_apply, Matrix.det_apply]
        refine A.sum_mem fun σ _ => ?_
        rw [Units.smul_def]
        refine zsmul_mem (A.prod_mem fun p _ => ?_) _
        rw [Matrix.updateRow_apply]
        split_ifs
        · by_cases hp : p = k
          · subst hp
            rw [Pi.single_eq_same]
            exact A.one_mem
          · rw [Pi.single_eq_of_ne hp]
            exact A.zero_mem
        · exact Algebra.subset_adjoin (Or.inr ⟨(_, _), rfl⟩)
    have hγdiag : ∀ i, ∃ w : R, w ∈ A ∧ ∀ z, w.1 z = ((chartFrame j c z.1).val i i)⁻¹ := fun i => by
      refine ⟨γ⁻¹ i i, Algebra.subset_adjoin (Or.inr ⟨(i, i), rfl⟩), fun z => ?_⟩
      have hb : chartFrame j c z.1 ∈ borelSubgroup n :=
        chartFrame_mem_borel (hF z.2.1) (chartScalar_ne_zero hF S hc z)
      refine (congrFun (congrFun (hinv z) i) i).trans (eq_inv_of_mul_eq_one_right ?_)
      exact borel_diag_mul_inv ⟨_, hb⟩ i
    let base : (chartSpace hF S).Point → (configurationSpace n 3).Point := fun z =>
      chartPoint j c ((proj13 n).toMorphism.toFun z.1) (chartRatio j c z.1)
    let elt : (chartSpace hF S).Point → borelSubgroup n := fun z =>
      chartElement c z.1 (hF z.2.1) (chartScalar_ne_zero hF S hc z)
    have hgroup : ∀ a ∈ equivGroupRing unitFunctions n 1,
        ∃ w : R, w ∈ A ∧ ∀ z, w.1 z = a (singleBorel (elt z)) := fun a ha => by
      induction ha using Algebra.adjoin_induction with
      | mem x hx =>
        rcases hx with ((⟨b, -, rfl⟩ | ⟨⟨k, p, q⟩, rfl⟩) | ⟨⟨k, p⟩, rfl⟩) | hx
        · exact ⟨algebraMap ℂ R (b ()), A.algebraMap_mem _, fun z => rfl⟩
        · exact ⟨γ p q, hγA p q, fun z => coe_frameMatrix hF S hc p q z⟩
        · obtain ⟨w, hw, hwz⟩ := hγdiag p
          exact ⟨w, hw, hwz⟩
        · refine ⟨1, A.one_mem, fun z => ?_⟩
          rcases hx with rfl | rfl | rfl | rfl <;> simp
      | algebraMap r => exact ⟨algebraMap ℂ R r, A.algebraMap_mem _, fun z => rfl⟩
      | add a b _ _ iha ihb =>
        obtain ⟨u, hu, hua⟩ := iha
        obtain ⟨w, hw, hwb⟩ := ihb
        exact ⟨u + w, A.add_mem hu hw, fun z => congrArg₂ (· + ·) (hua z) (hwb z)⟩
      | mul a b _ _ iha ihb =>
        obtain ⟨u, hu, hua⟩ := iha
        obtain ⟨w, hw, hwb⟩ := ihb
        exact ⟨u * w, A.mul_mem hu hw, fun z => congrArg₂ (· * ·) (hua z) (hwb z)⟩
    obtain ⟨N, G, hG⟩ := f.2
    suffices hGA : chartRestrict hF S G ∈ A by
      have hprod : ∀ c' : Fin 2, ∀ hc' : c' ∈ S, chartInv hF S hc' ∈ A := fun c' hc' => hS₀ _
        fun a t z => by
        exact congrArg (·⁻¹) (chartScalar_rootSubgroup_smul hF S c' a t z)
      have hfG : f = chartRestrict hF S G *
          (∏ c' ∈ S.attach, chartInv hF S (c := c'.1) c'.2) ^ N := Subtype.ext <| funext fun z => by
        show f.1 z = G.1 z.1 * _
        rw [← hG z]
        simp only [SubmonoidClass.coe_pow, Pi.pow_apply]
        rw [Submonoid.coe_finsetProd, Finset.prod_apply]
        show f.1 z = f.1 z * chartProduct j S z.1 ^ N *
          (∏ c' ∈ S.attach, (chartScalar j c'.1 z.1)⁻¹) ^ N
        rw [Finset.prod_attach S (fun c' => (chartScalar j c' z.1)⁻¹), Finset.prod_inv_distrib,
          inv_pow, mul_assoc, ← chartProduct, mul_inv_cancel₀ (pow_ne_zero _ z.2.2.1), mul_one]
      rw [hfG]
      exact A.mul_mem hGA (A.pow_mem (A.prod_mem fun c' _ => hprod c'.1 c'.2) N)
    have hkey : ∀ u ∈ regularMaps (equivGroupRing unitFunctions n 1)
        (Subalgebra.toSubmodule (configurationSpace n 3).leftInvariants),
        ∃ w : R, w ∈ A ∧ ∀ z, w.1 z = (u (singleBorel (elt z))).1 (base z) := fun u hu => by
      refine regularMaps_induction (P := fun u => ∃ w : R, w ∈ A ∧ ∀ z,
        w.1 z = (u (singleBorel (elt z))).1 (base z)) hu (fun a ha H => ?_) ?_
      · obtain ⟨wa, hwa, hwaz⟩ := hgroup a ha
        obtain ⟨P, hP⟩ := exists_evalChart_eq (j := j) c H.2
        let co : (configurationSpace n 2).leftInvariants → R := fun d => chartRestrict hF S
          ⟨fun z => d.1 ((proj13 n).toMorphism.toFun z),
            (proj13 n).toMorphism.comp_mem_leftInvariants d.2⟩
        refine ⟨wa * ∑ d ∈ P.support, co (P.coeff d) * chartRatioFraction hF S hc ^ d,
          A.mul_mem hwa (A.sum_mem fun d _ => A.mul_mem (hS₀ _ fun a t z => ?_)
            (A.pow_mem (A.mul_mem (hS₀ _ fun a t z => ?_) hinvS) d)), fun z => ?_⟩
        · show (P.coeff d).1 ((proj13 n).toMorphism.toFun (rootSubgroup (G := Unit) a t • z).1) = _
          rw [coe_rootSubgroup_smul, proj13_middle_smul]
          rfl
        · exact chartScalar_rootSubgroup_smul hF S c.rev a t z
        · show wa.1 z * _ = a (singleBorel (elt z)) * H.1 (base z)
          rw [hwaz, hP, evalChart, Polynomial.eval₂_eq_sum, Polynomial.sum]
          simp only [Finset.sum_apply, AddSubmonoidClass.coe_finsetSum]
          refine congrArg _ (Finset.sum_congr rfl fun d _ => ?_)
          show (P.coeff d).1 _ * ((chartRatioFraction hF S hc).1 z) ^ d = _
          rw [coe_chartRatioFraction]
          rfl
      · rintro u v ⟨w₁, h₁, e₁⟩ ⟨w₂, h₂, e₂⟩
        exact ⟨w₁ + w₂, A.add_mem h₁ h₂, fun z => congrArg₂ (· + ·) (e₁ z) (e₂ z)⟩
    obtain ⟨w, hw, hwz⟩ := hkey _ (middle_translate_mem_regularMaps G.2)
    convert hw using 1
    refine Subtype.ext (funext fun z => ?_)
    rw [hwz]
    show G.1 z.1 = G.1 (middleHom n (singleBorel (elt z)) • base z)
    exact congrArg G.1 (eq_smul_chartPoint (hF z.2.1) (chartScalar_ne_zero hF S hc z))

end OblomkovRozansky
