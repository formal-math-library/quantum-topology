/-
The family of odd lines over a point of the super Euclidean line, and maps of the line to `ℝ`.
-/
import Canon.Lemmas.Supergeometry.LineMaps
import Canon.Lemmas.Supergeometry.PointSupermanifold
import Canon.Lemmas.Supergeometry.OddTangentUniversal
import Canon.Lemmas.Supergeometry.OddPathGlobal

/-!
# The odd tangent bundle of the line as the super Euclidean line

A point `(a, η)` of `ℝ^{1|1}` over `T` gives the map `T × ℝ^{0|1} → ℝ` pulling `f` back to
`f(a) + θ f'(a) η`, so that `ΠTℝ` carries the universal point of `ℝ^{1|1}`.  Its even functions
are the smooth functions of the time, whence every map `ℝ^{1|1} → ℝ` is such a function.

## Main definitions

* `Supermanifold.OddPath.ofLinePoint`: the map of a point of `ℝ^{1|1}`.

## Main results

* `Supermanifold.LineWitness.existsUnique_eq_timeMap`: maps `ℝ^{1|1} → ℝ` are smooth functions
  of time.
-/

open TopologicalSpace Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

universe u

namespace Supermanifold

open SuperCommAlgebra (LinePoint)
open Manifold.SuperPoint

/-- The derivative of a smooth function of the line. -/
def lineDeriv : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯ where
  toFun G := ⟨deriv G, contMDiff_iff_contDiff.mpr
    (contDiff_infty_iff_deriv.mp (contMDiff_iff_contDiff.mp G.contMDiff)).2⟩
  map_add' F G := ContMDiffMap.ext fun t => by
    have hd : ∀ F : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯, DifferentiableAt ℝ F t := fun F =>
      (contMDiff_iff_contDiff.mp F.contMDiff).differentiable (by simp) t
    exact deriv_add (hd F) (hd G)
  map_smul' r G := ContMDiffMap.ext fun t => by
    exact deriv_const_smul r ((contMDiff_iff_contDiff.mp G.contMDiff).differentiable (by simp) t)

theorem lineDeriv_apply (G : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯) (t : ℝ) : lineDeriv G t = deriv G t := rfl

theorem lineDeriv_mul (F G : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯) :
    lineDeriv (F * G) = lineDeriv F * G + F * lineDeriv G := ContMDiffMap.ext fun t => by
  have hd : ∀ F : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯, DifferentiableAt ℝ F t := fun F =>
    (contMDiff_iff_contDiff.mp F.contMDiff).differentiable (by simp) t
  exact deriv_mul (hd F) (hd G)

theorem lineDeriv_lineCoord : lineDeriv lineCoord = 1 :=
  ContMDiffMap.ext fun t => deriv_id t

/-- The value of a smooth function at an element of an exterior algebra depends only on its germ
at the body. -/
theorem taylorHom_congr {q : ℕ} (w : ExteriorAlgebra ℝ (Fin q → ℝ))
    {F G : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯} (h : ⇑F =ᶠ[𝓝 (ExteriorAlgebra.algebraMapInv w)] ⇑G) :
    taylorHom w F = taylorHom w G := by
  show taylorEval w F = taylorEval w G
  simp only [taylorEval, taylorSeries]
  congr 3
  funext i
  exact congrArg _ (Filter.EventuallyEq.iteratedDeriv_eq i h)

/-- The body of a function is continuous. -/
theorem continuous_body {S : Supermanifold.{u}} (a : S.functions ⊤) : Continuous (body a) := by
  refine continuous_iff_continuousAt.mpr fun q => ?_
  let U : Opens S.space := chartPreimage (S.chartMap q) (S.chartCoords q ⊤)
  let g := S.chartTriv q _ (S.chartCoords_le q (⊤ : Opens S.space))
    (S.restrict (le_top : U ≤ ⊤) a)
  have hg : Continuous fun z => ExteriorAlgebra.algebraMapInv (g.1 z) := by
    have e : (fun z => ExteriorAlgebra.algebraMapInv (g.1 z)) = fun z =>
        ∑ s, (grassmannBasis S.oddDim).repr (g.1 z) s *
          ExteriorAlgebra.algebraMapInv (grassmannBasis S.oddDim s) := funext fun z => by
      conv_lhs => rw [← (grassmannBasis S.oddDim).sum_repr (g.1 z)]
      rw [map_sum]
      exact Finset.sum_congr rfl fun s _ => (map_smul _ _ _).trans (smul_eq_mul _ _)
    rw [e]
    exact continuous_finsetSum _ fun s _ => (g.2 s).continuous.mul continuous_const
  have e : (S.chartDomain q : Set S.space).domRestrict (body a) = fun z => ExteriorAlgebra.algebraMapInv
      (g.1 (S.chartPoint q (V := ⊤) z.2 trivial)) := funext fun z =>
    (S.algebraMapInv_chartEval a q z.2 (V := ⊤) trivial).symm
  have hp : Continuous fun z : S.chartDomain q => S.chartPoint q (V := ⊤) z.2 trivial :=
    (continuous_subtype_val.comp (S.chartMap q).continuous).subtype_mk _
  have hc : ContinuousOn (body a) (S.chartDomain q) := by
    rw [continuousOn_iff_continuous_domRestrict, e]
    exact hg.comp hp
  exact hc.continuousAt ((S.chartDomain q).2.mem_nhds (S.mem_chartDomain q))

namespace OddPath

variable {T : Supermanifold.{0}} (p : LinePoint (T.functions ⊤)) {V : Opens ℝ}

/-- The body of the time, as a continuous map. -/
def timeBody : C(T.space, ℝ) := ⟨body p.time, continuous_body p.time⟩

/-- A global function with the germ of `f` at a point of its domain. -/
def germExtension (f : C^∞⟮𝓘(ℝ), V; 𝓘(ℝ), ℝ⟯) (y : V) : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯ :=
  (exists_contMDiffMap_eventuallyEq_of_opens f y).choose

theorem germExtension_eventuallyEq (f : C^∞⟮𝓘(ℝ), V; 𝓘(ℝ), ℝ⟯) (y : V) :
    ∀ᶠ z in 𝓝 y, f z = germExtension f y z.1 :=
  (exists_contMDiffMap_eventuallyEq_of_opens f y).choose_spec

/-- Two global functions with the germ of `f` at a point have the same germ there. -/
theorem eventuallyEq_of_germ {f : C^∞⟮𝓘(ℝ), V; 𝓘(ℝ), ℝ⟯} {y : V}
    {F G : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯} (hF : ∀ᶠ z in 𝓝 y, f z = F z.1)
    (hG : ∀ᶠ z in 𝓝 y, f z = G z.1) : ⇑F =ᶠ[𝓝 y.1] ⇑G := by
  rw [EventuallyEq, ← V.isOpenEmbedding'.map_nhds_eq y, eventually_map]
  filter_upwards [hF, hG] with z h₁ h₂ using h₁.symm.trans h₂

/-- The pullbacks of `f` in the local descriptions: functions of the time, and such functions
times the odd coordinate. -/
theorem existsUnique_germValue (D : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯)
    (hD : ∀ (c : ℝ) (F G : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯), ⇑F =ᶠ[𝓝 c] ⇑G → ⇑(D F) =ᶠ[𝓝 c] ⇑(D G))
    (m : T.functions ⊤) (f : C^∞⟮𝓘(ℝ), V; 𝓘(ℝ), ℝ⟯) :
    ∃! b : T.functions (Opens.comap (timeBody p) V), ∀ x₀ q (hq : q ∈ T.chartDomain x₀)
      (hqV : q ∈ Opens.comap (timeBody p) V) (G : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯),
      (∀ᶠ z in 𝓝 (⟨timeBody p q, hqV⟩ : V), f z = G z.1) →
      T.chartEval x₀ hq hqV b =
        T.chartEval x₀ hq (Opens.mem_top q) (smoothEval p.time (D G) * m) := by
  have indep : ∀ x₀ q (hq : q ∈ T.chartDomain x₀) (F G : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯),
      ⇑F =ᶠ[𝓝 (timeBody p q)] ⇑G →
      T.chartEval x₀ hq (Opens.mem_top q) (smoothEval p.time (D F) * m) =
        T.chartEval x₀ hq (Opens.mem_top q) (smoothEval p.time (D G) * m) := fun x₀ q hq F G h => by
    have hw : ExteriorAlgebra.algebraMapInv (T.chartEval x₀ hq (Opens.mem_top q) p.time) =
        timeBody p q := T.algebraMapInv_chartEval p.time x₀ hq _
    rw [map_mul, map_mul, chartEval_smoothEval, chartEval_smoothEval,
      taylorHom_congr _ (hw ▸ hD _ _ _ h)]
  obtain ⟨b, hb, huniq⟩ := T.existsUnique_chartEval (Opens.comap (timeBody p) V)
    (fun x₀ q hq hqV => T.chartEval x₀ hq (Opens.mem_top q)
      (smoothEval p.time (D (germExtension f ⟨timeBody p q, hqV⟩)) * m)) fun q hqV => by
    obtain ⟨W, hW, hWo, hqW⟩ := eventually_nhds_iff.1
      (germExtension_eventuallyEq f ⟨timeBody p q, hqV⟩)
    let W' : Opens ℝ := ⟨Subtype.val '' W, V.2.isOpenMap_subtype_val _ hWo⟩
    have hW' : W' ≤ V := by rintro _ ⟨z, -, rfl⟩; exact z.2
    refine ⟨Opens.comap (timeBody p) W', OrderHomClass.mono _ hW', T.restrict le_top
      (smoothEval p.time (D (germExtension f ⟨timeBody p q, hqV⟩)) * m), ⟨_, hqW, rfl⟩,
      fun x₀ r hr hrW => ?_⟩
    rw [chartEval_restrict]
    obtain ⟨z, hz, hzr⟩ := hrW
    refine indep x₀ r hr _ _ ?_
    have hz' : (⟨timeBody p r, hW' ⟨z, hz, hzr⟩⟩ : V) ∈ W := by
      rwa [show (⟨timeBody p r, hW' ⟨z, hz, hzr⟩⟩ : V) = z from Subtype.ext hzr.symm]
    exact eventuallyEq_of_germ (Filter.eventually_of_mem (hWo.mem_nhds hz') hW)
      (germExtension_eventuallyEq f _)
  refine ⟨b, fun x₀ q hq hqV G hG => (hb x₀ q hq hqV).trans
    (indep x₀ q hq _ _ (eventuallyEq_of_germ (germExtension_eventuallyEq f _) hG)),
    fun c hc => huniq c fun x₀ q hq hqV => hc x₀ q hq hqV _ (germExtension_eventuallyEq f _)⟩

/-- The part free of the coordinate of the pullback. -/
def constValue (f : C^∞⟮𝓘(ℝ), V; 𝓘(ℝ), ℝ⟯) : T.functions (Opens.comap (timeBody p) V) :=
  (existsUnique_germValue p LinearMap.id (fun _ _ _ h => h) 1 f).choose

/-- The coefficient of the coordinate in the pullback. -/
def coeffValue (f : C^∞⟮𝓘(ℝ), V; 𝓘(ℝ), ℝ⟯) : T.functions (Opens.comap (timeBody p) V) :=
  (existsUnique_germValue p lineDeriv (fun _ _ _ h => h.deriv) p.odd f).choose

variable {p} {x₀ q : T.space} (hq : q ∈ T.chartDomain x₀)
  (hqV : q ∈ Opens.comap (timeBody p) V)

theorem chartEval_constValue {f : C^∞⟮𝓘(ℝ), V; 𝓘(ℝ), ℝ⟯} {G : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯}
    (hG : ∀ᶠ z in 𝓝 (⟨timeBody p q, hqV⟩ : V), f z = G z.1) :
    T.chartEval x₀ hq hqV (constValue p f) =
      T.chartEval x₀ hq (Opens.mem_top q) (smoothEval p.time G) := by
  have h := (existsUnique_germValue p LinearMap.id (fun _ _ _ h => h) 1 f).choose_spec.1
    x₀ q hq hqV G hG
  rwa [mul_one] at h

theorem chartEval_coeffValue {f : C^∞⟮𝓘(ℝ), V; 𝓘(ℝ), ℝ⟯} {G : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯}
    (hG : ∀ᶠ z in 𝓝 (⟨timeBody p q, hqV⟩ : V), f z = G z.1) :
    T.chartEval x₀ hq hqV (coeffValue p f) =
      T.chartEval x₀ hq (Opens.mem_top q) (smoothEval p.time (lineDeriv G) * p.odd) :=
  (existsUnique_germValue p lineDeriv (fun _ _ _ h => h.deriv) p.odd f).choose_spec.1
    x₀ q hq hqV G hG

variable (p)

/-- The pullback of functions on an open set of the line. -/
def pointPullback (V : Opens ℝ) : C^∞⟮𝓘(ℝ), V; 𝓘(ℝ), ℝ⟯ →ₐ[ℝ]
    (T.functions (Opens.comap (timeBody p) V)).adjoinOdd :=
  AlgHom.ofLinearMap
    { toFun := fun f => SuperCommAlgebra.ThetaPair.mk (constValue p f) (coeffValue p f)
      map_add' := fun f g => by
        refine SuperCommAlgebra.ThetaPair.ext ?_ ?_ <;>
          refine T.ext_chartEval fun x₀ q hq hqV => ?_
        all_goals
          have hf := germExtension_eventuallyEq f ⟨timeBody p q, hqV⟩
          have hg := germExtension_eventuallyEq g ⟨timeBody p q, hqV⟩
          have hfg : ∀ᶠ z in 𝓝 (⟨timeBody p q, hqV⟩ : V), (f + g) z =
              (germExtension f ⟨timeBody p q, hqV⟩ + germExtension g ⟨timeBody p q, hqV⟩) z.1 := by
            filter_upwards [hf, hg] with z h₁ h₂ using congrArg₂ (· + ·) h₁ h₂
        · show T.chartEval x₀ hq hqV (constValue p (f + g)) =
            T.chartEval x₀ hq hqV (constValue p f + constValue p g)
          rw [map_add, chartEval_constValue hq hqV hfg, chartEval_constValue hq hqV hf,
            chartEval_constValue hq hqV hg, map_add, map_add]
        · show T.chartEval x₀ hq hqV (coeffValue p (f + g)) =
            T.chartEval x₀ hq hqV (coeffValue p f + coeffValue p g)
          rw [map_add, chartEval_coeffValue hq hqV hfg, chartEval_coeffValue hq hqV hf,
            chartEval_coeffValue hq hqV hg, map_add, map_add, add_mul, map_add]
      map_smul' := fun r f => by
        refine Eq.trans ?_ (Algebra.smul_def r _).symm
        refine SuperCommAlgebra.ThetaPair.ext ?_ ?_ <;>
          refine T.ext_chartEval fun x₀ q hq hqV => ?_
        all_goals
          have hf := germExtension_eventuallyEq f ⟨timeBody p q, hqV⟩
          have hrf : ∀ᶠ z in 𝓝 (⟨timeBody p q, hqV⟩ : V), (r • f) z =
              (r • germExtension f ⟨timeBody p q, hqV⟩) z.1 := by
            filter_upwards [hf] with z h₁ using congrArg (r • ·) h₁
        · show T.chartEval x₀ hq hqV (constValue p (r • f)) =
            T.chartEval x₀ hq hqV (algebraMap ℝ _ r * constValue p f)
          rw [map_mul, AlgHom.commutes, ← Algebra.smul_def, chartEval_constValue hq hqV hrf,
            chartEval_constValue hq hqV hf, map_smul, map_smul]
        · show T.chartEval x₀ hq hqV (coeffValue p (r • f)) = T.chartEval x₀ hq hqV
            (0 * constValue p f + (T.functions _).parity (algebraMap ℝ _ r) * coeffValue p f)
          rw [zero_mul, zero_add, AlgEquiv.commutes, map_mul, AlgHom.commutes, ← Algebra.smul_def,
            chartEval_coeffValue hq hqV hrf, chartEval_coeffValue hq hqV hf, map_smul, map_smul,
            smul_mul_assoc, map_smul] }
    (by
      refine SuperCommAlgebra.ThetaPair.ext ?_ ?_ <;>
        refine T.ext_chartEval fun x₀ q hq hqV => ?_
      all_goals
        have h1 : ∀ᶠ z in 𝓝 (⟨timeBody p q, hqV⟩ : V), (1 : C^∞⟮𝓘(ℝ), V; 𝓘(ℝ), ℝ⟯) z =
            (1 : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯) z.1 := Eventually.of_forall fun _ => rfl
      · show T.chartEval x₀ hq hqV (constValue p 1) = T.chartEval x₀ hq hqV 1
        rw [chartEval_constValue hq hqV h1, map_one, map_one, map_one]
      · show T.chartEval x₀ hq hqV (coeffValue p 1) = T.chartEval x₀ hq hqV 0
        rw [chartEval_coeffValue hq hqV h1,
          show lineDeriv 1 = 0 from ContMDiffMap.ext fun t => deriv_const t (1 : ℝ),
          map_zero, zero_mul, map_zero, map_zero])
    fun f g => by
      refine SuperCommAlgebra.ThetaPair.ext ?_ ?_ <;>
        refine T.ext_chartEval fun x₀ q hq hqV => ?_
      all_goals
        have hf := germExtension_eventuallyEq f ⟨timeBody p q, hqV⟩
        have hg := germExtension_eventuallyEq g ⟨timeBody p q, hqV⟩
        have hfg : ∀ᶠ z in 𝓝 (⟨timeBody p q, hqV⟩ : V), (f * g) z =
            (germExtension f ⟨timeBody p q, hqV⟩ * germExtension g ⟨timeBody p q, hqV⟩) z.1 := by
          filter_upwards [hf, hg] with z h₁ h₂ using congrArg₂ (· * ·) h₁ h₂
      · show T.chartEval x₀ hq hqV (constValue p (f * g)) =
          T.chartEval x₀ hq hqV (constValue p f * constValue p g)
        rw [map_mul, chartEval_constValue hq hqV hfg, chartEval_constValue hq hqV hf,
          chartEval_constValue hq hqV hg, map_mul, map_mul]
      · show T.chartEval x₀ hq hqV (coeffValue p (f * g)) = T.chartEval x₀ hq hqV
          (coeffValue p f * constValue p g + (T.functions _).parity (constValue p f) * coeffValue p g)
        rw [map_add (T.chartEval x₀ hq hqV), map_mul, map_mul, chartEval_parity,
          chartEval_coeffValue hq hqV hfg, chartEval_coeffValue hq hqV hf,
          chartEval_coeffValue hq hqV hg, chartEval_constValue hq hqV hf,
          chartEval_constValue hq hqV hg, ← chartEval_parity,
          parity_smoothEval _ p.parity_time, ← map_mul, ← map_mul, ← map_add]
        refine congrArg _ ?_
        rw [lineDeriv_mul, map_add, map_mul, map_mul, add_mul, mul_assoc, mul_assoc, mul_assoc,
          (T.functions ⊤).even_comm _ p.odd (parity_smoothEval _ p.parity_time _)]

/-- **The map of a point of the line**: `f` pulls back to `f(a) + θ f'(a) η`. -/
def ofLinePoint : OddPath 𝓘(ℝ) ℝ T where
  toContinuousMap := timeBody p
  pullback V := pointPullback p V
  parity_pullback V f := by
    refine SuperCommAlgebra.ThetaPair.ext ?_ ?_ <;>
      refine T.ext_chartEval fun x₀ q hq hqV => ?_
    all_goals
      have hf := germExtension_eventuallyEq f ⟨timeBody p q, hqV⟩
    · show T.chartEval x₀ hq hqV ((T.functions _).parity (constValue p f)) =
        T.chartEval x₀ hq hqV (constValue p f)
      rw [chartEval_parity, chartEval_constValue hq hqV hf, ← chartEval_parity,
        parity_smoothEval _ p.parity_time]
    · show T.chartEval x₀ hq hqV (-(T.functions _).parity (coeffValue p f)) =
        T.chartEval x₀ hq hqV (coeffValue p f)
      rw [map_neg, chartEval_parity, chartEval_coeffValue hq hqV hf, ← chartEval_parity, map_mul,
        parity_smoothEval _ p.parity_time, p.parity_odd, mul_neg, map_neg, neg_neg]
  pullback_restrict {U V} h f := by
    refine SuperCommAlgebra.ThetaPair.ext ?_ ?_ <;>
      refine T.ext_chartEval fun x₀ q hq hqU => ?_
    all_goals
      have hV : q ∈ Opens.comap (timeBody p) V := h hqU
      have hf := germExtension_eventuallyEq f ⟨timeBody p q, hV⟩
      have hr : ∀ᶠ z in 𝓝 (⟨timeBody p q, hqU⟩ : U), restrictFunction 𝓘(ℝ) h f z =
          germExtension f ⟨timeBody p q, hV⟩ z.1 :=
        ((continuous_inclusion h).tendsto (⟨timeBody p q, hqU⟩ : U)).eventually hf
    · show T.chartEval x₀ hq hqU (constValue p (restrictFunction 𝓘(ℝ) h f)) =
        T.chartEval x₀ hq hqU (T.restrict _ (constValue p f))
      rw [chartEval_restrict, chartEval_constValue hq hqU hr, chartEval_constValue hq hV hf]
    · show T.chartEval x₀ hq hqU (coeffValue p (restrictFunction 𝓘(ℝ) h f)) =
        T.chartEval x₀ hq hqU (T.restrict _ (coeffValue p f))
      rw [chartEval_restrict, chartEval_coeffValue hq hqU hr, chartEval_coeffValue hq hV hf]

/-- The coordinate pulls back to `a + θ η`. -/
theorem ofLinePoint_onGlobal :
    ((ofLinePoint p).onGlobal lineCoord).const = p.time ∧
      ((ofLinePoint p).onGlobal lineCoord).coeff = p.odd := by
  refine ⟨?_, ?_⟩ <;> refine T.ext_chartEval fun x₀ q hq _ => ?_
  all_goals
    have hG : ∀ᶠ z in 𝓝 (⟨timeBody p q, trivial⟩ : (⊤ : Opens ℝ)),
        toTop lineCoord z = lineCoord z.1 := Eventually.of_forall fun _ => rfl
  · exact (T.chartEval_restrict _ _ hq _ _).trans ((chartEval_constValue hq _ hG).trans
      (congrArg _ (smoothEval_lineCoord _)))
  · exact (T.chartEval_restrict _ _ hq _ _).trans ((chartEval_coeffValue hq _ hG).trans
      (congrArg _ (by rw [lineDeriv_lineCoord, map_one, one_mul])))

end OddPath

namespace LineWitness

open OddTangent

/-- A smooth function of a number is the number. -/
theorem smoothEval_algebraMap {S : Supermanifold.{u}} (r : ℝ) (k : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯) :
    smoothEval (algebraMap ℝ (S.functions ⊤) r) k = algebraMap ℝ _ (k r) := by
  let ev : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯ →ₐ[ℝ] S.functions ⊤ :=
    { toFun := fun f => algebraMap ℝ _ (f r)
      map_one' := map_one _
      map_mul' := fun _ _ => map_mul _ _ _
      map_zero' := map_zero _
      map_add' := fun _ _ => map_add _ _ _
      commutes' := fun _ => rfl }
  exact (DFunLike.congr_fun (eq_smoothEval ev) k).symm

/-- An even element of the exterior algebra on at most one generator is a number. -/
theorem eq_algebraMap_of_even {q : ℕ} (hq : q ≤ 1) {z : ExteriorAlgebra ℝ (Fin q → ℝ)}
    (hz : CliffordAlgebra.involute z = z) :
    z = algebraMap ℝ _ (ExteriorAlgebra.algebraMapInv z) := by
  have : Subsingleton (Fin q) := Fin.subsingleton_iff_le_one.mpr hq
  have hι : ∀ u v : Fin q → ℝ, ExteriorAlgebra.ι ℝ u * ExteriorAlgebra.ι ℝ v = 0 := fun u v => by
    rcases q with _ | q
    · rw [Subsingleton.elim u 0, map_zero, zero_mul]
    · obtain rfl : q = 0 := by omega
      have hv : ∀ w : Fin 1 → ℝ, w = w 0 • fun _ => 1 := fun w => funext fun i => by
        rw [Subsingleton.elim i 0]; simp
      rw [hv u, hv v, map_smul, map_smul, smul_mul_smul_comm, ExteriorAlgebra.ι_sq_zero, smul_zero]
  have h : ∀ w : ExteriorAlgebra ℝ (Fin q → ℝ), ∃ v, w =
      algebraMap ℝ _ (ExteriorAlgebra.algebraMapInv w) + ExteriorAlgebra.ι ℝ v := fun w => by
    induction w using ExteriorAlgebra.induction with
    | algebraMap r => exact ⟨0, by rw [AlgHom.commutes, map_zero, add_zero]; rfl⟩
    | ι v => exact ⟨v, by simp [ExteriorAlgebra.algebraMapInv]⟩
    | mul a b ha hb =>
      obtain ⟨u, hu⟩ := ha
      obtain ⟨v, hv⟩ := hb
      refine ⟨ExteriorAlgebra.algebraMapInv a • v + ExteriorAlgebra.algebraMapInv b • u, ?_⟩
      conv_lhs => rw [hu, hv, add_mul, mul_add, mul_add, hι, add_zero, ← Algebra.commutes _
        (ExteriorAlgebra.ι ℝ u), ← Algebra.smul_def, ← Algebra.smul_def, ← Algebra.smul_def]
      rw [map_mul, map_mul, map_add, map_smul, map_smul, ← Algebra.smul_def, add_assoc]
    | add a b ha hb =>
      obtain ⟨u, hu⟩ := ha
      obtain ⟨v, hv⟩ := hb
      refine ⟨u + v, ?_⟩
      conv_lhs => rw [hu, hv]
      rw [map_add, map_add, map_add]; abel
  obtain ⟨v, hv⟩ := h z
  have h0 : ExteriorAlgebra.ι ℝ v = 0 := by
    have h' : CliffordAlgebra.involute z = algebraMap ℝ _ (ExteriorAlgebra.algebraMapInv z) +
        -ExteriorAlgebra.ι ℝ v := by
      conv_lhs => rw [hv]
      rw [map_add, AlgHom.commutes]
      exact congrArg _ (CliffordAlgebra.involute_ι v)
    rw [hz] at h'
    have := add_left_cancel (hv.symm.trans h')
    have h2 : (2 : ℝ) • ExteriorAlgebra.ι ℝ v = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp this
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  rwa [h0, add_zero] at hv

/-- The body of a generated family is smooth. -/
theorem contMDiff_algebraMapInv_of_mem {σ : ℝ → CotangentExterior ℝ}
    (h : σ ∈ oddTangentGenerated 𝓘(ℝ) ℝ) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ fun x => ExteriorAlgebra.algebraMapInv (σ x) := by
  induction h using Algebra.adjoin_induction with
  | mem σ hσ =>
    rcases hσ with ⟨f, rfl⟩ | ⟨g, rfl⟩
    · simpa [scalarFamily] using f.contMDiff
    · simpa [covectorFamily, ExteriorAlgebra.algebraMapInv] using contMDiff_const
  | algebraMap r => simpa using contMDiff_const
  | add σ τ _ _ h₁ h₂ => exact (h₁.add h₂).congr fun x => map_add _ _ _
  | mul σ τ _ _ h₁ h₂ => exact (h₁.mul h₂).congr fun x => map_mul _ _ _

/-- The even functions on `ΠTℝ` are the pullbacks of smooth functions. -/
theorem exists_eq_const_of_even (a : (base 𝓘(ℝ) ℝ).functions ⊤)
    (ha : ((base 𝓘(ℝ) ℝ).functions ⊤).parity a = a) :
    ∃ k : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯, a = ((eval 𝓘(ℝ) ℝ).onGlobal k).const := by
  let s := unflatten (I := 𝓘(ℝ)) (X := ℝ) (V := (⊤ : Opens ℝ)) a
  let k : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯ :=
    ⟨fun x => ExteriorAlgebra.algebraMapInv (s.1 ⟨x, trivial⟩), fun x => by
      obtain ⟨σ, hσ, hev⟩ := s.2 ⟨x, trivial⟩
      refine (contMDiff_algebraMapInv_of_mem hσ x).congr_of_eventuallyEq ?_
      have hc : Continuous fun z : ℝ => (⟨z, trivial⟩ : (⊤ : Opens ℝ)) :=
        continuous_id.subtype_mk _
      exact ((hc.tendsto x).eventually hev).mono fun z hz => congrArg _ hz⟩
  refine ⟨k, Subtype.ext (funext fun y => ?_)⟩
  have hy : CliffordAlgebra.involute (a.1 y) = a.1 y := congrFun (congrArg Subtype.val ha) y
  refine Eq.trans ?_ (constSection_apply (OddPath.toTop k) ⟨y.1, trivial⟩).symm
  rw [universalHom_apply, AlgEquiv.commutes]
  refine (eq_algebraMap_of_even (by rw [Module.finrank_self]) hy).trans (congrArg _ ?_)
  show _ = ExteriorAlgebra.algebraMapInv ((modelExterior ℝ).symm (a.1 y))
  refine (DFunLike.congr_fun (show (ExteriorAlgebra.algebraMapInv (R := ℝ)).comp
    (modelExterior ℝ).toAlgHom = ExteriorAlgebra.algebraMapInv from
      ExteriorAlgebra.hom_ext (LinearMap.ext fun v => by
        simp [modelExterior, ExteriorAlgebra.algebraMapInv]))
    ((modelExterior ℝ).symm (a.1 y))).symm.trans ?_ |>.symm
  exact congrArg _ ((modelExterior ℝ).apply_symm_apply _)

/-- **Maps `ℝ^{1|1} → ℝ` are the smooth functions of time.** -/
theorem existsUnique_eq_timeMap (φ : LineMap 𝓘(ℝ) ℝ pointSupermanifold) :
    ∃! k, φ = timeMap pointSupermanifold k := by
  let u : LinePoint ((base 𝓘(ℝ) ℝ).functions ⊤) :=
    ⟨((eval 𝓘(ℝ) ℝ).onGlobal lineCoord).const, ((eval 𝓘(ℝ) ℝ).onGlobal lineCoord).coeff,
      ((eval 𝓘(ℝ) ℝ).parity_onGlobal lineCoord).1, ((eval 𝓘(ℝ) ℝ).parity_onGlobal lineCoord).2⟩
  let m := φ.onPoints (toPoint (base 𝓘(ℝ) ℝ)) u
  obtain ⟨k, hk⟩ := exists_eq_const_of_even (m.pullback lineCoord) (m.parity_pullback lineCoord)
  have hk' : m.pullback lineCoord = smoothEval u.time k :=
    hk.trans (DFunLike.congr_fun (eq_smoothEval ((eval 𝓘(ℝ) ℝ).constGlobal)) k)
  have hex : φ = timeMap pointSupermanifold k := by
    refine LineMap.ext (funext fun {T} => funext fun f => funext fun p => ?_)
    obtain ⟨h, hh, -⟩ := existsUnique_classify (OddPath.ofLinePoint p)
    have hu : u.map h.onGlobal = p := by
      obtain ⟨h₁, h₂⟩ := (eval 𝓘(ℝ) ℝ).comp_onGlobal h lineCoord
      rw [hh] at h₁ h₂
      exact LinePoint.ext (h₁.symm.trans (OddPath.ofLinePoint_onGlobal p).1)
        (h₂.symm.trans (OddPath.ofLinePoint_onGlobal p).2)
    have hn := φ.natural h (toPoint (base 𝓘(ℝ) ℝ)) u
    rw [eq_toPoint ((toPoint (base 𝓘(ℝ) ℝ)).comp h), hu, ← eq_toPoint f] at hn
    refine MapToManifold.ext ((eq_smoothEval _).trans ((congrArg smoothEval ?_).trans
      (eq_smoothEval _).symm))
    rw [hn]
    show h.onGlobal (m.pullback lineCoord) = smoothEval p.time (lineCoord.comp k)
    rw [hk', onGlobal_smoothEval,
      show h.onGlobal u.time = p.time from congrArg LinePoint.time hu]
    rfl
  refine ⟨k, hex, fun l hl => ?_⟩
  refine ContMDiffMap.ext fun r => ?_
  let p : LinePoint (pointSupermanifold.functions ⊤) :=
    ⟨algebraMap ℝ _ r, 0, AlgEquiv.commutes _ _, by rw [map_zero, neg_zero]⟩
  have e := congrArg (fun ψ : LineMap 𝓘(ℝ) ℝ pointSupermanifold =>
    (ψ.onPoints (Supermanifold.Hom.id pointSupermanifold) p).pullback lineCoord)
    (hl.symm.trans hex)
  change smoothEval p.time (lineCoord.comp l) = smoothEval p.time (lineCoord.comp k) at e
  rw [smoothEval_algebraMap, smoothEval_algebraMap] at e
  exact (body_algebraMap _ _).symm.trans
    ((congrArg (fun a => body a basePoint) e).trans (body_algebraMap _ _))

end LineWitness

end Supermanifold

end
