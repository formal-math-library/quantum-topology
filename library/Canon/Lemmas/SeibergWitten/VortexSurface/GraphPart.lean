/-
The part of the linearised equation of a surface that is not complex linear.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.DeformedOperators
import Canon.Lemmas.SeibergWitten.VortexSurface.GraphTurn

/-!
# The part that is not complex linear

The linearised equation of a surface that is a graph over a holomorphic curve is of order one. Its
part that is not complex linear, for the complex structure of the normal planes, is of order zero.

## Main results

* `SeibergWitten.VortexSurface.contMDiffAt_graphTurn`,
  `SeibergWitten.VortexSurface.graphTurn_graphTurn`: the complex structure of the normal planes.
* `SeibergWitten.VortexSurface.graphPart_apply`: the part that is not complex linear.
* `SeibergWitten.VortexSurface.surfaceOperator_sub_deformedTerm`: the rest is complex linear.
-/

universe u

open Complex EmbeddedContact FarFloer.Taubes Set
open scoped ContDiff Manifold Topology

namespace SeibergWitten.VortexSurface

/-- The derivative of the equation for planes, in the directions of the planes. -/
private theorem fderiv_planeTerm_inr {N : ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {q : ℂ × ℂ × ℂ}
    (hN : DifferentiableAt ℝ (fun q : ℂ × ℂ × ℂ => planeTerm (N q.1) q.2) q) (k : ℂ × ℂ) :
    fderiv ℝ (fun q : ℂ × ℂ × ℂ => planeTerm (N q.1) q.2) q (0, k) =
      k.1 + I * k.2 + I * ((N q.1 (0, k.1)).2 - (N q.1 (0, k.1)).1.re * q.2.1 -
        (N q.1 (0, k.1)).1.im * q.2.2 -
          ((N q.1 (1, q.2.1)).1.re * k.1 + (N q.1 (1, q.2.1)).1.im * k.2)) := by
  set S := N q.1
  set P := q.2
  have h1 (a b : ℂ) : HasDerivAt (fun s : ℝ => a + s • b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a
  have h2 : HasDerivAt (fun s : ℝ => S (1, P.1 + s • k.1)) (S (0, k.1)) 0 :=
    S.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const _ _).prodMk (h1 P.1 k.1))
  have h3 (L : ℂ →L[ℝ] ℝ) : HasDerivAt (fun s : ℝ => (L (S (1, P.1 + s • k.1)).1 : ℂ))
      (L (S (0, k.1)).1) 0 := (L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2.fst).ofReal_comp
  have h4 : HasDerivAt (fun s : ℝ => (S (1, P.1 + s • k.1)).2) (S (0, k.1)).2 0 := h2.snd
  have h5 : HasDerivAt (fun s : ℝ => planeTerm S (P + s • k)) _ 0 :=
    ((h1 P.1 k.1).add ((h1 P.2 k.2).const_mul I)).add (((h4.sub
      ((h3 reCLM).mul (h1 P.1 k.1))).sub ((h3 imCLM).mul (h1 P.2 k.2))).const_mul I)
  have h6 (s : ℝ) : planeTerm (N (q + s • ((0 : ℂ), k)).1) (q + s • ((0 : ℂ), k)).2 =
      planeTerm S (P + s • k) := by
    rw [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero]
  have h7 : HasDerivAt (fun s : ℝ =>
      planeTerm (N (q + s • ((0 : ℂ), k)).1) (q + s • ((0 : ℂ), k)).2) _ 0 :=
    hN.hasFDerivAt.hasLineDerivAt (0, k)
  simp only [h6] at h7
  rw [h7.unique h5]
  simp
  ring

/-- Left multiplication in a smooth frame is smooth. -/
private theorem contDiffOn_of_frame {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {s : Set F} {ε : Fin 3 → F → F} {V : F → Fin 3 → ℝ}
    {K : F → F → Fin 3 → ℝ} {A : F → ℝ × F →L[ℝ] ℝ × F}
    (hε : ∀ i, ContDiffOn ℝ ∞ (ε i) s) (hV : ContDiffOn ℝ ∞ V s)
    (h1 : ∀ z ∈ s, ∀ w, ∑ i, K z w i • ε i z = w)
    (h2 : ∀ z ∈ s, ∀ a : Fin 3 → ℝ, K z (∑ i, a i • ε i z) = a)
    (hA : ∀ z ∈ s, ∀ w, A z w = (-(V z ⬝ᵥ K z w.2),
      ∑ i, (w.1 • V z + crossProduct (V z) (K z w.2)) i • ε i z)) : ContDiffOn ℝ ∞ A s := by
  obtain ⟨L, hL⟩ : ∃ L : F → (Fin 3 → ℝ) →L[ℝ] F, ∀ z a, L z a = ∑ i, a i • ε i z :=
    ⟨fun z => ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).smulRight
      (ε i z), fun z a => by simp⟩
  have hLs : ContDiffOn ℝ ∞ L s := contDiffOn_clm_apply.2 fun a => by
    simp only [hL]
    exact ContDiffOn.sum fun i _ => contDiffOn_const.smul (hε i)
  have h3 (z : F) (hz : z ∈ s) : ∃ e : (Fin 3 → ℝ) ≃L[ℝ] F, (e : (Fin 3 → ℝ) →L[ℝ] F) = L z :=
    ⟨(LinearEquiv.ofBijective (L z : (Fin 3 → ℝ) →ₗ[ℝ] F)
      ⟨fun a b hab => (h2 z hz a).symm.trans ((congrArg (K z)
        (((hL z a).symm.trans hab).trans (hL z b))).trans (h2 z hz b)),
        fun w => ⟨K z w, (hL z _).trans (h1 z hz w)⟩⟩).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun _ => rfl⟩
  have h4 : ContDiffOn ℝ ∞ (fun z => ContinuousLinearMap.inverse (L z)) s := fun z hz => by
    obtain ⟨e, he⟩ := h3 z hz
    have h : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (L z) := by
      rw [← he]
      exact contDiffAt_map_inverse e
    exact h.comp_contDiffWithinAt z (hLs z hz)
  have hK (w : F) : ContDiffOn ℝ ∞ (fun z => K z w) s :=
    (h4.clm_apply (contDiffOn_const (c := w))).congr fun z hz => by
      obtain ⟨e, he⟩ := h3 z hz
      have h : e (K z w) = w :=
        (DFunLike.congr_fun he (K z w)).trans ((hL z _).trans (h1 z hz w))
      rw [← he, ContinuousLinearMap.inverse_equiv]
      exact (e.symm_apply_apply (K z w)).symm.trans (congrArg e.symm h)
  refine contDiffOn_clm_apply.2 fun w => ContDiffOn.congr ?_ fun z hz => hA z hz w
  have hk (i : Fin 3) : ContDiffOn ℝ ∞ (fun z => K z w.2 i) s := contDiffOn_pi.1 (hK w.2) i
  have hv (i : Fin 3) : ContDiffOn ℝ ∞ (fun z => V z i) s := contDiffOn_pi.1 hV i
  have hc (i : Fin 3) : ContDiffOn ℝ ∞ (fun z => crossProduct (V z) (K z w.2) i) s := by
    simp only [cross_apply]
    fin_cases i
    · exact ((hv 1).mul (hk 2)).sub ((hv 2).mul (hk 1))
    · exact ((hv 2).mul (hk 0)).sub ((hv 0).mul (hk 2))
    · exact ((hv 0).mul (hk 1)).sub ((hv 1).mul (hk 0))
  refine ContDiffOn.prodMk (ContDiffOn.neg ?_) (ContDiffOn.sum fun i _ =>
    ContDiffOn.smul ?_ (hε i))
  · simp only [dotProduct]
    exact ContDiffOn.sum fun i _ => (hv i).mul (hk i)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (contDiffOn_const.mul (hv i)).add (hc i)

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {E : TangentBundle (𝓡 3) Y → Y}
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : Y → Fin 3 → ℝ}
  (C : NormalGraph α J (leftMul he v) E) {z : C.curve.Domain}

set_option backward.isDefEq.respectTransparency false in
/-- Left multiplication is smooth in a chart. -/
private theorem contDiffOn_chart_leftMul (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (x₀ : Y) :
    ContDiffOn ℝ ∞ (chartStructure (leftMul he v) x₀) (extChartAt (𝓡 3) x₀).target := by
  have hφ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ (extChartAt (𝓡 3) x₀).symm
      (extChartAt (𝓡 3) x₀).target := contMDiffOn_extChartAt_symm x₀
  have hm (z : EuclideanSpace ℝ (Fin 3)) (hz : z ∈ (extChartAt (𝓡 3) x₀).target) :
      (extChartAt (𝓡 3) x₀).symm z ∈ (extChartAt (𝓡 3) x₀).source :=
    (extChartAt (𝓡 3) x₀).map_target hz
  have hT (x : Y) (hx : x ∈ (extChartAt (𝓡 3) x₀).source) (w : EuclideanSpace ℝ (Fin 3)) :
      tangentCoordChange (𝓡 3) x₀ x x (tangentCoordChange (𝓡 3) x x₀ x w) = w :=
    (tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hx⟩, mem_extChartAt_source _⟩).trans
      (tangentCoordChange_self (mem_extChartAt_source _))
  have hT' (x : Y) (hx : x ∈ (extChartAt (𝓡 3) x₀).source) (w : EuclideanSpace ℝ (Fin 3)) :
      tangentCoordChange (𝓡 3) x x₀ x (tangentCoordChange (𝓡 3) x₀ x x w) = w :=
    (tangentCoordChange_comp ⟨⟨hx, mem_extChartAt_source _⟩, hx⟩).trans
      (tangentCoordChange_self hx)
  have hsum (x : Y) (a : Fin 3 → ℝ) :
      ∑ i, a i • (tangentCoordChange (𝓡 3) x x₀ x (e i x) : EuclideanSpace ℝ (Fin 3)) =
        tangentCoordChange (𝓡 3) x x₀ x ((he.toBasisAt (mem_univ x)).equivFun.symm a) := by
    have hb : (he.toBasisAt (mem_univ x)).equivFun.symm a = ∑ i, a i • e i x :=
      ((he.toBasisAt (mem_univ x)).equivFun_symm_apply a).trans
        (Finset.sum_congr rfl fun i _ => congrArg (a i • ·) (by
          first
            | exact he.toBasisAt_coe (mem_univ x) i
            | exact Module.Basis.mk_apply _ _ i
            | simp))
    exact ((congrArg (tangentCoordChange (𝓡 3) x x₀ x) hb).trans
      ((map_sum (tangentCoordChange (𝓡 3) x x₀ x) _ _).trans (Finset.sum_congr rfl fun i _ =>
        map_smul (tangentCoordChange (𝓡 3) x x₀ x) (a i) _))).symm
  refine contDiffOn_of_frame
    (ε := fun i z => tangentCoordChange (𝓡 3) ((extChartAt (𝓡 3) x₀).symm z) x₀
      ((extChartAt (𝓡 3) x₀).symm z) (e i ((extChartAt (𝓡 3) x₀).symm z)))
    (V := fun z => v ((extChartAt (𝓡 3) x₀).symm z))
    (K := fun z w => (he.toBasisAt (mem_univ ((extChartAt (𝓡 3) x₀).symm z))).equivFun
      (tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm z)
        ((extChartAt (𝓡 3) x₀).symm z) w))
    (fun i => ?_) (contMDiffOn_iff_contDiffOn.1 (hv.comp_contMDiffOn hφ))
    (fun z hz w => ?_) (fun z hz a => ?_) (fun z hz w => ?_)
  · have : IsManifold (𝓡 3) (∞ + 1) Y := by
      first
        | infer_instance
        | exact ‹IsManifold (𝓡 3) ∞ Y›
    let t := trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3) : Y → Type _) x₀
    have h1 : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ t t.source := t.contMDiffOn
    have h2 := h1.comp ((he.contMDiffOn i).mono (subset_univ (extChartAt (𝓡 3) x₀).source))
      (fun x hx => t.mem_source.2 (by
        rw [extChartAt_source] at hx
        exact hx))
    exact contMDiffOn_iff_contDiffOn.1 ((contMDiff_snd.comp_contMDiffOn h2).comp hφ hm)
  · exact (hsum _ _).trans ((congrArg (tangentCoordChange (𝓡 3) _ x₀ _)
      (LinearEquiv.symm_apply_apply _ _)).trans (hT' _ (hm z hz) w))
  · exact (congrArg (fun w => (he.toBasisAt (mem_univ ((extChartAt (𝓡 3) x₀).symm z))).equivFun
      (tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm z)
        ((extChartAt (𝓡 3) x₀).symm z) w)) (hsum _ a)).trans
      ((congrArg (he.toBasisAt (mem_univ ((extChartAt (𝓡 3) x₀).symm z))).equivFun
        (hT _ (hm z hz) _)).trans (LinearEquiv.apply_symm_apply _ a))
  · refine Eq.trans ?_ (congrArg (Prod.mk _) (hsum ((extChartAt (𝓡 3) x₀).symm z) _).symm)
    unfold chartStructure lineChange
    rfl

/-- The complex structure of the normal planes in the coordinates of the discs. -/
private theorem graphTurn_apply (x : ℂ) :
    let y := normalStructure α J (leftMul he v) E C.curve C.frame C.field z (C.function z) (0, x)
    graphTurn α J (leftMul he v) E C.curve C.frame C.field C.function z x =
      y.2 - (y.1.re • (fieldJet C.field C.function z).2.1 +
        y.1.im • (fieldJet C.field C.function z).2.2) :=
  congrArg (_ - ·) (C.mfderiv_function_mul _)

/-- The jet of a constant function. -/
private theorem fieldJet_const (w : ℂ) : fieldJet C.field (fun _ => w) z = (w, 0, 0) :=
  have h (a : ℂ) := DFunLike.congr_fun (mfderiv_const (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (c := w)
    (x := z)) a
  Prod.ext rfl (Prod.ext (h _) (h _))

variable (hz : z ∈ C.curve.interior)
include hz

/-- The square of the complex structure of the normal planes. -/
theorem graphTurn_graphTurn (hv : v (C.map z).2 ⬝ᵥ v (C.map z).2 = 1) (x : ℂ) :
    graphTurn α J (leftMul he v) E C.curve C.frame C.field C.function z
      (graphTurn α J (leftMul he v) E C.curve C.frame C.field C.function z x) = -x := by
  obtain ⟨w, rfl⟩ : ∃ w, graphQuotient α J E C.curve C.frame C.field C.function z w = x :=
    ⟨_, (C.graphQuotient_normalDeriv hz 0 x).trans (by simp)⟩
  rw [← C.graphQuotient_apply hz, ← C.graphQuotient_apply hz, ← map_neg]
  refine congrArg _ (Function.LeftInverse.injective (tangentVector_components he (C.map z)) ?_)
  rw [components_leftMul, components_leftMul, ← mul_assoc, imQ_mul_self_of_dotProduct_self hv,
    ← neg_one_smul ℝ w, components_smul, neg_one_smul, neg_one_mul]

variable (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
include hv

/-- The complex structure of the normal planes is smooth. -/
theorem contMDiffAt_graphTurn : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞
    (graphTurn α J (leftMul he v) E C.curve C.frame C.field C.function) z := by
  have : T1Space C.curve.Domain := C.t2Space.t1Space
  have h1 (L : ℂ →L[ℝ] ℝ) (w : ℂ) :=
    ((ContinuousLinearMap.smulRightL ℝ ℂ ℂ L).contMDiff.comp_contMDiffOn
      (contMDiffOn_graphTurn hv C w)).contMDiffAt (isOpen_punctured.mem_nhds hz)
  refine ((h1 reCLM 1).add (h1 imCLM I)).congr_of_eventuallyEq (.of_forall fun z' =>
    ContinuousLinearMap.ext fun w => ?_)
  have h2 : w = w.re • (1 : ℂ) + w.im • I := by simp
  conv_lhs => rw [h2, map_add, map_smul, map_smul]
  rfl

/-- The part of the linearised equation of order one, in terms of the complex structure of the
normal planes. -/
private theorem sub_fderiv_graphTerm : ∃ r s : ℝ, ∀ k : ℂ × ℂ, k.1 + I * k.2 -
    fderiv ℝ (graphTerm α J (leftMul he v) E C.curve C.frame C.field z)
      (fieldJet C.field C.function z) (0, k) =
    -I * (graphTurn α J (leftMul he v) E C.curve C.frame C.field C.function z k.1 -
      (r • k.1 + s • k.2)) := by
  have : T2Space C.curve.Domain := C.t2Space
  obtain ⟨n, x₀, κ, U, hbox, hcover⟩ := C.exists_isNormalBox
  obtain ⟨r, hr, hfr⟩ := C.exists_lt
  have h1 : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ × ℂ × ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun p : C.curve.Domain × ℂ × ℂ × ℂ =>
        graphTerm α J (leftMul he v) E C.curve C.frame C.field p.1 p.2)
      (z, fieldJet C.field C.function z) := by
    obtain ⟨j, ζ, hζ, rfl⟩ := mem_iUnion.1 (hcover hz)
    exact (hbox j).contMDiffAt_graphTerm (contDiffOn_chart_leftMul (he := he) hv (x₀ j)) hζ
      ((hfr _ hz).trans_lt hr)
  obtain ⟨a, ha⟩ : ∃ a, a = (normalStructure α J (leftMul he v) E C.curve C.frame C.field z
    (C.function z) (1, (fieldJet C.field C.function z).2.1)).1 := ⟨_, rfl⟩
  refine ⟨a.re, a.im, fun k => ?_⟩
  have h2 := fderiv_planeTerm_inr
    (N := normalStructure α J (leftMul he v) E C.curve C.frame C.field z)
    (MDifferentiableAt.comp (f := fun q => (z, q)) _ (h1.mdifferentiableAt (by simp))
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)).differentiableAt k
  rw [show (fieldJet C.field C.function z).1 = C.function z from rfl, ← ha] at h2
  refine (congrArg (fun x => k.1 + I * k.2 - x) h2).trans ?_
  rw [graphTurn_apply, real_smul, real_smul, real_smul, real_smul]
  ring

/-- The linearised equation as a linear map of jets. Its part of order one is complex linear. -/
private theorem exists_graphOperator_eq (hv1 : v (C.map z).2 ⬝ᵥ v (C.map z).2 = 1) :
    let j := graphTurn α J (leftMul he v) E C.curve C.frame C.field C.function z
    ∃ Λ : ℂ × ℂ × ℂ →L[ℝ] ℂ, (∀ g, graphOperator α J (leftMul he v) E C.curve C.frame C.field
      C.function g z = Λ (fieldJet C.field g z)) ∧
        ∀ k : ℂ × ℂ, I * j (I * Λ (0, j k.1, j k.2)) = Λ (0, k) := by
  intro j
  obtain ⟨r, s, h1⟩ := sub_fderiv_graphTerm C hz hv
  refine ⟨(ContinuousLinearMap.fst ℝ ℂ ℂ).comp (.snd ℝ ℂ (ℂ × ℂ)) +
    mulI.comp ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (.snd ℝ ℂ (ℂ × ℂ))) -
      fderiv ℝ (graphTerm α J (leftMul he v) E C.curve C.frame C.field z)
        (fieldJet C.field C.function z), fun g => ?_, fun k => ?_⟩
  · exact congrArg (· - _) (surfaceOperator_zero_eq C.field g hz)
  · have h3 (x : ℂ) : I * (-I * x) = x := by rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
    refine (congrArg (fun x => I * j (I * x)) (h1 (j k.1, j k.2))).trans (Eq.trans ?_ (h1 k).symm)
    have h4 : j (j k.1) - (r • j k.1 + s • j k.2) = j (j k.1 - (r • k.1 + s • k.2)) := by
      rw [map_sub, map_add, map_smul, map_smul]
    rw [h3, h4, graphTurn_graphTurn C hz hv1, mul_neg, neg_mul]

omit hv in
/-- The linearised equation of the opposite function. -/
theorem graphOperator_neg (g : C.curve.Domain → ℂ) :
    graphOperator α J (leftMul he v) E C.curve C.frame C.field C.function (fun z => -g z) z =
      -graphOperator α J (leftMul he v) E C.curve C.frame C.field C.function g z := by
  have h (a : ℂ) := DFunLike.congr_fun (mfderiv_neg (I := 𝓘(ℝ, ℂ)) (f := g) (x := z)) a
  have h1 : fieldJet C.field (fun z => -g z) z = -fieldJet C.field g z :=
    Prod.ext rfl (Prod.ext (h _) (h _))
  refine (congrArg (· - _) (surfaceOperator_zero_eq C.field _ hz)).trans
    (Eq.trans ?_ (congrArg (-(· - _)) (surfaceOperator_zero_eq C.field g hz)).symm)
  rw [h1, map_neg]
  simp
  ring

/-- **The part of the linearised equation that is not complex linear** is of order zero. -/
theorem graphPart_apply (hv1 : v (C.map z).2 ⬝ᵥ v (C.map z).2 = 1) {g : C.curve.Domain → ℂ}
    (hg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z) (δ : ℝ) :
    let j := graphTurn α J (leftMul he v) E C.curve C.frame C.field C.function
    let L := graphOperator α J (leftMul he v) E C.curve C.frame C.field C.function
    let h := curveDeriv (moved E C.curve (frameSection α J C.curve C.frame C.function ())) z
      (C.field z)
    graphPart α J (leftMul he v) E C.curve C.frame C.field C.function δ z (g z) =
      (1 / 2 : ℝ) • (L g z - I * j z (I * L (fun z' => j z' (g z')) z)) +
        δ • (I * ((leftMul he v (C.map z).2 h).1 • g z - h.1 • j z (g z))) := by
  intro j L h
  obtain ⟨Λ, hΛ, h1⟩ := exists_graphOperator_eq C hz hv hv1
  have hj : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℂ) j z :=
    (contMDiffAt_graphTurn C hz hv).mdifferentiableAt (by simp)
  obtain ⟨A, hA⟩ : ∃ A : ℂ →L[ℝ] ℂ →L[ℝ] ℂ, A = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℂ) j z := ⟨_, rfl⟩
  have h2 (w : ℂ) : fieldJet C.field (fun z' => j z' w) z =
      (j z w, A (C.field z) w, A (I * C.field z) w) := by
    have h2 (a : ℂ) := DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ ℂ w).hasMFDerivAt.comp z
      hj.hasMFDerivAt).mfderiv a
    rw [hA]
    exact Prod.ext rfl (Prod.ext (h2 _) (h2 _))
  have h3 : fieldJet C.field (fun z' => j z' (g z')) z = fieldJet C.field (fun z' => j z' (g z)) z +
      (0, j z (fieldJet C.field g z).2.1, j z (fieldJet C.field g z).2.2) := by
    have h3 := (hg.hasMFDerivAt.sub (hasMFDerivAt_const (g z) z)).congr_mfderiv
      (sub_zero (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z : ℂ →L[ℝ] ℂ))
    have h4 := (hasMFDerivAt_clm_apply_of_eq_zero (L := j) h3 (sub_self (g z)) hj.continuousAt).add
      (hj.clm_apply (mdifferentiableAt_const (c := g z))).hasMFDerivAt
    have h5 := h4.congr_of_eventuallyEq (f₁ := fun z' => j z' (g z')) (.of_forall fun z' => by
      show j z' (g z') = j z' (g z' - g z) + j z' (g z)
      rw [← map_add, sub_add_cancel])
    have h6 (a : ℂ) := (DFunLike.congr_fun h5.mfderiv a).trans (add_comm _ _)
    exact Prod.ext (add_zero _).symm (Prod.ext (h6 _) (h6 _))
  have h4 : Λ (fieldJet C.field g z) =
      Λ (fieldJet C.field (fun _ => g z) z) + Λ (0, (fieldJet C.field g z).2) := by
    rw [fieldJet_const, ← map_add, Prod.mk_add_mk, add_zero, Prod.mk_zero_zero, zero_add]
    rfl
  have h5 : L g z - I * j z (I * L (fun z' => j z' (g z')) z) =
      L (fun _ => g z) z - I * j z (I * L (fun z' => j z' (g z)) z) := by
    simp only [L, hΛ]
    rw [h4, h3, map_add, mul_add, map_add, mul_add, h1]
    ring
  obtain ⟨M, hM⟩ : ∃ M : ℂ →L[ℝ] ℂ, ∀ w, M w =
      (1 / 2 : ℝ) • (L (fun _ => w) z - I * j z (I * L (fun z' => j z' w) z)) +
        δ • (I * ((leftMul he v (C.map z).2 h).1 • w - h.1 • j z w)) := by
    refine ⟨(1 / 2 : ℝ) • (Λ.comp (.inl ℝ ℂ (ℂ × ℂ)) - mulI.comp ((j z).comp (mulI.comp (Λ.comp
      ((j z).prod ((A (C.field z)).prod (A (I * C.field z)))))))) +
        δ • mulI.comp ((leftMul he v (C.map z).2 h).1 • .id ℝ ℂ - h.1 • j z), fun w => ?_⟩
    simp only [L, hΛ, fieldJet_const, h2]
    rfl
  have h6 (w : ℂ) : M w = w.re • M 1 + w.im • M I := by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  rw [h5, ← hM, h6, hM, hM]
  rfl

/-- The rest of the linearised equation has the same part of order one. -/
theorem sub_deformedTerm (δ : ℝ) : ∃ r s : ℝ, ∀ k : ℂ × ℂ, k.1 + I * k.2 -
    deformedTerm α J (leftMul he v) E C.curve C.frame C.field C.function δ 1 z (0, k) =
      -I * (graphTurn α J (leftMul he v) E C.curve C.frame C.field C.function z k.1 -
        (r • k.1 + s • k.2)) := by
  obtain ⟨r, s, h⟩ := sub_fderiv_graphTerm C hz hv
  refine ⟨r, s, fun k => Eq.trans ?_ (h k)⟩
  simp [deformedTerm]

/-- The rest of the linearised equation is complex linear. -/
theorem surfaceOperator_sub_deformedTerm (hv1 : ∀ y, v y ⬝ᵥ v y = 1) {g : C.curve.Domain → ℂ}
    (hg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z) (δ : ℝ) :
    let j := graphTurn α J (leftMul he v) E C.curve C.frame C.field C.function
    let K (g : C.curve.Domain → ℂ) : ℂ := surfaceOperator C.curve C.field 0 g z -
      deformedTerm α J (leftMul he v) E C.curve C.frame C.field C.function δ 1 z
        (fieldJet C.field g z)
    K (fun z => j z (g z)) = -I * j z (I * K g) := by
  have : T1Space C.curve.Domain := C.t2Space.t1Space
  intro j K
  set L := graphOperator α J (leftMul he v) E C.curve C.frame C.field C.function
  obtain ⟨P, hP⟩ : ∃ P : ℂ →L[ℝ] ℂ, P = graphPart α J (leftMul he v) E C.curve C.frame C.field
    C.function δ z := ⟨_, rfl⟩
  have hj : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℂ) j z :=
    (contMDiffAt_graphTurn C hz hv).mdifferentiableAt (by simp)
  have h1 (g : C.curve.Domain → ℂ) : K g = L g z - P (g z) := by
    simp only [K, deformedTerm, Pi.one_apply, one_smul, add_apply, hP]
    exact (sub_sub _ _ _).symm
  set h := curveDeriv (moved E C.curve (frameSection α J C.curve C.frame C.function ())) z
    (C.field z)
  obtain ⟨β, hβ⟩ : ∃ β, β = (leftMul he v (C.map z).2 h).1 := ⟨_, rfl⟩
  have h2 {g : C.curve.Domain → ℂ} (hg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z) : P (g z) =
      (1 / 2 : ℝ) • (L g z - I * j z (I * L (fun z => j z (g z)) z)) +
        δ • (I * (β • g z - h.1 • j z (g z))) := by
    rw [hP, hβ]
    exact graphPart_apply C hz hv (hv1 _) hg δ
  have h3 := h2 (hj.clm_apply hg)
  have h4 : L (fun z => j z (j z (g z))) z = -L g z := by
    refine Eq.trans ?_ (graphOperator_neg C hz g)
    have h4 : (fun z => j z (j z (g z))) =ᶠ[𝓝 z] fun z => -g z := by
      filter_upwards [isOpen_punctured.mem_nhds hz] with z hz
      exact graphTurn_graphTurn C hz (hv1 _) _
    have h5 : fieldJet C.field (fun z => j z (j z (g z))) z =
        fieldJet C.field (fun z => -g z) z := by
      have h5 (a : ℂ) := DFunLike.congr_fun (h4.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ))) a
      exact Prod.ext h4.self_of_nhds (Prod.ext (h5 _) (h5 _))
    refine (congrArg (· - _) (surfaceOperator_zero_eq C.field _ hz)).trans
      (Eq.trans ?_ (congrArg (· - _) (surfaceOperator_zero_eq C.field _ hz)).symm)
    rw [h5]
  have h5 : j z (j z (g z)) = -g z := graphTurn_graphTurn C hz (hv1 _) _
  rw [h4, h5] at h3
  have h6 : I * (L g z - P (g z)) = (1 / 2 : ℝ) • (I * L g z) -
      (1 / 2 : ℝ) • j z (I * L (fun z => j z (g z)) z) + δ • (β • g z - h.1 • j z (g z)) := by
    rw [h2 hg]
    simp only [real_smul]
    push_cast
    linear_combination (1 / 2 * j z (I * L (fun z => j z (g z)) z) -
      δ * (β * g z - h.1 * j z (g z))) * I_mul_I
  have h7 : j z (j z (I * L (fun z => j z (g z)) z)) = -(I * L (fun z => j z (g z)) z) :=
    graphTurn_graphTurn C hz (hv1 _) _
  rw [h1, h1, neg_mul, h6, h3, map_add, map_sub, map_smul, map_smul, map_smul, map_sub, map_smul,
    map_smul, h5, h7, mul_neg I (L g z), map_neg]
  simp only [real_smul]
  push_cast
  linear_combination (L (fun z => j z (g z)) z / 2) * I_mul_I

end SeibergWitten.VortexSurface
