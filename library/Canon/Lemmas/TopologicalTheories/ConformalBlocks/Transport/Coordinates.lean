/-
Coordinates at fixed points of a family of complex structures.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.CoordInv
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Family
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Coordinates at a fixed point of a family of structures

For a fixed point and a fixed direction there, the functions that vanish at the point, are
holomorphic near it and take the direction to the positive real axis form a convex set.  So a
smooth family of complex structures over a finite-dimensional space has coordinates at the point
which depend smoothly on the parameter and extend given ones.

## Main definitions

* `FarTopology.ConformalBlocks.IsNormalisedFamilyOn`: normalised coordinate families.

## Main results

* `FarTopology.ConformalBlocks.exists_isNormalisedFamilyOn_univ`: extension of given coordinates.
* `FarTopology.ConformalBlocks.exists_coordinates_of_isNormalisedFamilyOn`: their domains.
-/

open BordismB Complex Set Filter Topology Function
open StableMappingClass.Moduli
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FarTopology.ConformalBlocks

variable {S : BordismB.ClosedOrientedManifold 2} {P : Type*} [NormedAddCommGroup P]
  [NormedSpace ℝ P]

/-- A function on the surface is **normalised** at a point for a direction there when it vanishes
at the point and its differential takes the direction to a positive real number. -/
def IsNormalisedAt (x : S.carrier) (v : TangentSpace (𝓡 2) x) (f : S.carrier → ℂ) : Prop :=
  f x = 0 ∧ (coordinateDifferential f x v).im = 0 ∧ 0 < (coordinateDifferential f x v).re

/-- A family `z` of functions is a **normalised coordinate family** at a point on a set of
parameters for a family of structures: at each of these parameters it is normalised, and near the
parameter and the point it is smooth and holomorphic. -/
def IsNormalisedFamilyOn (C : P → ComplexStructure S) (x : S.carrier) (v : TangentSpace (𝓡 2) x)
    (z : P → S.carrier → ℂ) (U : Set P) : Prop :=
  ∀ p ∈ U, IsNormalisedAt x v (z p) ∧ ∃ W ∈ 𝓝 (p, x),
    ContMDiffOn (𝓘(ℝ, P).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞ (fun q : P × S.carrier => z q.1 q.2) W ∧
      ∀ q, (C q).IsHolomorphicOn (z q) {y | (q, y) ∈ W}

/-- A slice of a smooth family is smooth. -/
theorem contMDiffAt_slice {z : P → S.carrier → ℂ} {W : Set (P × S.carrier)}
    (hz : ContMDiffOn (𝓘(ℝ, P).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞ (fun q : P × S.carrier => z q.1 q.2) W)
    {p : P} {y : S.carrier} (hW : W ∈ 𝓝 (p, y)) : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ (z p) y :=
  (hz.contMDiffAt hW).comp y (f := fun y' : S.carrier => (p, y'))
    (contMDiff_const.prodMk contMDiff_id).contMDiffAt

/-- A normalised holomorphic function is a regular coordinate. -/
theorem IsNormalisedAt.preservesAt {x : S.carrier} {v : TangentSpace (𝓡 2) x}
    {f : S.carrier → ℂ} (hn : IsNormalisedAt x v f) (C : ComplexStructure S)
    (hh : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := C.Curve) f x) :
    S.orientation.PreservesAt planeOrientation f x := by
  have hx := C.mem_preferredChart_source x
  have hc := chart_mem_atlas ℂ (M := C.Curve) x
  have hd := (C.contMDiffAt_chart ⟨_, hc⟩ hx).mdifferentiableAt (n := ∞) (by simp)
  obtain ⟨a, ha⟩ := C.exists_eq_mul_of_mdifferentiableAt
    (IsManifold.chart_mem_maximalAtlas (M := C.Curve) x) hx hd hh
  refine preservesAt_of_eq_mul (C.preservesAt_chart _ hc x hx) hd (fun h0 => ?_) ha
  have := hn.2.2
  rw [ha v, h0, zero_mul, zero_re] at this
  exact lt_irrefl 0 this

/-- The chart of a product with the parameter space. -/
theorem contMDiffOn_parameterChart_symm (x : S.carrier) :
    ContMDiffOn 𝓘(ℝ, P × EuclideanSpace ℝ (Fin 2)) (𝓘(ℝ, P).prod (𝓡 2)) ∞
      (fun q : P × EuclideanSpace ℝ (Fin 2) => (q.1, (extChartAt (𝓡 2) x).symm q.2))
      (univ ×ˢ (extChartAt (𝓡 2) x).target) :=
  contDiff_fst.contMDiff.contMDiffOn.prodMk
    ((contMDiffOn_extChartAt_symm x).comp contDiff_snd.contMDiff.contMDiffOn fun _ ha => ha.2)

/-- A function of parameter and point, smooth near `(p, x)`, read in the chart at `x`. -/
theorem exists_contDiffOn_read {z : P → S.carrier → ℂ} {p : P} {x : S.carrier}
    {W : Set (P × S.carrier)} (hW : W ∈ 𝓝 (p, x))
    (hz : ContMDiffOn (𝓘(ℝ, P).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞ (fun q : P × S.carrier => z q.1 q.2) W) :
    ∃ O : Set (P × EuclideanSpace ℝ (Fin 2)), IsOpen O ∧ (p, extChartAt (𝓡 2) x x) ∈ O ∧
      ContDiffOn ℝ ∞ (fun b => z b.1 ((extChartAt (𝓡 2) x).symm b.2)) O ∧
      O ⊆ univ ×ˢ (extChartAt (𝓡 2) x).target ∧
      (∀ a ∈ O, W ∈ 𝓝 (a.1, (extChartAt (𝓡 2) x).symm a.2)) ∧
      ∀ q, (q, extChartAt (𝓡 2) x x) ∈ O → ∀ v : TangentSpace (𝓡 2) x,
        coordinateDifferential (z q) x v =
          fderiv ℝ (fun b : P × EuclideanSpace ℝ (Fin 2) => z b.1 ((extChartAt (𝓡 2) x).symm b.2))
            (q, extChartAt (𝓡 2) x x) (0, v) := by
  set φ := extChartAt (𝓡 2) x
  obtain ⟨W', hW'W, hW'o, hW'p⟩ := mem_nhds_iff.1 hW
  set j : P × EuclideanSpace ℝ (Fin 2) → P × S.carrier := fun a => (a.1, φ.symm a.2)
  have hj := contMDiffOn_parameterChart_symm (P := P) x
  set O := (univ ×ˢ φ.target) ∩ j ⁻¹' W'
  have hO : IsOpen O :=
    hj.continuousOn.isOpen_inter_preimage (isOpen_univ.prod (isOpen_extChartAt_target x)) hW'o
  have hx : φ.symm (φ x) = x := φ.left_inv (mem_extChartAt_source x)
  have hg : ContDiffOn ℝ ∞ (fun a => z a.1 (φ.symm a.2)) O :=
    contMDiffOn_iff_contDiffOn.1 ((hz.mono hW'W).comp (hj.mono inter_subset_left) fun a ha => ha.2)
  refine ⟨O, hO, ⟨⟨trivial, mem_extChartAt_target x⟩, show (p, φ.symm (φ x)) ∈ W' by rwa [hx]⟩,
    hg, inter_subset_left, fun a ha => mem_of_superset (hW'o.mem_nhds ha.2) hW'W, fun q hq v => ?_⟩
  have hD := ((hg.contDiffAt (hO.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have hpart := hD.comp (f := fun e : EuclideanSpace ℝ (Fin 2) => (q, e)) (φ x)
    (hasFDerivAt_prodMk_right q (φ x))
  have hev : z q =ᶠ[𝓝 x] ((fun a : P × EuclideanSpace ℝ (Fin 2) => z a.1 (φ.symm a.2)) ∘
      fun e => (q, e)) ∘ φ := by
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 2) x] with y hy
    exact congrArg (z q) (φ.left_inv hy).symm
  rw [coordinateDifferential, hev.mfderiv_eq,
    mfderiv_comp x hpart.hasMFDerivAt.mdifferentiableAt
      (mdifferentiableAt_extChartAt (mem_chart_source _ x)),
    hpart.hasMFDerivAt.mfderiv, mfderiv_extChartAt_self]
  rfl

/-- **Normalised coordinates exist locally.** -/
theorem exists_isNormalisedFamilyOn_nhds {C : P → ComplexStructure S}
    (hC : ComplexStructure.IsSmoothFamily C) (x : S.carrier) {v : TangentSpace (𝓡 2) x}
    (hv : v ≠ 0) (p : P) :
    ∃ U, IsOpen U ∧ p ∈ U ∧ ∃ z, IsNormalisedFamilyOn C x v z U := by
  obtain ⟨z, W₀, hW₀, hs₀, hh₀, hb⟩ := hC p x
  obtain ⟨W, hWW₀, hWo, hWp⟩ := mem_nhds_iff.1 hW₀
  have hs := hs₀.mono hWW₀
  obtain ⟨O, hO, hpO, hg, -, hWn, hdiff⟩ := exists_contDiffOn_read (hWo.mem_nhds hWp) hs
  set e₀ := extChartAt (𝓡 2) x x
  set a : P → ℂ := fun q => coordinateDifferential (z q) x v
  set O₁ : Set P := (fun q => (q, e₀)) ⁻¹' O
  have hO₁ : IsOpen O₁ := hO.preimage (Continuous.prodMk_left e₀)
  have hac : ContDiffOn ℝ ∞ a O₁ := by
    refine ContDiffOn.congr ?_ fun q hq => hdiff q hq v
    exact ((hg.fderiv_of_isOpen hO (m := ∞) le_rfl).clm_apply contDiffOn_const).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn fun q hq => hq
  have hp₁ : p ∈ O₁ := hpO
  have ha0 : a p ≠ 0 := fun h0 => hv (hb.1 (h0.trans (map_zero _).symm))
  set U : Set P := O₁ ∩ a ⁻¹' {0}ᶜ
  have hU : IsOpen U := hac.continuousOn.isOpen_inter_preimage hO₁ isOpen_compl_singleton
  refine ⟨U, hU, ⟨hp₁, ha0⟩, fun q y => conj (a q) * (z q y - z q x), fun q hq => ?_⟩
  have hxO : (q, e₀) ∈ O := hq.1
  have hWq : W ∈ 𝓝 (q, x) := by
    have := hWn _ hxO
    rwa [(extChartAt (𝓡 2) x).left_inv (mem_extChartAt_source x)] at this
  have hd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (z q) x :=
    (contMDiffAt_slice hs hWq).mdifferentiableAt (by simp)
  have hdw : coordinateDifferential (fun y => conj (a q) * (z q y - z q x)) x v =
      conj (a q) * a q := by
    have hm : HasFDerivAt (fun w : ℂ => conj (a q) * (w - z q x))
        (ContinuousLinearMap.mul ℝ ℂ (conj (a q))) (z q x) := by
      simpa using! ((ContinuousLinearMap.mul ℝ ℂ (conj (a q))).hasFDerivAt.comp (z q x)
        ((hasFDerivAt_id (z q x)).sub_const (z q x)))
    exact DFunLike.congr_fun (hm.hasMFDerivAt.comp x hd.hasMFDerivAt).mfderiv v
  refine ⟨⟨by simp, ?_⟩, W ∩ (fun r : P × S.carrier => (r.1, x)) ⁻¹' W ∩ U ×ˢ univ, ?_, ?_,
    fun r y hy => ?_⟩
  · rw [hdw, mul_comm, mul_conj]
    exact ⟨ofReal_im _, by rw [ofReal_re]; exact normSq_pos.2 hq.2⟩
  · exact ((hWo.inter (hWo.preimage (continuous_fst.prodMk continuous_const))).inter
      (hU.prod isOpen_univ)).mem_nhds ⟨⟨mem_of_mem_nhds hWq,
          show (q, x) ∈ W from mem_of_mem_nhds hWq⟩, hq, trivial⟩
  · intro r hr
    refine ContMDiffAt.contMDiffWithinAt ?_
    have h1 : ContMDiffAt (𝓘(ℝ, P).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
        (fun q : P × S.carrier => z q.1 x) r :=
      (hs.contMDiffAt (hWo.mem_nhds hr.1.2)).comp r (f := fun q : P × S.carrier => (q.1, x))
        (contMDiff_fst.prodMk contMDiff_const).contMDiffAt
    have h2 : ContMDiffAt (𝓘(ℝ, P).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
        (fun q : P × S.carrier => conj (a q.1)) r :=
      (conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp r.1
        (hac.contDiffAt (hO₁.mem_nhds hr.2.1.1))).contMDiffAt.comp r contMDiffAt_fst
    exact (contDiff_fst.mul contDiff_snd).contMDiff.contMDiffAt.comp r
      (h2.prodMk_space ((hs.contMDiffAt (hWo.mem_nhds hr.1.1)).sub h1))
  · have hm : DifferentiableAt ℂ (fun w : ℂ => conj (a r) * (w - z r x)) (z r y) :=
      (differentiableAt_id.sub_const (z r x)).const_mul (conj (a r))
    exact hm.mdifferentiableAt.comp (M := (C r).Curve) y (hh₀ r y (hWW₀ hy.1.1))

/-- Normalised differentiable functions form a convex set. -/
theorem convex_isNormalisedAt (x : S.carrier) (v : TangentSpace (𝓡 2) x) :
    Convex ℝ {f : S.carrier → ℂ | MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) f x ∧ IsNormalisedAt x v f} := by
  rintro f ⟨hf, hf0, hfi, hfr⟩ g ⟨hg, hg0, hgi, hgr⟩ a b ha hb hab
  refine ⟨(hf.const_smul a).add (hg.const_smul b), by simp [hf0, hg0], ?_⟩
  have hd : coordinateDifferential (a • f + b • g) x v =
      a • coordinateDifferential f x v + b • coordinateDifferential g x v :=
    DFunLike.congr_fun
      ((hf.hasMFDerivAt.const_smul a).add (hg.hasMFDerivAt.const_smul b)).mfderiv v
  rw [hd]
  refine ⟨by simp [hfi, hgi], ?_⟩
  simp only [add_re, smul_re, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_mul, zero_add]
    exact mul_pos (by linarith) hgr
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' hfr) (mul_nonneg hb hgr.le)

/-- **Given normalised coordinates extend to all parameters**, unchanged near a closed set. -/
theorem exists_isNormalisedFamilyOn_univ [FiniteDimensional ℝ P] {C : P → ComplexStructure S}
    (hC : ComplexStructure.IsSmoothFamily C) (x : S.carrier) {v : TangentSpace (𝓡 2) x}
    (hv : v ≠ 0) {K U : Set P} (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U)
    {z₀ : P → S.carrier → ℂ} (hz₀ : IsNormalisedFamilyOn C x v z₀ U) :
    ∃ z, IsNormalisedFamilyOn C x v z univ ∧ ∀ p ∈ K, ∀ᶠ q in 𝓝 p, z q = z₀ q := by
  choose V hVo hpV w hw using exists_isNormalisedFamilyOn_nhds hC x hv
  let O : Option P → Set P := fun i => i.elim U fun p => V p ∩ Kᶜ
  let Z : Option P → P → S.carrier → ℂ := fun i => i.elim z₀ w
  have hOo : ∀ i, IsOpen (O i) := by
    rintro (_ | p)
    · exact hU
    · exact (hVo p).inter hK.isOpen_compl
  have hcov : (univ : Set P) ⊆ ⋃ i, O i := fun p _ => by
    by_cases hp : p ∈ K
    · exact mem_iUnion.2 ⟨none, hKU hp⟩
    · exact mem_iUnion.2 ⟨some p, hpV p, hp⟩
  have hZ : ∀ i, IsNormalisedFamilyOn C x v (Z i) (O i) := by
    rintro (_ | p)
    · exact hz₀
    · exact fun q hq => hw p q hq.1
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓘(ℝ, P)) (M := P)
    isClosed_univ O hOo hcov
  have hsum : ∀ q (J : Finset (Option P)), ρ.finsupport q ⊆ J →
      (fun y => ∑ᶠ i, ρ i q • Z i q y) = ∑ i ∈ J, ρ i q • Z i q := by
    intro q J hJ
    funext y
    rw [Finset.sum_apply]
    refine finsum_eq_sum_of_support_subset _ fun i hi => hJ ((ρ.mem_finsupport q).2 ?_)
    exact fun h0 => hi (show ρ i q • Z i q y = 0 by rw [show ρ i q = 0 from h0, zero_smul])
  refine ⟨fun q y => ∑ᶠ i, ρ i q • Z i q y, fun p _ => ?_, fun p hp => ?_⟩
  · set J := ρ.fintsupport p
    have hJ : ∀ i ∈ J, p ∈ O i := fun i hi => hρ i ((ρ.mem_fintsupport_iff _ i).1 hi)
    choose! W hW hWs hWh using fun i (hi : i ∈ J) => (hZ i p (hJ i hi)).2
    refine ⟨?_, ({q | ρ.finsupport q ⊆ J} ×ˢ univ) ∩ ⋂ i ∈ J, W i, ?_, ?_, fun q y hy => ?_⟩
    · have hJp : ρ.finsupport p ⊆ J := ρ.finsupport_subset_fintsupport p
      show IsNormalisedAt x v (fun y => ∑ᶠ i, ρ i p • Z i p y)
      rw [hsum p J hJp]
      exact ((convex_isNormalisedAt x v).sum_mem (fun i _ => ρ.nonneg i p)
        (ρ.sum_finsupport' _ (mem_univ p) hJp) fun i hi =>
          ⟨(contMDiffAt_slice (hWs i hi) (hW i hi)).mdifferentiableAt (by simp),
            (hZ i p (hJ i hi)).1⟩).2
    · exact inter_mem (prod_mem_nhds (ρ.eventually_finsupport_subset p) univ_mem)
        ((biInter_finset_mem J).2 hW)
    · refine ContMDiffOn.congr ?_ fun q hq => congrFun (hsum q.1 J hq.1.1) q.2
      simp only [Finset.sum_apply, Pi.smul_apply]
      refine contMDiffOn_finsetSum fun i hi => ?_
      exact (contDiff_fst.smul contDiff_snd).contMDiff.comp_contMDiffOn
        ((((ρ i).contMDiff.comp contMDiff_fst).contMDiffOn).prodMk_space
          ((hWs i hi).mono fun q hq => mem_iInter₂.1 hq.2 i hi))
    · have hterm : ∀ i ∈ J, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := (C q).Curve)
          (fun y' : S.carrier => (ρ i q : ℂ) * Z i q y') y := fun i hi => by
        have hm : DifferentiableAt ℂ (fun w : ℂ => (ρ i q : ℂ) * w) (Z i q y) :=
          differentiableAt_id.const_mul (ρ i q : ℂ)
        exact hm.mdifferentiableAt.comp (M := (C q).Curve) y
          (hWh i hi q y (mem_iInter₂.1 hy.2 i hi :))
      have key : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := (C q).Curve)
          (∑ i ∈ J, fun y' : S.carrier => (ρ i q : ℂ) * Z i q y') y :=
        Finset.sum_induction _ (fun f : S.carrier → ℂ =>
          MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := (C q).Curve) f y) (fun _ _ hf hg => hf.add hg)
            mdifferentiableAt_const hterm
      refine key.congr_of_eventuallyEq (Eventually.of_forall fun y' => ?_)
      refine (congrFun (hsum q J hy.1.1) y').trans ?_
      exact ((Finset.sum_apply (y' : S.carrier) J fun i => ρ i q • Z i q).trans
        (Finset.sum_congr rfl fun i _ => real_smul)).trans
          (Finset.sum_apply (y' : S.carrier) J fun i y' => (ρ i q : ℂ) * Z i q y').symm
  · have hJ : ρ.fintsupport p ⊆ {none} := fun i hi => by
      have hmem := hρ i ((ρ.mem_fintsupport_iff _ i).1 hi)
      cases i with
      | none => exact Finset.mem_singleton_self _
      | some q => exact absurd hp hmem.2
    filter_upwards [ρ.eventually_finsupport_subset p] with q hq
    show (fun y => ∑ᶠ i, ρ i q • Z i q y) = _
    rw [hsum q {none} (hq.trans hJ), Finset.sum_singleton]
    have h1 := ρ.sum_finsupport' _ (mem_univ q) (hq.trans hJ)
    rw [Finset.sum_singleton] at h1
    rw [h1, one_smul]
    rfl

/-- The part of the surface over a ball in the chart at a point. -/
def chartBall (x : S.carrier) (r : ℝ) : Set S.carrier :=
  (extChartAt (𝓡 2) x).source ∩
    extChartAt (𝓡 2) x ⁻¹' Metric.ball (extChartAt (𝓡 2) x x) r

/-- **Coordinates of a normalised family have domains which are locally uniform.** -/
theorem exists_coordinates_of_isNormalisedFamilyOn [FiniteDimensional ℝ P]
    {C : P → ComplexStructure S} {x : S.carrier} {v : TangentSpace (𝓡 2) x}
    {z : P → S.carrier → ℂ} (hn : IsNormalisedFamilyOn C x v z univ) :
    ∃ E : ∀ p, OpenPartialHomeomorph (C p).Curve ℂ,
      (∀ p, E p ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (C p).Curve) ∧
      (∀ p, x ∈ (E p).source ∧ ∀ y : S.carrier, E p y = z p y) ∧
      ∀ p, ∀ᶠ q : P × S.carrier in 𝓝 (p, x), q.2 ∈ (E q.1).source := by
  set φ := extChartAt (𝓡 2) x
  set e₀ := φ x
  let good : P → ℝ → Prop := fun q r =>
    InjOn (z q) (chartBall x r) ∧ (C q).IsHolomorphicOn (z q) (chartBall x r)
  have hmono : ∀ {r s : ℝ}, r ≤ s → chartBall x r ⊆ chartBall x s := fun hrs =>
    inter_subset_inter_right _ (preimage_mono (Metric.ball_subset_ball hrs))
  have hloc : ∀ p, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ q in 𝓝 p, good q δ := by
    intro p
    obtain ⟨hnp, W, hW, hWs, hWh⟩ := hn p trivial
    obtain ⟨O, hO, hpO, hg, -, hWn, hdiff⟩ := exists_contDiffOn_read hW hWs
    set g : P × EuclideanSpace ℝ (Fin 2) → ℂ := fun a => z a.1 (φ.symm a.2)
    set D := fderiv ℝ g (p, e₀)
    have hbij : Function.Bijective fun w => D (0, w) := by
      have h := bijective_coordinateDifferential_of_preservesAt
        (hnp.preservesAt (C p) (hWh p x (show (p, x) ∈ W from mem_of_mem_nhds hW)))
      rwa [show (coordinateDifferential (z p) x : _ → ℂ) = fun w => D (0, w) from
        funext (hdiff p hpO)] at h
    let G : P × EuclideanSpace ℝ (Fin 2) → P × ℂ := fun a => (a.1, g a)
    have hGd : HasFDerivAt G ((ContinuousLinearMap.fst ℝ P _).prod D) (p, e₀) :=
      hasFDerivAt_fst.prodMk
        ((hg.contDiffAt (hO.mem_nhds hpO)).differentiableAt (by simp)).hasFDerivAt
    have hGb : Function.Bijective ((ContinuousLinearMap.fst ℝ P _).prod D) := by
      refine ⟨fun a b hab => ?_, fun b => ?_⟩
      · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hab
        have h1 : a.1 = b.1 := h1
        refine Prod.ext h1 (sub_eq_zero.1 (hbij.1 ?_))
        show D (0, a.2 - b.2) = D (0, 0)
        rw [show ((0 : P), a.2 - b.2) = a - b from Prod.ext (sub_eq_zero.2 h1).symm rfl,
          Prod.mk_zero_zero, map_zero, map_sub]
        exact sub_eq_zero.2 h2
      · obtain ⟨w, hw⟩ := hbij.2 (b.2 - D (b.1, 0))
        refine ⟨(b.1, w), Prod.ext rfl ?_⟩
        show D (b.1, w) = b.2
        rw [show (b.1, w) = (b.1, (0 : EuclideanSpace ℝ (Fin 2))) + (0, w) by simp, map_add,
          show D (0, w) = _ from hw, add_sub_cancel]
    obtain ⟨N, hN, hNi⟩ := (Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      (eventually_of_mem (hO.mem_nhds hpO) fun a ha =>
        contDiffAt_fst.prodMk (hg.contDiffAt (hO.mem_nhds ha))) hGd hGb).exists_injOn
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hN (hO.mem_nhds hpO))
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [Metric.ball_mem_nhds p hδ] with q hq
    have hmem : ∀ y ∈ chartBall x δ, (q, φ y) ∈ N ∩ O := fun y hy =>
      hball (by rw [← ball_prod_same]; exact ⟨hq, hy.2⟩)
    refine ⟨fun y hy y' hy' heq => φ.injOn hy.1 hy'.1 ?_, fun y hy => hWh q y ?_⟩
    · refine congrArg Prod.snd (hNi (hmem y hy).1 (hmem y' hy').1 (Prod.ext rfl ?_))
      show z q (φ.symm (φ y)) = z q (φ.symm (φ y'))
      rw [φ.left_inv hy.1, φ.left_inv hy'.1]
      exact heq
    · have h := mem_of_mem_nhds (hWn _ (hmem y hy).2)
      rwa [show φ.symm (φ y) = y from φ.left_inv hy.1] at h
  have hconv : ∀ q, Convex ℝ {r : ℝ | 0 < r ∧ good q r} := fun q => by
    refine convex_iff_ordConnected.2 ⟨fun r hr s hs t ht => ⟨hr.1.trans_le ht.1, ?_⟩⟩
    exact ⟨hs.2.1.mono (hmono ht.2), fun y hy => hs.2.2 y (hmono ht.2 hy)⟩
  obtain ⟨r, hr⟩ := exists_continuous_forall_mem_convex_of_local_const hconv fun p => by
    obtain ⟨δ, hδ, h⟩ := hloc p
    exact ⟨δ, h.mono fun q hq => ⟨hδ, hq⟩⟩
  have hopen : ∀ s, IsOpen (chartBall x s) := fun s =>
    (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
      Metric.isOpen_ball
  have hxmem : ∀ s, 0 < s → x ∈ chartBall x s := fun s hs =>
    ⟨mem_extChartAt_source x, Metric.mem_ball_self hs⟩
  choose E hE hsrc _ hEz using fun p =>
    letI := (C p).chartedSpace
    haveI := (C p).isRiemannSurface
    Necks.exists_chart_of_injOn (X := S.carrier) (u := z p) (S := chartBall x (r p)) (hopen _)
      (fun y hy => ((hr p).2.2 y hy).mdifferentiableWithinAt) (hr p).2.1 ⟨x, hxmem _ (hr p).1⟩
  refine ⟨E, hE, fun p => ⟨by rw [hsrc]; exact hxmem _ (hr p).1, hEz p⟩, fun p => ?_⟩
  have h1 : ∀ᶠ q : P × S.carrier in 𝓝 (p, x), dist (φ q.2) e₀ < r q.1 := by
    refine (((continuousAt_extChartAt x).comp (f := fun q : P × S.carrier => q.2) (x := (p, x))
      continuousAt_snd).dist continuousAt_const).eventually_lt
        (r.continuous.continuousAt.comp continuousAt_fst) ?_
    show dist (φ x) e₀ < r p
    rw [dist_self]
    exact (hr p).1
  filter_upwards [h1, continuousAt_snd.eventually (extChartAt_source_mem_nhds (I := 𝓡 2) x)]
    with q hq hqs
  rw [hsrc]
  exact ⟨hqs, hq⟩

end FarTopology.ConformalBlocks

end
