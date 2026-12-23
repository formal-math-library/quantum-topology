import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Precedes
import Canon.Other.Proofs.Lemmas.Manifold.EdgeChart
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.IdealArcProper
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Coordinates along an ideal arc

Near the open part of an ideal arc there are smooth functions `(σ, τ)` with `σ` a fixed parameter
and `τ = 0` along the arc. For an interior arc `τ` grows to the left of the arc; for a boundary arc
it is positive off the boundary and grows inwards. They are glued by a partition of unity, which
keeps these properties since on the arc the derivative of the sum is the sum of the derivatives.

## Main results

* `Canon.IdealArc.exists_glued_coordinates`
* `Canon.IdealArc.exists_local_coordinates`
-/

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Canon

/-- The parameter of the open interval by the whole line, inverse to `Real.sigmoid`. -/
def arcLogit (t : ℝ) : ℝ := Real.log t - Real.log (1 - t)

/-- The parameter of the open interval is smooth. -/
lemma contDiffAt_arcLogit {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : ContDiffAt ℝ ∞ arcLogit t :=
  (Real.contDiffAt_log.2 ht.1.ne').sub
    ((Real.contDiffAt_log.2 (sub_pos.2 ht.2).ne').comp t (contDiffAt_const.sub contDiffAt_id))

/-- The parameter of the open interval undoes the sigmoid. -/
lemma arcLogit_sigmoid (s : ℝ) : arcLogit (Real.sigmoid s) = s := by
  have h : (1 + Real.exp (-s)) ≠ 0 := by positivity
  rw [arcLogit, ← Real.log_div (Real.sigmoid_pos s).ne' (sub_pos.2 (Real.sigmoid_lt_one s)).ne',
    show Real.sigmoid s / (1 - Real.sigmoid s) = Real.exp s by
      rw [Real.sigmoid_def, Real.exp_neg]
      field_simp
      ring]
  exact Real.log_exp s

/-- The sigmoid undoes the parameter of the open interval. -/
lemma sigmoid_arcLogit {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : Real.sigmoid (arcLogit t) = t := by
  obtain ⟨s, rfl⟩ := Real.range_sigmoid.ge ht
  rw [arcLogit_sigmoid]

/-- The parameter of the open interval has positive derivative. -/
lemma deriv_arcLogit_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < deriv arcLogit t := by
  have h1 := Real.hasDerivAt_log ht.1.ne'
  have h2 := (Real.hasDerivAt_log (sub_pos.2 ht.2).ne').comp t ((hasDerivAt_id t).const_sub 1)
  rw [show deriv arcLogit t = _ from (h1.sub h2).deriv]
  have := inv_pos.2 ht.1
  have := inv_pos.2 (sub_pos.2 ht.2)
  linarith

namespace MarkedSurface

variable {S : MarkedSurface}

/-- The differential of a function read in the extended chart at another point. -/
lemma mfderiv_eq_fderivWithin_chart {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : S.carrier → F} {x y : S.carrier} (hx : x ∈ (extChartAt (𝓡∂ 2) y).source)
    (hf : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, F) f x) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, F) f x =
      (fderivWithin ℝ (f ∘ (extChartAt (𝓡∂ 2) y).symm) (range (𝓡∂ 2))
        (extChartAt (𝓡∂ 2) y x)).comp (tangentCoordChange (𝓡∂ 2) x y x) := by
  set e := extChartAt (𝓡∂ 2) y
  have hxc : x ∈ (chartAt (EuclideanHalfSpace 2) y).source := by
    rwa [← extChartAt_source (𝓡∂ 2)]
  have he : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e x
      (tangentCoordChange (𝓡∂ 2) x y x) := by
    have h₁ := (mdifferentiableAt_extChartAt (I := 𝓡∂ 2) hxc).hasMFDerivAt
    rw [← TangentBundle.continuousLinearMapAt_trivializationAt hxc,
      TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hxc] at h₁
    exact h₁
  have hd : DifferentiableWithinAt ℝ (f ∘ e.symm) (range (𝓡∂ 2)) (e x) := by
    have hs := mdifferentiableWithinAt_extChartAt_symm (I := 𝓡∂ 2) (x := y) (e.map_source hx)
    refine mdifferentiableWithinAt_iff_differentiableWithinAt.1 ?_
    exact MDifferentiableWithinAt.comp (e x) (u := univ) (g := f) (f := e.symm)
      (by rw [e.left_inv hx]; exact hf.mdifferentiableWithinAt) hs (subset_univ _)
  have hh : HasMFDerivWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, F) (f ∘ e.symm)
      (range (𝓡∂ 2)) (e x) (fderivWithin ℝ (f ∘ e.symm) (range (𝓡∂ 2)) (e x)) :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.2 hd.hasFDerivWithinAt
  have hcomp := hh.comp x he.hasMFDerivWithinAt (s := univ) fun z _ => by
    show (𝓡∂ 2) (chartAt (EuclideanHalfSpace 2) y z) ∈ range (𝓡∂ 2)
    exact mem_range_self _
  have heq : f =ᶠ[𝓝 x] (f ∘ e.symm) ∘ e :=
    eventually_of_mem ((isOpen_extChartAt_source y).mem_nhds hx) fun z hz => by
      simp only [Function.comp_apply, e.left_inv hz]
  exact ((hasMFDerivWithinAt_univ.1 hcomp).congr_of_eventuallyEq heq).mfderiv

/-- The velocity of a path read in the extended chart at another point. -/
lemma hasDerivAt_extChartAt_comp {γ : ℝ → S.carrier} {u : ℝ} {y : S.carrier}
    (hx : γ u ∈ (extChartAt (𝓡∂ 2) y).source) (hγ : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) γ u) :
    HasDerivAt (fun v => extChartAt (𝓡∂ 2) y (γ v))
      (tangentCoordChange (𝓡∂ 2) (γ u) y (γ u)
        (mfderiv 𝓘(ℝ) (𝓡∂ 2) γ u (1 : ℝ)) : EuclideanSpace ℝ (Fin 2)) u := by
  have hxc : γ u ∈ (chartAt (EuclideanHalfSpace 2) y).source := by
    rwa [← extChartAt_source (𝓡∂ 2)]
  have h₁ := (mdifferentiableAt_extChartAt (I := 𝓡∂ 2) hxc).hasMFDerivAt
  rw [← TangentBundle.continuousLinearMapAt_trivializationAt hxc,
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hxc] at h₁
  set V : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ) (𝓡∂ 2) γ u
  have h₂ : HasFDerivAt (fun v => extChartAt (𝓡∂ 2) y (γ v))
      ((tangentCoordChange (𝓡∂ 2) (γ u) y (γ u)).comp V) u :=
    hasMFDerivAt_iff_hasFDerivAt.1 (h₁.comp u hγ.hasMFDerivAt)
  exact h₂.hasDerivAt

end MarkedSurface

namespace IdealArc

variable {S : MarkedSurface} (a : IdealArc S)

/-- The velocity of an ideal arc. -/
abbrev velocity (t : ℝ) : EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ) (𝓡∂ 2) a.toFun t (1 : ℝ)

/-- A function which along the arc is the fixed parameter and zero has differential taking the
velocity to the derivative of the parameter and zero. -/
lemma mfderiv_velocity {Φ : S.carrier → ℝ × ℝ} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hΦ : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) Φ (a t))
    (h : ∀ᶠ u in 𝓝 t, Φ (a u) = (arcLogit u, 0)) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) Φ (a t) (a.velocity t) = (deriv arcLogit t, (0 : ℝ)) := by
  have hm : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) a.toFun t :=
    (a.contMDiffOn.contMDiffAt (isOpen_Ioo.mem_nhds ht)).mdifferentiableAt (by simp)
  set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) Φ (a t)
  set V : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ) (𝓡∂ 2) a.toFun t
  have h0 : HasFDerivAt (fun u => Φ (a u)) (L.comp V) t :=
    hasMFDerivAt_iff_hasFDerivAt.1 (hΦ.hasMFDerivAt.comp t hm.hasMFDerivAt)
  have h1 : HasDerivAt (fun u => Φ (a u)) (L (V 1)) t := h0.hasDerivAt
  have h2 : HasDerivAt (fun u => (arcLogit u, (0 : ℝ))) (deriv arcLogit t, (0 : ℝ)) t :=
    ((contDiffAt_arcLogit ht).differentiableAt (by simp)).hasDerivAt.prodMk (hasDerivAt_const t 0)
  exact h1.unique (HasDerivAt.congr_of_eventuallyEq h2 h)

/-- Local coordinates along an arc, with prescribed values of the transversal coordinate and
positive derivative in prescribed directions, glue to coordinates along the whole arc. -/
theorem exists_glued_coordinates {C : S.carrier → Set ℝ}
    (hadd : ∀ x, ∀ b ∈ C x, ∀ c ∈ C x, b + c ∈ C x)
    (hmul : ∀ x, ∀ r > (0 : ℝ), ∀ b ∈ C x, r * b ∈ C x)
    {D : ℝ → Set (EuclideanSpace ℝ (Fin 2))} {V : Set S.carrier}
    (hloc : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ (U : Set S.carrier) (Φ : S.carrier → ℝ × ℝ), IsOpen U ∧
      a t ∈ U ∧ U ⊆ V ∧ ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ Φ U ∧
      (∀ x ∈ U, (Φ x).2 ∈ C x) ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, a u ∈ U → Φ (a u) = (arcLogit u, 0)) ∧
      ∀ u ∈ Ioo (0 : ℝ) 1, a u ∈ U → ∀ w ∈ D u,
        0 < (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) Φ (a u) w : ℝ × ℝ).2) :
    ∃ (W : Set S.carrier) (Φ : S.carrier → ℝ × ℝ), IsOpen W ∧ a.inner ⊆ W ∧ W ⊆ V ∧
      Disjoint W S.marked ∧ ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ Φ W ∧
      (∀ x ∈ W, (Φ x).2 ∈ C x) ∧ (∀ u ∈ Ioo (0 : ℝ) 1, Φ (a u) = (arcLogit u, 0)) ∧
      ∀ u ∈ Ioo (0 : ℝ) 1, ∀ w ∈ D u, 0 < (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) Φ (a u) w : ℝ × ℝ).2 := by
  classical
  choose U Φ hU hmem hUV hΦ hC harc hD using hloc
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have : SecondCountableTopology S.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S.carrier
  have : LocallyCompactSpace S.punctured := S.punctured.2.locallyCompactSpace
  have hs : IsClosed (range a.openPart) := a.isClosedEmbedding_openPart.isClosed_range
  let U' : Ioo (0 : ℝ) 1 → Set S.punctured := fun t => Subtype.val ⁻¹' U t t.2
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡∂ 2) hs U'
    (fun t => (hU t t.2).preimage continuous_subtype_val) (by
      rintro _ ⟨t, rfl⟩
      exact mem_iUnion.2 ⟨t, hmem t t.2⟩)
  let R : Ioo (0 : ℝ) 1 → S.carrier → ℝ := fun i x =>
    if h : x ∈ S.punctured then ρ i ⟨x, h⟩ else 0
  let P : Set S.punctured := {p | 0 < ∑ᶠ i, ρ i p}
  let W : Set S.carrier := Subtype.val '' P
  let Ψ : S.carrier → ℝ × ℝ := fun x => ∑ᶠ i, R i x • Φ i i.2 x
  have hR : ∀ i (p : S.punctured), R i p = ρ i p := fun i p => dif_pos p.2
  have hPo : IsOpen P := isOpen_lt continuous_const ρ.contMDiff_sum.continuous
  have hWo : IsOpen W := S.punctured.2.isOpenMap_subtype_val _ hPo
  have hne : ∀ p : S.punctured, p ∈ P → (ρ.finsupport p).Nonempty := fun p hp => by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    have hz : ∀ i, ρ i p = 0 := fun i => by_contra fun hi => by
      simpa [h0] using (ρ.mem_finsupport p).2 hi
    exact (show 0 < ∑ᶠ i, ρ i p from hp).ne' (by simp [hz])
  have hsupp : ∀ (p : S.punctured) i, i ∈ ρ.fintsupport p → (p : S.carrier) ∈ U i i.2 :=
    fun p i hi => hρ i ((ρ.mem_fintsupport_iff p i).1 hi)
  have hsum : ∀ p : S.punctured, Ψ p = ∑ i ∈ ρ.finsupport p, ρ i p • Φ i i.2 p := fun p => by
    simp only [Ψ, hR]
    exact (ρ.sum_finsupport_smul_eq_finsum p
      (fun (i : Ioo (0 : ℝ) 1) (q : S.punctured) => Φ i i.2 q)).symm
  -- near a point the sum is a finite one
  have hloc' : ∀ p : S.punctured, ∀ᶠ x in 𝓝 (p : S.carrier),
      Ψ x = ∑ i ∈ ρ.fintsupport p, R i x • Φ i i.2 x := fun p => by
    rw [← S.punctured.2.isOpenEmbedding_subtypeVal.map_nhds_eq]
    refine eventually_map.2 ?_
    filter_upwards [ρ.eventually_finsupport_subset p] with q hq
    rw [hsum q]
    simp only [hR]
    refine Finset.sum_subset hq fun i _ hi => ?_
    rw [ρ.mem_finsupport, Function.mem_support, not_not] at hi
    rw [hi, zero_smul]
  have hRs : ∀ i (p : S.punctured), ContMDiffAt (𝓡∂ 2) 𝓘(ℝ) ∞ (R i) (p : S.carrier) := fun i p => by
    rw [← contMDiffAt_subtype_iff]
    exact ((ρ i).contMDiff p).congr_of_eventuallyEq (Eventually.of_forall fun q => hR i q)
  have hterm : ∀ (p : S.punctured) i, i ∈ ρ.fintsupport p →
      ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ (fun x => R i x • Φ i i.2 x) (p : S.carrier) :=
    fun p i hi => (hRs i p).smul
      ((hΦ i i.2).contMDiffAt ((hU i i.2).mem_nhds (hsupp p i hi)))
  have hΨs : ∀ p : S.punctured, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ Ψ (p : S.carrier) := fun p =>
    (contMDiffAt_finsetSum (fun i hi => hterm p i hi)).congr_of_eventuallyEq (hloc' p)
  have harc1 : ∀ u : Ioo (0 : ℝ) 1, ∑ᶠ i, ρ i (a.openPart u) = 1 := fun u =>
    ρ.sum_eq_one (mem_range_self u)
  have harcP : ∀ u : Ioo (0 : ℝ) 1, a.openPart u ∈ P := fun u => by
    show 0 < ∑ᶠ i, ρ i (a.openPart u)
    rw [harc1]; exact one_pos
  have hval : ∀ u : Ioo (0 : ℝ) 1, Ψ (a u) = (arcLogit u, 0) := fun u => by
    have e : ∀ i ∈ ρ.finsupport (a.openPart u), Φ i i.2 (a u) = (arcLogit u, 0) := fun i hi =>
      harc i i.2 u u.2 (hsupp (a.openPart u) i (ρ.finsupport_subset_fintsupport _ hi))
    rw [show a u = ((a.openPart u : S.punctured) : S.carrier) from rfl, hsum]
    simp only [show a u = ((a.openPart u : S.punctured) : S.carrier) from rfl] at e
    rw [Finset.sum_congr rfl fun i hi => congrArg (ρ i (a.openPart u) • ·) (e i hi),
      ← Finset.sum_smul, ρ.sum_finsupport _ (mem_range_self u), one_smul]
  refine ⟨W, Ψ, hWo, ?_, ?_, ?_, ?_, ?_, fun u hu => hval ⟨u, hu⟩, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨a.openPart ⟨t, ht⟩, harcP _, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨i, hi⟩ := hne p hp
    exact hUV i i.2 (hsupp p i (ρ.finsupport_subset_fintsupport _ hi))
  · exact disjoint_left.2 fun x ⟨p, _, hpx⟩ hx => p.2 (hpx ▸ hx)
  · rintro _ ⟨p, -, rfl⟩
    exact (hΨs p).contMDiffWithinAt
  · rintro _ ⟨p, hp, rfl⟩
    rw [hsum, Prod.snd_sum]
    refine Finset.sum_induction_nonempty _ (· ∈ C (p : S.carrier))
      (fun b c hb hc => hadd _ b hb c hc) (hne p hp) fun i hi => ?_
    have hpos : 0 < ρ i p := (ρ.nonneg i p).lt_of_ne' ((ρ.mem_finsupport p).1 hi)
    exact hmul _ _ hpos _ (hC i i.2 _ (hsupp p i (ρ.finsupport_subset_fintsupport _ hi)))
  · intro u hu w hw
    set p := a.openPart ⟨u, hu⟩
    have hp : (p : S.carrier) = a u := rfl
    set T := ρ.fintsupport p
    have hat : ∀ i ∈ T, MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) (fun x => R i x • Φ i i.2 x) (a u) :=
      fun i hi => (hterm p i hi).mdifferentiableAt (by simp)
    have hΦd : ∀ i ∈ T, MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) (Φ i i.2) (a u) := fun i hi =>
      (((hΦ i i.2).contMDiffAt ((hU i i.2).mem_nhds (hsupp p i hi)))).mdifferentiableAt (by simp)
    have hTd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) (fun x => ∑ i ∈ T, R i x • Φ i i.2 x) (a u) :=
      (contMDiffAt_finsetSum (fun i hi => hterm p i hi)).mdifferentiableAt (by simp)
    have hsrc : a u ∈ (extChartAt (𝓡∂ 2) (a u)).source := mem_extChartAt_source (a u)
    have hev : Ψ =ᶠ[𝓝 (a u)] fun x => ∑ i ∈ T, R i x • Φ i i.2 x := hloc' p
    rw [MarkedSurface.mfderiv_eq_fderivWithin_chart hsrc (hTd.congr_of_eventuallyEq hev)]
    set e := extChartAt (𝓡∂ 2) (a u)
    set z := e (a u)
    have hez : e.symm z = a u := e.left_inv hsrc
    have hz : UniqueDiffWithinAt ℝ (range (𝓡∂ 2)) z :=
      (𝓡∂ 2).uniqueDiffOn z (mem_range_self _)
    have hdiff : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : S.carrier → F},
        MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, F) f (a u) →
        HasFDerivWithinAt (f ∘ e.symm) (fderivWithin ℝ (f ∘ e.symm) (range (𝓡∂ 2)) z)
          (range (𝓡∂ 2)) z := fun {F _ _ f} hf => by
      refine DifferentiableWithinAt.hasFDerivWithinAt ?_
      exact mdifferentiableWithinAt_iff_differentiableWithinAt.1
        (MDifferentiableWithinAt.comp z (u := univ) (g := f) (f := e.symm)
          (by rw [hez]; exact hf.mdifferentiableWithinAt)
          (mdifferentiableWithinAt_extChartAt_symm (e.map_source hsrc)) (subset_univ _))
    set L : Ioo (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ := fun i =>
      fderivWithin ℝ (Φ i i.2 ∘ e.symm) (range (𝓡∂ 2)) z
    set K : Ioo (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun i =>
      fderivWithin ℝ (R i ∘ e.symm) (range (𝓡∂ 2)) z
    have hsumd : HasFDerivWithinAt ((fun x => ∑ i ∈ T, R i x • Φ i i.2 x) ∘ e.symm)
        (∑ i ∈ T, (R i (a u) • L i + (K i).smulRight (Φ i i.2 (a u)))) (range (𝓡∂ 2)) z := by
      refine HasFDerivWithinAt.fun_sum fun i hi => ?_
      have h1 := hdiff ((hRs i p).mdifferentiableAt (by simp))
      have h2 := hdiff (hΦd i hi)
      have h3 := h1.smul h2
      simp only [Function.comp_apply, hez] at h3
      exact h3
    have hA : tangentCoordChange (𝓡∂ 2) (a u) (a u) (a u) w = w :=
      tangentCoordChange_self hsrc
    have hev' : Ψ ∘ e.symm =ᶠ[𝓝[range (𝓡∂ 2)] z]
        (fun x => ∑ i ∈ T, R i x • Φ i i.2 x) ∘ e.symm := by
      have hcs : ContinuousWithinAt e.symm (range (𝓡∂ 2)) z :=
        (mdifferentiableWithinAt_extChartAt_symm (e.map_source hsrc)).continuousWithinAt
      exact (hez ▸ hcs.tendsto).eventually hev
    rw [hev'.fderivWithin_eq (by simp only [Function.comp_apply, hez]; exact hev.self_of_nhds),
      hsumd.fderivWithin hz]
    change 0 < ((∑ i ∈ T, (R i (a u) • L i + (K i).smulRight (Φ i i.2 (a u))))
      (tangentCoordChange (𝓡∂ 2) (a u) (a u) (a u) w)).2
    rw [hA, sum_apply, Prod.snd_sum]
    have hterm2 : ∀ i ∈ T,
        ((R i (a u) • L i + (K i).smulRight (Φ i i.2 (a u))) w).2 = ρ i p * (L i w).2 := by
      intro i hi
      simp [harc i i.2 u hu (hsupp p i hi), ← hR i p, hp]
    rw [Finset.sum_congr rfl hterm2]
    have hL : ∀ i ∈ T, 0 < (L i w).2 := fun i hi => by
      have := hD i i.2 u hu (hsupp p i hi) w hw
      rw [MarkedSurface.mfderiv_eq_fderivWithin_chart hsrc (hΦd i hi)] at this
      change 0 < (L i (tangentCoordChange (𝓡∂ 2) (a u) (a u) (a u) w)).2 at this
      rwa [hA] at this
    refine Finset.sum_pos' (fun i hi => mul_nonneg (ρ.nonneg i p) (hL i hi).le) ?_
    obtain ⟨i, hi⟩ := hne p (harcP _)
    have hiT := ρ.finsupport_subset_fintsupport p hi
    exact ⟨i, hiT, mul_pos ((ρ.nonneg i p).lt_of_ne' ((ρ.mem_finsupport p).1 hi)) (hL i hiT)⟩

/-- Coordinates near a point of an arc in a chart: the parameter read from a direction, and the
transversal deviation from the arc. -/
theorem exists_local_coordinates {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ (η : ℝ → ℝ) (U : Set S.carrier) (c : EuclideanSpace ℝ (Fin 2)), IsOpen U ∧ a t ∈ U ∧
      U ⊆ (extChartAt (𝓡∂ 2) (a t)).source ∧ Disjoint U S.marked ∧ c = a.velocity t ∧
      ContDiffAt ℝ ∞ η (Inner.inner ℝ c (extChartAt (𝓡∂ 2) (a t) (a t))) ∧
      ContMDiffOn (𝓡∂ 2) 𝓘(ℝ) ∞
        (fun x => arcLogit (η (Inner.inner ℝ c (extChartAt (𝓡∂ 2) (a t) x)))) U ∧
      ContMDiffOn (𝓡∂ 2) 𝓘(ℝ) ∞ (fun x => η (Inner.inner ℝ c (extChartAt (𝓡∂ 2) (a t) x))) U ∧
      (∀ x ∈ U, η (Inner.inner ℝ c (extChartAt (𝓡∂ 2) (a t) x)) ∈ Ioo (0 : ℝ) 1) ∧
      (∀ x ∈ U, a (η (Inner.inner ℝ c (extChartAt (𝓡∂ 2) (a t) x))) ∈
        (extChartAt (𝓡∂ 2) (a t)).source) ∧
      ∀ u ∈ Ioo (0 : ℝ) 1, a u ∈ U →
        η (Inner.inner ℝ c (extChartAt (𝓡∂ 2) (a t) (a u))) = u ∧
        0 < Inner.inner ℝ c (tangentCoordChange (𝓡∂ 2) (a u) (a t) (a u) (a.velocity u)) := by
  set e := extChartAt (𝓡∂ 2) (a t)
  have hsrc : a t ∈ e.source := mem_extChartAt_source (a t)
  set c := a.velocity t
  set g : ℝ → ℝ := fun u => Inner.inner ℝ c (e (a u))
  have ha : ∀ u ∈ Ioo (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ) (𝓡∂ 2) ∞ a.toFun u := fun u hu =>
    a.contMDiffOn.contMDiffAt (isOpen_Ioo.mem_nhds hu)
  have he : ∀ u ∈ Ioo (0 : ℝ) 1, a u ∈ e.source → HasDerivAt g
      (Inner.inner ℝ c (tangentCoordChange (𝓡∂ 2) (a u) (a t) (a u) (a.velocity u))) u := by
    intro u hu hus
    have := (MarkedSurface.hasDerivAt_extChartAt_comp hus
      ((ha u hu).mdifferentiableAt (by simp)))
    exact (innerSL ℝ c).hasFDerivAt.comp_hasDerivAt u this
  have hpos : 0 < Inner.inner ℝ c (tangentCoordChange (𝓡∂ 2) (a t) (a t) (a t) c) := by
    rw [show tangentCoordChange (𝓡∂ 2) (a t) (a t) (a t) c = c from tangentCoordChange_self hsrc,
      real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.2 (a.immersion t ht)) 2
  have hgt := he t ht hsrc
  have hgs' : ∀ u ∈ Ioo (0 : ℝ) 1, a u ∈ e.source → ContDiffAt ℝ ∞ g u := fun u hu hus => by
    have : ContDiffAt ℝ ∞ (fun v => e (a v)) u :=
      ContMDiffAt.contDiffAt ((contMDiffAt_extChartAt' (by simpa [e] using hus)).comp u (ha u hu))
    exact (innerSL ℝ c).contDiff.contDiffAt.comp u this
  have hgs : ContDiffAt ℝ ∞ g t := hgs' t ht hsrc
  set A : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hpos.ne')
  have hgA : HasFDerivAt g (A : ℝ →L[ℝ] ℝ) t :=
    hgt.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v => by simp [A]; exact Or.inl rfl)
  set η := hgs.localInverse hgA (by simp)
  have hη : ContDiffAt ℝ ∞ η (g t) := hgs.to_localInverse hgA (by simp)
  have hηt : η (g t) = t := hgs.localInverse_apply_image hgA (by simp)
  have hleft : ∀ᶠ u in 𝓝 t, η (g u) = u :=
    (hgs.hasStrictFDerivAt' hgA (by simp)).eventually_left_inverse
  -- the inverse is smooth near the value, not only at it
  have hdir : ∀ᶠ u in 𝓝 t, 0 < deriv g u :=
    (((hgs.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
      continuousAt_const).eventually_const_lt (by
        show 0 < fderiv ℝ g t 1
        rw [hgt.hasFDerivAt.fderiv]
        simpa using hpos))
  have hηev : ∀ᶠ b in 𝓝 (g t), ContDiffAt ℝ ∞ η b := by
    set P := hgs.toOpenPartialHomeomorph g hgA (by simp)
    have hPt : g t ∈ P.target := hgs.image_mem_toOpenPartialHomeomorph_target hgA (by simp)
    filter_upwards [P.open_target.mem_nhds hPt, hη.continuousAt.eventually (p := fun u =>
      0 < deriv g u ∧ u ∈ Ioo (0 : ℝ) 1 ∧ a u ∈ e.source) (by
        rw [hηt]
        exact hdir.and ((isOpen_Ioo.eventually_mem ht).and
          ((ha t ht).continuousAt.eventually_mem ((isOpen_extChartAt_source _).mem_nhds hsrc))))]
      with b hb ⟨hd, hu, hus⟩
    have hdu : HasFDerivAt g (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hd.ne') :
        ℝ →L[ℝ] ℝ) (η b) :=
      ((hgs' _ hu hus).differentiableAt (by simp)).hasDerivAt.hasFDerivAt.congr_fderiv
        (ContinuousLinearMap.ext fun v => by simp)
    exact P.contDiffAt_symm hb hdu (hgs' _ hu hus)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
    (((hgt.continuousAt.eventually
        hηev).and hleft).and
      ((isOpen_Ioo.eventually_mem ht).and
        ((ha t ht).continuousAt.eventually_mem ((isOpen_extChartAt_source _).mem_nhds hsrc))))
  -- the velocity stays on the side of `c`
  obtain ⟨r', hr', hdir'⟩ := Metric.eventually_nhds_iff.1 hdir
  have hpar : ∀ᶠ x in 𝓝 (a t), ∀ u ∈ Icc (0 : ℝ) 1, a u = x → u ∈ Metric.ball t (min r r') :=
    a.eventually_parameter_mem ht Metric.isOpen_ball (Metric.mem_ball_self (lt_min hr hr'))
  have hcont : ContinuousAt (fun x => Inner.inner ℝ c (e x)) (a t) :=
    (innerSL ℝ c).continuous.continuousAt.comp (continuousAt_extChartAt (a t))
  obtain ⟨U, hU, hUo, htU⟩ := eventually_nhds_iff.1
    ((((isOpen_extChartAt_source (a t)).eventually_mem hsrc).and
      (hcont.eventually hηev)).and
      (((ContinuousAt.comp (g := η) (x := a t) hη.continuousAt hcont).eventually_mem
        (Metric.ball_mem_nhds _ hr)).and
        ((S.marked.finite_toSet.isClosed.isOpen_compl.eventually_mem
          (a.notMem_marked t ht)).and hpar)))
  have hmem : ∀ x ∈ U, η (Inner.inner ℝ c (e x)) ∈ Ioo (0 : ℝ) 1 := fun x hx => by
    have := (hU x hx).2.1
    rw [Function.comp_apply, hηt] at this
    exact (hball this).2.1
  have hηs : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ) ∞ (fun x => η (Inner.inner ℝ c (e x))) U := fun x hx => by
    refine ContMDiffAt.contMDiffWithinAt ?_
    refine ContMDiffAt.comp x (g := η) (hU x hx).1.2.contMDiffAt ?_
    exact (innerSL ℝ c).contDiff.contMDiff.contMDiffAt.comp x
      (contMDiffAt_extChartAt' (by simpa [e] using (hU x hx).1.1))
  refine ⟨η, U, c, hUo, htU, fun x hx => (hU x hx).1.1,
    disjoint_left.2 fun x hx => (hU x hx).2.2.1, rfl, hη,
    fun x hx => (contDiffAt_arcLogit (hmem x hx)).contMDiffAt.comp_contMDiffWithinAt x (hηs x hx),
    hηs, hmem, fun x hx => ?_, fun u hu hux => ?_⟩
  · have := (hU x hx).2.1
    rw [Function.comp_apply, hηt] at this
    exact (hball this).2.2
  · have hu' := (hU _ hux).2.2.2 u (Ioo_subset_Icc_self hu) rfl
    rw [Metric.mem_ball, lt_min_iff] at hu'
    exact ⟨(hball hu'.1).1.2, by rw [← (he u hu (hball hu'.1).2.2).deriv]; exact hdir' hu'.2⟩

end IdealArc

end Canon

end
