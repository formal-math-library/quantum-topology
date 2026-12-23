import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.MeridianLinking
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.SeifertTube
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.SurgeredGroup
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.UnimodularSurgery
import Canon.Other.Proofs.Lemmas.Topology.FreeHomotopyClass

/-!
# The longitudes of the tubes about a link

A longitude of any tube about a component of a link in general position is, up to conjugation,
the framed longitude of the component in the meridians of the arcs, for the framing that the tube
realises: it is homotopic, off the link, to the component shifted upwards turned a number of
times round the component, and this number is read from the linking number with the component.

## Main results

* `Canon.Link.exists_verticalTorus`
* `Canon.LinkDiagram.Visits.isConj_framedLongitude`
-/

noncomputable section

open Set Filter Topology Real
open scoped ContDiff unitInterval

namespace Canon

open SolidTorus Link.IsOpenTubeFamily

namespace Link

/-- About each component of a generic link there is a small torus that carries the small ellipse
and the component shifted upwards, and every longitude of every tube about the component is
homotopic off the link to a curve on it that goes once along the component. -/
theorem exists_verticalTorus {L : Link} (hgen : L.IsGeneric) (i : Fin L.numComponents) (t₀ : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ, 0 < ρ ∧ ρ ≤ ε ∧ ∃ Φ : C(Torus, ↥L.complement),
      (∀ u : ℝ, (Φ (1, Circle.exp (2 * π * u))).1 = L.normalCircle i t₀ ρ u) ∧
      (∀ s : ℝ, (Φ (Circle.exp (2 * π * s), 1)).1 = L.curve i (t₀ + s) + ρ • !₂[0, 0, 1]) ∧
      ∀ τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3), L.IsOpenTubeFamily τ →
        ∀ r : ℝ, 0 < r → ∀ γ : C(Circle, ↥L.complement),
          (∀ t : ℝ, (γ (Circle.exp (2 * π * t))).1 = τ i (t, (r : ℂ))) →
            ∃ b : ℤ, γ.Homotopic (Φ.comp (torusCurve b 1)) := by
  have hv : ∀ j, ∀ t c : ℝ,
      (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) ≠ c • deriv (L.curve j) t := by
    intro j t c e
    have himm : ((deriv (L.curve j) t 0, deriv (L.curve j) t 1) : ℝ × ℝ) ≠ 0 :=
      L.deriv_shadow j t ▸ hgen.immersed j t
    have e0 := congrArg (· 0) e
    have e1 := congrArg (· 1) e
    have e2 := congrArg (· 2) e
    simp at e0 e1 e2
    rcases e0 with rfl | e0
    · simp at e2
    rcases e1 with rfl | e1
    · simp at e2
    exact himm (Prod.ext e0 e1)
  obtain ⟨δ, f, hδ, hδε, hf, hfv, hfc, -⟩ :=
    L.exists_tubeMaps_along (v := fun _ _ => !₂[0, 0, 1]) (fun _ => contDiff_const)
      (fun _ _ => rfl) hv hε
  have hfi : IsOpenEmbedding (f i) := by
    refine hf.comp (f := fun p => (i, p)) (.of_continuous_injective_isOpenMap (by fun_prop)
      (fun _ _ e => (Prod.ext_iff.1 e).2) fun s hs => ?_)
    convert (isOpen_discrete ({i} : Set (Fin L.numComponents))).prod hs using 1
    ext ⟨j, z, w⟩
    simp [eq_comm, and_comm]
  have hmem : ∀ z (w : ℂ), w ≠ 0 → f i (z, w) ∈ L.complement := fun z w hw h => by
    obtain ⟨j, t, e⟩ := mem_iUnion.1 h
    obtain ⟨z', hz'⟩ := (hfc j).symm.subset ⟨t, rfl⟩
    exact hw (congrArg (fun p => p.2.2)
      (hf.injective (a₁ := (i, z, w)) (a₂ := (j, z', 0)) (e.symm.trans hz'.symm)))
  have hzero : ∀ t : ℝ, f i (Circle.exp (2 * π * t), 0) = L.curve i t := fun t => by
    rw [hfv i (t, 0)]
    have : OpenPartialHomeomorph.univBall (0 : ℂ) δ 0 = 0 := by simp
    simp [this, tubeCoordinates]
  have hval : ∀ (s : ℝ) (u : Circle), f i (Circle.exp (2 * π * (t₀ + s)), (u : ℂ)) =
      tubeCoordinates (L.curve i) (fun _ => !₂[0, 0, 1])
        (t₀ + s, ((δ * (√2)⁻¹ : ℝ) : ℂ) * u) := fun s u => by
    rw [hfv i (t₀ + s, (u : ℂ)), OpenPartialHomeomorph.univBall, dif_pos hδ]
    show tubeCoordinates _ _ (t₀ + s, δ • ((√(1 + ‖(u : ℂ)‖ ^ 2))⁻¹ • (u : ℂ)) +ᵥ (0 : ℂ)) = _
    rw [vadd_eq_add, add_zero, smul_smul, Circle.norm_coe, one_pow, one_add_one_eq_two,
      Complex.real_smul]
  set c₀ : Circle := Circle.exp (2 * π * t₀)
  let Φ : C(Torus, ↥L.complement) :=
    ⟨fun p => ⟨f i (c₀ * p.1, (p.2 : ℂ)), hmem _ _ (Circle.coe_ne_zero _)⟩,
      (hfi.continuous.comp (by fun_prop)).subtype_mk _⟩
  refine ⟨δ * (√2)⁻¹, by positivity, le_trans (mul_le_of_le_one_right hδ.le
    (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 one_le_two))) hδε, Φ, fun u => ?_, fun s => ?_,
    fun τ hτ r hr γ hγ => ?_⟩
  · show f i (c₀ * 1, _) = _
    rw [mul_one, show c₀ = Circle.exp (2 * π * (t₀ + 0)) by rw [add_zero], hval]
    rw [show ((Circle.exp (2 * π * u) : Circle) : ℂ) =
        ⟨Real.cos (2 * π * u), Real.sin (2 * π * u)⟩ from
      Complex.ext ((congrArg Complex.re (Circle.coe_exp _)).trans (Complex.exp_ofReal_mul_I_re _))
        ((congrArg Complex.im (Circle.coe_exp _)).trans (Complex.exp_ofReal_mul_I_im _))]
    simp only [tubeCoordinates, Complex.re_ofReal_mul, Complex.im_ofReal_mul, add_zero]
    simp [normalCircle, normalVector, cross_apply]
  · show f i (c₀ * _, _) = _
    rw [← Circle.exp_add, ← mul_add, hval, Circle.coe_one, mul_one]
    simp only [tubeCoordinates, Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero]
  -- the tube near its core lies in the vertical one
  let F : Circle × ℂ → EuclideanSpace ℝ (Fin 3) := onSolidTorus (τ i)
  have hFc : Continuous F := continuous_onSolidTorus (hτ.periodic i) (hτ.smooth i).continuous
  have hFt : ∀ (t : ℝ) (w : ℂ), F (Circle.exp (2 * π * t), w) = τ i (t, w) := fun t w =>
    onSolidTorus_tubeCover (hτ.periodic i) (t, w)
  have hexp : ∀ z : Circle, ∃ t : ℝ, Circle.exp (2 * π * t) = z := fun z =>
    ⟨(z : ℂ).arg / (2 * π), by rw [mul_div_cancel₀ _ two_pi_pos.ne', Circle.exp_arg]⟩
  have hF0 : ∀ z, F (z, 0) = f i (z, 0) := fun z => by
    obtain ⟨t, rfl⟩ := hexp z
    rw [hFt, hτ.core, hzero]
  have hFoff : ∀ z (w : ℂ), w ≠ 0 → F (z, w) ∈ L.complement := fun z w hw h => by
    obtain ⟨j, t, e⟩ := mem_iUnion.1 h
    obtain ⟨s, rfl⟩ := hexp z
    rw [hFt, ← hτ.core] at e
    exact hw (hτ.eq_imp _ _ _ _ e).2.1.symm
  obtain ⟨U, V, -, hVo, hU, hV0, hUV⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
    (isCompact_singleton (x := (0 : ℂ))) (hfi.isOpen_range.preimage hFc) fun p hp => by
      obtain ⟨z, w⟩ := p
      obtain rfl : w = 0 := hp.2
      exact ⟨(z, 0), (hF0 z).symm⟩
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hVo 0 (hV0 rfl)
  set r₀ := η / 2 with hr₀
  have hr₀pos : 0 < r₀ := by positivity
  have hin : ∀ p : I × Circle, F (p.2, ((p.1 * r₀ : ℝ) : ℂ)) ∈ range (f i) := fun p =>
    hUV ⟨hU (mem_univ _), hball <| by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by
        exact mul_nonneg p.1.2.1 hr₀pos.le)]
      calc (p.1 : ℝ) * r₀ ≤ 1 * r₀ := mul_le_mul_of_nonneg_right p.1.2.2 hr₀pos.le
        _ < η := by linarith⟩
  let e := hfi.isEmbedding.toHomeomorph
  let q : C(I × Circle, Circle × ℂ) := ⟨fun p => e.symm ⟨_, hin p⟩,
    e.symm.continuous.comp ((hFc.comp (by fun_prop)).subtype_mk _)⟩
  have hq : ∀ p, f i (q p) = F (p.2, ((p.1 * r₀ : ℝ) : ℂ)) := fun p =>
    congrArg Subtype.val (e.apply_symm_apply ⟨_, hin p⟩)
  have hq0 : ∀ z, q (0, z) = (z, 0) := fun z => hfi.injective (by
    rw [hq]
    simp [hF0])
  have hq1 : ∀ z, (q (1, z)).2 ≠ 0 := fun z h => by
    have h1 : F (z, (r₀ : ℂ)) = f i ((q (1, z)).1, 0) := by
      rw [← h]
      exact (by simpa using (hq (1, z)).symm)
    refine hFoff z (r₀ : ℂ) (by simpa using hr₀pos.ne') (h1 ▸ ?_)
    obtain ⟨s, hs⟩ := hexp (q (1, z)).1
    rw [← hs, hzero]
    exact mem_iUnion.2 ⟨i, mem_range_self s⟩
  have humem : ∀ z, (q (1, z)).2 / (‖(q (1, z)).2‖ : ℂ) ∈ Submonoid.unitSphere ℂ := fun z => by
    simp [Submonoid.unitSphere, hq1 z]
  let u : C(Circle, Circle) :=
    ⟨fun z => ⟨(q (1, z)).2 / (‖(q (1, z)).2‖ : ℂ), humem z⟩,
      ((continuous_snd.comp (q.continuous.comp (by fun_prop))).div
        (Complex.continuous_ofReal.comp
          (continuous_norm.comp (continuous_snd.comp (q.continuous.comp (by fun_prop)))))
        fun z => by simpa using hq1 z).subtype_mk humem⟩
  have hu : ∀ z, (‖(q (1, z)).2‖ : ℂ) * (u z : ℂ) = (q (1, z)).2 := fun z =>
    mul_div_cancel₀ _ (by simpa using hq1 z)
  obtain ⟨θ, b, hθ⟩ := exists_eq_exp_mul_zpow u
  refine ⟨b, ?_⟩
  let A : C(Circle, Torus) :=
    ⟨fun z => (c₀⁻¹ * (q (1, z)).1, u z), (continuous_const.mul
      (continuous_fst.comp (q.continuous.comp (by fun_prop)))).prodMk u.continuous⟩
  have h1 : γ.Homotopic (Φ.comp A) := by
    let m : I × Circle → ℂ := fun p => (((1 - (p.1 : ℝ)) * r + p.1 * r₀ : ℝ) : ℂ)
    have hm : ∀ p, m p ≠ 0 := fun p => by
      rw [Complex.ofReal_ne_zero]
      rcases eq_or_lt_of_le p.1.2.1 with h | h
      · simp [← h, hr.ne']
      · have := mul_nonneg (sub_nonneg.2 p.1.2.2) hr.le
        nlinarith [mul_pos h hr₀pos]
    let γ₀ : C(Circle, ↥L.complement) :=
      ⟨fun z => ⟨F (z, (r₀ : ℂ)), hFoff _ _ (by simpa using hr₀pos.ne')⟩,
        (hFc.comp (by fun_prop)).subtype_mk _⟩
    have h : γ.Homotopic γ₀ := ⟨⟨⟨fun p => ⟨F (p.2, m p), hFoff _ _ (hm p)⟩,
        (hFc.comp (by fun_prop)).subtype_mk _⟩, fun z => Subtype.ext (by
          obtain ⟨t, rfl⟩ := hexp z
          simp [m, hFt, hγ]), fun z => Subtype.ext (by simp [m, γ₀])⟩⟩
    let n : I × Circle → ℂ := fun p =>
      (((1 - (p.1 : ℝ)) * ‖(q (1, p.2)).2‖ + p.1 : ℝ) : ℂ) * (u p.2 : ℂ)
    have hn : ∀ p, n p ≠ 0 := fun p => by
      refine mul_ne_zero (Complex.ofReal_ne_zero.2 ?_) (Circle.coe_ne_zero _)
      rcases eq_or_lt_of_le p.1.2.1 with h | h
      · simpa [← h] using hq1 p.2
      · have := mul_nonneg (sub_nonneg.2 p.1.2.2) (norm_nonneg (q (1, p.2)).2)
        linarith
    have hnc : Continuous n := by
      simp only [n]
      fun_prop
    refine h.trans ⟨⟨⟨fun p => ⟨f i ((q (1, p.2)).1, n p), hmem _ _ (hn p)⟩,
      (hfi.continuous.comp ((by fun_prop : Continuous fun p : I × Circle => (q (1, p.2)).1).prodMk
        hnc)).subtype_mk _⟩, fun z => Subtype.ext ?_, fun z => Subtype.ext ?_⟩⟩
    · show f i ((q (1, z)).1, n (0, z)) = F (z, (r₀ : ℂ))
      rw [show n (0, z) = (q (1, z)).2 by simpa [n] using hu z, hq]
      simp
    · show f i ((q (1, z)).1, n (1, z)) = f i (c₀ * (c₀⁻¹ * (q (1, z)).1), (u z : ℂ))
      rw [mul_inv_cancel_left]
      simp [n]
  have h2 : A.Homotopic (torusCurve b 1) := by
    refine ⟨⟨⟨fun p => (Circle.exp (-(2 * π * t₀) * (1 - (p.1 : ℝ))) *
        (q (unitInterval.symm p.1, p.2)).1,
      Circle.exp ((1 - (p.1 : ℝ)) * θ p.2) * p.2 ^ b), by fun_prop⟩, fun z => ?_, fun z => ?_⟩⟩
    · refine Prod.ext ?_ ?_
      · simp [A, c₀, Circle.exp_neg]
      · simp [A, hθ]
    · simp [torusCurve, hq0]
  exact h1.trans ((ContinuousMap.Homotopic.refl Φ).comp h2)

end Link

namespace LinkDiagram

open Link (onSolidTorus onSolidTorus_tubeCover continuous_onSolidTorus)

variable (D : LinkDiagram)

/-- Along one period from a visit the exponents at the visits under their own component add up to
the writhe of the component. -/
theorem sum_longitudeExponent_self (v : Fin D.numCrossings × Bool) :
    ∑ j ∈ Finset.range (Function.minimalPeriod D.nextVisit v),
      (if D.componentAt ((D.nextVisit^[j + 1] v).1, true) = D.componentAt v then
        D.longitudeExponent (D.nextVisit^[j + 1] v) else 0) = D.selfWrithe (D.componentAt v) := by
  classical
  set N := Function.minimalPeriod D.nextVisit v
  let F : Fin D.numCrossings × Bool → ℤ := fun x =>
    if D.componentAt (x.1, true) = D.componentAt v then D.longitudeExponent x else 0
  have hN : 0 < N := Function.minimalPeriod_pos_of_mem_periodicPts
    (Function.Injective.mem_periodicPts D.nextVisit.injective v)
  have himg : (Finset.range N).image (fun j => D.nextVisit^[j + 1] v) =
      Finset.univ.filter fun x => D.componentAt x = D.componentAt v := by
    ext x
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, -, rfl⟩
      exact D.componentAt_iterate_nextVisit _ v
    · intro hx
      obtain ⟨k, hk⟩ := D.exists_iterate_nextVisit hx.symm
      refine ⟨(k + (N - 1)) % N, Nat.mod_lt _ hN, ?_⟩
      rw [← hk, ← Function.iterate_mod_minimalPeriod_eq (n := k),
        ← Function.iterate_mod_minimalPeriod_eq (n := _ + 1)]
      rw [show ((k + (N - 1)) % N + 1) % N = k % N by
        rw [Nat.mod_add_mod, show k + (N - 1) + 1 = k + N by omega, Nat.add_mod_right]]
  have hinj : Set.InjOn (fun j => D.nextVisit^[j + 1] v) (Finset.range N) := by
    intro a ha b hb h
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    simp only [Function.iterate_succ_apply'] at h
    exact Function.iterate_injOn_Iio_minimalPeriod ha hb (D.nextVisit.injective h)
  rw [show (∑ j ∈ Finset.range N, _) = ∑ x ∈ (Finset.range N).image
    (fun j => D.nextVisit^[j + 1] v), F x from (Finset.sum_image hinj).symm, himg]
  simp only [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool, selfWrithe]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [F, longitudeExponent, ite_and]

namespace Visits

variable {D} {L : Link} (V : D.Visits L)

/-- A based copy of a longitude of a tube is conjugate to the framed longitude, in the meridians
of the arcs, of the framing of the tube. -/
theorem isConj_framedLongitude {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {a : Fin L.numComponents → ℤ} (hτ : L.HasTubeFramings τ a) {x₀ : ↥L.complement}
    (hx₀ : x₀ ∈ L.upperRegion)
    {gμ : Fin D.numCrossings × Fin 4 → FundamentalGroup ↥L.complement x₀}
    (hgμ : V.HasEndValues (L.meridian hx₀ V.generic) gμ) (f : D.Component → ℤ)
    (v : Fin D.numCrossings × Bool) (hf : f (D.componentAt v) = a (V.comp v)) {r : ℝ}
    (hr : 0 < r) {y : ↥L.complement} (c : Path x₀ y) (l : Path y y)
    (hl : ∀ t : I, (l t).1 = τ (V.comp v) ((t : ℝ), (r : ℂ))) :
    IsConj (D.framedLongitude gμ f v)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((c.trans l).trans c.symm))) := by
  classical
  set i := V.comp v
  obtain ⟨η, hη, hη0⟩ : ∃ η, (∀ x, η < V.edgeLength x) ∧ (0 : ℝ) < η :=
    ((eventually_all.2 fun x => nhdsWithin_le_nhds
      (eventually_lt_nhds (V.edgeLength_spec x).1)).and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  set t₀ := V.time v + η
  have hsimple : ¬ L.IsDoublePoint (i, t₀) :=
    V.not_isDoublePoint_edge v (k := 0)
      ⟨by push_cast; linarith, by push_cast; linarith [hη v]⟩
  obtain ⟨δ₀, hδ₀, hgap₀⟩ := V.exists_shift_pos
  obtain ⟨ρ₀, hρ₀, hcircle⟩ := Link.spanClass_circle_eq_meridian V.generic hsimple
  obtain ⟨ρ, hρ, hρε, Φ, hΦc, hΦs, hΦτ⟩ :=
    Link.exists_verticalTorus V.generic i t₀ (lt_min hδ₀ hρ₀)
  have hρgap : ∀ c, ρ < L.curve (V.comp (c, true)) (V.time (c, true)) 2 -
      L.curve (V.comp (c, false)) (V.time (c, false)) 2 := fun c =>
    lt_of_le_of_lt (hρε.trans (min_le_left _ _)) (hgap₀ c)
  let g : C(ℝ, ↥L.complement) :=
    ⟨fun t => ⟨L.curve i t + ρ • !₂[0, 0, 1], V.shift_mem_complement hρ hρgap i t⟩,
      ((L.smooth i).continuous.add continuous_const).subtype_mk _⟩
  have hg : ∀ t, (g t).1 = L.curve i t + ρ • !₂[0, 0, 1] := fun _ => rfl
  let γm : C(Circle, ↥L.complement) := Φ.comp ⟨fun z => (1, z), by fun_prop⟩
  let γl : C(Circle, ↥L.complement) := Φ.comp ⟨fun z => (z, 1), by fun_prop⟩
  have hgl : ∀ s, g (t₀ + s) = γl (Circle.exp (2 * π * s)) := fun s =>
    Subtype.ext (hΦs s).symm
  have hup : g t₀ ∈ L.upperRegion :=
    V.shift_mem_upperRegion hρ hg fun h => hsimple h.isDoublePoint
  have hy₀ : Φ 1 ∈ L.upperRegion := by
    have h0 := hgl 0
    rw [add_zero, mul_zero, Circle.exp_zero] at h0
    exact h0 ▸ hup
  have hjoin := L.isPathConnected_upperRegion.joinedIn _ hy₀ _ hx₀
  let E := FundamentalGroup.fundamentalGroupMulEquivOfPath hjoin.somePath
  have hrange : range hjoin.somePath ⊆ L.upperRegion := range_subset_iff.2 hjoin.somePath_mem
  -- the two classes of the torus at the base point
  have hm : E (curveClass γm) = gμ (v.1, D.outSlot v.1 v.2) := by
    let g' : C(ℝ, ↥L.complement) := γm.comp ⟨fun u => Circle.exp (2 * π * u), by fun_prop⟩
    have h0 : g' 0 = Φ 1 := congrArg Φ (show (1, Circle.exp (2 * π * 0)) = (1 : Torus) by simp)
    have h1 : g' 1 = Φ 1 := congrArg Φ (show (1, Circle.exp (2 * π * 1)) = (1 : Torus) by simp)
    rw [curveClass_eq_spanClass L.isSimplyConnected_upperRegion γm (g := g') (zero_add 1).symm
      (fun s => by rw [zero_add]; rfl) hy₀ (h0 ▸ hy₀) (h1 ▸ hy₀)]
    exact ((equivOfPath_spanClass L.isSimplyConnected_upperRegion hx₀ hy₀ _ hrange _ _).trans
      (hcircle ρ hρ (hρε.trans (min_le_right _ _)) g' hΦc _ hx₀ _ _)).trans
      (V.meridian_after_visit hx₀ hgμ v (hη v) hη0)
  have hb : g (t₀ + 1) ∈ L.upperRegion := by
    rw [show g (t₀ + 1) = g t₀ from Subtype.ext (by rw [hg, hg, L.periodic i])]
    exact hup
  have hlong : E (curveClass γl) =
      D.upperProduct gμ v (Function.minimalPeriod D.nextVisit v) := by
    rw [curveClass_eq_spanClass L.isSimplyConnected_upperRegion γl rfl hgl hy₀ hup hb]
    exact (equivOfPath_spanClass L.isSimplyConnected_upperRegion hx₀ hy₀ _ hrange _ _).trans
      (V.spanClass_shift_eq_upperProduct hx₀ hgμ v hη hη0 hρ hρgap hg hup hb)
  have htorus : ∀ b : ℤ, IsConj (gμ (v.1, D.outSlot v.1 v.2) ^ b *
      D.upperProduct gμ v (Function.minimalPeriod D.nextVisit v))
      (FundamentalGroup.fundamentalGroupMulEquivOfPath
        ((hjoin.somePath).cast (congrArg Φ (show torusCurve b 1 1 = 1 by simp [torusCurve])) rfl)
        (curveClass (Φ.comp (torusCurve b 1)))) := by
    intro b
    have hb1 : (Φ.comp (torusCurve b 1)) 1 = Φ 1 :=
      congrArg Φ (show torusCurve b 1 1 = 1 by simp [torusCurve])
    have hcl : E (FundamentalGroup.mapOfEq Φ (x := 1) rfl (torusBaseClass b 1)) =
        gμ (v.1, D.outSlot v.1 v.2) ^ b *
          D.upperProduct gμ v (Function.minimalPeriod D.nextVisit v) := by
      rw [← hm, ← hlong, ← map_zpow, ← map_mul,
        ← mapOfEq_torusBaseClass Φ γm 1 0 (fun z => by simp [γm, torusCurve]) rfl,
        ← mapOfEq_torusBaseClass Φ γl 0 1 (fun z => by simp [γl, torusCurve]) rfl, ← map_zpow,
        ← map_mul, torusBaseClass_zpow, torusBaseClass_mul, mul_one, mul_zero, add_zero, zero_add]
    rw [← hcl, show torusBaseClass b 1 = FundamentalGroup.mapOfEq (torusCurve b 1)
      (by simp [torusCurve, Prod.ext_iff]) (FundamentalGroup.fromPath ⟦circlePath⟧) from rfl,
      mapOfEq_comp Φ (torusCurve b 1) _ rfl hb1]
    have hcast : ∀ {y z : ↥L.complement} (h : y = z) (p : Path z x₀)
        (γ : C(Circle, ↥L.complement)) (hy : γ 1 = y),
        FundamentalGroup.fundamentalGroupMulEquivOfPath p
            (FundamentalGroup.mapOfEq γ (hy.trans h)
              (FundamentalGroup.fromPath ⟦circlePath⟧)) =
          FundamentalGroup.fundamentalGroupMulEquivOfPath (p.cast h rfl)
            (FundamentalGroup.mapOfEq γ hy (FundamentalGroup.fromPath ⟦circlePath⟧)) := by
      rintro y z rfl p γ hy
      rfl
    rw [show E = FundamentalGroup.fundamentalGroupMulEquivOfPath hjoin.somePath from rfl,
      hcast hb1 hjoin.somePath _ rfl]
    refine isConj_iff.2 ⟨1, ?_⟩
    rw [one_mul, inv_one, mul_one, FundamentalGroup.mapOfEq_apply,
      Path.Homotopic.Quotient.cast_rfl_rfl]
    rfl
  -- every longitude of positive radius
  have hoff : ∀ (s : ℝ) (z : Circle), 0 < s → onSolidTorus (τ i) (z, (s : ℂ)) ∈ L.complement :=
    fun s z hs h => by
      obtain ⟨j, t, e⟩ := mem_iUnion.1 h
      rw [← hτ.1.core] at e
      exact hs.ne (Complex.ofReal_inj.1 (by simpa using (hτ.1.eq_imp _ _ _ _ e).2.1))
  have key : ∀ (s : ℝ), 0 < s → ∀ (y : ↥L.complement) (c : Path x₀ y) (l : Path y y),
      (∀ t : I, (l t).1 = τ i ((t : ℝ), (s : ℂ))) → ∃ b : ℤ,
        IsConj (gμ (v.1, D.outSlot v.1 v.2) ^ b *
          D.upperProduct gμ v (Function.minimalPeriod D.nextVisit v))
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((c.trans l).trans c.symm))) := by
    intro s hs y c l hl
    let γ : C(Circle, ↥L.complement) := ⟨fun z => ⟨onSolidTorus (τ i) (z, (s : ℂ)), hoff s z hs⟩,
      ((continuous_onSolidTorus (hτ.1.periodic i) (hτ.1.smooth i).continuous).comp
        (by fun_prop)).subtype_mk _⟩
    have hγ : ∀ t : ℝ, (γ (Circle.exp (2 * π * t))).1 = τ i (t, (s : ℂ)) := fun t =>
      onSolidTorus_tubeCover (hτ.1.periodic i) (t, (s : ℂ))
    have hγl : ∀ t : I, l t = γ (circlePath t) := fun t =>
      Subtype.ext ((hl t).trans (hγ t).symm)
    have hy : γ 1 = y := by
      rw [← circlePath.source, ← hγl 0, l.source]
    obtain ⟨b, hb⟩ := hΦτ τ hτ.1 s hs γ hγ
    refine ⟨b, (htorus b).trans ?_⟩
    rw [fromPath_conj_eq_equivOfPath_curveClass hy c l hγl]
    exact isConj_equivOfPath_curveClass hb.symm _ _
  -- the linking number fixes the turns
  let φ := (L.angleHom (L.complementMap x₀)).comp (FundamentalGroup.map L.complementMap x₀)
  have hmer : ∀ {j u}, ¬ V.IsUnder j u →
      (φ (L.meridian hx₀ V.generic j u)).toAdd = Pi.single j 1 := fun hu =>
    Link.angleHom_meridian hx₀ V.generic _ (let ⟨q, hq⟩ := V.exists_onlyUnder hu; ⟨q, hq⟩)
  have hout : (φ (gμ (v.1, D.outSlot v.1 v.2))).toAdd = Pi.single i 1 := by
    rw [← V.meridian_after_visit hx₀ hgμ v (hη v) hη0]
    exact hmer fun h => hsimple h.isDoublePoint
  have hupper : ∀ x : Fin D.numCrossings,
      (φ (gμ (x, 1))).toAdd = Pi.single (V.comp (x, true)) 1 := fun x => by
    rw [hgμ.upper_left x]
    exact hmer (by simpa using V.not_isUnder_upper x 0)
  have hprod : ∀ N, (φ (D.upperProduct gμ v N)).toAdd i = ∑ j ∈ Finset.range N,
      (if D.componentAt ((D.nextVisit^[j + 1] v).1, true) = D.componentAt v then
        D.longitudeExponent (D.nextVisit^[j + 1] v) else 0) := fun N => by
    induction N with
    | zero =>
      rw [show D.upperProduct gμ v 0 = 1 from rfl, map_one]
      simp
    | succ N ih =>
      rw [upperProduct_succ, map_mul, map_zpow, toAdd_mul, toAdd_zpow, Pi.add_apply, ih,
        Finset.sum_range_succ, add_comm, hupper, Pi.smul_apply, Pi.single_apply]
      congr 1
      simp only [V.componentAt_eq_iff, smul_eq_mul, mul_ite, mul_one, mul_zero]
      exact if_congr eq_comm rfl rfl
  have hone : ∀ (y : ↥L.complement) (c : Path x₀ y) (l : Path y y),
      (∀ t : I, (l t).1 = τ i ((t : ℝ), ((1 : ℝ) : ℂ))) →
        (φ (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk ((c.trans l).trans c.symm)))).toAdd i = a i := by
    intro y c l hl
    have hd : AreDisjointLoops (fun t => τ i (t, 1)) (L.curve i) := (hτ.2 i).choose.symm
    have hγ : ∀ j, AreDisjointLoops (fun t => τ i (t, 1)) (L.curve j) := fun j =>
      { contDiff_left := hd.contDiff_left
        contDiff_right := (L.smooth j).of_le (by simp)
        periodic_left := hd.periodic_left
        periodic_right := L.periodic j
        apply_ne := fun s t e => by
          rw [← hτ.1.core] at e
          exact one_ne_zero (hτ.1.eq_imp _ _ _ _ e).2.1 }
    have h := L.isLinkingHom_angleHom y (fun t => τ i (t, 1)) hγ l
      (fun t => by simpa using hl t) i
    rw [linkingNumber_comm (hτ.2 i).choose, (hτ.2 i).choose_spec] at h
    refine Eq.trans ?_ h
    rw [fromPath_conj_eq_equivOfPath]
    show (L.angleHom _ (FundamentalGroup.map L.complementMap x₀ _)).toAdd i = _
    rw [map_equivOfPath, Link.angleHom_conj]
  obtain ⟨b, hb'⟩ := key r hr y c l hl
  have hone_mem : ∀ t : ℝ, τ i (t, 1) ∈ L.complement := fun t => by
    have := hoff 1 (Circle.exp (2 * π * t)) one_pos
    rwa [Complex.ofReal_one, show onSolidTorus (τ i) (Circle.exp (2 * π * t), 1) = τ i (t, 1) from
      onSolidTorus_tubeCover (hτ.1.periodic i) (t, 1)] at this
  let l₁ : Path (⟨τ i (0, 1), hone_mem 0⟩ : ↥L.complement) ⟨τ i (0, 1), hone_mem 0⟩ :=
    { toFun := fun t => ⟨τ i ((t : ℝ), 1), hone_mem t⟩
      continuous_toFun := ((hτ.1.smooth i).continuous.comp
        (continuous_subtype_val.prodMk continuous_const)).subtype_mk fun t => hone_mem t.1
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simpa using hτ.1.periodic i 0 1) }
  have := isPathConnected_iff_pathConnectedSpace.1 L.isPathConnected_complement
  let c₁ := PathConnectedSpace.somePath x₀
    (⟨τ i (0, 1), hone_mem 0⟩ : ↥L.complement)
  obtain ⟨b₁, hb₁⟩ := key 1 one_pos _ c₁ l₁ fun t => by
    show τ i ((t : ℝ), 1) = _
    rw [Complex.ofReal_one]
  have hexp : ∀ k : ℤ, (φ (gμ (v.1, D.outSlot v.1 v.2) ^ k *
      D.upperProduct gμ v (Function.minimalPeriod D.nextVisit v))).toAdd i =
        k + D.selfWrithe (D.componentAt v) := fun k => by
    rw [map_mul, map_zpow, toAdd_mul, toAdd_zpow, Pi.add_apply, Pi.smul_apply, hout,
      Pi.single_eq_same, hprod, sum_longitudeExponent_self, smul_eq_mul, mul_one]
  -- radii other than one do not change the class
  have hrad :
      φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((c.trans l).trans c.symm))) =
      φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((c₁.trans l₁).trans c₁.symm))) := by
    let γ : C(Circle, ↥L.complement) := ⟨fun z => ⟨onSolidTorus (τ i) (z, (r : ℂ)), hoff r z hr⟩,
      ((continuous_onSolidTorus (hτ.1.periodic i) (hτ.1.smooth i).continuous).comp
        (by fun_prop)).subtype_mk _⟩
    let γ₁ : C(Circle, ↥L.complement) :=
      ⟨fun z => ⟨onSolidTorus (τ i) (z, ((1 : ℝ) : ℂ)), hoff 1 z one_pos⟩,
        ((continuous_onSolidTorus (hτ.1.periodic i) (hτ.1.smooth i).continuous).comp
          (by fun_prop)).subtype_mk _⟩
    have hh : γ.Homotopic γ₁ := ⟨⟨⟨fun p => ⟨onSolidTorus (τ i)
        (p.2, (((1 - (p.1 : ℝ)) * r + p.1 : ℝ) : ℂ)), hoff _ _ (by
          rcases eq_or_lt_of_le p.1.2.1 with h | h
          · simp [← h, hr]
          · have := mul_nonneg (sub_nonneg.2 p.1.2.2) hr.le
            linarith)⟩,
        ((continuous_onSolidTorus (hτ.1.periodic i) (hτ.1.smooth i).continuous).comp
          (by fun_prop)).subtype_mk _⟩, fun z => Subtype.ext (by simp [γ]),
        fun z => Subtype.ext (by simp [γ₁])⟩⟩
    have hγl : ∀ t : I, l t = γ (circlePath t) := fun t => Subtype.ext
      ((hl t).trans (onSolidTorus_tubeCover (hτ.1.periodic i) ((t : ℝ), (r : ℂ))).symm)
    have hγl₁ : ∀ t : I, l₁ t = γ₁ (circlePath t) := fun t => Subtype.ext
      ((congrArg (fun w => τ i ((t : ℝ), w)) Complex.ofReal_one.symm).trans
        (onSolidTorus_tubeCover (hτ.1.periodic i) ((t : ℝ), ((1 : ℝ) : ℂ))).symm)
    rw [fromPath_conj_eq_equivOfPath_curveClass
        (by rw [← circlePath.source, ← hγl 0, l.source]) c l hγl,
      fromPath_conj_eq_equivOfPath_curveClass
        ((congrArg γ₁ circlePath.source.symm).trans ((hγl₁ 0).symm.trans l₁.source)) c₁ l₁ hγl₁]
    exact isConj_iff_eq.1 (φ.map_isConj (isConj_equivOfPath_curveClass hh _ _))
  have hb₂ : b₁ + D.selfWrithe (D.componentAt v) = a i := by
    rw [← hexp, isConj_iff_eq.1 (φ.map_isConj hb₁)]
    exact hone _ c₁ l₁ fun t => by
      show τ i ((t : ℝ), 1) = _
      rw [Complex.ofReal_one]
  have hb₃ : b + D.selfWrithe (D.componentAt v) = a i := by
    rw [← hexp, isConj_iff_eq.1 (φ.map_isConj hb'), hrad, ← isConj_iff_eq.1 (φ.map_isConj hb₁),
      hexp, hb₂]
  rw [framedLongitude, hf]
  rwa [show a i - D.selfWrithe (D.componentAt v) = b by linarith]

end Visits

end LinkDiagram

end Canon

end
