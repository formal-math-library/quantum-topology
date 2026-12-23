import Canon.Other.Proofs.KnotPolynomial.MultivariableAlexander
import Canon.Other.Proofs.Lemmas.Knot.ComplementConnected
import Canon.Other.Proofs.Lemmas.Knot.LinkingNumber
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.SmoothLoop
import Canon.Other.Proofs.Lemmas.KnotPolynomial.FittingIdeal
import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Existence of the linking homomorphism

The solid angle under which a closed curve is seen, divided by `4π`, is a continuous map of the
complement of the curve in the sphere to `ℝ / ℤ`; along a loop it turns as often as the loop links
the curve. Hence every link has a linking homomorphism at every base point in space; it is unique
because every class has a continuously differentiable loop in space, and the Alexander polynomials
that it gives do not depend on the base point.
-/

noncomputable section

open MeasureTheory Filter Metric Set
open scoped Topology RealInnerProductSpace

namespace Canon

namespace GaussIntegral

variable (γ : ℝ → EuclideanSpace ℝ (Fin 3))

/-- The potential of a closed curve at a point, seen from the pole `-a`. -/
def potential (a p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ s in (0 : ℝ)..1, polePotential a (p - γ s) (deriv γ s)

open scoped Classical in
/-- A direction that is usable as a pole at the point `p`, where there is one. -/
def poleDirection (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  if h : ∃ a, ‖a‖ = 1 ∧ IsPole γ (fun _ => p) a 0 then h.choose else 0

/-- The solid angle of a closed curve at a point, in turns of `4π`. -/
def solidAngle (p : EuclideanSpace ℝ (Fin 3)) : AddCircle (1 : ℝ) :=
  ((potential γ (poleDirection γ p) p / (4 * Real.pi) : ℝ) : AddCircle (1 : ℝ))

variable {γ} (hγ : ContDiff ℝ 1 γ) (hγp : Function.Periodic γ 1)

include hγ in
lemma poleDirection_spec {p : EuclideanSpace ℝ (Fin 3)} (hp : ∀ s, γ s ≠ p) :
    ‖poleDirection γ p‖ = 1 ∧ IsPole γ (fun _ => p) (poleDirection γ p) 0 := by
  have h : ∃ a, ‖a‖ = 1 ∧ IsPole γ (fun _ => p) a 0 := by
    have he : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
    obtain ⟨c, hc, hpc, -, -⟩ :=
      exists_isPole (δ := fun _ => p) hγ (fun s _ => hp s) _ _ he he (0 : ℝ)
    exact ⟨c, hc, hpc⟩
  rw [poleDirection, dif_pos h]
  exact h.choose_spec

include hγ hγp in
/-- The solid angle may be computed from any pole. -/
lemma solidAngle_eq {p a : EuclideanSpace ℝ (Fin 3)} (hp : ∀ s, γ s ≠ p) (ha : ‖a‖ = 1)
    (h : IsPole γ (fun _ => p) a 0) :
    solidAngle γ p = ((potential γ a p / (4 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) := by
  obtain ⟨hb, hpb⟩ := poleDirection_spec hγ hp
  obtain ⟨k, hk⟩ := primitive_sub (δ := fun _ => p) hγ hγp (fun s _ => hp s) hb ha hpb h
  change potential γ (poleDirection γ p) p - potential γ a p = _ at hk
  rw [solidAngle, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine ⟨k, ?_⟩
  rw [zsmul_eq_mul, mul_one, ← sub_div, hk]
  field_simp

include hγ hγp in
/-- Near a point off the curve, points are off the curve and a pole at the point is a pole. -/
lemma eventually_isPole_nhds {p a : EuclideanSpace ℝ (Fin 3)} (hp : ∀ s, γ s ≠ p)
    (h : IsPole γ (fun _ => p) a 0) :
    ∀ᶠ q in 𝓝 p, (∀ s, γ s ≠ q) ∧ IsPole γ (fun _ => q) a 0 := by
  have hγc := hγ.continuous
  have : ∀ᶠ q in 𝓝 p, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖q - γ s‖ * (‖q - γ s‖ + ⟪a, q - γ s⟫) ≠ 0 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
    have hc : Continuous fun z : EuclideanSpace ℝ (Fin 3) × ℝ =>
        ‖z.1 - γ z.2‖ * (‖z.1 - γ z.2‖ + ⟪a, z.1 - γ z.2⟫) := by fun_prop
    exact (hc.continuousAt (x := (p, s))).eventually_ne
      (mul_ne_zero (norm_ne_zero_iff.2 (sub_ne_zero.2 (hp s).symm)) (h s))
  filter_upwards [this] with q hq
  have hq' : ∀ s, ‖q - γ s‖ * (‖q - γ s‖ + ⟪a, q - γ s⟫) ≠ 0 := fun s => by
    obtain ⟨s', hs', he⟩ := hγp.exists_mem_Ico₀ one_pos s
    rw [he]
    exact hq s' (Ico_subset_Icc_self hs')
  exact ⟨fun s e => left_ne_zero_of_mul (hq' s) (norm_eq_zero.2 (sub_eq_zero.2 e.symm)),
    fun s => right_ne_zero_of_mul (hq' s)⟩

include hγ hγp in
/-- The potential is continuous where its pole is usable. -/
lemma continuousAt_potential {p a : EuclideanSpace ℝ (Fin 3)} (hp : ∀ s, γ s ≠ p)
    (h : IsPole γ (fun _ => p) a 0) : ContinuousAt (potential γ a) p := by
  obtain ⟨ε, hε, hball⟩ := eventually_nhds_iff_ball.1 (eventually_isPole_nhds hγ hγp hp h)
  have hγc := hγ.continuous
  have hγ' := hγ.continuous_deriv le_rfl
  have hc : Continuous fun q : ball p ε => potential γ a q := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (q : ball p ε) s =>
        polePotential a ((q : EuclideanSpace ℝ (Fin 3)) - γ s) (deriv γ s)) ?_ 0 1
    simp only [Function.uncurry_def, polePotential, triple_def]
    refine Continuous.div (by fun_prop) (by fun_prop) fun z => ?_
    obtain ⟨h1, h2⟩ := hball _ z.1.2
    exact mul_ne_zero (norm_ne_zero_iff.2 (sub_ne_zero.2 (h1 z.2).symm)) (h2 z.2)
  exact (continuousOn_iff_continuous_domRestrict.2 hc).continuousAt (ball_mem_nhds p hε)

include hγ hγp in
/-- The solid angle is continuous off the curve. -/
lemma continuousAt_solidAngle {p : EuclideanSpace ℝ (Fin 3)} (hp : ∀ s, γ s ≠ p) :
    ContinuousAt (solidAngle γ) p := by
  obtain ⟨ha, hpole⟩ := poleDirection_spec hγ hp
  refine (((AddCircle.continuous_mk' 1).continuousAt).comp
    ((continuousAt_potential hγ hγp hp hpole).div_const (4 * Real.pi))).congr ?_
  filter_upwards [eventually_isPole_nhds hγ hγp hp hpole] with q hq
  exact (solidAngle_eq hγ hγp hq.1 ha hq.2).symm

lemma abs_triple_le (a b c : EuclideanSpace ℝ (Fin 3)) : |triple a b c| ≤ 6 *
    (‖a‖ * ‖b‖ * ‖c‖) := by
  have h : ∀ (v : EuclideanSpace ℝ (Fin 3)) i, |v i| ≤ ‖v‖ := fun v i => by
    simpa using PiLp.norm_apply_le v i
  have hm : ∀ i j k, |a i * (b j * c k)| ≤ ‖a‖ * ‖b‖ * ‖c‖ := fun i j k => by
    rw [abs_mul, abs_mul, ← mul_assoc]
    exact mul_le_mul (mul_le_mul (h a i) (h b j) (abs_nonneg _) (norm_nonneg _)) (h c k)
      (abs_nonneg _) (by positivity)
  rw [triple_def, abs_le]
  constructor <;>
    nlinarith [abs_le.1 (hm 0 1 2), abs_le.1 (hm 0 2 1), abs_le.1 (hm 1 0 2), abs_le.1 (hm 1 2 0),
      abs_le.1 (hm 2 0 1), abs_le.1 (hm 2 1 0)]

include hγ hγp in
/-- Far away the solid angle is small. -/
lemma tendsto_solidAngle_cocompact :
    Tendsto (solidAngle γ) (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 0) := by
  have hγc := hγ.continuous
  obtain ⟨R, hR⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn
    hγc.continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn
    (hγ.continuous_deriv le_rfl).continuousOn
  have hR' : ∀ s, ‖γ s‖ ≤ R := fun s => by
    obtain ⟨s', hs', he⟩ := hγp.exists_mem_Ico₀ one_pos s
    rw [he]
    exact hR s' (Ico_subset_Icc_self hs')
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, eventually_comap]
  filter_upwards [eventually_gt_atTop R,
    eventually_gt_atTop (R + 6 * M / (4 * Real.pi * ε)), eventually_gt_atTop 0] with r hrR
      hrM hr p hp
  subst hp
  set a := ‖p‖⁻¹ • p with ha'
  have ha : ‖a‖ = 1 := by rw [ha', norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  have hin : ∀ s, ‖p‖ - R ≤ ⟪a, p - γ s⟫ := fun s => by
    have h1 : ⟪a, p⟫ = ‖p‖ := by
      rw [ha', real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp
    have h2 := real_inner_le_norm a (γ s)
    rw [ha, one_mul] at h2
    rw [inner_sub_right, h1]
    linarith [hR' s]
  have hlow : ∀ s, ‖p‖ - R ≤ ‖p - γ s‖ := fun s => by
    linarith [norm_sub_norm_le p (γ s), hR' s]
  have hpne : ∀ s, γ s ≠ p := fun s e => by
    have := hlow s
    rw [← e, sub_self, norm_zero] at this
    rw [← e] at hrR
    linarith
  have hpole : IsPole γ (fun _ => p) a 0 := fun s =>
    (add_pos_of_nonneg_of_pos (norm_nonneg _) (lt_of_lt_of_le (sub_pos.2 hrR) (hin s))).ne'
  rw [solidAngle_eq hγ hγp hpne ha hpole, dist_zero_right]
  refine lt_of_le_of_lt ((QuotientAddGroup.norm_mk_le_norm
      (S := AddSubgroup.zmultiples (1 : ℝ))).trans
    (le_of_eq (Real.norm_eq_abs _))) ?_
  have hb : ‖potential γ a p‖ ≤ 6 * M / (‖p‖ - R) * |1 - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    have hs' : s ∈ Icc (0 : ℝ) 1 := by
      rw [uIoc_of_le zero_le_one] at hs
      exact Ioc_subset_Icc_self hs
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM s hs')
    have hpos : 0 < ‖p - γ s‖ := norm_pos_iff.2 (sub_ne_zero.2 (hpne s).symm)
    rw [polePotential, Real.norm_eq_abs, abs_div]
    calc |triple a (p - γ s) (deriv γ s)| / |‖p - γ s‖ * (‖p - γ s‖ + ⟪a, p - γ s⟫)|
        ≤ 6 * (1 * ‖p - γ s‖ * M) / (‖p - γ s‖ * (‖p‖ - R)) := by
          refine div_le_div₀ (by positivity) ?_ (mul_pos hpos (sub_pos.2 hrR)) ?_
          · refine (abs_triple_le _ _ _).trans ?_
            rw [ha]
            gcongr
            exact hM s hs'
          · rw [abs_mul, abs_of_nonneg hpos.le]
            refine mul_le_mul_of_nonneg_left ?_ hpos.le
            refine le_trans ?_ (le_abs_self _)
            linarith [hin s, norm_nonneg (p - γ s)]
      _ = 6 * M / (‖p‖ - R) := by field_simp
  rw [sub_zero, abs_one, mul_one] at hb
  rw [abs_div, abs_of_pos (by positivity : 0 < 4 * Real.pi), div_lt_iff₀ (by positivity)]
  refine lt_of_le_of_lt hb ?_
  rw [div_lt_iff₀ (sub_pos.2 hrR)]
  have h3 : 6 * M / (4 * Real.pi * ε) < ‖p‖ - R := by linarith
  rw [div_lt_iff₀ (by positivity)] at h3
  linarith

/-- Along a loop off the curve the solid angle is the running Gauss integral, up to a constant. -/
lemma solidAngle_comp_loop {δ : ℝ → EuclideanSpace ℝ (Fin 3)} (h : AreDisjointLoops γ δ) (t : ℝ) :
    solidAngle γ (δ t) = solidAngle γ (δ 0) +
      (((∫ u in (0 : ℝ)..t, ∫ s in (0 : ℝ)..1, density γ δ s u) / (4 * Real.pi) : ℝ) :
        AddCircle (1 : ℝ)) := by
  have hγ := h.contDiff_left
  have hδ := h.contDiff_right
  have hγp := h.periodic_left
  have hne := h.apply_ne
  have hJ := continuous_inner_integral hγ hδ hne
  set S : ℝ → ℝ := fun u => ∫ t in (0 : ℝ)..u, ∫ s in (0 : ℝ)..1, density γ δ s t with hS
  let Φ : ℝ → AddCircle (1 : ℝ) := fun u =>
    solidAngle γ (δ u) - ((S u / (4 * Real.pi) : ℝ) : AddCircle (1 : ℝ))
  have hΦ : IsLocallyConstant Φ := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro u
    obtain ⟨ha, hpole⟩ := poleDirection_spec hγ (fun s => hne s u)
    set a := poleDirection γ (δ u)
    have hpole' : IsPole γ δ a u := hpole
    obtain ⟨ε, hε, hball⟩ := eventually_nhds_iff_ball.1 (eventually_isPole hγ hδ hγp hpole')
    have hd : ∀ x ∈ ball u ε, HasDerivAt (fun x => primitive γ δ a x - S x) 0 x := fun x hx => by
      have h2 := (hasDerivAt_primitive hγ hδ hγp hne ha (hball x hx)).sub
        (hJ.integral_hasStrictDerivAt 0 x).hasDerivAt
      exact h2.congr_deriv (sub_self _)
    filter_upwards [ball_mem_nhds u hε] with v hv
    have hconst : primitive γ δ a v - S v = primitive γ δ a u - S u :=
      isOpen_ball.is_const_of_deriv_eq_zero (convex_ball u ε).isPreconnected
        (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
        (fun x hx => (hd x hx).deriv) hv (mem_ball_self hε)
    have hw : ∀ x ∈ ball u ε,
        Φ x = (((primitive γ δ a x - S x) / (4 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) :=
          fun x hx => by
      simp only [Φ]
      rw [solidAngle_eq hγ hγp (fun s => hne s x) ha (hball x hx), sub_div, AddCircle.coe_sub]
      rfl
    rw [hw v hv, hw u (mem_ball_self hε), hconst]
  have h0 : Φ t = Φ 0 := hΦ.apply_eq_of_isPreconnected isPreconnected_univ trivial trivial
  simp only [Φ, hS, intervalIntegral.integral_same, zero_div, AddCircle.coe_zero, sub_zero] at h0
  rw [← h0, sub_add_cancel]

variable (γ) in
open scoped Classical in
/-- The solid angle of a closed curve in space, extended by zero to the added point of the
sphere. -/
def sphereAngle (q : SphereThree) : AddCircle (1 : ℝ) :=
  if q = SphereThree.northPole then 0 else solidAngle γ (ofSphereThree q)

include hγ hγp in
/-- The solid angle is continuous on the sphere off the curve, the added point included. -/
lemma continuousAt_sphereAngle {q : SphereThree} (hq : ∀ s, toSphereThree (γ s) ≠ q) :
    ContinuousAt (sphereAngle γ) q := by
  classical
  by_cases hN : q = SphereThree.northPole
  · rw [ContinuousAt, sphereAngle, if_pos hN, hN]
    intro U hU
    obtain ⟨K, hK, hKU⟩ := mem_cocompact.1 (tendsto_solidAngle_cocompact hγ hγp hU)
    have hopen : IsOpen (toSphereThree '' K)ᶜ :=
      (hK.image continuous_toSphereThree).isClosed.isOpen_compl
    have hmem : SphereThree.northPole ∈ (toSphereThree '' K)ᶜ :=
      fun ⟨p, _, hp⟩ => toSphereThree_ne_northPole p hp
    refine mem_map.2 (mem_of_superset (hopen.mem_nhds hmem) fun z hz => ?_)
    simp only [mem_preimage, sphereAngle]
    split_ifs with hzN
    · exact mem_of_mem_nhds hU
    · exact hKU fun hzK => hz ⟨_, hzK, toSphereThree_ofSphereThree hzN⟩
  · have hp : ∀ s, γ s ≠ ofSphereThree q := fun s e =>
      hq s (by rw [e, toSphereThree_ofSphereThree hN])
    refine ((continuousAt_solidAngle hγ hγp hp).comp
      (continuousOn_ofSphereThree.continuousAt (isOpen_compl_singleton.mem_nhds hN))).congr ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hN] with z hz
    exact (if_neg hz).symm

end GaussIntegral

/-- An isomorphism of groups carries multivariable Alexander polynomials along. -/
theorem IsMultivariableAlexanderPolynomial.mulEquiv_iff {π π' ι : Type} [Group π] [Group π']
    (e : π ≃* π') {φ : π →* Multiplicative (ι → ℤ)} {ψ : π' →* Multiplicative (ι → ℤ)}
    (h : ∀ g, ψ (e g) = φ g) (Δ : AddMonoidAlgebra ℤ (ι → ℤ)) :
    IsMultivariableAlexanderPolynomial φ Δ ↔ IsMultivariableAlexanderPolynomial ψ Δ := by
  obtain rfl : φ = ψ.comp e.toMonoidHom := MonoidHom.ext fun g => (h g).symm
  exact isModuleOrder_congr (groupHomology.mapIso
    (A := Rep.of (exponentRepresentation (ψ.comp e.toMonoidHom)))
    (B := Rep.of (exponentRepresentation ψ)) e (LinearEquiv.refl _ _) (fun _ => rfl)
    1).toLinearEquiv Δ

namespace Link

open GaussIntegral

variable (L : Link)

open scoped Classical in
/-- The solid angle of a component, on the sphere. -/
def componentAngle (i : Fin L.numComponents) : C(↥(L.sphereImage)ᶜ, AddCircle (1 : ℝ)) where
  toFun q := GaussIntegral.sphereAngle (L.curve i) q
  continuous_toFun := continuous_iff_continuousAt.2 fun q =>
    ContinuousAt.comp (g := GaussIntegral.sphereAngle (L.curve i))
      (GaussIntegral.continuousAt_sphereAngle ((L.smooth i).of_le (by simp)) (L.periodic i)
        fun s e => q.2 ⟨_, mem_iUnion.2 ⟨i, s, rfl⟩, e⟩)
      continuousAt_subtype_val

end Link

open scoped Classical in
/-- The number of turns of a loop of `ℝ / ℤ`. -/
def turns {c : AddCircle (1 : ℝ)} (e : ((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' {c}) :
    FundamentalGroup (AddCircle (1 : ℝ)) c →* Multiplicative ℤ :=
  MonoidHom.mk' (fun γ => Multiplicative.ofAdd
    ⌊((((AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).fundamentalGroupToMulOpposite e
      γ).unop).toAdd : ℝ)⌋) fun a b => by
    simp only [map_mul, MulOpposite.unop_mul, toAdd_mul, AddSubgroup.coe_add]
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1
      (((AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).fundamentalGroupToMulOpposite e
        a).unop.toAdd).2
    rw [← hm, zsmul_eq_mul, mul_one, Int.floor_add_intCast, Int.floor_intCast, ofAdd_add,
      mul_comm]

/-- A lift of a loop computes its turns. -/
lemma turns_eq {c : AddCircle (1 : ℝ)} (e : ((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' {c}) (p : Path c c)
    (θ : C(unitInterval, ℝ)) (hθ : ∀ t, ((θ t : ℝ) : AddCircle (1 : ℝ)) = p t) (h0 : θ 0 = e) :
    ((turns e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))).toAdd : ℝ) =
      θ 1 - θ 0 := by
  have hp := AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)
  have cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  set g := (hp.fundamentalGroupToMulOpposite e
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))).unop
  have h1 : g.toAdd +ᵥ (e : ℝ) = θ 1 := by
    refine (hp.unop_fundamentalGroupToMulOpposite_smul (e := e)
      (γ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))).trans ?_
    have hL : θ = cov.liftPath p.toContinuousMap e (p.source.trans e.2.symm) :=
      (cov.eq_liftPath_iff' _).2 ⟨funext hθ, h0⟩
    exact (congrArg (fun f : C(unitInterval, ℝ) => f 1) hL).symm
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 g.toAdd.2
  have h2 : ((g.toAdd : ℝ)) + e = θ 1 := h1
  change ((⌊(g.toAdd : ℝ)⌋ : ℤ) : ℝ) = _
  rw [← h2, h0, add_sub_cancel_right, ← hm, zsmul_eq_mul, mul_one, Int.floor_intCast]

/-- The turns of the image of a loop do not see a change of base point. -/
theorem turns_map_conj {X : Type*} [TopologicalSpace X] (f : C(X, AddCircle (1 : ℝ))) {x y : X}
    (a : Path x y) (eX : ((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' {f x})
    (eY : ((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' {f y}) (g : FundamentalGroup X x) :
    turns eY (FundamentalGroup.map f y (FundamentalGroup.fundamentalGroupMulEquivOfPath a g)) =
      turns eX (FundamentalGroup.map f x g) := by
  obtain ⟨r, hr⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
  obtain rfl : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk r) = g :=
    congrArg FundamentalGroup.fromPath hr
  refine Multiplicative.toAdd.injective ?_
  have cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  let θ := cov.liftPath (r.map f.continuous).toContinuousMap eX
    ((r.map f.continuous).source.trans eX.2.symm)
  let α := cov.liftPath (a.map f.continuous).toContinuousMap eX
    ((a.map f.continuous).source.trans eX.2.symm)
  have hθ : ∀ t, ((θ t : ℝ) : AddCircle (1 : ℝ)) = f (r t) :=
    congrFun (cov.liftPath_lifts _ _ _)
  have hα : ∀ t, ((α t : ℝ) : AddCircle (1 : ℝ)) = f (a t) :=
    congrFun (cov.liftPath_lifts _ _ _)
  have hθ0 : θ 0 = eX := cov.liftPath_zero _ _ _
  have hα0 : α 0 = eX := cov.liftPath_zero _ _ _
  set d := θ 1 - θ 0 with hd
  set c := (eY : ℝ) - α 1 with hc
  have hdz : ((d : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [hd, AddCircle.coe_sub, hθ, hθ, r.source, r.target, sub_self]
  have hcz : ((c : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [hc, AddCircle.coe_sub, hα, a.target, show ((eY : ℝ) : AddCircle (1 : ℝ)) = f y from eY.2,
      sub_self]
  let A₁ : Path ((eY : ℝ)) (eX + c) :=
    { toFun := fun t => α (unitInterval.symm t) + c
      source' := by simp [hc]
      target' := by simp [hα0] }
  let B : Path ((eX : ℝ) + c) (eX + c + d) :=
    { toFun := fun t => θ t + c
      source' := by simp [hθ0]
      target' := by simp [hd, hθ0]; ring }
  let A₂ : Path ((eX : ℝ) + c + d) (eY + d) :=
    { toFun := fun t => α t + c + d
      source' := by simp [hα0]
      target' := by simp [hc] }
  let Θ := A₁.trans (B.trans A₂)
  have hΘ : ∀ t, ((Θ t : ℝ) : AddCircle (1 : ℝ)) =
      ((a.symm.trans (r.trans a)).map f.continuous) t := fun t => by
    simp only [Θ, Path.trans_apply, Path.map_coe, Function.comp_apply, Path.symm_apply]
    split_ifs <;> simp [A₁, B, A₂, hcz, hdz, hα, hθ]
  have h1 := turns_eq eY ((a.symm.trans (r.trans a)).map f.continuous) Θ.toContinuousMap hΘ
    Θ.source
  have h2 := turns_eq eX (r.map f.continuous) θ hθ hθ0
  simp only [Path.coe_toContinuousMap, Θ.source, Θ.target, add_sub_cancel_left] at h1
  rw [hd, ← h2] at h1
  exact_mod_cast h1

namespace Link

open GaussIntegral

variable (L : Link)

/-- A lift of the value of the angles at a point. -/
def angleLift (X : ↥(L.sphereImage)ᶜ) (i : Fin L.numComponents) :
    ((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' {L.componentAngle i X} :=
  ⟨_, (QuotientAddGroup.mk_surjective _).choose_spec⟩

/-- The turns of the solid angles of the components along the loops at a point of the sphere. -/
def angleHom (X : ↥(L.sphereImage)ᶜ) :
    knotGroup L.sphereImage X →* Multiplicative (Fin L.numComponents → ℤ) :=
  MonoidHom.mk' (fun γ => Multiplicative.ofAdd fun i =>
    (turns (L.angleLift X i) (FundamentalGroup.map (L.componentAngle i) _ γ)).toAdd) fun a b => by
    rw [← ofAdd_add]
    congr 1
    funext i
    change (turns (L.angleLift X i) (FundamentalGroup.map (L.componentAngle i) _ (a * b))).toAdd =
      (turns (L.angleLift X i) (FundamentalGroup.map (L.componentAngle i) _ a)).toAdd +
        (turns (L.angleLift X i) (FundamentalGroup.map (L.componentAngle i) _ b)).toAdd
    rw [map_mul, map_mul, toAdd_mul]

/-- In space the angle of a component is its solid angle. -/
lemma componentAngle_complementMap (i : Fin L.numComponents) (y : ↥L.complement) :
    L.componentAngle i (L.complementMap y) = solidAngle (L.curve i) y := by
  change sphereAngle (L.curve i) (toSphereThree y) = _
  rw [sphereAngle, if_neg (toSphereThree_ne_northPole _)]
  exact congrArg _ (ofSphereThree_toSphereThree _)

/-- The turns of the solid angles are the linking numbers. -/
theorem isLinkingHom_angleHom (x : ↥L.complement) :
    L.IsLinkingHom x (L.angleHom (L.complementMap x)) := by
  intro γ hγ p hp i
  let e := fun i => L.angleLift (L.complementMap x) i
  have h := (hγ i).symm
  set θ : C(unitInterval, ℝ) := ⟨fun t => (e i : ℝ) +
    (∫ u in (0 : ℝ)..t, ∫ s in (0 : ℝ)..1, density (L.curve i) γ s u) / (4 * Real.pi), by
      have hJ := continuous_inner_integral h.contDiff_left h.contDiff_right h.apply_ne
      have := intervalIntegral.continuous_primitive (fun a b => hJ.intervalIntegrable a b) 0
        (μ := volume)
      fun_prop⟩
  let q : Path (L.componentAngle i (L.complementMap x)) (L.componentAngle i (L.complementMap x)) :=
    (p.map L.complementMap.continuous).map (L.componentAngle i).continuous
  have hangle := L.componentAngle_complementMap i
  have h0 : θ 0 = e i := by simp [θ]
  have hθ : ∀ t, ((θ t : ℝ) : AddCircle (1 : ℝ)) = q t := fun t => by
    change _ = L.componentAngle i (L.complementMap (p t))
    rw [hangle, hp, solidAngle_comp_loop h]
    change ((((e i : ℝ) + _ : ℝ)) : AddCircle (1 : ℝ)) = _
    rw [AddCircle.coe_add, (e i).2, hangle, ← congrArg Subtype.val p.source, hp]
    rfl
  have := turns_eq (e i) q θ hθ h0
  have hk : ((turns (e i) (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))).toAdd : ℝ) =
      (Canon.linkingNumber (hγ i) : ℝ) := by
    rw [this, h0, ← linkingNumber_comm (hγ i), linkingNumber_cast h,
      gaussLinkingIntegral_eq_density]
    simp [θ, div_eq_mul_inv, mul_comm]
  exact_mod_cast hk

/-- Every link has a linking homomorphism at every base point in space. -/
theorem exists_isLinkingHom (x : ↥L.complement) : ∃ φ, L.IsLinkingHom x φ :=
  ⟨_, L.isLinkingHom_angleHom x⟩

/-- Every class of the group of a link based in space has a continuously differentiable loop in
space. -/
theorem exists_contDiff_loop_class (x : ↥L.complement)
    (a : knotGroup L.sphereImage (L.complementMap x)) :
    ∃ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (_ : ∀ i, AreDisjointLoops γ (L.curve i)) (p : Path x x),
      (∀ t : unitInterval, (p t : EuclideanSpace ℝ (Fin 3)) = γ t) ∧
      FundamentalGroup.map L.complementMap x
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) = a := by
  obtain ⟨p₀, hp₀⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath a)
  obtain ⟨γ, hγ, hγp, hγU, q, hq, hpq⟩ := exists_contDiff_loop L.isClosed_sphereImage.isOpen_compl
    (x := L.complementMap x) (toSphereThree_ne_northPole _) p₀
  have hγ0 : γ 0 = x := toSphereThree_injective ((hq 0).symm.trans (congrArg Subtype.val q.source))
  have hγL : ∀ t, γ t ∈ L.complement := fun t h => hγU t ⟨_, h, rfl⟩
  refine ⟨γ, fun i => ⟨hγ, (L.smooth i).of_le (by simp), hγp, L.periodic i,
    fun s t e => hγL s (e ▸ mem_iUnion.2 ⟨i, t, rfl⟩)⟩, ?_⟩
  let p : Path x x :=
    { toFun := fun t => ⟨γ t, hγL t⟩
      continuous_toFun := (hγ.continuous.comp continuous_subtype_val).subtype_mk _
      source' := Subtype.ext hγ0
      target' := Subtype.ext <| by
        have := hγp 0
        rw [zero_add] at this
        exact this.trans hγ0 }
  refine ⟨p, fun t => rfl, ?_⟩
  refine Eq.trans ?_ ((congrArg FundamentalGroup.fromPath
    ((Path.Homotopic.Quotient.eq.2 hpq).symm.trans hp₀)).trans rfl)
  refine congrArg (fun r => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk r)) ?_
  refine Path.ext (funext fun t => Subtype.ext ?_)
  exact (hq t).symm

/-- A link has at most one linking homomorphism at a base point. -/
theorem IsLinkingHom.unique {x : ↥L.complement}
    {φ ψ : knotGroup L.sphereImage (L.complementMap x) →*
      Multiplicative (Fin L.numComponents → ℤ)}
    (hφ : L.IsLinkingHom x φ) (hψ : L.IsLinkingHom x ψ) : φ = ψ := by
  refine MonoidHom.ext fun a => ?_
  obtain ⟨γ, hγ, p, hp, rfl⟩ := L.exists_contDiff_loop_class x a
  refine Multiplicative.toAdd.injective (funext fun i => ?_)
  rw [hφ γ hγ p hp i, hψ γ hγ p hp i]

/-- The turns of the solid angles do not see a change of base point. -/
theorem angleHom_conj {X Y : ↥(L.sphereImage)ᶜ} (a : Path X Y) (g : knotGroup L.sphereImage X) :
    L.angleHom Y (FundamentalGroup.fundamentalGroupMulEquivOfPath a g) = L.angleHom X g :=
  Multiplicative.toAdd.injective (funext fun i =>
    congrArg Multiplicative.toAdd
      (turns_map_conj (L.componentAngle i) a (L.angleLift X i) (L.angleLift Y i) g))

/-- The multivariable Alexander polynomials of a link do not depend on the base point. -/
theorem IsLinkingHom.isMultivariableAlexanderPolynomial_iff {x y : ↥L.complement}
    {φ : knotGroup L.sphereImage (L.complementMap x) →*
      Multiplicative (Fin L.numComponents → ℤ)}
    {ψ : knotGroup L.sphereImage (L.complementMap y) →*
      Multiplicative (Fin L.numComponents → ℤ)}
    (hφ : L.IsLinkingHom x φ) (hψ : L.IsLinkingHom y ψ)
    (Δ : AddMonoidAlgebra ℤ (Fin L.numComponents → ℤ)) :
    IsMultivariableAlexanderPolynomial φ Δ ↔ IsMultivariableAlexanderPolynomial ψ Δ := by
  obtain rfl := hφ.unique L (L.isLinkingHom_angleHom x)
  obtain rfl := hψ.unique L (L.isLinkingHom_angleHom y)
  have hpc := (isPathConnected_iff_pathConnectedSpace.1 L.isPathConnected_complement)
  let a : Path (L.complementMap x) (L.complementMap y) :=
    (PathConnectedSpace.somePath x y).map L.complementMap.continuous
  exact Canon.IsMultivariableAlexanderPolynomial.mulEquiv_iff
    (FundamentalGroup.fundamentalGroupMulEquivOfPath a) (L.angleHom_conj a) Δ

end Link

end Canon
