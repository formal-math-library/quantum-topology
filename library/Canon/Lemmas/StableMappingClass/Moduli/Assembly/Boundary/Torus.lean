/-
Curves of genus one as tori.
-/
import Canon.Analysis.SpecialFunctions.Elliptic.Torus
import Canon.Lemmas.RiemannSurface.SphereGenus
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Boundary.DegreeOne
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Boundary.Developing
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.Dimension
import Mathlib.Analysis.Complex.Liouville

/-!
# Tori

A torus map of modulus `τ` onto a Riemann surface is a surjective holomorphic local homeomorphism
of the plane identifying exactly the points which differ by an element of `ℤ + ℤ τ`.  A surface
with such a map has genus one, the quotient of the plane by the lattice has one, and so does every
connected compact surface of genus one.

## Main results

* `IsTorusMap`.
* `IsTorusMap.genus_eq_one`, `exists_isTorusMap_torus`.
* `exists_isTorusMap_of_genus_eq_one`: uniformisation in genus one.
-/

namespace StableMappingClass.Moduli

open Complex Set Filter Function RiemannSurface
open scoped Topology Manifold ContDiff

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The map `p` is a holomorphic local homeomorphism of the plane onto the surface with period
group `ℤ + ℤ τ`. -/
structure IsTorusMap (τ : ℂ) (p : ℂ → X) : Prop where
  /-- It is holomorphic. -/
  mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) p
  /-- It is a local homeomorphism. -/
  isLocalHomeomorph : IsLocalHomeomorph p
  /-- It is onto. -/
  surjective : Surjective p
  /-- It identifies exactly the points differing by a period. -/
  eq_iff : ∀ z z', p z = p z' ↔ ∃ m n : ℤ, z' - z = m + n * τ

namespace IsTorusMap

variable {τ : ℂ} {p : ℂ → X}

/-- The periods are periods. -/
theorem apply_add (h : IsTorusMap τ p) {z w v : ℂ} (hzw : p z = p w) :
    p (v + (w - z)) = p v := by
  obtain ⟨m, n, hmn⟩ := (h.eq_iff z w).1 hzw
  exact ((h.eq_iff v _).2 ⟨m, n, by rw [add_sub_cancel_left, hmn]⟩).symm

/-- A continuous function on the plane with the periods is bounded. -/
theorem bounded_of_periodic [CompactSpace X] (h : IsTorusMap τ p) {F : ℂ → ℂ}
    (hF : Continuous F) (hper : ∀ z z', p z = p z' → F z = F z') :
    Bornology.IsBounded (range F) := by
  have hq : Topology.IsQuotientMap p :=
    h.isLocalHomeomorph.isOpenMap.isQuotientMap h.isLocalHomeomorph.continuous h.surjective
  have hc : (F ∘ surjInv h.surjective) ∘ p = F :=
    funext fun z => hper _ _ (surjInv_eq h.surjective (p z))
  have hFc : Continuous (F ∘ surjInv h.surjective) := hq.continuous_iff.2 (by rw [hc]; exact hF)
  refine (isCompact_range hFc).isBounded.subset ?_
  rintro _ ⟨z, rfl⟩
  exact ⟨p z, congrFun hc z⟩

variable [RiemannSurface X]

/-- A local inverse which is holomorphic. -/
theorem exists_localInverse (h : IsTorusMap τ p) (z : ℂ) :
    ∃ P : OpenPartialHomeomorph ℂ X, z ∈ P.source ∧ ⇑P = p ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) P.symm P.target := by
  obtain ⟨P, hz, hP⟩ := h.isLocalHomeomorph z
  refine ⟨P, hz, hP.symm, RiemannSurfaceInverse.mdifferentiableOn_of_bijOn_of_invOn P.open_source
    P.open_target (hP ▸ h.mdifferentiable).mdifferentiableOn P.bijOn
    ⟨P.leftInvOn, P.rightInvOn⟩ P.continuousOn_symm⟩

/-- In a chart the map is holomorphic with nonvanishing derivative. -/
theorem differentiableAt_chart_comp (h : IsTorusMap τ p) (e : atlas ℂ X) {z : ℂ}
    (hz : p z ∈ e.1.source) :
    DifferentiableAt ℂ (e.1 ∘ p) z ∧ deriv (e.1 ∘ p) z ≠ 0 := by
  have hd : DifferentiableAt ℂ (e.1 ∘ p) z := mdifferentiableAt_iff_differentiableAt.1
    ((mdifferentiableAt_atlas e.2 hz).comp z (h.mdifferentiable z))
  refine ⟨hd, ?_⟩
  obtain ⟨P, hP, hPp, hPd⟩ := h.exists_localInverse z
  have hσ : DifferentiableAt ℂ (P.symm ∘ e.1.symm) (e.1 (p z)) := by
    refine mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp _ ?_
      (mdifferentiableAt_atlas_symm e.2 (e.1.map_source hz)))
    rw [e.1.left_inv hz, ← hPp]
    exact (hPd _ (P.map_source hP)).mdifferentiableAt (P.open_target.mem_nhds (P.map_source hP))
  have hev : (P.symm ∘ e.1.symm) ∘ (e.1 ∘ p) =ᶠ[𝓝 z] id := by
    filter_upwards [P.open_source.mem_nhds hP,
      (h.mdifferentiable z).continuousAt.preimage_mem_nhds (e.1.open_source.mem_nhds hz)]
      with w hw hw'
    show P.symm (e.1.symm (e.1 (p w))) = w
    rw [e.1.left_inv hw', ← hPp, P.left_inv hw]
  intro h0
  have h1 := (hσ.hasDerivAt.comp z hd.hasDerivAt).congr_of_eventuallyEq hev.symm
  rw [h0, mul_zero] at h1
  exact zero_ne_one (h1.unique (hasDerivAt_id z))

/-- The derivatives in two charts differ by the derivative of the change of charts. -/
theorem deriv_chart_comp (h : IsTorusMap τ p) (e e' : atlas ℂ X) {z : ℂ}
    (hz : p z ∈ e.1.source) (hz' : p z ∈ e'.1.source) :
    deriv (e.1 ∘ p) z = deriv (e'.1.symm.trans e.1) (e'.1 (p z)) * deriv (e'.1 ∘ p) z := by
  have hs : e'.1 (p z) ∈ (e'.1.symm.trans e.1).source := by
    simp [e'.1.map_source hz', e'.1.left_inv hz', hz]
  refine Eq.trans ?_ (deriv_comp z (h₂ := e'.1.symm.trans e.1) (h := e'.1 ∘ p)
    (differentiableAt_transition e e' hs) (h.differentiableAt_chart_comp e' hz').1)
  refine EventuallyEq.deriv_eq ?_
  filter_upwards [(h.mdifferentiable z).continuousAt.preimage_mem_nhds
    (e'.1.open_source.mem_nhds hz')] with w hw
  simp [e'.1.left_inv hw]

/-- **The form `dz` of a torus.** -/
theorem exists_form (h : IsTorusMap τ p) : ∃ θ ∈ holomorphicOneForms X,
    ∀ (e : atlas ℂ X) z, p z ∈ e.1.source → θ e (e.1 (p z)) = (deriv (e.1 ∘ p) z)⁻¹ := by
  classical
  set θ : atlas ℂ X → ℂ → ℂ := fun e => e.1.target.indicator fun u =>
    (deriv (e.1 ∘ p) (surjInv h.surjective (e.1.symm u)))⁻¹ with hθ
  have hval : ∀ (e : atlas ℂ X) z, p z ∈ e.1.source →
      θ e (e.1 (p z)) = (deriv (e.1 ∘ p) z)⁻¹ := fun e z hz => by
    set w := surjInv h.surjective (p z)
    have hw : p w = p z := surjInv_eq _ _
    rw [hθ]
    simp only [indicator_of_mem (e.1.map_source hz), e.1.left_inv hz]
    have hfun : (e.1 ∘ p) = fun v => (e.1 ∘ p) (v + (z - w)) := funext fun v =>
      congrArg e.1 (h.apply_add hw).symm
    conv_rhs => rw [← add_sub_cancel w z, ← deriv_comp_add_const, ← hfun]
  refine ⟨θ, fun e e' => ⟨fun u hu => DifferentiableAt.differentiableWithinAt ?_,
    fun u hu => indicator_of_notMem hu _, fun u hu => ?_⟩, hval⟩
  · obtain ⟨w, hw⟩ := h.surjective (e.1.symm u)
    obtain ⟨P, hP, hPp, hPd⟩ := h.exists_localInverse w
    have hu' : e.1.symm u ∈ P.target := by rw [← hw, ← hPp]; exact P.map_source hP
    have hσ : DifferentiableAt ℂ (P.symm ∘ e.1.symm) u := mdifferentiableAt_iff_differentiableAt.1
      (((hPd _ hu').mdifferentiableAt (P.open_target.mem_nhds hu')).comp u
        (mdifferentiableAt_atlas_symm e.2 hu))
    have hS : IsOpen (e.1.source ∩ P.target) := e.1.open_source.inter P.open_target
    have hd : DifferentiableOn ℂ (e.1 ∘ p) (p ⁻¹' e.1.source) := fun v hv =>
      (h.differentiableAt_chart_comp e hv).1.differentiableWithinAt
    have hmem : (P.symm ∘ e.1.symm) u ∈ p ⁻¹' e.1.source := by
      rw [mem_preimage, ← hPp, comp_apply, P.right_inv hu']
      exact e.1.map_target hu
    have hopen : IsOpen (p ⁻¹' e.1.source) :=
      e.1.open_source.preimage h.mdifferentiable.continuous
    refine DifferentiableAt.congr_of_eventuallyEq (f := fun y => (deriv (e.1 ∘ p)
      ((P.symm ∘ e.1.symm) y))⁻¹) ?_ ?_
    · exact (DifferentiableAt.comp (g := deriv (e.1 ∘ p)) u
        ((hd.analyticAt (hopen.mem_nhds hmem)).deriv.differentiableAt) hσ).inv
        (h.differentiableAt_chart_comp e hmem).2
    · filter_upwards [e.1.open_target.mem_nhds hu,
        (e.1.continuousAt_symm hu).preimage_mem_nhds (P.open_target.mem_nhds hu')] with y hy hy'
      have hpy : p ((P.symm ∘ e.1.symm) y) = e.1.symm y := by
        rw [← hPp, comp_apply, P.right_inv hy']
      rw [← hval e _ (hpy ▸ e.1.map_target hy), hpy, e.1.right_inv hy]
  · obtain ⟨hut, hus⟩ : u ∈ e'.1.target ∧ e'.1.symm u ∈ e.1.source := by simpa using hu
    obtain ⟨w, hw⟩ := h.surjective (e'.1.symm u)
    have hwe : p w ∈ e.1.source := hw ▸ hus
    have hwe' : p w ∈ e'.1.source := hw ▸ e'.1.map_target hut
    obtain rfl : u = e'.1 (p w) := by rw [hw, e'.1.right_inv hut]
    have hne := deriv_transition_ne_zero e e' hu
    rw [show (e'.1.symm.trans e.1) (e'.1 (p w)) = e.1 (p w) by simp [e'.1.left_inv hwe'],
      hval e w hwe, hval e' w hwe', h.deriv_chart_comp e e' hwe hwe', mul_inv]
    field_simp

variable [CompactSpace X]

/-- **A torus has genus one.** -/
theorem genus_eq_one (h : IsTorusMap τ p) : Surface.genus X = 1 := by
  have : ConnectedSpace X := h.surjective.connectedSpace h.mdifferentiable.continuous
  rw [← finrank_holomorphicOneForms]
  obtain ⟨θ, hθ, hval⟩ := h.exists_form
  let c := fun z => chartAt ℂ (p z)
  refine finrank_eq_one (⟨θ, hθ⟩ : holomorphicOneForms X) (fun h0 => ?_) fun η => ?_
  · have he : p 0 ∈ (c 0).source := mem_chart_source ℂ _
    have := hval ⟨c 0, chart_mem_atlas ℂ _⟩ 0 he
    rw [show θ = 0 from congrArg Subtype.val h0, Pi.zero_apply, Pi.zero_apply, eq_comm,
      inv_eq_zero] at this
    exact (h.differentiableAt_chart_comp _ he).2 this
  obtain ⟨η, hη⟩ := η
  set F : ℂ → ℂ := fun z =>
    η ⟨c z, chart_mem_atlas ℂ _⟩ (c z (p z)) * deriv (c z ∘ p) z with hF
  have hind : ∀ (e : atlas ℂ X) z, p z ∈ e.1.source →
      F z = η e (e.1 (p z)) * deriv (e.1 ∘ p) z := fun e z hz => by
    set e₀ : atlas ℂ X := ⟨c z, chart_mem_atlas ℂ _⟩
    have hz₀ : p z ∈ e₀.1.source := mem_chart_source ℂ _
    have hs : e₀.1 (p z) ∈ (e₀.1.symm.trans e.1).source := by
      simp [e₀.1.map_source hz₀, e₀.1.left_inv hz₀, hz]
    show η e₀ (e₀.1 (p z)) * deriv (e₀.1 ∘ p) z = _
    rw [(hη e e₀).2.2 _ hs,
      show (e₀.1.symm.trans e.1) (e₀.1 (p z)) = e.1 (p z) by simp [e₀.1.left_inv hz₀],
      h.deriv_chart_comp e e₀ hz hz₀, mul_assoc]
  have hFd : Differentiable ℂ F := fun z => by
    set e : atlas ℂ X := ⟨c z, chart_mem_atlas ℂ _⟩
    have he : p z ∈ e.1.source := mem_chart_source ℂ _
    have hopen : IsOpen (p ⁻¹' e.1.source) :=
      e.1.open_source.preimage h.mdifferentiable.continuous
    have hd : DifferentiableOn ℂ (e.1 ∘ p) (p ⁻¹' e.1.source) := fun v hv =>
      (h.differentiableAt_chart_comp e hv).1.differentiableWithinAt
    refine DifferentiableAt.congr_of_eventuallyEq
      (f := fun v => η e (e.1 (p v)) * deriv (e.1 ∘ p) v) ?_ ?_
    · exact ((((hη e e).1).differentiableAt (e.1.open_target.mem_nhds (e.1.map_source he))).comp
        z (h.differentiableAt_chart_comp e he).1).mul
        (hd.analyticAt (hopen.mem_nhds he)).deriv.differentiableAt
    · filter_upwards [hopen.mem_nhds he] with v hv using hind e v hv
  have hper : ∀ z z', p z = p z' → F z = F z' := fun z z' hzz => by
    set e : atlas ℂ X := ⟨c z, chart_mem_atlas ℂ _⟩
    have he : p z ∈ e.1.source := mem_chart_source ℂ _
    rw [hind e z he, hind e z' (hzz ▸ he), ← hzz]
    have hfun : (e.1 ∘ p) = fun v => (e.1 ∘ p) (v + (z' - z)) := funext fun v =>
      congrArg e.1 (h.apply_add hzz).symm
    conv_rhs => rw [← add_sub_cancel z z', ← deriv_comp_add_const, ← hfun]
  have hconst := hFd.apply_eq_apply_of_bounded (h.bounded_of_periodic hFd.continuous hper)
  refine ⟨F 0, Subtype.ext (funext fun e => funext fun u => ?_)⟩
  show F 0 * θ e u = η e u
  by_cases hu : u ∈ e.1.target
  · obtain ⟨w, hw⟩ := h.surjective (e.1.symm u)
    have hwe : p w ∈ e.1.source := hw ▸ e.1.map_target hu
    obtain rfl : u = e.1 (p w) := by rw [hw, e.1.right_inv hu]
    rw [hval e w hwe, hconst 0 w, hind e w hwe,
      mul_inv_cancel_right₀ (h.differentiableAt_chart_comp e hwe).2]
  · rw [(hθ e e).2.1 hu, (hη e e).2.1 hu, Pi.zero_apply, mul_zero]

end IsTorusMap

/-- **The quotient of the plane by `ℤ + ℤ τ`.** -/
theorem exists_isTorusMap_torus {τ : ℂ} (hτ : τ.im ≠ 0) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (_ : RiemannSurface X)
      (_ : CompactSpace X) (p : ℂ → X), IsTorusMap τ p := by
  have hind : LinearIndependent ℝ ![(1 : ℂ), τ] := by
    refine LinearIndependent.pair_iff.2 fun s t hst => ?_
    have h2 : t * τ.im = 0 := by simpa using congrArg Complex.im hst
    obtain rfl : t = 0 := (mul_eq_zero.1 h2).resolve_right hτ
    exact ⟨by simpa using hst, rfl⟩
  let L : PeriodPair := ⟨1, τ, hind⟩
  have hlh : IsLocalHomeomorph ((↑) : ℂ → L.Torus) :=
    (isAddQuotientCoveringMap_quotientMk_of_properlyDiscontinuousVAdd
      (G := L.lattice.toAddSubgroup.op) (E := ℂ)).isCoveringMap.isLocalHomeomorph
  have hclosed : IsClosed (L.lattice.toAddSubgroup : Set ℂ) := L.isClosed_lattice
  have hT2 : T2Space L.Torus := inferInstance
  have hper : ∀ z w : ℂ, w ∈ L.lattice → ((z + w : ℂ) : L.Torus) = (z : L.Torus) := fun z w hw => by
    rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff w).mpr hw, add_zero]
  have hcomp : CompactSpace L.Torus := ⟨by
    have h := IsZLattice.isCompact_range_of_periodic L.lattice
      (QuotientAddGroup.mk : ℂ → L.Torus) continuous_quot_mk hper
    rwa [range_eq_univ.2 QuotientAddGroup.mk_surjective] at h⟩
  have hsm : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω ((↑) : ℂ → L.Torus) :=
    hlh.contMDiff_of_chartedSpaceOfRightInverse
      (Quotient.mk_surjective (s := AddAction.orbitRel L.lattice.toAddSubgroup.op ℂ)
        ).hasRightInverse.choose_spec rfl fun x y h =>
      ⟨fun z => z + (y - x),
        (contMDiff_iff_contDiff.2 (contDiff_id.add contDiff_const)).contMDiffAt,
        add_sub_cancel x y, Eventually.of_forall fun z => hper z (y - x) (by
          simpa [neg_add_eq_sub] using QuotientAddGroup.eq.1 h)⟩
  refine ⟨L.Torus, inferInstance, inferInstance, ⟨⟩, hcomp, (↑), hsm.mdifferentiable (by simp),
    hlh, QuotientAddGroup.mk_surjective, fun z z' => ?_⟩
  rw [QuotientAddGroup.eq]
  simp only [Submodule.mem_toAddSubgroup, PeriodPair.mem_lattice, L, mul_one, neg_add_eq_sub,
    eq_comm]

variable [RiemannSurface X] [CompactSpace X] [ConnectedSpace X]

/-- On a surface of genus one some form has no zeros. -/
theorem exists_form_ne_zero_of_genus_eq_one (hg : Surface.genus X = 1) :
    ∃ θ ∈ holomorphicOneForms X, ∀ e : atlas ℂ X, ∀ w ∈ e.1.target, θ e w ≠ 0 := by
  have hr : Module.finrank ℂ (holomorphicOneForms X) = 1 := by
    rw [finrank_holomorphicOneForms, hg]
  have : Nontrivial (holomorphicOneForms X) := Module.nontrivial_of_finrank_eq_succ hr
  obtain ⟨⟨θ, hθ⟩, hne⟩ := exists_ne (0 : holomorphicOneForms X)
  refine ⟨θ, hθ, fun e w hw h0 => ?_⟩
  set x := e.1.symm w
  have hvan : ∀ η ∈ holomorphicOneForms X,
      η ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩ (chartAt ℂ x x) = 0 := fun η hη => by
    obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one hr hne ⟨η, hη⟩
    obtain rfl : a • θ = η := congrArg Subtype.val ha
    set e₀ : atlas ℂ X := ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩
    have hs : e₀.1 x ∈ (e₀.1.symm.trans e.1).source := by
      simp [e₀, (chartAt ℂ x).map_source (mem_chart_source ℂ x),
        (chartAt ℂ x).left_inv (mem_chart_source ℂ x), x, e.1.map_target hw]
    show a * θ e₀ (e₀.1 x) = 0
    rw [(hθ e e₀).2.2 _ hs, show (e₀.1.symm.trans e.1) (e₀.1 x) = w by
      simp [e₀, (chartAt ℂ x).left_inv (mem_chart_source ℂ x), x, e.1.right_inv hw], h0]
    simp
  obtain ⟨f, hf, hfd, hfp⟩ := exists_order_eq_neg_one hvan
  let := Canon.Models.RiemannSphereOnePoint.sphereChartedSpace
  have := Canon.Models.RiemannSphereOnePoint.sphere_riemannSurface
  obtain ⟨f', -⟩ := exists_biholomorph_sphere hf hfd hfp
  rw [Canon.Models.RiemannSphereOnePoint.genus_eq_zero_of_homeomorph (biholHomeomorph f')] at hg
  exact zero_ne_one hg

/-- **Uniformisation in genus one.** -/
theorem exists_isTorusMap_of_genus_eq_one (hg : Surface.genus X = 1) (x₀ : X) :
    ∃ τ : ℂ, 0 < τ.im ∧ ∃ p : ℂ → X, p 0 = x₀ ∧ IsTorusMap τ p := by
  obtain ⟨θ, hθ, h0⟩ := exists_form_ne_zero_of_genus_eq_one hg
  obtain ⟨q, hq0, hq⟩ := exists_developing hθ h0 x₀
  obtain ⟨hqd, hql, hqs, b, hqb⟩ := exists_lattice_of_developing hθ h0 hq
  have hb : ∀ i, b i ≠ 0 := b.ne_zero
  have him : (b 1 / b 0).im ≠ 0 := fun hi => by
    have hli : LinearIndependent ℝ ![b 0, b 1] := by
      convert b.linearIndependent using 1
      ext i; fin_cases i <;> rfl
    have hr : b 1 = (b 1 / b 0).re • b 0 := by
      rw [Complex.real_smul, show ((b 1 / b 0).re : ℂ) = b 1 / b 0 by
        apply Complex.ext <;> simp [hi], div_mul_cancel₀ _ (hb 0)]
    exact one_ne_zero ((LinearIndependent.pair_iff.1 hli ((b 1 / b 0).re) (-1)
      (by rw [← hr, neg_one_smul, add_neg_cancel])).2 |> neg_eq_zero.1)
  obtain ⟨i, j, hij, hpos⟩ : ∃ i j : Fin 2, i ≠ j ∧ 0 < (b j / b i).im := by
    rcases lt_or_gt_of_ne him with h | h
    · refine ⟨1, 0, by decide, ?_⟩
      rw [← inv_div, Complex.inv_im]
      exact div_pos (neg_pos.2 h) (normSq_pos.2 (div_ne_zero (hb 1) (hb 0)))
    · exact ⟨0, 1, by decide, h⟩
  have hrange : range b = {b i, b j} := by
    ext y
    simp only [mem_range, Fin.exists_fin_two, mem_insert_iff, mem_singleton_iff]
    clear hpos hqb
    revert hij
    fin_cases i <;> fin_cases j <;> simp [eq_comm, or_comm]
  refine ⟨b j / b i, hpos, fun z => q (b i * z), by simp [hq0],
    ⟨hqd.comp (mdifferentiable_iff_differentiable.2 (differentiable_id.const_mul _)),
      hql.comp (Homeomorph.mulLeft₀ _ (hb i)).isLocalHomeomorph,
      hqs.comp (Homeomorph.mulLeft₀ _ (hb i)).surjective, fun z z' => ?_⟩⟩
  rw [hqb, hrange, Submodule.mem_span_pair]
  refine exists_congr fun m => exists_congr fun n => ?_
  rw [zsmul_eq_mul, zsmul_eq_mul, eq_comm, ← mul_left_inj' (hb i)]
  field_simp [hb i]

end

end StableMappingClass.Moduli
