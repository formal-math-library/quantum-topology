import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Collar
import Canon.Other.Proofs.Lemmas.Manifold.Curve.Class
import Canon.Other.Proofs.Lemmas.Manifold.Handlebody.Boundary
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.Manifold.TwoComplements
import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity
import Canon.Other.Proofs.Manifold.HeegaardSplitting
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# A splitting along a thickened surface has positive genus

The boundary of a ball is a sphere, on which every closed curve is null-homologous. On a surface
containing a punctured torus a map to the circle that is constant off a band round the first
circle of the torus winds once on the second.

## Main results

* `Canon.IsHandlebody.nonempty_manifoldBoundary_homeomorph_sphere`
* `Canon.CassonHeegaard.SplitsAlong.genus_pos`
-/

noncomputable section

open Set Metric Topology Module Function
open scoped Manifold ContDiff

namespace Canon

/-- The boundary of a handlebody of genus zero is a sphere. -/
theorem IsHandlebody.nonempty_manifoldBoundary_homeomorph_sphere {X : Type*} [TopologicalSpace X]
    (h : IsHandlebody 0 X) :
    Nonempty (manifoldBoundary 3 X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨e⟩ := h
  let L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℂ × ℝ := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hH : standardHandlebody 0 = closedBall (0 : ℂ) 2 ×ˢ Icc (0 : ℝ) 1 := by
    simp [standardHandlebody, discWithHoles]
  set S : Set (EuclideanSpace ℝ (Fin 3)) := L ⁻¹' standardHandlebody 0 with hS
  have hc : Convex ℝ S := (hH ▸ (convex_closedBall _ _).prod (convex_Icc _ _) :
    Convex ℝ (standardHandlebody 0)).linear_preimage L.toLinearEquiv.toLinearMap
  have hne : (interior S).Nonempty := by
    rw [hS, show ⇑L = ⇑L.toHomeomorph from rfl, ← L.toHomeomorph.preimage_interior, hH,
      interior_prod_eq,
      interior_closedBall _ two_ne_zero, interior_Icc]
    exact Nonempty.preimage ⟨(0, 1 / 2), by norm_num⟩ L.surjective
  have hb : Bornology.IsBounded S := by
    rw [hS, ← L.image_symm_eq_preimage]
    exact ((hH ▸ (isCompact_closedBall _ _).prod isCompact_Icc :
      IsCompact (standardHandlebody 0)).image L.symm.continuous).isBounded
  obtain ⟨k, -, -, hk⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hne hb
  set Φ : (ℂ × ℝ) ≃ₜ EuclideanSpace ℝ (Fin 3) := L.toHomeomorph.symm.trans k
  have hΦ : Φ '' frontier (standardHandlebody 0) = sphere 0 1 := by
    rw [← hk, hS, show ⇑L = ⇑L.toHomeomorph from rfl, ← L.toHomeomorph.preimage_frontier,
      ← L.toHomeomorph.image_symm, image_image]
    rfl
  set f : X → EuclideanSpace ℝ (Fin 3) := Φ ∘ Subtype.val ∘ e
  have hf : IsEmbedding f :=
    Φ.isEmbedding.comp (IsEmbedding.subtypeVal.comp e.isEmbedding)
  have hrange : range (f ∘ (Subtype.val : manifoldBoundary 3 X → X)) = sphere 0 1 := by
    rw [range_comp, Subtype.range_coe, image_comp, image_comp, image_manifoldBoundary,
      image_manifoldBoundary_eq_frontier (by simp) (isClosed_standardHandlebody 0), hΦ]
  exact ⟨(hf.comp IsEmbedding.subtypeVal).toHomeomorph.trans (.setCongr hrange)⟩

namespace CassonHeegaard

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {U V K : Set M} {g : ℕ} {e : (Circle × Circle) × ℝ → M}

/-- The circle pinched so that the arc to the right of `re = 1 / 2` goes to `1`. -/
def pinch (w : Circle) : ℂ :=
  ⟨min 1 (2 * (w : ℂ).re), (w : ℂ).im * max 0 (min 1 (1 - 2 * (w : ℂ).re))⟩

theorem pinch_ne_zero (w : Circle) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    (1 - s) • pinch w + s • (w : ℂ) ≠ 0 := fun h => by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [pinch, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
    Complex.zero_re, Complex.zero_im] at hre him
  have hw : (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 = 1 := by
    have := w.normSq_coe
    rw [Complex.normSq_apply] at this
    linarith
  rcases lt_trichotomy (w : ℂ).re 0 with hr | hr | hr
  · have hm : min 1 (2 * (w : ℂ).re) = 2 * (w : ℂ).re := min_eq_right (by linarith)
    rw [hm] at hre
    nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (neg_nonneg.2 hr.le)]
  · rw [hr] at hre him hw
    norm_num at him
    have : (w : ℂ).im = 0 := by linarith
    rw [this] at hw
    norm_num at hw
  · have hm : 0 < min 1 (2 * (w : ℂ).re) := lt_min one_pos (by linarith)
    rcases eq_or_lt_of_le hs.2 with rfl | h1
    · linarith
    · nlinarith [mul_pos (sub_pos.2 h1) hm, mul_nonneg hs.1 hr.le]

theorem pinch_of_le {w : Circle} (hw : 1 / 2 ≤ (w : ℂ).re) : pinch w = 1 := by
  apply Complex.ext
  · simp [pinch, show (1 : ℝ) ≤ 2 * (w : ℂ).re by linarith]
  · simp [pinch, show min 1 (1 - 2 * (w : ℂ).re) ≤ 0 from (min_le_right _ _).trans (by linarith)]

theorem continuous_pinch : Continuous pinch := by
  have h : pinch = fun w : Circle => Complex.equivRealProdCLM.symm
      (min 1 (2 * (w : ℂ).re), (w : ℂ).im * max 0 (min 1 (1 - 2 * (w : ℂ).re))) :=
    funext fun w => Complex.ext (by simp [pinch]) (by simp [pinch])
  rw [h]
  fun_prop

/-- The sphere carries no punctured torus: a splitting along a thickened surface has positive
genus. -/
theorem SplitsAlong.genus_pos (h : SplitsAlong U V e) (he : IsThickSurface o K e)
    (hUV : IsHeegaardSplitting g U V) : 0 < g := by
  classical
  refine Nat.pos_of_ne_zero fun hg => ?_
  subst hg
  -- the points of the splitting surface in the thickened surface are those at height zero
  have hmem : ∀ p ∈ thickDomain, e p ∈ U ∩ V ↔ p.2 = 0 := fun p hp => by
    rw [mem_inter_iff, h.mem_left p hp, h.mem_right p hp]
    exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩
  -- the band round the first circle
  set A : Set ((Circle × Circle) × ℝ) := {p | (p.1.2 : ℂ).re < 1 / 2 ∧ |p.2| < 1}
  set B : Set ((Circle × Circle) × ℝ) := {p | (p.1.2 : ℂ).re ≤ 1 / 2 ∧ p.2 = 0}
  have hcirc : Continuous fun p : (Circle × Circle) × ℝ => (p.1.2 : ℂ).re := by fun_prop
  have hdom : ∀ p : (Circle × Circle) × ℝ, (p.1.2 : ℂ).re ≤ 1 / 2 → p ∈ thickDomain := by
    rintro p hp ⟨v, hv, hvp⟩
    have hv2 : |v.2| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [hv.out])
    have hp2 : p.1.2 = Circle.exp v.2 := (congrArg Prod.snd hvp).symm
    have h1 : Real.cos 1 ≤ Real.cos v.2 := by
      rw [← Real.cos_abs v.2]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.two_le_pi]) hv2
    rw [hp2, Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at hp
    have h2 : Real.cos (Real.pi / 3) < Real.cos 1 := Real.cos_lt_cos_of_nonneg_of_le_pi
      zero_le_one (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three])
    rw [Real.cos_pi_div_three] at h2
    linarith
  have hA : IsOpen (e '' A) := he.isOpen_image
    ((isOpen_lt hcirc continuous_const).inter (isOpen_lt continuous_snd.abs continuous_const))
    fun p hp => hdom p hp.1.le
  have hBc : IsCompact B := by
    refine (isCompact_univ.prod isCompact_singleton).of_isClosed_subset
      ((isClosed_le hcirc continuous_const).inter (isClosed_eq continuous_snd continuous_const))
      (fun p hp => ⟨mem_univ p.1, hp.2⟩ : B ⊆ univ ×ˢ {(0 : ℝ)})
  have hBd : B ⊆ thickDomain := fun p hp => hdom p hp.1
  have : CompactSpace B := isCompact_iff_compactSpace.1 hBc
  let j : C(B, M) := ⟨fun p => e p, he.contMDiffOn.continuousOn.comp_continuous
    continuous_subtype_val fun p => hBd p.2⟩
  have hj : IsEmbedding j := (j.continuous.isClosedEmbedding fun p q hpq =>
    Subtype.ext (he.injOn (hBd p.2) (hBd q.2) hpq)).isEmbedding
  -- a map of the splitting surface to the punctured plane
  let F : ↥(U ∩ V) → ℂ := fun x =>
    if hx : (x : M) ∈ range j then pinch (hx.choose.1.1.2) else 1
  have hF : ∀ (p : B) (x : ↥(U ∩ V)), j p = x → F x = pinch p.1.1.2 := fun p x hpx => by
    have hx : (x : M) ∈ range j := ⟨p, hpx⟩
    simp only [F, dif_pos hx]
    rw [show hx.choose = p from hj.injective (hx.choose_spec.trans hpx.symm)]
  set C₁ : Set ↥(U ∩ V) := Subtype.val ⁻¹' range j
  set C₂ : Set ↥(U ∩ V) := Subtype.val ⁻¹' (e '' A)ᶜ
  have hcover : C₁ ∪ C₂ = univ := eq_univ_of_forall fun x => by
    refine (em ((x : M) ∈ e '' A)).elim (fun ⟨p, hp, hpx⟩ => Or.inl ?_) Or.inr
    exact ⟨⟨p, hp.1.le, (hmem p (hdom p hp.1.le)).1 (hpx ▸ x.2)⟩, hpx⟩
  have hFc : Continuous F := by
    rw [← continuousOn_univ, ← hcover]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      ((isCompact_range j.continuous).isClosed.preimage continuous_subtype_val)
      (hA.isClosed_compl.preimage continuous_subtype_val)
    · rw [continuousOn_iff_continuous_domRestrict]
      let s := hj.toHomeomorph
      refine (continuous_pinch.comp ((continuous_snd.comp (continuous_fst.comp
        continuous_subtype_val)).comp (s.symm.continuous.comp
          (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val)
            fun x : C₁ => x.2)))).congr fun x => ?_
      exact (hF _ x.1 (congrArg Subtype.val (s.apply_symm_apply ⟨_, x.2⟩))).symm
    · refine continuousOn_const.congr (f := fun _ => (1 : ℂ)) fun x hx => ?_
      by_cases hxj : (x : M) ∈ range j
      · obtain ⟨p, hp⟩ := hxj
        rw [hF p x hp]
        refine pinch_of_le (le_of_not_gt fun hlt => hx ⟨p, ⟨hlt, ?_⟩, hp⟩)
        simp [p.2.2]
      · simp only [F, dif_neg hxj]
  have hF0 : ∀ x, F x ≠ 0 := fun x => by
    by_cases hxj : (x : M) ∈ range j
    · obtain ⟨p, hp⟩ := hxj
      rw [hF p x hp]
      simpa using pinch_ne_zero p.1.1.2 0 ⟨le_rfl, zero_le_one⟩
    · simp only [F, dif_neg hxj]
      exact one_ne_zero
  -- the second circle of the torus winds once and is null-homologous on the sphere
  have hw : ∀ w : Circle, ((Circle.exp Real.pi, w), (0 : ℝ)) ∈ thickDomain := by
    rintro w ⟨v, hv, hvp⟩
    have hv1 : |v.1| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [hv.out])
    have h1 := congrArg (fun q : Circle × Circle => (q.1 : ℂ).re) hvp
    simp [Complex.exp_ofReal_mul_I_re] at h1
    have := Real.cos_pos_of_mem_Ioo (x := v.1)
      ⟨by linarith [(abs_le.1 hv1).1, Real.two_le_pi, Real.pi_gt_three],
        by linarith [(abs_le.1 hv1).2, Real.pi_gt_three]⟩
    linarith
  let γ : C(Circle, ↥(U ∩ V)) :=
    ⟨fun w => ⟨e ((Circle.exp Real.pi, w), 0), (hmem _ (hw w)).2 rfl⟩,
      (he.contMDiffOn.continuousOn.comp_continuous (by fun_prop) hw).subtype_mk _⟩
  have hγ : IsNullHomologousCurve γ := by
    obtain ⟨k⟩ := hUV.isHandlebody_left.nonempty_manifoldBoundary_homeomorph_sphere
    have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      simplyConnectedSpace_sphere (by simp)
    let b : manifoldBoundary 3 U ≃ₜ ↥(U ∩ V) :=
      (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).toHomeomorph.trans
        (.setCongr (by rw [range_comp, Subtype.range_coe, hUV.inter_eq_boundary_left]))
    let t := k.symm.trans b
    have := isNullHomologousCurve_of_factor
      ((⟨t.symm, t.symm.continuous⟩ : C(↥(U ∩ V), _)).comp γ) ⟨t, t.continuous⟩
    convert this using 1
    ext w : 1
    exact (t.apply_symm_apply (γ w)).symm
  let π : C(↥(U ∩ V), {z : ℂ // z ≠ 0}) := ⟨fun x => ⟨F x, hF0 x⟩, hFc.subtype_mk _⟩
  let d : C({z : ℂ // z ≠ 0}, Circle) :=
    ⟨fun z => ⟨z.1 / (‖z.1‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 z.2)])⟩,
      Continuous.subtype_mk (continuous_subtype_val.div (by fun_prop) fun z =>
        Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 z.2)) _⟩
  have hπγ : ∀ w, F (γ w) = pinch w := fun w => by
    by_cases hwr : (w : ℂ).re ≤ 1 / 2
    · exact hF ⟨((Circle.exp Real.pi, w), 0), hwr, rfl⟩ (γ w) rfl
    · rw [pinch_of_le (le_of_lt (not_le.1 hwr))]
      by_cases hxj : (γ w : M) ∈ range j
      · obtain ⟨p, hp⟩ := hxj
        have := he.injOn (hBd p.2) (hw w) hp
        exact absurd (le_of_eq_of_le (by rw [this]) p.2.1) hwr
      · simp only [F, dif_neg hxj]
  let H : C(unitInterval × Circle, {z : ℂ // z ≠ 0}) :=
    ⟨fun x => ⟨(1 - (x.1 : ℝ)) • pinch x.2 + (x.1 : ℝ) • (x.2 : ℂ),
      pinch_ne_zero x.2 x.1 x.1.2⟩, by
        have := continuous_pinch
        exact Continuous.subtype_mk (by fun_prop) _⟩
  have hhom : (d.comp (π.comp γ)).Homotopic (ContinuousMap.id Circle) :=
    ⟨⟨d.comp H, fun w => by
        refine congrArg d (Subtype.ext ?_)
        show (1 - (0 : ℝ)) • pinch w + (0 : ℝ) • (w : ℂ) = F (γ w)
        simp [hπγ],
      fun w => by
        refine Subtype.ext ?_
        show ((1 - (1 : ℝ)) • pinch w + (1 : ℝ) • (w : ℂ)) /
          (‖(1 - (1 : ℝ)) • pinch w + (1 : ℝ) • (w : ℂ)‖ : ℂ) = (w : ℂ)
        simp [Circle.norm_coe]⟩⟩
  exact not_isNullHomologousCurve_of_winds_once (ContinuousMap.id Circle)
    (ContinuousMap.id Circle) (fun _ => rfl) (((hγ.comp π).comp d).of_homotopic hhom)

end CassonHeegaard

end Canon

end
