/-
The boundary of a side of an annulus in the solid torus.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Parallel.Side
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.BandBoundary
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.TorusCurve
import Canon.Other.Proofs.Lemmas.Manifold.ConvexBody
import Canon.Other.Proofs.Lemmas.Manifold.DisjointSlope
import Canon.Other.Proofs.Lemmas.Topology.Plane.CircleHomeomorphism

/-!
# The boundary of a side of an annulus in the solid torus

An annulus of nonzero winding in the solid torus meets the boundary torus in two circles of one
slope. A homeomorphism of the torus takes them to the levels `± 1` and the part of the torus in
a side of the annulus to the upper half, so the side is a manifold bounded by a torus, and a twist
of its parametrisation makes the meridian null-homotopic in the side.

## Main results

* `Manifold3.SeifertIsotopy.IsBandSide.isTopologicalManifoldWithBoundary`
* `Manifold3.SeifertIsotopy.IsAnnulusSide.mem_iff_im`
* `Manifold3.SeifertIsotopy.IsAnnulusSide.exists_torusLevels`
* `Manifold3.SeifertIsotopy.IsAnnulusSide.exists_boundaryParam`
-/

noncomputable section

open Set Function Topology Metric Real
open scoped unitInterval

namespace Manifold3.SeifertIsotopy

open Canon Canon.CompanionTorus

/-- The winding of a map of the circle is unique. -/
theorem eq_of_exp_mul_zpow_eq {θ θ' : C(Circle, ℝ)} {m n : ℤ}
    (h : ∀ z, Circle.exp (θ z) * z ^ m = Circle.exp (θ' z) * z ^ n) : m = n :=
  Circle.eq_of_homotopic_zpow' (f := ⟨fun z => z ^ m, by fun_prop⟩)
    (g := ⟨fun z => z ^ n, by fun_prop⟩) (fun _ => rfl) (fun _ => rfl)
    ((homotopic_zpow_of_eq_exp_mul (f := ⟨fun z => Circle.exp (θ z) * z ^ m, by fun_prop⟩)
      (fun _ => rfl)).symm.trans (homotopic_zpow_of_eq_exp_mul (fun z => h z)))

/-- A twist of degree `k` along the upper quarter of the circle winds `k` times. -/
theorem exists_twist_eq (k : ℤ) :
    ∃ θ : C(Circle, ℝ), ∀ z, twist k z = Circle.exp (θ z) * z ^ k := by
  obtain ⟨θ, m, hm⟩ := exists_eq_exp_mul_zpow ⟨twist k, continuous_twist k⟩
  have hm' : ∀ z, twist k z = Circle.exp (θ z) * z ^ m := hm
  obtain ⟨L, hL, hL1⟩ := circleDegree_twist k (z₀ := Circle.exp (-(π / 2))) (by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_pi_div_two]
    norm_num)
  suffices m = k by subst this; exact ⟨θ, hm'⟩
  have hc := Circle.isCoveringMap_exp.const_of_comp
    (g := fun u : I => L u - θ (Circle.exp (-(π / 2) + 2 * π * u)) - m * (-(π / 2) + 2 * π * u))
    (by fun_prop) (fun u v => by
      have h : ∀ u : I, Circle.exp
          (L u - θ (Circle.exp (-(π / 2) + 2 * π * u)) - m * (-(π / 2) + 2 * π * u)) = 1 :=
          fun u => by
        simp only [Circle.exp_sub, hL, hm', ← Circle.exp_add, ← zsmul_eq_mul, Circle.exp_zsmul]
        simp
      rw [h, h]) 1 0
  simp only [Icc.coe_one, Icc.coe_zero, mul_one, mul_zero, add_zero] at hc
  rw [Circle.exp_add, Circle.exp_two_pi, mul_one] at hc
  have : (m : ℝ) * (2 * π) = (k : ℝ) * (2 * π) := by linarith
  exact_mod_cast mul_right_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) this

variable {c : C((Circle × I) × ℝ, SolidTorus)} {W : Set SolidTorus} {w : ℤ}

namespace IsBandSide

/-- A point of the thickened annulus is on the boundary torus exactly over the ends. -/
theorem norm_band_eq_one_iff (h : IsBandSide c W) (z : Circle) (r : I) (t : ℝ) :
    ‖((c ((z, r), t)).2 : ℂ)‖ = 1 ↔ r = 0 ∨ r = 1 := by
  obtain ⟨D, hD, -⟩ := exists_homeomorph_square
  let k : Circle × (I × I) ≃ₜ SolidTorus := (Homeomorph.refl Circle).prodCongr D.symm
  let O : Set (Circle × (I × I)) := {p | 0 < (p.2.2 : ℝ) ∧ (p.2.2 : ℝ) < 1}
  have hco : Continuous fun p : Circle × (I × I) => (p.2.2 : ℝ) := by fun_prop
  have hO : IsOpen O :=
    (isOpen_lt continuous_const hco).inter (isOpen_lt hco continuous_const)
  let o : O ≃ₜ (Circle × I) × Ioo (0 : ℝ) 1 :=
    { toFun := fun p => ((p.1.1, p.1.2.1), ⟨p.1.2.2, p.2⟩)
      invFun := fun q => ⟨(q.1.1, q.1.2, ⟨q.2, q.2.2.1.le, q.2.2.2.le⟩), q.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hΦ : IsOpenEmbedding fun p : O => c ((p.1.1, p.1.2.1), t + ((p.1.2.2 : ℝ) - 1 / 2)) :=
    h.isOpenEmbedding.comp ((((Homeomorph.refl (Circle × I)).prodCongr
      ((Homeomorph.addRight (-(1 / 2) : ℝ)).trans (Homeomorph.addLeft t))).isOpenEmbedding.comp
      (IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal)).comp o.isOpenEmbedding)
  set p : O := ⟨(z, r, ⟨1 / 2, by norm_num⟩), show (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 by norm_num⟩
  have : Nonempty O := ⟨p⟩
  have hp : c ((z, r), t) = c ((p.1.1, p.1.2.1), t + ((p.1.2.2 : ℝ) - 1 / 2)) := by simp [p]
  let e := (hΦ.toOpenPartialHomeomorph _).symm.trans
    ((k.isOpenEmbedding.comp hO.isOpenEmbedding_subtypeVal).toOpenPartialHomeomorph
      (k ∘ Subtype.val))
  have hye : c ((z, r), t) ∈ e.source := by
    simp only [e, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_target,
      IsOpenEmbedding.toOpenPartialHomeomorph_source, preimage_univ, inter_univ]
    exact ⟨p, hp.symm⟩
  have hey : e (c ((z, r), t)) = k (z, r, ⟨1 / 2, by norm_num⟩) := by
    show k (Subtype.val ((hΦ.toOpenPartialHomeomorph _).symm (c ((z, r), t)))) = _
    rw [hp, hΦ.toOpenPartialHomeomorph_left_inv]
  rw [← mem_manifoldBoundary_solidTorus_iff, OpenPartialHomeomorph.mem_manifoldBoundary_iff e hye,
    hey, mem_manifoldBoundary_solidTorus_iff]
  show ‖(D.symm (r, _) : ℂ)‖ = 1 ↔ _
  rw [hD, D.apply_symm_apply]
  refine ⟨fun h => h.resolve_right ?_, Or.inl⟩
  rintro (h | h) <;> have := congrArg Subtype.val h <;> norm_num at this

/-- **The side is a manifold**, bounded by the annulus and its part of the boundary torus. -/
theorem isTopologicalManifoldWithBoundary (h : IsBandSide c W) :
    IsTopologicalManifoldWithBoundary 3 W ∧ ∀ y : W, y ∈ manifoldBoundary 3 W ↔
      (∃ a, (y : SolidTorus) = c (a, 0)) ∨ ‖((y : SolidTorus).2 : ℂ)‖ = 1 := by
  have hV : IsTopologicalManifoldWithBoundary 3 SolidTorus :=
    isTopologicalManifoldWithBoundary_solidTorus
  suffices key : ∀ y : W, (∃ e : OpenPartialHomeomorph W (EuclideanHalfSpace 3), y ∈ e.source) ∧
      (y ∈ manifoldBoundary 3 W ↔
        (∃ a, (y : SolidTorus) = c (a, 0)) ∨ ‖((y : SolidTorus).2 : ℂ)‖ = 1) from
    ⟨⟨inferInstance, inferInstance, fun y => (key y).1⟩, fun y => (key y).2⟩
  intro y
  by_cases hy : (y : SolidTorus) ∈ range fun a => c (a, 0)
  · obtain ⟨⟨z, r⟩, hzr⟩ := hy
    let O : Set (Circle × (I × I)) := {p | (p.2.2 : ℝ) < 1}
    have hO : IsOpen O := isOpen_lt (by fun_prop) continuous_const
    let Φ : O → W := fun p =>
      ⟨c ((p.1.1, p.1.2.1), p.1.2.2), (h.mem_iff _ _).2 p.1.2.2.2.1⟩
    have hφ : IsEmbedding fun p : O => (((p.1.1, p.1.2.1), (p.1.2.2 : ℝ)) : (Circle × I) × ℝ) := by
      refine .of_comp (by fun_prop)
        (g := fun q => ((q.1.1, (q.1.2, projIcc 0 1 zero_le_one q.2)) : Circle × (I × I)))
        (by fun_prop) ?_
      convert IsEmbedding.subtypeVal (p := (· ∈ O)) using 1
      funext p
      simp [projIcc_val]
    have hΦ : IsOpenEmbedding Φ := by
      refine ⟨.of_comp (by fun_prop) continuous_subtype_val (h.isOpenEmbedding.isEmbedding.comp hφ),
        ?_⟩
      convert (h.isOpenEmbedding.isOpenMap _ (isOpen_lt continuous_snd continuous_const :
        IsOpen {q : (Circle × I) × ℝ | q.2 < 1})).preimage
          (continuous_subtype_val : Continuous (Subtype.val : W → SolidTorus)) using 1
      ext x
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨((p.1.1, p.1.2.1), p.1.2.2), p.2, rfl⟩
      · rintro ⟨⟨⟨z', r'⟩, t⟩, ht, hx⟩
        exact ⟨⟨(z', r', ⟨t, (h.mem_iff _ _).1 (hx ▸ x.2), le_of_lt ht⟩), ht⟩, Subtype.ext hx⟩
    set p : O := ⟨(z, r, 0), show ((0 : I) : ℝ) < 1 by norm_num⟩
    have hp : Φ p = y := Subtype.ext hzr
    have : Nonempty O := ⟨p⟩
    obtain ⟨D, hD, -⟩ := exists_homeomorph_square
    let k : Circle × (I × I) ≃ₜ SolidTorus := (Homeomorph.refl Circle).prodCongr D.symm
    let e := (hΦ.toOpenPartialHomeomorph Φ).symm.trans
      ((k.isOpenEmbedding.comp hO.isOpenEmbedding_subtypeVal).toOpenPartialHomeomorph
        (k ∘ Subtype.val))
    have hye : y ∈ e.source := by
      simp only [e, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        IsOpenEmbedding.toOpenPartialHomeomorph_target,
        IsOpenEmbedding.toOpenPartialHomeomorph_source, preimage_univ, inter_univ]
      exact ⟨p, hp⟩
    have hey : e y = k (z, r, 0) := by
      show k (Subtype.val ((hΦ.toOpenPartialHomeomorph Φ).symm y)) = _
      rw [← hp, hΦ.toOpenPartialHomeomorph_left_inv]
    obtain ⟨e', he'⟩ := hV.exists_chart (e y)
    refine ⟨⟨e.trans e', hye, he'⟩, iff_of_true ?_ (Or.inl ⟨(z, r), hzr.symm⟩)⟩
    rw [OpenPartialHomeomorph.mem_manifoldBoundary_iff e hye, hey,
      mem_manifoldBoundary_solidTorus_iff]
    show ‖(D.symm (r, 0) : ℂ)‖ = 1
    rw [hD, D.apply_symm_apply]
    exact Or.inr (Or.inl rfl)
  · set U := W \ range fun a => c (a, 0)
    let j : U → W := inclusion sdiff_subset
    have hj : IsOpenEmbedding j := ⟨IsEmbedding.inclusion _, by
      rw [range_inclusion]; exact h.isOpen_diff.preimage continuous_subtype_val⟩
    have : Nonempty U := ⟨⟨y, y.2, hy⟩⟩
    let e := (hj.toOpenPartialHomeomorph j).symm.trans
      (h.isOpen_diff.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val)
    have hye : y ∈ e.source := by
      simp only [e, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        IsOpenEmbedding.toOpenPartialHomeomorph_target,
        IsOpenEmbedding.toOpenPartialHomeomorph_source, preimage_univ, inter_univ]
      exact ⟨⟨y, y.2, hy⟩, rfl⟩
    have hey : e y = (y : SolidTorus) := by
      show Subtype.val ((hj.toOpenPartialHomeomorph j).symm (j ⟨y, y.2, hy⟩)) = _
      rw [hj.toOpenPartialHomeomorph_left_inv]
    obtain ⟨e', he'⟩ := hV.exists_chart (e y)
    refine ⟨⟨e.trans e', hye, he'⟩, ?_⟩
    rw [OpenPartialHomeomorph.mem_manifoldBoundary_iff e hye, hey,
      mem_manifoldBoundary_solidTorus_iff]
    exact ⟨Or.inr, fun h => h.resolve_left fun ⟨a, ha⟩ => hy ⟨a, ha.symm⟩⟩

end IsBandSide

namespace IsAnnulusSide

/-- The point of the boundary torus over an end of the thickened annulus. -/
def endPoint (h : IsAnnulusSide c W w) (b : Bool) (z : Circle) (t : ℝ) : Torus :=
  ((c ((z, if b then 1 else 0), t)).1, ⟨((c ((z, if b then 1 else 0), t)).2 : ℂ),
    mem_sphere_zero_iff_norm.2 ((h.norm_band_eq_one_iff _ _ _).2 (by cases b <;> simp))⟩)

theorem boundaryMap_endPoint (h : IsAnnulusSide c W w) (b : Bool) (z : Circle) (t : ℝ) :
    SolidTorus.boundaryMap (h.endPoint b z t) = c ((z, if b then 1 else 0), t) :=
  Prod.ext rfl (Subtype.ext rfl)

theorem isOpenEmbedding_endPoint (h : IsAnnulusSide c W w) :
    IsOpenEmbedding fun p : (Bool × Circle) × ℝ => h.endPoint p.1.1 p.1.2 p.2 := by
  have hbd : Continuous SolidTorus.boundaryMap := by unfold SolidTorus.boundaryMap; fun_prop
  refine .of_continuous_injective_isOpenMap ?_ (fun p q hpq => ?_) fun V hV => ?_
  · have hr : Continuous fun p : (Bool × Circle) × ℝ => if p.1.1 then (1 : I) else 0 :=
      (continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : I) else 0)).comp
        (by fun_prop : Continuous fun p : (Bool × Circle) × ℝ => p.1.1)
    unfold endPoint
    fun_prop
  · have h' := congrArg SolidTorus.boundaryMap hpq
    rw [h.boundaryMap_endPoint, h.boundaryMap_endPoint] at h'
    obtain ⟨⟨b, z⟩, t⟩ := p
    obtain ⟨⟨b', z'⟩, t'⟩ := q
    simp only [h.isOpenEmbedding.injective.eq_iff, Prod.mk.injEq] at h'
    obtain ⟨⟨rfl, hb⟩, rfl⟩ := h'
    cases b <;> cases b' <;> simp_all
  · have hU : ∀ b : Bool, IsOpen {q : (Circle × I) × ℝ |
        ((b, q.1.1), q.2) ∈ V ∧ (if b then 0 < (q.1.2 : ℝ) else (q.1.2 : ℝ) < 1)} := fun b => by
      refine (hV.preimage (by fun_prop)).inter ?_
      cases b
      · exact isOpen_lt (by fun_prop) continuous_const
      · exact isOpen_lt continuous_const (by fun_prop)
    convert ((h.isOpenEmbedding.isOpenMap _ (hU false)).union
      (h.isOpenEmbedding.isOpenMap _ (hU true))).preimage hbd using 1
    ext x
    constructor
    · rintro ⟨⟨⟨b, z⟩, t⟩, hp, rfl⟩
      rw [mem_preimage, h.boundaryMap_endPoint]
      cases b
      · exact Or.inl ⟨_, ⟨hp, by norm_num⟩, rfl⟩
      · exact Or.inr ⟨_, ⟨hp, by norm_num⟩, rfl⟩
    · intro hx
      rcases hx with ⟨⟨⟨z, r⟩, t⟩, ⟨hq, hr⟩, hx⟩ | ⟨⟨⟨z, r⟩, t⟩, ⟨hq, hr⟩, hx⟩ <;>
        have hb := (h.norm_band_eq_one_iff z r t).1 (by
          rw [hx]; exact mem_sphere_zero_iff_norm.1 x.2.2)
      · rcases hb with rfl | rfl
        · exact ⟨((false, z), t), hq, Prod.ext (congrArg Prod.fst hx :)
            (Subtype.ext (congrArg (fun p => (p.2 : ℂ)) hx :))⟩
        · exact absurd (show ((1 : I) : ℝ) < 1 from hr) (by simp)
      · rcases hb with rfl | rfl
        · exact absurd (show (0 : ℝ) < ((0 : I) : ℝ) from hr) (by simp)
        · exact ⟨((true, z), t), hq, Prod.ext (congrArg Prod.fst hx :)
            (Subtype.ext (congrArg (fun p => (p.2 : ℂ)) hx :))⟩

/-- The level circle `S¹ × {v}` is determined by a connected part of the levels `± 1`. -/
theorem subsingleton_snd_image {S : Set Torus} (hS : IsPreconnected S)
    (hfin : (Prod.snd '' S).Finite) : (Prod.snd '' S).Subsingleton :=
  Set.not_nontrivial_iff.1 fun hnt =>
    IsPreconnected.infinite_of_nontrivial (hS.image _ continuous_snd.continuousOn) hnt hfin

/-- In coordinates of the boundary torus in which the annulus ends on the levels `± 1`, the
side is one of the two halves. -/
theorem mem_iff_im (h : IsAnnulusSide c W w) (Ψ : Torus ≃ₜ Torus) (μ : Bool → Circle ≃ₜ Circle)
    (hΨ : ∀ b z, Ψ (h.endPoint b z 0) = (μ b z, if b then Circle.exp π else 1)) :
    (∀ x, SolidTorus.boundaryMap x ∈ W ↔ 0 ≤ ((Ψ x).2 : ℂ).im) ∨
      ∀ x, SolidTorus.boundaryMap x ∈ W ↔ ((Ψ x).2 : ℂ).im ≤ 0 := by
  classical
  have hΨ2 : ∀ b z, (Ψ (h.endPoint b z 0)).2 = if b then Circle.exp π else 1 := fun b z =>
    congrArg Prod.snd (hΨ b z)
  have hW : IsClosed W := h.isCompact.isClosed
  have hbd : Continuous SolidTorus.boundaryMap := by unfold SolidTorus.boundaryMap; fun_prop
  have hlevel : ∀ y, ((Ψ y).2 : ℂ).im = 0 → ∃ b z, y = h.endPoint b z 0 := fun y hy => by
    have hre : ((Ψ y).2 : ℂ).re = 1 ∨ ((Ψ y).2 : ℂ).re = -1 := by
      have h2 := Complex.sq_norm ((Ψ y).2 : ℂ)
      rw [Circle.norm_coe, Complex.normSq_apply, hy] at h2
      exact mul_self_eq_one_iff.1 (by linarith)
    have h2 : ∃ b : Bool, (Ψ y).2 = if b then Circle.exp π else 1 := by
      rcases hre with h2 | h2
      · exact ⟨false, Subtype.ext (Complex.ext (by simp [h2]) (by simp [hy]))⟩
      · exact ⟨true, Subtype.ext (Complex.ext (by simp [h2]) (by simp [hy]))⟩
    obtain ⟨b, hb⟩ := h2
    refine ⟨b, (μ b).symm (Ψ y).1, Ψ.injective (Prod.ext ?_ (hb.trans (hΨ2 b _).symm))⟩
    exact ((congrArg Prod.fst (hΨ b _) :).trans ((μ b).apply_symm_apply _)).symm
  have hmemEnd : ∀ b z t, SolidTorus.boundaryMap (h.endPoint b z t) ∈ W ↔ 0 ≤ t := fun b z t => by
    rw [h.boundaryMap_endPoint, h.mem_iff]
  -- a half meets the side if and only if it lies in it
  have hhalf : ∀ s : ℝ, s = 1 ∨ s = -1 →
      {y | 0 < s * ((Ψ y).2 : ℂ).im} ⊆ SolidTorus.boundaryMap ⁻¹' W ∨
      {y | 0 < s * ((Ψ y).2 : ℂ).im} ⊆ (SolidTorus.boundaryMap ⁻¹' W)ᶜ := fun s hs => by
    set H := {y | 0 < s * ((Ψ y).2 : ℂ).im}
    have hH : IsPreconnected H := by
      have hu : IsPreconnected {v : Circle | 0 < s * (v : ℂ).im} := by
        rw [show {v : Circle | 0 < s * (v : ℂ).im} =
          (fun u => Circle.exp (s * u)) '' Ioo 0 π from Set.ext fun v => ⟨fun hv => ?_, ?_⟩]
        · exact isPreconnected_Ioo.image _ (by fun_prop : Continuous _).continuousOn
        · obtain ⟨u, hu, rfl⟩ : ∃ u ∈ Ioc (-π) π, Circle.exp u = v :=
            ⟨Complex.arg v, ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩, Circle.exp_arg v⟩
          have hv' : 0 < s * Real.sin u := by
            simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] using hv
          refine ⟨s * u, ⟨?_, ?_⟩, by
            show Circle.exp (s * (s * u)) = _
            rcases hs with rfl | rfl <;> simp⟩ <;> rcases hs with rfl | rfl
          · by_contra hc
            nlinarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le
              (by linarith : u ≤ 0) (by linarith [hu.1])]
          · by_contra hc
            nlinarith [Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ u) hu.2]
          · rcases lt_or_eq_of_le hu.2 with h1 | h1
            · linarith
            · rw [h1, Real.sin_pi] at hv'
              linarith
          · linarith [hu.1]
        · rintro ⟨u, hu, rfl⟩
          show 0 < s * (Circle.exp (s * u) : ℂ).im
          rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
          rcases hs with rfl | rfl <;>
            simpa [Real.sin_neg] using Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2
      convert (isPreconnected_univ (α := Circle)).prod hu |>.image Ψ.symm
        Ψ.symm.continuous.continuousOn using 1
      ext y
      refine ⟨fun hy => ⟨Ψ y, ⟨trivial, hy⟩, Ψ.symm_apply_apply y⟩, ?_⟩
      rintro ⟨v, ⟨-, hv⟩, rfl⟩
      show 0 < s * ((Ψ (Ψ.symm v)).2 : ℂ).im
      rwa [Ψ.apply_symm_apply]
    have hoff : ∀ y ∈ H, ∀ a, SolidTorus.boundaryMap y ≠ c (a, 0) := fun y hy a hya => by
      have hn : ‖((c (a, 0)).2 : ℂ)‖ = 1 := by rw [← hya]; exact Circle.norm_coe _
      obtain ⟨b, hb⟩ : ∃ b : Bool, a.2 = if b then 1 else 0 := by
        rcases (h.norm_band_eq_one_iff a.1 a.2 0).1 hn with e1 | e1
        exacts [⟨false, e1⟩, ⟨true, e1⟩]
      have hy' : y = h.endPoint b a.1 0 := by
        rw [show a = (a.1, if b then 1 else 0) from Prod.ext rfl hb,
          ← h.boundaryMap_endPoint] at hya
        exact Prod.ext (congrArg Prod.fst hya :) (Subtype.ext (congrArg (fun p => (p.2 : ℂ)) hya :))
      have hpos : 0 < s * ((Ψ y).2 : ℂ).im := hy
      rw [hy', hΨ2] at hpos
      cases b <;> simp at hpos
    by_cases hne : (H ∩ SolidTorus.boundaryMap ⁻¹' W).Nonempty
    · refine Or.inl ?_
      refine Subset.trans (hH.subset_left_of_subset_union
        (h.isOpen_diff.preimage hbd) (hW.isOpen_compl.preimage hbd)
        (disjoint_left.2 fun y hy hy' => hy' hy.1) (fun y hy => ?_) ?_) fun y hy => hy.1
      · by_cases hyW : SolidTorus.boundaryMap y ∈ W
        exacts [Or.inl ⟨hyW, fun ⟨a, ha⟩ => hoff y hy a ha.symm⟩, Or.inr hyW]
      · obtain ⟨y, hy, hyW⟩ := hne
        exact ⟨y, hy, hyW, fun ⟨a, ha⟩ => hoff y hy a ha.symm⟩
    · exact Or.inr fun y hy hy' => hne ⟨y, hy, hy'⟩
  have hne : ∀ t : ℝ, t ≠ 0 → ((Ψ (h.endPoint false 1 t)).2 : ℂ).im ≠ 0 := fun t ht h0 => by
    obtain ⟨b, z, hz⟩ := hlevel _ h0
    exact ht (congrArg Prod.snd
      (h.isOpenEmbedding_endPoint.injective (a₁ := ((false, 1), t)) (a₂ := ((b, z), 0)) hz))
  obtain ⟨s, hs, hpos⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      0 < s * ((Ψ (h.endPoint false 1 1)).2 : ℂ).im := by
    rcases lt_or_gt_of_ne (hne 1 one_ne_zero) with hlt | hgt
    exacts [⟨-1, Or.inr rfl, by linarith⟩, ⟨1, Or.inl rfl, by linarith⟩]
  have hin : {y | 0 < s * ((Ψ y).2 : ℂ).im} ⊆ SolidTorus.boundaryMap ⁻¹' W :=
    (hhalf s hs).resolve_right fun h' => h' hpos ((hmemEnd false 1 1).2 zero_le_one)
  have hout : {y | 0 < -s * ((Ψ y).2 : ℂ).im} ⊆ (SolidTorus.boundaryMap ⁻¹' W)ᶜ := by
    have hn : ¬ SolidTorus.boundaryMap (h.endPoint false 1 (-1)) ∈ W := fun h' => by
      linarith [(hmemEnd false 1 (-1)).1 h']
    have hneg : 0 < -s * ((Ψ (h.endPoint false 1 (-1))).2 : ℂ).im := by
      rcases lt_or_gt_of_ne (mul_ne_zero (show s ≠ 0 by rcases hs with rfl | rfl <;> norm_num)
        (hne (-1) (by norm_num))) with hlt | hgt
      exacts [by linarith, absurd (hin hgt) hn]
    exact (hhalf (-s)
      (hs.symm.imp (by rintro rfl; norm_num) (by rintro rfl; norm_num))).resolve_left
      fun h' => hn (h' hneg)
  have key : ∀ x, SolidTorus.boundaryMap x ∈ W ↔ 0 ≤ s * ((Ψ x).2 : ℂ).im := fun x => by
    refine ⟨fun hx => le_of_not_gt fun hlt => hout (show 0 < -s * _ by linarith) hx, fun hx => ?_⟩
    rcases hx.lt_or_eq with hx | hx
    · exact hin hx
    · obtain ⟨b, z, rfl⟩ := hlevel x ((mul_eq_zero.1 hx.symm).resolve_left
        (by rcases hs with rfl | rfl <;> norm_num))
      exact (hmemEnd b z 0).2 le_rfl
  rcases hs with rfl | rfl
  · exact Or.inl fun x => by simpa using key x
  · exact Or.inr fun x => by simpa using key x

/-- **The two levels**: coordinates of the boundary torus in which the annulus ends on the levels
`± 1` and the side is the upper half. -/
theorem exists_torusLevels (h : IsAnnulusSide c W w) :
    ∃ (Ψ : Torus ≃ₜ Torus) (μ : Bool → Circle ≃ₜ Circle),
      (∀ b z, Ψ (h.endPoint b z 0) = (μ b z, if b then Circle.exp π else 1)) ∧
      ∀ x, SolidTorus.boundaryMap x ∈ W ↔ 0 ≤ ((Ψ x).2 : ℂ).im := by
  classical
  have hend := h.isOpenEmbedding_endPoint
  let δ : Bool → C(Circle, Torus) := fun b => ⟨fun z => h.endPoint b z 0,
    hend.continuous.comp (by fun_prop : Continuous fun z : Circle => ((b, z), (0 : ℝ)))⟩
  have hδi : ∀ b, Injective (δ b) := fun b x y hxy =>
    congrArg (fun p => p.1.2) (hend.injective (a₁ := ((b, x), 0)) (a₂ := ((b, y), 0)) hxy)
  have hδn : ∀ b, ¬ (δ b).Nullhomotopic := fun b hn => by
    -- it would make the core null-homotopic
    obtain ⟨θ, hθ⟩ := h.exists_core
    have h1 := hn.comp_right ContinuousMap.fst
    have hH : (⟨fun z => (c ((z, 0), 0)).1, by fun_prop⟩ : C(Circle, Circle)).Homotopic
        (ContinuousMap.fst.comp (δ b)) := by
      refine ⟨⟨⟨fun x => (c ((x.2, if b then x.1 else 0), 0)).1, ?_⟩, fun z => ?_, fun z => ?_⟩⟩
      · cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop
      · cases b <;> simp
      · cases b <;> rfl
    obtain ⟨y, hy⟩ := h1
    exact h.ne_zero (Circle.eq_zero_of_nullhomotopic_zpow' (f := ⟨fun z => z ^ w, by fun_prop⟩)
      (fun _ => rfl) ⟨y, ((homotopic_zpow_of_eq_exp_mul (fun z => hθ z)).symm.trans
        (hH.trans hy))⟩)
  have hδc : ∀ b, IsNontrivialSimpleClosedCurve (range (δ b)) := fun b =>
    ⟨δ b, ((δ b).continuous.isClosedEmbedding (hδi b)).isEmbedding, rfl, hδn b⟩
  have hdis : Disjoint (range (δ false)) (range (δ true)) := disjoint_left.2 <| by
    rintro _ ⟨z, rfl⟩ ⟨z', hz⟩
    simpa using congrArg (fun p => p.1.1)
      (hend.injective (a₁ := ((true, z'), 0)) (a₂ := ((false, z), 0)) hz)
  -- linear coordinates in which both circles have slope zero
  obtain ⟨p, q, ⟨β, α, hαβ⟩, k, -, hk⟩ := exists_areAmbientIsotopic_torusCurve (hδc false)
  set M := linearGluing q β α p (by linear_combination hαβ)
  set φ := k.trans M
  have hφ : φ '' range (δ false) = range (torusCurve 0 1) := by
    rw [show ⇑φ = M ∘ k from rfl, image_comp, hk, linearGluing_image_range_torusCurve]
  set S : Bool → Set Torus := fun b => φ '' range (δ b)
  have hSc : ∀ b, IsPreconnected (S b) := fun b =>
    (isPreconnected_range (δ b).continuous).image _ φ.continuous.continuousOn
  have hSk : ∀ b, IsCompact (S b) := fun b =>
    (isCompact_range (δ b).continuous).image φ.continuous
  have hSd : Disjoint (S false) (S true) := (disjoint_image_iff φ.injective).2 hdis
  have hslope : ∀ b, (Slope.ofRat ((0 : ℚ) : OnePoint ℚ)).IsRepresentedBy (S b) := by
    have h0 : (Slope.ofRat ((0 : ℚ) : OnePoint ℚ)).IsRepresentedBy (S false) := by
      rw [show S false = range (torusCurve 0 1) from hφ]
      exact ⟨isNontrivialSimpleClosedCurve_range_torusCurve isCoprime_one_right, rfl⟩
    rintro (_ | _)
    · exact h0
    · refine h0.of_disjoint ⟨(φ : C(Torus, Torus)).comp (δ true), φ.isEmbedding.comp
        ((δ true).continuous.isClosedEmbedding (hδi true)).isEmbedding, range_comp φ _,
        fun h0 => hδn true ?_⟩ hSd
      convert h0.comp_right (φ.symm : C(Torus, Torus)) using 1
      exact ContinuousMap.ext fun u => (φ.symm_apply_apply _).symm
  set B : Set Torus := S false ∪ S true
  have hcomp : ∀ b, ∀ x ∈ S b, connectedComponentIn B x = S b := fun b x hx => by
    have hxB : x ∈ B := by cases b <;> [exact Or.inl hx; exact Or.inr hx]
    refine Subset.antisymm ?_ ((hSc b).subset_connectedComponentIn hx
      (by cases b <;> [exact subset_union_left; exact subset_union_right]))
    rcases isPreconnected_iff_subset_of_disjoint_closed.1
      (isPreconnected_connectedComponentIn (F := B) (x := x)) _ _ (hSk false).isClosed
      (hSk true).isClosed (connectedComponentIn_subset B x)
      (by rw [hSd.inter_eq, inter_empty]) with h' | h' <;> cases b
    · exact h'
    · exact absurd hx (disjoint_left.1 hSd (h' (mem_connectedComponentIn hxB)))
    · exact absurd (h' (mem_connectedComponentIn hxB)) (disjoint_left.1 hSd hx)
    · exact h'
  -- the bands about the circles
  let J : Bool × Circle → B := fun x => ⟨φ (δ x.1 x.2), by
    obtain ⟨b, z⟩ := x
    cases b <;> [exact Or.inl (mem_image_of_mem _ (mem_range_self z));
      exact Or.inr (mem_image_of_mem _ (mem_range_self z))]⟩
  have hJc : Continuous J := by
    refine (φ.continuous.comp ?_).subtype_mk _
    exact hend.continuous.comp (by fun_prop : Continuous fun x : Bool × Circle => (x, (0 : ℝ)))
  have hJb : Bijective J := by
    refine ⟨fun x y hxy => congrArg Prod.fst (hend.injective (a₁ := (x, 0)) (a₂ := (y, 0))
      (φ.injective (congrArg Subtype.val hxy))), ?_⟩
    rintro ⟨x, hx⟩
    rcases hx with ⟨_, ⟨z, rfl⟩, rfl⟩ | ⟨_, ⟨z, rfl⟩, rfl⟩
    exacts [⟨(false, z), rfl⟩, ⟨(true, z), rfl⟩]
  let Jh : Bool × Circle ≃ₜ B := hJc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective J hJb)
  let e : B × Ioo (-1 : ℝ) 1 → Torus := fun x =>
    φ (h.endPoint (Jh.symm x.1).1 (Jh.symm x.1).2 x.2)
  have he : IsOpenEmbedding e := φ.isOpenEmbedding.comp (hend.comp
    (Jh.symm.isOpenEmbedding.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal))
  have he0 : ∀ y, e (y, ⟨0, by norm_num⟩) = y := fun y =>
    congrArg Subtype.val (Jh.apply_symm_apply y)
  obtain ⟨n, hn0, -, _, -, -, ψ, -, hψB, -⟩ := exists_torus_straightening
    ((hSk false).union (hSk true)) ⟨_, Or.inl (mem_image_of_mem _ (mem_range_self 1))⟩ he he0
    (r := 0) (fun x hx => by
      rcases hx with hx | hx <;> [rw [hcomp false x hx]; rw [hcomp true x hx]] <;> exact hslope _)
    (β := fun _ => 0) continuous_const (fun _ => by simp) (a := 1 / 4) (by norm_num) (by norm_num)
  have hψB' : ψ '' B = {z : Torus | ∃ k : ℤ, z.2 = Circle.exp (k * (2 * π / n))} := by
    rw [hψB]
    ext ⟨u, v⟩
    constructor
    · rintro ⟨x, y, hxy, k, hk⟩
      exact ⟨k, (congrArg Prod.snd hxy).trans (by rw [sub_zero] at hk; rw [hk])⟩
    · rintro ⟨k, hk : v = _⟩
      exact ⟨Complex.arg u, _, Prod.ext (Circle.exp_arg u).symm hk, k, sub_zero _⟩
  have hlev : ∀ b, ∃ a : Circle, ∀ x ∈ S b, (ψ x).2 = a := fun b => by
    have hfin : (Prod.snd '' (ψ '' S b)).Finite := by
      refine ((finite_Ico (0 : ℤ) n).image fun j : ℤ =>
        Circle.exp (j * (2 * π / n))).subset ?_
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨k, hk⟩ := hψB'.le (mem_image_of_mem ψ
        (show x ∈ B by cases b <;> [exact Or.inl hx; exact Or.inr hx]))
      refine ⟨k % n, ⟨Int.emod_nonneg k (by omega), Int.emod_lt_of_pos k (by omega)⟩, ?_⟩
      show Circle.exp _ = _
      rw [hk, Circle.exp_eq_exp]
      refine ⟨-(k / n), ?_⟩
      rw [Int.emod_def]
      push_cast
      field_simp
      ring
    obtain ⟨x₀, hx₀⟩ : (S b).Nonempty := (range_nonempty _).image φ
    exact ⟨(ψ x₀).2, fun x hx => subsingleton_snd_image
      ((hSc b).image _ ψ.continuous.continuousOn) hfin
      (mem_image_of_mem _ (mem_image_of_mem _ hx)) (mem_image_of_mem _ (mem_image_of_mem _ hx₀))⟩
  choose a ha using hlev
  have hall : ∀ k : ℤ, Circle.exp (k * (2 * π / n)) = a false ∨
      Circle.exp (k * (2 * π / n)) = a true := fun k => by
    obtain ⟨x, hx, hxe⟩ := hψB'.ge (show ((1, Circle.exp (k * (2 * π / n))) : Torus) ∈ _ from
      ⟨k, rfl⟩)
    have h2 : (ψ x).2 = Circle.exp (k * (2 * π / n)) := congrArg Prod.snd hxe
    rcases hx with hx | hx <;> rw [← h2] <;> [exact Or.inl (ha _ x hx); exact Or.inr (ha _ x hx)]
  have hane : a false ≠ a true := by
    intro heq
    -- a single level would make the union connected
    have hconn : IsPreconnected (ψ '' B) := by
      rw [show ψ '' B = (univ : Set Circle) ×ˢ ({a false} : Set Circle) from
        Set.ext fun z => ⟨?_, fun hz => ?_⟩]
      · exact isPreconnected_univ.prod isPreconnected_singleton
      · rintro ⟨x, hx, rfl⟩
        refine ⟨trivial, ?_⟩
        rcases hx with hx | hx
        exacts [ha _ x hx, (ha _ x hx).trans heq.symm]
      · obtain ⟨x, hx⟩ : (S false).Nonempty := (range_nonempty _).image φ
        obtain ⟨k, hk⟩ := hψB'.le (mem_image_of_mem ψ (Or.inl hx : x ∈ B))
        exact hψB'.ge ⟨k, (show z.2 = a false from hz.2).trans ((ha _ x hx).symm.trans hk)⟩
    obtain ⟨x, hx⟩ : (S false).Nonempty := (range_nonempty _).image φ
    obtain ⟨y, hy⟩ : (S true).Nonempty := (range_nonempty _).image φ
    have hB : IsPreconnected B := by
      simpa [image_image] using hconn.image ψ.symm ψ.symm.continuous.continuousOn
    rcases (isPreconnected_iff_subset_of_fully_disjoint_closed
      ((hSk false).union (hSk true)).isClosed).1 hB _ _ (hSk false).isClosed (hSk true).isClosed
      subset_rfl hSd with h' | h'
    · exact disjoint_left.1 hSd (h' (Or.inr hy)) hy
    · exact disjoint_left.1 hSd hx (h' (Or.inl hx))
  have hn2 : n = 2 := by
    have hπ := Real.pi_pos
    have hinj : ∀ i j : ℤ, 0 ≤ i → i < n → 0 ≤ j → j < n →
        Circle.exp (i * (2 * π / n)) = Circle.exp (j * (2 * π / n)) → i = j := by
      intro i j hi hi' hj hj' he
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
      field_simp at hm
      have : i = j + m * n := by exact_mod_cast (by linarith : (i : ℝ) = j + m * n)
      obtain rfl : m = 0 := by nlinarith
      simpa using this
    by_contra hne
    rcases (show n = 1 ∨ 3 ≤ n by omega) with rfl | h3
    · obtain ⟨x, hx⟩ : (S false).Nonempty := (range_nonempty _).image φ
      obtain ⟨y, hy⟩ : (S true).Nonempty := (range_nonempty _).image φ
      obtain ⟨i, hi⟩ := hψB'.le (mem_image_of_mem ψ (Or.inl hx : x ∈ B))
      obtain ⟨j, hj⟩ := hψB'.le (mem_image_of_mem ψ (Or.inr hy : y ∈ B))
      rw [Nat.cast_one, div_one, Circle.exp_int_mul_two_pi] at hi hj
      exact hane (((ha _ x hx).symm.trans hi).trans (hj.symm.trans (ha _ y hy)))
    · rcases hall 0 with h0 | h0 <;> rcases hall 1 with h1 | h1 <;> rcases hall 2 with h2 | h2 <;>
        first
        | exact absurd (hinj 0 1 le_rfl (by omega) (by omega) (by omega) (h0.trans h1.symm))
            (by omega)
        | exact absurd (hinj 0 2 le_rfl (by omega) (by omega) (by omega) (h0.trans h2.symm))
            (by omega)
        | exact absurd (hinj 1 2 (by omega) (by omega) (by omega) (by omega)
            (h1.trans h2.symm)) (by omega)
  subst hn2
  have hexp : ∀ k : ℤ, Circle.exp ((k : ℝ) * (2 * π / (2 : ℕ))) = Circle.exp π ^ k := fun k => by
    rw [← Circle.exp_zsmul, zsmul_eq_mul]
    congr 1
    push_cast
    ring
  have hpisq : Circle.exp π * Circle.exp π = 1 := by
    rw [← Circle.exp_add, show π + π = 2 * π by ring, Circle.exp_two_pi]
  -- the level of the first circle becomes `1`
  let F : Torus ≃ₜ Torus := Homeomorph.mulRight ((1, (a false)⁻¹) : Torus)
  have hF : ∀ x : Torus, F x = (x.1, x.2 * (a false)⁻¹) := fun x => Prod.ext (mul_one x.1) rfl
  let Ψ := (φ.trans ψ).trans F
  have hΨval : ∀ x, Ψ x = F (ψ (φ x)) := fun x => rfl
  have ha2 : a true * (a false)⁻¹ = Circle.exp π := by
    obtain ⟨x, hx⟩ : (S false).Nonempty := (range_nonempty _).image φ
    obtain ⟨y, hy⟩ : (S true).Nonempty := (range_nonempty _).image φ
    obtain ⟨i, hi⟩ := hψB'.le (mem_image_of_mem ψ (Or.inl hx : x ∈ B))
    obtain ⟨j, hj⟩ := hψB'.le (mem_image_of_mem ψ (Or.inr hy : y ∈ B))
    rw [hexp, ha _ x hx] at hi
    rw [hexp, ha _ y hy] at hj
    have hpow : ∀ k : ℤ, Circle.exp π ^ k = 1 ∨ Circle.exp π ^ k = Circle.exp π := fun k => by
      rcases Int.even_or_odd k with ⟨l, rfl⟩ | ⟨l, rfl⟩
      · exact Or.inl (by rw [← two_mul, zpow_mul, zpow_two, hpisq, one_zpow])
      · exact Or.inr (by rw [zpow_add_one, zpow_mul, zpow_two, hpisq, one_zpow, one_mul])
    have hinv : (Circle.exp π)⁻¹ = Circle.exp π := inv_eq_of_mul_eq_one_right hpisq
    rcases hpow i with e1 | e1 <;> rcases hpow j with e2 | e2 <;> rw [e1] at hi <;>
      rw [e2] at hj
    · exact absurd (hi.trans hj.symm) hane
    · rw [hi, hj, inv_one, mul_one]
    · rw [hi, hj, hinv, one_mul]
    · exact absurd (hi.trans hj.symm) hane
  have hΨ2 : ∀ b z, (Ψ (h.endPoint b z 0)).2 = if b then Circle.exp π else 1 := fun b z => by
    rw [hΨval, hF]
    show (ψ (φ (δ b z))).2 * (a false)⁻¹ = _
    rw [ha b _ (mem_image_of_mem _ (mem_range_self z))]
    cases b
    · simp
    · exact ha2
  let μ₀ : Bool → Circle → Circle := fun b z => (Ψ (h.endPoint b z 0)).1
  have hμc : ∀ b, Continuous (μ₀ b) := fun b =>
    continuous_fst.comp (Ψ.continuous.comp (δ b).continuous)
  have hμb : ∀ b, Bijective (μ₀ b) := fun b => by
    refine ⟨fun x y hxy => hδi b (Ψ.injective (Prod.ext hxy ((hΨ2 b x).trans (hΨ2 b y).symm))),
      fun u => ?_⟩
    obtain ⟨x₀, hx₀⟩ : (S b).Nonempty := (range_nonempty _).image φ
    obtain ⟨k, hk⟩ := hψB'.le (mem_image_of_mem ψ
      (show x₀ ∈ B by cases b <;> [exact Or.inl hx₀; exact Or.inr hx₀]))
    obtain ⟨y, hy, hyu⟩ := hψB'.ge (show ((u, a b) : Torus) ∈ _ from
      ⟨k, (ha _ x₀ hx₀).symm.trans hk⟩)
    have hyb : y ∈ S b := by
      have hy2 : (ψ y).2 = a b := congrArg Prod.snd hyu
      rcases hy with hy | hy <;> cases b
      · exact hy
      · exact absurd ((ha _ y hy).symm.trans hy2) hane
      · exact absurd ((ha _ y hy).symm.trans hy2).symm hane
      · exact hy
    obtain ⟨_, ⟨z, rfl⟩, rfl⟩ := hyb
    refine ⟨z, ?_⟩
    show (F (ψ (φ (δ b z)))).1 = u
    rw [hF]
    exact congrArg Prod.fst hyu
  let μ : Bool → Circle ≃ₜ Circle := fun b =>
    (hμc b).homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (hμb b))
  have hΨμ : ∀ b z, Ψ (h.endPoint b z 0) = (μ b z, if b then Circle.exp π else 1) := fun b z =>
    Prod.ext rfl (hΨ2 b z)
  rcases h.mem_iff_im Ψ μ hΨμ with hu | hl
  · exact ⟨Ψ, μ, hΨμ, hu⟩
  let ν : Torus ≃ₜ Torus := (Homeomorph.refl Circle).prodCongr (Homeomorph.inv Circle)
  refine ⟨Ψ.trans ν, μ, fun b z => ?_, fun x => ?_⟩
  · rw [Homeomorph.trans_apply, hΨμ]
    cases b <;> simp [ν, inv_eq_of_mul_eq_one_right hpisq]
  · rw [hl]
    simp [ν]

end IsAnnulusSide

/-- The height of a side of the square above its bottom, from the first corner to the second. -/
def upperHeight (p : I × I) : ℝ := ((p.2 : ℝ) + p.1 * (3 - 2 * p.2)) / 3

/-- The three upper sides of the square. -/
def upperSides : Set (I × I) := {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 1}

theorem upperHeight_mem {p : I × I} : upperHeight p ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨⟨x, hx0, hx1⟩, ⟨y, hy0, hy1⟩⟩ := p
  simp only [upperHeight, mem_Icc]
  constructor <;> nlinarith

theorem injOn_upperHeight : InjOn upperHeight upperSides := by
  intro p hp q hq he
  obtain ⟨⟨x, hx0, hx1⟩, ⟨y, hy0, hy1⟩⟩ := p
  obtain ⟨⟨u, hu0, hu1⟩, ⟨v, hv0, hv1⟩⟩ := q
  simp only [upperSides, mem_ofPred_eq, Subtype.ext_iff, Icc.coe_zero, Icc.coe_one] at hp hq
  simp only [upperHeight] at he
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;>
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> dsimp only <;> linarith

theorem exists_upperHeight_eq {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ p ∈ upperSides, upperHeight p = s := by
  rcases le_or_gt s (1 / 3) with h1 | h1
  · exact ⟨(0, ⟨3 * s, by linarith [hs.1], by linarith⟩), Or.inl rfl, by simp [upperHeight]⟩
  rcases le_or_gt s (2 / 3) with h2 | h2
  · refine ⟨(⟨3 * s - 1, by linarith, by linarith⟩, 1), Or.inr (Or.inr rfl), ?_⟩
    simp only [upperHeight, Icc.coe_one]
    ring
  · refine ⟨(1, ⟨3 - 3 * s, by linarith [hs.2], by linarith⟩), Or.inr (Or.inl rfl), ?_⟩
    simp only [upperHeight, Icc.coe_one]
    ring

/-- Two homeomorphisms of the circle of one degree `δ` are joined by a family of bijections. -/
theorem exists_circle_family {μ : Bool → Circle ≃ₜ Circle} {η : Bool → C(Circle, ℝ)} {δ : ℤ}
    (hδ : δ = 1 ∨ δ = -1) (hμ : ∀ b z, μ b z = Circle.exp (η b z) * z ^ δ) :
    ∃ K : ℝ → Circle → Circle, Continuous (fun p : ℝ × Circle => K p.1 p.2) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, Bijective (K s)) ∧ (∀ z, K 0 z = μ false z) ∧
      (∀ z, K 1 z = μ true z) ∧
      ∀ s z, K s z = Circle.exp ((1 - s) * η false z + s * η true z) * z ^ δ := by
  refine ⟨fun s z => Circle.exp ((1 - s) * η false z + s * η true z) * z ^ δ, by fun_prop, ?_,
    fun z => by simp [hμ], fun z => by simp [hμ], fun _ _ => rfl⟩
  let θ : Bool → ℝ → ℝ := fun b x => η b (Circle.exp x) + δ * x
  have hθe : ∀ b x, Circle.exp (θ b x) = μ b (Circle.exp x) := fun b x => by
    rw [hμ, Circle.exp_add, ← zsmul_eq_mul, Circle.exp_zsmul]
  have hθm : ∀ b, StrictMono fun x => δ * θ b x := fun b => by
    obtain ⟨l, hl, hle, hlm⟩ := exists_monotone_lift_circle (μ b)
    have hc := Circle.isCoveringMap_exp.const_of_comp (g := fun x => θ b x - l x) (by fun_prop)
      (fun x y => by simp only [Circle.exp_sub, hθe, hle, div_self']) (2 * π) 0
    have hjump : l (2 * π) - l 0 = δ * (2 * π) := by
      simp only [θ, Circle.exp_two_pi, Circle.exp_zero, mul_zero, add_zero] at hc
      linarith
    have hg : ∀ x, θ b x = l x + (θ b 0 - l 0) := fun x => by
      have := Circle.isCoveringMap_exp.const_of_comp (g := fun x => θ b x - l x) (by fun_prop)
        (fun x y => by simp only [Circle.exp_sub, hθe, hle, div_self']) x 0
      linarith
    have hπ := Real.pi_pos
    intro x y hxy
    show δ * θ b x < δ * θ b y
    rw [hg x, hg y]
    rcases hlm with ⟨hm, hp⟩ | ⟨hm, hp⟩ <;> have hp0 := hp 0 <;> rw [zero_add] at hp0 <;>
      rcases hδ with rfl | rfl <;> norm_num at hjump ⊢ <;>
        linarith [hm hxy]
  intro s hs
  let v : ℝ → ℝ := fun x => (1 - s) * θ false x + s * θ true x
  have hve : ∀ x, Circle.exp ((1 - s) * η false (Circle.exp x) + s * η true (Circle.exp x)) *
      Circle.exp x ^ δ = Circle.exp (v x) := fun x => by
    rw [← Circle.exp_zsmul, ← Circle.exp_add, zsmul_eq_mul]
    congr 1
    simp only [v, θ]
    ring
  have hvm : StrictMono fun x => δ * v x := fun x y hxy => by
    have h0 := hθm false hxy
    have h1 := hθm true hxy
    simp only [v] at h0 h1 ⊢
    rcases hs.1.lt_or_eq with h | h
    · nlinarith [mul_le_mul_of_nonneg_left h0.le (sub_nonneg.2 hs.2), mul_lt_mul_of_pos_left h1 h]
    · subst h
      linarith
  have hvj : ∀ x (m : ℤ), v (x + m * (2 * π)) = v x + δ * m * (2 * π) := fun x m => by
    simp only [v, θ, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
    ring
  have hδ2 : (δ : ℝ) * δ = 1 := by rcases hδ with rfl | rfl <;> norm_num
  refine ⟨fun z z' he => ?_, fun u => ?_⟩
  · obtain ⟨x, rfl⟩ := Circle.exp_surjective z
    obtain ⟨x', rfl⟩ := Circle.exp_surjective z'
    simp only [hve] at he
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
    have : v x = v (x' + ((δ * m : ℤ) : ℝ) * (2 * π)) := by
      rw [hvj, hm]
      push_cast
      linear_combination -(m * (2 * π)) * hδ2
    obtain rfl := hvm.injective (congrArg (fun r => (δ : ℝ) * r) this)
    rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  · obtain ⟨y, rfl⟩ := Circle.exp_surjective u
    have hvc : Continuous fun x => δ * v x := by simp only [v, θ]; fun_prop
    obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos (δ * y) (δ * v 0)
    rw [zsmul_eq_mul] at hn
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc Real.two_pi_pos.le hvc.continuousOn
      (show δ * y + n * (2 * π) ∈ Icc (δ * v 0) (δ * v (2 * π)) by
        refine ⟨hn.1, hn.2.le.trans (le_of_eq ?_)⟩
        have := hvj 0 1
        push_cast at this
        rw [zero_add, one_mul, mul_one] at this
        rw [this]
        linear_combination -(2 * π) * hδ2)
    refine ⟨Circle.exp x, ?_⟩
    show Circle.exp _ * _ = _
    rw [hve, Circle.exp_eq_exp]
    refine ⟨δ * n, ?_⟩
    have hx' : (δ : ℝ) * v x = δ * y + n * (2 * π) := hx
    push_cast
    linear_combination (δ : ℝ) * hx' - (v x - y) * hδ2

namespace IsAnnulusSide

variable {c : C((Circle × I) × ℝ, SolidTorus)} {W : Set SolidTorus} {w : ℤ}

/-- In coordinates in which the annulus ends on two levels, a family of bijections of the circle
joins the two end maps, and their degree times the winding of a level is that of the core. -/
theorem exists_levelFamily (h : IsAnnulusSide c W w) (Ψ : Torus ≃ₜ Torus)
    (μ : Bool → Circle ≃ₜ Circle)
    (hΨμ : ∀ b z, Ψ (h.endPoint b z 0) = (μ b z, if b then Circle.exp π else 1)) :
    ∃ (θ : C(Torus, ℝ)) (a b δ : ℤ) (K : ℝ → Circle → Circle),
      (∀ p : Torus, (Ψ.symm p).1 = Circle.exp (θ p) * (p.1 ^ a * p.2 ^ b)) ∧
      w = a * δ ∧ (δ = 1 ∨ δ = -1) ∧ Continuous (fun p : ℝ × Circle => K p.1 p.2) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, Bijective (K s)) ∧ (∀ z, K 0 z = μ false z) ∧
      ∀ z, K 1 z = μ true z := by
  classical
  obtain ⟨θ, a, b, hθ⟩ := exists_eq_exp_mul_torusCharacter
    (⟨fun p => (Ψ.symm p).1, by fun_prop⟩ : C(Torus, Circle))
  have hθ' : ∀ p : Torus, (Ψ.symm p).1 = Circle.exp (θ p) * (p.1 ^ a * p.2 ^ b) := hθ
  -- both end maps have one degree
  choose η δ' hη using fun e => exists_eq_exp_mul_zpow (⟨μ e, (μ e).continuous⟩ : C(Circle, Circle))
  have hwind : ∀ e, w = a * δ' e := fun e => by
    obtain ⟨θc, hθc⟩ := h.exists_core
    obtain ⟨κ, hκ⟩ := Circle.exp_surjective (if e then Circle.exp π else (1 : Circle))
    have hend : ∀ z, (c ((z, if e then 1 else 0), 0)).1 = Circle.exp
        (θ (μ e z, if e then Circle.exp π else 1) + a * η e z + b * κ) * z ^ (a * δ' e) :=
      fun z => by
      have h1 : h.endPoint e z 0 = Ψ.symm (μ e z, if e then Circle.exp π else 1) :=
        Ψ.eq_symm_apply.2 (hΨμ e z)
      have h2 : (c ((z, if e then 1 else 0), 0)).1 = (h.endPoint e z 0).1 := rfl
      rw [h2, h1, hθ']
      show _ * ((μ e z) ^ a * (if e then Circle.exp π else 1) ^ b) = _
      rw [show μ e z = _ from hη e z, ← hκ, mul_zpow, ← Circle.exp_zsmul, ← Circle.exp_zsmul,
        ← zpow_mul, mul_comm (δ' e) a, zsmul_eq_mul, zsmul_eq_mul, Circle.exp_add, Circle.exp_add]
      ac_rfl
    have hH : (⟨fun z => (c ((z, 0), 0)).1, by fun_prop⟩ : C(Circle, Circle)).Homotopic
        ⟨fun z => (c ((z, if e then 1 else 0), 0)).1, by fun_prop⟩ := by
      refine ⟨⟨⟨fun x => (c ((x.2, if e then x.1 else 0), 0)).1, ?_⟩, fun z => ?_, fun z => ?_⟩⟩
      · cases e <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop
      · cases e <;> simp
      · cases e <;> simp
    refine Circle.eq_of_homotopic_zpow' (f := ⟨fun z => z ^ w, by fun_prop⟩)
      (g := ⟨fun z => z ^ (a * δ' e), by fun_prop⟩) (fun _ => rfl) (fun _ => rfl)
      ((homotopic_zpow_of_eq_exp_mul (fun z => hθc z)).symm.trans (hH.trans ?_))
    exact homotopic_zpow_of_eq_exp_mul
      (θ := ⟨fun z => θ (μ e z, if e then Circle.exp π else 1) + a * η e z + b * κ, by fun_prop⟩)
      hend
  have hδ1 : δ' false = 1 ∨ δ' false = -1 := by
    refine eq_one_or_of_homotopic_zpow (μ false) ?_
    exact homotopic_zpow_of_eq_exp_mul fun z => hη false z
  have hδeq : δ' true = δ' false := by
    have ha : a ≠ 0 := fun ha => h.ne_zero (by rw [hwind false, ha, zero_mul])
    exact mul_left_cancel₀ ha ((hwind true).symm.trans (hwind false))
  obtain ⟨K, hKc, hKb, hK0, hK1, -⟩ := exists_circle_family (μ := μ) (η := η) hδ1 fun e z => by
    cases e
    · exact hη false z
    · rw [← hδeq]; exact hη true z
  exact ⟨θ, a, b, δ' false, K, hθ', hwind false, hδ1, hKc, hKb, hK0, hK1⟩

/-- **The boundary torus of the side**: a parametrisation that is the annulus over the bottom of
the square, lies in the boundary of the solid torus over the other sides, where the height goes to
the second coordinate of given levels, and has null-homotopic meridian. -/
theorem exists_boundaryParam (h : IsAnnulusSide c W w) (Ψ : Torus ≃ₜ Torus)
    (μ : Bool → Circle ≃ₜ Circle)
    (hΨμ : ∀ b z, Ψ (h.endPoint b z 0) = (μ b z, if b then Circle.exp π else 1))
    (hΨW : ∀ x, SolidTorus.boundaryMap x ∈ W ↔ 0 ≤ ((Ψ x).2 : ℂ).im) :
    ∃ (D : ClosedDisc ≃ₜ I × I) (B : C(Torus, W)),
      (∀ x : ClosedDisc, ‖(x : ℂ)‖ = 1 ↔
        ((D x).1 = 0 ∨ (D x).1 = 1) ∨ ((D x).2 = 0 ∨ (D x).2 = 1)) ∧
      Injective B ∧ range B = manifoldBoundary 3 W ∧
      (∀ ζ z, (D (SolidTorus.boundaryMap (ζ, z)).2).2 = 0 →
        (B (ζ, z) : SolidTorus) = c ((ζ, (D (SolidTorus.boundaryMap (ζ, z)).2).1), 0)) ∧
      (∀ ζ z, D (SolidTorus.boundaryMap (ζ, z)).2 ∈ upperSides →
        ∃ x : Torus, (B (ζ, z) : SolidTorus) = SolidTorus.boundaryMap x ∧
          (Ψ x).2 = Circle.exp (π * upperHeight (D (SolidTorus.boundaryMap (ζ, z)).2))) ∧
      (⟨fun z => B (1, z), by fun_prop⟩ : C(Circle, W)).Nullhomotopic := by
  classical
  obtain ⟨D, hD, -, hD0, hD01⟩ := exists_homeomorph_square
  obtain ⟨θ, a, b, δ, K, hθ', hwδ, -, hKc, hKb, hK0, hK1⟩ := h.exists_levelFamily Ψ μ hΨμ
  -- a parametrisation for each twist
  let P : Circle → I × I := fun z => D (SolidTorus.boundaryMap (1, z)).2
  have hPc : Continuous P := by simp only [P, SolidTorus.boundaryMap]; fun_prop
  have hside : ∀ z, (P z).2 = 0 ∨ P z ∈ upperSides := fun z => by
    rcases (hD (SolidTorus.boundaryMap (1, z)).2).1 (Circle.norm_coe z) with (e | e) | (e | e)
    exacts [Or.inr (Or.inl e), Or.inr (Or.inr (Or.inl e)), Or.inl e, Or.inr (Or.inr (Or.inr e))]
  have hcorner : ∀ z, (P z).2 = 0 → P z ∈ upperSides → ∀ k : ℤ,
      twist k z = 1 ∧ ((P z).1 = 0 ∧ upperHeight (P z) = 0 ∨ (P z).1 = 1 ∧ upperHeight (P z) = 1) :=
    fun z h2 hu k => by
    have h01 : (P z).1 = 0 ∨ (P z).1 = 1 := by
      rcases hu with e | e | e
      exacts [Or.inl e, Or.inr e, absurd (h2.symm.trans e) (by simp)]
    refine ⟨twist_eq_one k (Or.inr (hD01 _ h01)), ?_⟩
    rcases h01 with e | e
    · exact Or.inl ⟨e, by simp [upperHeight, e, h2]⟩
    · exact Or.inr ⟨e, by simp [upperHeight, e, h2]⟩
  let upper : ℤ → Torus → Torus := fun k x =>
    Ψ.symm (K (upperHeight (P x.2)) x.1 * twist k x.2, Circle.exp (π * upperHeight (P x.2)))
  let pt : ℤ → Torus → SolidTorus := fun k x =>
    if (P x.2).2 = 0 then c ((x.1, (P x.2).1), 0) else SolidTorus.boundaryMap (upper k x)
  have hsh : Continuous upperHeight := by unfold upperHeight; fun_prop
  have hupc : ∀ k, Continuous (upper k) := fun k => by
    have := continuous_twist k
    exact Ψ.symm.continuous.comp (((hKc.comp ((hsh.comp (hPc.comp continuous_snd)).prodMk
      continuous_fst)).mul (this.comp continuous_snd)).prodMk (by fun_prop))
  have hagree : ∀ k x, (P x.2).2 = 0 → P x.2 ∈ upperSides →
      SolidTorus.boundaryMap (upper k x) = c ((x.1, (P x.2).1), 0) := fun k x h2 hu => by
    obtain ⟨ht, hc⟩ := hcorner x.2 h2 hu k
    rcases hc with ⟨e, es⟩ | ⟨e, es⟩
    · simp only [upper, ht, es, hK0, mul_one, mul_zero, Circle.exp_zero]
      rw [e]
      refine Eq.trans ?_ (h.boundaryMap_endPoint false x.1 0)
      exact congrArg _ (Ψ.symm_apply_eq.2 (hΨμ false x.1).symm)
    · simp only [upper, ht, es, hK1, mul_one]
      rw [e]
      refine Eq.trans ?_ (h.boundaryMap_endPoint true x.1 0)
      exact congrArg _ (Ψ.symm_apply_eq.2 (hΨμ true x.1).symm)
  have hptU : ∀ k x, P x.2 ∈ upperSides → pt k x = SolidTorus.boundaryMap (upper k x) :=
    fun k x hu => by
      simp only [pt]
      split_ifs with h2
      exacts [(hagree k x h2 hu).symm, rfl]
  have hUc : IsClosed upperSides := by
    simp only [upperSides, ofPred_or]
    exact (isClosed_eq continuous_fst continuous_const).union
      ((isClosed_eq continuous_fst continuous_const).union
        (isClosed_eq continuous_snd continuous_const))
  have hbd : Continuous SolidTorus.boundaryMap := by unfold SolidTorus.boundaryMap; fun_prop
  have hptc : ∀ k, Continuous (pt k) := fun k => by
    have hcov : ({x : Torus | (P x.2).2 = 0} ∪ {x | P x.2 ∈ upperSides}) = univ :=
      eq_univ_of_forall fun x => hside x.2
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_eq (by fun_prop) continuous_const)
      (hUc.preimage (hPc.comp continuous_snd))
    · exact (by fun_prop : Continuous fun x : Torus =>
        c ((x.1, (P x.2).1), (0 : ℝ))).continuousOn.congr
        fun x (hx : (P x.2).2 = 0) => if_pos hx
    · exact (hbd.comp (hupc k)).continuousOn.congr fun x hx => hptU k x hx
  have hupW : ∀ k x, SolidTorus.boundaryMap (upper k x) ∈ W := fun k x => by
    rw [hΨW]
    simp only [upper, Ψ.apply_symm_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    have := (upperHeight_mem (p := P x.2))
    exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le this.1)
      (mul_le_of_le_one_right Real.pi_pos.le this.2)
  have hptW : ∀ k x, pt k x ∈ W := fun k x => by
    simp only [pt]
    split_ifs
    exacts [(h.mem_iff _ _).2 le_rfl, hupW k x]
  let B : ℤ → C(Torus, W) := fun k => ⟨fun x => ⟨pt k x, hptW k x⟩, (hptc k).subtype_mk _⟩
  -- the twist that stops the meridian winding
  obtain ⟨θ₀, k', hθ₀⟩ := h.winding ⟨fun z => B 0 (1, z), by fun_prop⟩
  set k : ℤ := -(δ * k')
  have hak : a * k = -(w * k') := by
    rw [hwδ]
    simp only [k]
    ring
  obtain ⟨τ, hτ⟩ := exists_twist_eq k
  refine ⟨D, B k, hD, fun x y hxy => ?_, Set.ext fun y => ⟨?_, fun hy => ?_⟩,
    fun ζ z hz => if_pos hz, fun ζ z hz => ?_, h.nullhomotopic _ ?_⟩
  · -- injectivity
    have hxy' : pt k x = pt k y := congrArg Subtype.val hxy
    have hz : ∀ z z', P z = P z' → z = z' := fun z z' he =>
      Subtype.ext (congrArg Subtype.val (D.injective he) :)
    have hmix : ∀ x y : Torus, pt k x = pt k y → (P x.2).2 = 0 → P y.2 ∈ upperSides →
        P x.2 ∈ upperSides := fun x y he hx hy => by
      rw [hptU k y hy] at he
      simp only [pt, hx, if_true] at he
      have hn := (h.norm_band_eq_one_iff _ _ _).1
        (show ‖((c ((x.1, (P x.2).1), 0)).2 : ℂ)‖ = 1 by rw [he]; exact Circle.norm_coe _)
      rcases hn with e | e
      exacts [Or.inl e, Or.inr (Or.inl e)]
    by_cases hboth : P x.2 ∈ upperSides ∧ P y.2 ∈ upperSides
    · rw [hptU k x hboth.1, hptU k y hboth.2] at hxy'
      have he := Ψ.symm.injective (show upper k x = upper k y from Prod.ext
        (congrArg Prod.fst hxy' :) (Subtype.ext (congrArg (fun p => (p.2 : ℂ)) hxy' :)))
      obtain ⟨e1, e2⟩ := Prod.mk.inj he
      have hs : upperHeight (P x.2) = upperHeight (P y.2) := by
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e2
        have hx1 := upperHeight_mem (p := P x.2)
        have hy1 := upperHeight_mem (p := P y.2)
        have hm2 : upperHeight (P x.2) = upperHeight (P y.2) + m * 2 := by
          refine mul_left_cancel₀ Real.pi_pos.ne' ?_
          rw [hm]
          ring
        have : (-1 : ℝ) < m ∧ (m : ℝ) < 1 :=
          ⟨by linarith [hx1.1, hy1.2], by linarith [hx1.2, hy1.1]⟩
        obtain rfl : m = 0 := by
          have h1 : -1 < m := by exact_mod_cast this.1
          have h2 : m < 1 := by exact_mod_cast this.2
          omega
        simpa using hm2
      obtain ⟨x₁, x₂⟩ := x
      obtain ⟨y₁, y₂⟩ := y
      obtain rfl := hz _ _ (injOn_upperHeight hboth.1 hboth.2 hs)
      exact Prod.ext ((hKb _ upperHeight_mem).1 (mul_right_cancel e1)) rfl
    · have hx : (P x.2).2 = 0 := (hside x.2).resolve_right fun hu => by
        rcases hside y.2 with e | e
        exacts [hboth ⟨hu, hmix y x hxy'.symm e hu⟩, hboth ⟨hu, e⟩]
      have hy : (P y.2).2 = 0 := (hside y.2).resolve_right fun hu =>
        hboth ⟨hmix x y hxy' hx hu, hu⟩
      simp only [pt, hx, hy, if_true] at hxy'
      obtain ⟨e1, e2⟩ := Prod.mk.inj (congrArg Prod.fst (h.isOpenEmbedding.injective hxy'))
      exact Prod.ext e1 (hz _ _ (Prod.ext e2 (hx.trans hy.symm)))
  · rintro ⟨x, rfl⟩
    rw [h.isTopologicalManifoldWithBoundary.2]
    show (∃ a, pt k x = c (a, 0)) ∨ ‖((pt k x).2 : ℂ)‖ = 1
    simp only [pt]
    split_ifs
    exacts [Or.inl ⟨_, rfl⟩, Or.inr (Circle.norm_coe _)]
  · rcases (h.isTopologicalManifoldWithBoundary.2 y).1 hy with ⟨⟨ζ, r⟩, hy⟩ | hy
    · have hn : ‖(D.symm (r, 0) : ℂ)‖ = 1 := (hD _).2 (by simp)
      set z : Circle := ⟨D.symm (r, 0), mem_sphere_zero_iff_norm.2 hn⟩
      have hP : P z = (r, 0) := D.apply_symm_apply (r, 0)
      refine ⟨(ζ, z), Subtype.ext ?_⟩
      show pt k (ζ, z) = _
      rw [hy]
      simp [pt, hP]
    · set u : Torus := ((y : SolidTorus).1, ⟨(y : SolidTorus).2, mem_sphere_zero_iff_norm.2 hy⟩)
      have hu : SolidTorus.boundaryMap u = y := Prod.ext rfl (Subtype.ext rfl)
      have him := (hΨW u).1 (hu ▸ y.2)
      obtain ⟨v, hv, hve⟩ : ∃ v ∈ Icc (0 : ℝ) π, Circle.exp v = (Ψ u).2 :=
        ⟨Complex.arg ((Ψ u).2 : ℂ), ⟨Complex.arg_nonneg_iff.2 him, Complex.arg_le_pi _⟩,
          Circle.exp_arg _⟩
      obtain ⟨p, hp, hps⟩ := exists_upperHeight_eq (s := v / π)
        ⟨div_nonneg hv.1 Real.pi_pos.le, div_le_one_of_le₀ hv.2 Real.pi_pos.le⟩
      have hn : ‖(D.symm p : ℂ)‖ = 1 := (hD _).2 (by
        rw [D.apply_symm_apply]
        rcases hp with e | e | e
        exacts [Or.inl (Or.inl e), Or.inl (Or.inr e), Or.inr (Or.inr e)])
      set z : Circle := ⟨D.symm p, mem_sphere_zero_iff_norm.2 hn⟩
      have hP : P z = p := D.apply_symm_apply p
      obtain ⟨ζ, hζ⟩ := (hKb (v / π) (hps ▸ upperHeight_mem)).2 ((Ψ u).1 * (twist k z)⁻¹)
      refine ⟨(ζ, z), Subtype.ext ?_⟩
      show pt k (ζ, z) = _
      rw [hptU k (ζ, z) (hP.symm ▸ hp), ← hu]
      refine congrArg _ (Ψ.symm_apply_eq.2 (Prod.ext ?_ ?_))
      · show K (upperHeight (P z)) ζ * twist k z = _
        rw [hP, hps, hζ, inv_mul_cancel_right]
      · show Circle.exp (π * upperHeight (P z)) = _
        rw [hP, hps, mul_div_cancel₀ _ Real.pi_pos.ne', hve]
  · refine ⟨upper k (ζ, z), hptU k (ζ, z) hz, ?_⟩
    simp only [upper, Ψ.apply_symm_apply]
    rfl
  · -- the change of the angle along the meridian
    let Q : ℤ → Circle → Torus := fun j z =>
      (K (upperHeight (P z)) 1 * twist j z, Circle.exp (π * upperHeight (P z)))
    let Δ : Circle → ℝ := fun z => if (P z).2 = 0 then 0 else θ (Q k z) - θ (Q 0 z)
    have hQc : ∀ j, Continuous (Q j) := fun j => by
      have := continuous_twist j
      exact ((hKc.comp ((hsh.comp hPc).prodMk continuous_const)).mul this).prodMk (by fun_prop)
    have htw0 : ∀ z, twist 0 z = 1 := fun z => by
      simp only [twist]
      split_ifs <;> simp
    have hΔU : ∀ z, P z ∈ upperSides → Δ z = θ (Q k z) - θ (Q 0 z) := fun z hu => by
      simp only [Δ]
      split_ifs with h2
      · simp only [Q, (hcorner z h2 hu k).1, htw0, sub_self]
      · rfl
    have hΔc : Continuous Δ := by
      have hcov : {z | (P z).2 = 0} ∪ {z | P z ∈ upperSides} = univ :=
        eq_univ_of_forall fun z => hside z
      rw [← continuousOn_univ, ← hcov]
      refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_eq (by fun_prop) continuous_const)
        (hUc.preimage hPc)
      · exact continuousOn_const.congr fun z (hz : (P z).2 = 0) => if_pos hz
      · exact ((θ.continuous.comp (hQc k)).sub (θ.continuous.comp (hQc 0))).continuousOn.congr
          fun z hz => hΔU z hz
    have hchange : ∀ z, (pt k (1, z)).1 = (pt 0 (1, z)).1 * (Circle.exp (Δ z) * twist k z ^ a) := by
      intro z
      by_cases h2 : (P z).2 = 0
      · have ht : twist k z = 1 := by
          by_cases hu : P z ∈ upperSides
          · exact (hcorner z h2 hu k).1
          · refine twist_eq_one k (Or.inl ?_)
            by_contra hpos
            rcases (hD (SolidTorus.boundaryMap (1, z)).2).1 (Circle.norm_coe z) with
              (e | e) | (e | e)
            · exact hu (Or.inl e)
            · exact hu (Or.inr (Or.inl e))
            · exact hpos (hD0 (SolidTorus.boundaryMap (1, z)).2 e).le
            · exact hu (Or.inr (Or.inr e))
        simp [pt, Δ, h2, ht]
      · have hu : P z ∈ upperSides := (hside z).resolve_left h2
        rw [hptU k (1, z) hu, hptU 0 (1, z) hu, hΔU z hu]
        show (Ψ.symm (Q k z)).1 = (Ψ.symm (Q 0 z)).1 * _
        rw [hθ', hθ', Circle.exp_sub]
        show _ * ((K (upperHeight (P z)) 1 * twist k z) ^ a * _) =
          _ * ((K (upperHeight (P z)) 1 * twist 0 z) ^ a * _) * _
        rw [htw0, mul_one, mul_zpow, div_eq_mul_inv]
        generalize Circle.exp (θ (Q k z)) = A
        generalize Circle.exp (θ (Q 0 z)) = A'
        rw [show A' * (K (upperHeight (P z)) 1 ^ a * Circle.exp (π * upperHeight (P z)) ^ b) *
          (A * A'⁻¹ * twist k z ^ a) = A * (A' * A'⁻¹) * (K (upperHeight (P z)) 1 ^ a *
            twist k z ^ a * Circle.exp (π * upperHeight (P z)) ^ b) by ac_rfl,
          mul_inv_cancel, mul_one]
    refine ⟨⟨fun z => θ₀ z + Δ z + a * τ z, by fun_prop⟩, fun z => ?_⟩
    show (pt k (1, z)).1 = Circle.exp (θ₀ z + Δ z + a * τ z)
    rw [hchange, show (pt 0 (1, z)).1 = _ from hθ₀ z, hτ, mul_zpow, ← Circle.exp_zsmul,
      zsmul_eq_mul,
      ← zpow_mul, mul_comm k a, hak, zpow_neg, Circle.exp_add, Circle.exp_add]
    generalize Circle.exp (θ₀ z) = A
    generalize Circle.exp (Δ z) = A'
    generalize Circle.exp ((a : ℝ) * τ z) = A''
    rw [show A * z ^ (w * k') * (A' * (A'' * (z ^ (w * k'))⁻¹)) =
      A * A' * A'' * (z ^ (w * k') * (z ^ (w * k'))⁻¹) by ac_rfl, mul_inv_cancel, mul_one]

end IsAnnulusSide

end Manifold3.SeifertIsotopy

end
