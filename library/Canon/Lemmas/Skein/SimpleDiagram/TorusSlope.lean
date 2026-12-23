/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.TorusMappingClass
import Canon.Lemmas.Surface.TorusSeparation
import Canon.Lemmas.Torus.CircleCurve
import Canon.Skein.Surface.SimpleDiagram

/-!
# Simple diagrams on the torus with different slopes

A map on a space is null-homotopic on the bands of a framed link if and only if it is on those of
an isotopic link.  So vertical bands over curves of different slopes on the torus are not isotopic.

## Main definitions

* `SurfaceFramedLink.slope`: the vertical band over the curve of slope `(p, q)`.

## Main results

* `FramedLink.nullhomotopic_ribbon_iff`: a map that is null-homotopic on the bands of a framed link
  is so on those of isotopic links.
* `SurfaceFramedLink.mk_eq_of_isotopy`: isotopic curves have the same class.
* `SurfaceFramedLink.isSimpleDiagram_slope`: a curve of slope `(p, q)` is a simple diagram.
* `SurfaceFramedLink.mk_slope_eq_iff`: two such curves have the same class if and only if they have
  the same slope.
-/

noncomputable section

open Set Topology unitInterval

/-- **A map on the bands of a framed link** is null-homotopic if and only if it is on the bands of
an isotopic link. -/
theorem FramedLink.nullhomotopic_ribbon_iff {M Y : Type*} [TopologicalSpace M] [TopologicalSpace Y]
    (f : C(M, Y)) {L L' : FramedLink M}
    (h : (Quot.mk _ L : FramedLinkClass M) = Quot.mk _ L') :
    (f.restrict L.ribbon).Nullhomotopic ↔ (f.restrict L'.ribbon).Nullhomotopic := by
  refine iff_of_eq (congrArg (Quot.lift (fun L : FramedLink M =>
    (f.restrict L.ribbon).Nullhomotopic) ?_) h)
  rintro L L' ⟨φ, ⟨H⟩, hφ⟩
  obtain ⟨e, he⟩ : ∃ e : M ≃ₜ M, ⇑e = φ := by
    obtain ⟨e, he⟩ := H.prop 1
    exact ⟨e, he.trans (funext fun x => H.apply_one x)⟩
  let r : L.ribbon ≃ₜ L'.ribbon := (e.image L.ribbon).trans (.setCongr (by rw [he, hφ]))
  have hh : (f.restrict L.ribbon).Homotopic ((f.restrict L'.ribbon).comp r) :=
    ⟨⟨⟨fun p => f (H (p.1, p.2)), by fun_prop⟩, fun x => congrArg f (H.apply_zero _),
      fun x => congrArg f ((H.apply_one _).trans (congrFun he x).symm)⟩⟩
  refine propext ⟨fun ⟨y, hy⟩ => ?_, fun h => ?_⟩
  · have h : ((f.restrict L'.ribbon).comp (r : C(L.ribbon, L'.ribbon))).Nullhomotopic :=
      ⟨y, hh.symm.trans hy⟩
    have := h.comp_left (r.symm : C(L'.ribbon, L.ribbon))
    rwa [ContinuousMap.comp_assoc, Homeomorph.toContinuousMap_comp_symm,
      ContinuousMap.comp_id] at this
  · obtain ⟨y, hy⟩ := h.comp_left (r : C(L.ribbon, L'.ribbon))
    exact ⟨y, hh.trans hy⟩

namespace SurfaceFramedLink

/-- **Isotopic curves on a surface** give the same class. -/
theorem mk_eq_of_isotopy {F : Type*} [TopologicalSpace F] {φ : C(F, F)}
    (H : (ContinuousMap.id F).HomotopicWith φ fun f => ∃ e : F ≃ₜ F, ⇑e = ⇑f)
    {L L' : FramedLink (F × Ioo (-1 : ℝ) 1)} (h : Prod.map φ id '' L.ribbon = L'.ribbon) :
    (Quot.mk _ L : FramedLinkClass (F × Ioo (-1 : ℝ) 1)) = Quot.mk _ L' := by
  obtain ⟨H⟩ := H
  refine Quot.sound ⟨φ.prodMap (.id _), ⟨⟨⟨⟨fun x => (H (x.1, x.2.1), x.2.2), by fun_prop⟩,
    fun x => Prod.ext (H.apply_zero _) rfl, fun x => Prod.ext (H.apply_one _) rfl⟩,
      fun t => ?_⟩⟩, h⟩
  obtain ⟨e, he⟩ := H.prop t
  exact ⟨e.prodCongr (.refl _), funext fun x => Prod.ext (congrFun he x.1) rfl⟩

variable {p q : ℤ} (h : IsCoprime p q)

include h in
/-- Coordinates on the torus along the curve of slope `(p, q)` and across it. -/
theorem slope_coordinates {z w : Circle} {s t : I}
    (h₁ : z ^ p * Circle.exp ((s - 1 / 2) / (p ^ 2 + q ^ 2)) ^ (-q) =
      w ^ p * Circle.exp ((t - 1 / 2) / (p ^ 2 + q ^ 2)) ^ (-q))
    (h₂ : z ^ q * Circle.exp ((s - 1 / 2) / (p ^ 2 + q ^ 2)) ^ p =
      w ^ q * Circle.exp ((t - 1 / 2) / (p ^ 2 + q ^ 2)) ^ p) : z = w ∧ s = t := by
  have hn : (p ^ 2 + q ^ 2 : ℝ) ≠ 0 := fun h₀ => by
    have h₀ : p ^ 2 + q ^ 2 = 0 := by exact_mod_cast h₀
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by constructor <;> nlinarith
    exact not_isCoprime_zero_zero h
  obtain rfl : s = t := by
    have key : ∀ z u : Circle, (z ^ p * u ^ (-q)) ^ (-q) * (z ^ q * u ^ p) ^ p =
        u ^ (p ^ 2 + q ^ 2) := fun z u => by
      simp only [mul_zpow, ← zpow_mul, mul_mul_mul_comm, ← zpow_add]
      rw [show p * -q + q * p = 0 by ring, zpow_zero, one_mul]
      congr 1
      ring
    have h₃ := (key z _).symm.trans ((congrArg₂ (fun a b => a ^ (-q) * b ^ p) h₁ h₂).trans
      (key w _))
    rw [← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul] at h₃
    push_cast at h₃
    rw [mul_div_cancel₀ _ hn, mul_div_cancel₀ _ hn] at h₃
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h₃
    have hπ := Real.pi_gt_three
    obtain rfl : m = 0 := by
      have h₄ : (m : ℝ) < 1 := by nlinarith [s.2.1, s.2.2, t.2.1, t.2.2]
      have h₅ : (-1 : ℝ) < m := by nlinarith [s.2.1, s.2.2, t.2.1, t.2.2]
      norm_cast at h₄ h₅
      omega
    exact Subtype.ext (by simpa using hm)
  exact ⟨Torus.slopeMap_injective h (Prod.ext (mul_right_cancel h₁) (mul_right_cancel h₂)), rfl⟩

/-- The vertical band over the curve of slope `(p, q)` on the torus. -/
def slope : FramedLink ((Circle × Circle) × Ioo (-1 : ℝ) 1) where
  ι := Unit
  toFun _ :=
    { toFun := fun x =>
        let u : Circle := Circle.exp ((x.2.2 - 1 / 2) / (p ^ 2 + q ^ 2))
        ((x.1 ^ p * u ^ (-q), x.1 ^ q * u ^ p), ⟨(x.2.1 : ℝ) / 2, by
          constructor <;> linarith [x.2.1.2.1, x.2.1.2.2]⟩)
      continuous_toFun := by fun_prop }
  injective := by
    rintro ⟨⟨⟩, z, r, s⟩ ⟨⟨⟩, w, r', t⟩ e
    simp only [ContinuousMap.coe_mk, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := slope_coordinates h e.1.1 e.1.2
    obtain rfl : r = r' := Subtype.ext (by linarith [Subtype.ext_iff.1 e.2])
    rfl

theorem slope_apply (k : (slope h).ι) (z : Circle) (s : I) :
    ((slope h).toFun k (z, s, ⟨1 / 2, by norm_num, by norm_num⟩)).1 = (z ^ p, z ^ q) := by
  simp [slope]

theorem ribbon_slope_subset {r s : ℤ} (h' : IsCoprime r s)
    (hr : range (fun z : Circle => (z ^ p, z ^ q)) ⊆ range fun z : Circle => (z ^ r, z ^ s)) :
    (slope h).ribbon ⊆ (slope h').ribbon := by
  rintro _ ⟨k, z, t, rfl⟩
  obtain ⟨w, hw⟩ := hr ⟨z, rfl⟩
  exact ⟨⟨⟩, w, t,
    Prod.ext ((slope_apply h' _ w _).trans (hw.trans (slope_apply h k z _).symm)) rfl⟩

theorem core_slope (k : (slope h).ι) : core (slope h) k = Torus.slopeLoop p q :=
  funext fun z => slope_apply h k z _

/-- **A curve of slope `(p, q)` on the torus** is a simple diagram. -/
theorem isSimpleDiagram_slope : IsSimpleDiagram (slope h) := by
  refine ⟨fun k z s => (slope_apply h k z _).trans (slope_apply h k z _).symm, ?_, fun k hk => ?_⟩
  · rintro ⟨k, z⟩ ⟨l, w⟩ e
    have e : (z ^ p, z ^ q) = (w ^ p, w ^ q) :=
      (slope_apply h k z _).symm.trans (e.trans (slope_apply h l w _))
    exact Prod.ext rfl (Torus.slopeMap_injective h e)
  · rw [core_slope, Surface.boundsDisk_range_torus_iff_loopClass_eq_zero
      (Torus.isEmbedding_slopeMap h), Torus.loopClass_slopeLoop] at hk
    obtain rfl : p = 0 := congrFun hk 0
    obtain rfl : q = 0 := congrFun hk 1
    exact not_isCoprime_zero_zero h

/-- **Curves of coprime slopes on the torus** are the same simple diagram if and only if the slopes
are equal. -/
theorem mk_slope_eq_iff {r s : ℤ} (h' : IsCoprime r s) :
    (Quot.mk _ (slope h) : FramedLinkClass ((Circle × Circle) × Ioo (-1 : ℝ) 1)) =
      Quot.mk _ (slope h') ↔ p * s = q * r := by
  refine ⟨fun e => ?_, fun e => Quot.sound ⟨.id _, .refl _ ⟨.refl _, rfl⟩, ?_⟩⟩
  swap
  · obtain ⟨a, b, hab⟩ := id h
    have hr : (a * r + b * s) * p = r := by linear_combination r * hab + b * e
    have hs : (a * r + b * s) * q = s := by linear_combination s * hab - a * e
    have h₀ : a * r + b * s ≠ 0 := fun h₀ => by
      rw [h₀, zero_mul] at hr hs
      subst hr hs
      exact not_isCoprime_zero_zero h'
    have := Torus.range_slopeMap_mul h₀ p q
    rw [hr, hs] at this
    exact (image_id _).trans
      ((ribbon_slope_subset h h' this.ge).antisymm (ribbon_slope_subset h' h this.le))
  by_contra hne
  let f : C((Circle × Circle) × Ioo (-1 : ℝ) 1, Circle) :=
    ⟨fun x => x.1.1 ^ q * x.1.2 ^ (-p), by fun_prop⟩
  have hf : ∀ {r s : ℤ} (h : IsCoprime r s) k z t,
      f ((slope h).ribbonMap (k, z, t)) = z ^ (q * r - p * s) := fun h k z t => by
    show ((slope h).toFun k _).1.1 ^ q * ((slope h).toFun k _).1.2 ^ (-p) = _
    rw [slope_apply, ← zpow_mul, ← zpow_mul, ← zpow_add]
    ring_nf
  have h₁ : (f.restrict (slope h).ribbon).Nullhomotopic := by
    have h₀ : f.restrict (slope h).ribbon = .const _ 1 := by
      refine ContinuousMap.ext ?_
      rintro ⟨_, k, z, t, rfl⟩
      refine (hf h k z t).trans ?_
      rw [mul_comm, sub_self, zpow_zero]
      rfl
    exact h₀ ▸ ⟨1, .refl _⟩
  let c : C(Circle, (slope h').ribbon) :=
    ⟨fun z => ⟨(slope h').ribbonMap (⟨⟩, z, 0), ⟨⟩, z, 0, rfl⟩,
      .subtype_mk (((slope h').toFun ⟨⟩).continuous.comp
        (continuous_id.prodMk (continuous_const (y := (FramedLink.band 0, _))))) _⟩
  have h₂ := ((FramedLink.nullhomotopic_ribbon_iff f e).1 h₁).comp_left c
  have h₃ : (f.restrict (slope h').ribbon).comp c = ⟨fun z => z ^ (q * r - p * s), by fun_prop⟩ :=
    ContinuousMap.ext fun z => hf h' _ z 0
  rw [h₃, ← Circle.degree_eq_zero_iff_nullhomotopic, Circle.degree_zpow] at h₂
  exact hne (by linarith)

end SurfaceFramedLink

end
