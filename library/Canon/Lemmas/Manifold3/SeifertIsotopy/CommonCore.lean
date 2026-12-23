/-
Curves on the tori of two solid tori with a common core.
-/
import Canon.Lemmas.FundamentalGroup.CircleIndex
import Canon.Lemmas.Manifold3.SeifertFibred.TubeModel
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Homotopy.Contractible

/-!
# Two solid tori with a common core

A small copy of one of two open solid tori with one core lies in the other, and conversely. So a
curve on the torus of the first is homotopic off the core to a curve on the torus of the second,
and a map of the tori, read off a small torus of the second, brings that curve back up to
homotopy.

## Main definitions

* `Manifold3.SeifertIsotopy.puncturedTorus`: the solid torus without its core.
* `Manifold3.SeifertIsotopy.torusMap`: the torus at radius one in it.
* `Manifold3.SeifertIsotopy.offCore`: the restriction of a tube to the complement of its core.

## Main results

* `Manifold3.SeifertIsotopy.exists_homotopic_on_torus`

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

open Set Function Topology Metric
open scoped unitInterval

namespace Manifold3.SeifertIsotopy

/-- The open solid torus without its core. -/
def puncturedTorus : Set (ℂ × Circle) := {a | a.1 ≠ 0}

/-- The solid torus without its core is path connected. -/
theorem isPathConnected_puncturedTorus : IsPathConnected puncturedTorus := by
  rw [show puncturedTorus = ({0}ᶜ : Set ℂ) ×ˢ (univ : Set Circle) by ext; simp [puncturedTorus]]
  exact (isPathConnected_compl_singleton_of_one_lt_rank (by simp) 0).prod isPathConnected_univ

/-- The torus at radius one. -/
def torusMap : C(Circle × Circle, puncturedTorus) :=
  ⟨fun x => ⟨((x.1 : ℂ), x.2), Circle.coe_ne_zero x.1⟩, by fun_prop⟩

/-- The projection to the torus. -/
def toTorus : C(puncturedTorus, Circle × Circle) :=
  (Circle.unitVectorMap (fun a : puncturedTorus => a.1.1) (by fun_prop) fun a => a.2).prodMk
    ⟨fun a => a.1.2, by fun_prop⟩

/-- The projection keeps the torus. -/
theorem toTorus_comp_torusMap : toTorus.comp torusMap = ContinuousMap.id (Circle × Circle) := by
  ext1 x
  refine Prod.ext ?_ rfl
  obtain ⟨_, h⟩ := Circle.eq_unitVector (u := x.1) (v := (x.1 : ℂ)) one_pos
    (by rw [Complex.ofReal_one, one_mul])
  exact h.symm

/-- Radial changes of the punctured solid torus are homotopic to the identity. -/
theorem homotopic_id_of_radial {g : C(puncturedTorus, puncturedTorus)} {c : C(puncturedTorus, ℝ)}
    (hc : ∀ a, 0 < c a) (hg : ∀ a, (g a : ℂ × Circle) = ((c a : ℂ) * a.1.1, a.1.2)) :
    g.Homotopic (ContinuousMap.id puncturedTorus) := by
  have hpos : ∀ (t : I) a, 0 < (1 - (t : ℝ)) * c a + t := fun t a => by
    rcases t.2.1.eq_or_lt with h | h
    · simpa [← h] using hc a
    · nlinarith [hc a, t.2.2]
  refine ⟨{ toFun := fun x => ⟨((((1 - (x.1 : ℝ)) * c x.2 + x.1 : ℝ) : ℂ) * x.2.1.1, x.2.1.2),
              mul_ne_zero (Complex.ofReal_ne_zero.2 (hpos x.1 x.2).ne') x.2.2⟩
            continuous_toFun := by fun_prop
            map_zero_left := fun a => Subtype.ext ?_
            map_one_left := fun a => Subtype.ext ?_ }⟩
  · rw [hg a]
    simp
  · simp

/-- The torus is a deformation retract. -/
theorem torusMap_comp_toTorus_homotopic :
    (torusMap.comp toTorus).Homotopic (ContinuousMap.id puncturedTorus) := by
  refine homotopic_id_of_radial
    (c := ⟨fun a => ‖a.1.1‖⁻¹, (continuous_norm.comp (by fun_prop)).inv₀ fun a =>
      norm_ne_zero_iff.2 a.2⟩) (fun a => inv_pos.2 (norm_pos_iff.2 a.2)) fun a => ?_
  refine Prod.ext ?_ rfl
  show (Circle.unitVector a.1.1 a.2 : ℂ) = ((‖a.1.1‖⁻¹ : ℝ) : ℂ) * a.1.1
  exact (Circle.coe_unitVector _ _).trans (by rw [Complex.ofReal_inv, div_eq_inv_mul])

/-- Shrinking into the disc of radius `s`. -/
def shrinkTorus {s : ℝ} (hs : 0 < s) : C(puncturedTorus, puncturedTorus) :=
  ⟨fun a => ⟨(discMap 0 s a.1.1, a.1.2), fun h => a.2 ((isOpenEmbedding_discMap 0 hs).injective
      (h.trans (discMap_zero 0 s).symm))⟩,
    (((isOpenEmbedding_discMap 0 hs).continuous.comp (by fun_prop)).prodMk (by fun_prop)).subtype_mk
      _⟩

/-- Shrinking is homotopic to the identity. -/
theorem shrinkTorus_homotopic {s : ℝ} (hs : 0 < s) :
    (shrinkTorus hs).Homotopic (ContinuousMap.id puncturedTorus) :=
  homotopic_id_of_radial
    (c := ⟨fun a => s * (√(1 + ‖a.1.1‖ ^ 2))⁻¹, continuous_const.mul
      ((Real.continuous_sqrt.comp (by fun_prop)).inv₀ fun a =>
        (Real.sqrt_pos.2 (by positivity)).ne')⟩)
    (fun a => mul_pos hs (inv_pos.2 (Real.sqrt_pos.2 (by positivity))))
    fun a => Prod.ext (by simp [shrinkTorus, discMap]) rfl

variable {X : Type*} [TopologicalSpace X] {e e' : ℂ × Circle → X} {K : Set X}

/-- A tube off its core. -/
def offCore (he : IsOpenEmbedding e) (hK : K = e '' {a | a.1 = 0}) :
    C(puncturedTorus, ↥Kᶜ) :=
  ⟨fun a => ⟨e a.1, fun h => by
    obtain ⟨b, hb, hab⟩ := hK.subset h
    exact a.2 (he.injective hab ▸ hb)⟩,
    (he.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- A small copy of one tube lies in a neighbourhood of its core. -/
theorem exists_mapsTo_of_core (he : IsOpenEmbedding e) {N : Set X} (hN : IsOpen N)
    (hK : e '' {a | a.1 = 0} ⊆ N) :
    ∃ s : ℝ, 0 < s ∧ ∀ z v, ‖z‖ < s → e (z, v) ∈ N := by
  obtain ⟨u, w, hu, -, h0u, huw, hsub⟩ := generalized_tube_lemma (isCompact_singleton (x := (0 : ℂ)))
    (isCompact_univ (X := Circle)) (hN.preimage he.continuous)
    (fun a ha => hK ⟨a, ha.1, rfl⟩)
  obtain ⟨s, hs, hball⟩ := Metric.isOpen_iff.1 hu 0 (h0u rfl)
  exact ⟨s, hs, fun z v hz => hsub ⟨hball (mem_ball_zero_iff.2 hz), huw (mem_univ v)⟩⟩

/-- **Curves on the tori of two tubes with one core.** Off the core a curve on the torus of `e` is
homotopic to one on the torus of `e'`, which is brought back by the projection of a small torus
of `e'` to the torus of `e`. -/
theorem exists_homotopic_on_torus (he : IsOpenEmbedding e) (he' : IsOpenEmbedding e')
    (hK : K = e '' {a | a.1 = 0}) (hK' : K = e' '' {a | a.1 = 0})
    (c : C(Circle, Circle × Circle)) :
    ∃ (c' : C(Circle, Circle × Circle)) (F : C(Circle × Circle, Circle × Circle)),
      ((offCore he hK).comp (torusMap.comp c)).Homotopic
        ((offCore he' hK').comp (torusMap.comp c')) ∧
      c.Homotopic (F.comp c') ∧ ∃ s : ℝ, 0 < s ∧ ∀ y : Circle × Circle,
        ∃ a : puncturedTorus, e a.1 = e' ((s : ℂ) * y.1, y.2) ∧ F y = toTorus a := by
  obtain ⟨s', hs', hback⟩ := exists_mapsTo_of_core he' he.isOpen_range
    (by rw [← hK', hK]; exact image_subset_range _ _)
  obtain ⟨s, hs, hfwd⟩ := exists_mapsTo_of_core he (N := e' '' (ball (0 : ℂ) s' ×ˢ univ))
    (he'.isOpenMap _ (isOpen_ball.prod isOpen_univ))
    (by
      rw [← hK, hK']
      exact image_mono fun a ha => ⟨by simp [show a.1 = 0 from ha, hs'], trivial⟩)
  -- the change of coordinates on the small copy
  have hsmall : ∀ a : puncturedTorus, ∃ b : puncturedTorus, ‖b.1.1‖ < s' ∧
      e' b.1 = e ((shrinkTorus hs) a).1 := fun a => by
    obtain ⟨b, ⟨hb, -⟩, hbe⟩ := hfwd _ _ (mem_ball_zero_iff.1 (discMap_mem_ball 0 hs a.1.1))
    refine ⟨⟨b, fun h0 => ?_⟩, mem_ball_zero_iff.1 hb, hbe⟩
    exact (offCore he hK (shrinkTorus hs a)).2 (hK'.symm.subset ⟨b, h0, hbe⟩)
  choose g hgn hge using hsmall
  have hgc : Continuous g := continuous_induced_rng.2 (he'.isEmbedding.continuous_iff.2
    ((he.continuous.comp (continuous_subtype_val.comp (shrinkTorus hs).continuous)).congr
      fun a => (hge a).symm))
  let G : C(puncturedTorus, puncturedTorus) := ⟨g, hgc⟩
  -- going back
  have hh : ∀ x : I × puncturedTorus, ∃ d : puncturedTorus, e d.1 =
      e' (((((1 - (x.1 : ℝ)) + x.1 * (s' * (√(1 + ‖(g x.2).1.1‖ ^ 2))⁻¹) : ℝ)) : ℂ) *
        (g x.2).1.1, (g x.2).1.2) := fun x => by
    set b := g x.2
    set k := (1 - (x.1 : ℝ)) + x.1 * (s' * (√(1 + ‖b.1.1‖ ^ 2))⁻¹)
    have hk : 0 < k := by
      have : 0 < s' * (√(1 + ‖b.1.1‖ ^ 2))⁻¹ := by positivity
      rcases x.1.2.1.eq_or_lt with h | h
      · simp [k, ← h]
      · simp only [k]; nlinarith [x.1.2.2]
    have hn : ‖(k : ℂ) * b.1.1‖ < s' := by
      have h1 := mem_ball_zero_iff.1 (discMap_mem_ball 0 hs' b.1.1)
      rw [discMap, zero_add, norm_mul, Complex.norm_real, Real.norm_of_nonneg
        (mul_nonneg hs'.le (inv_nonneg.2 (Real.sqrt_nonneg _)))] at h1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk.le]
      have h2 := hgn x.2
      rcases x.1.2.1.eq_or_lt with h | h
      · simpa [k, ← h] using h2
      · have e1 := mul_lt_mul_of_pos_left h1 h
        have e2 := mul_le_mul_of_nonneg_left h2.le (sub_nonneg.2 x.1.2.2)
        simp only [k]
        linarith
    obtain ⟨d, hd⟩ := hback _ b.1.2 hn
    refine ⟨⟨d, fun h0 => ?_⟩, hd⟩
    obtain ⟨b', hb', hbe⟩ := hK'.subset (hK.symm.subset ⟨d, h0, hd⟩)
    have h0' : (k : ℂ) * b.1.1 = 0 := (congrArg Prod.fst (he'.injective hbe)).symm.trans hb'
    exact b.2 ((mul_eq_zero.1 h0').resolve_left (Complex.ofReal_ne_zero.2 hk.ne'))
  choose h hhe using hh
  have hhc : Continuous h := by
    refine continuous_induced_rng.2 (he.isEmbedding.continuous_iff.2 ?_)
    refine Continuous.congr (he'.continuous.comp ?_) fun x => (hhe x).symm
    have hr : Continuous fun x : I × puncturedTorus => (√(1 + ‖(g x.2).1.1‖ ^ 2))⁻¹ :=
      (Real.continuous_sqrt.comp (by fun_prop)).inv₀ fun x => (Real.sqrt_pos.2 (by positivity)).ne'
    fun_prop
  have hF : ∀ b : puncturedTorus, ∃ d : puncturedTorus, e d.1 = e' ((shrinkTorus hs') b).1 :=
    fun b => by
    obtain ⟨d, hd⟩ := hback _ b.1.2 (mem_ball_zero_iff.1 (discMap_mem_ball 0 hs' b.1.1))
    exact ⟨⟨d, fun h0 =>
      (offCore he' hK' (shrinkTorus hs' b)).2 (hK.symm.subset ⟨d, h0, hd⟩)⟩, hd⟩
  choose F hFe using hF
  have hFc : Continuous F := continuous_induced_rng.2 (he.isEmbedding.continuous_iff.2
    ((he'.continuous.comp (continuous_subtype_val.comp (shrinkTorus hs').continuous)).congr
      fun b => (hFe b).symm))
  have hFG : (ContinuousMap.comp ⟨F, hFc⟩ G).Homotopic (shrinkTorus hs) := by
    refine ContinuousMap.Homotopic.symm ⟨{ toContinuousMap := ⟨h, hhc⟩
                                           map_zero_left := fun a => ?_
                                           map_one_left := fun a => ?_ }⟩
    · refine Subtype.ext (he.injective ((hhe _).trans ?_))
      rw [← hge a]
      simp
    · refine Subtype.ext (he.injective ((hhe _).trans (Eq.trans ?_ (hFe (g a)).symm)))
      simp [shrinkTorus, discMap]
  have hFG' : (ContinuousMap.comp ⟨F, hFc⟩ G).Homotopic (ContinuousMap.id _) :=
    hFG.trans (shrinkTorus_homotopic hs)
  refine ⟨toTorus.comp (G.comp (torusMap.comp c)),
    toTorus.comp ((ContinuousMap.mk F hFc).comp torusMap), ?_, ?_, s' * (√2)⁻¹, by positivity,
    fun y => ⟨F (torusMap y), (hFe _).trans (congrArg e' (Prod.ext ?_ rfl)), rfl⟩⟩
  · have h1 : ((offCore he hK).comp (shrinkTorus hs)).comp (torusMap.comp c) =
        ((offCore he' hK').comp G).comp (torusMap.comp c) :=
      ContinuousMap.ext fun z => Subtype.ext (hge _).symm
    refine (((ContinuousMap.Homotopic.refl (offCore he hK)).comp
      (shrinkTorus_homotopic hs).symm).comp
      (ContinuousMap.Homotopic.refl (torusMap.comp c))).trans ?_
    rw [h1]
    exact (ContinuousMap.Homotopic.refl (offCore he' hK')).comp
      (torusMap_comp_toTorus_homotopic.symm.comp (ContinuousMap.Homotopic.refl (G.comp
        (torusMap.comp c))))
  · have h1 : c.Homotopic (toTorus.comp ((ContinuousMap.comp ⟨F, hFc⟩ G).comp
        (torusMap.comp c))) := by
      have h3 := (ContinuousMap.Homotopic.refl toTorus).comp
        (hFG'.symm.comp (ContinuousMap.Homotopic.refl (torusMap.comp c)))
      rwa [ContinuousMap.id_comp, ← ContinuousMap.comp_assoc toTorus torusMap c,
        toTorus_comp_torusMap, ContinuousMap.id_comp] at h3
    refine h1.trans ?_
    have h2 := torusMap_comp_toTorus_homotopic.symm.comp
      (ContinuousMap.Homotopic.refl (G.comp (torusMap.comp c)))
    rw [ContinuousMap.id_comp] at h2
    exact (ContinuousMap.Homotopic.refl toTorus).comp
      ((ContinuousMap.Homotopic.refl (ContinuousMap.mk F hFc)).comp h2)
  · norm_num [shrinkTorus, discMap, torusMap, Circle.norm_coe]

end Manifold3.SeifertIsotopy

end
