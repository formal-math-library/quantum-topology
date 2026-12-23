/-
Maps of the circle into the torus: the action of their projections on first homology, and a small
round curve.
-/
import Canon.Lemmas.SingularHomology.CirclePower
import Canon.Lemmas.Topology.TorusLoop
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Analysis.Convex.Contractible

/-!
# Circles in the torus

* `TorusCircle.coeff_eq`: the two integers in a combination of the meridian and the longitude on
  first homology are read off through the two projections.
* `TorusCircle.map_eq_zero_of_nullhomotopic`: a null-homotopic circle is zero on first homology.
* `TorusCircle.smallCircle`: an embedded null-homotopic circle in the torus.
-/

noncomputable section

open CategoryTheory AlgebraicTopology Topology

namespace TorusCircle

/-- The functor `H₁(-; ℤ)`. -/
abbrev homologyOne :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)

/-- A null-homotopic map of the circle is zero on first homology. -/
theorem map_eq_zero_of_nullhomotopic {X : Type} [TopologicalSpace X] {γ : C(Circle, X)}
    (h : γ.Nullhomotopic) : homologyOne.map (TopCat.ofHom γ) = 0 := by
  obtain ⟨x, hx⟩ := h
  let k : C(Circle, Circle) := ⟨fun u => u ^ (0 : ℤ), continuous_zpow 0⟩
  have hk : homologyOne.map (TopCat.ofHom k) = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    exact (Hurewicz.circle_zpow_map (LinearEquiv.refl ℤ ℤ) 0 a).trans (zero_smul ℤ a)
  have e : homologyOne.map (TopCat.ofHom γ) = homologyOne.map (TopCat.ofHom (ContinuousMap.const Circle x)) :=
    TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (C := ModuleCat.{0} ℤ) (f := TopCat.ofHom γ)
      (g := TopCat.ofHom (ContinuousMap.const Circle x)) hx.some _ 1
  have e' : TopCat.ofHom (ContinuousMap.const Circle x) =
      TopCat.ofHom k ≫ TopCat.ofHom (ContinuousMap.const Circle x) := by
    ext z
    simp
  rw [e, e', Functor.map_comp, hk, Limits.zero_comp]

/-- If a loop is `p` times the meridian plus `q` times the longitude on first homology, and one of
its coordinates is a power map, then the exponent is the corresponding coefficient. -/
theorem coeff_eq {γ μ ν : C(Circle, Circle × Circle)} {pr : C(Circle × Circle, Circle)}
    {a m n p q : ℤ} (hγ : ∀ z, pr (γ z) = z ^ a) (hμ : ∀ z, pr (μ z) = z ^ m)
    (hν : ∀ z, pr (ν z) = z ^ n)
    (e : homologyOne.map (TopCat.ofHom γ) =
      p • homologyOne.map (TopCat.ofHom μ) + q • homologyOne.map (TopCat.ofHom ν)) :
    a = p * m + q * n := by
  have key : ∀ {δ : C(Circle, Circle × Circle)} {k : ℤ}, (∀ z, pr (δ z) = z ^ k) →
      ∀ x, (homologyOne.map (TopCat.ofHom pr)).hom ((homologyOne.map (TopCat.ofHom δ)).hom x) = k • x := by
    intro δ k hδ x
    have h : TopCat.ofHom δ ≫ TopCat.ofHom pr =
        TopCat.ofHom (⟨fun u => u ^ k, continuous_zpow k⟩ : C(Circle, Circle)) := by
      ext z
      simp [hδ]
    rw [← Hurewicz.circle_zpow_map (LinearEquiv.refl ℤ ℤ) k x, ← h, Functor.map_comp]
    rfl
  let g := Hurewicz.circleHomologyOneEquiv (A₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ)
  have h0 := congrArg (fun f => g ((homologyOne.map (TopCat.ofHom pr)).hom (f.hom (g.symm 1)))) e
  have h1 : g ((homologyOne.map (TopCat.ofHom pr)).hom
      ((p • homologyOne.map (TopCat.ofHom μ) + q • homologyOne.map (TopCat.ofHom ν)).hom (g.symm 1))) =
      p * m + q * n := by
    have hs : ∀ x, (p • homologyOne.map (TopCat.ofHom μ) +
        q • homologyOne.map (TopCat.ofHom ν)).hom x =
        p • (homologyOne.map (TopCat.ofHom μ)).hom x +
          q • (homologyOne.map (TopCat.ofHom ν)).hom x := fun x => by
      rfl
    rw [hs, map_add, map_zsmul, map_zsmul, key hμ, key hν, map_add, map_zsmul, map_zsmul,
      map_zsmul, map_zsmul, LinearEquiv.apply_symm_apply]
    simp
  rw [h1, key hγ, map_zsmul, LinearEquiv.apply_symm_apply] at h0
  simpa using h0

/-- A small round circle on the torus, inside the square of angles `[-1, 1]²`. -/
def smallCircle : C(Circle, Circle × Circle) :=
  ⟨fun z => (Circle.exp (z : ℂ).re, Circle.exp (z : ℂ).im), by fun_prop⟩

/-- The small circle is embedded. -/
theorem isEmbedding_smallCircle : IsEmbedding smallCircle := by
  refine (smallCircle.continuous.isClosedEmbedding fun z w h => ?_).isEmbedding
  have hz : |(z : ℂ).re| ≤ 1 ∧ |(z : ℂ).im| ≤ 1 :=
    ⟨(Complex.abs_re_le_norm _).trans z.norm_coe.le, (Complex.abs_im_le_norm _).trans z.norm_coe.le⟩
  have hw : |(w : ℂ).re| ≤ 1 ∧ |(w : ℂ).im| ≤ 1 :=
    ⟨(Complex.abs_re_le_norm _).trans w.norm_coe.le, (Complex.abs_im_le_norm _).trans w.norm_coe.le⟩
  have key : ∀ {a b : ℝ}, |a| ≤ 1 → |b| ≤ 1 → Circle.exp a = Circle.exp b → a = b := by
    intro a b ha hb hab
    rw [abs_le] at ha hb
    have hπ := Real.two_le_pi
    have h' : (Circle.exp a : ℂ).arg = (Circle.exp b : ℂ).arg := by rw [hab]
    rwa [Circle.arg_exp (by linarith) (by linarith),
      Circle.arg_exp (by linarith) (by linarith)] at h'
  exact Circle.ext (Complex.ext (key hz.1 hw.1 (congrArg Prod.fst h))
    (key hz.2 hw.2 (congrArg Prod.snd h)))

/-- The small circle is null-homotopic: it factors through the plane. -/
theorem smallCircle_nullhomotopic : smallCircle.Nullhomotopic :=
  ((id_nullhomotopic ℂ).comp_left
    (⟨fun z => (z : ℂ), by fun_prop⟩ : C(Circle, ℂ))).comp_right
      (⟨fun v : ℂ => (Circle.exp v.re, Circle.exp v.im), by fun_prop⟩ : C(ℂ, Circle × Circle))

end TorusCircle
