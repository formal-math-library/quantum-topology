import Canon.Lemmas.Manifold3.Proofs.BoundaryUniqueness
import Canon.Lemmas.Manifold3.Proofs.SmoothSeifert.SmoothStructure
import Canon.Lemmas.Manifold3.SeifertFibred.RegimeAtlas

/-!
# Seifert fibrations by homeomorphisms and by diffeomorphisms

`Manifold3.SeifertFibration` asks that each fibre has a neighbourhood homeomorphic to a fibred solid
torus. On a smooth three-manifold one may ask for diffeomorphisms instead: a Seifert fibration is
smooth for some smooth structure, and smooth structures on a three-manifold are diffeomorphic.

## Main results

* `Manifold3.SeifertFibration.exists_homeomorph_hasSmoothTorus`: a homeomorphism carries a Seifert
  fibration to a smooth one.
* `Manifold3.SeifertFibration.nonempty_iff_smooth`: a smooth three-manifold has a Seifert fibration
  exactly when it has a smooth one, with the source's definition written out.
-/

open Set Function Filter Topology Manifold Metric
open scoped Manifold ContDiff

namespace Manifold3

/-- Smooth fibred solid tori are carried over between homeomorphic smooth three-manifolds. -/
private theorem exists_homeomorph_hasSmoothTorus {M N : Type*} [TopologicalSpace M] [T2Space M]
    [SigmaCompactSpace M] [cM : ChartedSpace (EuclideanHalfSpace 3) M] [mM : IsManifold (𝓡∂ 3) ∞ M]
    [TopologicalSpace N] [T2Space N] [cN : ChartedSpace (EuclideanHalfSpace 3) N]
    [mN : IsManifold (𝓡∂ 3) ∞ N] (e : M ≃ₜ N) {F : Setoid M}
    (h : ∀ x, HasSmoothTorus (𝓡∂ 3) F x) :
    ∃ k : N ≃ₜ M, ∀ x, HasSmoothTorus (𝓡∂ 3) (F.comap k) x := by
  obtain ⟨Φ⟩ := nonempty_diffeomorph_of_homeomorph e
  exact ⟨Φ.symm.toHomeomorph, fun x => (h _).comap_symm Φ⟩

variable {M : Type*} [TopologicalSpace M] [cM : ChartedSpace (EuclideanHalfSpace 3) M]
  [mM : IsManifold (𝓡∂ 3) ∞ M]

/-- A Seifert fibration of a smooth three-manifold, possibly with boundary and not compact, is
carried by a homeomorphism to a smooth one: every fibre has a neighbourhood diffeomorphic to a
fibred solid torus. -/
theorem SeifertFibration.exists_homeomorph_hasSmoothTorus (S : SeifertFibration M) :
    ∃ k : M ≃ₜ M, ∀ x, HasSmoothTorus (𝓡∂ 3) (S.fibres.comap k) x := by
  have := S.isOrientableManifold.t2Space
  have := S.isOrientableManifold.secondCountableTopology
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) (𝓡∂ 3)
  obtain ⟨c, m, h⟩ := S.exists_isManifold
  exact Manifold3.exists_homeomorph_hasSmoothTorus (cM := c) (mM := m) (cN := cM) (mN := mM)
    (Homeomorph.refl M) h

/-- **`Manifold3.SeifertFibration`: homeomorphisms or diffeomorphisms.** A smooth three-manifold
`M`, possibly with boundary and not compact, has a Seifert fibration exactly when it is orientable
and has a partition into fibres each of which has a neighbourhood, a union of fibres, that is
diffeomorphic to the solid torus `D² × S¹` with the fibres of a fibred solid torus. -/
theorem SeifertFibration.nonempty_iff_smooth [T2Space M] [SecondCountableTopology M] :
    Nonempty (SeifertFibration M) ↔ Manifold.IsOrientableB (𝓡∂ 3) M ∧
      ∃ F : Setoid M, ∀ c ∈ F.classes, ∃ (N : Set M) (p q : ℤ) (f : ℂ × Circle → M)
        (g : M → ℂ × Circle), N ∈ 𝓝ˢ c ∧ (∀ d ∈ F.classes, (d ∩ N).Nonempty → d ⊆ N) ∧
          IsCoprime p q ∧ q ≠ 0 ∧
          BijOn f (closedBall 0 1 ×ˢ univ) N ∧ LeftInvOn g f (closedBall 0 1 ×ˢ univ) ∧
          ContMDiffOn (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓡∂ 3) ∞ f (closedBall 0 1 ×ˢ univ) ∧
          ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℂ).prod (𝓡 1)) ∞ g N ∧
          ∀ a b : closedBall (0 : ℂ) 1 × Circle,
            F.r (f (a.1, a.2)) (f (b.1, b.2)) ↔ (fibredSolidTorus p q).r a b := by
  have : IsManifold (𝓡∂ 3) 1 M := .of_le (n := ∞) (by simp)
  constructor
  · rintro ⟨S⟩
    obtain ⟨k, hk⟩ := S.exists_homeomorph_hasSmoothTorus
    refine ⟨S.isOrientableManifold.isOrientable, S.fibres.comap k, ?_⟩
    rintro _ ⟨x, rfl⟩
    obtain ⟨p, q, f, g, hpq, hq, hf, hg, hgf, hn, hr⟩ := hk x
    have hm : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ θ : Circle, (θ : ℂ) * z ∈ closedBall (0 : ℂ) 1 :=
      fun z hz θ => by simpa [Circle.norm_coe] using hz
    refine ⟨f '' closedBall 0 1 ×ˢ univ, p, q, f, g, ?_, saturated_iff.2 ?_, hpq, hq,
      hgf.injOn.bijOn_image, hgf, hf, hg, fun a b => (hr _ a.1.2 _ _).trans
        (exists_congr fun θ => ?_)⟩
    · rwa [show {y | (S.fibres.comap k).r y x} = {y | (S.fibres.comap k).r x y} from
        Set.ext fun y => ⟨(S.fibres.comap k).symm, (S.fibres.comap k).symm⟩]
    · rintro _ ⟨a, ha, rfl⟩ b hab
      obtain ⟨θ, rfl⟩ := (hr _ ha.1 _ _).1 hab
      exact mem_image_of_mem f ⟨hm _ ha.1 _, mem_univ _⟩
    · rw [hgf.injOn.eq_iff ⟨b.1.2, mem_univ _⟩ ⟨hm _ a.1.2 _, mem_univ _⟩, Prod.ext_iff]
  · rintro ⟨ho, F, hF⟩
    refine ⟨.ofLocalModels (.of_isOrientable ho) F fun x => ?_⟩
    obtain ⟨N, p, q, f, g, hN, hs, hpq, hq, hfb, hgf, hf, hg, hr⟩ := hF _ (F.mem_classes x)
    have hgm : ∀ y ∈ N, (g y).1 ∈ closedBall (0 : ℂ) 1 ∧ f (g y) = y := fun y hy => by
      obtain ⟨a, ha, rfl⟩ := hfb.surjOn hy
      rw [hgf ha]
      exact ⟨ha.1, rfl⟩
    let e : N ≃ₜ closedBall (0 : ℂ) 1 × Circle :=
      { toFun := fun y => (⟨(g y).1, (hgm y y.2).1⟩, (g y).2)
        invFun := fun a => ⟨f (a.1, a.2), hfb.mapsTo ⟨a.1.2, mem_univ _⟩⟩
        left_inv := fun y => Subtype.ext (hgm y y.2).2
        right_inv := fun a => by
          ext <;> simp [hgf (show ((a.1 : ℂ), a.2) ∈ closedBall (0 : ℂ) 1 ×ˢ univ from
            ⟨a.1.2, mem_univ _⟩)]
        continuous_toFun := by
          have h : Continuous fun y : N => g y := hg.continuousOn.domRestrict
          exact (h.fst.subtype_mk _).prodMk h.snd
        continuous_invFun := (hf.continuousOn.comp_continuous (by fun_prop)
          fun a => ⟨a.1.2, mem_univ _⟩).subtype_mk _ }
    refine ⟨N, p, q, e, hN, saturated_iff.1 hs, hpq, hq, fun a b => ?_⟩
    rw [← hr]
    exact iff_of_eq (congrArg₂ F.r (hgm a a.2).2.symm (hgm b b.2).2.symm)

end Manifold3
