/-
Ambient isotopies preserve orientations in singular homology.
-/
import Canon.Lemmas.SpineCalculus.RelativeHomotopy
import Canon.Lemmas.SingularHomology.LocalMap
import Canon.TopManifold.ROrientation

/-!
# Ambient isotopies and local orientations

Let `Φ` be an ambient isotopy of a compact Hausdorff space `W` and `μ` an orientation. At a point
`x` the classes `(Φ_s)⁻¹_* μ (Φ_s x)` are locally constant in `s`: near one parameter they are the
images of one fundamental class along homotopic maps of pairs. So they all equal `μ x`.

## Main results

* `SpineCalculus.rOrientation_map_of_isotopy`: the end of an ambient isotopy preserves `μ`.
-/

open CategoryTheory Set AlgebraicTopology unitInterval
open scoped Topology

universe u v

namespace SpineCalculus

variable {R : Type v} [CommRing R] {W : Type u} [TopologicalSpace W] {n : ℕ}

/-- A map equal to the identity, read as a map of pairs at one point, keeps the local class. -/
theorem map_localClass_of_eq_id (μ : TopManifold.ROrientation R n W) {g : C(W, W)} {x y : W}
    (hy : y = x) (hg : g = ContinuousMap.id W) (h : MapsTo g ({y}ᶜ : Set W) {x}ᶜ) :
    (relativeHomology.map R g (subset_univ _) (subset_univ _) (mapsTo_univ _ _) h n).hom
      (μ.toFun y).val = (μ.toFun x).val := by
  subst hy hg
  rw [relativeHomology.map_id]
  rfl

variable [T2Space W] [CompactSpace W]

/-- The inverses of a continuous family of homeomorphisms of a compact Hausdorff space, indexed
by a compact Hausdorff space, form a continuous family. -/
theorem continuous_family_symm {T : Type*} [TopologicalSpace T] [CompactSpace T] [T2Space T]
    {F : T → W ≃ₜ W} (hF : Continuous fun p : T × W => F p.1 p.2) :
    Continuous fun p : T × W => (F p.1).symm p.2 := by
  let e : T × W ≃ T × W :=
    { toFun := fun p => (p.1, F p.1 p.2)
      invFun := fun p => (p.1, (F p.1).symm p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  exact continuous_snd.comp
    (Continuous.homeoOfEquivCompactToT2 (f := e) (continuous_fst.prodMk hF)).symm.continuous

/-- **The end of an ambient isotopy preserves every orientation.** -/
theorem rOrientation_map_of_isotopy (μ : TopManifold.ROrientation R n W) (Φ : C(W × I, W))
    (hΦ : ∀ s, IsHomeomorph fun w => Φ (w, s)) (h₀ : ∀ w, Φ (w, 0) = w) (h : W ≃ₜ W)
    (h₁ : ∀ w, h w = Φ (w, 1)) (x : W) :
    (homologyAlong.map R h h.continuous h.injective x n).hom (μ.toFun x).val =
      (μ.toFun (h x)).val := by
  let F : I → W ≃ₜ W := fun s => (hΦ s).homeomorph
  have hF : ∀ s w, F s w = Φ (w, s) := fun s w => rfl
  have hFc : Continuous fun p : I × W => F p.1 p.2 :=
    Φ.continuous.comp (continuous_snd.prodMk continuous_fst)
  let G : C(I × W, W) := ⟨fun p => (F p.1).symm p.2, continuous_family_symm hFc⟩
  let g : I → C(W, W) := fun s => (F s).symm
  let y : I → W := fun s => F s x
  have hg : ∀ s, MapsTo (g s) ({y s}ᶜ : Set W) {x}ᶜ := fun s w hw h0 =>
    hw ((F s).eq_symm_apply.1 (h0 : (F s).symm w = x).symm).symm
  let ν : I → homologyAlong R ({x} : Set W) n := fun s =>
    (relativeHomology.map R (g s) (subset_univ _) (subset_univ _) (mapsTo_univ _ _) (hg s) n).hom
      (μ.toFun (y s)).val
  have hν : IsLocallyConstant ν := by
    refine (IsLocallyConstant.iff_eventually_eq ν).2 fun s₀ => ?_
    obtain ⟨U, hU, hyU, z, -, hz⟩ := μ.locally_consistent (y s₀)
    have hy : Continuous y := hFc.comp (continuous_id.prodMk continuous_const)
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 (hy.continuousAt.preimage_mem_nhds
      (hU.mem_nhds hyU))
    filter_upwards [Metric.ball_mem_nhds s₀ hε] with s hs
    have hgU : ∀ r ∈ Metric.ball s₀ ε, MapsTo (g r) (Uᶜ : Set W) {x}ᶜ := fun r hr w hw h0 =>
      hw (by
        have hw' : y r = w := (F r).eq_symm_apply.1 (h0 : (F r).symm w = x).symm
        exact hw' ▸ hεU hr)
    have hval : ∀ r (hr : r ∈ Metric.ball s₀ ε), ν r =
        (relativeHomology.map R (g r) (subset_univ _) (subset_univ _) (mapsTo_univ _ _)
          (hgU r hr) n).hom z := by
      intro r hr
      show (relativeHomology.map R (g r) _ _ _ (hg r) n).hom (μ.toFun (y r)).val = _
      rw [← hz (y r) (hεU hr)]
      have h2 := (relativeHomology.map_comp R (ContinuousMap.id W) (g r) (subset_univ Uᶜ)
        (subset_univ ({y r}ᶜ : Set W)) (subset_univ ({x}ᶜ : Set W)) (mapsTo_univ _ _)
        (fun _ hw => compl_subset_compl.2 (singleton_subset_iff.2 (show y r ∈ U from hεU hr)) hw)
        (mapsTo_univ _ _)
        (hg r) n).symm.trans (relativeHomology.map_congr R (g := g r) (ContinuousMap.comp_id _)
          (subset_univ _) (subset_univ _) _ _ (mapsTo_univ _ _) (hgU r hr) n)
      exact congrArg (fun f => f.hom z) h2
    rw [hval s hs, hval s₀ (Metric.mem_ball_self hε)]
    let γ : C(I, I) := ⟨fun t => ⟨(1 - (t : ℝ)) * s + (t : ℝ) * s₀,
      convex_Icc (0 : ℝ) 1 s.2 s₀.2 (sub_nonneg.2 t.2.2) t.2.1 (by ring)⟩, by fun_prop⟩
    have hγ : ∀ t, γ t ∈ Metric.ball s₀ ε := fun t => by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hs ⊢
      calc |(1 - (t : ℝ)) * s + t * s₀ - s₀| = (1 - t) * |(s : ℝ) - s₀| := by
            rw [← abs_of_nonneg (sub_nonneg.2 t.2.2), ← abs_mul,
              abs_of_nonneg (sub_nonneg.2 t.2.2)]
            congr 1
            ring
        _ ≤ |(s : ℝ) - s₀| := mul_le_of_le_one_left (abs_nonneg _) (by linarith [t.2.1])
        _ < ε := hs
    have hG : Continuous fun p : W × I => G (γ p.2, p.1) :=
      G.continuous.comp ((γ.continuous.comp continuous_snd).prodMk continuous_fst)
    refine congrArg (fun f => f.hom z) (relativeHomology_map_eq_of_homotopy R _ _
      ⟨fun p => G (γ p.2, p.1), hG⟩ (fun w => ?_) (fun w => ?_)
      (fun w hw t => hgU (γ t) (hγ t) hw) n)
    · show G (γ 0, w) = _
      rw [show γ 0 = s from Subtype.ext (by simp [γ])]
      rfl
    · show G (γ 1, w) = _
      rw [show γ 1 = s₀ from Subtype.ext (by simp [γ])]
      rfl
  have hν₁ : ν 1 = (μ.toFun x).val := by
    rw [hν.apply_eq_of_preconnectedSpace 1 0]
    refine map_localClass_of_eq_id μ (h₀ x) (ContinuousMap.ext fun w => ?_) _
    exact (F 0).symm_apply_eq.2 (h₀ w).symm
  have hh : ∀ w, F 1 w = h w := fun w => (h₁ w).symm
  have hx : y 1 = h x := hh x
  have hmap : MapsTo (g 1) ({h x}ᶜ : Set W) {x}ᶜ := hx ▸ hg 1
  have key : ∀ (z : W) (hz : MapsTo (g 1) ({z}ᶜ : Set W) {x}ᶜ), y 1 = z →
      (relativeHomology.map R (g 1) (subset_univ _) (subset_univ _) (mapsTo_univ _ _) hz n).hom
        (μ.toFun z).val = (μ.toFun x).val := by
    rintro z hz rfl
    exact hν₁
  rw [← key (h x) hmap hx]
  refine Eq.trans (congrArg (fun f => f.hom (μ.toFun (h x)).val)
    ((relativeHomology.map_comp R (g 1) ⟨h, h.continuous⟩ _ _ _ _ _ _ _ n).symm.trans
      ((relativeHomology.map_congr R (g := ContinuousMap.id W) (ContinuousMap.ext fun w => ?_)
        _ _ _ _ _ _ n).trans (relativeHomology.map_id R _ (mapsTo_id _) (mapsTo_id _) n)))) rfl
  exact (hh _).symm.trans ((F 1).apply_symm_apply w)

end SpineCalculus
