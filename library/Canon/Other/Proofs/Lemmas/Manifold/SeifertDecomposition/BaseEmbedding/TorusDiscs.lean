import Canon.Other.Proofs.Lemmas.Manifold.Square.Torus
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Adapted.DiscTheorem
import Canon.Other.Proofs.Lemmas.Manifold.Surface.OrientationDichotomy
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.StateMapInverse.PositiveConnected
import Canon.Other.Proofs.Manifold.SolidTorus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Any two discs in the torus correspond

A homeomorphism of the torus carries one parametrised closed disc to any other with its
parametrisation, as the torus has a reflection.

## Main results

* `Canon.exists_homeomorph_torus_eqOn`: the homeomorphism.
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped ComplexConjugate

namespace Canon

/-- The reflection of the square torus under complex conjugation. -/
private def squareReflection : SquareTorus.Space ≃ₜ SquareTorus.Space :=
  (Homeomorph.prodComm _ _).trans
    ((Homeomorph.neg (AddCircle (1 : ℝ))).prodCongr (Homeomorph.neg (AddCircle (1 : ℝ))))

private theorem squareReflection_proj (w : ℂ) :
    squareReflection (SquareTorus.proj w) = SquareTorus.proj (conj w) := by
  simp only [squareReflection, SquareTorus.proj, SquareTorus.coords, Homeomorph.trans_apply,
    Homeomorph.coe_prodComm, Prod.swap_prod_mk, Homeomorph.coe_prodCongr, Prod.map,
    Homeomorph.coe_neg, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, Complex.conj_re,
    Complex.conj_im, ← AddCircle.coe_neg]
  refine Prod.ext ?_ ?_ <;> congr 1 <;> ring_nf

/-- A disc of radius two in the square torus corresponds on the unit disc to the standard one. -/
private theorem exists_homeomorph_squareTorus {d : ℂ → SquareTorus.Space}
    (hc : ContinuousOn d (closedBall 0 2)) (hi : InjOn d (closedBall 0 2)) :
    ∃ h : SquareTorus.Space ≃ₜ SquareTorus.Space,
      ∀ w ∈ closedBall (0 : ℂ) 1, h (d w) = SquareTorus.proj ((1 / 10 : ℝ) * w) := by
  have hS := SquareTorus.isClosedTopologicalManifold
  set δ₀ : ℂ → SquareTorus.Space := fun w => SquareTorus.proj ((1 / 10 : ℝ) * w)
  have hproj : Surjective SquareTorus.proj := by
    rintro ⟨x, y⟩
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact ⟨SquareTorus.coords.symm (a, b), by simp [SquareTorus.proj]⟩
  have : ConnectedSpace SquareTorus.Space := hproj.connectedSpace SquareTorus.continuous_proj
  have hpos0 : ∀ w, SquareTorus.orientation.IsPositiveAt δ₀ w := fun w => by
    refine (SquareTorus.isPositiveAt_proj _).comp (f := fun w : ℂ => ((1 / 10 : ℝ) : ℂ) * w)
      ((isPlaneOrientationPreservingAt_affine
        (by norm_num : ((1 / 10 : ℝ) : ℂ) ≠ 0) 0 w).congr
        (Eventually.of_forall fun z => by simp))
      (by fun_prop) (ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 4))
      SquareTorus.continuous_proj.continuousOn fun a ha b hb e => ?_
    rw [mem_ball_iff_norm] at ha hb
    have h := (norm_sub_le_norm_sub_add_norm_sub a (((1 / 10 : ℝ) : ℂ) * w) b).trans_lt
      (add_lt_add ha (norm_sub_rev _ b ▸ hb))
    have h1 := abs_le.1 (Complex.abs_re_le_norm (a - b))
    have h2 := abs_le.1 (Complex.abs_im_le_norm (a - b))
    simp only [Complex.sub_re, Complex.sub_im] at h1 h2
    refine SquareTorus.eq_of_proj_eq e ?_ ?_ <;>
      simp only [SquareTorus.coords, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, abs_lt] <;>
      constructor <;> linarith
  have hinj0 : InjOn δ₀ (closedBall 0 2) := fun a ha b hb e => by
    rw [mem_closedBall_zero_iff] at ha hb
    have h1 := abs_le.1 ((Complex.abs_re_le_norm a).trans ha)
    have h2 := abs_le.1 ((Complex.abs_im_le_norm a).trans ha)
    have h3 := abs_le.1 ((Complex.abs_re_le_norm b).trans hb)
    have h4 := abs_le.1 ((Complex.abs_im_le_norm b).trans hb)
    refine mul_left_cancel₀ (by norm_num : ((1 / 10 : ℝ) : ℂ) ≠ 0)
      (SquareTorus.eq_of_proj_eq e ?_ ?_) <;>
      simp only [SquareTorus.coords, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, abs_lt,
        Complex.re_ofReal_mul, Complex.im_ofReal_mul] <;>
      constructor <;> linarith
  have move : ∀ k : ℂ → SquareTorus.Space, ContinuousOn k (closedBall 0 2) →
      InjOn k (closedBall 0 2) → SquareTorus.orientation.IsPositiveAt k 0 →
      ∃ h : SquareTorus.Space ≃ₜ SquareTorus.Space,
        ∀ w ∈ closedBall (0 : ℂ) 1, h (k w) = δ₀ w := by
    intro k hkc hki hk
    let D : ∀ (k : ℂ → SquareTorus.Space), ContinuousOn k (closedBall 0 2) →
        InjOn k (closedBall 0 2) → SquareTorus.orientation.IsPositiveAt k 0 →
        StringNet.DiscFamily SquareTorus.orientation Unit := fun k hkc hki hk =>
      ⟨fun _ => k, fun _ => hkc, fun a ha b hb e => Prod.ext (Subsingleton.elim _ _)
        (hki ha.2 hb.2 e), fun _ w hw => SurfaceOrientation.IsPositiveAt.of_isPreconnected
          isOpen_ball (convex_ball (0 : ℂ) 2).isPreconnected (hkc.mono ball_subset_closedBall)
          (hki.mono ball_subset_closedBall) (fun z _ => SquareTorus.mem_manifoldInterior _)
          (mem_ball_self two_pos) hw hk⟩
    obtain ⟨h, -, hh⟩ := StringNet.DiscFamily.exists_isPush_eqOn hS (D k hkc hki hk)
      (D δ₀ (SquareTorus.continuous_proj.comp (by fun_prop)).continuousOn hinj0 (hpos0 0))
      fun a => by simp [PreconnectedSpace.connectedComponent_eq_univ]
    exact ⟨h, fun w hw => hh () hw⟩
  rcases SurfaceOrientation.isPositiveAt_or_comp_conj (o := SquareTorus.orientation)
    hS.interior_eq_univ (closedBall_mem_nhds (0 : ℂ) two_pos) hc hi with hp | hp
  · exact move d hc hi hp
  · have hm : MapsTo (starRingEnd ℂ) (closedBall (0 : ℂ) 2) (closedBall 0 2) := fun z hz => by
      simpa using hz
    rw [map_zero] at hp
    obtain ⟨h, hh⟩ := move (d ∘ conj) (hc.comp Complex.continuous_conj.continuousOn hm)
      (hi.comp (star_injective (R := ℂ)).injOn hm) hp
    refine ⟨h.trans squareReflection, fun w hw => ?_⟩
    have := hh (conj w) (by simpa using hw)
    simp only [comp_apply, Complex.conj_conj] at this
    simp [this, δ₀, squareReflection_proj, map_ofNat]

/-- Any two parametrised closed discs in the torus correspond by a homeomorphism of the torus. -/
theorem exists_homeomorph_torus_eqOn {d d' : ℂ → Torus} (hc : ContinuousOn d (closedBall 0 2))
    (hi : InjOn d (closedBall 0 2)) (hc' : ContinuousOn d' (closedBall 0 2))
    (hi' : InjOn d' (closedBall 0 2)) :
    ∃ h : Torus ≃ₜ Torus, EqOn (h ∘ d) d' (closedBall 0 1) := by
  let Ψ : SquareTorus.Space ≃ₜ Torus :=
    (AddCircle.homeomorphCircle one_ne_zero).prodCongr (AddCircle.homeomorphCircle one_ne_zero)
  obtain ⟨k, hk⟩ := exists_homeomorph_squareTorus (Ψ.symm.continuous.comp_continuousOn hc)
    (Ψ.symm.injective.comp_injOn hi)
  obtain ⟨k', hk'⟩ := exists_homeomorph_squareTorus (Ψ.symm.continuous.comp_continuousOn hc')
    (Ψ.symm.injective.comp_injOn hi')
  refine ⟨((Ψ.symm.trans k).trans k'.symm).trans Ψ, fun w hw => ?_⟩
  have e1 := hk w hw
  simp only [comp_apply] at e1
  simp only [comp_apply, Homeomorph.trans_apply]
  rw [e1, ← hk' w hw, Homeomorph.symm_apply_apply]
  exact Ψ.apply_symm_apply _

end Canon
