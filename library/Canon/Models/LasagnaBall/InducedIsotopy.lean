/-
Isotopies of the closed ball act on skein lasagna modules of unit balls.
-/
import Canon.Models.LasagnaBall.Transfer
import Canon.Lemmas.Lasagna.Transport.SkeinModule
import Canon.Lemmas.Lasagna.UnitBall.ImageDiagram
import Canon.Lemmas.Manifold.BallIsotopyExtension

/-!
# Isotopies of a unit ball induced by isotopies of the closed ball

An isotopy of the closed ball of `ℝ⁴` relative to the sphere is pulled back by the inclusion of a
unit ball `W` to an ambient isotopy of `W` relative to its boundary.  So two fillings whose
diagrams differ by such an isotopy have the same class in the skein lasagna module.

## Main results

* `Lasagna.IsUnitBall.exists_isotopy`: the induced isotopy of `W`.
* `Lasagna.IsUnitBall.mk_eq_of_isImageUnder`: isotopic diagrams give the same class.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function

noncomputable section

namespace Lasagna

namespace IsUnitBall

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W} {j : W → EuclideanSpace ℝ (Fin 4)}
  {f : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}

/-- **The induced isotopy.**  An isotopy of the closed ball is the image under the inclusion of an
ambient isotopy of the unit ball relative to its boundary. -/
theorem exists_isotopy (hj : IsUnitBall o j) (hf : IsBallIsotopy f) :
    ∃ ψ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ (fun q : ℝ × W => ψ q.1 q.2) ∧
        (∀ x, ψ 0 x = x) ∧ (∀ u, ∀ x ∈ (𝓡∂ 4).boundary W, ψ u x = x) ∧
        ∀ u x, j (ψ u x) = f u (j x) := by
  -- every stage is the restriction of a diffeomorphism of the space
  have hext : ∀ u, ∃ F : EuclideanSpace ℝ (Fin 4) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4),
      EqOn F (f u) (closedBall 0 1) ∧ F '' closedBall 0 1 = closedBall 0 1 := by
    intro u
    obtain ⟨F, hFe, hFi, -⟩ := Manifold.exists_diffeomorph_eqOn_closedBall_of_isotopy
      (ψ := fun s => f (s * u))
      ((hf.contDiff.comp ((contDiff_fst.mul contDiff_const).prodMk contDiff_snd)).contDiffOn)
      (fun x _ => by simp [hf.map_zero])
      (fun s _ => hf.bijOn (s * u))
      fun s _ x hx => by
        rw [((hf.contDiff_apply (s * u)).differentiable (by simp) x).fderivWithin
          (uniqueDiffOn_convex (convex_closedBall 0 1)
            ⟨0, ball_subset_interior_closedBall (mem_ball_self one_pos)⟩ x hx)]
        exact (hf.bijective_fderiv _ x hx).1
    exact ⟨F, fun x hx => (hFe hx).trans (by simp), hFi⟩
  choose F hFe hFi using hext
  have hmap : ∀ u x, f u (j x) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun u x => (hf.bijOn u).mapsTo (hj.mem_closedBall x)
  have hsymm : ∀ u x, (F u).symm (j x) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
    intro u x
    obtain ⟨y, hy, hyx⟩ := (hFi u).symm.subset (hj.mem_closedBall x)
    rwa [← hyx, (F u).symm_apply_apply]
  let ψ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W := fun u =>
    { toFun := fun x => hj.inv (f u (j x))
      invFun := fun x => hj.inv ((F u).symm (j x))
      left_inv := fun x => by
        show hj.inv ((F u).symm (j (hj.inv (f u (j x))))) = x
        rw [hj.apply_inv (hmap u x), ← hFe u (hj.mem_closedBall x), (F u).symm_apply_apply,
          hj.inv_apply]
      right_inv := fun x => by
        show hj.inv (f u (j (hj.inv ((F u).symm (j x))))) = x
        rw [hj.apply_inv (hsymm u x), ← hFe u (hsymm u x), (F u).apply_symm_apply, hj.inv_apply]
      contMDiff_toFun := hj.contMDiffOn_inv.comp_contMDiff
        ((hf.contDiff_apply u).contMDiff.comp hj.contMDiff) (hmap u)
      contMDiff_invFun := hj.contMDiffOn_inv.comp_contMDiff
        ((F u).symm.contMDiff.comp hj.contMDiff) (hsymm u) }
  refine ⟨ψ, ?_, fun x => ?_, fun u x hx => ?_, fun u x => hj.apply_inv (hmap u x)⟩
  · refine hj.contMDiffOn_inv.comp_contMDiff ?_ fun q => hmap q.1 q.2
    exact (hf.contDiff.contMDiff.of_le le_rfl).comp
      (contMDiff_fst.prodMk_space (hj.contMDiff.comp contMDiff_snd))
  · show hj.inv (f 0 (j x)) = x
    rw [hf.map_zero, hj.inv_apply]
  · show hj.inv (f u (j x)) = x
    rw [hf.fix_sphere u _ (mem_sphere_zero_iff_norm.2 ((hj.isBoundaryPoint_iff x).1 hx)),
      hj.inv_apply]

variable [T2Space W] {bd : OrientedFramedLink (𝓡∂ 4) W} {R : Type} [CommRing R] {N : ℕ}
  {A : Theory.{0} R N} {n : ℕ} {Ls : Fin n → SphereLink} {T : SphereLink}

/-- **Isotopic diagrams give the same class.** -/
theorem mk_eq_of_isImageUnder (hj : IsUnitBall o j) (hf : IsBallIsotopy f)
    {G G' : Filling o bd Ls} {D D' : Diagram Ls T}
    (hG : IsImageUnder j G.ball G.surface D.ball D.surface)
    (hG' : IsImageUnder j G'.ball G'.surface D'.ball D'.surface)
    (h : IsImageUnder (f 1) D.ball D.surface D'.ball D'.surface) (d : Fin n → ℤ × ℤ)
    (v : ∀ i, A.space (Ls i) (d i)) :
    (SkeinModule.mk ⟨n, Ls, G, d, v⟩ : SkeinModule A o bd) = SkeinModule.mk ⟨n, Ls, G', d, v⟩ := by
  obtain ⟨ψ, hψ, hψ0, hψb, hψj⟩ := hj.exists_isotopy hf
  -- the two squares of maps
  have hjd : ∀ y, MDifferentiableAt (𝓡∂ 4) (𝓡 4) j y :=
    fun y => hj.contMDiff.mdifferentiableAt (by simp)
  have hfd : ∀ y, MDifferentiableAt (𝓡 4) (𝓡 4) (f 1) y :=
    fun y => ((hf.contDiff_apply 1).contMDiff y).mdifferentiableAt (by simp)
  have hsq : (j ∘ ψ 1) = (f 1 ∘ j) := funext (hψj 1)
  have htan : ∀ w : TangentBundle (𝓡∂ 4) W, tangentMap (𝓡∂ 4) (𝓡 4) j
      (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1) w) =
        tangentMap (𝓡 4) (𝓡 4) (f 1) (tangentMap (𝓡∂ 4) (𝓡 4) j w) := fun w => by
    rw [← tangentMap_comp_at w (hjd _) ((ψ 1).mdifferentiable (by simp) _), hsq,
      tangentMap_comp_at w (hfd _) (hjd _)]
  -- the isotopy carries one filling to the other
  have hballs : ∀ i, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ψ 1 ((G.ball i).toFun p) = (G'.ball i).toFun p := fun i p hp => hj.injective <| by
    rw [hψj, ← hG.1 i p hp, ← hG'.1 i p hp, h.1 i p hp]
  have hcar : ψ 1 '' G.surface.carrier = G'.surface.carrier := hj.injective.image_injective <| by
    rw [hG'.2.1, ← h.2.1, ← hG.2.1, image_image, image_image]
    exact image_congr fun x _ => hψj 1 x
  have hfr : Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1)) ''
      G.surface.frames = G'.surface.frames :=
    (hj.injective_tangentMap.prodMap hj.injective_tangentMap).image_injective <| by
      rw [hG'.2.2.1, ← h.2.2.1, ← hG.2.2.1, image_image, image_image]
      exact image_congr fun w _ => Prod.ext (htan w.1) (htan w.2)
  have hn : tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1) '' G.surface.normal = G'.surface.normal :=
    hj.injective_tangentMap.image_injective <| by
      rw [hG'.2.2.2, ← h.2.2.2, ← hG.2.2.2, image_image, image_image]
      exact image_congr fun w _ => htan w
  have hid : ∀ i, (Ls i).IsMappedTo
      (Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞) (Ls i) := fun i => by
    simp [OrientedFramedLink.IsMappedTo, Diffeomorph.coe_refl, tangentMap_id]
  refine (Submodule.Quotient.eq _).2 (Submodule.subset_span (Or.inl (Or.inr ?_)))
  refine ⟨⟨n, Ls, G, d, v⟩, ⟨n, Ls, G', d, v⟩, ψ, Equiv.refl _,
    fun _ => Diffeomorph.refl _ _ ∞, hψ, hψ0, hψb,
    ⟨hcar, hfr, hn, fun i => ?_, fun i p => ?_,
      fun _ => Manifold.Orientation.preserves_diffeomorph_refl _, hid⟩, fun i => ?_,
    by simp [koszulSign_refl]⟩
  · simp only [Ball.image, Equiv.refl_apply, image_image]
    exact image_congr fun p hp => hballs i p hp
  · exact hballs i p (sphere_subset_closedBall p.2)
  · exact congrArg _ (A.transport_refl' _ _ _ _ _).symm

end IsUnitBall

end Lasagna

end
