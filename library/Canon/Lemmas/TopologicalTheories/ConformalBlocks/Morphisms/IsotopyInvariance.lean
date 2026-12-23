/-
The values of a flat section carried by isotopic diffeomorphisms agree.
-/
import Canon.Lemmas.Bordism.MarkedDiffeo
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.IsotopyPath
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Pushforward
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.Connection
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.Propagation
import Canon.Lemmas.FurtherNotions.Ghost.Horizontal
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Invariance under isotopy

Along the images of one pointed curve under the stages of an isotopy a flat section is constant,
as the velocity of the isotopy is a motion with all series zero.  So a flat section gives the same
form on a curve through either of two isotopic diffeomorphisms onto its surface.

## Main results

* `FarTopology.ConformalBlocks.pushForm_flatSection_eq_of_isotopic`: the invariance.
-/

open Set Filter BordismB BordismB.MarkedSurface CFT LieAlgebra
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {S T : MarkedSurface} {m : ℕ}

/-- The operator of the connection with no series is zero. -/
theorem connectionOperator_zero_series (l : S.points → Weight N K)
    (σ : PointIndex S m → LaurentSeries ℂ) : connectionOperator hN l 0 σ = 0 := by
  have h : ∀ w : Weight N K, fieldOperator hN w 0 = 0 := fun w => by
    refine LinearMap.ext fun v => ?_
    simp [fieldOperator, LaurentSeries.seriesOperator]
  refine LinearMap.ext fun u => ?_
  have hm : motionOperator hN l (0 : PointIndex S m → LaurentSeries ℂ) = 0 := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
    simp only [LinearMap.compMultilinearMap_apply, motionOperator, Pi.zero_apply, h,
      LinearMap.sum_apply, PiTensorProduct.map_tprod, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun i _ => MultilinearMap.map_coord_zero _ i (by simp)
  simp [connectionOperator, hm]

/-- A flat section has the same value at two curves which extend one another without new
points. -/
theorem flatSection_eq_of_isExtension_refl {l : S.points → Weight N K} (Φ : flatSections hN l)
    {c d : PointedCurve S m} (h : IsExtension (Function.Embedding.refl _) c d) :
    Φ.1 m c = Φ.1 m d :=
  (Φ.2.2.1 m m _ c d h).eq_left (IsPropagation.refl hN l _)

/-- **A flat section gives the same form through isotopic diffeomorphisms**: at the preimages of
one curve its values have the same push-forward. -/
theorem pushForm_flatSection_eq_of_isotopic {φ φ' : Morphism.MarkedDiffeo S T}
    (hiso : Morphism.Isotopic φ φ') {l : S.points → Weight N K} {l' : T.points → Weight N K}
    (hl : ∀ p : S.points, l' ⟨φ.1 p, (φ.2.apply_mem_points_iff p).2 p.2⟩ = l p)
    (hl' : ∀ p : S.points, l' ⟨φ'.1 p, (φ'.2.apply_mem_points_iff p).2 p.2⟩ = l p)
    {c₀ c₁ : PointedCurve S m} {c' : PointedCurve T m} (h₀ : PointedCurve.IsImage φ c₀ c')
    (h₁ : PointedCurve.IsImage φ' c₁ c') (Φ : flatSections hN l) :
    pushForm hN φ l l' hl (Φ.1 m c₀) = pushForm hN φ' l l' hl' (Φ.1 m c₁) := by
  obtain ⟨F, hF, rfl, rfl⟩ := hiso
  let G : ℝ → Morphism.MarkedDiffeo T S := fun τ => ⟨(F τ).1.symm, (F τ).2.symm⟩
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun q : ℝ × T.surface.carrier => (G q.1).1 q.2 := contMDiff_symm_isotopy hF
  -- the section is constant along the path of preimages
  have hconst : ∀ u, ∀ τ : ℝ,
      HasDerivAt (fun τ => Φ.1 m (c'.image (G τ)) u) (0 : ℂ) τ := by
    intro u τ
    obtain ⟨V, hV⟩ := c'.exists_isMotion_isotopy hG τ
    obtain ⟨σ, hσ⟩ := exists_isNormalisedConnectionAt (c'.image (G τ))
    have hs := c'.isSmoothPath_isotopy hG
    refine ((isHorizontal_iff hs S.isIntegralLagrangian).1 (Φ.2.2.2 m _ hs) τ V 0 σ hV hσ
      u).congr_deriv ?_
    rw [connectionOperator_zero_series, LinearMap.zero_apply, map_zero]
  have hend : Φ.1 m c₀ = Φ.1 m c₁ := by
    rw [flatSection_eq_of_isExtension_refl Φ
        (h₀.symm.isExtension_refl (c'.isImage_image (G 0))),
      flatSection_eq_of_isExtension_refl Φ
        (h₁.symm.isExtension_refl (c'.isImage_image (G 1)))]
    exact LinearMap.ext fun u => is_const_of_deriv_eq_zero
      (fun τ => (hconst u τ).differentiableAt) (fun τ => (hconst u τ).deriv) 0 1
  -- the renumbering is constant along the isotopy
  rw [hend]
  refine (isPushforward_iff hl').1 fun u u' h₁' h₂' =>
    (isPushforward_iff hl).2 rfl u u' (fun p => ?_) h₂'
  have he : (⟨(F 0).1 p, ((F 0).2.apply_mem_points_iff p).2 p.2⟩ : T.points) =
      ⟨(F 1).1 p, ((F 1).2.apply_mem_points_iff p).2 p.2⟩ :=
    DFunLike.congr_fun (markedEquiv_eq_of_isotopy hF 0 1) p
  have hcast : ∀ (q q' : T.points) (e : l' q = l p) (e' : l' q' = l p), q = q' →
      moduleCast hN e (u' (Sum.inl q)) = moduleCast hN e' (u' (Sum.inl q')) := by
    rintro q _ e e' rfl
    rfl
  exact (hcast _ _ (hl p) (hl' p) he).trans (h₁' p)

/-- Diffeomorphisms of one class are isotopic. -/
theorem isotopic_of_mk_eq {φ φ' : Morphism.MarkedDiffeo S T}
    (h : Quot.mk (Morphism.Isotopic (S₁ := S) (S₂ := T)) φ = Quot.mk _ φ') :
    Morphism.Isotopic φ φ' :=
  (Equivalence.eqvGen_iff
    ⟨Morphism.Isotopic.refl, Morphism.Isotopic.symm, Morphism.Isotopic.trans⟩).1
    (Quot.eqvGen_exact h)

end FarTopology.ConformalBlocks

end
