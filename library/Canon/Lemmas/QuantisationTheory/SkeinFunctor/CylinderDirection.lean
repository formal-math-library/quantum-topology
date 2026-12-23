/-
A mapping cylinder with vertical ribbons determines the images of the marked points.
-/
import Canon.TopologicalTheories.ConformalBlocks.SkeinFunctor
import Canon.Lemmas.CGP.CylinderUnique
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# The ribbons of a mapping cylinder

The ribbons of a mapping cylinder run from the images of the marked points at the bottom to those
at the top.  So two diffeomorphisms with one mapping cylinder send the same points to the marked
points, and a cobordism of a morphism of marked surfaces determines where that morphism sends
each marked point.

## Main results

* `QuantisationTheory.SkeinFunctor.apply_eq_of_isMappingCylinder`: the images of the marked points.
* `QuantisationTheory.SkeinFunctor.apply_eq_of_isMorphismCobordism`: the same for morphisms.
-/

open BordismB BordismB.MarkedSurface CategoryTheory DGGPR MonoidalCategory Set
open FarTopology.ConformalBlocks
open scoped Manifold ContDiff

noncomputable section

universe u

namespace QuantisationTheory.SkeinFunctor

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **One cylinder, one map on the marked points**: if a cobordism is a mapping cylinder of `f`
and of `g`, then `g` agrees with `f` at every point which `f` sends to a marked point. -/
theorem apply_eq_of_isMappingCylinder {S S' : DecoratedSurface C} {M : DecoratedCobordism S S'}
    {f g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier} (hf : M.IsMappingCylinder f)
    (hg : M.IsMappingCylinder g) {x : S.surface.carrier}
    (hx : f x ∈ MarkedPoint.pt '' S'.marks) : g x = f x := by
  obtain ⟨ψ, ⟨-, ε, hε, hin, hout⟩, hψ, -⟩ := hf
  obtain ⟨φ, ⟨-, δ, hδ, hin', hout'⟩, hφ, -⟩ := hg
  set y := f x with hy
  let J : ℝ → M.toBordismB.carrier := fun t => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, y)
  let k : ℝ → S'.surface.carrier := fun t => (φ (J t)).2
  have hJ : Continuous J :=
    ψ.symm.continuous.comp (continuous_projIcc.prodMk continuous_const)
  have hk : Continuous k := continuous_snd.comp (φ.continuous.comp hJ)
  -- the segment over a marked point lies in the ribbons of both cylinders
  have hmaps : MapsTo k (Ioo (0 : ℝ) 1) (MarkedPoint.pt '' S'.marks) := by
    intro t ht
    obtain ⟨m, hm, hmy⟩ := hx
    let j : ℝ → S'.surface.carrier → M.toBordismB.carrier := fun s z =>
      ψ.symm (projIcc (0 : ℝ) 1 zero_le_one s, z)
    have hmem := (congrArg Prod.fst (hψ.symm.trans hφ)).subset
      (show (⟨j t m.pt,
        ((1 : ℝ) * if m.positive then 1 else -1) •
          mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j s m.pt) t 1,
        (1 : ℝ) • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (j t) m.pt m.vec +
          (0 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j s m.pt) t 1,
        m.colour⟩ : Σ w : M.toBordismB.carrier, TangentSpace (𝓡∂ (2 + 1)) w ×
          TangentSpace (𝓡∂ (2 + 1)) w × C) ∈ _ from
        ⟨m, hm, t, ht, 1, one_pos, 1, one_pos, 0, rfl⟩)
    obtain ⟨m', hm', t', -, a, -, b, -, c, e⟩ := hmem
    refine ⟨m', hm', ?_⟩
    have e' : J t = φ.symm (projIcc (0 : ℝ) 1 zero_le_one t', m'.pt) := by
      show ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, y) = _
      rw [← hmy]
      exact congrArg Sigma.fst e
    show m'.pt = (φ (J t)).2
    rw [e', φ.apply_symm_apply]
  -- so the second coordinate is constant along it
  have hconst : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ t' ∈ Ioo (0 : ℝ) 1, k t = k t' := fun t ht t' ht' =>
    isPreconnected_Ioo.constant_of_mapsTo (S'.finite_marks.image _).isDiscrete hk.continuousOn
      hmaps ht ht'
  -- it is `y` near the top and `g x` near the bottom
  obtain ⟨u, hu, huε, huδ⟩ : ∃ u : ℝ, 0 < u ∧ u < ε ∧ u < δ :=
    ⟨min ε δ / 2, half_pos (lt_min hε hδ), (half_lt_self (lt_min hε hδ)).trans_le (min_le_left _ _),
      (half_lt_self (lt_min hε hδ)).trans_le (min_le_right _ _)⟩
  have hu' : ((Manifold.halfLineMk u).1 0 : ℝ) = u := by simp [Manifold.halfLineMk, hu.le]
  set v := u / (1 + 2 * u) with hv
  have hv01 : v ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hu (by linarith), by rw [hv, div_lt_one] <;> linarith⟩
  have htop : k (1 - v) = y := by
    obtain ⟨h1, h2⟩ := hout (Manifold.halfLineMk u, y) (by simpa [hu'] using huε)
    have e : J (1 - v) = M.toBordismB.outCollar (Manifold.halfLineMk u, y) := by
      refine ψ.injective ((ψ.apply_symm_apply _).trans (Prod.ext (Subtype.ext ?_) h2.symm))
      refine Eq.trans ?_ h1.symm
      rw [hu', projIcc_of_mem zero_le_one ⟨by linarith [hv01.2], by linarith [hv01.1]⟩]
    show (φ (J (1 - v))).2 = y
    rw [e]
    exact (hout' (Manifold.halfLineMk u, y) (by simpa [hu'] using huδ)).2
  have hbot : k v = g x := by
    obtain ⟨h1, h2⟩ := hin (Manifold.halfLineMk u, x) (by simpa [hu'] using huε)
    have e : J v = M.toBordismB.inCollar (Manifold.halfLineMk u, x) := by
      refine ψ.injective ((ψ.apply_symm_apply _).trans (Prod.ext (Subtype.ext ?_) h2.symm))
      refine Eq.trans ?_ h1.symm
      rw [hu', projIcc_of_mem zero_le_one ⟨hv01.1.le, hv01.2.le⟩]
    show (φ (J v)).2 = g x
    rw [e]
    exact (hin' (Manifold.halfLineMk u, x) (by simpa [hu'] using huδ)).2
  rw [← hbot, hconst v hv01 (1 - v) ⟨by linarith [hv01.2], by linarith [hv01.1]⟩, htop]

variable {Λ : Type} {δ : ∀ S, SurfaceDecoration S} {col : Λ → C} {X Y : Labeled Λ}

/-- **A cobordism of a morphism determines the images of the marked points**: it is a cylinder of
no marked diffeomorphism which moves a marked point elsewhere than the morphism does. -/
theorem apply_eq_of_isMorphismCobordism {f : X ⟶ Y}
    {M : DecoratedCobordism (decorationOf δ col X) (decorationOf δ col Y)}
    (hM : IsMorphismCobordism δ col f M)
    {g : Morphism.MarkedDiffeo X.toMarkedSurface Y.toMarkedSurface}
    (hg : DecoratedCobordism.IsMappingCylinder g.1 { M with weight := 0 })
    {h : Morphism.MarkedDiffeo X.toMarkedSurface Y.toMarkedSurface}
    (hh : Quot.mk _ h = f.toMorphism.isotopyClass) (p : X.toMarkedSurface.points) :
    g.1 p = h.1 p := by
  obtain ⟨-, h₀, hh₀, hcyl⟩ := hM
  have e : h₀.1 p = h.1 p := (Morphism.mk_eq_mk_iff.1 (hh₀.trans hh.symm)).apply_eq p.2
  rw [← e]
  refine apply_eq_of_isMappingCylinder hcyl hg ?_
  have hp : h₀.1 p ∈ Y.toMarkedSurface.points := (h₀.2.apply_mem_points_iff p).2 p.2
  exact ⟨(δ Y.toMarkedSurface).mark _ ⟨_, hp⟩, mem_image_of_mem _ (mem_univ _), rfl⟩

end QuantisationTheory.SkeinFunctor

end
