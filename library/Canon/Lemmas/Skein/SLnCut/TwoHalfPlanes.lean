/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.SLnCounit.HalfPlaneEvaluation
import Canon.Lemmas.Skein.SLnCut.Lifts
import Canon.Lemmas.Skein.SLnCut.Summand
import Canon.Lemmas.Skein.SLnTriangle.WebPush
import Canon.Manifold.ModelChangeEuclidean

/-!
# Two half-planes

The plane cut along a line gives two half-planes.  Their stated `SLₙ` skein algebra is not zero:
the product of the evaluations of the parts of a web over the two half-planes is a linear functional
with the value `1` at `1`.  A web that crosses the wall over the line twice at one height has no
lift to the half-planes.

## Main statements

* `Skein.SLnCut.exists_linearMap_halfPlanes`: the functional.
* `Skein.SLnCut.lifts_eq_empty_of_height`: two crossings at one height.
* `Skein.SLnCut.isPushMap_overHalfSpace`: webs of the plane as webs of the plane charted over the
  half-plane.
-/

open scoped Manifold ContDiff
open Set Function

universe u

noncomputable section

namespace Skein.SLnCut

open SLnCounit

variable {R : Type u} [CommRing R] {n : ℕ}

/-- The first of two half-planes is a summand of their disjoint union. -/
theorem isSummand_inl : IsSummand halfPlaneOrientation
    (halfPlaneOrientation.sum halfPlaneOrientation) Sum.inl (Sum.elim id id) where
  contMDiff := .inl
  contMDiff_retraction := contMDiff_id.sumElim contMDiff_id
  leftInverse _ := rfl
  isClopen_range := isClopen_range_inl
  preserves := Manifold.Orientation.preserves_inl _ _
  boundary x hx := by
    rw [ModelWithCorners.boundary_disjointUnion]
    exact Or.inl ⟨x, hx, rfl⟩

/-- The second of two half-planes is a summand of their disjoint union. -/
theorem isSummand_inr : IsSummand halfPlaneOrientation
    (halfPlaneOrientation.sum halfPlaneOrientation) Sum.inr (Sum.elim id id) where
  contMDiff := .inr
  contMDiff_retraction := contMDiff_id.sumElim contMDiff_id
  leftInverse _ := rfl
  isClopen_range := isClopen_range_inr
  preserves := Manifold.Orientation.preserves_inr _ _
  boundary x hx := by
    rw [ModelWithCorners.boundary_disjointUnion]
    exact Or.inr ⟨x, hx, rfl⟩

/-- **The stated `SLₙ` skein algebra of two half-planes is not zero**: a linear functional has the
value `1` at `1`. -/
theorem exists_linearMap_halfPlanes (hn : 2 ≤ n) (v : Rˣ) :
    ∃ ε : StatedSLnSkein n (halfPlaneOrientation.sum halfPlaneOrientation) R v →ₗ[R] R,
      ε 1 = 1 := by
  have : NeZero n := ⟨by omega⟩
  let j : Bool → EuclideanHalfSpace 2 → EuclideanHalfSpace 2 ⊕ EuclideanHalfSpace 2 :=
    fun b => b.rec Sum.inl Sum.inr
  have h : ∀ b, IsSummand halfPlaneOrientation (halfPlaneOrientation.sum halfPlaneOrientation)
      (j b) (Sum.elim id id) := fun b => b.rec isSummand_inl isSummand_inr
  have hcover : ∀ x, ∃ b, x ∈ range (j b) := by
    rintro (x | x)
    exacts [⟨false, x, rfl⟩, ⟨true, x, rfl⟩]
  have hdisj : ∀ b b', b ≠ b' → Disjoint (range (j b)) (range (j b')) := by
    rintro (_ | _) (_ | _) hb <;> first | exact absurd rfl hb | skip
    · exact isCompl_range_inl_range_inr.disjoint
    · exact isCompl_range_inl_range_inr.disjoint.symm
  have hkill : ∀ c ∈ FramedWeb.interiorRelators n halfPlaneOrientation (v ^ 2) ∪
      FramedWeb.wallRelators n halfPlaneOrientation v, (c.sum fun W r => r * webVal v W) = 0 := by
    rintro c (hc | hc)
    exacts [sum_webVal_eq_zero_of_mem_interiorRelators v hn hc,
      sum_webVal_eq_zero_of_mem_wallRelators v hn hc]
  obtain ⟨ε, hε⟩ := StatedSLnSkein.exists_linearMap_of_invariant
    (o := halfPlaneOrientation.sum halfPlaneOrientation) (v := v)
    (fun W => ∏ b, webVal v ((h b).webPart W))
    (fun W W' hi => Finset.prod_congr rfl fun b _ =>
      webVal_eq_of_isotopic v hn ((h b).webPart_isotopic hi)) fun c hc => by
    obtain ⟨b, hm, hs⟩ := IsSummand.mapDomain_mem_relators h hcover hdisj v hc
    rcases c.support.eq_empty_or_nonempty with h0 | ⟨W₀, hW₀⟩
    · rw [Finsupp.sum, h0, Finset.sum_empty]
    have hz := hkill _ hm
    rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _] at hz
    have hf : ∀ W ∈ c.support, ∏ b, webVal v ((h b).webPart W) =
        webVal v ((h b).webPart W) * webVal v ((h !b).webPart W₀) := fun W hW => by
      rw [← hs (!b) (by cases b <;> simp) W hW W₀ hW₀, Fintype.prod_bool]
      cases b
      exacts [mul_comm _ _, rfl]
    rw [Finsupp.sum, Finset.sum_congr rfl fun W hW => by
      rw [hf W hW, smul_eq_mul, ← mul_assoc], ← Finset.sum_mul]
    exact (congrArg (· * _) hz).trans (zero_mul _)
  refine ⟨ε, ?_⟩
  have h1 : StatedSLnSkein.mk (halfPlaneOrientation.sum halfPlaneOrientation) R v
      (∅ : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2 ⊕ EuclideanHalfSpace 2) n) = 1 :=
    (RingQuot.mkAlgHom_rel R (.inr (.inr (.inl ⟨rfl, rfl⟩)))).trans (map_one _)
  rw [← h1, hε]
  exact Finset.prod_eq_one fun b _ => by rw [(h b).webPart_empty, webVal_empty]

section Lifts

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {A : Set S} {pr : S₀ → S}

/-- **A web that passes twice at one height over a glued edge has no lift**: the two points of one
edge of the cut surface would be ends of the lift at the same height. -/
theorem lifts_eq_empty_of_height (hj : IsCutMap pr A) {W : FramedWeb (𝓡∂ 2) S n} {x y : S₀} {t : ℝ}
    (hx : x ∈ (𝓡∂ 2).boundary S₀) (hy : y ∈ connectedComponentIn ((𝓡∂ 2).boundary S₀) x)
    (hxy : x ≠ y) (hxW : (pr x, t) ∈ W.carrier) (hyW : (pr y, t) ∈ W.carrier) :
    FramedWeb.lifts pr W = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun U hU => ?_
  obtain ⟨nC, nE, c, e, s, hp, hf, -⟩ := U.exists_param
  obtain ⟨i, hi⟩ := FramedWeb.exists_endFrame_eq hp hf
    ((hj.mem_carrier_of_mem_lifts hU (p := (x, t))).2 hxW) hx
  obtain ⟨k, hk⟩ := FramedWeb.exists_endFrame_eq hp hf
    ((hj.mem_carrier_of_mem_lifts hU (p := (y, t))).2 hyW) (connectedComponentIn_subset _ _ hy)
  obtain rfl := hp.2.2.2.2.2.2.1 i k (by rw [hi]; exact hx)
    (by rw [hk]; exact connectedComponentIn_subset _ _ hy)
    (by rw [hi, hk]; exact connectedComponentIn_eq hy) (by rw [hi, hk])
  exact hxy (congrArg Prod.fst (hi.symm.trans hk))

end Lifts

/-- The thickened plane is carried to the thickened plane charted over the half-plane: webs can be
carried along. -/
theorem isPushMap_overHalfSpace : SLnTriangle.IsPushMap (𝓡 2) (𝓡∂ 2) (Prod.map
    (Manifold.OverHalfSpace.diffeomorph 2 (EuclideanSpace ℝ (Fin 2)) ∞) (id : ℝ → ℝ)) where
  contMDiff := (Manifold.OverHalfSpace.diffeomorph 2 _ ∞).contMDiff.prodMap contMDiff_id
  injective := (Manifold.OverHalfSpace.diffeomorph 2 _ ∞).injective.prodMap injective_id
  injective_mfderiv x := (((Manifold.OverHalfSpace.diffeomorph 2 _ ∞).prodCongr
    (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)).mfderivToContinuousLinearEquiv (by simp) x).injective
  boundary_iff x := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty,
      ModelWithCorners.Boundaryless.boundary_eq_empty]
    rfl
  vertical x hx := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim
  separated x y hx := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim

end Skein.SLnCut

end
