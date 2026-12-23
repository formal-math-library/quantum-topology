/-
Knots that bound a flat disc off a solution are algebraically slice.
-/
import Canon.Lemmas.TopologicalTheories.CG.PieceP.DegreeExistence
import Canon.Lemmas.TopologicalTheories.CG.SolutionDisc.TraceHomology
import Canon.Lemmas.MixedLemmas.HalfSolvable.AlgebraicallySlice
import Canon.Lemmas.MixedLemmas.HalfSolvable.TraceEnd
import Canon.Lemmas.MixedLemmas.HalfSolvable.TraceLagrangian

/-!
# Knots that bound a flat disc off a solution

Let a knot bound a locally flat disc `D` in a compact 4-manifold `Q` without first homology whose
boundary is the 3-sphere, and let a solution of positive level lie in `Q` off `D`, bijectively on
second homology.  The trace of the zero-framed surgery along the knot on `Q` has the zero surgery as
its boundary, and `D` and the core of the handle form a locally flat sphere in it.  On the infinite
cyclic covering of the interior without the sphere the solution gives cycles with dual cocycles, as
a half-solution does, and near the sphere closed 1-cochains are exact.  So a Seifert matrix of the
knot vanishes on half of its rank.

## Main results

* `MixedLemmas.HalfSolvable.isAlgebraicallySlice_of_isSliceDisc`.
-/

open AlgebraicTopology CategoryTheory FarTopology.CG Function Knot Matrix Metric Set
open SingularHomology TopManifold TopManifold.SolidTorusGluing Topology
open Knot.CappedTube (Sphere₃)
open scoped Manifold

noncomputable section

namespace MixedLemmas.HalfSolvable

attribute [local instance] LineCover.addAction

/-- **A knot that bounds a flat disc off a solution is algebraically slice.**  Let the 3-sphere be
the boundary of a compact connected 4-manifold without first homology, in which the knot bounds a
locally flat disc.  If a solution of positive level lies off the disc and carries the second
homology, then the knot is algebraically slice. -/
theorem isAlgebraicallySlice_of_isSliceDisc {m : ℕ} (hm : 0 < m) {J K : Link (𝓡 3) Sphere₃ 1}
    {TJ : Tube J} (hTJ : TJ.IsZeroFramed) {W Q : Type} [TopologicalSpace W] [TopologicalSpace Q]
    [CompactSpace Q] [ConnectedSpace Q] {i : C(TJ.ZeroSurgerySpace, W)} (hi : IsSolution m i)
    {e : C(Sphere₃, Q)} {ι : C(W, Q)} {D : Set Q} (hQ : IsTopologicalManifold 4 Q)
    (ho : Nonempty (Orientation 4 Q)) (he : IsEmbedding e) (heb : range e = boundary 4 Q)
    (hD : IsSliceDisc D (e '' K.carrier)) (hι : IsOpenEmbedding fun x : ↥(boundary 4 W)ᶜ => ι x)
    (hdisj : Disjoint (range ι) D) (h1 : Subsingleton (integralH1 Q))
    (h2 : Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ι))) :
    IsAlgebraicallySlice K := by
  obtain ⟨o⟩ := ho
  obtain ⟨k, Φ, T, r, S, O, p, γ, c, rfl, hT, hO, hTc, hc, hγ, hcyl, hspan, hu, hdet, ⟨h, hp⟩,
    hslice⟩ := exists_pages_isAlgebraicallySlice K
  -- the sphere is turned, so that the knot is the given one
  let e' : C(Sphere₃, Q) := e.comp (Φ.toHomeomorph : C(Sphere₃, Sphere₃))
  have he' : IsEmbedding e' := he.comp Φ.toHomeomorph.isEmbedding
  have heb' : range e' = boundary 4 Q := (Φ.toHomeomorph.surjective.range_comp e).trans heb
  have hD' : IsSliceDisc D (e' '' k.toSphere.carrier) := by
    rwa [show e' '' k.toSphere.carrier = e '' (k.toSphere.mapDiffeo Φ).carrier from by
      rw [Link.carrier_mapDiffeo, image_image]; rfl]
  obtain ⟨eP, heP, hePb, hext, hnew⟩ := exists_traceBoundary (T := T) hQ he' heb'
  obtain ⟨dQ, hdQ⟩ := exists_bijective_degree_compl hQ he' heb' hD' h1 ι hdisj h2.2
  have hjT : IsEmbedding (e' ∘ T.circleTubeMap) :=
    he'.comp T.isOpenEmbedding_circleTubeMap.isEmbedding
  have hP : IsTopologicalManifold 4 (Glued (e' ∘ T.circleTubeMap) handleTorus) :=
    isTopologicalManifold_glued hQ hjT ((range_comp_subset_range _ _).trans heb'.subset)
      isTopologicalManifold_handle isEmbedding_handleTorus range_handleTorus_subset
  obtain ⟨oP⟩ := nonempty_orientation_trace (T := T) hQ he' heb' o h1
  have hjs : traceInterior T e' D ⊆
      manifoldInterior 4 (Glued (e' ∘ T.circleTubeMap) handleTorus) :=
    fun x hx _ h => hx (Or.inl h)
  let j := ContinuousMap.inclusion hjs
  obtain ⟨β, f, hβ, hβc, hβk, hβf, hexact, p₀, t₀, hturn⟩ :=
    exists_traceEnd hQ he' heb' hD' h1 hdQ.2 heP hePb hext hnew hp (j := j) fun _ => rfl
  obtain ⟨O', hO', -⟩ := exists_isOrientation_manifoldInterior hP two_pos oP
  have := hQ.t2Space
  have := hP.t2Space
  let κ : Fin 1 × Circle → Sphere₃ := fun v => T.circleTubeMap (v.2, 0)
  have hκ : ∀ i t, κ (i, Circle.exp t) = k.toSphere i t := fun i t => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    show T.circleTubeMap (Circle.exp t, 0) = _
    rw [T.circleTubeMap_exp, T.core]
  have hS := (hasFlatChartAt_traceSphere (T := T) hQ he' heb'
    (range_eq_carrier_of_exp hκ ▸ hD') hκ).1
  have hjo : IsOpenEmbedding j := IsOpenEmbedding.inclusion hjs
    (((isClosed_boundary_of_forall_exists_chart hP.exists_halfSpace_chart).union
      hS).isOpen_compl.preimage continuous_subtype_val)
  have := Knot.HalfSolvable.pathConnectedSpace_zeroSurgerySpace TJ
  obtain ⟨eJ⟩ := TJ.isDehnSurgery_zeroSurgerySpace.nonempty_homologyOne_addEquiv_int hTJ
  obtain ⟨n, α, l, hl⟩ := exists_isCoverLagrangian_traceInterior hQ he' heb' hD' h1 hm hi
    eJ ι hι hdisj h2 (hO'.pullback hjo.isLocalHomeomorph) hturn
  obtain ⟨C, hC, -, hα⟩ := hl.support
  -- the end beyond the cocycles
  obtain ⟨a, ha⟩ := exists_subset_compl_end (β := j.comp β) hβ hβc
    (hC.image (f := fun x : LineCover f => j x.1.1) (by fun_prop))
  let β' : C(ℝ × T.ZeroSurgerySpace, ↥(traceInterior T e' D)) :=
    β.comp ⟨fun z => (z.1 + a, z.2), by fun_prop⟩
  have hβ' : ∀ A : Set ℝ, j.comp β' '' (A ×ˢ univ) = j.comp β '' (((· + a) '' A) ×ˢ univ) :=
    fun A => by
      rw [← Set.image_id univ, ← Set.prodMap_image_prod, Set.image_id, Set.image_image]
      rfl
  have hband : End.band (j.comp β') = j.comp β '' (Iio a ×ˢ univ) := by
    rw [End.band, hβ', Set.image_add_const_Iio, zero_add]
  have hβo : IsOpenEmbedding β' := (IsOpenEmbedding.of_comp _ hjo hβ).comp
    ((Homeomorph.addRight a).prodCongr (Homeomorph.refl _)).isOpenEmbedding
  obtain ⟨L, hL, hL0⟩ := exists_isotropic_of_isCoverLagrangian (β := β') (fun s v => hβf _ v) hjo
    hexact hβo hO hO' (fun b => by rw [hβ', Set.image_add_const_Iic]; exact hβc _) (hband ▸ hβk a)
    { hl with support := ⟨C, hC, by
        rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
        refine ha ⟨x, hx, rfl⟩ (hband ▸ ⟨y, hy, congrArg j hyx⟩), hα⟩ }
    one_pos (by linarith [Real.pi_gt_three]) hγ hcyl hspan hu hc hdet
  exact hslice L hL hL0

end MixedLemmas.HalfSolvable
