/-
Proof of Dehn's lemma for topological 3-manifolds.
-/
import Canon.Manifold3.DehnLemma.Statements
import Canon.Bridge.Proofs.Manifold.CompactPiece
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Other.Proofs.Manifold.DehnLemma.Proofs
import Mathlib.Analysis.Complex.Circle

/-!
# Proof of Dehn's lemma

The data of either form of the lemma are compact, so they lie in an open second countable
submanifold, and Dehn's lemma for that submanifold gives the disc.
-/

open Set Topology Metric TopologicalSpace

namespace Manifold3

section

variable {M : Type*} [TopologicalSpace M]

/-- A continuous map with values in an open subset, corestricted to it, is an embedding if the map
into the whole space is one. -/
private theorem isEmbedding_opens_codRestrict {X : Type*} [TopologicalSpace X] {U : Opens M}
    {f : X → M} (hf : IsEmbedding f) (hU : ∀ x, f x ∈ U) :
    IsEmbedding fun x => (⟨f x, hU x⟩ : U) :=
  IsEmbedding.of_comp (hf.continuous.subtype_mk _) continuous_subtype_val hf

/-- The unit circle of the Euclidean plane is homeomorphic to the circle of complex numbers of
modulus one. -/
private noncomputable def sphereCircle :
    sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ Circle :=
  Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.subtype fun x => by
    change x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔
      Complex.orthonormalBasisOneI.repr.symm x ∈ sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]

end

/-- **Dehn's lemma** in the singular-disc and boundary-curve forms.

Route: the sources quote the lemma (Papakyriakopoulos) and give no proof. It is
`Canon.dehn_lemma_disc_nonsingular_near_boundary_proved`. His tower is
`Canon.exists_isPLDiscIn_of_coincidences_le`, its top `Canon.exists_disc_of_walk` and the cutting
on the way down `Canon.exists_isPLDiscIn_of_doubleCover`; they give the loop theorem
`Canon.exists_smooth_levelDisc`. Departures: the covers of the tower are double covers, as
Shapiro and Whitehead take them; Moise's triangulation is replaced by a smooth structure near a
compact set, `Canon.Smoothing.exists_smoothNeighbourhood`; the first form pushes the disc of the
loop theorem off a solid torus about the annulus,
`Canon.DehnLemma.exists_isEmbedding_of_nonsingular_annulus`, and the second follows by a collar,
`Canon.DehnLemma.exists_isEmbedding_of_nullhomotopic_boundary`; these are for second countable
manifolds, so the compact data are first moved into an open second countable submanifold by
`Canon.exists_opens_isTopologicalManifoldWithBoundary_of_isCompact`. -/
theorem dehn_lemma_proved {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M] :
    (∀ (f : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, M)) (r : ℝ), 0 < r → r < 1 →
      InjOn f {x : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 |
        r ≤ ‖(x : EuclideanSpace ℝ (Fin 2))‖} →
      f ⁻¹' (f '' {x : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 |
          r ≤ ‖(x : EuclideanSpace ℝ (Fin 2))‖}) =
        {x : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 |
          r ≤ ‖(x : EuclideanSpace ℝ (Fin 2))‖} →
      (∃ h : {x : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 |
          r ≤ ‖(x : EuclideanSpace ℝ (Fin 2))‖} × Icc (-1 : ℝ) 1 → M,
        IsEmbedding h ∧ ∀ (a : {x : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 |
          r ≤ ‖(x : EuclideanSpace ℝ (Fin 2))‖}) (t : Icc (-1 : ℝ) 1), (t : ℝ) = 0 →
            h (a, t) = f a) →
      ∃ g : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → M,
        IsEmbedding g ∧ ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
          ‖(x : EuclideanSpace ℝ (Fin 2))‖ = 1 → g x = f x) ∧
    (∀ γ : Set M, Surface.IsSimpleClosedCurve γ → γ ⊆ TopManifold.boundary 3 M →
      ((ContinuousMap.id M).restrict γ).Nullhomotopic →
      ∃ g : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → M,
        IsEmbedding g ∧ g '' {x : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 |
          ‖(x : EuclideanSpace ℝ (Fin 2))‖ = 1} = γ) := by
  refine ⟨fun f r hr hr1 hinj hpre htame => ?_, fun γ hγ hγb hnull => ?_⟩
  · obtain ⟨h, hh, hh0⟩ := htame
    set A : Set (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      {x | r ≤ ‖(x : EuclideanSpace ℝ (Fin 2))‖}
    have : CompactSpace A := isCompact_iff_compactSpace.1
      (isClosed_le continuous_const (by fun_prop) : IsClosed A).isCompact
    obtain ⟨U, hKU, hU⟩ := Canon.exists_opens_isTopologicalManifoldWithBoundary_of_isCompact
      (n := 3) ((isCompact_range f.continuous).union (isCompact_range hh.continuous))
    have hfU : ∀ x, f x ∈ U := fun x => hKU (Or.inl (mem_range_self x))
    let f' : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, U) :=
      ⟨fun x => ⟨f x, hfU x⟩, f.continuous.subtype_mk _⟩
    have hpre' : f' ⁻¹' (f' '' A) = A := by
      refine Subset.antisymm ?_ (subset_preimage_image _ _)
      rintro x ⟨y, hy, hyx⟩
      exact hpre.le ⟨y, hy, congrArg Subtype.val hyx⟩
    obtain ⟨g, hg, hgf⟩ := (Canon.dehn_lemma_disc_nonsingular_near_boundary_proved hU).1 f' r
      hr hr1 A rfl (fun x hx y hy hxy => hinj hx hy (congrArg Subtype.val hxy)) hpre'
      ⟨_, isEmbedding_opens_codRestrict hh fun p => hKU (Or.inr (mem_range_self p)),
        fun a => Subtype.ext (hh0 a _ rfl)⟩
    exact ⟨Subtype.val ∘ g, IsEmbedding.subtypeVal.comp hg,
      fun x hx => congrArg Subtype.val (hgf x hx)⟩
  · obtain ⟨c, hc, rfl⟩ := hγ
    obtain ⟨y, ⟨F⟩⟩ := hnull
    have : CompactSpace (range c) := isCompact_iff_compactSpace.1 (isCompact_range hc.continuous)
    obtain ⟨U, hKU, hU⟩ := Canon.exists_opens_isTopologicalManifoldWithBoundary_of_isCompact
      (n := 3) (isCompact_range F.continuous)
    have hcU : ∀ x, c x ∈ U := fun x =>
      hKU ⟨(0, ⟨c x, mem_range_self x⟩), F.map_zero_left _⟩
    have hyU : y ∈ U := hKU ⟨(1, ⟨c 1, mem_range_self 1⟩), F.map_one_left _⟩
    let p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → range c := rangeFactorization c ∘ sphereCircle
    have hp : Continuous p := (hc.continuous.subtype_mk _).comp sphereCircle.continuous
    let γ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, U) :=
      ⟨fun x => ⟨c (sphereCircle x), hcU _⟩, (hc.continuous.comp
        sphereCircle.continuous).subtype_mk _⟩
    have hγn : γ.Nullhomotopic := by
      refine ⟨⟨y, hyU⟩, ⟨{
        toFun := fun q => ⟨F (q.1, p q.2), hKU (mem_range_self _)⟩
        continuous_toFun := (F.continuous.comp
          (continuous_fst.prodMk (hp.comp continuous_snd))).subtype_mk _
        map_zero_left := fun x => Subtype.ext (F.map_zero_left _)
        map_one_left := fun x => Subtype.ext (F.map_one_left _) }⟩⟩
    have hγB : range γ ⊆ Canon.manifoldBoundary 3 U := by
      rintro _ ⟨x, rfl⟩
      exact TopManifold.boundary_subset_other
        ((TopManifold.mem_boundary_iff_of_isOpenEmbedding
          U.2.isOpenEmbedding_subtypeVal _).1 (hγb (mem_range_self _)))
    obtain ⟨g, hg, hgγ⟩ := (Canon.dehn_lemma_disc_nonsingular_near_boundary_proved hU).2 γ
      (isEmbedding_opens_codRestrict (hc.comp sphereCircle.isEmbedding) fun x => hcU _) hγB hγn
    refine ⟨Subtype.val ∘ g, IsEmbedding.subtypeVal.comp hg, ?_⟩
    rw [image_comp, hgγ, ← range_comp]
    exact sphereCircle.surjective.range_comp c

end Manifold3
