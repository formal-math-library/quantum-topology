/-
Seifert fibrations, complete hyperbolic structures and the boundary: the facts used to test
decompositions into geometric pieces.
-/
import Canon.Hyperbolic.Manifold
import Canon.Manifold3.SeifertFibred
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Hyperbolic.CuspModel
import Canon.Lemmas.Hyperbolic.HalfSpaceIsometry
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Canon.Lemmas.Hyperbolic.StructureTransport
import Canon.Lemmas.Manifold3.TwoSidedBasic
import Canon.Lemmas.TopManifold.Boundary
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Separation.Connected

/-!
# Geometric pieces

Facts about `Hyperbolic.CompleteStructure`, `Manifold3.SeifertFibration` and
`TopManifold.boundary` that tests of decompositions of 3-manifolds along two-sided tori into
Seifert fibred and hyperbolic pieces need.

* `Manifold3.nonempty_completeStructure_upperHalfSpace`: hyperbolic 3-space carries a complete
  hyperbolic structure, that of the trivial group.
* `Manifold3.nonempty_completeStructure_congr`: structures are carried along homeomorphisms.
* `Manifold3.isEmpty_completeStructure_of_subsingleton`: a space with at most one point carries
  no complete hyperbolic structure.
* `Manifold3.isEmpty_seifertFibration_of_subsingleton`: a one-point space admits no Seifert
  fibration.
* `Manifold3.boundary_upperHalfSpace`, `Hyperbolic.CompleteStructure.boundary_eq_empty`:
  hyperbolic 3-space, and every space that carries a complete hyperbolic structure, has empty
  boundary.
* `Manifold3.isEmpty_completeStructure_sphere3`: the 3-sphere carries no complete hyperbolic
  structure.
* `Manifold3.nonempty_completeStructure_ball`,
  `Manifold3.nonempty_homeomorph_closedBall_diff_boundary`,
  `Manifold3.nonempty_completeStructure_closedBall_diff_boundary`: the open unit ball of `ℝ³`,
  which is the closed ball without its boundary, carries a complete hyperbolic structure.
* `Manifold3.IsTwoSided.disjoint_boundary`: a compact two-sided surface without boundary contains
  no boundary point of the ambient 3-manifold.
-/

open Set Metric Topology

namespace Manifold3

open Hyperbolic

/-- Hyperbolic 3-space carries a complete hyperbolic structure: it is its own orbit space under
the trivial group. -/
theorem nonempty_completeStructure_upperHalfSpace :
    Nonempty (CompleteStructure UpperHalfSpace) := by
  have h : ∀ a b : UpperHalfSpace,
      (MulAction.orbitRel (⊥ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) UpperHalfSpace) a b →
        id a = id b := by
    intro a b hab
    rw [MulAction.orbitRel_apply] at hab
    obtain ⟨g, rfl⟩ := hab
    have hg : (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) = 1 := Subgroup.mem_bot.mp g.2
    change (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) b = b
    rw [hg]
    rfl
  exact ⟨⟨⊥, fun g hg _ _ => Subgroup.mem_bot.mp hg,
    fun c r => (finite_singleton 1).subset fun g hg => Subgroup.mem_bot.mp hg.1,
    { toFun := Quotient.mk _
      invFun := Quotient.lift id h
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨p⟩
        rfl
      continuous_toFun := continuous_quotient_mk'
      continuous_invFun := continuous_id.quotient_lift h }⟩⟩

/-- Complete hyperbolic structures are carried along homeomorphisms. -/
theorem nonempty_completeStructure_congr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : Nonempty (CompleteStructure X) ↔ Nonempty (CompleteStructure Y) :=
  ⟨fun ⟨S⟩ => ⟨⟨S.Γ, S.free, S.properlyDiscontinuous, e.symm.trans S.homeomorph⟩⟩,
    fun ⟨S⟩ => ⟨⟨S.Γ, S.free, S.properlyDiscontinuous, e.trans S.homeomorph⟩⟩⟩

/-- A space with at most one point carries no complete hyperbolic structure: its group would
carry a base point onto every point of a ball, and only finitely many elements of the group move
the ball to a set meeting it. -/
theorem isEmpty_completeStructure_of_subsingleton (X : Type*) [TopologicalSpace X]
    [Subsingleton X] : IsEmpty (CompleteStructure X) := by
  refine ⟨fun S => ?_⟩
  have hnt : Nontrivial UpperHalfSpace := by
    refine ⟨⟨⟨(0, 1), one_pos⟩, ⟨(0, 2), two_pos⟩, fun h => ?_⟩⟩
    have h1 : (1 : ℝ) = 2 := congrArg (fun p : UpperHalfSpace => p.1.2) h
    norm_num at h1
  obtain ⟨c⟩ : Nonempty UpperHalfSpace := inferInstance
  have hsub : closedBall c 1 ⊆ (fun g : UpperHalfSpace ≃ᵢ UpperHalfSpace => g c) ''
      {g | g ∈ S.Γ ∧ (g '' closedBall c 1 ∩ closedBall c 1).Nonempty} := by
    intro q hq
    have h1 : (Quotient.mk _ q : MulAction.orbitRel.Quotient S.Γ UpperHalfSpace) =
        Quotient.mk _ c := S.homeomorph.symm.injective (Subsingleton.elim _ _)
    have h2 : q ∈ MulAction.orbit S.Γ c := MulAction.orbitRel_apply.mp (Quotient.exact h1)
    obtain ⟨g, hg⟩ := h2
    have hg' : (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) c = q := hg
    exact ⟨g.1, ⟨g.2, ⟨q, ⟨c, mem_closedBall_self zero_le_one, hg'⟩, hq⟩⟩, hg'⟩
  have hinf : (closedBall c 1).Infinite :=
    infinite_of_mem_nhds c (closedBall_mem_nhds c one_pos)
  exact hinf (((S.properlyDiscontinuous c 1).image _).subset hsub)

/-- A one-point space admits no Seifert fibration: the fibre through the point would be a
circle. -/
theorem isEmpty_seifertFibration_of_subsingleton (X : Type*) [TopologicalSpace X]
    [Subsingleton X] [Nonempty X] : IsEmpty (SeifertFibration X) := by
  refine ⟨fun S => ?_⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨e⟩ := S.isCircle _ (S.fibres.mem_classes x)
  have h1 : e.symm 1 = e.symm (-1) := Subtype.ext (Subsingleton.elim _ _)
  have h2 : ((1 : Circle) : ℂ) = ((-1 : Circle) : ℂ) := congrArg _ (e.symm.injective h1)
  norm_num at h2

/-- Every point of `ℂ × ℝ` has a chart into `ℝ³`. -/
theorem exists_chart_complex_prod_real (q : ℂ × ℝ) :
    ∃ Θ : OpenPartialHomeomorph (ℂ × ℝ) (EuclideanSpace ℝ (Fin 3)), q ∈ Θ.source :=
  TopManifold.exists_chart_prod (k := 2) (m := 1)
    ⟨Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph, mem_univ _⟩
    ⟨((Homeomorph.funUnique (Fin 1) ℝ).symm.trans
      (EuclideanSpace.equiv (Fin 1) ℝ).symm.toHomeomorph).toOpenPartialHomeomorph, mem_univ _⟩

/-- Hyperbolic 3-space has empty boundary: it is an open subset of `ℂ × ℝ`. -/
theorem boundary_upperHalfSpace : TopManifold.boundary 3 UpperHalfSpace = ∅ := by
  ext p
  rw [← TopManifold.mem_boundary_iff_of_isOpenEmbedding UpperHalfSpace.isOpenEmbedding_coords,
    TopManifold.boundary_eq_empty_of_forall_exists_chart exists_chart_complex_prod_real]
  rfl

/-- A space that carries a complete hyperbolic structure has empty boundary: it is covered by
hyperbolic 3-space, and a covering map is a local homeomorphism. -/
theorem _root_.Hyperbolic.CompleteStructure.boundary_eq_empty {X : Type*} [TopologicalSpace X]
    (S : CompleteStructure X) : TopManifold.boundary 3 X = ∅ := by
  ext x
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨Φ, hΦ, h0⟩
  obtain ⟨p, rfl⟩ := S.proj_surj x
  obtain ⟨e, hp, he⟩ := S.proj_isCoveringMap.isLocalHomeomorph p
  have hmem : p ∈ TopManifold.boundary 3 UpperHalfSpace := by
    refine ⟨e.trans Φ, ?_, ?_⟩
    · rw [OpenPartialHomeomorph.trans_source]
      exact ⟨hp, by rw [mem_preimage, ← he]; exact hΦ⟩
    · change (Φ (e p)).1 0 = 0
      rw [← he]
      exact h0
  rw [boundary_upperHalfSpace] at hmem
  exact hmem

/-- The 3-sphere carries no complete hyperbolic structure. -/
theorem isEmpty_completeStructure_sphere3 :
    IsEmpty (CompleteStructure (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (by norm_num)
  exact CompleteStructure.isEmpty_of_compact_of_simplyConnected _

/-- The open unit ball of `ℝ³` carries a complete hyperbolic structure: it is homeomorphic to
`ℝ³`, hence to `ℂ × ℝ`, and the exponential of the last coordinate carries `ℂ × ℝ` onto the
upper half-space. -/
theorem nonempty_completeStructure_ball :
    Nonempty (CompleteStructure (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  have h : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = Module.finrank ℝ (ℂ × ℝ) := by
    rw [finrank_euclideanSpace_fin, Module.finrank_prod, Complex.finrank_real_complex,
      Module.finrank_self]
  let f : {q : ℂ × ℝ // 0 < q.2} ≃ₜ ℂ × ℝ :=
    { toFun := fun q => (q.1.1, Real.log q.1.2)
      invFun := fun p => ⟨(p.1, Real.exp p.2), Real.exp_pos p.2⟩
      left_inv := fun q => Subtype.ext (Prod.ext rfl (Real.exp_log q.2))
      right_inv := fun p => Prod.ext rfl (Real.log_exp p.2)
      continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).log fun q => q.2.ne')
      continuous_invFun :=
        (continuous_fst.prodMk (Real.continuous_exp.comp continuous_snd)).subtype_mk _ }
  let e : ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ UpperHalfSpace :=
    Homeomorph.unitBall.symm.trans ((ContinuousLinearEquiv.ofFinrankEq h).toHomeomorph.trans
      (f.symm.trans UpperHalfSpace.homeomorphSubtype.symm))
  exact (nonempty_completeStructure_congr e).mpr nonempty_completeStructure_upperHalfSpace

/-- The interior of the closed unit ball of `ℝ³`, the ball without its boundary, is the open unit
ball. -/
theorem nonempty_homeomorph_closedBall_diff_boundary :
    Nonempty (↥((univ : Set (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) \
      TopManifold.boundary 3 (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) ≃ₜ
        ball (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  rw [TopManifold.boundary_closedBall]
  exact
    ⟨{ toFun := fun p => ⟨p.1.1, mem_ball_zero_iff.mpr
          (lt_of_le_of_ne (mem_closedBall_zero_iff.mp p.1.2) p.2.2)⟩
       invFun := fun q => ⟨⟨q.1, ball_subset_closedBall q.2⟩, mem_univ _,
          (mem_ball_zero_iff.mp q.2).ne⟩
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl
       continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
       continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }⟩

/-- The interior of the closed unit ball of `ℝ³`, the ball without its boundary, carries a
complete hyperbolic structure: it is the open ball. -/
theorem nonempty_completeStructure_closedBall_diff_boundary :
    Nonempty (CompleteStructure ↥((univ : Set (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) \
      TopManifold.boundary 3 (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1))) := by
  obtain ⟨e⟩ := nonempty_homeomorph_closedBall_diff_boundary
  exact (nonempty_completeStructure_congr e).mpr nonempty_completeStructure_ball

/-- A compact two-sided surface without boundary lies in the interior of the ambient 3-manifold:
if every point of the compact two-sided subset `S` has a chart of `S` into `ℝ²`, then `S`
contains no boundary point, since the points of a bicollar neighbourhood off its two ends have
charts into `ℝ³`. -/
theorem IsTwoSided.disjoint_boundary {M : Type*} [TopologicalSpace M] {S : Set M}
    (h : IsTwoSided S) (hS : IsCompact S)
    (hchart : ∀ x : S, ∃ ψ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)), x ∈ ψ.source) :
    Disjoint S (TopManifold.boundary 3 M) := by
  obtain ⟨b, hb, hb0, hbn, -⟩ := h
  have hcomp : CompactSpace S := isCompact_iff_compactSpace.mp hS
  rw [Set.disjoint_left]
  intro x hxS hxB
  obtain ⟨U, hU, hSU, hUb⟩ := mem_nhdsSet_iff_exists.mp hbn
  let z : Icc (-1 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩
  have h0 : (univ : Set S) ×ˢ ({z} : Set (Icc (-1 : ℝ) 1)) ⊆ b ⁻¹' U := by
    rintro ⟨y, t⟩ ⟨-, ht⟩
    rw [mem_singleton_iff] at ht
    subst ht
    change b (y, z) ∈ U
    rw [hb0 y z rfl]
    exact hSU y.2
  obtain ⟨u, v, -, hv, hsu, hzv, huv⟩ :=
    generalized_tube_lemma isCompact_univ (isCompact_singleton (x := z))
      (hU.preimage hb.continuous) h0
  have hO : IsOpen ((univ : Set S) ×ˢ v) := isOpen_univ.prod hv
  have hOU : (univ : Set S) ×ˢ v ⊆ b ⁻¹' U := (prod_mono hsu subset_rfl).trans huv
  have hbO : IsOpen (b '' ((univ : Set S) ×ˢ v)) := by
    obtain ⟨W, hW, hWO⟩ := hb.isInducing.isOpen_iff.mp hO
    have himg : b '' ((univ : Set S) ×ˢ v) = W ∩ U := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨by rw [← hWO] at hp; exact hp, hOU hp⟩
      · rintro ⟨hyW, hyU⟩
        obtain ⟨p, rfl⟩ := hUb hyU
        exact ⟨p, by rw [← hWO]; exact hyW, rfl⟩
    rw [himg]
    exact hW.inter hU
  have hc : IsOpenEmbedding fun p : ↥((univ : Set S) ×ˢ v) => b p :=
    ⟨hb.comp IsEmbedding.subtypeVal, by
      have : (range fun p : ↥((univ : Set S) ×ˢ v) => b p) = b '' ((univ : Set S) ×ˢ v) := by
        ext y
        constructor
        · rintro ⟨p, rfl⟩
          exact ⟨p.1, p.2, rfl⟩
        · rintro ⟨p, hp, rfl⟩
          exact ⟨⟨p, hp⟩, rfl⟩
      rw [this]
      exact hbO⟩
  have hp0 : ((⟨x, hxS⟩ : S), z) ∈ (univ : Set S) ×ˢ v := ⟨mem_univ _, hzv rfl⟩
  have h3 : (⟨_, hp0⟩ : ↥((univ : Set S) ×ˢ v)) ∈
      TopManifold.boundary 3 ↥((univ : Set S) ×ˢ v) := by
    rw [← TopManifold.mem_boundary_iff_of_isOpenEmbedding hc]
    change b (⟨x, hxS⟩, z) ∈ _
    rw [hb0 ⟨x, hxS⟩ z rfl]
    exact hxB
  rw [TopManifold.boundary_subtype_of_isOpen hO] at h3
  have : Fact ((-1 : ℝ) < 1) := ⟨by norm_num⟩
  have h4 := TopManifold.mem_boundary_prod_iff' (k := 1) (m := 2) (x := (⟨x, hxS⟩ : S)) (y := z)
    (hchart ⟨x, hxS⟩) ⟨chartAt (EuclideanHalfSpace 1) z, mem_chart_source _ z⟩
  change ((⟨x, hxS⟩ : S), z) ∈ TopManifold.boundary 3 (S × Icc (-1 : ℝ) 1) ↔ _ at h4
  have h5 : z ∈ TopManifold.boundary 1 (Icc (-1 : ℝ) 1) := h4.mp h3
  rw [TopManifold.boundary_eq_modelBoundary, boundary_Icc] at h5
  rcases h5 with h5 | h5
  · have h6 : (0 : ℝ) = -1 := congrArg Subtype.val h5
    norm_num at h6
  · have h6 : (0 : ℝ) = 1 := congrArg Subtype.val h5
    norm_num at h6

end Manifold3
