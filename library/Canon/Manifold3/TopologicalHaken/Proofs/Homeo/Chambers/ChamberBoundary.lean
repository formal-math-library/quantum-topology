/-
The boundary of a chamber.
-/
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.AnnuliTorus
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.ChamberStabiliser
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.CornerPiece
import Canon.Other.Proofs.Lemmas.Manifold.SufficientlyLarge.SmoothModel
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LevelTopology

/-!
# The boundary of a chamber

The piece of a cut that carries a tree of chambers is a compact irreducible orientable manifold.
Its boundary is made of the ends of the band and of the regions of the seam in it; a component
off the seam is a torus end.

## Main results

* `LowDimensionalTopology.Chambers.ChamberTree.chamber_facts`: the chamber as a manifold.
* `LowDimensionalTopology.Chambers.ChamberTree.manifoldBoundary_chamber`: what its boundary is.
* `LowDimensionalTopology.Chambers.ChamberTree.meets_seam_or_torusEnd`: the components of the boundary.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff unitInterval
open Canon (TwoSidedCut manifoldBoundary manifoldInterior IsOrientableManifold IsIrreducible
  IsPi1Injective)
open NormalSurfaces.TorusUniqueness (cutSet isClosed_piece)

namespace LowDimensionalTopology.Chambers

/-- The group of the circle is not trivial. -/
theorem exists_loop_circle (z : Circle) : ∃ a : FundamentalGroup Circle z, a ≠ 1 :=
  ⟨(Circle.fundamentalGroupEquiv z).symm (Multiplicative.ofAdd 1), fun h => by
    simpa using (congrArg (Circle.fundamentalGroupEquiv z) h).trans (map_one _)⟩

/-- A circle times a path connected space has a group that is not trivial. -/
theorem exists_loop_circle_prod {Y : Type*} [TopologicalSpace Y] (p : Circle × Y) :
    ∃ a : FundamentalGroup (Circle × Y) p, a ≠ 1 := by
  obtain ⟨a, ha⟩ := exists_loop_circle p.1
  let i : C(Circle, Circle × Y) := ⟨fun z => (z, p.2), by fun_prop⟩
  refine ⟨FundamentalGroup.map i p.1 a, fun h => ha ?_⟩
  exact Canon.fundamentalGroup_map_injective_of_comp (f := i)
    (g := (⟨Prod.fst, continuous_fst⟩ : C(Circle × Y, Circle)))
    (Canon.fundamentalGroup_map_id_injective _) (h.trans (map_one _).symm)

namespace ChamberTree

variable {X M : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [PathConnectedSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  [TopologicalSpace M] [T2Space M] {D : Doubling X M} {a₀ : D.seam} {W : Type}
  [MulAction (D.FlipGroup a₀) W] {T : SimpleGraph W} (R : ChamberTree D a₀ T)

omit [PathConnectedSpace X] [CompactSpace X] in
include R in
/-- Every point of the surface has a loop that is not trivial in the manifold. -/
theorem exists_essential_loop (y : R.cut.surface) :
    ∃ a, FundamentalGroup.map (subVal R.cut.surface) y a ≠ 1 := by
  let K : Set X := connectedComponentIn R.cut.surface y
  let k : C(K, R.cut.surface) :=
    ⟨inclusion (connectedComponentIn_subset _ _), continuous_inclusion _⟩
  let y' : K := ⟨y, mem_connectedComponentIn y.2⟩
  have hK : ∃ a : FundamentalGroup K y', a ≠ 1 := by
    have key : ∀ {S : Type} [TopologicalSpace S] (e : Circle × S ≃ₜ K),
        ∃ a : FundamentalGroup K y', a ≠ 1 := fun e => by
      obtain ⟨a, ha⟩ := exists_loop_circle_prod (e.symm y')
      have hb := FundamentalGroup.map_homeomorph_bijective e (e.symm y')
      have h1 : FundamentalGroup.map (e : C(Circle × _, K)) (e.symm y') a ≠ 1 :=
        fun h => ha (hb.1 (h.trans (map_one _).symm))
      have hy : (e : C(Circle × _, K)) (e.symm y') = y' := e.apply_symm_apply y'
      rw [← hy]
      exact ⟨_, h1⟩
    rcases R.annulus_or_torus y y.2 with ⟨j, hj, hr, -⟩ | ⟨-, ⟨τ⟩⟩
    · exact key ((j.continuous.isClosedEmbedding hj).isEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr hr))
    · exact key τ.symm
  obtain ⟨a, ha⟩ := hK
  refine ⟨FundamentalGroup.map k y' a,
    fun h => ha ((R.isPi1Injective.connectedComponentIn y) y' ?_)⟩
  have e := Canon.fundamentalGroup_map_comp_apply (subVal R.cut.surface) k y' a
  exact (e.trans h).trans (map_one _).symm

omit [PathConnectedSpace X] in
include R in
/-- **A chamber is a compact irreducible orientable manifold.** -/
theorem chamber_facts (hirr : IsIrreducible X) (hor : IsOrientableManifold 3 X) {x : X}
    (hx : x ∈ cutSet R.cut.collar) :
    CompactSpace ↥(piece R.cut x) ∧ ConnectedSpace ↥(piece R.cut x) ∧
      IsOrientableManifold 3 ↥(piece R.cut x) ∧ IsIrreducible ↥(piece R.cut x) := by
  have := hor.1.secondCountable
  have hsurf := R.isSurface.isTopologicalManifoldWithBoundary
  exact ⟨isCompact_iff_compactSpace.1 (isClosed_piece R.cut.isOpenEmbedding hx).isCompact,
    Subtype.connectedSpace (isConnected_connectedComponentIn_iff.2 hx),
    isOrientableManifold_cornerPiece hx hsurf hor,
    isIrreducible_cornerPiece hx hsurf R.exists_essential_loop hirr⟩

variable (hseam : D.seam = manifoldBoundary 3 X) {x : X} (hx : x ∈ cutSet R.cut.collar)
include hseam hx

omit [PathConnectedSpace X] in
/-- **The boundary of a chamber** is its part in the ends of the band and in the seam. -/
theorem manifoldBoundary_chamber : manifoldBoundary 3 ↥(piece R.cut x) =
    Subtype.val ⁻¹' (R.cut.collar '' {p | p.2 = 1 ∨ p.2 = -1} ∪ D.seam) := by
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) X
  rw [hseam, Canon.manifoldBoundary_eq_boundary (M := X)]
  exact NormalSurfaces.TorusUniqueness.manifoldBoundary_piece R.cut.isCompact
    R.cut.isOpenEmbedding hx

omit [PathConnectedSpace X] in
/-- **A component of the boundary of a chamber meets the seam or is a torus end.** -/
theorem meets_seam_or_torusEnd {y : ↥(piece R.cut x)}
    (hy : y ∈ manifoldBoundary 3 ↥(piece R.cut x)) :
    (∃ z ∈ connectedComponentIn (manifoldBoundary 3 ↥(piece R.cut x)) y, (z : X) ∈ D.seam) ∨
      ∃ (u : R.cut.surface) (ε : ℝ), (ε = 1 ∨ ε = -1) ∧ (y : X) = R.cut.collar (u, ε) ∧
        Disjoint (connectedComponentIn R.cut.surface u) D.seam ∧
        Subtype.val '' connectedComponentIn (manifoldBoundary 3 ↥(piece R.cut x)) y =
          R.cut.collar '' {q | (q.1 : X) ∈ connectedComponentIn R.cut.surface u ∧ q.2 = ε} ∧
        Nonempty (connectedComponentIn (manifoldBoundary 3 ↥(piece R.cut x)) y ≃ₜ
          Circle × Circle) := by
  have hc := R.cut.isOpenEmbedding
  set B := manifoldBoundary 3 ↥(piece R.cut x) with hB
  set K := connectedComponentIn B y with hK
  refine or_iff_not_imp_left.2 fun hmeet => ?_
  push Not at hmeet
  have hoff : ∀ z ∈ K, (z : X) ∈ R.cut.collar '' {p | p.2 = 1 ∨ p.2 = -1} := fun z hz =>
    ((R.manifoldBoundary_chamber hseam hx).le (connectedComponentIn_subset _ _ hz)).resolve_right
      (hmeet z hz)
  obtain ⟨⟨u, ε⟩, hε, hu⟩ := hoff y (mem_connectedComponentIn hy)
  let S := connectedComponentIn R.cut.surface (u : X)
  let E : Set X := R.cut.collar '' {q | (q.1 : X) ∈ S ∧ q.2 = ε}
  -- the end of the component lies in the component
  have hEpre : IsPreconnected E := by
    have hS : IsPreconnected {q : R.cut.surface × ℝ | (q.1 : X) ∈ S ∧ q.2 = ε} :=
      ((IsInducing.subtypeVal.isPreconnected_image.1 (by
        rw [Subtype.image_preimage_coe, inter_eq_right.2 (connectedComponentIn_subset _ _)]
        exact isPreconnected_connectedComponentIn) :
          IsPreconnected (Subtype.val ⁻¹' S : Set R.cut.surface)).prod isPreconnected_singleton)
    exact hS.image _ hc.continuous.continuousOn
  have hyE : (y : X) ∈ E := ⟨(u, ε), ⟨mem_connectedComponentIn u.2, rfl⟩, hu⟩
  have hEQ : E ⊆ piece R.cut x := by
    rw [piece, connectedComponentIn_eq y.2]
    refine hEpre.subset_connectedComponentIn hyE ?_
    rintro _ ⟨q, ⟨-, hq⟩, rfl⟩ ⟨p, hp, e⟩
    rw [hc.injective e] at hp
    rcases hε with h | h <;> simp only at h <;> linarith [hp.1, hp.2]
  have hEK : Subtype.val ⁻¹' E ⊆ K := by
    refine (IsInducing.subtypeVal.isPreconnected_image.1 (by
      rwa [Subtype.image_preimage_coe, inter_eq_right.2 hEQ])).subset_connectedComponentIn hyE ?_
    rintro z ⟨q, ⟨-, hq⟩, hz⟩
    exact (R.manifoldBoundary_chamber hseam hx).ge (.inl ⟨q, by simpa [hq] using hε, hz⟩)
  -- so it is off the seam
  have hS0 : ∀ q : R.cut.surface, (q : X) ∈ S → (q : X) ∉ D.seam := fun q hq hqs =>
    hmeet ⟨_, hEQ ⟨(q, ε), ⟨hq, rfl⟩, rfl⟩⟩ (hEK ⟨(q, ε), ⟨hq, rfl⟩, rfl⟩)
      ((R.collar_mem_seam q ε).2 hqs)
  have htorus : Nonempty (S ≃ₜ Circle × Circle) := by
    rcases R.annulus_or_torus u u.2 with ⟨j, -, hr, hrim⟩ | ⟨-, hτ⟩
    · have hm : j (1, 0) ∈ S := hr.le (mem_range_self _)
      exact absurd ((hrim (1, 0)).2 (.inl rfl))
        (hS0 ⟨_, connectedComponentIn_subset _ _ hm⟩ hm)
    · exact hτ
  have hKE : Subtype.val '' K = E := by
    refine Subset.antisymm ?_ fun z hz => ⟨⟨z, hEQ hz⟩, hEK hz, rfl⟩
    set P : Set (R.cut.surface × ℝ) := R.cut.collar ⁻¹' (Subtype.val '' K) with hP
    have himg : R.cut.collar '' P = Subtype.val '' K := image_preimage_eq_of_subset fun z hz => by
      obtain ⟨k, hk, rfl⟩ := hz
      exact image_subset_range _ _ (hoff k hk)
    have hPc : IsPreconnected P := hc.isEmbedding.isInducing.isPreconnected_image.1 (himg ▸
      isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn)
    have hP2 : ∀ q ∈ P, q.2 = 1 ∨ q.2 = -1 := fun q ⟨k, hk, e⟩ => by
      obtain ⟨p, hp, e'⟩ := hoff k hk
      rwa [← hc.injective (e'.trans e)]
    have huP : (u, ε) ∈ P := ⟨y, mem_connectedComponentIn hy, hu.symm⟩
    rw [← himg]
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨q, ⟨?_, ?_⟩, rfl⟩
    · exact (hPc.image (fun q : R.cut.surface × ℝ => (q.1 : X))
        (continuous_subtype_val.comp continuous_fst).continuousOn).subset_connectedComponentIn
          ⟨_, huP, rfl⟩ (by rintro _ ⟨p, -, rfl⟩; exact p.1.2) ⟨q, hq, rfl⟩
    · by_contra hne
      have hI := fun h₁ h₂ => (hPc.image Prod.snd continuous_snd.continuousOn).Icc_subset
        (a := (-1 : ℝ)) (b := 1) h₁ h₂
      obtain ⟨p, hp, hp0⟩ : (0 : ℝ) ∈ Prod.snd '' P := by
        rcases hε with h | h <;> simp only at h <;> subst h
        · exact hI ⟨q, hq, (hP2 q hq).resolve_left hne⟩ ⟨_, huP, rfl⟩
            ⟨by norm_num, by norm_num⟩
        · exact hI ⟨_, huP, rfl⟩ ⟨q, hq, (hP2 q hq).resolve_right hne⟩
            ⟨by norm_num, by norm_num⟩
      rcases hP2 p hp with h | h <;> linarith
  refine ⟨u, ε, hε, hu.symm, disjoint_left.2 fun z hz hzs =>
    hS0 ⟨z, connectedComponentIn_subset _ _ hz⟩ hz hzs, hKE, ?_⟩
  obtain ⟨τ⟩ := htorus
  let f : S → X := fun s => R.cut.collar (⟨s, connectedComponentIn_subset _ _ s.2⟩, ε)
  have hf : IsEmbedding f := (hc.isEmbedding.comp (isEmbedding_prodMkLeft ε)).comp
    (IsEmbedding.inclusion (connectedComponentIn_subset _ _))
  refine ⟨((IsEmbedding.subtypeVal.homeomorphImage K).trans (Homeomorph.setCongr ?_)).trans
    (hf.toHomeomorph.symm.trans τ)⟩
  rw [hKE]
  refine Subset.antisymm ?_ (range_subset_iff.2 fun s => ⟨_, ⟨s.2, rfl⟩, rfl⟩)
  rintro _ ⟨q, ⟨hq, rfl⟩, rfl⟩
  exact ⟨⟨q.1, hq⟩, rfl⟩

end ChamberTree

end LowDimensionalTopology.Chambers

end
