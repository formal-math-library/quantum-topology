/-
Closed diagrams with marked annuli are surgery presentations.
-/
import Canon.Bridge.Proofs.CGP.Torsion.GluingMap
import Canon.Bridge.Proofs.CGP.Torsion.ValueTube
import Canon.Lyubashenko.RenormalizedInvariant.Proofs.CutUniqueness

/-!
# Closed diagrams as surgery presentations

A closed diagram with marked annuli is a surgery presentation: of the rest of its graph in the
result of the surgery on the annuli. So every such diagram with a projective edge has at most one
cut value.

## Main results

* `StatementNotions.exists_isSurgeryPresentation_of_annuli`
* `StatementNotions.isCutValueAt_unique_of_annuli`
-/

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace StatementNotions

open Metric RibbonGraphB CGP TensorCat Lyubashenko

section Presentation

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]

/-- Every closed diagram with marked directed annuli is a surgery presentation: of the graph that
its other ribbons and its coupons form in the result of the surgery. -/
theorem exists_isSurgeryPresentation_of_annuli {n : ℕ}
    (G : Diagram (Boundary.empty : Boundary C) Boundary.empty) {κ : Fin n → Fin G.graph.ribbons}
    (hκ : Function.Injective κ)
    (ha : ∀ i, G.graph.annular (κ i) = true ∧ G.graph.dir (κ i) = true) :
    ∃ (M : Canon.ClosedOrientedManifold 3)
      (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (Tb : Knot.Tube L)
      (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M.carrier)
      (T : InManifold C (Manifold.Orientation.ofOther M.orientation)),
      IsSurgeryPresentation Tb φ G κ T := by
  let F := G.annuliLink hκ fun i => (ha i).1
  obtain ⟨τ, ε, hε, hτ, hline, hder⟩ := F.exists_hasTubeFramings_straight
  obtain ⟨M, ψ, σ, g⟩ := hτ.1.exists_isSurgeryGluing
  have g' : F.toLink.IsSurgeryGluing (Manifold.Orientation.ofOther M.orientation).toOther
      τ ψ σ := by
    rwa [Manifold.Orientation.toOther_ofOther]
  have hc : sphereChart = fun p => Knot.stereoInv (Skein.ofCoords3 p) :=
    funext sphereChart_eq_stereoInv
  have hs : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ sphereChart :=
    hc ▸ contMDiff_stereoInv_ofCoords3
  have hX : ∀ ρ ∈ Finset.univ.image κ, G.graph.annular ρ = true := fun ρ hρ => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hρ
    exact (ha i).1
  have hmem : ∀ p, sphereChart p ∈ F.toLink.sphereImage ↔ Skein.ofCoords3 p ∈ F.toLink.image :=
    fun p => by
      rw [sphereChart_eq_stereoInv, ← Knot.toSphereThree_eq_stereoInv]
      exact Canon.toSphereThree_injective.mem_set_image
  have hat : ∀ p, Skein.ofCoords3 p ∉ F.toLink.image →
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ ψ (sphereChart p) ∧
        (Manifold.sphereOrientation 3).PreservesAt (Manifold.Orientation.ofOther M.orientation) ψ
          (sphereChart p) := fun p hp => by
    have hp' := mt (hmem p).1 hp
    have h := g'.preservesAt_exterior hp'
    rw [Manifold.Orientation.ofOther_toOther] at h
    exact ⟨(g.exterior_localDiffeomorph _ hp').contMDiffAt, h⟩
  let P : InManifold.Drawing C (Manifold.Orientation.ofOther M.orientation) :=
    InManifold.Drawing.mk (G.withoutAnnuli hX) {p | Skein.ofCoords3 p ∉ F.toLink.image}
      (ψ ∘ sphereChart)
      (F.toLink.isCompact_image.isClosed.isOpen_compl.preimage Skein.ofCoords3.continuous)
      (fun p hp hm => by
        obtain ⟨i, t, hit⟩ := mem_iUnion.1 hm
        have e : G.strand (κ i) t = p := injective_ofCoords3 hit
        have hκi : κ i ∈ Finset.univ.image κ := Finset.mem_image_of_mem κ (Finset.mem_univ i)
        rw [Diagram.support_withoutAnnuli] at hp
        rcases hp with hp | hp
        · simp only [mem_iUnion, Finset.mem_compl] at hp
          obtain ⟨ρ, hρ, s, hs, rfl⟩ := hp
          exact G.strand_ne_of_notMem hX hρ hκi hs t e.symm
        · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
          rw [← G.strand_fract (ha i).1] at e
          obtain ⟨b, top, hl, -⟩ := G.strand_plaque _ c _ q
            ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ hq e
          exact G.graph.annular_not_leg _ _ _ _ (ha i).1 hl)
      (fun p hp => ((hat p hp).1.comp p (hs p)).contMDiffWithinAt)
      (fun p hp q hq e => by
        have hpq := g.exterior_injective (mt (hmem p).1 hp) (mt (hmem q).1 hq) e
        rw [hc] at hpq
        exact injective_stereoInv_ofCoords3 hpq)
      (fun p hp => by
        refine (hat p hp).2.comp ?_ ((hat p hp).1.mdifferentiableAt (by simp))
          ((hs p).mdifferentiableAt (by simp))
        rw [hc]
        exact preserves_stereoInv_ofCoords3 p)
  refine ⟨M, _, _, ψ, P.graph, Canon.SpatialFramedLink.isSurgeryMap_of_isSurgeryGluing g'
    (Canon.SpatialFramedLink.preservesOrientationAt_straightTube hτ.1 hε hder), hκ,
    fun i => ⟨(ha i).1, (ha i).2, ε, hε, fun s c h => ?_⟩, ?_⟩
  · rw [sphereChart_eq_stereoInv, map_add, map_smul]
    show _ = Knot.stereoInv (τ i ((2 * Real.pi)⁻¹ * (2 * Real.pi * s), (c : ℂ)))
    rw [inv_mul_cancel_left₀ (by positivity), hline i s c h]
    rfl
  · rw [InManifold.Drawing.figure_graph]
    show Figure.image (𝓡 3) (ψ ∘ sphereChart) (G.withoutAnnuli hX).figure = _
    rw [Diagram.figure_withoutAnnuli]
    refine congrArg (Figure.image (𝓡 3) (ψ ∘ sphereChart)) (Prod.ext ?_ rfl)
    refine Set.ext fun z => and_congr Iff.rfl ?_
    simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff]

end Presentation

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
  {n : ℕ} {G : Diagram (Boundary.empty : Boundary C) Boundary.empty}
  {κ : Fin n → Fin G.graph.ribbons}

/-- **Cut values are unique**: in a finite unimodular ribbon category the number of a closed
diagram with marked annuli and an edge of projective colour depends neither on the cuts nor on the
edge that is opened. -/
theorem isCutValueAt_unique_of_annuli (hC : IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C))
    (hu : IsDistinguishedInvertible (𝟙_ C)) (hF : IsDualCoend (𝟭 C) F i)
    (hκ : Function.Injective κ)
    (ha : ∀ j, G.graph.annular (κ j) = true ∧ G.graph.dir (κ j) = true)
    {r : Fin G.graph.ribbons} (hr : r ∉ range κ) (hP : Projective (G.colouring.ribbon r))
    {V V' : C} {x x' : k} (hx : IsCutValueAt k θ hF Λ t G κ V x)
    (hx' : IsCutValueAt k θ hF Λ t G κ V' x') : x = x' := by
  obtain ⟨M, L, Tb, φ, T, h⟩ := exists_isSurgeryPresentation_of_annuli G hκ ha
  refine isCutValueAt_unique hC h1 hx.1.1 hu hF h ?_ hx hx'
  have hX : ∀ ρ ∈ Finset.univ.image κ, G.graph.annular ρ = true := fun ρ hρ => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hρ
    exact (ha j).1
  have hrX : r ∉ Finset.univ.image κ := fun hm => by
    obtain ⟨j, -, e⟩ := Finset.mem_image.1 hm
    exact hr ⟨j, e⟩
  have hz : (G.strand r 0, (1 * outward (G.graph.dir r)) • deriv (G.strand r) 0,
      (1 : ℝ) • G.framing r 0 + (0 : ℝ) • deriv (G.strand r) 0, G.colouring.ribbon r) ∈
        {z ∈ G.figure.1 | ∀ j s, z.1 ≠ G.strand (κ j) s} :=
    ⟨⟨r, 0, ⟨le_rfl, zero_le_one⟩, 1, one_pos, 1, one_pos, 0, rfl⟩, fun j s =>
      G.strand_ne_of_notMem hX hrX (Finset.mem_image_of_mem κ (Finset.mem_univ j))
        ⟨le_rfl, zero_le_one⟩ s⟩
  rw [show T.strands = _ from congrArg Prod.fst h.2.2.2]
  exact ⟨_, ⟨_, hz, rfl⟩, hP⟩

end StatementNotions

end
