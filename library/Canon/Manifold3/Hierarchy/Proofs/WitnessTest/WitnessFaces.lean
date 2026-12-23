/-
The faces that a witness surface leaves after cutting along its collar.
-/
import Canon.Bridge.Proofs.Manifold3.DiscIsotopy
import Canon.Bridge.Proofs.Manifold3.Incompressible
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Manifold3.Hierarchy.Proofs.WitnessTest.SideSurfaces
import Canon.Manifold3.TopologicalHaken
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscRetreat
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.BoundaryFundamentalChain

/-!
# The faces left by a witness surface

Cutting along a collar of a connected witness surface leaves the two open copies of the surface
injective on fundamental groups, and no disc component in the old boundary: the rim of such a disc
would be a boundary circle of the surface that dies in the boundary, so the surface would be a
disc isotopic into the boundary.

## Main results

* `NormalSurfaces.Haken.Hierarchy.not_nullhomotopic_rim`: boundary circles of a witness.
* `NormalSurfaces.Haken.Hierarchy.isPi1Injective_ends_of_isWitness`: the new faces.
* `NormalSurfaces.Haken.Hierarchy.isEmpty_disc_component_of_isWitness`: the old faces.
* `NormalSurfaces.Haken.Hierarchy.faces_of_isWitness`: both.
-/

noncomputable section

open Set Function Topology Metric
open scoped unitInterval

namespace NormalSurfaces.Haken.Hierarchy

open Canon

variable {M : Type} [TopologicalSpace M] [CompactSpace M]

/-- **No boundary circle of a connected witness surface dies in the boundary.** -/
theorem not_nullhomotopic_rim (hM : IsTopologicalManifoldWithBoundary 3 M)
    (hirr : Manifold3.IsIrreducible M) {S : Set M} (hconn : IsConnected S)
    (hw : Manifold3.IsTopologicalHaken.IsWitness S) (c : C(Circle, manifoldBoundary 3 M))
    (hc : Injective c) (hcS : ∀ u, (c u : M) ∈ S) : ¬ c.Nullhomotopic := by
  intro hnull
  have := hM.t2Space
  obtain ⟨hMt, hS2, -, hScl, -, -, -, hnodisc, hloop⟩ := id hw.2.2
  have hP := hw.2.1.isProperlyEmbeddedSurface hMt hS2 hScl
  have h2 := hw.2.1.toOther hMt hS2
  have hsur : IsTopologicalManifoldWithBoundary 2 (manifoldBoundary 3 M) :=
    hM.isTopologicalManifoldWithBoundary_boundary (m := 0)
  have hint : ∀ a, a ∈ manifoldInterior 2 (manifoldBoundary 3 M) := fun a =>
    hM.manifoldInterior_boundary_eq_univ ▸ mem_univ a
  obtain ⟨f₀, hf₀, hf₀B, hf₀γ⟩ := Chartwise.exists_disc_of_nullhomotopic c hnull
  let F : ℂ → manifoldBoundary 3 M := fun z =>
    ⟨f₀ (Chartwise.discRetraction z), hf₀B (Chartwise.discRetraction_mem z)⟩
  have hF : Continuous F := (hf₀.comp_continuous Chartwise.continuous_discRetraction
    Chartwise.discRetraction_mem).subtype_mk _
  have hFc : ∀ u : Circle, F u = c u := fun u => Subtype.ext <| by
    show f₀ (Chartwise.discRetraction u) = _
    rw [Chartwise.discRetraction_of_mem (mem_closedBall_zero_iff.2 (Circle.norm_coe u).le), hf₀γ]
  have himg : F '' sphere 0 1 = range c := Subset.antisymm
    (by rintro _ ⟨z, hz, rfl⟩; exact ⟨⟨z, hz⟩, (hFc ⟨z, hz⟩).symm⟩)
    (by rintro _ ⟨u, rfl⟩; exact ⟨u, u.2, hFc u⟩)
  have hdisc : BoundsDiscIn univ (range c) := himg ▸
    boundsDiscIn_univ_of_injOn_sphere hsur hF.continuousOn fun z hz w hw h =>
      congrArg Subtype.val (hc (((hFc ⟨z, hz⟩).symm.trans h).trans (hFc ⟨w, hw⟩)))
  rw [hP.range_eq_connectedComponentIn c hc hcS] at hdisc
  obtain ⟨g, hg⟩ := hP.exists_innermostDisc hsur (hcS 1) hdisc
  let e := Complex.closedBallHomeomorphEuclidean
  have hd : (g ∘ e) ⁻¹' S = {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
    rw [preimage_comp, hg.preimage_eq]
    exact Set.ext fun z => by simp [e, Complex.norm_closedBallHomeomorphEuclidean]
  have hrim : (g ∘ e) '' {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} = discRim g := by
    rw [← hd, preimage_comp, image_comp, image_preimage_eq _ e.surjective, hg.preimage_eq]
    rfl
  have hbd := hloop (g ∘ e) (hg.isEmbedding.comp e.isEmbedding) hd
  rw [hrim, boundsDisk_preimage_iff_boundsDiscIn (hg.rim_eq ▸ inter_subset_right)] at hbd
  obtain ⟨f, hf, hfS, hfrim, hfb⟩ := hP.exists_disc_eq hconn.isPreconnected hg hbd
  obtain ⟨g', hg', hgr, hagree⟩ := exists_disc_eq_on_rim hf hg.isEmbedding hfrim
  obtain ⟨b, hb, hb0, hbg⟩ := hP.exists_bicollar_outside h2 hsur hint hf hfS hfb hg hfrim
  obtain ⟨P⟩ := hM.nonempty_collarPush
  let D : DiscSphere S :=
    { f := f
      g := g'
      c := b
      C := P
      isEmbedding_f := hf
      range_f := hfS
      mem_boundary_f := hfb
      isEmbedding_g := hg'
      range_g := hgr ▸ hg.range_subset
      g_rim := hagree
      isProperlyEmbedded := hP
      isOpenEmbedding_c := hb
      c_zero := hb0
      c_notMem := fun p hp ht => hgr ▸ hbg p hp ht }
  refine hnodisc _ (hcS 1) ?_
  rw [hconn.isPreconnected.connectedComponentIn (hcS 1)]
  exact ⟨⟨(hf.toHomeomorph.trans (Homeomorph.setCongr hfS)).symm.trans e.symm⟩,
    D.isIsotopicIntoBoundary hM (hirr.toOther hMt)⟩

/-- A continuous choice of one of two sides is constant on a connected space. -/
private theorem eq_of_mem_pair {X : Type} [TopologicalSpace X] [PreconnectedSpace X] {τ : X → ℝ}
    (hτ : Continuous τ) (hmem : ∀ x, τ x ∈ ({-1, 1} : Set ℝ)) (a b : X) : τ a = τ b := by
  have : Finite ({-1, 1} : Set ℝ) := ((finite_singleton (1 : ℝ)).insert _).to_subtype
  exact congrArg Subtype.val
    (PreconnectedSpace.constant inferInstance (hτ.subtype_mk hmem) (x := a) (y := b))

omit [CompactSpace M] in
/-- The open copies of a witness surface at the two ends of its band are injective on fundamental
groups in the band complement. -/
theorem isPi1Injective_ends_of_isWitness (hor : Canon.IsOrientableManifold 3 M)
    (C : Canon.TwoSidedCut M) (hconn : IsConnected C.surface)
    (hw : Manifold3.IsTopologicalHaken.IsWitness C.surface) :
    Manifold3.IsPi1Injective {q : ↥(C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ |
      (q : M) ∈ C.collar '' (univ ×ˢ {-1, 1}) \ Canon.manifoldBoundary 3 M} := by
  have hM := hor.1
  have := hM.t2Space
  obtain ⟨hMt, hS2, -, hScl, -⟩ := id hw.2.2
  have hP := hw.2.1.isProperlyEmbeddedSurface hMt hS2 hScl
  have hfootiff : ∀ (s : C.surface) (t : ℝ),
      C.collar (s, t) ∈ manifoldBoundary 3 M ↔ (s : M) ∈ manifoldBoundary 3 M := fun s t =>
    (collar_mem_boundary_iff C hw.1 s t).trans (hP.mem_boundary_iff s)
  let eC := C.isOpenEmbedding.isEmbedding.toHomeomorph
  set Z := (C.collar '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ
  set G : Set Z := {q | (q : M) ∈ C.collar '' (univ ×ˢ {-1, 1}) \ manifoldBoundary 3 M}
  let κ : C(G, C.surface × ℝ) := ⟨fun q => eC.symm ⟨q.1.1, image_subset_range _ _ q.2.1⟩,
    eC.symm.continuous.comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)⟩
  have hκ : ∀ q : G, C.collar (κ q) = q.1.1 := fun q =>
    congrArg Subtype.val (eC.apply_symm_apply ⟨q.1.1, image_subset_range _ _ q.2.1⟩)
  have hκ2 : ∀ q : G, (κ q).2 ∈ ({-1, 1} : Set ℝ) := fun q => by
    obtain ⟨p, hp, hpq⟩ := q.2.1
    rw [C.isOpenEmbedding.injective ((hκ q).trans hpq.symm)]
    exact hp.2
  let r : C(G, manifoldInterior 2 C.surface) := ⟨fun q => ⟨(κ q).1, not_not.1 fun h =>
      q.2.2 (hκ q ▸ (hfootiff _ _).2 ((hP.mem_boundary_iff _).1 h))⟩,
    (continuous_fst.comp κ.continuous).subtype_mk _⟩
  intro x
  have hτx := hκ2 x
  have hback : ∀ s : manifoldInterior 2 C.surface, C.collar (s.1, (κ x).2) ∈ Z := by
    rintro s ⟨p, hp, hps⟩
    rw [C.isOpenEmbedding.injective hps] at hp
    have hp2 : (κ x).2 ∈ Ioo (-1 : ℝ) 1 := hp.2
    rcases hτx with h | h <;> rw [mem_Ioo, h] at hp2 <;> linarith [hp2.1, hp2.2]
  let back : C(manifoldInterior 2 C.surface, G) := ⟨fun s => ⟨⟨_, hback s⟩,
      ⟨(s.1, (κ x).2), ⟨mem_univ _, hτx⟩, rfl⟩,
      fun h => (hP.mem_boundary_iff _).2 ((hfootiff _ _).1 h) s.2⟩,
    ((C.isOpenEmbedding.continuous.comp
      ((continuous_subtype_val).prodMk continuous_const)).subtype_mk _).subtype_mk _⟩
  have hσr : ∀ q : G, (κ q).2 = (κ x).2 → back (r q) = q := fun q hq => by
    refine Subtype.ext (Subtype.ext ?_)
    show C.collar ((κ q).1, (κ x).2) = _
    rw [← hq]
    exact hκ q
  have hr : Injective (FundamentalGroup.map r x) := by
    refine (fundamentalGroup_map_injective_iff _ _).2 fun u hu => ?_
    induction u using Path.Homotopic.Quotient.ind with | mk p => ?_
    have : PreconnectedSpace I := inferInstance
    have hp : ∀ t, back (r (p t)) = p t := fun t => hσr _ <|
      (eq_of_mem_pair (τ := fun t => (κ (p t)).2) (by fun_prop) (fun t => hκ2 _) t 0).trans
        (by simp)
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.eq] at hu
    rw [← Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.eq]
    have h := (hu.map back).pathCast (hσr x rfl).symm (hσr x rfl).symm
    convert h using 1 <;> ext t <;> simp [hp t, hσr x rfl]
  let j : C(manifoldInterior 2 C.surface, C.surface) := ⟨Subtype.val, continuous_subtype_val⟩
  let i : C(C.surface, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let w : C(Z, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let v : C(G, Z) := ⟨Subtype.val, continuous_subtype_val⟩
  refine fundamentalGroup_map_injective_of_comp (g := w) ?_
  have hf : Injective (FundamentalGroup.map ((i.comp j).comp r) x) := fun a b hab => by
    simp only [fundamentalGroup_map_comp_apply] at hab
    exact hr (hP.isSurface.interior_map_injective _
      ((hw.2.2.toOther hw.2.1 hconn).isPi1Injective _ hab))
  refine fundamentalGroup_map_injective_of_homotopic (f := (i.comp j).comp r) ?_ hf
  exact ⟨{ toFun := fun p => C.collar ((κ p.2).1, (p.1 : ℝ) * (κ p.2).2)
           continuous_toFun := C.isOpenEmbedding.continuous.comp (by fun_prop)
           map_zero_left := fun q => by simp [C.collar_zero, i, j, r]
           map_one_left := fun q => by simp [hκ, w] }⟩

/-- No component of the old boundary off the band of a witness surface is a disc. -/
theorem isEmpty_disc_component_of_isWitness (hor : Canon.IsOrientableManifold 3 M)
    (hirr : Manifold3.IsIrreducible M) (C : Canon.TwoSidedCut M) (hconn : IsConnected C.surface)
    (hw : Manifold3.IsTopologicalHaken.IsWitness C.surface)
    (y : ↥(Canon.manifoldBoundary 3 M \ C.collar '' (univ ×ˢ Ioo (-1) 1))) :
    IsEmpty (connectedComponent y ≃ₜ closedBall (0 : ℂ) 1) := by
  have hM := hor.1
  have := hM.t2Space
  obtain ⟨hMt, hS2, -, hScl, -⟩ := id hw.2.2
  have hP := hw.2.1.isProperlyEmbeddedSurface hMt hS2 hScl
  have hfootiff : ∀ (s : C.surface) (t : ℝ),
      C.collar (s, t) ∈ manifoldBoundary 3 M ↔ (s : M) ∈ manifoldBoundary 3 M := fun s t =>
    (collar_mem_boundary_iff C hw.1 s t).trans (hP.mem_boundary_iff s)
  let eC := C.isOpenEmbedding.isEmbedding.toHomeomorph
  refine ⟨fun φ => ?_⟩
  let T := manifoldBoundary 3 M
  let e := Complex.closedBallHomeomorphEuclidean
  let inc : C(connectedComponent y, T) :=
    (ContinuousMap.inclusion sdiff_subset).comp ⟨Subtype.val, continuous_subtype_val⟩
  let g : planeDisc → T := fun p => inc (φ.symm (e.symm p))
  have hg : IsEmbedding g := (((IsEmbedding.inclusion sdiff_subset).comp IsEmbedding.subtypeVal)
    ).comp (φ.symm.isEmbedding.comp e.symm.isEmbedding)
  let pt : C(Circle, T) := inc.comp ((φ.symm : C(closedBall (0 : ℂ) 1, connectedComponent y)).comp
    Circle.toClosedBall)
  have hpt : ∀ u, pt u = g (e (Circle.toClosedBall u)) := fun u => by simp [g, pt]
  have hB : IsClosed (C.collar '' (univ ×ˢ Icc (-1 : ℝ) 1)) := by
    have : CompactSpace C.surface := isCompact_iff_compactSpace.1 C.isCompact
    exact ((isCompact_univ.prod isCompact_Icc).image C.isOpenEmbedding.continuous).isClosed
  have hsur : IsTopologicalManifoldWithBoundary 2 T :=
    hM.isTopologicalManifoldWithBoundary_boundary (m := 0)
  have hint : ∀ a : T, a ∈ manifoldInterior 2 T := fun a =>
    hM.manifoldInterior_boundary_eq_univ ▸ mem_univ a
  have := hsur.locallyPathConnectedSpace
  have hband : ∀ u, (pt u : M) ∈ C.collar '' (univ ×ˢ Icc (-1 : ℝ) 1) := fun u => by
    by_contra hu
    set O : Set T := Subtype.val ⁻¹' (C.collar '' (univ ×ˢ Icc (-1 : ℝ) 1))ᶜ
    have hO : IsOpen O := hB.isOpen_compl.preimage continuous_subtype_val
    set U := connectedComponentIn O (pt u)
    have hUA : ∀ q ∈ U, (q : M) ∈ T \ C.collar '' (univ ×ˢ Ioo (-1 : ℝ) 1) := fun q hq =>
      ⟨q.2, fun h =>
      connectedComponentIn_subset O _ hq
        (image_mono (prod_mono subset_rfl Ioo_subset_Icc_self) h)⟩
    have hUg : U ⊆ range g := fun q hq => by
      have hpre : IsPreconnected (Set.inclusion (sdiff_subset : T \ C.collar ''
          (univ ×ˢ Ioo (-1 : ℝ) 1) ⊆ T) ⁻¹' U) := by
        refine (IsEmbedding.inclusion sdiff_subset).isInducing.isPreconnected_image.1 ?_
        rw [image_preimage_eq_of_subset fun q hq => ⟨⟨q, hUA q hq⟩, rfl⟩]
        exact isPreconnected_connectedComponentIn
      have hy := hpre.subset_connectedComponent
        (x := (φ.symm (Circle.toClosedBall u)).1) (mem_connectedComponentIn hu)
        (show (⟨q, hUA q hq⟩ : ↥(T \ C.collar '' (univ ×ˢ Ioo (-1 : ℝ) 1))) ∈ _ from hq)
      rw [← connectedComponent_eq (φ.symm (Circle.toClosedBall u)).2] at hy
      exact ⟨e (φ ⟨⟨q, hUA q hq⟩, hy⟩), by simp [g, inc]; rfl⟩
    have hmem : pt u ∈ interior (range g) :=
      interior_maximal hUg hO.connectedComponentIn (mem_connectedComponentIn hu)
    rw [hpt] at hmem
    have := norm_lt_one_of_mem_interior_range hint hg hmem
    simp [e, Complex.norm_closedBallHomeomorphEuclidean, Circle.toClosedBall,
      Circle.norm_coe] at this
  let κ : C(Circle, C.surface × ℝ) := ⟨fun u => eC.symm ⟨_, image_subset_range _ _ (hband u)⟩,
    eC.symm.continuous.comp ((continuous_subtype_val.comp pt.continuous).subtype_mk _)⟩
  have hκ : ∀ u, C.collar (κ u) = pt u := fun u =>
    congrArg Subtype.val (eC.apply_symm_apply ⟨_, image_subset_range _ _ (hband u)⟩)
  have hκ2 : ∀ u, (κ u).2 ∈ ({-1, 1} : Set ℝ) := fun u => by
    obtain ⟨p, hp, hpu⟩ := hband u
    have hout : (κ u).2 ∉ Ioo (-1 : ℝ) 1 := fun h =>
      ((φ.symm (Circle.toClosedBall u)).1).2.2 ⟨κ u, ⟨mem_univ _, h⟩, hκ u⟩
    rw [C.isOpenEmbedding.injective ((hκ u).trans hpu.symm)] at hout ⊢
    by_contra h
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at h
    exact hout ⟨hp.2.1.lt_of_ne' h.1, hp.2.2.lt_of_ne h.2⟩
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have hfoot : ∀ u, ((κ u).1 : M) ∈ T := fun u =>
    (hfootiff _ (κ u).2).1 ((hκ u).symm ▸ (pt u).2)
  let c : C(Circle, T) := ⟨fun u => ⟨(κ u).1, hfoot u⟩,
    (continuous_subtype_val.comp (continuous_fst.comp κ.continuous)).subtype_mk _⟩
  have hc : Injective c := fun u v h => by
    have h1 : (κ u).1 = (κ v).1 := Subtype.ext (congrArg (fun z : T => (z : M)) h)
    have h2 : κ u = κ v :=
      Prod.ext h1 (eq_of_mem_pair (τ := fun u => (κ u).2) (by fun_prop) hκ2 u v)
    have h3 : pt u = pt v := Subtype.ext (by rw [← hκ, ← hκ, h2])
    rw [hpt, hpt] at h3
    exact Subtype.ext (congrArg (fun p : closedBall (0 : ℂ) 1 => (p : ℂ))
      (e.injective (hg.injective h3)))
  have hhom : c.Homotopic pt :=
    ⟨{ toFun := fun p => ⟨C.collar ((κ p.2).1, (p.1 : ℝ) * (κ p.2).2),
          (hfootiff _ _).2 (hfoot p.2)⟩
       continuous_toFun := (C.isOpenEmbedding.continuous.comp (by fun_prop)).subtype_mk _
       map_zero_left := fun u => Subtype.ext (by simp [C.collar_zero, c])
       map_one_left := fun u => Subtype.ext (by simp [hκ]) }⟩
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace (nonempty_closedBall.2 zero_le_one)
  have hpt0 : pt.Nullhomotopic :=
    (((id_nullhomotopic _).comp_right (inc.comp
      (φ.symm : C(closedBall (0 : ℂ) 1, connectedComponent y)))).comp_left Circle.toClosedBall)
  obtain ⟨a, ha⟩ := hpt0
  exact not_nullhomotopic_rim hM hirr hconn hw c hc (fun u => (κ u).1.2) ⟨a, hhom.trans ha⟩

/-- **The faces left by a witness surface**: the open copies of the surface are injective and no
component of the old boundary off the band is a disc. -/
theorem faces_of_isWitness (hor : Canon.IsOrientableManifold 3 M)
    (hirr : Manifold3.IsIrreducible M) (C : Canon.TwoSidedCut M) (hconn : IsConnected C.surface)
    (hw : Manifold3.IsTopologicalHaken.IsWitness C.surface) :
    Manifold3.IsPi1Injective {q : ↥(C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ |
        (q : M) ∈ C.collar '' (univ ×ˢ {-1, 1}) \ Canon.manifoldBoundary 3 M} ∧
      ∀ y : ↥(Canon.manifoldBoundary 3 M \ C.collar '' (univ ×ˢ Ioo (-1) 1)),
        IsEmpty (connectedComponent y ≃ₜ closedBall (0 : ℂ) 1) :=
  ⟨isPi1Injective_ends_of_isWitness hor C hconn hw,
    isEmpty_disc_component_of_isWitness hor hirr C hconn hw⟩

end NormalSurfaces.Haken.Hierarchy
