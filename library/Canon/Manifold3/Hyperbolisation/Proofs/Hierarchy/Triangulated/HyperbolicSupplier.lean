/-
A normal cut has hyperbolic surfaces.
-/
import Canon.Bridge.Proofs.Manifold3.AnnularSurgery.RimCircles
import Canon.Bridge.Proofs.Manifold3.EssentialRim
import Canon.Bridge.Proofs.Manifold3.Lifted.AnnulusStrip
import Canon.Lemmas.TopManifold.Corner
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.HyperbolicInput
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerInvariant

/-!
# The supplier of the hyperbolicity of a normal cut

Only a disc or an annulus with its rim in the cusp part could fail to be hyperbolic.  The rim of
such a disc would be null in the cusp part, hence would bound a disc of the boundary.  The core of
such an annulus would keep two lifted cusp components at one lifted surface, hence one by
malnormality, and the lifted surface would meet it twice.

## Main results

* `Manifold3.Hyperbolisation.boundsDiscIn_of_rim_subset`: an essential disc leaves the cusps.
* `Manifold3.Hyperbolisation.not_isCyclic_of_rim_subset`: no annulus either.
* `Manifold3.Hyperbolisation.exists_hyperbolicPoints_of_malnormal`
-/

noncomputable section

open Set Metric Function Topology TopManifold
open scoped Pointwise unitInterval Real

namespace Manifold3.Hyperbolisation

variable {E : Type} [NormedAddCommGroup E] {A S C : Set E}

/-- The rim of a disc witness lies in no π₁-injective part of the boundary, unless it bounds a
disc there. -/
theorem boundsDiscIn_of_rim_subset (hA : IsTopologicalManifold 3 A)
    (hw : IsTopologicalHaken.IsWitness (Subtype.val ⁻¹' S : Set A))
    (ψ : (Subtype.val ⁻¹' S : Set A) ≃ₜ closedBall (0 : ℂ) 1)
    (hCA : C ⊆ setBoundary A) (hinjC : IsPi1Injective (Subtype.val ⁻¹' C : Set A))
    (hsub : S ∩ setBoundary A ⊆ C) :
    Canon.BoundsDiscIn (boundary 3 A) ((Subtype.val ⁻¹' S : Set A) ∩ boundary 3 A) := by
  classical
  set S₁ : Set A := Subtype.val ⁻¹' S
  have hrim : ∀ w : closedBall (0 : ℂ) 1, (ψ.symm w : A) ∈ boundary 3 A ↔ ‖(w : ℂ)‖ = 1 := by
    intro w
    rw [← hw.1.mem_boundary_subtype_iff (ψ.symm w), ← TopManifold.image_boundary ψ.symm,
      ψ.symm.injective.mem_set_image, boundary_complexClosedBall]
    rfl
  obtain ⟨g, hg, hgC, hgd⟩ := hinjC.exists_extension (fun w => (ψ.symm w : A))
    (continuous_subtype_val.comp ψ.symm.continuous) fun w h =>
      show ((ψ.symm w : A) : E) ∈ C from hsub ⟨(ψ.symm w).2, _, (hrim w).2 h, rfl⟩
  have hgb : ∀ w, g w ∈ boundary 3 A := fun w => by
    obtain ⟨y, hy, hyg⟩ := hCA (hgC ⟨w, rfl⟩)
    exact Subtype.ext hyg ▸ hy
  have h1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  let F : ℂ → boundary 3 A := fun z =>
    if hz : z ∈ closedBall (0 : ℂ) 1 then ⟨g ⟨z, hz⟩, hgb _⟩ else ⟨g ⟨1, h1⟩, hgb _⟩
  have hF : ContinuousOn F (closedBall 0 1) := continuousOn_iff_continuous_domRestrict.2
    ((hg.subtype_mk fun w => hgb w).congr fun w => by
      simp only [domRestrict_apply, F]
      rw [dif_pos w.2])
  have hFs : ∀ z ∈ sphere (0 : ℂ) 1, ∃ h : z ∈ closedBall (0 : ℂ) 1,
      (F z : A) = ψ.symm ⟨z, h⟩ := fun z hz => ⟨sphere_subset_closedBall hz, by
    simp only [F, dif_pos (sphere_subset_closedBall hz)]
    exact hgd _ (mem_sphere_zero_iff_norm.1 hz)⟩
  have hX : Canon.HasPlaneCharts (boundary 3 A) := by
    rw [boundary_eq_other_of_other hA.toOther]
    exact Canon.DehnLemma.hasPlaneCharts_manifoldBoundary hA.toOther
  obtain ⟨D, hD, hDs⟩ := Canon.exists_isDiscMap_of_injOn_sphere hX hF fun u hu v hv h => by
    obtain ⟨_, hu'⟩ := hFs u hu
    obtain ⟨_, hv'⟩ := hFs v hv
    exact congrArg Subtype.val (ψ.symm.injective (Subtype.ext
      (hu'.symm.trans ((congrArg Subtype.val h).trans hv'))))
  let L := Complex.orthonormalBasisOneI.repr
  have hL : ∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, L.symm p ∈ closedBall (0 : ℂ) 1 :=
    fun p => mem_closedBall_zero_iff.2 (by simpa using mem_closedBall_zero_iff.1 p.2)
  let f : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → A := fun p => (D (L.symm p) : A)
  have hfc : Continuous f := continuous_subtype_val.comp
    (hD.continuousOn.comp_continuous (L.symm.continuous.comp continuous_subtype_val) hL)
  refine ⟨f, (hfc.isClosedEmbedding fun p q h => Subtype.ext (L.symm.injective
    (hD.injOn (hL p) (hL q) (Subtype.ext h)))).isEmbedding,
    range_subset_iff.2 fun p => (D _).2, ?_⟩
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨z, hz, hzD⟩ := hDs.le (mem_image_of_mem D
      (show L.symm p ∈ sphere (0 : ℂ) 1 by simpa using hp))
    obtain ⟨h, hz'⟩ := hFs z hz
    refine ⟨?_, (D _).2⟩
    show (D (L.symm p) : A) ∈ S₁
    rw [← hzD, hz']
    exact (ψ.symm _).2
  · rintro ⟨hyS, hyb⟩
    have hy : ‖(ψ ⟨y, hyS⟩ : ℂ)‖ = 1 := (hrim _).1 (by rwa [ψ.symm_apply_apply])
    obtain ⟨h, hz'⟩ := hFs _ (mem_sphere_zero_iff_norm.2 hy)
    obtain ⟨w, hw, hwD⟩ := hDs.ge (mem_image_of_mem F (mem_sphere_zero_iff_norm.2 hy))
    refine ⟨⟨L w, by simpa using sphere_subset_closedBall hw⟩, by simpa using hw, ?_⟩
    show (D (L.symm (L w)) : A) = y
    rw [L.symm_apply_apply, hwD, hz', show (⟨_, h⟩ : closedBall (0 : ℂ) 1) = ψ ⟨y, hyS⟩ from
      Subtype.ext rfl, ψ.symm_apply_apply]

/-- The core of a π₁-injective annulus cannot keep two cusp components that the lifted annulus
meets once. -/
private theorem false_of_annulus (hA : IsTopologicalManifold 3 A) {W : Type} [TopologicalSpace W]
    {p : W → A} (hp : Canon.IsUniversalCover p)
    (hw : IsTopologicalHaken.IsWitness (Subtype.val ⁻¹' S : Set A))
    (hinj : Canon.IsPi1Injective (Subtype.val ⁻¹' S : Set A))
    (e : Circle × I ≃ₜ (Subtype.val ⁻¹' S : Set A)) (hCA : C ⊆ setBoundary A)
    (hmal : IsMalnormalCusp A C)
    (honce : ∀ u v : W, IsPreconnected (connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)) u ∩
      connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' C)) v))
    (hsub : S ∩ setBoundary A ⊆ C) : False := by
  set S₁ : Set A := Subtype.val ⁻¹' S
  set C₁ : Set A := Subtype.val ⁻¹' C
  have cov := hp.isCoveringMap
  have := hA.toOther.locallyPathConnectedSpace
  let F : C(ℝ × I, A) := ⟨fun x => e (Circle.exp x.1, x.2), by fun_prop⟩
  obtain ⟨G, δ, hδ1, hGp, hshift⟩ : ∃ (G : C(ℝ × I, W)) (δ : Canon.deckTransformations p),
      δ ≠ 1 ∧ (∀ x, p (G x) = F x) ∧ ∀ x, δ • G x = G (x.1 + 2 * π, x.2) := by
    refine hp.exists_strip ⟨fun x => (e x : A), by fun_prop⟩ fun a b hab => ?_
    induction a using Path.Homotopic.Quotient.ind with | mk la => ?_
    induction b using Path.Homotopic.Quotient.ind with | mk lb => ?_
    have h1 : (la.map e.continuous).Homotopic (lb.map e.continuous) :=
      Path.Homotopic.Quotient.eq.1 (@hinj (e (1, 0))
        (FundamentalGroup.fromPath ⟦la.map e.continuous⟧)
        (FundamentalGroup.fromPath ⟦lb.map e.continuous⟧) hab)
    have h2 := (h1.map (e.symm : C(S₁, Circle × I))).pathCast
      (e.symm_apply_apply (1, 0)).symm (e.symm_apply_apply (1, 0)).symm
    refine Path.Homotopic.Quotient.eq.2 ?_
    convert h2 using 1 <;> exact Path.ext (funext fun t => (e.symm_apply_apply _).symm)
  -- the component of the surface, and the two cusp components at its rim
  have hkeep : ∀ {B : Set A} {x : ℝ × I}, (∀ t, F (t, x.2) ∈ B) →
      δ • connectedComponentIn (p ⁻¹' B) (G x) = connectedComponentIn (p ⁻¹' B) (G x) := by
    intro B x hB
    have hline : range (fun t => G (t, x.2)) ⊆ connectedComponentIn (p ⁻¹' B) (G x) :=
      (isPreconnected_range (by fun_prop)).subset_connectedComponentIn ⟨x.1, rfl⟩
        (range_subset_iff.2 fun t => show p (G (t, x.2)) ∈ B from (hGp _).symm ▸ hB t)
    have hpre : δ.1 '' (p ⁻¹' B) = p ⁻¹' B := by
      rw [δ.1.image_eq_preimage_symm]
      ext y
      have := δ.2 (δ.1.symm y)
      rw [δ.1.apply_symm_apply] at this
      simp only [mem_preimage, ← this]
    refine (δ.1.image_connectedComponentIn
      (show p (G x) ∈ B from (hGp x).symm ▸ hB x.1)).trans ?_
    rw [hpre]
    exact (connectedComponentIn_eq (hline ⟨x.1 + 2 * π, (hshift x).symm⟩)).symm
  have hend : ∀ x : ℝ × I, (x.2 = 0 ∨ x.2 = 1) → F x ∈ C₁ := fun x hx => by
    refine hsub ⟨(e _).2, _, (hw.1.mem_boundary_subtype_iff (e _)).1 ?_, rfl⟩
    rw [← TopManifold.image_boundary e, e.injective.mem_set_image,
      boundary_circle_prod_unitInterval]
    exact hx
  have hQ := hmal W p hp δ hδ1 (G (0, 0)) (G (0, 1)) ((hGp _).symm ▸ hend _ (.inl rfl))
    ((hGp _).symm ▸ hend _ (.inr rfl)) (hkeep fun t => hend (t, 0) (.inl rfl))
    (hkeep fun t => hend (t, 1) (.inr rfl))
  set P := connectedComponentIn (p ⁻¹' S₁) (G (0, 0)) ∩
    connectedComponentIn (p ⁻¹' C₁) (G (0, 0))
  have hP : ∀ s : I, (s = 0 ∨ s = 1) → G (0, s) ∈ P := fun s hs => by
    refine ⟨(isPreconnected_range G.continuous).subset_connectedComponentIn ⟨_, rfl⟩
      (range_subset_iff.2 fun x => show p (G x) ∈ S₁ from (hGp x).symm ▸ (e _).2) ⟨_, rfl⟩, ?_⟩
    have hmem : G (0, s) ∈ p ⁻¹' C₁ := show p (G (0, s)) ∈ C₁ from (hGp _).symm ▸ hend _ hs
    rcases hs with rfl | rfl
    · exact mem_connectedComponentIn hmem
    · exact hQ ▸ mem_connectedComponentIn hmem
  let π₂ : P → ℝ := fun w =>
    ((e.symm ⟨p w, show p w ∈ S₁ from (connectedComponentIn_subset _ _ w.2.1 :)⟩).2 : ℝ)
  have hπ : Continuous π₂ := continuous_subtype_val.comp (continuous_snd.comp
    (e.symm.continuous.comp ((cov.continuous.comp continuous_subtype_val).subtype_mk _)))
  have hval : ∀ w, π₂ w = 0 ∨ π₂ w = 1 := fun w => by
    have hb : e.symm ⟨p w, show p w ∈ S₁ from (connectedComponentIn_subset _ _ w.2.1 :)⟩ ∈
        boundary 2 (Circle × I) := by
      rw [← TopManifold.image_boundary e.symm, e.symm.injective.mem_set_image,
        hw.1.mem_boundary_subtype_iff]
      obtain ⟨y, hy, hyp⟩ := hCA (show (p w : E) ∈ C from (connectedComponentIn_subset _ _ w.2.2 :))
      exact Subtype.ext hyp ▸ hy
    rw [boundary_circle_prod_unitInterval] at hb
    rcases hb with h | h <;> simp [π₂, h]
  have : PreconnectedSpace P := isPreconnected_iff_preconnectedSpace.1 (honce _ _)
  have hG2 : ∀ s hs, π₂ ⟨G (0, s), hP s hs⟩ = (s : ℝ) := fun s hs => by
    simp [π₂, hGp, F]
  obtain ⟨w, hw'⟩ := (isPreconnected_range hπ).ordConnected.out
    ⟨_, hG2 0 (.inl rfl)⟩ ⟨_, hG2 1 (.inr rfl)⟩ (show (1 / 2 : ℝ) ∈ Icc _ _ by norm_num)
  rcases hval w with h | h <;> rw [h] at hw' <;> norm_num at hw'

variable [NormedSpace ℝ E] {L P H : Set E}

/-- A band surface with its rim in the cusp part has a group that is not cyclic, if its rim bounds
no disc and it meets every lifted component of a malnormal injective cusp part once. -/
theorem not_isCyclic_of_rim_subset (h : IsTowerLevel A C L P)
    (hor : Canon.IsOrientableManifold 3 A) (hb : IsPolyhedralBand A S H)
    {x : (Subtype.val ⁻¹' S : Set A)} (hxb : (x : A) ∈ boundary 3 A)
    (hinjC : IsPi1Injective (Subtype.val ⁻¹' C : Set A)) (hmal : IsMalnormalCusp A C)
    {W : Type} [TopologicalSpace W] {p : W → A} (hp : Canon.IsUniversalCover p)
    (honce : ∀ u v : W, IsPreconnected (connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)) u ∩
      connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' C)) v))
    (hdisc : ¬ Canon.BoundsDiscIn (boundary 3 A)
      ((Subtype.val ⁻¹' S : Set A) ∩ boundary 3 A))
    (hsub : S ∩ setBoundary A ⊆ C) : ¬ IsCyclic (FundamentalGroup _ x) := by
  intro hcyc
  have hA : IsCompact A := Canon.GluingSpines.isCompact_of_isCompactPolyhedron h.isCompactPolyhedron
  have hSA : S ⊆ A := hb.surface_subset.trans hb.subset
  have hM := h.isManifold
  obtain ⟨c, hc, -, -⟩ := hb.exists_collar
  let S₁ : Set A := Subtype.val ⁻¹' S
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA
  have : CompactSpace S₁ := isCompact_iff_compactSpace.1 hb.witness.2.2.2.2.2.1.isCompact
  have : ConnectedSpace S₁ := by
    refine isConnected_iff_connectedSpace.1 ⟨⟨x, x.2⟩,
      IsInducing.subtypeVal.isPreconnected_image.1 ?_⟩
    rw [Subtype.image_preimage_coe, inter_eq_right.2 hSA]
    exact hb.isConnected.isPreconnected
  have hSm : IsTopologicalManifold 2 S₁ := hb.witness.2.2.2.1
  have := hSm.toOther.locallyPathConnectedSpace
  have : PathConnectedSpace S₁ := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  have hSb : (Canon.manifoldBoundary 2 S₁).Nonempty := ⟨x, by
    rw [← boundary_eq_other_of_other hSm.toOther]
    exact (hb.witness.1.mem_boundary_subtype_iff x).2 hxb⟩
  rcases subsingleton_or_nontrivial (FundamentalGroup S₁ x) with h1 | h1
  · have : SimplyConnectedSpace S₁ := by
      refine simply_connected_iff_loops_nullhomotopic.2 ⟨inferInstance, fun y γ => ?_⟩
      have : Subsingleton (FundamentalGroup S₁ y) :=
        (FundamentalGroup.fundamentalGroupMulEquivOfPath
          (PathConnectedSpace.somePath x y)).toEquiv.symm.subsingleton
      exact Path.Homotopic.Quotient.eq.1
        (Subsingleton.elim (FundamentalGroup.fromPath ⟦γ⟧)
          (FundamentalGroup.fromPath ⟦Path.refl y⟧))
    obtain ⟨ψ⟩ := Canon.nonempty_homeomorph_closedBall_of_simplyConnected hSm.toOther hSb
    exact hdisc (boundsDiscIn_of_rim_subset hM hb.witness ψ h.cusp_subset hinjC hsub)
  · obtain ⟨g, hg⟩ := hcyc.exists_generator
    obtain ⟨e⟩ := (Canon.isOrientableManifold_two_of_prod_real hSm.toOther
      (hor.of_isOpenEmbedding hc)).nonempty_homeomorph_annulus_of_commute hSb
        (x := x) fun a b => by
        obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg a)
        obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg b)
        exact (Commute.zpow_zpow_self g i j).eq
    exact false_of_annulus hM hp hb.witness
      (NormalSurfaces.Haken.Hierarchy.isPi1Injective_of_isWitness hM hb.witness) e
      h.cusp_subset hmal honce hsub

/-- **Normal cuts are hyperbolic.** A band surface whose rim bounds no disc, and that meets every
lifted component of a malnormal injective cusp part once, has the patterned points of a normal
cut. -/
theorem exists_hyperbolicPoints_of_malnormal (h : IsTowerLevel A C L P)
    (hor : Canon.IsOrientableManifold 3 A) (hb : IsPolyhedralBand A S H)
    (hrim : ((Subtype.val ⁻¹' S : Set A) ∩ boundary 3 A).Nonempty)
    (hinjC : IsPi1Injective (Subtype.val ⁻¹' C : Set A)) (hmal : IsMalnormalCusp A C)
    (honce : ∀ (W : Type) [TopologicalSpace W] (p : W → A), Canon.IsUniversalCover p →
      ∀ u v : W, IsPreconnected (connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)) u ∩
        connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' C)) v))
    (hdisc : ¬ Canon.BoundsDiscIn (boundary 3 A)
      ((Subtype.val ⁻¹' S : Set A) ∩ boundary 3 A)) :
    ∃ V : Set E, V.Finite ∧ V ⊆ S ∩ outerBoundary A C ∧
      ∀ (W : Type) [TopologicalSpace W] (p : W → A), Canon.IsUniversalCover p →
        ∀ e : W, (p e : E) ∈ S →
          let Q := connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)) e
          (∃ a b : Canon.deckTransformations p, a • Q = Q ∧ b • Q = Q ∧
            ∀ m n : ℕ, m ≠ 0 → n ≠ 0 → ¬ Commute (a ^ m) (b ^ n)) ∨
          3 ≤ (Q ∩ p ⁻¹' (Subtype.val ⁻¹' V)).encard := by
  have hA : IsCompact A := Canon.GluingSpines.isCompact_of_isCompactPolyhedron h.isCompactPolyhedron
  have hC : IsClosed C := (Canon.GluingSpines.isCompact_of_isCompactPolyhedron h.cusp).isClosed
  have hSA : S ⊆ A := hb.surface_subset.trans hb.subset
  have hM := h.isManifold
  by_cases hsub : S ∩ setBoundary A ⊆ C
  swap
  · exact exists_hyperbolicPoints hM hSA hb.witness hb.isConnected hC (.inl hsub)
  obtain ⟨c, hc, -, -⟩ := hb.exists_collar
  obtain ⟨x, hx, hxb⟩ := hrim
  let x₁ : (Subtype.val ⁻¹' S : Set A) := ⟨x, hx⟩
  by_cases hcyc : IsCyclic (FundamentalGroup _ x₁)
  swap
  · exact exists_hyperbolicPoints_of_not_isCyclic hor hSA hb.witness hb.isConnected hC hA c hc
      ⟨x, hx, x, hxb, rfl⟩ hcyc
  exact ⟨∅, finite_empty, empty_subset _, fun W _ p hp _ _ => (not_isCyclic_of_rim_subset h hor hb
    hxb hinjC hmal hp (honce W p hp) hdisc hsub hcyc).elim⟩

end Manifold3.Hyperbolisation

end
