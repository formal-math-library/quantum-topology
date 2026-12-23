import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SideManifold
import Canon.Other.Proofs.Lemmas.Manifold.LocalAgreement
import Canon.Other.Proofs.Lemmas.Manifold.Open.EuclideanSubset
import Canon.Other.Proofs.Lemmas.Manifold.OpensDifferential
import Canon.Other.Proofs.Lemmas.Manifold.Regular.Pair
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BorderedEuler
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.AdaptedFlows
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.BoundarySurface

/-!
# Bordered parts of the edge of a side

A compact connected part of the edge of a side in an orientable three-manifold that is cut out
near each point of its border by a transversal function is an orientable surface with this border
as boundary. So it has Euler characteristic `2 - 2g` less the number of border circles for some
genus `g`.

## Main results

* `Canon.Chartwise.IsCompactSide.isOrientableManifold_edgeComponent`
* `Canon.isTopologicalManifoldWithBoundary_borderedLevel`
* `Canon.exists_genus_borderedLevel`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

/-- The components of the points of a set are as many as the components of the set. -/
theorem ncard_image_connectedComponentIn {X : Type*} [TopologicalSpace X] (B : Set X) :
    (connectedComponentIn B '' B).ncard = Nat.card (ConnectedComponents B) := by
  have hsub : ∀ x : B, connectedComponentIn B (x : X) = Subtype.val '' connectedComponent x :=
    fun x => connectedComponentIn_eq_image x.2
  let f : ConnectedComponents B → connectedComponentIn B '' B :=
    Quotient.lift (fun x : B => ⟨connectedComponentIn B (x : X), mem_image_of_mem _ x.2⟩)
      fun x y (hxy : connectedComponent x = connectedComponent y) => Subtype.ext <| (hsub x).trans
        ((congrArg (Subtype.val '' ·) hxy).trans (hsub y).symm)
  rw [← Nat.card_coe_set_eq, Nat.card_eq_of_bijective f ⟨?_, ?_⟩]
  · rintro ⟨x⟩ ⟨y⟩ h
    have h' : connectedComponentIn B (x : X) = connectedComponentIn B (y : X) :=
      congrArg Subtype.val h
    rw [hsub, hsub, (image_injective.2 Subtype.val_injective).eq_iff] at h'
    exact ConnectedComponents.coe_eq_coe.2 h'
  · rintro ⟨_, x, hx, rfl⟩
    exact ⟨ConnectedComponents.mk ⟨x, hx⟩, rfl⟩

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {h : N → ℝ} {X B : Set N}

/-- Where a function is transversal in an open set, the part of the level there on which it is
not negative is a surface with boundary, its zeros. -/
theorem isTopologicalManifoldWithBoundary_halfLevel_inter {g : N → ℝ}
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) {V : Set N} (hV : IsOpen V)
    (htr : ∀ x ∈ V, h x = 0 → g x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, g y)) x)) :
    IsTopologicalManifoldWithBoundary 2 {x | x ∈ V ∧ h x = 0 ∧ 0 ≤ g x} ∧
      manifoldBoundary 2 {x | x ∈ V ∧ h x = 0 ∧ 0 ≤ g x} =
        {x : {x | x ∈ V ∧ h x = 0 ∧ 0 ≤ g x} | g x = 0} := by
  let U : TopologicalSpace.Opens N := ⟨V, hV⟩
  have hd : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : N → W) (x : U),
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, W) f x →
      mfderiv (𝓡 3) 𝓘(ℝ, W) (fun y : U => f y) x = mfderiv (𝓡 3) 𝓘(ℝ, W) f x := by
    intro W _ _ f x hf
    rw [show (fun y : U => f y) = f ∘ Subtype.val from rfl,
      mfderiv_comp x hf (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)),
      mfderiv_subtypeVal_opens]
    exact ContinuousLinearMap.comp_id _
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  have : LocallyCompactSpace U := hV.locallyCompactSpace
  have : SigmaCompactSpace U := inferInstance
  obtain ⟨hM, hB⟩ := isTopologicalManifoldWithBoundary_halfLevel (hh.comp contMDiff_subtype_val)
    (hg.comp contMDiff_subtype_val)
    (fun x hx => by rw [Function.comp_def, hd h x (hh.mdifferentiableAt (by simp))]; exact hreg x hx)
    (fun x hx hx' => by
      show Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y : U => (h y, g y)) x)
      rw [hd (fun y => (h y, g y)) x ((hh.prodMk_space hg).mdifferentiableAt (by simp))]
      exact htr x x.2 hx hx')
  let e : {x : U | h x = 0 ∧ 0 ≤ g x} ≃ₜ {x | x ∈ V ∧ h x = 0 ∧ 0 ≤ g x} :=
    { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  refine ⟨hM.of_homeomorph e, ?_⟩
  rw [← image_manifoldBoundary e]
  refine ext fun x => ⟨?_, fun hx => ⟨e.symm x, hB.superset hx, e.apply_symm_apply x⟩⟩
  rintro ⟨y, hy, rfl⟩
  exact (hB.subset hy :)

/-- A component of the edge of a side in an orientable manifold is orientable. -/
theorem Chartwise.IsCompactSide.isOrientableManifold_edgeComponent
    (hN : IsOrientableManifold 3 N) (hh : Chartwise.IsCompactSide h) {x : N} (hx : h x = 0) :
    IsOrientableManifold 2 (connectedComponentIn {y | h y = 0} x) := by
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨cs, hM, -, hbd, -⟩ := hh.exists_sideManifold
  have : CompactSpace {y // 0 ≤ h y} := isCompact_iff_compactSpace.1 hh.isCompact
  have hmem : ∀ y : manifoldBoundary 3 {y // 0 ≤ h y}, h y.1.1 = 0 := fun y => hbd.subset y.2
  let e : manifoldBoundary 3 {y // 0 ≤ h y} ≃ₜ {y | h y = 0} :=
    { toFun := fun y => ⟨y.1.1, hmem y⟩
      invFun := fun y => ⟨⟨y.1, le_of_eq y.2.symm⟩, hbd.superset y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have hK := (hh.isOrientableManifold hN).isOrientableManifold_boundaryComponent (e.symm ⟨x, hx⟩)
  refine hK.of_homeomorph (((e.image _).trans (Topology.IsEmbedding.subtypeVal.homeomorphImage
    _)).trans (Homeomorph.setCongr ?_))
  rw [← connectedComponentIn_univ, e.image_connectedComponentIn (mem_univ _), image_univ,
    e.surjective.range_eq, connectedComponentIn_univ, e.apply_symm_apply]
  exact (connectedComponentIn_eq_image (F := {y | h y = 0}) hx).symm

/-- A part of the edge that is open in it off its border, near each point of which it is cut out by
a transversal function, is a surface with this border as boundary. -/
theorem isTopologicalManifoldWithBoundary_borderedLevel (hh : Chartwise.IsCompactSide h)
    (hXE : ∀ x ∈ X, h x = 0) (hint : ∀ x ∈ X \ B, X ∈ 𝓝[{y | h y = 0}] x)
    (hbd : ∀ x ∈ B, x ∈ X ∧ ∃ g : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧ g x = 0 ∧
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, g y)) x) ∧
      ∀ᶠ y in 𝓝[{y | h y = 0}] x, (y ∈ X ↔ 0 ≤ g y) ∧ (y ∈ B ↔ g y = 0)) :
    IsTopologicalManifoldWithBoundary 2 X ∧ manifoldBoundary 2 X = Subtype.val ⁻¹' B := by
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have hzeros : IsTopologicalManifoldWithBoundary 2 {y | h y = 0} :=
    Chartwise.isTopologicalManifoldWithBoundary_zeros hh.contMDiff hh.regular hh.isCompact_zeros
  have key : ∀ x ∈ X, ∃ O A : Set N, IsOpen O ∧ x ∈ O ∧ X ∩ O = A ∩ O ∧
      IsTopologicalManifoldWithBoundary 2 A ∧
      ∀ hxA : x ∈ A, (⟨x, hxA⟩ : A) ∈ manifoldBoundary 2 A ↔ x ∈ B := fun x hx => by
    by_cases hxB : x ∈ B
    · obtain ⟨g, hg, hgx, hs, hev⟩ := (hbd x hxB).2
      obtain ⟨O₁, hO₁, hxO₁, hiff⟩ := mem_nhdsWithin.1 hev
      obtain ⟨V, hV, hVo, hxV⟩ :=
        eventually_nhds_iff.1 (eventually_surjective_mfderiv (hh.contMDiff.prodMk_space hg) hs)
      obtain ⟨hA, hAB⟩ := isTopologicalManifoldWithBoundary_halfLevel_inter hh.contMDiff hg
        hh.regular (hO₁.inter hVo) fun y hy _ _ => hV y hy.2
      refine ⟨O₁ ∩ V, _, hO₁.inter hVo, ⟨hxO₁, hxV⟩, Set.ext fun y => ?_, hA, fun hxA => ?_⟩
      · exact ⟨fun ⟨hy, hyO⟩ => ⟨⟨hyO, hXE y hy, (hiff ⟨hyO.1, hXE y hy⟩).1.1 hy⟩, hyO⟩,
          fun ⟨⟨_, hy, hy'⟩, hyO⟩ => ⟨(hiff ⟨hyO.1, hy⟩).1.2 hy', hyO⟩⟩
      · rw [hAB]
        exact iff_of_true hgx hxB
    · obtain ⟨O, hO, hxO, hsub⟩ := mem_nhdsWithin.1 (hint x ⟨hx, hxB⟩)
      refine ⟨O, _, hO, hxO, Set.ext fun y => ⟨fun hy => ⟨hXE y hy.1, hy.2⟩,
        fun hy => ⟨hsub ⟨hy.2, hy.1⟩, hy.2⟩⟩, hzeros, fun _ => ?_⟩
      refine iff_of_false (fun hA => ?_) hxB
      exact (Chartwise.manifoldBoundary_zeros_eq_empty hh.contMDiff hh.regular).subset hA
  refine ⟨isTopologicalManifoldWithBoundary_of_locally_eq fun x hx =>
    let ⟨O, A, hO, hxO, he, hA, _⟩ := key x hx
    ⟨O, A, hO, hxO, he, hA⟩, ext fun ⟨x, hx⟩ => ?_⟩
  obtain ⟨O, A, hO, hxO, he, -, hiff⟩ := key x hx
  have hxA : x ∈ A := (he.le ⟨hx, hxO⟩).1
  exact (mem_manifoldBoundary_iff_of_inter_eq hO he hxO hx hxA).trans (hiff hxA)

/-- A compact connected part of a regular level, cut out by transversal functions, is a surface
of some genus with its border as boundary. -/
theorem exists_genus_borderedLevel (hN : IsOrientableManifold 3 N) (hh : Chartwise.IsCompactSide h)
    (hX : IsCompact X) (hc : IsConnected X) (hXE : ∀ x ∈ X, h x = 0)
    (hint : ∀ x ∈ X \ B, X ∈ 𝓝[{y | h y = 0}] x)
    (hbd : ∀ x ∈ B, x ∈ X ∧ ∃ g : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧ g x = 0 ∧
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, g y)) x) ∧
      ∀ᶠ y in 𝓝[{y | h y = 0}] x, (y ∈ X ↔ 0 ≤ g y) ∧ (y ∈ B ↔ g y = 0)) :
    ∃ g : ℕ, HasEulerChar X (2 - 2 * (g : ℤ) - (connectedComponentIn B '' B).ncard) := by
  obtain ⟨hM, hB⟩ := isTopologicalManifoldWithBoundary_borderedLevel hh hXE hint hbd
  obtain ⟨x₀, hx₀⟩ := hc.nonempty
  set K := connectedComponentIn {y | h y = 0} x₀
  have hXK : X ⊆ K := hc.isPreconnected.subset_connectedComponentIn hx₀ hXE
  have hK := hh.isOrientableManifold_edgeComponent hN (hXE x₀ hx₀)
  -- the interior is an open part of the component of the edge
  have hI : IsOpen (manifoldInterior 2 X) := isOpen_manifoldInterior
  let j : manifoldInterior 2 X → K := fun y => ⟨y.1.1, hXK y.1.2⟩
  have hj : IsOpenEmbedding j := by
    have hjc : Continuous j :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have hval : IsEmbedding (fun y : manifoldInterior 2 X => (y.1.1 : N)) :=
      IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
    refine ⟨.of_comp hjc continuous_subtype_val hval, isOpen_iff_mem_nhds.2 ?_⟩
    rintro _ ⟨⟨⟨y, hyX⟩, hy⟩, rfl⟩
    have hyB : y ∉ B := fun h' => (hB.superset h' : (⟨y, hyX⟩ : X) ∈ manifoldBoundary 2 X) hy
    obtain ⟨O, hO, hyO, hsub⟩ := mem_nhdsWithin.1 (hint y ⟨hyX, hyB⟩)
    obtain ⟨W, hW, hWI⟩ := isOpen_induced_iff.1 hI
    refine mem_of_superset (((hO.inter hW).preimage continuous_subtype_val).mem_nhds
      ⟨hyO, hWI.ge hy⟩) ?_
    rintro ⟨z, hzK⟩ ⟨hzO, hzW⟩
    exact ⟨⟨⟨z, hsub ⟨hzO, connectedComponentIn_subset _ _ hzK⟩⟩, hWI.le hzW⟩, rfl⟩
  have := isCompact_iff_compactSpace.1 hX
  have : ConnectedSpace X := Subtype.connectedSpace hc
  have hor : IsOrientableManifold 2 X := by
    rcases isEmpty_or_nonempty (manifoldInterior 2 X) with hempty | hne
    · exact ⟨hM, ∅, fun x hx => (hempty.false ⟨x, hx⟩).elim, fun e he => he.elim⟩
    have : Nonempty X := ⟨⟨x₀, hx₀⟩⟩
    exact isOrientableManifold_of_partialHomeomorph hM hK
      ((hI.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).symm.trans
        (hj.toOpenPartialHomeomorph _)) fun x hx => by simp [hx]
  obtain ⟨g, b, hgb, -, -⟩ := hor.exists_isSurfaceOfType ⟨x₀, hx₀⟩
  obtain ⟨σ⟩ := hgb.boundaryComponents
  have hb : (connectedComponentIn B '' B).ncard = b := by
    let e : manifoldBoundary 2 X ≃ₜ B :=
      { toFun := fun y => ⟨y.1.1, hB.subset y.2⟩
        invFun := fun y => ⟨⟨y.1, (hbd y.1 y.2).1⟩, hB.superset y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    rw [ncard_image_connectedComponentIn, ← Nat.card_fin b]
    exact Nat.card_congr ((e.isQuotientMap.isCoinducing.connectedComponentsHomeomorph fun y => by
      simpa [← e.image_symm] using isConnected_singleton).toEquiv.symm.trans σ)
  rcases Nat.eq_zero_or_pos b with rfl | hb0
  · have hint' : manifoldInterior 2 X = univ := manifoldBoundary_eq_empty_iff.1
      (eq_empty_of_forall_notMem fun y hy => (σ (ConnectedComponents.mk ⟨y, hy⟩)).elim0)
    obtain ⟨g', hχ, -⟩ := hor.exists_surfaceGroup hint'
    exact ⟨g', by simpa [hb] using hχ⟩
  · exact ⟨g, by rw [hb]; exact hgb.hasEulerChar hb0⟩

end Canon

end
