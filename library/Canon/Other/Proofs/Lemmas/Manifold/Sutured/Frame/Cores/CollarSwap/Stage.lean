import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Body
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Cores.CapSwap
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Cores.CollarSwap.Circles
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.TautNeg
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.ClosedComponents
import Canon.Other.Proofs.Lemmas.Topology.RadialExtension
import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity

/-!
# Trivial circles leave the edge of a body

Let lines cross a band outside the edge of a body. A stage of the swap is a sheet of the class of
a first one, homeomorphic to it and equal to it below the band, that lifts there, has inside only
a part of the first one open in it, leads from the edge out of the body to the edge of the piece,
crosses the lines where it does not hold them, and whose complement on the edge has in each
component a point with a line off it. An innermost circle on the edge that bounds a disc there is
swapped away with the disc inside for a copy of the disc in the band, and the stage stays one.

## Main definitions

* `Canon.Sutured.IsCollarStage`

## Main results

* `Canon.Sutured.IsCollarStage.exists_clean`
-/

noncomputable section

open Set Metric Filter Function Topology Real
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {P : Piece SphereThree} {φ φ' : SphereThree → ℂ} {k θ' : SphereThree → ℝ} {a δ : ℝ}
  {Φ : ℝ → SphereThree → SphereThree} {X : (x : SphereThree) → TangentSpace (𝓡 3) x}

/-- A sheet `φ'` with lift `θ'` and lines in the band `|k| ≤ δ`, got from `φ` in the band
`-a ≤ k`. -/
structure IsCollarStage (P : Piece SphereThree) (φ : SphereThree → ℂ) (k : SphereThree → ℝ)
    (a : ℝ) (Φ : ℝ → SphereThree → SphereThree) (X : (x : SphereThree) → TangentSpace (𝓡 3) x)
    (φ' : SphereThree → ℂ) (θ' : SphereThree → ℝ) (δ : ℝ) : Prop where
  isSheet : P.IsSheet φ'
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ'
  width : δ ∈ Ioo 0 a
  lines : ∃ η > (0 : ℝ), ∃ M, IsEdgeLines k θ' δ η M Φ X
  lift : ∀ x, -a ≤ k x → φ' x = Complex.exp (θ' x * Complex.I)
  below : ∀ x, k x ≤ -a → φ' x = φ x
  exists_angle : ∃ b : SphereThree → ℝ, Continuous b ∧
    ∀ x, Complex.exp (b x * Complex.I) * φ x = φ' x
  exists_homeomorph : ∃ H : ↥(P.sheet φ') ≃ₜ ↥(P.sheet φ),
    ∀ x : ↥(P.sheet φ'), k x ≤ -a → (H x : SphereThree) = x
  inside : ∀ x, 0 ≤ k x → φ' x = 1 → φ x = 1
  eventually_inside : ∀ x, 0 ≤ k x → φ' x = 1 → ∀ᶠ y in 𝓝 x, 0 ≤ k y → φ y = 1 → φ' y = 1
  outer : ∀ x, k x = 0 → φ' x = 1 →
    (connectedComponentIn (P.sheet φ' ∩ {y | k y ≤ 0}) x ∩ P.edge).Nonempty
  crossing : ∀ x, k x ∈ Ioc (-a) 0 → φ' x = 1 →
    (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ' x (X x)) ≠ 0 ∨ ∀ᶠ s in 𝓝[<] 0, φ' (Φ s x) = 1
  clean : ∀ x, k x = 0 → φ' x ≠ 1 →
    ∃ p ∈ connectedComponentIn ({y | k y = 0} ∩ {y | φ' y ≠ 1}) x,
      ∀ s ∈ Icc (-a) 0, φ' (Φ s p) ≠ 1

/-- Two discs with the same rim are homeomorphic by a map that is the identity on it. -/
theorem exists_homeomorph_discs_rim {g G : ℂ → SphereThree} (hg : IsDiscMap g) (hG : IsDiscMap G)
    (hrim : G '' sphere 0 1 = g '' sphere 0 1) :
    ∃ e : ↥(g '' closedBall 0 1) ≃ₜ ↥(G '' closedBall 0 1),
      ∀ p : ↥(g '' closedBall 0 1), (p : SphereThree) ∈ g '' sphere 0 1 →
        (e p : SphereThree) = p := by
  set ig := invFunOn g (closedBall (0 : ℂ) 1)
  set iG := invFunOn G (closedBall (0 : ℂ) 1)
  have hcg := continuousOn_invFunOn (isCompact_closedBall (0 : ℂ) 1) hg.continuousOn hg.injOn
  have hcG := continuousOn_invFunOn (isCompact_closedBall (0 : ℂ) 1) hG.continuousOn hG.injOn
  have hmem : ∀ w : sphere (0 : ℂ) 1, g w ∈ G '' sphere 0 1 := fun w =>
    hrim.superset (mem_image_of_mem g w.2)
  have hσ : ∀ w : sphere (0 : ℂ) 1, iG (g w) ∈ sphere (0 : ℂ) 1 ∧ G (iG (g w)) = g w := fun w => by
    obtain ⟨z, hz, hzw⟩ := hmem w
    have : iG (g w) = z := by
      rw [← hzw]
      exact hG.injOn.leftInvOn_invFunOn (sphere_subset_closedBall hz)
    exact ⟨this.symm ▸ hz, this.symm ▸ hzw⟩
  let σ : sphere (0 : ℂ) 1 → sphere (0 : ℂ) 1 := fun w => ⟨iG (g w), (hσ w).1⟩
  have hσc : Continuous σ := ((hcG.comp_continuous (hg.continuousOn.comp_continuous
    continuous_subtype_val fun w => sphere_subset_closedBall w.2)
    fun w => image_mono sphere_subset_closedBall (hmem w))).subtype_mk _
  have hσb : Bijective σ := by
    refine ⟨fun u v he => Subtype.ext (hg.injOn (sphere_subset_closedBall u.2)
      (sphere_subset_closedBall v.2) ?_), fun w => ?_⟩
    · rw [← (hσ u).2, ← (hσ v).2, show iG (g u) = iG (g v) from congrArg Subtype.val he]
    · obtain ⟨z, hz, hzw⟩ := hrim.subset (mem_image_of_mem G w.2)
      refine ⟨⟨z, hz⟩, Subtype.ext ?_⟩
      show iG (g z) = w
      rw [hzw]
      exact hG.injOn.leftInvOn_invFunOn (sphere_subset_closedBall w.2)
  set R := radialHomeomorph (hσc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective σ hσb))
  have hR : ∀ z : ℂ, z ∈ closedBall (0 : ℂ) 1 → R z ∈ closedBall (0 : ℂ) 1 := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz ⊢
    rwa [norm_radialHomeomorph]
  have hmemg : ∀ p : ↥(g '' closedBall 0 1), ig p ∈ closedBall (0 : ℂ) 1 ∧ g (ig p) = p :=
    fun p => ⟨invFunOn_mem p.2, invFunOn_eq p.2⟩
  let f : ↥(g '' closedBall 0 1) → ↥(G '' closedBall 0 1) := fun p =>
    ⟨G (R (ig p)), mem_image_of_mem G (hR _ (hmemg p).1)⟩
  have hf : Continuous f := (hG.continuousOn.comp_continuous
    (R.continuous.comp (hcg.comp_continuous continuous_subtype_val fun p => p.2))
    fun p => hR _ (hmemg p).1).subtype_mk _
  have hfb : Bijective f := by
    refine ⟨fun p q he => Subtype.ext ?_, fun q => ?_⟩
    · rw [← (hmemg p).2, ← (hmemg q).2, R.injective (hG.injOn (hR _ (hmemg p).1)
        (hR _ (hmemg q).1) (congrArg Subtype.val he))]
    · obtain ⟨w, hw, hwq⟩ := q.2
      have hw' : R.symm w ∈ closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff] at hw ⊢
        rwa [← norm_radialHomeomorph _ (R.symm w), R.apply_symm_apply]
      refine ⟨⟨g (R.symm w), mem_image_of_mem g hw'⟩, Subtype.ext ?_⟩
      show G (R (ig (g (R.symm w)))) = q
      rw [show ig (g (R.symm w)) = R.symm w from hg.injOn.leftInvOn_invFunOn hw',
        R.apply_symm_apply, hwq]
  have : CompactSpace ↥(g '' closedBall 0 1) := isCompact_iff_compactSpace.1 hg.isCompact_image
  refine ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb), ?_⟩
  rintro ⟨p, hp⟩ hps
  obtain ⟨z, hz, rfl⟩ := hps
  show G (R (ig (g z))) = g z
  rw [show ig (g z) = z from hg.injOn.leftInvOn_invFunOn (sphere_subset_closedBall hz),
    show R z = _ from radialHomeomorph_coe _ ⟨z, hz⟩]
  exact (hσ ⟨z, hz⟩).2

/-- A homeomorphism carries the component of a point to that of its image. -/
private theorem image_component {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (H : Y ≃ₜ Z) (x : Y) : H '' connectedComponent x = connectedComponent (H x) := by
  rw [← connectedComponentIn_univ, H.image_connectedComponentIn (mem_univ x), image_univ,
    H.surjective.range_eq, connectedComponentIn_univ]

namespace IsCollarStage

/-- In the band the sheet of a stage is where its lift has whole turns. -/
theorem mem_sheet_iff (h : IsCollarStage P φ k a Φ X φ' θ' δ) {x : SphereThree} (hx : -a ≤ k x) :
    φ' x = 1 ↔ ∃ n : ℤ, θ' x = 2 * π * n := by
  rw [h.lift x hx, exp_mul_I_eq_one_iff_turn]

/-- The homeomorphism carries components to components. -/
theorem nonempty_homeomorph_component {x : SphereThree} (hx : x ∈ P.sheet φ')
    (H : ↥(P.sheet φ') ≃ₜ ↥(P.sheet φ)) :
    Nonempty (↥(connectedComponentIn (P.sheet φ') x) ≃ₜ
      ↥(connectedComponentIn (P.sheet φ) (H ⟨x, hx⟩ : SphereThree))) := by
  rw [connectedComponentIn_eq_image hx, connectedComponentIn_eq_image (H ⟨x, hx⟩).2]
  exact ⟨((IsEmbedding.subtypeVal.homeomorphImage _).symm.trans (H.image _)).trans
    ((Homeomorph.setCongr (image_component H _)).trans
      (IsEmbedding.subtypeVal.homeomorphImage _))⟩

/-- The sheet of a stage has no sphere. -/
theorem sphereFree (h : IsCollarStage P φ k a Φ X φ' θ' δ)
    (hfree : ∀ x ∈ P.sheet φ, IsEmpty (connectedComponentIn (P.sheet φ) x ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ∀ x ∈ P.sheet φ', IsEmpty (connectedComponentIn (P.sheet φ') x ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun x hx => ⟨fun e => by
  obtain ⟨H, -⟩ := h.exists_homeomorph
  obtain ⟨j⟩ := nonempty_homeomorph_component hx H
  exact (hfree _ (H ⟨x, hx⟩).2).false (j.symm.trans e)⟩

/-- Each component of the sheet of a stage meets the edge of the piece. -/
theorem meetsEdge (h : IsCollarStage P φ k a Φ X φ' θ' δ)
    (haP : {x | -a ≤ k x} ⊆ {x | 0 < P.height x}) (hm : P.MeetsEdge φ) : P.MeetsEdge φ' := by
  intro x hx
  obtain ⟨H, hH⟩ := h.exists_homeomorph
  obtain ⟨e, heC, he⟩ := hm _ (H ⟨x, hx⟩).2
  have hek : k e ≤ -a := le_of_not_gt fun hlt =>
    (show 0 < P.height e from haP (show -a ≤ k e from hlt.le)).ne' he
  obtain ⟨heS, he1⟩ := connectedComponentIn_subset _ _ heC
  have heS' : e ∈ P.sheet φ' := ⟨heS, (h.below e hek).trans he1⟩
  refine ⟨e, ?_, he⟩
  rw [connectedComponentIn_eq_image (H ⟨x, hx⟩).2, ← image_component H] at heC
  obtain ⟨_, ⟨z, hz, rfl⟩, hze⟩ := heC
  have : z = ⟨e, heS'⟩ := H.injective (Subtype.ext (hze.trans (hH ⟨e, heS'⟩ hek).symm))
  rw [connectedComponentIn_eq_image hx]
  exact ⟨z, hz, congrArg Subtype.val this⟩

/-- The sheet of a stage has the Euler characteristic of the first. -/
theorem eulerCharacteristic_eq (h : IsCollarStage P φ k a Φ X φ' θ' δ) :
    eulerCharacteristic (P.sheet φ') = eulerCharacteristic (P.sheet φ) := by
  obtain ⟨H, -⟩ := h.exists_homeomorph
  exact eulerCharacteristic_eq_of_homotopyEquiv H.toHomotopyEquiv

/-- Inside the body each part of the sheet of a stage reaches the edge of the body. -/
theorem meets_edge_body (h : IsCollarStage P φ k a Φ X φ' θ' δ) (hk : P.IsBody k)
    (haP : {x | -a ≤ k x} ⊆ {x | 0 < P.height x}) (hm : P.MeetsEdge φ) {x : SphereThree}
    (hx : 0 ≤ k x) (h1 : φ' x = 1) :
    (connectedComponentIn {y | 0 ≤ k y ∧ φ' y = 1} x ∩ {y | k y = 0}).Nonempty := by
  have hkc := hk.isCompactSide.contMDiff.continuous
  have hxS : x ∈ P.sheet φ' := ⟨le_of_lt (show 0 < P.height x from hk.subset hx), h1⟩
  set C := connectedComponentIn (P.sheet φ') x
  have hC : IsCompact C := by
    have : CompactSpace ↥(P.sheet φ') := isCompact_iff_compactSpace.1 h.isSheet.isCompact_sheet
    rw [show C = _ from connectedComponentIn_eq_image hxS]
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  have hxC : x ∈ C := mem_connectedComponentIn hxS
  obtain ⟨e, heC, he⟩ := h.meetsEdge haP hm x hxS
  obtain ⟨w, hw, hwf⟩ := connectedComponentIn_inter_frontier_nonempty
    isPreconnected_connectedComponentIn hC (isClosed_le continuous_const hkc) hxC hx
    fun hsub => (show 0 < P.height e from hk.subset (hsub heC)).ne' he
  exact ⟨w, connectedComponentIn_mono x
    (show C ∩ {y | 0 ≤ k y} ⊆ {y | 0 ≤ k y ∧ φ' y = 1} from
      fun y hy => ⟨hy.2, (connectedComponentIn_subset _ _ hy.1).2⟩) hw,
    (frontier_le_subset_eq continuous_const hkc hwf).symm⟩

/-- **One circle less.** A stage with a circle on the edge that bounds a disc there, when such
circles of the first sheet bound discs inside, has a stage with fewer circles on the edge. -/
theorem exists_lt (h : IsCollarStage P φ k a Φ X φ' θ' δ) (hk : P.IsBody k)
    (haP : {x | -a ≤ k x} ⊆ {x | 0 < P.height x})
    (hheight : ∀ p, k p = 0 → ∀ s ∈ Icc (-a) 0, k (Φ s p) = s)
    (hdisc : ∀ g : ℂ → SphereThree, IsDiscMap g → MapsTo g (closedBall 0 1) {x | k x = 0} →
      g '' sphere 0 1 ⊆ P.sheet φ → ∃ G : ℂ → SphereThree, IsDiscMap G ∧
        G '' sphere 0 1 = g '' sphere 0 1 ∧
        MapsTo G (closedBall 0 1) {x | 0 ≤ k x ∧ φ x = 1} ∧ MapsTo G (ball 0 1) {x | 0 < k x} ∧
        ∀ x ∈ G '' closedBall 0 1, ∀ᶠ y in 𝓝 x, 0 ≤ k y → φ y = 1 →
          y ∈ G '' closedBall 0 1)
    {f : ℂ → SphereThree} (hf : ContinuousOn f (closedBall 0 1))
    (hfE : MapsTo f (closedBall 0 1) {x | k x = 0}) (hfi : InjOn f (sphere 0 1))
    (hfS : MapsTo f (sphere 0 1) (P.sheet φ')) :
    ∃ φ'' θ'' δ'', IsCollarStage P φ k a Φ X φ'' θ'' δ'' ∧
      (connectedComponentIn ({x | k x = 0} ∩ P.sheet φ'') ''
          ({x | k x = 0} ∩ P.sheet φ'')).ncard <
        (connectedComponentIn ({x | k x = 0} ∩ P.sheet φ') ''
          ({x | k x = 0} ∩ P.sheet φ')).ncard := by
  classical
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  obtain ⟨η, hη, M, hl⟩ := h.lines
  obtain ⟨hδ0, hδa⟩ := h.width
  have hks : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k := hk.isCompactSide.contMDiff
  have hkc := hks.continuous
  have hband : {x | -δ ≤ k x} ⊆ {x | 0 < P.height x} := fun x (hx : -δ ≤ k x) =>
    haP (show -a ≤ k x by linarith)
  have hlift : ∀ x, -δ ≤ k x → φ' x = Complex.exp (θ' x * Complex.I) := fun x hx =>
    h.lift x (by linarith)
  have hpos : ∀ x, -a ≤ k x → 0 ≤ P.height x := fun x hx =>
    le_of_lt (show 0 < P.height x from haP hx)
  obtain ⟨hC, hA⟩ := hl.isCompact_hasArcs_edge hη.le hδ0.le hks h.contMDiff hband hlift
  set E : Set SphereThree := {x | k x = 0}
  set C₀ := E ∩ P.sheet φ'
  have hE : HasPlaneCharts E := by
    obtain ⟨cs, -⟩ := exists_isSurfaceIn_zeros hks hk.isCompactSide.regular
    exact (hasPlaneCharts_of_chartedSpace_euclidean : HasPlaneCharts {x // k x = 0})
  -- an innermost disc and the disc inside
  obtain ⟨g, hg, hgE, hgC, hfree⟩ := exists_innermost_rim hE hC hA inter_subset_left hf hfE hfi
    fun z hz => ⟨hfE (sphere_subset_closedBall hz), hfS hz⟩
  obtain ⟨hγ, hγo⟩ := hg.rim_eq_component hC hA hgC
  set γ := g '' sphere 0 1
  set D := g '' ball 0 1
  have hDE : D ⊆ E := (image_mono ball_subset_closedBall).trans (mapsTo_iff_image_subset.1 hgE)
  have hgone : g 1 ∈ γ := mem_image_of_mem g (by simp)
  have hγS : γ ⊆ P.sheet φ := fun x hx => ⟨(hgC hx).2.1,
    h.inside x (show 0 ≤ k x by rw [show k x = 0 from (hgC hx).1]) (hgC hx).2.2⟩
  obtain ⟨G, hG, hGs, hGK, hGpos, hGnear⟩ := hdisc g hg hgE hγS
  set A := G '' closedBall 0 1
  have hAK : ∀ x ∈ A, 0 ≤ k x ∧ φ x = 1 := mapsTo_iff_image_subset.1 hGK
  have hAc : IsClosed A := hG.isCompact_image.isClosed
  have hφ'c := h.isSheet.contMDiff.continuous
  -- the disc inside is in the stage
  have hA1 : ∀ x ∈ A, φ' x = 1 := by
    by_contra! hne
    obtain ⟨x, hx, hx1⟩ := hne
    obtain ⟨O, hO, hOe⟩ : ∃ O, IsOpen O ∧ ∀ y ∈ A, y ∈ O ↔ φ' y = 1 := by
      refine ⟨{y | ∀ᶠ z in 𝓝 y, 0 ≤ k z → φ z = 1 → φ' z = 1},
        isOpen_setOfPred_eventually_nhds, fun y hy => ⟨fun hev => ?_,
          h.eventually_inside y (hAK y hy).1⟩⟩
      exact hev.self_of_nhds (hAK y hy).1 (hAK y hy).2
    obtain ⟨y, hyA, hyO, hy1⟩ := hG.isPreconnected_image O {z | φ' z ≠ 1} hO
      (isOpen_ne_fun hφ'c continuous_const)
      (fun y hy => (em (φ' y = 1)).imp (hOe y hy).2 id)
      ⟨g 1, image_mono sphere_subset_closedBall (hGs.superset hgone),
        (hOe _ (image_mono sphere_subset_closedBall (hGs.superset hgone))).2 (hgC hgone).2.2⟩
      ⟨x, hx, hx1⟩
    exact hy1 ((hOe y hyA).1 hyO)
  have hAedge : A ∩ E = γ := by
    refine Subset.antisymm ?_ fun x hx =>
      ⟨image_mono sphere_subset_closedBall (hGs.superset hx), (hgC hx).1⟩
    rintro x ⟨hx, hx0⟩
    rw [show A = G '' closedBall 0 1 from rfl, ← ball_union_sphere, image_union] at hx
    rcases hx with ⟨z, hz, rfl⟩ | hx
    · exact absurd hx0 (show k (G z) ≠ 0 from (hGpos hz).ne')
    · exact hGs.subset hx
  have hturn : ∀ x, -a ≤ k x → (φ' x = 1 ↔ ∃ n : ℤ, θ' x = 2 * π * n) := fun x hx =>
    h.mem_sheet_iff hx
  have hlow : ∀ {x}, 0 ≤ k x → -a ≤ k x := fun hx => by linarith
  obtain ⟨n, hn⟩ := exists_eq_turn hG.isPreconnected_image h.contMDiff.continuous.continuousOn
    fun x hx => (hturn x (hlow (hAK x hx).1)).1 (hA1 x hx)
  have hnγ : ∀ x ∈ γ, θ' x = 2 * π * n := fun x hx =>
    hn x (image_mono sphere_subset_closedBall (hGs.superset hx))
  -- the sign of the disc in the edge
  have hDno : ∀ x ∈ D, ∀ j : ℤ, θ' x ≠ 2 * π * j := fun x hx j hj =>
    disjoint_left.1 hfree hx ⟨hDE hx, hpos x (by rw [show k x = 0 from hDE hx]; linarith),
      (hturn x (by rw [show k x = 0 from hDE hx]; linarith)).2 ⟨j, hj⟩⟩
  set q := g 0
  have hq : q ∈ D := mem_image_of_mem g (mem_ball_self one_pos)
  set sg : ℝ := if 2 * π * n < θ' q then 1 else -1
  have hsg : sg = 1 ∨ sg = -1 := by
    simp only [sg]
    split_ifs <;> simp
  have hsg2 : sg * sg = 1 := by rcases hsg with h1 | h1 <;> simp [h1]
  obtain ⟨m, hm⟩ : ∃ m : ℤ, ∀ r, sg * r + 2 * π * m = sg * (r - 2 * π * n) := by
    rcases hsg with h1 | h1
    · exact ⟨-n, fun r => by rw [h1]; push_cast; ring⟩
    · exact ⟨n, fun r => by rw [h1]; ring⟩
  set v : SphereThree → ℝ := fun x => sg * θ' x + 2 * π * m
  have hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ v := (contMDiff_const.mul h.contMDiff).add contMDiff_const
  have hvl : IsEdgeLines k v δ η M Φ X := hl.affine hks h.contMDiff hsg m
  have hback : ∀ x, θ' x = sg * v x + 2 * π * n := fun x => by
    simp only [v, hm]
    rw [← mul_assoc, hsg2]
    ring
  have hvturn : ∀ {r w : ℝ}, r = sg * w + 2 * π * n →
      ((∃ j : ℤ, r = 2 * π * j) ↔ ∃ j : ℤ, w = 2 * π * j) := fun {r w} hr => by
    rcases hsg with h1 | h1
    · refine ⟨fun ⟨j, hj⟩ => ⟨j - n, ?_⟩, fun ⟨j, hj⟩ => ⟨j + n, ?_⟩⟩
      · rw [hj, h1] at hr
        push_cast
        linarith
      · rw [hr, hj, h1]
        push_cast
        ring
    · refine ⟨fun ⟨j, hj⟩ => ⟨n - j, ?_⟩, fun ⟨j, hj⟩ => ⟨n - j, ?_⟩⟩
      · rw [hj, h1] at hr
        push_cast
        linarith
      · rw [hr, hj, h1]
        push_cast
        ring
  have hvq : 0 < v q := by
    have hne : θ' q ≠ 2 * π * n := hDno q hq n
    simp only [v, hm, sg]
    split_ifs with h1
    · linarith
    · linarith [lt_of_le_of_ne (le_of_not_gt h1) hne]
  have hvγ : ∀ x ∈ γ, v x = 0 := fun x hx => by simp only [v, hm, hnγ x hx, sub_self, mul_zero]
  have hDconn : IsPreconnected D :=
    (convex_ball (0 : ℂ) 1).isPreconnected.image g (hg.continuousOn.mono ball_subset_closedBall)
  have hDgap : ∀ x ∈ D, v x ∈ Ioo 0 (2 * π) := by
    have hno : ∀ x ∈ D, ∀ j : ℤ, v x ≠ 2 * π * j := fun x hx j hj => by
      obtain ⟨i, hi⟩ := (hvturn (hback x)).2 ⟨j, hj⟩
      exact hDno x hx i hi
    intro x hx
    constructor
    · by_contra! hle
      obtain ⟨w, hw, hw0⟩ := hDconn.intermediate_value hx hq hv.continuous.continuousOn
        (show (0 : ℝ) ∈ Icc (v x) (v q) from ⟨hle, hvq.le⟩)
      exact hno w hw 0 (by simp [hw0])
    · by_contra! hge
      obtain ⟨w, hwv, hwD⟩ := mem_closure_iff.1
        (hg.mem_closure_image_ball (z := 1) (by simp)) {y | v y < 2 * π}
        (isOpen_lt hv.continuous continuous_const)
        (show v (g 1) < 2 * π by rw [hvγ _ hgone]; exact two_pi_pos)
      obtain ⟨u, hu, hu0⟩ := hDconn.intermediate_value hwD hx hv.continuous.continuousOn
        (show 2 * π ∈ Icc (v w) (v x) from ⟨(show v w < 2 * π from hwv).le, hge⟩)
      exact hno u hu 1 (by simp [hu0])
  -- the cap
  have hunion : D ∪ (A ∩ E) = g '' closedBall 0 1 := by
    rw [hAedge, ← ball_union_sphere, image_union]
  obtain ⟨O, hO, hOe⟩ := hg.exists_isOpen_inter_eq hE hgE
  have hhalf : ∀ p ∈ γ, ∀ T : Set (ℝ × ℝ), Convex ℝ T → (k p, v p) ∈ closure T →
      ∀ U ∈ 𝓝 p, ∃ W, IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧
        IsPreconnected (W ∩ (fun y => (k y, v y)) ⁻¹' T) ∧
        p ∈ closure (W ∩ (fun y => (k y, v y)) ⁻¹' T) := by
    intro p hp T hT hpT U hU
    obtain ⟨W, hW, hpW, hWU, hall⟩ := hvl.exists_halves hη.le hks hv (p := p)
      (by rw [show k p = 0 from (hgC hp).1, abs_zero]; exact hδ0.le) (n := 0)
      (by simp [hvγ p hp]) hU
    exact ⟨W, hW, hpW, hWU, hall T hT hpT⟩
  have hcap : IsCap k v A D := by
    refine ⟨hAc, fun x hx => ⟨(hAK x hx).1, by simp [v, hm, hn x hx]⟩, ?_, hDE, hDgap,
      hunion ▸ hg.isCompact_image.isClosed, fun p hp hp0 => ?_, fun p hp => ?_⟩
    · refine isClosed_of_closure_subset fun x hx => ?_
      have hxK : x ∈ {y | 0 ≤ k y} ∩ {y | φ' y = 1} := by
        refine closure_minimal (t := {y | 0 ≤ k y} ∩ {y | φ' y = 1}) ?_ ((isClosed_le
          continuous_const hkc).inter (isClosed_eq hφ'c continuous_const)) hx
        rintro y ⟨⟨hy0, hyn⟩, -⟩
        exact ⟨hy0, (hturn y (hlow hy0)).2 ((hvturn (hback y)).2 hyn)⟩
      refine ⟨⟨hxK.1, (hvturn (hback x)).1 ((hturn x (hlow hxK.1)).1 hxK.2)⟩, fun hxA => ?_⟩
      obtain ⟨y, hy, ⟨hy0, hyn⟩, hyA⟩ := mem_closure_iff_nhds.1 hx _ (hGnear x hxA)
      exact hyA (hy hy0 (h.inside y hy0 ((hturn y (hlow hy0)).2 ((hvturn (hback y)).2 hyn))))
    · have hpγ : p ∈ γ := hAedge.subset ⟨hp, hp0⟩
      obtain ⟨W, hW, hpW, hWU, hpre, -⟩ := hhalf p hpγ ({0} ×ˢ Ioi 0)
        ((convex_singleton 0).prod (convex_Ioi 0))
        (by rw [closure_prod_eq, closure_Ioi]; simp [hp0, hvγ p hpγ]) _ (inter_mem (hγo p hpγ)
          ((isOpen_lt hv.continuous.abs continuous_const).mem_nhds
            (show |v p| < π by simp [hvγ p hpγ, pi_pos])))
      have hWD : W ∩ (fun y => (k y, v y)) ⁻¹' ({0} ×ˢ Ioi 0) ⊆ D := by
        refine (hg.subset_or_disjoint_of_disjoint_rim hE hgE hpre (fun y hy => hy.2.1)
          (disjoint_left.2 fun y hy hys => ne_of_gt (show 0 < v y from hy.2.2) (hvγ y hys))
          ).resolve_right fun hd => ?_
        obtain ⟨z, hz, rfl⟩ := hpγ
        obtain ⟨y, hyW, hyD⟩ := mem_closure_iff.1
          (hg.mem_closure_image_ball (mem_sphere_zero_iff_norm.1 hz).le) W hW hpW
        exact disjoint_left.1 hd ⟨hyW, hDE hyD, (hDgap y hyD).1⟩
          (image_mono ball_subset_closedBall hyD)
      filter_upwards [hW.mem_nhds hpW] with y hy hy0
      exact ⟨fun hyD => (hDgap y hyD).1, fun hy1 => hWD ⟨hy, hy0, hy1⟩⟩
    · filter_upwards [hO.mem_nhds (hOe.superset hp).2] with y hy hy0
      exact hOe.subset ⟨hy0, hy⟩
  obtain ⟨e₀, he₀⟩ := exists_homeomorph_discs_rim hg hG hGs
  let e : ↥(D ∪ (A ∩ {x | k x = 0})) ≃ₜ ↥A := (Homeomorph.setCongr hunion).trans e₀
  have he : ∀ p : ↥(D ∪ (A ∩ {x | k x = 0})), (p : SphereThree) ∈ A → (e p : SphereThree) = p := by
    refine fun p hp => he₀ _ ?_
    rcases p.2 with hD | hR
    · exact hAedge.subset ⟨hp, hDE hD⟩
    · exact hAedge.subset hR
  -- the swap, on the conjugate sheet for a disc on the lower side
  obtain ⟨δ', hδ', v', hv', φ'', hφ'', hnew, hold, hangle, ⟨H, hH⟩⟩ :
      ∃ δ' ∈ Ioo 0 δ, ∃ v', IsCappedAngle k v v' δ' Φ X A D ∧ ∃ φ'', P.IsSheet φ'' ∧
        (∀ x, -δ ≤ k x → φ'' x = Complex.exp ((sg * v' x : ℝ) * Complex.I)) ∧
        (∀ x, k x ≤ -δ' → φ'' x = φ' x) ∧
        (∃ b : SphereThree → ℝ, Continuous b ∧
          ∀ x, Complex.exp (b x * Complex.I) * φ' x = φ'' x) ∧
        ∃ H : ↥(P.sheet φ'') ≃ₜ ↥(P.sheet φ'),
          ∀ x : ↥(P.sheet φ''), k x ≤ -δ' → (H x : SphereThree) = x := by
    have hK : IsCompact {x | -δ ≤ k x} := (isClosed_le continuous_const hkc).isCompact
    have hne : (D ∪ (A ∩ {x | k x = 0})).Nonempty := ⟨q, .inl hq⟩
    have hexp : ∀ x, -δ ≤ k x → φ' x = Complex.exp ((sg * v x : ℝ) * Complex.I) := fun x hx => by
      rw [hlift x hx, hback x]
      push_cast
      rw [add_mul, Complex.exp_add, show 2 * (π : ℂ) * n * Complex.I =
        n * (2 * π * Complex.I) by ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rcases hsg with h1 | h1
    · obtain ⟨δ', hδ', v', hv', φ'', hφ'', hnew, hold, -, b, hb, hbe⟩ :=
        h.isSheet.exists_capSwap hcap hvl hδ0 hη hks hv hK hband
          (fun x hx => by rw [hexp x hx, h1, one_mul]) hk.isConnected_edge.isPreconnected hne
      obtain ⟨H, hH⟩ := hv'.nonempty_homeomorph_sheet hcap hvl ⟨hδ'.1, hδ'.2.le⟩ hkc hv.continuous
        hK hband h.isSheet hφ'' (fun x hx => by rw [hexp x hx, h1, one_mul]) hnew hold e he
      exact ⟨δ', hδ', v', hv', φ'', hφ'', fun x hx => by rw [hnew x hx, h1, one_mul], hold,
        ⟨b, hb, hbe⟩, H, hH⟩
    · have hl1 : ∀ x, -δ ≤ k x →
          (starRingEnd ℂ ∘ φ') x = Complex.exp (v x * Complex.I) := fun x hx => by
        rw [comp_apply, hexp x hx, h1, ← Complex.exp_conj]
        simp
      obtain ⟨δ', hδ', v', hv', φ₁, hφ₁, hnew, hold, -, b, hb, hbe⟩ :=
        h.isSheet.neg.exists_capSwap hcap hvl hδ0 hη hks hv hK hband hl1
          hk.isConnected_edge.isPreconnected hne
      obtain ⟨H, hH⟩ := hv'.nonempty_homeomorph_sheet (P := P.neg) hcap hvl ⟨hδ'.1, hδ'.2.le⟩ hkc
        hv.continuous hK hband h.isSheet.neg hφ₁ hl1 hnew hold e he
      have hs₁ : P.IsSheet (starRingEnd ℂ ∘ φ₁) := by
        have := hφ₁.neg
        rwa [Piece.neg_neg] at this
      have he1 : P.sheet (starRingEnd ℂ ∘ φ₁) = P.neg.sheet φ₁ := by
        rw [← Piece.sheet_neg P, Piece.conj_conj_comp]
      refine ⟨δ', hδ', v', hv', starRingEnd ℂ ∘ φ₁, hs₁, fun x hx => ?_, fun x hx => ?_,
        ⟨fun x => -b x, hb.neg, fun x => ?_⟩,
        ((Homeomorph.setCongr he1).trans H).trans (Homeomorph.setCongr (Piece.sheet_neg P φ')),
        fun x hx => hH ⟨x, he1.subset x.2⟩ hx⟩
      · rw [comp_apply, hnew x hx, h1, ← Complex.exp_conj]
        simp
      · rw [comp_apply, hold x hx, comp_apply, Complex.conj_conj]
      · rw [comp_apply, ← hbe x, map_mul, comp_apply, Complex.conj_conj, ← Complex.exp_conj]
        simp
  set θ'' : SphereThree → ℝ := fun x => sg * v' x + 2 * π * n
  have hsame : ∀ x, k x ≤ -δ' → θ'' x = θ' x := fun x hx => by
    simp only [θ'', hv'.eq_below x hx, ← hback x]
  have hlift'' : ∀ x, -a ≤ k x → φ'' x = Complex.exp (θ'' x * Complex.I) := fun x hx => by
    rcases le_total (-δ) (k x) with h1 | h1
    · rw [hnew x h1]
      simp only [θ'']
      push_cast
      rw [add_mul, Complex.exp_add, show 2 * (π : ℂ) * n * Complex.I =
        n * (2 * π * Complex.I) by ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    · rw [hold x (by linarith [hδ'.2]), hsame x (by linarith [hδ'.2]), h.lift x hx]
  have hturn'' : ∀ x, -a ≤ k x → (φ'' x = 1 ↔ ∃ j : ℤ, v' x = 2 * π * j) := fun x hx => by
    rw [hlift'' x hx, exp_mul_I_eq_one_iff_turn]
    exact hvturn rfl
  have hturnv : ∀ x, -a ≤ k x → (φ' x = 1 ↔ ∃ j : ℤ, v x = 2 * π * j) := fun x hx =>
    (hturn x hx).trans (hvturn (hback x))
  have hbody : ∀ x, 0 ≤ k x → (φ'' x = 1 ↔ φ' x = 1 ∧ x ∉ A) := fun x hx => by
    rw [hturn'' x (hlow hx), hturnv x (hlow hx)]
    exact hv'.turn_iff x hx
  -- lines over a point of the edge off the cap
  have hline : ∀ {p : SphereThree}, k p = 0 → p ∉ D ∪ A → ∀ s ∈ Icc (-δ') 0,
      (φ'' (Φ s p) = 1 ↔ φ' (Φ s p) = 1) := fun {p} hp hpC s hs => by
    have hs' : s ∈ Icc (-δ) 0 := ⟨by linarith [hs.1, hδ'.2], hs.2⟩
    have hks' : k (Φ s p) = s := hvl.height_foot hp (abs_le.2 ⟨hs'.1, by linarith [hs.2]⟩)
    rw [hturn'' _ (by linarith [hs'.1]), hturnv _ (by linarith [hs'.1])]
    refine hv'.turn_iff_band _ (by rw [hks']; exact hs) ?_
    rwa [hvl.lineFoot_line hp hs']
  obtain ⟨δ₁, hδ₁, η₁, hη₁, M₁, hl₁⟩ := hv'.exists_isEdgeLines
  have hl'' : IsEdgeLines k θ'' δ₁ η₁ M₁ Φ X := hl₁.affine hks hv'.contMDiff hsg n
  have hDA : ∀ {p : SphereThree}, k p = 0 → φ'' p = 1 → p ∉ D ∪ A := fun {p} hp h1 hC => by
    obtain ⟨hp1, hpA⟩ := (hbody p hp.ge).1 h1
    rcases hC with hD | hA
    · exact disjoint_left.1 hfree hD ⟨hp, hpos p (by rw [hp]; linarith), hp1⟩
    · exact hpA hA
  refine ⟨φ'', θ'', δ₁, ⟨hφ'', (contMDiff_const.mul hv'.contMDiff).add contMDiff_const,
    ⟨hδ₁.1, by linarith [hδ₁.2, hδ'.2]⟩, ⟨η₁, hη₁, M₁, hl''⟩, hlift'', fun x hx => ?_, ?_, ?_,
    fun x hx h1 => h.inside x hx ((hbody x hx).1 h1).1, fun x hx h1 => ?_, fun x hx h1 => ?_,
    fun x hx h1 => ?_, fun x hx h1 => ?_⟩, ?_⟩
  · rw [hold x (by linarith [hδ'.2]), h.below x hx]
  · obtain ⟨b₀, hb₀, hb₀e⟩ := h.exists_angle
    obtain ⟨b, hb, hbe⟩ := hangle
    refine ⟨fun x => b x + b₀ x, hb.add hb₀, fun x => ?_⟩
    rw [← hbe x, ← hb₀e x]
    push_cast
    rw [add_mul, Complex.exp_add]
    ring
  · obtain ⟨H₀, hH₀⟩ := h.exists_homeomorph
    refine ⟨H.trans H₀, fun x hx => ?_⟩
    have he1 : (H x : SphereThree) = x := hH x (by linarith [hδ'.2])
    show (H₀ (H x) : SphereThree) = x
    rw [hH₀ (H x) (by rw [he1]; exact hx), he1]
  · -- relatively open inside
    obtain ⟨h1', hxA⟩ := (hbody x hx).1 h1
    filter_upwards [h.eventually_inside x hx h1', hAc.isOpen_compl.mem_nhds hxA]
      with y hy hyA hy0 hy1
    exact (hbody y hy0).2 ⟨hy hy0 hy1, hyA⟩
  · -- from the edge outwards
    obtain ⟨hx1, -⟩ := (hbody x hx.ge).1 h1
    have hxC := hDA hx h1
    obtain ⟨e, heC, he⟩ := h.outer x hx hx1
    obtain ⟨R, hR, hRfix, hRline, hRS⟩ := hl.exists_retreat (P := P) hkc hband hlift
      (d := δ') ⟨hδ'.1.le, hδ'.2.le⟩
    set C' := connectedComponentIn (P.sheet φ' ∩ {y | k y ≤ 0}) x
    set J := (fun r => Φ r x) '' Icc (-δ') 0
    have hxS : x ∈ P.sheet φ' ∩ {y | k y ≤ 0} :=
      ⟨⟨hpos x (by rw [hx]; linarith), hx1⟩, hx.le⟩
    have hRx : R x = Φ (-δ') x := by rw [hRline x (by rw [hx]; linarith [hδ'.1]), hx, zero_add]
    have hU : IsPreconnected (J ∪ R '' C') := IsPreconnected.union (R x)
      ⟨-δ', ⟨le_rfl, by linarith [hδ'.1]⟩, hRx.symm⟩
      (mem_image_of_mem R (mem_connectedComponentIn hxS))
      (isPreconnected_Icc.image _
        (hl.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn)
      (isPreconnected_connectedComponentIn.image R hR.continuousOn)
    have hUS : J ∪ R '' C' ⊆ P.sheet φ'' ∩ {y | k y ≤ 0} := by
      refine union_subset ?_ ?_
      · rintro _ ⟨r, hr, rfl⟩
        have hr' : |k x + r| ≤ δ := by
          rw [hx, zero_add, abs_le]
          constructor <;> linarith [hr.1, hr.2, hδ'.2]
        have hkr : k (Φ r x) = r := by
          rw [hl.height x r (by rw [hx, abs_zero]; exact hδ0.le) hr', hx, zero_add]
        obtain ⟨j, hj⟩ := (hturn x (by rw [hx]; linarith)).1 hx1
        have hra : -a ≤ k (Φ r x) := by rw [hkr]; linarith [hr.1, hδ'.2]
        refine ⟨⟨hpos _ hra, (hline hx hxC r hr).2 ((hturn _ hra).2 ⟨j, hl.turn x r j
          (by rw [hx, abs_zero]; exact hδ0.le) hr' hj⟩)⟩, show k _ ≤ 0 by rw [hkr]; exact hr.2⟩
      · rintro _ ⟨y, hy, rfl⟩
        obtain ⟨hyS, hy0⟩ := connectedComponentIn_subset _ _ hy
        obtain ⟨hRy, hRk⟩ := hRS y hyS hy0
        exact ⟨⟨hRy.1, (hold _ hRk).trans hRy.2⟩, show k _ ≤ 0 by linarith [hδ'.1]⟩
    have hek : k e ≤ -δ' := le_of_not_gt fun hlt => (show 0 < P.height e from
      haP (show -a ≤ k e by linarith [hδ'.2])).ne' he
    exact ⟨e, hU.subset_connectedComponentIn (.inl ⟨0, ⟨by linarith [hδ'.1], le_rfl⟩,
      hl.map_zero x⟩)
      hUS (.inr ⟨e, heC, hRfix e hek⟩), he⟩
  · -- crossings
    have hθ''d : ∀ w, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ'' x w) =
        sg * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) v' x w) := fun w => by
      have hF : HasFDerivAt (fun r => sg * r + 2 * π * n) (sg • ContinuousLinearMap.id ℝ ℝ)
          (v' x) :=
        (((ContinuousLinearMap.id ℝ ℝ).hasFDerivAt).const_smul sg).add_const _
      exact DFunLike.congr_fun (hF.hasMFDerivAt.comp x
        (((hv'.contMDiff x).mdifferentiableAt (by simp :
          (∞ : WithTop ℕ∞) ≠ 0))).hasMFDerivAt).mfderiv w
    rcases le_or_gt (k x) (-δ') with hle | hgt
    · have h1' : φ' x = 1 := (hold x hle).symm.trans h1
      rcases h.crossing x hx h1' with hd | hev
      · left
        rcases hle.lt_or_eq with hlt | heq
        · rw [EventuallyEq.mfderiv_eq (f := θ') ((hkc.continuousAt.eventually
            (eventually_lt_nhds hlt)).mono fun y hy => hsame y hy.le)]
          exact hd
        · rw [hθ''d, hv'.mfderiv_end x heq]
          have hF : HasFDerivAt (fun r => sg * r + 2 * π * m) (sg • ContinuousLinearMap.id ℝ ℝ)
              (θ' x) := (((ContinuousLinearMap.id ℝ ℝ).hasFDerivAt).const_smul sg).add_const _
          rw [show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) v x (X x)) =
            sg * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ' x (X x)) from
            DFunLike.congr_fun (hF.hasMFDerivAt.comp x (((h.contMDiff x).mdifferentiableAt
              (by simp : (∞ : WithTop ℕ∞) ≠ 0))).hasMFDerivAt).mfderiv (X x),
            ← mul_assoc, hsg2, one_mul]
          exact hd
      · right
        have hsmall : ∀ᶠ s in 𝓝[<] (0 : ℝ), |k x + s| ≤ δ ∨ k x ≤ -δ := by
          rcases le_or_gt (k x) (-δ) with h0 | h0
          · exact Eventually.of_forall fun _ => .inr h0
          · filter_upwards [Ioo_mem_nhdsLT (show -δ - k x < (0 : ℝ) by linarith)] with s hs
            exact .inl (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2, hx.2]⟩)
        have hcts : ∀ᶠ s in 𝓝[<] (0 : ℝ), k (Φ s x) ≤ -δ' := by
          rcases hle.lt_or_eq with hlt | heq
          · exact ((hkc.comp (hl.continuous.comp (continuous_id.prodMk continuous_const))
              ).continuousAt.eventually (eventually_lt_nhds
                (show k (Φ 0 x) < -δ' by rw [hl.map_zero]; exact hlt))).filter_mono
              nhdsWithin_le_nhds |>.mono fun s hs => hs.le
          · filter_upwards [hsmall, self_mem_nhdsWithin] with s hs hneg
            rcases hs with hs | hs
            · rw [hl.height x s (abs_le.2 ⟨by linarith [hδ'.2], by linarith [hδ'.1, hδ'.2]⟩)
                hs, heq]
              linarith [show s < 0 from hneg]
            · linarith [hδ'.2]
        filter_upwards [hev, hcts] with s hs hsk
        exact (hold _ hsk).trans hs
    · have hxI : k x ∈ Icc (-δ') 0 := ⟨hgt.le, hx.2⟩
      have hxa : -a ≤ k x := hx.1.le
      by_cases hC : lineFoot Φ k x ∈ D ∪ A
      · left
        rw [hθ''d]
        have hv0 := hv'.eq_zero x hxI hC ((hturn'' x hxa).1 h1)
        exact mul_ne_zero (by rcases hsg with h0 | h0 <;> simp [h0])
          (hv'.slope_neg x ⟨hgt, hx.2⟩ hC hv0).ne
      · right
        have hx' : k x ∈ Icc (-δ) 0 := ⟨by linarith [hδ'.2], hx.2⟩
        obtain ⟨hp0, hpx⟩ := hvl.lineFoot_of_mem hx'
        set p := lineFoot Φ k x
        obtain ⟨j, hj⟩ := (hturn x hxa).1 ((hturnv x hxa).2
          ((hv'.turn_iff_band x hxI hC).1 ((hturn'' x hxa).1 h1)))
        filter_upwards [Ioo_mem_nhdsLT (show -δ' - k x < (0 : ℝ) by linarith)] with s hs
        have hs' : s + k x ∈ Icc (-δ') 0 := ⟨by linarith [hs.1], by linarith [hs.2, hx.2]⟩
        rw [← hpx, ← hvl.map_add]
        refine (hline hp0 hC _ hs').2 ?_
        rw [hvl.map_add, hpx]
        have hks : |k x + s| ≤ δ := abs_le.2
          ⟨by linarith [hs.1, hδ'.2], by linarith [hs.2, hx.2]⟩
        have hxd : |k x| ≤ δ := abs_le.2 ⟨hx'.1, by linarith [hx.2]⟩
        refine (hturn _ ?_).2 ⟨j, hl.turn x s j hxd hks hj⟩
        rw [hl.height x s hxd hks]
        linarith [hs.1, hδ'.2]
  · -- a clean point in the component
    set F'' := E ∩ {y | φ'' y ≠ 1}
    have hF : E ∩ {y | φ' y ≠ 1} ⊆ F'' := fun y hy => ⟨hy.1, fun hy1 =>
      hy.2 ((hbody y (show 0 ≤ k y by rw [show k y = 0 from hy.1])).1 hy1).1⟩
    have hgood : ∀ x', x' ∈ E ∩ {y | φ' y ≠ 1} → x' ∉ D →
        ∃ p ∈ connectedComponentIn F'' x', ∀ s ∈ Icc (-a) 0, φ'' (Φ s p) ≠ 1 := by
      intro x' hx' hxD
      obtain ⟨p, hp, hpline⟩ := h.clean x' hx'.1 hx'.2
      have hpE := connectedComponentIn_subset _ _ hp
      refine ⟨p, connectedComponentIn_mono x' hF hp, fun s hs h0 => ?_⟩
      have hpC : p ∉ D ∪ A := by
        rintro (hD | hA)
        · refine hxD (((hg.subset_or_disjoint_of_disjoint_rim hE hgE
            (C := connectedComponentIn (E ∩ {y | φ' y ≠ 1}) x') isPreconnected_connectedComponentIn
            (fun y hy => (connectedComponentIn_subset _ _ hy).1)
            (disjoint_left.2 fun y hy hys => (connectedComponentIn_subset _ _ hy).2
              (hgC hys).2.2)).resolve_right fun hd => disjoint_left.1 hd hp
                (image_mono ball_subset_closedBall hD)) (mem_connectedComponentIn hx'))
        · exact hpE.2 (hA1 p hA)
      rcases le_or_gt (-δ') s with hs' | hs'
      · exact hpline s hs ((hline hpE.1 hpC s ⟨hs', hs.2⟩).1 h0)
      · refine hpline s hs ((hold _ ?_).symm.trans h0)
        rcases le_or_gt (k (Φ s p)) (-δ') with h2 | h2
        · exact h2
        · exfalso
          rw [hheight p hpE.1 s hs] at h2
          linarith
    by_cases hxg : x ∈ g '' closedBall 0 1
    · obtain ⟨p₀, hp₀⟩ : γ.Nonempty := ⟨_, hgone⟩
      have hp00 : k p₀ = 0 := (hgC hp₀).1
      obtain ⟨W, hW, hpW, hWU, hpre, hcl⟩ := hhalf p₀ hp₀ ({0} ×ˢ Iio 0)
        ((convex_singleton 0).prod (convex_Iio 0))
        (by rw [closure_prod_eq, closure_Iio]; simp [hp00, hvγ p₀ hp₀])
        _ ((isOpen_lt hv.continuous.abs continuous_const).mem_nhds
          (show |v p₀| < π by simp [hvγ p₀ hp₀, pi_pos]))
      set T := W ∩ (fun y => (k y, v y)) ⁻¹' ({0} ×ˢ Iio 0)
      have hTE : ∀ y ∈ T, y ∈ E ∩ {y | φ' y ≠ 1} ∧ y ∉ D := by
        rintro y ⟨hyW, (hy0 : k y = 0), (hyv : v y < 0)⟩
        refine ⟨⟨hy0, fun hy1 => ?_⟩, fun hD => (hDgap y hD).1.not_gt hyv⟩
        obtain ⟨j, hj⟩ := (hturnv y (by rw [hy0]; linarith)).1 hy1
        obtain rfl := eq_of_turn_of_abs_sub_lt (n := 0) hj (by
          simpa using (show |v y| < π from hWU hyW))
        simp [hj] at hyv
      obtain ⟨y, hy⟩ := closure_nonempty_iff.1 ⟨p₀, hcl⟩
      obtain ⟨p, hp, hpline⟩ := hgood y (hTE y hy).1 (hTE y hy).2
      have hgF : g '' closedBall 0 1 ⊆ F'' := fun w hw => by
        have hw0 : k w = 0 := mapsTo_iff_image_subset.1 hgE hw
        refine ⟨hw0, fun hw1 => ?_⟩
        obtain ⟨hw1', hwA⟩ := (hbody w hw0.ge).1 hw1
        rw [← hunion] at hw
        rcases hw with hD | hR
        · exact disjoint_left.1 hfree hD ⟨hw0, hpos w (by rw [hw0]; linarith), hw1'⟩
        · exact hwA hR.1
      have hins : IsPreconnected (insert p₀ T) := hpre.subset_closure (subset_insert _ _)
        (insert_subset hcl subset_closure)
      have hconn : IsPreconnected (g '' closedBall 0 1 ∪ insert p₀ T) :=
        hg.isPreconnected_image.union p₀ (image_mono sphere_subset_closedBall hp₀)
          (mem_insert _ _) hins
      have hall : g '' closedBall 0 1 ∪ insert p₀ T ⊆ F'' := union_subset hgF (insert_subset
        (hgF (image_mono sphere_subset_closedBall hp₀)) fun w hw => hF (hTE w hw).1)
      refine ⟨p, ?_, hpline⟩
      rw [connectedComponentIn_eq
        (hconn.subset_connectedComponentIn (.inl hxg) hall (.inr (mem_insert_of_mem _ hy)))]
      exact hp
    · refine hgood x ⟨hx, fun hx1 => hxg ?_⟩ fun hD => hxg (image_mono ball_subset_closedBall hD)
      by_contra hne'
      refine h1 ((hbody x hx.ge).2 ⟨hx1, fun hxA => hne' ?_⟩)
      exact image_mono sphere_subset_closedBall (hAedge.subset ⟨hxA, hx⟩)
  · -- fewer circles
    have hsub : E ∩ P.sheet φ'' ⊆ C₀ := fun y hy => ⟨hy.1, hy.2.1,
      ((hbody y (show 0 ≤ k y by rw [show k y = 0 from hy.1])).1 hy.2.2).1⟩
    have hclosed : IsClosed (E ∩ P.sheet φ'') :=
      (isClosed_eq hkc continuous_const).inter hφ''.isCompact_sheet.isClosed
    have hev : ∀ w ∈ E ∩ P.sheet φ'', ∀ᶠ y in 𝓝 w, y ∈ C₀ → y ∈ E ∩ P.sheet φ'' := fun w hw => by
      have hwA := ((hbody w (show 0 ≤ k w by rw [show k w = 0 from hw.1])).1 hw.2.2).2
      filter_upwards [hAc.isOpen_compl.mem_nhds hwA] with y hy hyC
      exact ⟨hyC.1, hyC.2.1,
        (hbody y (show 0 ≤ k y by rw [show k y = 0 from hyC.1])).2 ⟨hyC.2.2, hy⟩⟩
    refine ncard_lt_ncard ⟨?_, fun hle => ?_⟩ (finite_image_connectedComponentIn hC hA)
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨z, hsub hz, (connectedComponentIn_of_clopen hsub hclosed hev hz).symm⟩
    · obtain ⟨z, hz, hze⟩ := hle (mem_image_of_mem _ (hgC hgone))
      have h1z : g 1 ∈ E ∩ P.sheet φ'' := connectedComponentIn_subset _ _
        (hze.symm ▸ mem_connectedComponentIn (hgC hgone))
      exact hDA h1z.1 h1z.2.2 (.inr (image_mono sphere_subset_closedBall (hGs.superset hgone)))

/-- **No trivial circle.** A stage has one without circles on the edge that bound discs there. -/
theorem exists_clean (h : IsCollarStage P φ k a Φ X φ' θ' δ) (hk : P.IsBody k)
    (haP : {x | -a ≤ k x} ⊆ {x | 0 < P.height x})
    (hheight : ∀ p, k p = 0 → ∀ s ∈ Icc (-a) 0, k (Φ s p) = s)
    (hdisc : ∀ g : ℂ → SphereThree, IsDiscMap g → MapsTo g (closedBall 0 1) {x | k x = 0} →
      g '' sphere 0 1 ⊆ P.sheet φ → ∃ G : ℂ → SphereThree, IsDiscMap G ∧
        G '' sphere 0 1 = g '' sphere 0 1 ∧
        MapsTo G (closedBall 0 1) {x | 0 ≤ k x ∧ φ x = 1} ∧ MapsTo G (ball 0 1) {x | 0 < k x} ∧
        ∀ x ∈ G '' closedBall 0 1, ∀ᶠ y in 𝓝 x, 0 ≤ k y → φ y = 1 →
          y ∈ G '' closedBall 0 1) :
    ∃ φ'' θ'' δ'', IsCollarStage P φ k a Φ X φ'' θ'' δ'' ∧
      ∀ f : ℂ → SphereThree, ContinuousOn f (closedBall 0 1) →
        MapsTo f (closedBall 0 1) {x | k x = 0} → InjOn f (sphere 0 1) →
        ¬ MapsTo f (sphere 0 1) (P.sheet φ'') := by
  induction hn : (connectedComponentIn ({x | k x = 0} ∩ P.sheet φ') ''
      ({x | k x = 0} ∩ P.sheet φ')).ncard using Nat.strong_induction_on generalizing φ' θ' δ with
  | _ n ih =>
    by_cases hclean : ∀ f : ℂ → SphereThree, ContinuousOn f (closedBall 0 1) →
        MapsTo f (closedBall 0 1) {x | k x = 0} → InjOn f (sphere 0 1) →
        ¬ MapsTo f (sphere 0 1) (P.sheet φ')
    · exact ⟨φ', θ', δ, h, hclean⟩
    push Not at hclean
    obtain ⟨f, hf, hfE, hfi, hfS⟩ := hclean
    obtain ⟨φ'', θ'', δ'', h'', hlt⟩ := h.exists_lt hk haP hheight hdisc hf hfE hfi hfS
    exact ih _ (hn ▸ hlt) h'' rfl

end IsCollarStage

end Canon.Sutured

end
