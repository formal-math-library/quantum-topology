/-
A circle that does not separate a boundary surface, with a strip next to it in the manifold.
-/
import Canon.Lemmas.FundamentalGroup.ConjLoop
import Canon.Lemmas.Topology.DiscCone
import Canon.Manifold3.Fibration.Proofs.NonseparatingPiece
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Capped
import Canon.Other.Proofs.Lemmas.Manifold.Surface.NullhomotopicCurve
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.OfAction
import Canon.Other.Proofs.Lemmas.Topology.PathClassCast
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.OfBand

/-!
# A non-separating circle in a boundary surface

When a closed connected boundary surface of a compact 3-manifold carries its fundamental group and
has a non-trivial homomorphism to the integers, the surface of the line action meets it in circles,
one of which does not separate it.  That circle is not null-homotopic, and it has a strip in the
manifold that retreats to a collar of it in the boundary, with a smooth height.

## Main results

* `Canon.HasPlaneCharts.contractibleSpace_of_nullhomotopic`
* `Manifold3.exists_nonseparating_curve`
-/

noncomputable section

open Set Function Topology Metric
open scoped unitInterval Manifold ContDiff
open Path.Homotopic (Quotient)

namespace Canon

/-- A surface with a null-homotopic simple closed curve that does not separate is contractible. -/
theorem HasPlaneCharts.contractibleSpace_of_nullhomotopic {X : Type*} [TopologicalSpace X]
    [T2Space X] (hX : HasPlaneCharts X) {γ : C(Circle, X)} (hγ : Injective γ)
    (hn : γ.Nullhomotopic) (hc : IsPreconnected (range γ)ᶜ) : ContractibleSpace X := by
  classical
  obtain ⟨g, hg⟩ := Circle.exists_extension_closedBall_of_nullhomotopic hn
  let F : ℂ → X := fun z => if hz : z ∈ closedBall (0 : ℂ) 1 then g ⟨z, hz⟩ else γ 1
  have hFγ : ∀ u : Circle, F u = γ u := fun u =>
    (dif_pos (Circle.toClosedBall u).2).trans (hg u)
  have hFim : F '' sphere 0 1 = range γ := by
    ext b
    refine ⟨?_, fun ⟨u, hu⟩ => ⟨u, by simp [Circle.norm_coe], (hFγ u).trans hu⟩⟩
    rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, hz⟩, (hFγ ⟨z, hz⟩).symm⟩
  have hFc : ContinuousOn F (closedBall 0 1) :=
    continuousOn_iff_continuous_domRestrict.2 (g.continuous.congr fun z => (show F z = g ⟨z, z.2⟩ from dif_pos z.2).symm)
  obtain ⟨G, hG, hGs⟩ := exists_isDiscMap_of_injOn_sphere hX hFc fun z hz w hw h => by
    have h' : γ (⟨z, hz⟩ : Circle) = γ (⟨w, hw⟩ : Circle) :=
      (hFγ ⟨z, hz⟩).symm.trans (h.trans (hFγ ⟨w, hw⟩))
    exact congrArg Subtype.val (hγ h')
  rw [hFim] at hGs
  have hball : G '' ball 0 1 ⊆ (range γ)ᶜ := by
    rw [← hGs]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
    rw [hG.injOn (sphere_subset_closedBall hw) (ball_subset_closedBall hz) hwz] at hw
    rw [mem_ball_zero_iff] at hz
    exact hz.ne (mem_sphere_zero_iff_norm.1 hw)
  have hcov : univ = G '' closedBall 0 1 := by
    refine (eq_univ_of_forall fun x => ?_).symm
    by_contra hx
    have hxγ : x ∈ (range γ)ᶜ := fun h => hx (image_mono sphere_subset_closedBall (hGs.ge h))
    obtain ⟨y, -, hy1, hy2⟩ := hc (G '' ball 0 1) (G '' closedBall 0 1)ᶜ (hG.isOpen_image_ball hX)
      hG.isCompact_image.isClosed.isOpen_compl (fun y hy => by
        by_cases h : y ∈ G '' closedBall 0 1
        · obtain ⟨z, hz, rfl⟩ := h
          rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
          · exact Or.inl (mem_image_of_mem G (mem_ball_zero_iff.2 h))
          · exact absurd (hGs.le (mem_image_of_mem G (mem_sphere_zero_iff_norm.2 h))) hy
        · exact Or.inr h)
      ⟨G 0, hball (mem_image_of_mem G (mem_ball_self one_pos)),
        mem_image_of_mem G (mem_ball_self one_pos)⟩ ⟨x, hxγ, hx⟩
    exact hy2 (image_mono ball_subset_closedBall hy1)
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall 0 1).contractibleSpace ⟨0, by simp⟩
  let e : closedBall (0 : ℂ) 1 ≃ₜ X := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun z => G z) ⟨fun z w h => Subtype.ext (hG.injOn z.2 w.2 h),
      fun x => by
        obtain ⟨z, hz, rfl⟩ := hcov.le (mem_univ x)
        exact ⟨⟨z, hz⟩, rfl⟩⟩)
    (hG.continuousOn.comp_continuous continuous_subtype_val fun z => z.2)
  exact e.symm.contractibleSpace

end Canon

namespace Manifold3

open Canon

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]

/-- **A circle that does not separate a boundary surface**, with a collar in the surface and a
strip in the manifold that retreats to it. -/
theorem exists_nonseparating_curve [PathConnectedSpace X] {C₀ : Set X}
    (hC₀ : C₀ ⊆ manifoldBoundary 3 X) (hcl : IsClosed C₀)
    (hrest : IsClosed (manifoldBoundary 3 X \ C₀)) [PathConnectedSpace ↥C₀]
    (hplane : HasPlaneCharts ↥C₀) (x₀ : ↥C₀)
    (hbij : Bijective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥C₀, X)) x₀))
    {χ : FundamentalGroup ↥C₀ x₀ →* Multiplicative ℤ} (hχ : χ ≠ 1) :
    ∃ (Γ : TwoSidedCut ↥C₀) (γ : C(Circle, ↥C₀)) (U : Set X) (lev : X → ℝ),
      Injective γ ∧ range γ = Γ.surface ∧ IsPreconnected Γ.surfaceᶜ ∧ ¬ γ.Nullhomotopic ∧
      IsOpen U ∧ ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lev U ∧ (∀ x ∈ U, lev x ∈ Ioo (-1) 1) ∧
      (∀ y : ↥C₀, (y : X) ∈ U ↔ y ∈ range Γ.collar) ∧
      (∀ s t, lev (Γ.collar (s, t) : X) = (openLevel t : ℝ) / 3) ∧
      (∀ x ∈ U, ∃ y ∈ U ∩ C₀, ∃ η : Path x y, ∀ t, η t ∈ U) ∧
      ∀ x y : X, x ∈ U ∩ C₀ → y ∈ U ∩ C₀ → ∀ ζ : Path x y, (∀ t, ζ t ∈ U) →
        ∃ ζ' : Path x y, (∀ t, ζ' t ∈ U ∩ C₀) ∧ ζ.Homotopic ζ' := by
  classical
  have : LocallyPathConnectedSpace ↥C₀ := hplane.locallyPathConnectedSpace
  have : CompactSpace ↥C₀ := isCompact_iff_compactSpace.1 hcl.isCompact
  let ι : C(↥C₀, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let iso := MulEquiv.ofBijective (FundamentalGroup.map ι x₀) hbij
  let ψ : FundamentalGroup X (x₀ : X) →* Multiplicative ℤ := χ.comp iso.symm.toMonoidHom
  let _ : MulAction (FundamentalGroup X (x₀ : X)) ℤ :=
    { smul := fun g n => (ψ g).toAdd + n
      one_smul := fun n => by show (ψ 1).toAdd + n = n; rw [map_one, toAdd_one, zero_add]
      mul_smul := fun g h n => by
        show (ψ (g * h)).toAdd + n = (ψ g).toAdd + ((ψ h).toAdd + n)
        rw [map_mul, toAdd_mul, add_assoc] }
  -- the surface of the line action
  have hadj : TreeSplitting.PreservesAdj (FundamentalGroup X (x₀ : X)) (SimpleGraph.hasse ℤ) :=
    fun g _ _ h => SimpleGraph.hasse_int_adj_add _ h
  have hinv : TreeSplitting.NoInversion (FundamentalGroup X (x₀ : X)) (SimpleGraph.hasse ℤ) :=
    fun g u v h (hu : (ψ g).toAdd + u = v) (hv : (ψ g).toAdd + v = u) => by
      have := SimpleGraph.hasse_int_adj.1 h
      omega
  obtain ⟨S, ⟨hS, ⟨Lc⟩, -⟩, -⟩ := exists_isLabelledSurface_of_action (M := X) (x₀ := (x₀ : X))
    SimpleGraph.isTree_hasse_int hadj hinv (W₀ := ∅)
    { toFun := fun _ h => h.elim
      map_loop := fun _ h => h.elim
      map_path := fun _ _ h => h.elim } (Or.inl rfl)
  obtain ⟨hScl, V, f, hV, hf, hSf, hreg⟩ := id hS
  obtain ⟨ε, r, k, hε, hk, hkV, hSk, hr, hrk, hk0, hkb⟩ :=
    IsSmoothTwoSidedSurface.exists_productNeighbourhood hScl hV hf hSf hreg
  have hkC : ∀ s t, k (s, t) ∈ C₀ ↔ (s : X) ∈ C₀ := fun s t => by
    by_cases hs : (s : X) ∈ manifoldBoundary 3 X
    swap
    · exact iff_of_false (fun h => hs <| by
        rw [manifoldBoundary_eq_boundary, ← hkb s t, ← manifoldBoundary_eq_boundary]
        exact hC₀ h) fun h => hs (hC₀ h)
    have hfib : range (fun u => k (s, u)) ⊆ C₀ ∪ (manifoldBoundary 3 X \ C₀) :=
      range_subset_iff.2 fun u => by
        have : k (s, u) ∈ manifoldBoundary 3 X := by
          rw [manifoldBoundary_eq_boundary] at hs ⊢
          exact (hkb s u).2 hs
        tauto
    have hpc : IsPreconnected (range fun u : Ioo (-1 : ℝ) 1 => k (s, u)) :=
      have : PreconnectedSpace (Ioo (-1 : ℝ) 1) :=
        isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
      isPreconnected_range (hk.continuous.comp (continuous_const.prodMk continuous_id))
    have hkey : ∀ a b, k (s, a) ∈ C₀ → k (s, b) ∈ C₀ := fun a b ha => by
      by_contra hb
      obtain ⟨y, -, hy, hy'⟩ := isPreconnected_closed_iff.1 hpc _ _ hcl hrest hfib
        ⟨_, mem_range_self a, ha⟩ ⟨_, mem_range_self b, (hfib (mem_range_self b)).resolve_left hb⟩
      exact hy'.2 hy
    have h0 := hk0 s
    exact ⟨fun h => h0 ▸ hkey t _ h, fun h => hkey _ t (h0.symm ▸ h)⟩
  -- its circles in the boundary surface
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) X
  have : CompactSpace ↥S := isCompact_iff_compactSpace.1 hScl.isCompact
  obtain ⟨κ, _, ⟨B⟩⟩ := hS.isTopologicalManifoldWithBoundary.nonempty_circleBoundary
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  let circ : κ → C(Circle, X) := fun i =>
    ⟨fun z => (B.circle i z : X), continuous_subtype_val.comp (B.circle i).continuous⟩
  have hcircb : ∀ i z, circ i z ∈ manifoldBoundary 3 X := fun i z =>
    (hS.mem_boundary_iff _).1 (B.iUnion_circle.le (mem_iUnion.2 ⟨i, z, rfl⟩))
  have hcircC : ∀ i, circ i 1 ∈ C₀ → range (circ i) ⊆ C₀ := fun i h => by
    rintro _ ⟨z, rfl⟩
    by_contra hz
    obtain ⟨y, -, hy, hy'⟩ := isPreconnected_closed_iff.1
      (isPreconnected_range (circ i).continuous) _ _ hcl hrest
      (range_subset_iff.2 fun w => by have := hcircb i w; tauto)
      ⟨_, mem_range_self 1, h⟩ ⟨_, mem_range_self z, hcircb i z, hz⟩
    exact hy'.2 hy
  have hcirc_inj : ∀ i j z w, circ i z = circ j w → i = j ∧ z = w := fun i j z w h => by
    have h' : B.circle i z = B.circle j w := Subtype.ext h
    by_cases hij : i = j
    · subst hij
      exact ⟨rfl, B.circle_injective i h'⟩
    · exact absurd ⟨w, h'.symm⟩ (disjoint_left.1 (B.disjoint_circle hij) (mem_range_self z))
  let φ : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (orderIsoIooNegOneOne ℝ).toHomeomorph
  let L : Set ↥C₀ := Subtype.val ⁻¹' S
  let D : TwoSidedCut ↥C₀ :=
    { surface := L
      collar := fun q => ⟨k (⟨(q.1 : ↥C₀), q.1.2⟩, φ q.2), (hkC _ _).2 q.1.1.2⟩
      isCompact := (hScl.preimage continuous_subtype_val).isCompact
      isOpenEmbedding := by
        constructor
        · refine IsEmbedding.of_comp (Continuous.subtype_mk (hk.continuous.comp
            ((Continuous.subtype_mk (continuous_subtype_val.comp
              (continuous_subtype_val.comp continuous_fst)) _).prodMk
              (φ.continuous.comp continuous_snd))) _) continuous_subtype_val ?_
          exact hk.isEmbedding.comp (((IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).codRestrict
            S fun q : L => q.2).prodMap φ.isEmbedding)
        · rw [show range _ = Subtype.val ⁻¹' range k from ?_]
          · exact hk.isOpen_range.preimage continuous_subtype_val
          refine Subset.antisymm (range_subset_iff.2 fun q => mem_range_self _) ?_
          rintro y ⟨⟨s, t⟩, hst⟩
          have hsC : (s : X) ∈ C₀ := (hkC s t).1 (hst ▸ y.2)
          exact ⟨(⟨⟨s, hsC⟩, s.2⟩, φ.symm t), Subtype.ext (by simpa using hst)⟩
      collar_zero := fun q => Subtype.ext (by
        show k (_, φ 0) = _
        rw [show φ 0 = ⟨0, by simp⟩ from Subtype.ext
          (by simp [φ, orderIsoIooNegOneOne, Set.codRestrict]), hk0]) }
  let L' : Labelling (fun g n => (χ g).toAdd + n) D.surfaceᶜ :=
    { toFun := fun x hx p => Lc.toFun (x : X) hx (p.map ι)
      map_loop := fun x hx g p => by
        show Lc.toFun _ _ ((Path.Homotopic.Quotient.trans g.toPath p).map ι) = _
        rw [quotient_map_trans]
        refine (Lc.map_loop _ _ (FundamentalGroup.map ι x₀ g) _).trans ?_
        show (χ (iso.symm (iso g)⁻¹)).toAdd + _ = _
        rw [← map_inv, iso.symm_apply_apply]
        rfl
      map_path := fun x y hx hy p η hη => by
        show Lc.toFun _ _ ((Path.Homotopic.Quotient.trans p (.mk η)).map ι) = _
        rw [quotient_map_trans, ← Path.Homotopic.Quotient.mk_map]
        exact Lc.map_path _ _ _ _ _ (η.map continuous_subtype_val) hη }
  let κ' := {i : κ // circ i 1 ∈ C₀}
  let K : κ' → Set ↥C₀ := fun i => Subtype.val ⁻¹' range (circ i.1)
  let γ : κ' → C(Circle, ↥C₀) := fun i =>
    ⟨fun z => ⟨circ i.1 z, hcircC i.1 i.2 (mem_range_self z)⟩,
      (circ i.1).continuous.subtype_mk _⟩
  have hKγ : ∀ i, K i = range (γ i) := fun i => by
    ext y
    exact ⟨fun ⟨z, hz⟩ => ⟨z, Subtype.ext hz⟩, fun ⟨z, hz⟩ => ⟨z, congrArg Subtype.val hz⟩⟩
  obtain ⟨i, hi⟩ := D.exists_isPreconnected_compl hplane.exists_nhds_loops_nullhomotopic K
    (fun i => (isCompact_range (circ i.1).continuous).isClosed.preimage continuous_subtype_val)
    (fun i => by rw [hKγ]; exact range_nonempty _)
    (fun i j hij => disjoint_left.2 fun y ⟨z, hz⟩ ⟨w, hw⟩ =>
      hij (Subtype.ext (hcirc_inj _ _ _ _ (hz.trans hw.symm)).1))
    (by
      ext y
      simp only [mem_iUnion]
      constructor
      · rintro ⟨i, z, hz⟩
        show (y : X) ∈ S
        rw [← hz]
        exact (B.circle i.1 z).2
      · intro hy
        obtain ⟨i, z, hz⟩ : ∃ i, (y : X) ∈ range (circ i) := by
          obtain ⟨i, z, hz⟩ := mem_iUnion.1 (B.iUnion_circle.ge
            ((hS.mem_boundary_iff ⟨y, hy⟩).2 (hC₀ y.2)))
          exact ⟨i, z, congrArg Subtype.val hz⟩
        have h1 : circ i 1 ∈ C₀ := by
          by_contra h
          obtain ⟨w, -, hw, hw'⟩ := isPreconnected_closed_iff.1
            (isPreconnected_range (circ i).continuous) _ _ hcl hrest
            (range_subset_iff.2 fun w => by have := hcircb i w; tauto)
            ⟨_, mem_range_self z, hz ▸ y.2⟩ ⟨_, mem_range_self 1, hcircb i 1, h⟩
          exact hw'.2 hw
        exact ⟨⟨i, h1⟩, z, hz⟩)
    (fun i => by
      rw [hKγ]
      exact isPathConnected_range (γ i).continuous) hχ L'
  -- the collar of that circle
  let O : Set X := (⋃ j ∈ ({i.1}ᶜ : Set κ), range (circ j))ᶜ
  have hO : IsOpen O := ((toFinite _).isClosed_biUnion fun j _ =>
    (isCompact_range (circ j).continuous).isClosed).isOpen_compl
  have hOK : ∀ q : L, ((q : ↥C₀) : X) ∈ O ↔ (q : ↥C₀) ∈ K i := fun q => by
    refine ⟨fun h => ?_, fun ⟨z, hz⟩ h => ?_⟩
    · obtain ⟨j, z, hz⟩ := mem_iUnion.1 (B.iUnion_circle.ge
        ((hS.mem_boundary_iff ⟨(q : ↥C₀), q.2⟩).2 (hC₀ q.1.2)))
      have hz' : circ j z = ((q : ↥C₀) : X) := congrArg Subtype.val hz
      by_cases hj : j = i.1
      · exact ⟨z, hj ▸ hz'⟩
      · exact absurd (mem_biUnion (x := j) (t := fun j => range (circ j))
          (show j ∈ ({i.1}ᶜ : Set κ) from hj) ⟨z, hz'⟩) h
    · obtain ⟨j, hj, w, hw⟩ := mem_iUnion₂.1 h
      exact hj (hcirc_inj _ _ _ _ (hw.trans hz.symm)).1
  have hKL : ∀ y ∈ K i, y ∈ L := fun y ⟨z, hz⟩ => by
    show (y : X) ∈ S
    rw [← hz]
    exact (B.circle i.1 z).2
  let e : K i × ℝ → L × ℝ := Prod.map (fun y => ⟨y, hKL _ y.2⟩) id
  have he : IsEmbedding e := ((IsEmbedding.subtypeVal).codRestrict L fun y => hKL _ y.2).prodMap
    IsEmbedding.id
  let Γ : TwoSidedCut ↥C₀ :=
    { surface := K i
      collar := D.collar ∘ e
      isCompact := ((isCompact_range (circ i.1).continuous).isClosed.preimage
        continuous_subtype_val).isCompact
      isOpenEmbedding := by
        refine ⟨D.isOpenEmbedding.isEmbedding.comp he, ?_⟩
        rw [range_comp]
        refine D.isOpenEmbedding.isOpenMap _ ?_
        rw [show range e = ((fun q : L => ((q : ↥C₀) : X)) ⁻¹' O) ×ˢ univ from ?_]
        · exact (hO.preimage (continuous_subtype_val.comp continuous_subtype_val)).prod isOpen_univ
        refine Subset.antisymm (range_subset_iff.2 fun q => ⟨(hOK _).2 q.1.2, trivial⟩) ?_
        rintro ⟨s, t⟩ ⟨hs, -⟩
        exact ⟨(⟨s, (hOK s).1 hs⟩, t), rfl⟩
      collar_zero := fun q => D.collar_zero ⟨q, hKL _ q.2⟩ }
  -- the strip
  obtain ⟨c, ρ, τ, -, hc, hTc, -⟩ := IsSmoothTwoSidedSurface.exists_boundaryCollar
    (M := X) (S := ∅) (U := ∅) (f := fun _ => (0 : ℝ)) isClosed_empty isOpen_empty
    contMDiffOn_const (by simp) (fun x hx => hx.elim)
  have hρ : ContinuousOn ρ (range c) := hc.smooth_proj.continuousOn
  have hρb : ∀ a (ha : a ∈ manifoldBoundary 3 X), ρ a = a := fun a ha =>
    (congrArg ρ (hc.apply_zero ⟨a, ha⟩).symm).trans (hc.proj_apply _)
  let W : Set X := (manifoldBoundary 3 X \ C₀)ᶜ ∩ (range k ∩ r ⁻¹' O)
  have hW : IsOpen W := hrest.isOpen_compl.inter
    (hr.continuousOn.isOpen_inter_preimage hk.isOpen_range hO)
  let U : Set X := range c ∩ ρ ⁻¹' W
  let eC := hc.isOpenEmbedding.isEmbedding.toHomeomorph
  have hρU : ∀ x ∈ U, ρ x ∈ C₀ ∧ ρ x ∈ range k ∧ r (ρ x) ∈ O := by
    rintro _ ⟨⟨q, rfl⟩, hq⟩
    refine ⟨?_, hq.2⟩
    by_contra h
    exact hq.1 ⟨by rw [hc.proj_apply]; exact q.1.2, h⟩
  have hUC : ∀ y : ↥C₀, (y : X) ∈ U ↔ (y : X) ∈ range k ∧ r y ∈ O := fun y => by
    constructor
    · intro h
      simpa [hρb _ (hC₀ y.2)] using (hρU _ h).2
    · intro h
      refine ⟨hTc (hC₀ y.2), ?_⟩
      show ρ y ∈ W
      rw [hρb _ (hC₀ y.2)]
      exact ⟨fun h' => h'.2 y.2, h⟩
  let lev : X → ℝ := fun x => f (ρ x) / (3 * ε)
  have hσk : ∀ s t, f (k (s, t)) / (3 * ε) = (t : ℝ) / 3 := fun s t => by
    rw [(hrk s t).2]
    field_simp
  -- the push along the collar
  let push : I → range c → X := fun u x =>
    c ((eC.symm x).1,
      ⟨(1 - u) * (eC.symm x).2,
        mul_nonneg (by linarith [u.2.2]) (eC.symm x).2.2.1,
        (mul_le_of_le_one_left (eC.symm x).2.2.1
          (by linarith [u.2.1])).trans_lt
          (eC.symm x).2.2.2⟩)
  have hpush : Continuous fun q : I × range c => push q.1 q.2 :=
    hc.isOpenEmbedding.continuous.comp
      ((continuous_fst.comp (eC.symm.continuous.comp continuous_snd)).prodMk
        (Continuous.subtype_mk (((continuous_const.sub
          (continuous_subtype_val.comp continuous_fst)).mul (continuous_subtype_val.comp
            (continuous_snd.comp (eC.symm.continuous.comp continuous_snd))))) _))
  have hce : ∀ x : range c, c (eC.symm x) = x := fun x =>
    congrArg Subtype.val (eC.apply_symm_apply x)
  have hρe : ∀ x : range c,
      ρ x = ((eC.symm x).1 : X) := fun x => by
    conv_lhs => rw [← hce x, hc.proj_apply]
  have hpush0 : ∀ x : range c, push 0 x = x := fun x => by
    refine Eq.trans ?_ (hce x)
    exact congrArg c (Prod.ext rfl (Subtype.ext (by simp)))
  have hpush1 : ∀ x : range c, push 1 x = ρ x := fun x => by
    rw [hρe, ← hc.apply_zero (eC.symm x).1]
    exact congrArg c (Prod.ext rfl (Subtype.ext (by simp)))
  have hpushρ : ∀ u x, ρ (push u x) = ρ x := fun u x => by rw [hρe x]; exact hc.proj_apply _
  have hpushU : ∀ u (x : range c), (x : X) ∈ U → push u x ∈ U := fun u x hx =>
    ⟨mem_range_self _, by rw [mem_preimage, hpushρ]; exact hx.2⟩
  have hρρ : ∀ x ∈ range c, ρ (ρ x) = ρ x := fun x ⟨q, hq⟩ => by
    rw [← hq, hc.proj_apply, hρb _ q.1.2]
  have hρUC : ∀ x ∈ U, ρ x ∈ U ∩ C₀ := fun x hx =>
    ⟨⟨hTc (hC₀ (hρU x hx).1), by rw [mem_preimage, hρρ x hx.1]; exact hx.2⟩, (hρU x hx).1⟩
  refine ⟨Γ, γ i, U, lev, fun z w h => (hcirc_inj i.1 i.1 z w (Subtype.ext_iff.1 h :)).2, (hKγ i).symm,
    hi, fun hn => ?_, (hρ.isOpen_inter_preimage hc.isOpenEmbedding.isOpen_range hW), ?_,
    fun x hx => ?_, fun y => ?_, fun s t => ?_, ?_, ?_⟩
  · -- the circle is not null-homotopic
    have := hplane.contractibleSpace_of_nullhomotopic
      (fun z w h => (hcirc_inj i.1 i.1 z w (Subtype.ext_iff.1 h :)).2) hn (hKγ i ▸ hi)
    exact hχ (MonoidHom.ext fun g => by rw [Subsingleton.elim g 1, map_one, map_one])
  · exact ((hf.comp (hc.smooth_proj.mono inter_subset_left)
      fun x hx => hkV (hρU x hx).2.1).div_const _)
  · obtain ⟨⟨s, t⟩, hst⟩ := (hρU x hx).2.1
    show f (ρ x) / (3 * ε) ∈ _
    rw [← hst, hσk]
    exact ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  · rw [hUC]
    constructor
    · rintro ⟨⟨⟨s, t⟩, hst⟩, hO'⟩
      have hsC : (s : X) ∈ C₀ := (hkC s t).1 (hst ▸ y.2)
      rw [← hst, (hrk s t).1] at hO'
      exact ⟨(⟨⟨s, hsC⟩, (hOK ⟨⟨s, hsC⟩, s.2⟩).1 hO'⟩, φ.symm t),
        Subtype.ext (by simpa [Γ, D, e] using hst)⟩
    · rintro ⟨⟨s, t⟩, rfl⟩
      refine ⟨mem_range_self _, ?_⟩
      show r (k _) ∈ O
      rw [(hrk _ _).1]
      exact (hOK ⟨s, hKL _ s.2⟩).2 s.2
  · show f (ρ (Γ.collar (s, t) : X)) / (3 * ε) = _
    rw [hρb _ (hC₀ (Γ.collar (s, t)).2)]
    exact hσk _ _
  · intro x hx
    exact ⟨ρ x, hρUC x hx, ⟨⟨fun u => push u ⟨x, hx.1⟩,
      hpush.comp (continuous_id.prodMk continuous_const)⟩, hpush0 _, hpush1 _⟩,
      fun u => hpushU u _ hx⟩
  · intro x y hx hy ζ hζ
    have hend : ∀ u a (ha : a ∈ range c), a ∈ C₀ → push u ⟨a, ha⟩ = a := fun u a ha haC => by
      have he : eC.symm ⟨a, ha⟩ =
          (⟨a, hC₀ haC⟩, ⟨0, by simp⟩) :=
        eC.symm_apply_eq.2
          (Subtype.ext (hc.apply_zero ⟨a, hC₀ haC⟩).symm)
      refine Eq.trans (congrArg c (Prod.ext ?_ (Subtype.ext ?_))) (hc.apply_zero ⟨a, hC₀ haC⟩)
      · rw [he]
      · rw [he]; simp
    let g : C(I, range c) := ⟨fun t => ⟨ζ t, (hζ t).1⟩, ζ.continuous.subtype_mk _⟩
    let ζ' : Path x y := ⟨⟨fun t => ρ (ζ t),
      hρ.comp_continuous ζ.continuous fun t => (hζ t).1⟩,
      by show ρ (ζ 0) = x; rw [ζ.source, hρb _ (hC₀ hx.2)],
      by show ρ (ζ 1) = y; rw [ζ.target, hρb _ (hC₀ hy.2)]⟩
    exact ⟨ζ', fun t => hρUC _ (hζ t), ⟨
      { toFun := fun q => push q.1 (g q.2)
        continuous_toFun := hpush.comp (continuous_fst.prodMk (g.continuous.comp continuous_snd))
        map_zero_left := fun t => hpush0 _
        map_one_left := fun t => hpush1 _
        prop' := fun u t ht => by
          rcases ht with rfl | rfl
          · show push u (g 0) = ζ 0
            rw [show g 0 = ⟨x, hx.1.1⟩ from Subtype.ext ζ.source, ζ.source, hend u x _ hx.2]
          · show push u (g 1) = ζ 1
            rw [show g 1 = ⟨y, hy.1.1⟩ from Subtype.ext ζ.target, ζ.target, hend u y _ hy.2] }⟩⟩

end Manifold3

end
