/-
Cutting a compact side along a single component of the surface of a circle map.
-/
import Canon.Bridge.Proofs.Manifold3.EssentialSystem
import Canon.Manifold3.Hierarchy.Proofs.Bounded.CircleMaps
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SurfaceCut
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.InnermostDisc

/-!
# The cut along one component

The bounded surface of a map to the circle without lift on the edge of a compact side has a
component with a map of its own, with lift off it and without lift on the edge. A lift extends
across a rim that bounds a disc in the edge, so this component is no disc with such a rim.

Connected bounded injective surfaces with such a map are the cut surfaces; the cut is made along
one on which a given function with well-ordered values is least.

## Main definitions

* `NormalSurfaces.Haken.Hierarchy.IsCutSurface`

## Main results

* `NormalSurfaces.Haken.Hierarchy.exists_component_isCutSurface`
* `NormalSurfaces.Haken.Hierarchy.exists_isCutSurface`
* `NormalSurfaces.Haken.Hierarchy.exists_componentCut`
-/

noncomputable section

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

namespace NormalSurfaces.Haken.Hierarchy

open Canon Canon.Chartwise

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] {S : Set M}

/-- A cut surface of a manifold with boundary is a connected bounded injective two-sided surface
with a map to the circle that lifts off the surface and has no lift on the boundary. -/
def IsCutSurface (S : Set M) : Prop :=
  IsSmoothTwoSidedSurface S ∧ IsPi1Injective S ∧ IsConnected S ∧
    (S ∩ manifoldBoundary 3 M).Nonempty ∧
    ∃ f : C(M, Circle),
      (∃ θ : M → ℝ, ContinuousOn θ Sᶜ ∧ ∀ x ∉ S, Circle.exp (θ x) = f x) ∧
      ¬ ∃ L : M → ℝ, ContinuousOn L (manifoldBoundary 3 M) ∧
        ∀ x ∈ manifoldBoundary 3 M, Circle.exp (L x) = f x

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- The slab of a surface gives a band about its rim in the boundary. -/
private theorem exists_rim_band (D : CutFrame S) :
    ∃ b : ↥(Subtype.val ⁻¹' S : Set (manifoldBoundary 3 M)) × Ioo (-1 : ℝ) 1 →
        manifoldBoundary 3 M, IsOpenEmbedding b ∧ ∀ r, b (r, ⟨0, by norm_num⟩) = r := by
  let X := manifoldBoundary 3 M
  let R : Set X := Subtype.val ⁻¹' S
  let b : R × Ioo (-1 : ℝ) 1 → X := fun p =>
    ⟨D.slab (⟨(p.1 : X), p.1.2⟩, ⟨p.2, by constructor <;> linarith [p.2.2.1, p.2.2.2]⟩),
      (D.slab_mem_boundary _).2 p.1.1.2⟩
  have hb : IsOpenEmbedding b := by
    let P : Set (S × Ioo (-3 : ℝ) 3) := {q | (q.1 : M) ∈ X ∧ (q.2 : ℝ) ∈ Ioo (-1 : ℝ) 1}
    let k : R × Ioo (-1 : ℝ) 1 ≃ₜ P :=
      { toFun := fun p => ⟨(⟨(p.1 : X), p.1.2⟩,
          ⟨p.2, by constructor <;> linarith [p.2.2.1, p.2.2.2]⟩), p.1.1.2, p.2.2⟩
        invFun := fun q => (⟨⟨q.1.1, q.2.1⟩, q.1.1.2⟩, ⟨q.1.2, q.2.2⟩)
        left_inv := fun p => rfl
        right_inv := fun q => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have hemb : IsEmbedding b := IsEmbedding.subtypeVal.of_comp_iff.1
      ((D.isOpenEmbedding.isEmbedding.comp IsEmbedding.subtypeVal).comp k.isEmbedding)
    refine ⟨hemb, ?_⟩
    have : range b = Subtype.val ⁻¹'
        (D.slab '' {q : S × Ioo (-3 : ℝ) 3 | (q.2 : ℝ) ∈ Ioo (-1 : ℝ) 1}) := by
      ext x
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨_, p.2.2, rfl⟩
      · rintro ⟨q, hq, hqx⟩
        have hq1 : (q.1 : M) ∈ manifoldBoundary 3 M := (D.slab_mem_boundary q).1 (hqx ▸ x.2)
        exact ⟨(⟨⟨q.1, hq1⟩, q.1.2⟩, ⟨q.2, hq⟩), Subtype.ext hqx⟩
    rw [this]
    exact (D.isOpenEmbedding.isOpenMap _ (isOpen_Ioo.preimage
      (continuous_subtype_val.comp continuous_snd))).preimage continuous_subtype_val
  exact ⟨b, hb, fun r => Subtype.ext (D.slab_zero ⟨(r : X), r.2⟩)⟩

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A map to the circle with a lift off a surface has a lift on the boundary if the rim of the
surface bounds a disc there. -/
theorem exists_lift_boundary_of_boundsDisc (hS : IsClosed S) (D : CutFrame S)
    (hd : BoundsDiscIn (manifoldBoundary 3 M) (S ∩ manifoldBoundary 3 M)) (f : C(M, Circle))
    {θ : M → ℝ} (hθ : ContinuousOn θ Sᶜ) (hθf : ∀ x ∉ S, Circle.exp (θ x) = f x) :
    ∃ L : M → ℝ, ContinuousOn L (manifoldBoundary 3 M) ∧
      ∀ x ∈ manifoldBoundary 3 M, Circle.exp (L x) = f x := by
  classical
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have hM : IsTopologicalManifoldWithBoundary 3 M :=
    ⟨inferInstance, inferInstance, fun x => ⟨chartAt _ x, mem_chart_source _ x⟩⟩
  let X := manifoldBoundary 3 M
  have : CompactSpace X := isCompact_iff_compactSpace.1 isClosed_manifoldBoundary.isCompact
  have hX : IsTopologicalManifoldWithBoundary 2 X := by
    have h := (TopManifold.IsTopologicalManifold.ofOther hM).isTopologicalManifold_boundary
    rw [(TopManifold.IsTopologicalManifold.ofOther hM).boundary_eq_other] at h
    exact h.toOther
  obtain ⟨d, hde, hdX, hdrim⟩ := hd
  let d' : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → X := fun p => ⟨d p, hdX ⟨p, rfl⟩⟩
  have hd' : IsEmbedding d' := hde.codRestrict _ _
  let R : Set X := Subtype.val ⁻¹' S
  have hrimR : ∀ p, d' p ∈ R ↔ ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1 := fun p => by
    refine ⟨fun hp => ?_, fun hp => (hdrim.le ⟨p, hp, rfl⟩).1⟩
    obtain ⟨q, hq, hqp⟩ := hdrim.ge (⟨hp, hdX ⟨p, rfl⟩⟩ : d p ∈ S ∩ manifoldBoundary 3 M)
    rwa [← hde.injective hqp]
  have hRsub : R ⊆ range d' := fun x hx => by
    obtain ⟨q, -, hq⟩ := hdrim.ge (⟨hx, x.2⟩ : (x : M) ∈ S ∩ manifoldBoundary 3 M)
    exact ⟨q, Subtype.ext hq⟩
  have hdiff : range d' \ R = d' '' {p | ‖(p : EuclideanSpace ℝ (Fin 2))‖ < 1} := by
    ext x
    constructor
    · rintro ⟨⟨p, rfl⟩, hp⟩
      exact ⟨p, lt_of_le_of_ne (mem_closedBall_zero_iff.1 p.2) fun h => hp ((hrimR p).2 h), rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨mem_range_self p, fun h => (ne_of_lt hp) ((hrimR p).1 h)⟩
  have hopen : IsOpen (range d' \ R) := by
    rw [hdiff]
    exact (isOpen_image_openDisc hX hd'.continuous hd'.injective).1
  have hclosure : R ⊆ closure (range d' \ R) := fun x hx => by
    obtain ⟨p, rfl⟩ := hRsub hx
    rw [hdiff]
    refine image_closure_subset_closure_image hd'.continuous ⟨p, ?_, rfl⟩
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, mem_preimage]
    have h : Subtype.val '' {q : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 |
        ‖(q : EuclideanSpace ℝ (Fin 2))‖ < 1} = ball 0 1 := by
      ext v
      simp only [mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right,
        mem_ball_zero_iff, mem_closedBall_zero_iff]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h.le, h⟩⟩
    rw [h, closure_ball _ one_ne_zero]
    exact p.2
  have hRcl : IsClosed R := hS.preimage continuous_subtype_val
  have hconn : IsConnected R := by
    let j : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → X := fun p =>
      d' ⟨p, sphere_subset_closedBall p.2⟩
    have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      isConnected_iff_connectedSpace.1
        (isConnected_sphere (Module.lt_rank_of_lt_finrank (by simp)) 0 zero_le_one)
    have hj : range j = R := by
      ext x
      refine ⟨?_, fun hx => ?_⟩
      · rintro ⟨p, rfl⟩
        exact (hrimR _).2 (mem_sphere_zero_iff_norm.1 p.2)
      · obtain ⟨p, rfl⟩ := hRsub hx
        exact ⟨⟨p, mem_sphere_zero_iff_norm.2 ((hrimR p).1 hx)⟩, rfl⟩
    rw [← hj]
    exact isConnected_range (hd'.continuous.comp (by fun_prop))
  -- the lift on the disc
  have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).contractibleSpace
    (nonempty_closedBall.2 zero_le_one)
  have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).locallyPathConnectedSpace
  let fX : C(X, Circle) := f.comp ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨Λ, hΛ⟩ := exists_circleLift_of_loops
    (fX.comp ⟨d', hd'.continuous⟩) fun x q => by
      rw [Subsingleton.elim (FundamentalGroup.fromPath (.mk q)) 1]
      exact map_one _
  let e : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ range d' := hd'.toHomeomorph
  obtain ⟨b, hb, hb0⟩ := exists_rim_band D
  obtain ⟨L, hL⟩ := exists_lift_of_rim fX
    (D := range d') (isCompact_range hd'.continuous).isClosed hRsub hopen hclosure hconn
    hRcl.isCompact (Λ.comp e.symm) (fun x => (hΛ (e.symm x)).trans
      (congrArg fX (congrArg Subtype.val (e.apply_symm_apply x))))
    (θ := fun x : X => θ x) (hθ.comp continuous_subtype_val.continuousOn fun x hx => hx)
    (fun x hx => hθf x hx) hb hb0
  refine ⟨extend Subtype.val L 0, continuousOn_iff_continuous_domRestrict.2 (L.continuous.congr
    fun x => (Subtype.val_injective.extend_apply L 0 x).symm), fun x hx => ?_⟩
  exact (congrArg Circle.exp (Subtype.val_injective.extend_apply L 0 ⟨x, hx⟩)).trans (hL ⟨x, hx⟩)

/-- The rim of a cut surface bounds no disc in the boundary. -/
theorem IsCutSurface.not_boundsDiscIn (hS : IsCutSurface S) :
    ¬ BoundsDiscIn (manifoldBoundary 3 M) (S ∩ manifoldBoundary 3 M) := by
  obtain ⟨hS, -, -, -, f, ⟨θ, hθ, hθf⟩, hno⟩ := hS
  obtain ⟨D⟩ := hS.nonempty_cutFrame
  exact fun hd => hno (exists_lift_boundary_of_boundsDisc hS.1 D hd f hθ hθf)

/-- An injective two-sided surface of which every component is bounded, with a map to the circle
that lifts off it and has no lift on the boundary, has a component that is a cut surface. -/
theorem exists_component_isCutSurface {S₀ : Set M}
    (hS₀ : IsSmoothTwoSidedSurface S₀) (hinj₀ : IsPi1Injective S₀)
    (hS₀b : ∀ x ∈ S₀, (connectedComponentIn S₀ x ∩ manifoldBoundary 3 M).Nonempty)
    (f₁ : C(M, Circle)) {θ : M → ℝ} (hθ : ContinuousOn θ S₀ᶜ)
    (hθf : ∀ x ∉ S₀, Circle.exp (θ x) = f₁ x)
    (hno : ¬ ∃ L : M → ℝ, ContinuousOn L (manifoldBoundary 3 M) ∧
      ∀ x ∈ manifoldBoundary 3 M, Circle.exp (L x) = f₁ x) :
    ∃ x ∈ S₀, IsCutSurface (connectedComponentIn S₀ x) := by
  classical
  let 𝒞 : Finset (Set M) := hS₀.finite_components.toFinset
  have h𝒞 : ∀ C ∈ 𝒞, ∃ x ∈ S₀, connectedComponentIn S₀ x = C := fun C hC =>
    hS₀.finite_components.mem_toFinset.1 hC
  have hunion : ⋃₀ (𝒞 : Set (Set M)) = S₀ := by
    ext x
    rw [Finite.coe_toFinset]
    constructor
    · rintro ⟨_, ⟨y, -, rfl⟩, hxC⟩
      exact connectedComponentIn_subset _ _ hxC
    · exact fun hx => ⟨_, ⟨x, hx, rfl⟩, mem_connectedComponentIn hx⟩
  obtain ⟨C, hC, f, θ', hθ', hθ'f, hno'⟩ := exists_lift_off_one 𝒞
    (fun C hC => by
      obtain ⟨x, -, rfl⟩ := h𝒞 C hC
      exact (hS₀.isClosed_component x).1)
    (by
      intro C hC C' hC' hne
      obtain ⟨x, -, rfl⟩ := h𝒞 C hC
      obtain ⟨y, -, rfl⟩ := h𝒞 C' hC'
      exact disjoint_left.2 fun z hz hz' => hne
        ((connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm))
    (K := manifoldBoundary 3 M) f₁ (θ := θ) (by rw [hunion]; exact hθ) (by rw [hunion]; exact hθf)
    hno
  obtain ⟨a, ha, rfl⟩ := h𝒞 C hC
  set S := connectedComponentIn S₀ a
  have hS : IsSmoothTwoSidedSurface S := hS₀.component a
  have hSc : IsConnected S :=
    ⟨⟨a, mem_connectedComponentIn ha⟩, isPreconnected_connectedComponentIn⟩
  exact ⟨a, ha, hS, hinj₀.connectedComponentIn a, hSc, hS₀b a ha, f, ⟨θ', hθ', hθ'f⟩, hno'⟩


/-- A connected manifold with a map to the circle without lift on the boundary has a cut
surface. -/
theorem exists_isCutSurface [ConnectedSpace M] (f₀ : C(M, Circle))
    (hno : ¬ ∃ L : M → ℝ, ContinuousOn L (manifoldBoundary 3 M) ∧
      ∀ x ∈ manifoldBoundary 3 M, Circle.exp (L x) = f₀ x) : ∃ S : Set M, IsCutSurface S := by
  obtain ⟨S₀, f', hS₀, hinj₀, hS₀b, hf', θ, hθ, hθf⟩ := exists_boundedSurface f₀
    fun ⟨θ, hθ⟩ => hno ⟨θ, θ.continuous.continuousOn, fun x _ => hθ x⟩
  obtain ⟨x, -, hx⟩ := exists_component_isCutSurface hS₀ hinj₀ hS₀b f' hθ hθf
    fun ⟨L, hL, hLf⟩ => hno ⟨L, hL, fun x hx => (hLf x hx).trans (hf' hx)⟩
  exact ⟨_, hx⟩

end

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {h : N → ℝ}

/-- A map to the circle without lift on the edge of a connected compact side gives a cut along a
connected bounded injective surface, no disc whose rim bounds a disc in the edge and least for
`μ` among the cut surfaces, and a map without lift on the edge that has one on the cut side. -/
theorem exists_componentCut (hh : IsCompactSide h) (hconn : IsConnected {x | 0 ≤ h x})
    (hb : SpheresBoundBalls {x | 0 < h x}) {g : N → Circle} (hg : ContinuousOn g {x | 0 ≤ h x})
    (hno : ¬ ∃ θ : N → ℝ,
      ContinuousOn θ {x | h x = 0} ∧ ∀ x, h x = 0 → Circle.exp (θ x) = g x)
    {α : Type*} [LinearOrder α] [WellFoundedLT α] (μ : Set {x // 0 ≤ h x} → α) :
    ∃ (g' : N → Circle) (_ : ContinuousOn g' {x | 0 ≤ h x})
      (_ : ¬ ∃ θ : N → ℝ,
        ContinuousOn θ {x | h x = 0} ∧ ∀ x, h x = 0 → Circle.exp (θ x) = g' x)
      (_ : ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ h x})
      (_ : IsManifold (𝓡∂ 3) ∞ {x // 0 ≤ h x})
      (_ : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : {x // 0 ≤ h x} → N))
      (_ : manifoldBoundary 3 {x // 0 ≤ h x} = {x : {x // 0 ≤ h x} | h x = 0})
      (_ : ∀ r : N → {x // 0 ≤ h x}, (∀ x : {x // 0 ≤ h x}, r x = x) →
        ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ r {x | 0 ≤ h x})
      (S : Set {x // 0 ≤ h x}) (D : CutFrame S) (h' : N → ℝ),
      IsSmoothTwoSidedSurface S ∧ IsPi1Injective S ∧ IsConnected S ∧
      (S ∩ manifoldBoundary 3 {x // 0 ≤ h x}).Nonempty ∧
      ¬ BoundsDiscIn (manifoldBoundary 3 {x // 0 ≤ h x})
        (S ∩ manifoldBoundary 3 {x // 0 ≤ h x}) ∧
      IsCutSurface S ∧ (∀ T : Set {x // 0 ≤ h x}, IsCutSurface T → μ S ≤ μ T) ∧
      IsCompactSide h' ∧ SpheresBoundBalls {x | 0 < h' x} ∧
      {x | 0 ≤ h' x} ⊆ {x | 0 < h x} ∧
      (∃ θ : N → ℝ, ContinuousOn θ {x | 0 ≤ h' x} ∧ ∀ x, 0 ≤ h' x → Circle.exp (θ x) = g' x) ∧
      {x | 0 ≤ h' x} = Subtype.val '' {x | 1 / 2 ≤ D.cutFunction x} := by
  classical
  obtain ⟨cs, hM, hval, hbd, hinv⟩ := hh.exists_sideManifold
  let M := {x // 0 ≤ h x}
  have : CompactSpace M := isCompact_iff_compactSpace.1 hh.isCompact
  have : ConnectedSpace M := isConnected_iff_connectedSpace.1 hconn
  let E := manifoldBoundary 3 M
  let f₀ : C(M, Circle) := ⟨fun x => g x.1, hg.comp_continuous continuous_subtype_val fun x => x.2⟩
  have hedge : ∀ (f : C(M, Circle)) (G : N → Circle), (∀ x : M, G x = f x) →
      ((∃ L : M → ℝ, ContinuousOn L E ∧ ∀ x ∈ E, Circle.exp (L x) = f x) ↔
        ∃ θ : N → ℝ, ContinuousOn θ {x | h x = 0} ∧ ∀ x, h x = 0 → Circle.exp (θ x) = G x) := by
    intro f G hG
    constructor
    · rintro ⟨L, hL, hLf⟩
      refine ⟨extend Subtype.val L 0, ?_, fun x hx => ?_⟩
      · refine continuousOn_iff_continuous_domRestrict.2 ((hL.comp_continuous
          (continuous_inclusion (show {x | h x = 0} ⊆ {x | 0 ≤ h x} from fun x hx => hx.ge))
            fun x => hbd.ge (show h x.1 = 0 from x.2)).congr
              fun x => (Subtype.val_injective.extend_apply L 0 (⟨x.1, x.2.ge⟩ : M)).symm)
      · exact (congrArg Circle.exp (Subtype.val_injective.extend_apply L 0 ⟨x, hx.ge⟩)).trans
          ((hLf ⟨x, hx.ge⟩ (hbd.ge hx)).trans (hG ⟨x, hx.ge⟩).symm)
    · rintro ⟨θ, hθ, hθG⟩
      exact ⟨fun x => θ x.1, hθ.comp continuous_subtype_val.continuousOn fun x hx => hbd.le hx,
        fun x hx => (hθG x.1 (hbd.le hx)).trans (hG x)⟩
  have hno₀ : ¬ ∃ L : M → ℝ, ContinuousOn L E ∧ ∀ x ∈ E, Circle.exp (L x) = f₀ x := fun hL =>
    hno ((hedge f₀ g fun x => rfl).1 hL)
  let 𝒮 : Set (Set M) := {S | IsCutSurface S}
  obtain ⟨_, ⟨S, hS : IsCutSurface S, rfl⟩, hmin⟩ := wellFounded_lt.has_min (μ '' 𝒮)
    (Set.Nonempty.image μ (exists_isCutSurface f₀ hno₀))
  have hdisc := hS.not_boundsDiscIn
  have hS' := hS
  obtain ⟨hS, hinj, hSc, hSb, f, ⟨θ', hθ', hθ'f⟩, hno'⟩ := hS
  obtain ⟨D⟩ := hS.nonempty_cutFrame
  obtain ⟨h', hside, hb', hsub, hset⟩ := hh.exists_cutSide hb hval hbd hinv hS (fun x hx => by
    rw [hSc.isPreconnected.connectedComponentIn hx]
    exact hSb) D
  let g' : N → Circle := extend Subtype.val f 1
  have hg'f : ∀ x : M, g' x = f x := fun x => Subtype.val_injective.extend_apply _ _ _
  refine ⟨g', continuousOn_iff_continuous_domRestrict.2 (f.continuous.congr fun x => (hg'f x).symm),
    fun h0 => hno' ((hedge f g' hg'f).2 h0), cs, hM, hval, hbd, hinv, S, D, h', hS,
    hinj, hSc, hSb, hdisc, hS', fun T hT => not_lt.1 (hmin _ ⟨T, hT, rfl⟩), hside, hb', hsub, ?_,
    hset⟩
  -- the lift
  let i : C({x | 0 ≤ h' x}, M) := ⟨fun y => ⟨y, le_of_lt (show 0 < h y from hsub y.2)⟩, by fun_prop⟩
  have hi : ∀ y, i y ∉ S := fun y ht => by
    obtain ⟨x, hx, hxe⟩ := hset.subset y.2
    obtain rfl : x = i y := Subtype.ext hxe
    replace hx : 1 / 2 ≤ D.cutFunction (i y) := hx
    rw [D.cutFunction_eq_zero ht] at hx
    norm_num at hx
  refine ⟨extend Subtype.val (fun y => θ' (i y)) 0, continuousOn_iff_continuous_domRestrict.2
    ((hθ'.comp_continuous i.continuous hi).congr fun y =>
      (Subtype.val_injective.extend_apply (fun y => θ' (i y)) 0 y).symm), fun y hy => ?_⟩
  exact
    (congrArg Circle.exp (Subtype.val_injective.extend_apply (fun y => θ' (i y)) 0 ⟨y, hy⟩)).trans
    ((hθ'f _ (hi _)).trans (hg'f _).symm)

end NormalSurfaces.Haken.Hierarchy

end
