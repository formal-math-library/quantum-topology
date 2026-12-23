import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.MergeSlabs
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CutSide
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.EdgeCircleMap
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.Surface
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SimplyConnectedClassification
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.DiscSlabs
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.Minimal
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.Transversality

/-!
# Existence of carvings

A connected compact side in which spheres bound balls, with connected injective edge of index two
and no sphere, has a lean carving. A map to the circle without lift on the edge gives an injective
surface; the groups of what is left off it lie in the kernel of a nonzero map to the integers, so
discs cut it into balls. The pieces of the surface that are discs become slabs, and slabs are left
out until each piece has one ball. The slabs are then made transverse to the seam.

## Main results

* `Canon.Chartwise.IsCompactSide.exists_isLean_carving`
* `Canon.Chartwise.IsCompactSide.exists_carving`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon

/-- A space that maps injectively on fundamental groups into a space with a surface subgroup of
finite index, so that a map to the circle without lift gets one on it, has no surface subgroup. -/
theorem hasNoSurfaceSubgroup_of_lift {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace Y] [LocallyPathConnectedSpace Y] [TopologicalSpace B] [ConnectedSpace B]
    (hB : IsClosedTopologicalManifold 2 B) (j : C(B, Y)) {b : B}
    (hj : Injective (FundamentalGroup.map j b)) [(FundamentalGroup.map j b).range.FiniteIndex]
    (c : C(X, Y)) {y : X} (hc : Injective (FundamentalGroup.map c y)) (f : C(Y, Circle))
    (hf : ¬ ∃ θ : C(Y, ℝ), ∀ x, Circle.exp (θ x) = f x) (t : C(X, ℝ))
    (ht : ∀ z, Circle.exp (t z) = f (c z)) : HasNoSurfaceSubgroup (FundamentalGroup X y) := by
  obtain ⟨χ, hχ⟩ := exists_windingHom f (c y)
  have hχ1 : χ ≠ 1 := fun h1 => hf (exists_circleLift_of_loops f fun x q =>
    map_loop_eq_one_of_conjugate f (PathConnectedSpace.somePath (c y) x) q
      ((hχ _).1 (by rw [h1]; rfl)))
  let E := FundamentalGroup.fundamentalGroupMulEquivOfPath
    (PathConnectedSpace.somePath (j b) (c y))
  let ι := E.toMonoidHom.comp (FundamentalGroup.map j b)
  have : ι.range.FiniteIndex := ⟨by
    rw [MonoidHom.range_comp]
    exact ne_of_eq_of_ne (Subgroup.index_map_of_bijective E.bijective _)
      Subgroup.FiniteIndex.index_ne_zero⟩
  have hmem : ∀ γ, FundamentalGroup.map c y γ ∈ χ.ker := fun γ => by
    rw [MonoidHom.mem_ker, hχ]
    induction γ using Path.Homotopic.Quotient.ind with | mk q => ?_
    refine Path.Homotopic.Quotient.eq.2 ?_
    have h1 : (q.map t.continuous).Homotopic (Path.refl (t y)) :=
      SimplyConnectedSpace.paths_homotopic _ _
    have h2 := (h1.map (ContinuousMap.mk Circle.exp Circle.exp.continuous)).pathCast (ht y).symm
      (ht y).symm
    convert h2 using 1
    · exact Path.ext (funext fun s => (ht (q s)).symm)
    · exact Path.ext (funext fun s => (ht y).symm)
  exact (hasNoSurfaceSubgroup_ker hB ι (E.injective.comp hj) hχ1).of_injective
    (f := (FundamentalGroup.map c y).codRestrict χ.ker hmem) fun u w huw =>
      hc (congrArg Subtype.val huw)

namespace Chartwise

/-- The space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- A disc times an interval. -/
private abbrev Slab : Type := closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1

variable {P : Type} [TopologicalSpace P] [T2Space P] [SigmaCompactSpace P] [ChartedSpace E3 P]
  [IsManifold (𝓡 3) ∞ P] {h : P → ℝ}

/-- Slabs that cut the core of an injective surface, each piece of which meets the boundary, into
balls give a carving without simply connected piece. -/
theorem IsCompactSide.exists_isLean_carving_of_slabs (hh : IsCompactSide h)
    (hb : SpheresBoundBalls {x | 0 < h x}) [ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ h x}]
    [IsManifold (𝓡∂ 3) ∞ {x // 0 ≤ h x}] [Nonempty {x // 0 ≤ h x}]
    (hval : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : {x // 0 ≤ h x} → P))
    (hbd : manifoldBoundary 3 {x // 0 ≤ h x} = {x : {x // 0 ≤ h x} | h x.1 = 0})
    (hinv : ∀ r : P → {x // 0 ≤ h x}, (∀ x : {x // 0 ≤ h x}, r x = x) →
      ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ r {x | 0 ≤ h x})
    {S : Set {x // 0 ≤ h x}} (hS : IsSmoothTwoSidedSurface S) (hSinj : IsPi1Injective S)
    (hSb : ∀ x ∈ S, (connectedComponentIn S x ∩ manifoldBoundary 3 {x // 0 ≤ h x}).Nonempty)
    (D : CutFrame S) {m : ℕ} {e₁ : Fin m → Slab → {x // 0 ≤ h x}}
    (he₁ : SlabsInBody e₁ D.cutCore D.coreEdge)
    (hball₁ : ∀ z ∈ slabComplement e₁ D.cutCore,
      Nonempty (connectedComponentIn (slabComplement e₁ D.cutCore) z ≃ₜ closedBall (0 : E3) 1)) :
    ∃ K : Carving {x // 0 ≤ h x}, K.IsLean := by
  classical
  have := ChartedSpace.secondCountable_of_sigmaCompact E3 P
  have : CompactSpace {x // 0 ≤ h x} := isCompact_iff_compactSpace.1 hh.isCompact
  have : SecondCountableTopology {x // 0 ≤ h x} := IsEmbedding.subtypeVal.secondCountableTopology
  -- the pieces that are discs
  set 𝒟 : Set (Set {x // 0 ≤ h x}) :=
    {C ∈ connectedComponentIn S '' S | SimplyConnectedSpace C}
  have h𝒟 : 𝒟.Finite := hS.finite_components.subset (sep_subset _ _)
  have hDS : ∀ C ∈ 𝒟, ∃ x ∈ S, connectedComponentIn S x = C := fun C hC => hC.1
  set T : Set {x // 0 ≤ h x} := S \ ⋃₀ 𝒟
  have hTS : T ⊆ S := sdiff_subset
  have hsubS : ⋃₀ 𝒟 ⊆ S := sUnion_subset fun C hC => by
    obtain ⟨w, -, rfl⟩ := hDS C hC
    exact connectedComponentIn_subset S w
  have hcomp : ∀ y ∈ T, connectedComponentIn S y ⊆ T := fun y hy z hz =>
    ⟨connectedComponentIn_subset S y hz, fun ⟨C, hC, hzC⟩ => hy.2 ⟨C, hC, by
      obtain ⟨w, -, rfl⟩ := hDS C hC
      rw [connectedComponentIn_eq hzC, ← connectedComponentIn_eq hz]
      exact mem_connectedComponentIn hy.1⟩⟩
  have hTcl : IsClosed T := by
    have heq : T = S ∩ ⋂ C ∈ 𝒟, S \ C := by
      ext y
      simp only [T, Set.mem_sdiff, mem_sUnion, not_exists, not_and, mem_inter_iff, mem_iInter]
      exact ⟨fun h => ⟨h.1, fun D hD => ⟨h.1, h.2 D hD⟩⟩, fun h => ⟨h.1, fun D hD => (h.2 D hD).2⟩⟩
    rw [heq]
    refine hS.1.inter (isClosed_biInter fun C hC => ?_)
    obtain ⟨w, -, rfl⟩ := hDS C hC
    exact (hS.isClosed_component w).2
  have hST : IsClosed (S \ T) := by
    rw [Set.sdiff_sdiff_right_self, inter_eq_right.2 hsubS, sUnion_eq_biUnion]
    refine h𝒟.isClosed_biUnion fun C hC => ?_
    obtain ⟨w, -, rfl⟩ := hDS C hC
    exact (hS.isClosed_component w).1
  have hT : IsSmoothTwoSidedSurface T := hS.of_isClosed hTS hTcl hST
  have hTb : ∀ x ∈ T, (connectedComponentIn T x ∩ manifoldBoundary 3 {x // 0 ≤ h x}).Nonempty :=
    fun x hx => by
    obtain ⟨z, hz, hzb⟩ := hSb x hx.1
    exact ⟨z, isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hx.1) (hcomp x hx) hz, hzb⟩
  -- the body
  set D₀ := D.restrict hTS hTcl hST
  obtain ⟨h₀, hh₀, -, -, hset₀⟩ := hh.exists_cutSide hb hval hbd hinv hT hTb D₀
  obtain ⟨Φ₀, -⟩ := D₀.exists_homeomorph_core hT.1
  obtain ⟨a₀, hU, -⟩ := D₀.exists_slabsInBody_cutCore hh hbd hT.1 hh₀ (Φ₀.trans
    ((IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr hset₀.symm)))
    hh₀.slabsInBody_elim0
  -- the discs
  obtain ⟨k, ⟨en⟩⟩ : ∃ k, Nonempty (Fin k ≃ 𝒟) := by
    have := h𝒟.fintype
    exact ⟨_, ⟨(Fintype.equivFin _).symm⟩⟩
  have hdisc : ∀ C : 𝒟, ∃ φ : closedBall (0 : E2) 1 → S, Continuous φ ∧ Injective φ ∧
      Subtype.val '' range φ = (C : Set {x // 0 ≤ h x}) ∧
      ∀ z, (φ z : {x // 0 ≤ h x}) ∈ manifoldBoundary 3 {x // 0 ≤ h x} ↔ ‖(z : E2)‖ = 1 := by
    rintro ⟨_, ⟨⟨w, hw, rfl⟩, hsc⟩⟩
    have hA := hS.component w
    have : CompactSpace (connectedComponentIn S w) := isCompact_iff_compactSpace.1 hA.1.isCompact
    obtain ⟨z, hz, hzb⟩ := hSb w hw
    obtain ⟨ψ⟩ := nonempty_homeomorph_closedBall_of_simplyConnected
      hA.isTopologicalManifoldWithBoundary ⟨⟨z, hz⟩, (hA.mem_boundary_iff _).2 hzb⟩
    let L : closedBall (0 : E2) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
      Complex.orthonormalBasisOneI.repr.toHomeomorph.symm.subtype fun v => by
        show v ∈ closedBall (0 : E2) 1 ↔ Complex.orthonormalBasisOneI.repr.symm v ∈ closedBall 0 1
        rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
    refine ⟨fun v => inclusion (connectedComponentIn_subset S w) (L.trans ψ.symm v), by fun_prop,
      (inclusion_injective (connectedComponentIn_subset S w)).comp (L.trans ψ.symm).injective, ?_,
      CutFrame.mem_boundary_iff_norm_eq_one hA (L.trans ψ.symm)⟩
    ext x
    constructor
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ((L.trans ψ.symm) v).2
    · exact fun hx => ⟨_, ⟨(L.trans ψ.symm).symm ⟨x, hx⟩, rfl⟩, by simp⟩
  choose φ hφc hφi hφr hφb using hdisc
  have hφC : ∀ (C : 𝒟) z, (φ C z : {x // 0 ≤ h x}) ∈ (C : Set {x // 0 ≤ h x}) := fun C z =>
    (hφr C).subset ⟨_, mem_range_self z, rfl⟩
  obtain ⟨n, e₂, he₂, hball₂⟩ := D.exists_slabs_of_discs hTS hTcl hST (fun i => φ (en i))
    (fun i => hφc _)
    (fun p q hpq => by
      obtain ⟨w, -, hw⟩ := hDS _ (en p.1).2
      obtain ⟨w', -, hw'⟩ := hDS _ (en q.1).2
      have h1 := hφC (en p.1) p.2
      have h2 := hφC (en q.1) q.2
      rw [show φ (en p.1) p.2 = φ (en q.1) q.2 from hpq] at h1
      have heq : en p.1 = en q.1 := by
        refine Subtype.ext ?_
        rw [← hw] at h1 ⊢
        rw [← hw'] at h2 ⊢
        rw [connectedComponentIn_eq h1, connectedComponentIn_eq h2]
      have hp1 : p.1 = q.1 := en.injective heq
      obtain ⟨i, z⟩ := p
      obtain ⟨j, z'⟩ := q
      obtain rfl : i = j := hp1
      exact Prod.ext rfl (hφi (en i) hpq))
    (by
      ext s
      constructor
      · intro hs
        obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hs
        exact fun hT' => hT'.2 ⟨_, (en i).2, hφC _ z⟩
      · intro hs
        obtain ⟨C, hC, hsC⟩ := not_not.1 fun hn => hs ⟨s.2, hn⟩
        obtain ⟨_, ⟨z, rfl⟩, hz⟩ := (hφr ⟨C, hC⟩).superset hsC
        exact mem_iUnion.2 ⟨en.symm ⟨C, hC⟩, z, by
          rw [en.apply_symm_apply]; exact Subtype.ext hz⟩)
    (fun i => hφb _) hU he₁ hball₁
  obtain ⟨n', e₃, he₃, hball₃, hone⟩ := he₂.exists_one_ball_per_component hball₂
  -- the carving
  have hioo : ∀ t : Icc (-1 : ℝ) 1, (t : ℝ) ∈ Ioo (-3 : ℝ) 3 := fun t => by
    constructor <;> linarith [t.2.1, t.2.2]
  let band : T × Icc (-1 : ℝ) 1 → {x // 0 ≤ h x} := fun q => D₀.slab (q.1, ⟨q.2, hioo q.2⟩)
  have hbc : Continuous band := D₀.isOpenEmbedding.continuous.comp
    (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _))
  have hband : ∀ Q : ℝ → Prop, (∀ t, Q t → |t| ≤ 1) →
      band '' {q | Q q.2} = D₀.slab '' {p | Q p.2} := fun Q hQ => by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, hq, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, ⟨p.2, abs_le.1 (hQ _ hp)⟩), hp, rfl⟩
  have hbody : (band '' {q | |(q.2 : ℝ)| < 1})ᶜ = D₀.cutCore :=
    congrArg compl (hband (fun t => |t| < 1) fun t ht => ht.le)
  have hF : (manifoldBoundary 3 {x // 0 ≤ h x} \ band '' {q | |(q.2 : ℝ)| < 1}) ∪
      band '' {q | |(q.2 : ℝ)| = 1} = D₀.coreEdge := by
    rw [Set.sdiff_eq, hbody, hband (fun t => |t| = 1) fun t ht => ht.le]
    rfl
  have hTinj : IsPi1Injective T := hSinj.of_components_subset hTS hcomp
  have : CompactSpace T := isCompact_iff_compactSpace.1 hTcl.isCompact
  let K : Carving {x // 0 ≤ h x} :=
    { surface := T
      isSurface := hT.isTopologicalManifoldWithBoundary
      isCompact_surface := inferInstance
      band := band
      isEmbedding_band := (hbc.isClosedEmbedding
        fun q q' hq => by
          have h' := Prod.mk.injEq .. ▸ D₀.isOpenEmbedding.injective hq
          exact Prod.ext h'.1 (Subtype.ext (congrArg Subtype.val h'.2 :))).isEmbedding
      band_mem_boundary_iff := fun q => (D₀.slab_mem_boundary _).trans (hT.mem_boundary_iff _).symm
      injective_core := fun g => by
        have heq : (⟨fun g => band (g, ⟨0, by norm_num⟩), hbc.comp
            (continuous_id.prodMk continuous_const)⟩ : C(T, {x // 0 ≤ h x})) =
            ⟨Subtype.val, continuous_subtype_val⟩ := ContinuousMap.ext fun g => D₀.slab_zero g
        exact heq ▸ hTinj g
      numSlabs := n'
      slab := e₃
      slabsInBody := by
        rw [hbody, hF]
        exact he₃
      nonempty_homeomorph_ball := by
        rw [hbody]
        exact hball₃
      subset_ball := by
        rw [hbody]
        exact hone }
  refine ⟨K, fun x => ?_⟩
  -- a piece with trivial group would be a disc
  show Nontrivial (FundamentalGroup T x)
  by_contra hn
  rw [not_nontrivial_iff_subsingleton] at hn
  have hsc : SimplyConnectedSpace (connectedComponentIn S (x : {x // 0 ≤ h x})) := by
    set C := connectedComponentIn S (x : {x // 0 ≤ h x})
    have hA := hS.component (x : {x // 0 ≤ h x})
    have := hA.isTopologicalManifoldWithBoundary.locallyPathConnectedSpace
    have : ConnectedSpace C := isConnected_iff_connectedSpace.1
      (isConnected_connectedComponentIn_iff.2 x.2.1)
    have hp : PathConnectedSpace C := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    let x' : C := ⟨x, mem_connectedComponentIn x.2.1⟩
    let i : C(C, T) := ⟨inclusion (hcomp _ x.2), continuous_inclusion _⟩
    have hi : Injective (FundamentalGroup.map i x') :=
      fundamentalGroup_map_injective_of_comp (g := ⟨Subtype.val, continuous_subtype_val⟩)
        (hSinj.connectedComponentIn (x : {x // 0 ≤ h x}) x')
    have : Subsingleton (FundamentalGroup C x') := hi.subsingleton
    refine simply_connected_iff_loops_nullhomotopic.2 ⟨hp, fun y γ ↦ ?_⟩
    have : Subsingleton (FundamentalGroup C y) :=
      (FundamentalGroup.fundamentalGroupMulEquivOfPath (hp.somePath x' y)).toEquiv.symm.subsingleton
    exact Path.Homotopic.Quotient.eq.1
      (Subsingleton.elim (FundamentalGroup.fromPath ⟦γ⟧) (FundamentalGroup.fromPath ⟦Path.refl y⟧))
  exact x.2.2 ⟨_, ⟨⟨x, x.2.1, rfl⟩, hsc⟩, mem_connectedComponentIn x.2.1⟩

/-- A connected compact side in which spheres bound balls, with connected edge, injective and of
index two on fundamental groups and no sphere, has a carving without simply connected piece. -/
theorem IsCompactSide.exists_isLean_carving (o : ManifoldOrientation (𝓡 3) P)
    (hh : IsCompactSide h) (hc : IsConnected {x | 0 ≤ h x}) (hce : IsConnected {x | h x = 0})
    (hb : SpheresBoundBalls {x | 0 < h x})
    (hns : ∀ x, h x = 0 →
      IsEmpty (connectedComponentIn {y | h y = 0} x ≃ₜ sphere (0 : E3) 1))
    (hinj : IsPi1Injective {x : {x // 0 ≤ h x} | h x.1 = 0}) (a : {x // h x = 0})
    (hidx : (FundamentalGroup.map (edgeIncl h) a).range.index = 2) :
    ∃ K : Carving {x // 0 ≤ h x}, K.IsLean := by
  classical
  have := ChartedSpace.secondCountable_of_sigmaCompact E3 P
  obtain ⟨g, hg, hno⟩ := hh.exists_circleMap_no_lift_edge o hc ⟨a, a.2⟩ hns
  obtain ⟨cs, hM, hval, hbd, hinv⟩ := hh.exists_sideManifold
  have : CompactSpace {x // 0 ≤ h x} := isCompact_iff_compactSpace.1 hh.isCompact
  have : ConnectedSpace {x // 0 ≤ h x} := isConnected_iff_connectedSpace.1 hc
  have : Nonempty {x // 0 ≤ h x} := ⟨⟨a, a.2.ge⟩⟩
  have : LocallyPathConnectedSpace {x // 0 ≤ h x} := hh.locallyPathConnectedSpace
  have : PathConnectedSpace {x // 0 ≤ h x} := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : SecondCountableTopology {x // 0 ≤ h x} := IsEmbedding.subtypeVal.secondCountableTopology
  have hMtop : IsTopologicalManifoldWithBoundary 3 {x // 0 ≤ h x} :=
    isTopologicalManifoldWithBoundary_of_chartedSpace
  let f : C({x // 0 ≤ h x}, Circle) := ⟨fun x => g x.1,
    hg.comp_continuous continuous_subtype_val fun x => x.2⟩
  have hedge : ∀ (F : C({x // 0 ≤ h x}, Circle)), EqOn F f (manifoldBoundary 3 {x // 0 ≤ h x}) →
      ¬ ∃ θ : C({x // 0 ≤ h x}, ℝ), ∀ x, Circle.exp (θ x) = F x := fun F hF ⟨θ, hθ⟩ => by
    refine hno ⟨extend Subtype.val θ 0, ?_, fun x hx => ?_⟩
    · exact continuousOn_iff_continuous_domRestrict.2 ((θ.continuous.comp
        (continuous_inclusion (show {x | h x = 0} ⊆ {x | 0 ≤ h x} from fun x hx => hx.ge))).congr
          fun x => (Subtype.val_injective.extend_apply θ 0 (⟨x.1, x.2.ge⟩ : {x // 0 ≤ h x})).symm)
    · exact (congrArg Circle.exp (Subtype.val_injective.extend_apply θ 0 ⟨x, hx.ge⟩)).trans
        ((hθ _).trans (hF (hbd.ge hx)))
  obtain ⟨S, f', hS, hSinj, hSb, hf', θ, hθc, hθ⟩ :=
    exists_boundedSurface f (hedge f fun _ _ => rfl)
  obtain ⟨D⟩ := hS.nonempty_cutFrame
  obtain ⟨h', hh', hb', hsub', hset'⟩ := hh.exists_cutSide hb hval hbd hinv hS hSb D
  obtain ⟨Φ, -⟩ := D.exists_homeomorph_core hS.1
  let Φ' : D.cutCore ≃ₜ {x // 0 ≤ h' x} := Φ.trans
    ((IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr hset'.symm))
  -- the edge
  let eB : manifoldBoundary 3 {x // 0 ≤ h x} ≃ₜ {x // h x = 0} :=
    { toFun := fun q => ⟨q.1.1, hbd.le q.2⟩
      invFun := fun q => ⟨⟨q.1, q.2.ge⟩, hbd.ge q.2⟩
      left_inv := fun q => rfl
      right_inv := fun q => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hB : IsClosedTopologicalManifold 2 {x // h x = 0} := by
    have hB₀ := hMtop.isClosedTopologicalManifold_boundary (m := 1)
    have := hB₀.compactSpace
    have := hB₀.t2Space
    have := hB₀.secondCountable
    refine ⟨eB.compactSpace, inferInstance, eB.symm.secondCountableTopology,
      manifoldBoundary_eq_empty_iff.1 ?_⟩
    rw [← image_manifoldBoundary eB, manifoldBoundary_eq_empty_iff.2 hB₀.interior_eq_univ,
      image_empty]
  have : ConnectedSpace {x // h x = 0} := isConnected_iff_connectedSpace.1 hce
  let edgeSet : Set {x // 0 ≤ h x} := {x | h x.1 = 0}
  have hj : Injective (FundamentalGroup.map (edgeIncl h) a) := by
    let u : C({x // h x = 0}, edgeSet) := ⟨fun q => ⟨⟨q.1, q.2.ge⟩, q.2⟩, by fun_prop⟩
    let u' : C(edgeSet, {x // h x = 0}) := ⟨fun q => ⟨q.1.1, q.2⟩, by fun_prop⟩
    have hu : Injective (FundamentalGroup.map u a) :=
      fundamentalGroup_map_injective_of_comp (g := u') (by
        rw [show u'.comp u = ContinuousMap.id _ from rfl]
        exact fundamentalGroup_map_id_injective a)
    have heq : ⇑(FundamentalGroup.map (edgeIncl h) a) =
        FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
          C(edgeSet, {x // 0 ≤ h x})) (u a) ∘ FundamentalGroup.map u a :=
      funext fun q => by induction q using Path.Homotopic.Quotient.ind with | mk q => rfl
    rw [heq]
    exact (hinj _).comp hu
  -- the groups of what is left lie in kernels
  have hG : ∀ y, HasNoSurfaceSubgroup (FundamentalGroup {x // 0 ≤ h' x} y) := fun y => by
    let c : C({x // 0 ≤ h' x}, {x // 0 ≤ h x}) := ⟨fun z => (Φ'.symm z).1, by fun_prop⟩
    have hcS : ∀ z, c z ∉ S := fun z hz => (Φ'.symm z).2
      ⟨(⟨c z, hz⟩, ⟨0, by norm_num⟩), by simp, D.slab_zero _⟩
    have hci : Injective (FundamentalGroup.map c y) := by
      let Ψ : C({x // 0 ≤ h' x}, D.cutCore) := ⟨Φ'.symm, Φ'.symm.continuous⟩
      let v : C(D.cutCore, {x // 0 ≤ h x}) := ⟨Subtype.val, continuous_subtype_val⟩
      have hv : Injective (FundamentalGroup.map v (Ψ y)) :=
        D.injective_map_cutCore hS hSinj (fun x hx => .inl (hSb x hx)) (Ψ y) (Ψ y)
      have hΨ : Injective (FundamentalGroup.map Ψ y) := by
        refine fundamentalGroup_map_injective_of_comp (g := ⟨Φ', Φ'.continuous⟩) ?_
        rw [show (⟨Φ', Φ'.continuous⟩ : C(D.cutCore, {x // 0 ≤ h' x})).comp Ψ = ContinuousMap.id _
          from ContinuousMap.ext fun z => Φ'.apply_symm_apply z]
        exact fundamentalGroup_map_id_injective y
      have heq : ⇑(FundamentalGroup.map c y) =
          FundamentalGroup.map v (Ψ y) ∘ FundamentalGroup.map Ψ y := funext fun q => by
        induction q using Path.Homotopic.Quotient.ind with | mk q => rfl
      rw [heq]
      exact hv.comp hΨ
    have : (FundamentalGroup.map (edgeIncl h) a).range.FiniteIndex := ⟨by rw [hidx]; norm_num⟩
    exact hasNoSurfaceSubgroup_of_lift hB (edgeIncl h) hj c hci f' (hedge f' hf')
      ⟨fun z => θ (c z), hθc.comp_continuous c.continuous hcS⟩ fun z => hθ _ (hcS z)
  have hcl : ∀ C, IsClopen C → C ⊆ {x | 0 ≤ h' x} → C = ∅ := fun C hC hCs => by
    by_contra hne
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hne
    have hxh : x ∈ {x | 0 ≤ h x} := show 0 ≤ h x from le_of_lt (hsub' (hCs hx))
    exact (show 0 < h a from hsub' (hCs (hc.isPreconnected.subset_isClopen hC
      ⟨x, hxh, hx⟩ (show 0 ≤ h a.1 from a.2.ge)))).ne' a.2
  obtain ⟨m, e, he, hball⟩ := hh'.hasBallSlabs o hb' hcl hG
  obtain ⟨e₁, he₁, hball₁⟩ := D.exists_slabsInBody_cutCore hh hbd hS.1 hh' Φ' he
  exact hh.exists_isLean_carving_of_slabs hb hval hbd hinv hS hSinj hSb D he₁ (hball₁ hball)

/-- A connected compact side in which spheres bound balls, with connected edge, injective and of
index two on fundamental groups and no sphere, has a transverse carving without simply connected
piece. -/
theorem IsCompactSide.exists_carving (o : ManifoldOrientation (𝓡 3) P)
    (hh : IsCompactSide h) (hc : IsConnected {x | 0 ≤ h x}) (hce : IsConnected {x | h x = 0})
    (hb : SpheresBoundBalls {x | 0 < h x})
    (hns : ∀ x, h x = 0 →
      IsEmpty (connectedComponentIn {y | h y = 0} x ≃ₜ sphere (0 : E3) 1))
    (hinj : IsPi1Injective {x : {x // 0 ≤ h x} | h x.1 = 0}) (a : {x // h x = 0})
    (hidx : (FundamentalGroup.map (edgeIncl h) a).range.index = 2) :
    ∃ K : Carving {x // 0 ≤ h x}, K.IsLean ∧ K.IsTransverse := by
  have := ChartedSpace.secondCountable_of_sigmaCompact E3 P
  obtain ⟨K, hK⟩ := hh.exists_isLean_carving o hc hce hb hns hinj a hidx
  obtain ⟨cs, hM, -⟩ := hh.exists_sideManifold
  have : CompactSpace {x // 0 ≤ h x} := isCompact_iff_compactSpace.1 hh.isCompact
  have : SecondCountableTopology {x // 0 ≤ h x} := IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨K', hK', -, -, -, -, -, ht⟩ :=
    K.exists_isTransverse isTopologicalManifoldWithBoundary_of_chartedSpace
  exact ⟨K', hK' hK, ht⟩

end Chartwise

end Canon

end
