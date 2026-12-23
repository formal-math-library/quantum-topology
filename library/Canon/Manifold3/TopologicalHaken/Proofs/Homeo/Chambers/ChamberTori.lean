/-
The boundary of a chamber with a normal core consists of tori.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.ChamberRegions

/-!
# The tori bounding a chamber

When the core of a chamber is normal and lies in the groups of all its regions, a component of
the boundary is a torus end, a torus of the seam, or is covered by annuli of the seam and annuli
of the ends that meet along rims, so it is a torus in every case.

## Main results

* `LowDimensionalTopology.Chambers.ChamberTree.nonempty_homeomorph_boundaryComponent`: the tori.
* `LowDimensionalTopology.Chambers.ChamberTree.manifoldBoundary_chamber_nonempty`: there is a component.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff unitInterval
open Canon (TwoSidedCut manifoldBoundary manifoldInterior IsOrientableManifold IsIrreducible
  IsPi1Injective)
open NormalSurfaces.TorusUniqueness (cutSet isClosed_piece)
open FundamentalGroup (peripheralSubgroupB)

namespace LowDimensionalTopology.Chambers

/-- A preconnected part of two disjoint closed sets that meets one of them lies in it. -/
theorem subset_of_isClosed_rest {X : Type*} [TopologicalSpace X] {A P P' : Set X}
    (hA : IsPreconnected A) (hP : IsClosed P) (hP' : IsClosed P') (hsub : A ⊆ P ∪ P')
    (hd : Disjoint P P') (hne : (A ∩ P).Nonempty) : A ⊆ P := by
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 hA P P' hP hP' hsub
    (by rw [hd.inter_eq, inter_empty])).resolve_right fun h => ?_
  obtain ⟨a, ha, haP⟩ := hne
  exact disjoint_left.1 hd haP (h ha)

namespace ChamberTree

variable {X M : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [PathConnectedSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  [TopologicalSpace M] [T2Space M] {D : Doubling X M} {a₀ : D.seam} {W : Type}
  [MulAction (D.FlipGroup a₀) W] {T : SimpleGraph W} (R : ChamberTree D a₀ T)
  (hseam : D.seam = manifoldBoundary 3 X) {x : X} (hx : x ∈ cutSet R.cut.collar)
include hseam hx

/-- A chamber has boundary. -/
theorem manifoldBoundary_chamber_nonempty :
    (manifoldBoundary 3 ↥(piece R.cut x)).Nonempty := by
  by_contra hno
  rw [R.manifoldBoundary_chamber hseam hx] at hno
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) X
  have hclopen : IsClopen (piece R.cut x) := ⟨isClosed_piece R.cut.isOpenEmbedding hx,
    isOpen_iff_mem_nhds.2 fun z hz => mem_interior_iff_mem_nhds.1
      (mem_interior_piece hx hz fun h => hno ⟨⟨z, hz⟩, .inl h⟩)⟩
  obtain ⟨y, hy⟩ := R.surface_nonempty
  exact cutSet_subset_compl R.cut (connectedComponentIn_subset _ _
    ((hclopen.eq_univ ⟨x, mem_connectedComponentIn hx⟩).ge (mem_univ y))) hy

variable (hbinj : IsPi1Injective (manifoldBoundary 3 X)) (hor : IsOrientableManifold 3 X)
  (hirr : IsIrreducible X)
include hbinj hor hirr

omit [PathConnectedSpace X] in
/-- **The boundary components of a chamber with a normal core are tori.** -/
theorem nonempty_homeomorph_boundaryComponent
    {c : FundamentalGroup ↥(piece R.cut x) (pieceBase hx)} (hinf : ¬ IsOfFinOrder c)
    (hn : (Subgroup.zpowers c).Normal)
    (hreg : ∀ s : (Subtype.val ⁻¹' D.seam : Set ↥(piece R.cut x)),
      ∃ δ : Path (s : ↥(piece R.cut x)) (pieceBase hx),
        c ∈ peripheralSubgroupB (Subtype.val ⁻¹' D.seam) s δ)
    {y : ↥(piece R.cut x)} (hy : y ∈ manifoldBoundary 3 ↥(piece R.cut x)) :
    Nonempty (connectedComponentIn (manifoldBoundary 3 ↥(piece R.cut x)) y ≃ₜ
      Circle × Circle) := by
  classical
  obtain ⟨z, hzL, hzs⟩ | ⟨-, -, -, -, -, -, h⟩ := R.meets_seam_or_torusEnd hseam hx hy
  swap
  · exact h
  obtain ⟨hcpt, hconn, horQ, hirrQ⟩ := R.chamber_facts hirr hor hx
  have := hor.1.secondCountable
  have hc := R.cut.isOpenEmbedding
  have hseamc : IsClosed D.seam := hseam ▸ Canon.isClosed_manifoldBoundary
  set ends : Set X := R.cut.collar '' {p | p.2 = 1 ∨ p.2 = -1} with hends
  set BX : Set X := (ends ∪ D.seam) ∩ piece R.cut x with hBX
  set LX : Set X := connectedComponentIn BX z with hLX
  have hzBX : (z : X) ∈ BX := ⟨.inr hzs, z.2⟩
  have hLsub : LX ⊆ BX := connectedComponentIn_subset _ _
  have hLpre : IsPreconnected LX := isPreconnected_connectedComponentIn
  have hbd := R.manifoldBoundary_chamber hseam hx
  -- the component, seen in the manifold
  have himg : Subtype.val '' connectedComponentIn (manifoldBoundary 3 ↥(piece R.cut x)) y = LX := by
    rw [connectedComponentIn_eq hzL, hbd]
    exact NormalSurfaces.TorusUniqueness.image_connectedComponentIn_preimage
      (A := ends ∪ D.seam) (y := z) (.inr hzs)
  suffices h : Nonempty (LX ≃ₜ Circle × Circle) from
    h.map ((IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr himg)).trans
  -- what meets it and is connected lies in it
  have hin : ∀ A : Set X, IsPreconnected A → A ⊆ BX → (A ∩ LX).Nonempty → A ⊆ LX :=
    fun A hA hsub ⟨a, haA, haL⟩ => by
      rw [hLX, connectedComponentIn_eq haL]
      exact hA.subset_connectedComponentIn haA hsub
  -- the component as a surface
  have hLsurf : CompactSpace LX ∧ ConnectedSpace LX ∧ IsOrientableManifold 2 LX ∧
      manifoldInterior 2 LX = univ := by
    obtain ⟨N, _, _, _, ⟨e⟩⟩ := hirrQ.exists_halfSpaceModel horQ
    have hb : e '' manifoldBoundary 3 ↥(piece R.cut x) = manifoldBoundary 3 N :=
      Canon.image_manifoldBoundary e
    have := e.compactSpace
    set eb := (e.image (manifoldBoundary 3 ↥(piece R.cut x))).trans (Homeomorph.setCongr hb)
    have hor2 := ((horQ.of_homeomorph e).manifoldBoundary_two.1).of_homeomorph eb.symm
    have hint2 : manifoldInterior 2 (manifoldBoundary 3 ↥(piece R.cut x)) = univ :=
      horQ.1.manifoldInterior_boundary_eq_univ
    have : CompactSpace (manifoldBoundary 3 ↥(piece R.cut x)) :=
      isCompact_iff_compactSpace.1 Canon.isClosed_manifoldBoundary.isCompact
    have := hor2.1.locallyPathConnectedSpace
    set K : Set (manifoldBoundary 3 ↥(piece R.cut x)) := connectedComponent ⟨y, hy⟩
    have hK : IsOpenEmbedding (Subtype.val : K → _) :=
      isOpen_connectedComponent.isOpenEmbedding_subtypeVal
    have : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
    have : ConnectedSpace K := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
    have : Nonempty K := ⟨⟨⟨y, hy⟩, mem_connectedComponent⟩⟩
    let φ : K ≃ₜ LX := ((IsEmbedding.subtypeVal.homeomorphImage _).trans
      (Homeomorph.setCongr (connectedComponentIn_eq_image hy).symm)).trans
        ((IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr himg))
    refine ⟨φ.compactSpace, φ.surjective.connectedSpace φ.continuous,
      (hor2.of_isOpenEmbedding hK).of_homeomorph φ, ?_⟩
    refine Canon.manifoldBoundary_eq_empty_iff.1 (eq_empty_of_forall_notMem fun v hv => ?_)
    obtain ⟨k, rfl⟩ := φ.surjective v
    have h1 := (Canon.mem_manifoldBoundary_iff_of_isOpenEmbedding (n := 2) hK k).2
      ((Canon.mem_manifoldBoundary_iff_of_isOpenEmbedding (n := 2) φ.isOpenEmbedding k).1 hv)
    exact notMem_empty _ ((Canon.manifoldBoundary_eq_empty_iff.2 hint2).le h1)
  obtain ⟨hLc, hLconn, hLor, hLint⟩ := hLsurf
  -- a torus in it is all of it
  have hwhole : ∀ g : C(Circle × Circle, X), Injective g → range g ⊆ LX →
      LX ⊆ range g ∧ Nonempty (LX ≃ₜ Circle × Circle) := fun g hg hgr => by
    let g' : C(Circle × Circle, LX) := ⟨fun p => ⟨g p, hgr (mem_range_self p)⟩, by fun_prop⟩
    have hg' : Injective g' := fun p p' e => hg (congrArg Subtype.val e)
    have hu : range g' = univ := IsClopen.eq_univ
      ⟨(isCompact_range g'.continuous).isClosed, (Canon.isOpenMap_of_injective_interior
        (fun p : Circle × Circle => Canon.manifoldInterior_torus.ge (mem_univ p))
        (fun v : LX => hLint.ge (mem_univ v)) g'.continuous hg').isOpen_range⟩ (range_nonempty g')
    refine ⟨fun v hv => ?_, ⟨((g'.continuous.isClosedEmbedding hg').isEmbedding.toHomeomorph
      |>.trans ((Homeomorph.setCongr hu).trans (Homeomorph.Set.univ _))).symm⟩⟩
    obtain ⟨p, hp⟩ := hu.ge (mem_univ (⟨v, hv⟩ : LX))
    exact ⟨p, congrArg Subtype.val hp⟩
  by_cases htor : ∃ w ∈ LX, w ∈ D.seam ∧
      Nonempty (connectedComponentIn (piece R.cut x ∩ D.seam) w ≃ₜ Circle × Circle)
  · obtain ⟨w, hw, hws, ⟨τ⟩⟩ := htor
    have hwF : w ∈ piece R.cut x ∩ D.seam := ⟨(hLsub hw).2, hws⟩
    exact (hwhole ⟨fun p => (τ.symm p : X), by fun_prop⟩
      (Subtype.val_injective.comp τ.symm.injective)
      (range_subset_iff.2 fun p => hin _ isPreconnected_connectedComponentIn
        (fun v hv => ⟨.inr (connectedComponentIn_subset _ _ hv).2,
          (connectedComponentIn_subset _ _ hv).1⟩)
        ⟨w, mem_connectedComponentIn hwF, hw⟩ (τ.symm p).2)).2
  -- so the regions in it are annuli
  have hregion : ∀ w ∈ LX, w ∈ D.seam → ∃ j : C(Circle × I, X), Injective j ∧
      range j = connectedComponentIn (piece R.cut x ∩ D.seam) w ∧
      ∀ p, j p ∈ ends ↔ p.2 = 0 ∨ p.2 = 1 := fun w hw hws =>
    (R.exists_region_annulus_or_torus hseam hbinj hor hx hinf hn hreg (hLsub hw).2
      hws).resolve_right fun h => htor ⟨w, hw, hws, h⟩
  -- the ends in it are annuli
  let endSet : R.cut.surface × ℝ → Set X := fun q =>
    R.cut.collar '' {p | (p.1 : X) ∈ connectedComponentIn R.cut.surface q.1 ∧ p.2 = q.2}
  have hend : ∀ q : R.cut.surface × ℝ, q.2 = 1 ∨ q.2 = -1 → R.cut.collar q ∈ LX →
      ∃ j : C(Circle × I, X), Injective j ∧ range j = endSet q ∧ range j ⊆ LX ∧
        ∀ p, j p ∈ D.seam ↔ p.2 = 0 ∨ p.2 = 1 := by
    rintro ⟨u, ε⟩ hε hq
    set S := connectedComponentIn R.cut.surface (u : X) with hS
    have hSsub : S ⊆ R.cut.surface := connectedComponentIn_subset _ _
    have hpre : IsPreconnected (endSet (u, ε)) :=
      (((IsInducing.subtypeVal.isPreconnected_image.1 (by
        rw [Subtype.image_preimage_coe, inter_eq_right.2 hSsub]
        exact isPreconnected_connectedComponentIn) :
          IsPreconnected (Subtype.val ⁻¹' S : Set R.cut.surface))).prod
            isPreconnected_singleton).image _ hc.continuous.continuousOn
    have hqE : R.cut.collar (u, ε) ∈ endSet (u, ε) :=
      ⟨(u, ε), ⟨mem_connectedComponentIn u.2, rfl⟩, rfl⟩
    have hEe : endSet (u, ε) ⊆ ends := image_mono fun p hp => by
      show p.2 = 1 ∨ p.2 = -1
      rw [hp.2]
      exact hε
    have hEP : endSet (u, ε) ⊆ piece R.cut x := by
      rw [piece, connectedComponentIn_eq (hLsub hq).2]
      refine hpre.subset_connectedComponentIn hqE ?_
      rintro _ ⟨p, ⟨-, hp⟩, rfl⟩ ⟨p', hp', e⟩
      rw [hc.injective e] at hp'
      rcases hε with h | h <;> simp only at h hp <;> linarith [hp'.1, hp'.2]
    have hEL : endSet (u, ε) ⊆ LX :=
      hin _ hpre (fun v hv => ⟨.inl (hEe hv), hEP hv⟩) ⟨_, hqE, hq⟩
    rcases R.annulus_or_torus u u.2 with ⟨j, hj, hr, hrim⟩ | ⟨hoff, ⟨τ⟩⟩
    · have hjS : ∀ p, j p ∈ R.cut.surface := fun p => hSsub (hr.le (mem_range_self p))
      have hrange : range (fun p => R.cut.collar (⟨j p, hjS p⟩, ε)) = endSet (u, ε) := by
        refine Subset.antisymm ?_ ?_
        · rintro _ ⟨p, rfl⟩
          exact ⟨(⟨j p, hjS p⟩, ε), ⟨hr.le (mem_range_self p), rfl⟩, rfl⟩
        · rintro _ ⟨⟨v, t⟩, ⟨hv, ht⟩, rfl⟩
          obtain ⟨p, hp⟩ := hr.ge hv
          exact ⟨p, congrArg R.cut.collar (Prod.ext (Subtype.ext hp) ht.symm)⟩
      exact ⟨⟨fun p => R.cut.collar (⟨j p, hjS p⟩, ε),
        hc.continuous.comp (by fun_prop)⟩,
        fun p p' e => hj (congrArg Subtype.val (congrArg Prod.fst (hc.injective e))),
        hrange, hrange.trans_subset hEL, fun p => (R.collar_mem_seam _ ε).trans (hrim p)⟩
    · -- a torus end would be the component
      exfalso
      let g : C(Circle × Circle, X) := ⟨fun p => R.cut.collar (⟨τ.symm p, hSsub (τ.symm p).2⟩, ε),
        hc.continuous.comp (by fun_prop)⟩
      have hg : Injective g := fun p p' h => τ.symm.injective (Subtype.ext
        (congrArg (fun q : R.cut.surface × ℝ => (q.1 : X)) (hc.injective h)))
      obtain ⟨p, hp⟩ := (hwhole g hg (range_subset_iff.2 fun p =>
        hEL ⟨(⟨τ.symm p, hSsub (τ.symm p).2⟩, ε), ⟨(τ.symm p).2, rfl⟩, rfl⟩)).1
        (mem_connectedComponentIn hzBX)
      exact disjoint_left.1 hoff (τ.symm p).2
        ((R.collar_mem_seam _ ε).1 ((show g p = (z : X) from hp).symm ▸ hzs))
  -- there are finitely many
  let S₁ : Set (Set X) :=
    (fun w => connectedComponentIn (piece R.cut x ∩ D.seam) w) '' (LX ∩ D.seam)
  let S₂ : Set (Set X) := endSet '' {q | (q.2 = 1 ∨ q.2 = -1) ∧ R.cut.collar q ∈ LX}
  have hS₂ : S₂.Finite := by
    refine ((R.isSurface.finite_components.prod (Set.toFinite {(1 : ℝ), -1})).image
      fun q : Set X × ℝ => R.cut.collar '' {p | (p.1 : X) ∈ q.1 ∧ p.2 = q.2}).subset ?_
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨(_, q.2), ⟨⟨_, q.1.2, rfl⟩, hq.1⟩, rfl⟩
  have hS₁ : S₁.Finite := by
    choose f hf hfc hfy hfi using fun p => R.exists_rimCircle (D := D) p
    have : CompactSpace (Subtype.val ⁻¹' R.cut.surface : Set D.seam) := by
      have : CompactSpace D.seam := isCompact_iff_compactSpace.1 hseamc.isCompact
      exact isCompact_iff_compactSpace.1 ((R.cut.isCompact.isClosed.preimage
        continuous_subtype_val).isCompact)
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun p => range (f p))
      (fun p => (hf p).isOpen_range) fun p _ => mem_iUnion.2 ⟨p, hfy p⟩
    refine ((t.finite_toSet.prod (Set.toFinite {(1 : ℝ), -1})).image
      fun q : (Subtype.val ⁻¹' R.cut.surface : Set D.seam) × ℝ =>
        connectedComponentIn (piece R.cut x ∩ D.seam)
          (R.cut.collar (⟨((q.1 : D.seam) : X), q.1.2⟩, q.2))).subset ?_
    rintro _ ⟨w, ⟨hw, hws⟩, rfl⟩
    obtain ⟨j, -, hr, hje⟩ := hregion w hw hws
    obtain ⟨⟨v, ε⟩, hε, hv⟩ := (hje (1, 0)).2 (.inl rfl)
    have hjG := connectedComponentIn_subset _ _ (hr.le (mem_range_self (1, 0)))
    have hvs : (v : X) ∈ D.seam := (R.collar_mem_seam v ε).1 (hv.symm ▸ hjG.2)
    let v' : (Subtype.val ⁻¹' R.cut.surface : Set D.seam) := ⟨⟨v, hvs⟩, v.2⟩
    obtain ⟨q, hq, a, ha⟩ := mem_iUnion₂.1 (ht (mem_univ v'))
    refine ⟨(q, ε), ⟨hq, hε⟩, ?_⟩
    show connectedComponentIn _ _ = connectedComponentIn _ w
    rw [connectedComponentIn_eq (hr.le (mem_range_self (1, 0))), ← hv]
    -- the rim of the end runs in the region
    let g : Circle → X := fun b => R.cut.collar (⟨((f q b : D.seam) : X), (f q b).2⟩, ε)
    have hgc : Continuous g := hc.continuous.comp (by fun_prop)
    obtain ⟨b, hb⟩ := hfy q
    have hga : g a = R.cut.collar (v, ε) := by
      show R.cut.collar (⟨((f q a : D.seam) : X), (f q a).2⟩, ε) = _
      simp only [ha, v']
    have hgcut : range g ⊆ cutSet R.cut.collar := by
      rintro _ ⟨b', rfl⟩ ⟨p, hp, e⟩
      rw [hc.injective e] at hp
      rcases hε with h | h <;> simp only at h <;> linarith [hp.1, hp.2]
    have hgP : range g ⊆ piece R.cut x ∩ D.seam := fun v'' hv'' => by
      refine ⟨?_, ?_⟩
      · rw [piece, connectedComponentIn_eq (hga ▸ hv.symm ▸ hjG.1 : g a ∈ piece R.cut x)]
        exact (isPreconnected_range hgc).subset_connectedComponentIn ⟨a, rfl⟩ hgcut hv''
      · obtain ⟨b', rfl⟩ := hv''
        exact (R.collar_mem_seam _ ε).2 (f q b' : D.seam).2
    refine (connectedComponentIn_eq ?_).symm
    rw [← hga]
    refine (isPreconnected_range hgc).subset_connectedComponentIn ⟨a, rfl⟩ hgP ⟨b, ?_⟩
    simp only [g, hb]
  have := hS₁.to_subtype
  have := hS₂.to_subtype
  -- the annuli
  have hann : ∀ k : S₁ ⊕ S₂, ∃ j : C(Circle × I, LX), Injective j ∧
      Subtype.val '' range j = Sum.elim Subtype.val Subtype.val k ∧
      ∀ p, ((j p : X) ∈ if k.isLeft = true then ends else D.seam) ↔ p.2 = 0 ∨ p.2 = 1 := by
    have hres : ∀ (j : C(Circle × I, X)) (h : range j ⊆ LX), Injective j →
        ∃ j' : C(Circle × I, LX), Injective j' ∧ Subtype.val '' range j' = range j ∧
          ∀ p, (j' p : X) = j p := fun j h hj =>
      ⟨⟨fun p => ⟨j p, h (mem_range_self p)⟩, by fun_prop⟩,
        fun p p' e => hj (congrArg Subtype.val e), (range_comp Subtype.val _).symm, fun _ => rfl⟩
    rintro (⟨A, w, ⟨hw, hws⟩, rfl⟩ | ⟨A, q, hq, rfl⟩)
    · obtain ⟨j, hj, hr, hje⟩ := hregion w hw hws
      obtain ⟨j', hj', hr', e⟩ := hres j (hin _ (isPreconnected_range j.continuous)
        (hr.trans_subset fun v hv => ⟨.inr (connectedComponentIn_subset _ _ hv).2,
          (connectedComponentIn_subset _ _ hv).1⟩)
        ⟨w, hr.ge (mem_connectedComponentIn ⟨(hLsub hw).2, hws⟩), hw⟩) hj
      exact ⟨j', hj', hr'.trans hr, fun p => by simpa [e p] using hje p⟩
    · obtain ⟨j, hj, hr, hrL, hje⟩ := hend q hq.1 hq.2
      obtain ⟨j', hj', hr', e⟩ := hres j hrL hj
      exact ⟨j', hj', hr'.trans hr, fun p => by simpa [e p] using hje p⟩
  choose j hj hjr hjm using hann
  have hval : ∀ k p, (j k p : X) ∈ Sum.elim Subtype.val Subtype.val k := fun k p =>
    (hjr k).le ⟨_, mem_range_self p, rfl⟩
  have hleft : ∀ (A : S₁) (v : X), v ∈ (A : Set X) → v ∈ D.seam := by
    intro A v hv
    obtain ⟨w, _, hA⟩ := A.2
    rw [← hA] at hv
    exact (connectedComponentIn_subset _ _ hv).2
  have hright : ∀ (A : S₂) (v : X), v ∈ (A : Set X) → v ∈ ends := by
    intro A v hv
    obtain ⟨_, q, hq, rfl⟩ := A
    obtain ⟨p, hp, rfl⟩ := hv
    exact ⟨p, by show p.2 = 1 ∨ p.2 = -1; rw [hp.2]; exact hq.1, rfl⟩
  refine nonempty_homeomorph_torus_of_annuli hLor hLint Sum.isLeft j hj (fun v => ?_)
    (fun k k' hkk' hkind => ?_) fun k k' p p' hkind e => ?_
  · -- they cover
    have hcase : ∃ k : S₁ ⊕ S₂, (v : X) ∈ Sum.elim Subtype.val Subtype.val k := by
      by_cases hvs : (v : X) ∈ D.seam
      · exact ⟨.inl ⟨_, v, ⟨v.2, hvs⟩, rfl⟩, mem_connectedComponentIn ⟨(hLsub v.2).2, hvs⟩⟩
      · obtain ⟨p, hp, hpv⟩ := (hLsub v.2).1.resolve_right hvs
        exact ⟨.inr ⟨_, p, ⟨hp, hpv ▸ v.2⟩, rfl⟩, p, ⟨mem_connectedComponentIn p.1.2, rfl⟩, hpv⟩
    obtain ⟨k, hk⟩ := hcase
    obtain ⟨_, ⟨p, rfl⟩, hp⟩ := (hjr k).ge hk
    exact ⟨k, p, Subtype.ext hp⟩
  · -- of one kind they are apart
    rw [disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨p', hp'⟩
    have h1 := hval k p
    have h2 := hval k' p'
    rw [hp'] at h2
    refine hkk' ?_
    rcases k with ⟨A, w, hw, rfl⟩ | ⟨A, q, hq, rfl⟩ <;>
      rcases k' with ⟨A', w', hw', rfl⟩ | ⟨A', q', hq', rfl⟩ <;>
      simp only [Sum.isLeft_inl, Sum.isLeft_inr, Bool.true_eq_false, Bool.false_eq_true] at hkind
    · exact congrArg Sum.inl (Subtype.ext
        ((connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm))
    · obtain ⟨a, ⟨ha1, ha2⟩, hea⟩ := h1
      obtain ⟨a', ⟨ha1', ha2'⟩, hea'⟩ := h2
      obtain rfl := hc.injective (hea.trans hea'.symm)
      refine congrArg Sum.inr (Subtype.ext ?_)
      show endSet q = endSet q'
      simp only [endSet, ← ha2, ← ha2', connectedComponentIn_eq ha1,
        connectedComponentIn_eq ha1']
  · -- of different kinds they meet in rims
    have h2 := hval k' p'
    rw [← e] at h2
    refine (hjm k p).1 ?_
    rcases k with A | A <;> rcases k' with A' | A'
    · exact absurd rfl hkind
    · exact hright A' _ h2
    · exact hleft A' _ h2
    · exact absurd rfl hkind

end ChamberTree

end LowDimensionalTopology.Chambers

end
