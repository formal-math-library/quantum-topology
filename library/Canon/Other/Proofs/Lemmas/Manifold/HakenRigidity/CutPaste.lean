import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.EndSlab
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.StageCut
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.BandPaste
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.CoreRigid
import Mathlib.Analysis.Convex.Contractible

/-!
# Cutting closed manifolds along surfaces and pasting back

A closed 3-manifold in which spheres bound balls, cut along a π₁-injective surface whose
components have infinite fundamental groups, is a proper compact side in which spheres bound balls
and into which discs retreat from the whole manifold. So two closed manifolds cut along such
surfaces are homeomorphic when the cut sides of the second are peripherally rigid and a
homeomorphism of the surfaces gives one of the boundaries of the cores along which the paths of
the cores correspond; the homeomorphism extends that of the surfaces over the bands and induces
the correspondence on the cores.

## Main results

* `Canon.CutFrame.exists_closedCutSide`
* `Canon.CutFrame.exists_homeomorph_closed`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff
open Path.Homotopic (Quotient)

namespace Canon.CutFrame

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

omit [T2Space N] [CompactSpace N] [ConnectedSpace N] [IsManifold (𝓡 3) ∞ N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- A π₁-injective component with infinite fundamental group lies in no open ball. -/
theorem not_connectedComponentIn_subset_ball {S : Set N} (hinj : IsPi1Injective S) {x : N}
    (hx : x ∈ S)
    [Infinite (FundamentalGroup (connectedComponentIn S x) ⟨x, mem_connectedComponentIn hx⟩)]
    (Φ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))) (hΦ : Φ.target = univ) :
    ¬ connectedComponentIn S x ⊆ Φ.symm '' ball 0 1 := by
  intro hsub
  let a : connectedComponentIn S x := ⟨x, mem_connectedComponentIn hx⟩
  have hsrc : connectedComponentIn S x ⊆ Φ.source := fun z hz => by
    obtain ⟨w, -, rfl⟩ := hsub hz
    exact Φ.map_target (hΦ.symm ▸ mem_univ w)
  let i : C(connectedComponentIn S x, EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun z => Φ z, Φ.continuousOn.comp_continuous continuous_subtype_val fun z => hsrc z.2⟩
  let j : C(EuclideanSpace ℝ (Fin 3), N) :=
    ⟨Φ.symm, Φ.continuousOn_symm.comp_continuous continuous_id fun w => hΦ.symm ▸ mem_univ w⟩
  have hji : ∀ z, j (i z) = z.1 := fun z => Φ.left_inv (hsrc z.2)
  refine not_subsingleton (FundamentalGroup (connectedComponentIn S x) a) ⟨fun γ δ => ?_⟩
  refine hinj.connectedComponentIn x a ?_
  induction γ using Path.Homotopic.Quotient.ind with | mk p => ?_
  induction δ using Path.Homotopic.Quotient.ind with | mk q => ?_
  refine Path.Homotopic.Quotient.eq.2 ?_
  have hp : ∀ r : Path a a, ((r.map i.continuous).map j.continuous).cast (hji a).symm (hji a).symm =
      r.map continuous_subtype_val := fun r => Path.ext (funext fun t => hji (r t))
  show (p.map continuous_subtype_val).Homotopic (q.map continuous_subtype_val)
  rw [← hp p, ← hp q]
  exact ((SimplyConnectedSpace.paths_homotopic (p.map i.continuous) (q.map i.continuous)).map
    j).pathCast _ _

/-- A closed manifold in which spheres bound balls, cut along a π₁-injective surface with infinite
fundamental groups, is a proper compact side in which spheres bound balls and into which discs
retreat from the manifold; the core is carried onto it and the copies of the surface onto the
edge. -/
theorem exists_closedCutSide (hB : Chartwise.SpheresBoundBalls (univ : Set N)) {S : Set N}
    (hne : S.Nonempty) (hinj : IsPi1Injective S) :
    letI := spaceHalfCharts N
    haveI := isManifold_spaceHalfCharts N
    ∀ (_ : IsSmoothTwoSidedSurface S)
      (_ : ∀ x ∈ S, ∀ y : connectedComponentIn S x,
        Infinite (FundamentalGroup (connectedComponentIn S x) y))
      (D : CutFrame S), ∃ (h : N → ℝ) (e : D.cutCore ≃ₜ {x // 0 ≤ h x}),
      Chartwise.IsCompactSide h ∧ Chartwise.SpheresBoundBalls {x | 0 < h x} ∧
      {x | 0 ≤ h x} ≠ univ ∧ Chartwise.DiscsRetreat univ {x | 0 ≤ h x} ∧
      ∀ x : D.cutCore, h (e x).1 = 0 ↔ x.1 ∈ D.slab '' {p | |(p.2 : ℝ)| = 1} := by
  let := spaceHalfCharts N
  have := isManifold_spaceHalfCharts N
  intro hS hinf D
  have hclosed : manifoldBoundary 3 N = ∅ :=
    manifoldBoundary_eq_empty_iff.2 (manifoldInterior_eq_univ_of_chartedSpace (n := 3))
  let h : N → ℝ := fun x => D.cutFunction x - 1 / 2
  have hset : {x | 0 ≤ h x} = {x | 1 / 2 ≤ D.cutFunction x} := Set.ext fun x =>
    sub_nonneg (a := D.cutFunction x)
  have hsm : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ D.cutFunction :=
    (D.contMDiff_cutFunction hS.1).comp (contMDiff_id_to_halfSpace _ _)
  have hh : Chartwise.IsCompactSide h := by
    refine ⟨hsm.sub contMDiff_const, fun x hx hd => ?_,
      (isClosed_le continuous_const (hsm.continuous.sub continuous_const)).isCompact⟩
    obtain ⟨v, hv⟩ := D.exists_mfderiv_cutFunction_ne_zero hS.1
      (sub_eq_zero.1 hx : D.cutFunction x = 1 / 2)
    let L := (isLocalDiffeomorph_id_spaceHalfCharts N).mfderivToContinuousLinearEquiv (by simp) x
    have hd' : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) D.cutFunction x = 0 := by
      have h1 := ((hsm x).mdifferentiableAt (by simp)).hasMFDerivAt.sub
        (hasMFDerivAt_const (I := 𝓡 3) (1 / 2 : ℝ) x)
      exact (sub_zero _).symm.trans (h1.mfderiv.symm.trans hd)
    refine hv ?_
    have h2 := mfderiv_spaceHalfCharts_apply isOpen_univ hsm.contMDiffOn (mem_univ x) (L.symm v)
    rw [hd'] at h2
    rw [show (isLocalDiffeomorph_id_spaceHalfCharts N).mfderivToContinuousLinearEquiv (by simp) x
      (L.symm v) = v from L.apply_symm_apply v] at h2
    exact h2.symm
  -- spheres bound balls
  have hb : Chartwise.SpheresBoundBalls {x | 0 < h x} := by
    refine hB.of_not_subset_ball (subset_univ _) fun y _ hy => ?_
    obtain ⟨C, hC, hyC, hle, ⟨z, -, hz⟩ | ⟨s, hs, hsC⟩⟩ :=
      D.exists_preconnected_escape (sub_nonpos.1 (not_lt.1 hy))
    · simp [hclosed] at hz
    refine ⟨C, hC, hyC, disjoint_left.2 fun z hz hzO => ?_, fun Φ hΦ _ hin => ?_⟩
    · linarith [hle z hz, show 0 < D.cutFunction z - 1 / 2 from hzO]
    · have := hinf s hs ⟨s, mem_connectedComponentIn hs⟩
      exact not_connectedComponentIn_subset_ball hinj hs Φ hΦ (hsC.trans hin)
  -- the core
  obtain ⟨Φ, -⟩ := D.exists_homeomorph_core hS.1
  let e : D.cutCore ≃ₜ {x // 0 ≤ h x} := Φ.trans (Homeomorph.setCongr hset.symm)
  refine ⟨h, e, hh, hb, fun he => ?_, ?_, fun x => ?_⟩
  · obtain ⟨s, hs⟩ := hne
    have h0 : 0 ≤ D.cutFunction s - 1 / 2 := (he.ge (mem_univ s) :)
    rw [D.cutFunction_eq_zero hs] at h0
    norm_num at h0
  · rw [hset]
    set G := {x | 1 / 2 ≤ D.cutFunction x}
    let ι : C(G, ↥(univ : Set N)) := ⟨fun x => ⟨x.1, trivial⟩, by fun_prop⟩
    refine Chartwise.DiscsRetreat.of_injective ι (fun _ => rfl) fun x => ?_
    have hG : IsPi1Injective G := Chartwise.isPi1Injective_of_homotopic_refl fun y a γ =>
      D.homotopic_refl_of_component hS hinj (fun x hx => .inr (hinf x hx)) a γ
    intro p q hpq
    refine hG x ?_
    induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
    induction q using Path.Homotopic.Quotient.ind with | mk q => ?_
    exact congrArg (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
      C(↥(univ : Set N), N)) (ι x)) hpq
  · have hi := D.interior_cutCore (M := N) hS.1
    have hpos : 0 < h (e x).1 ↔ x.1 ∉ D.slab '' {p | |(p.2 : ℝ)| = 1} := by
      rw [show 0 < h (e x).1 ↔ (e x).1 ∈ interior {y | 0 ≤ h y} by rw [hh.interior_eq]; rfl]
      refine ⟨fun hx => ?_, fun hx => mem_interior_of_homeomorph (EuclideanSpace ℝ (Fin 3))
        (B := {y | 0 ≤ h y}) e (hi.ge ⟨x.2, hx⟩)⟩
      have := mem_interior_of_homeomorph (EuclideanSpace ℝ (Fin 3)) (A := {y | 0 ≤ h y}) e.symm hx
      rw [e.symm_apply_apply] at this
      exact (hi.le this).2
    rw [show h (e x).1 = 0 ↔ ¬ 0 < h (e x).1 from
      ⟨fun hx => hx.not_gt, fun hx => le_antisymm (not_lt.1 hx) (e x).2⟩, hpos, not_not]

omit [T2Space N] [CompactSpace N] [ConnectedSpace N] [IsManifold (𝓡 3) ∞ N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- Classes of a subset are carried as by the homeomorphism of the model when the map is. -/
private theorem map_eq_of_core {M X X' : Type*} [TopologicalSpace M] [TopologicalSpace X]
    [TopologicalSpace X'] {C : Set M} {C' : Set N} (e : C ≃ₜ X) (e' : C' ≃ₜ X') (G : X ≃ₜ X')
    (Φ : M ≃ₜ N) (hΦ : ∀ z (hz : z ∈ C), Φ z = ((e.trans G).trans e'.symm) ⟨z, hz⟩)
    {x y : X} {c d : C} {c' d' : C'} {z w : X'} (hc : e.symm x = c) (hd : e.symm y = d)
    (hc' : e' c' = z) (hd' : e' d' = w) (hG : G x = z) (hG' : G y = w)
    (T : Quotient c d → Quotient c' d')
    (h : ∀ γ, quotientHomeomorphEquiv e' hc' hd' (T (quotientHomeomorphEquiv e.symm hc hd γ)) =
      quotientHomeomorphEquiv G hG hG' γ)
    (δ : Quotient c d) (hx : Φ c = c') (hy : Φ d = d') :
    (δ.map ⟨Subtype.val, continuous_subtype_val⟩).map (Φ : C(M, N)) =
      ((T δ).map ⟨Subtype.val, continuous_subtype_val⟩).cast hx hy := by
  obtain ⟨γ, rfl⟩ := (quotientHomeomorphEquiv e.symm hc hd).surjective δ
  rw [(quotientHomeomorphEquiv e' hc' hd').eq_symm_apply.2 (h γ)]
  induction γ using Path.Homotopic.Quotient.ind with | mk p => ?_
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
  exact (hΦ _ (e.symm (p t)).2).trans
    (congrArg (fun u => (e'.symm (G u) : N)) (e.apply_symm_apply (p t)))

/-- Closed manifolds cut along π₁-injective surfaces with infinite fundamental groups are
homeomorphic when the cut sides of the second are peripherally rigid and a homeomorphism of the
surfaces gives one of the edges of the cores along which the paths of the cores correspond. -/
theorem exists_homeomorph_closed {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (hBM : Chartwise.SpheresBoundBalls (univ : Set M))
    (hBN : Chartwise.SpheresBoundBalls (univ : Set N))
    (hrig : ∀ k : N → ℝ, Chartwise.IsCompactSide k → {x | 0 ≤ k x} ≠ univ →
      Chartwise.SpheresBoundBalls {x | 0 < k x} → Chartwise.DiscsRetreat univ {x | 0 ≤ k x} →
      Chartwise.IsPeripherallyRigid M k)
    {F : Set M} (hFne : F.Nonempty) {S : Set N} (hSne : S.Nonempty) :
    letI := spaceHalfCharts M
    letI := spaceHalfCharts N
    haveI := isManifold_spaceHalfCharts M
    haveI := isManifold_spaceHalfCharts N
    ∀ (hF : IsSmoothTwoSidedSurface F) (_ : IsPi1Injective F)
      (_ : ∀ x ∈ F, ∀ y : connectedComponentIn F x,
        Infinite (FundamentalGroup (connectedComponentIn F x) y))
      (hS : IsSmoothTwoSidedSurface S) (_ : IsPi1Injective S)
      (_ : ∀ x ∈ S, ∀ y : connectedComponentIn S x,
        Infinite (FundamentalGroup (connectedComponentIn S x) y))
      (D : CutFrame F) (D' : CutFrame S) (g : F ≃ₜ S) {ε : F → Bool} (_ : IsLocallyConstant ε)
      (b : (D.surfaceBand hF.1).edge ≃ₜ (D'.surfaceBand hS.1).edge),
      (∀ q, |(q.2 : ℝ)| = 1 → ∀ hq : (D.surfaceBand hF.1).band q ∈ (D.surfaceBand hF.1).edge,
        (b ⟨_, hq⟩ : N) = (D'.surfaceBand hS.1).band (g q.1, SurfaceBand.turn (ε q.1) q.2)) →
      ∀ Θ : BoundaryPathIso (ContinuousMap.inclusion (D.surfaceBand hF.1).edge_subset_core)
        (ContinuousMap.inclusion (D'.surfaceBand hS.1).edge_subset_core) (b : C(_, _)),
      ∃ Φ : M ≃ₜ N,
        (∀ q, |(q.2 : ℝ)| ≤ 1 → Φ ((D.surfaceBand hF.1).band q) =
          (D'.surfaceBand hS.1).band (g q.1, SurfaceBand.turn (ε q.1) q.2)) ∧
        ∀ (x y : (D.surfaceBand hF.1).edge)
          (γ : Quotient (ContinuousMap.inclusion (D.surfaceBand hF.1).edge_subset_core x)
            (ContinuousMap.inclusion (D.surfaceBand hF.1).edge_subset_core y))
          (hx : Φ x = b x) (hy : Φ y = b y),
          ((γ.map ⟨Subtype.val, continuous_subtype_val⟩).map (Φ : C(M, N))) =
            ((Θ.toEquiv x y γ).map ⟨Subtype.val, continuous_subtype_val⟩).cast hx hy := by
  let := spaceHalfCharts M
  let := spaceHalfCharts N
  have := isManifold_spaceHalfCharts M
  have := isManifold_spaceHalfCharts N
  intro hF hFinj hFinf hS hSinj hSinf D D' g ε hε b hcopy Θ
  obtain ⟨h, e₀, hh, hb, hne, -, he⟩ := exists_closedCutSide hBM hFne hFinj hF hFinf D
  obtain ⟨k, e₀', hk, hkb, hkne, hkr, he'⟩ := exists_closedCutSide hBN hSne hSinj hS hSinf D'
  let u := D.surfaceBand hF.1
  let u' := D'.surfaceBand hS.1
  -- the edges of the cores are the copies of the surfaces
  have hedge : ∀ {L : Type} [TopologicalSpace L] [T2Space L] [CompactSpace L]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L] [ChartedSpace (EuclideanHalfSpace 3) L]
      {T : Set L} (E : CutFrame T) (hT : IsClosed T) (x : L),
      x ∈ (E.surfaceBand hT).edge ↔ x ∈ E.slab '' {p | |(p.2 : ℝ)| = 1} :=
    fun {L} _ _ _ _ _ {T} E hT x => by
    refine ⟨?_, ?_⟩
    · rintro (⟨hx, -⟩ | ⟨q, hq : |(q.2 : ℝ)| = 1, rfl⟩)
      · rw [manifoldBoundary_eq_empty_iff.2
          (manifoldInterior_eq_univ_of_chartedSpace (n := 3))] at hx
        exact hx.elim
      · exact ⟨(q.1, ⟨q.2, by linarith [q.2.2.1], by linarith [q.2.2.2]⟩), hq, rfl⟩
    · rintro ⟨p, hp : |(p.2 : ℝ)| = 1, rfl⟩
      exact Or.inr ⟨(p.1, ⟨p.2, abs_le.1 (hp.le.trans one_le_two)⟩), hp, rfl⟩
  let e := (Homeomorph.setCongr (D.surfaceBand_core hF.1)).trans e₀
  let e' := (Homeomorph.setCongr (D'.surfaceBand_core hS.1)).trans e₀'
  obtain ⟨r, hr⟩ := u.exists_edge_homeomorph_of_iff e
    fun x => (he _).trans (hedge D hF.1 x.1).symm
  obtain ⟨r', hr'⟩ := u'.exists_edge_homeomorph_of_iff e'
    fun x => (he' _).trans (hedge D' hS.1 x.1).symm
  clear_value e e'
  have hr₁ : ∀ y, e.symm (Chartwise.edgeIncl h y) =
      ContinuousMap.inclusion u.edge_subset_core (r.symm y) := fun y => e.injective (by
    rw [e.apply_symm_apply]
    exact ((hr (r.symm y)).trans (congrArg _ (r.apply_symm_apply y))).symm)
  obtain ⟨G, hG, hGΘ⟩ := hrig k hk hkne hkb hkr h hh hb hne ((r.symm.trans b).trans r')
    ((Θ.precompHomeomorph e.symm (r.symm : C({x // h x = 0}, u.edge)) hr₁).compHomeomorph
      (i'' := Chartwise.edgeIncl k) e' (r' : C(u'.edge, {x // k x = 0})) hr')
  obtain ⟨Φ, hΦcore, hΦband⟩ := u.exists_homeomorph_extend u' g hε
    ((e.trans G).trans e'.symm) fun q hq h1 => by
    have hqe : u.band q ∈ u.edge := Or.inr ⟨q, h1, rfl⟩
    refine (congrArg Subtype.val (show ((e.trans G).trans e'.symm) ⟨u.band q, hq⟩ =
      ContinuousMap.inclusion u'.edge_subset_core (b ⟨_, hqe⟩) from ?_)).trans (hcopy q h1 hqe)
    refine e'.injective ((e'.apply_symm_apply _).trans ?_)
    refine (congrArg G (hr ⟨_, hqe⟩)).trans ((hG _).trans ?_)
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, r.symm_apply_apply]
    exact (hr' (b ⟨_, hqe⟩)).symm
  refine ⟨Φ, hΦband, fun x y => ?_⟩
  obtain ⟨x, rfl⟩ := r.symm.surjective x
  obtain ⟨y, rfl⟩ := r.symm.surjective y
  intro γ hx hy
  exact map_eq_of_core e e' G Φ hΦcore (hr₁ x) (hr₁ y) (hr' _) (hr' _) (hG x) (hG y)
    (Θ.toEquiv (r.symm x) (r.symm y)) (hGΘ x y) γ hx hy

end Canon.CutFrame

end
