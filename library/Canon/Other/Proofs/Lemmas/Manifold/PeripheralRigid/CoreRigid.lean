import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CutSide
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.FrameBand
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.CutCore

/-!
# Rigidity seen on cores

Two side manifolds are cut along two-sided surfaces, the core of the second being the side of a
peripherally rigid function. A homeomorphism of the edges of the cores, along which the paths of
the cores between edge points correspond, extends to the cores.

## Main results

* `Canon.CutFrame.exists_homeomorph_core_of_boundaryPathIso`
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Canon

/-- A homeomorphism of a core onto a side that carries exactly the edge of the core to the zeros
restricts to one of the edge onto the edge of the side. -/
theorem SurfaceBand.exists_edge_homeomorph_of_iff {X L : Type*} [TopologicalSpace X]
    [TopologicalSpace L] {A₀ S : Set X} (u : SurfaceBand A₀ S) {k : L → ℝ}
    (e : u.core ≃ₜ {x // 0 ≤ k x}) (he : ∀ x : u.core, k (e x).1 = 0 ↔ x.1 ∈ u.edge) :
    ∃ r : u.edge ≃ₜ {x // k x = 0},
      ∀ x, e (ContinuousMap.inclusion u.edge_subset_core x) = Chartwise.edgeIncl k (r x) := by
  refine ⟨
    { toFun := fun x => ⟨(e (ContinuousMap.inclusion u.edge_subset_core x)).1, (he _).2 x.2⟩
      invFun := fun y => ⟨(e.symm (Chartwise.edgeIncl k y)).1,
        (he _).1 (by rw [e.apply_symm_apply]; exact y.2)⟩
      left_inv := fun x => Subtype.ext (congrArg Subtype.val
        (e.symm_apply_apply (ContinuousMap.inclusion u.edge_subset_core x)) :)
      right_inv := fun y => Subtype.ext
        (congrArg Subtype.val (e.apply_symm_apply (Chartwise.edgeIncl k y)) :)
      continuous_toFun := (continuous_subtype_val.comp
        (e.continuous.comp (ContinuousMap.continuous _))).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp (e.symm.continuous.comp
        (Chartwise.edgeIncl k).continuous)).subtype_mk _ }, fun x => Subtype.ext rfl⟩

namespace CutFrame

variable {M N : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [T2Space M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [T2Space N]
  {h : M → ℝ} {h' k : N → ℝ}
  [ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ h x}]
  [IsManifold (𝓡∂ 3) ∞ {x // 0 ≤ h x}]
  [ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ h' x}]

/-- A homeomorphism of a core onto a compact side gives one of the edge of the core onto the edge
of the side. -/
theorem exists_edge_homeomorph {S : Set {x // 0 ≤ h' x}} (D : CutFrame S)
    [CompactSpace {x // 0 ≤ h' x}] (hh : Chartwise.IsCompactSide h')
    (hbd : manifoldBoundary 3 {x // 0 ≤ h' x} = {x : {x // 0 ≤ h' x} | h' x = 0})
    (hS : IsClosed S) (hk : Chartwise.IsCompactSide k)
    (e : (D.surfaceBand hS).core ≃ₜ {x // 0 ≤ k x}) :
    ∃ r : (D.surfaceBand hS).edge ≃ₜ {x // k x = 0},
      ∀ x, e (ContinuousMap.inclusion (D.surfaceBand hS).edge_subset_core x) =
        Chartwise.edgeIncl k (r x) := by
  let u := D.surfaceBand hS
  let c := Homeomorph.setCongr (D.surfaceBand_core hS)
  have he : ∀ x : u.core, k (e x).1 = 0 ↔ x.1 ∈ u.edge := fun x => by
    have := D.apply_eq_zero_iff_of_homeomorph_cutCore hh hbd hS hk (c.symm.trans e) (c x)
    rw [Homeomorph.trans_apply, c.symm_apply_apply] at this
    refine this.trans ⟨?_, ?_⟩
    · rintro (hx | ⟨p, hp : |(p.2 : ℝ)| = 1, hpx⟩)
      · exact Or.inl ⟨hx, x.2⟩
      · exact Or.inr ⟨(p.1, ⟨p.2, abs_le.1 (hp.le.trans one_le_two)⟩), hp, hpx⟩
    · rintro (hx | ⟨q, hq : |(q.2 : ℝ)| = 1, hqx⟩)
      · exact Or.inl hx.1
      · exact Or.inr ⟨(q.1, ⟨q.2, by linarith [q.2.2.1], by linarith [q.2.2.2]⟩), hq, hqx⟩
  exact u.exists_edge_homeomorph_of_iff e he

/-- A homeomorphism of the edges of two cores along which the paths of the cores correspond
extends to the cores inducing the correspondence, when the second core is the side of a
peripherally rigid function. -/
theorem exists_homeomorph_core_of_boundaryPathIso [CompactSpace {x // 0 ≤ h x}]
    [CompactSpace {x // 0 ≤ h' x}] (hh : Chartwise.IsCompactSide h)
    (hb : Chartwise.SpheresBoundBalls {x | 0 < h x}) (hne : {x | 0 ≤ h x} ≠ univ)
    (hval : ContMDiff (𝓡∂ 3) (𝓡 3) ∞
      (Subtype.val : {x // 0 ≤ h x} → M))
    (hbd : manifoldBoundary 3 {x // 0 ≤ h x} = {x : {x // 0 ≤ h x} | h x = 0})
    (hinv : ∀ r : M → {x // 0 ≤ h x},
      (∀ x : {x // 0 ≤ h x}, r x = x) → ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ r {x | 0 ≤ h x})
    {S : Set {x // 0 ≤ h x}} (hS : IsSmoothTwoSidedSurface S)
    (hSb : ∀ x ∈ S, (connectedComponentIn S x ∩ manifoldBoundary 3 {x // 0 ≤ h x}).Nonempty)
    (D : CutFrame S) (hh' : Chartwise.IsCompactSide h')
    (hbd' : manifoldBoundary 3 {x // 0 ≤ h' x} = {x : {x // 0 ≤ h' x} | h' x = 0})
    {S' : Set {x // 0 ≤ h' x}} (hS' : IsClosed S') (D' : CutFrame S')
    (hk : Chartwise.IsCompactSide k) (hrigid : Chartwise.IsPeripherallyRigid M k)
    (e' : D'.cutCore ≃ₜ {x // 0 ≤ k x})
    (b : (D.surfaceBand hS.1).edge ≃ₜ (D'.surfaceBand hS').edge)
    (Θ : BoundaryPathIso (ContinuousMap.inclusion (D.surfaceBand hS.1).edge_subset_core)
      (ContinuousMap.inclusion (D'.surfaceBand hS').edge_subset_core) (b : C(_, _))) :
    ∃ (H : (D.surfaceBand hS.1).core ≃ₜ (D'.surfaceBand hS').core)
      (hH : ∀ x, H (ContinuousMap.inclusion (D.surfaceBand hS.1).edge_subset_core x) =
        ContinuousMap.inclusion (D'.surfaceBand hS').edge_subset_core (b x)),
      ∀ x y γ, Θ.toEquiv x y γ = quotientHomeomorphEquiv H (hH x) (hH y) γ := by
  let u := D.surfaceBand hS.1
  let u' := D'.surfaceBand hS'
  -- the source core is a side in which spheres bound balls
  obtain ⟨h₁, hh₁, hb₁, hsub₁, hset⟩ := hh.exists_cutSide hb hval hbd hinv hS hSb D
  obtain ⟨Φ, -⟩ := D.exists_homeomorph_core hS.1
  let e : u.core ≃ₜ {x // 0 ≤ h₁ x} := (((Homeomorph.setCongr (D.surfaceBand_core hS.1)).trans
    Φ).trans (IsEmbedding.subtypeVal.homeomorphImage _)).trans (Homeomorph.setCongr hset.symm)
  let e'' : u'.core ≃ₜ {x // 0 ≤ k x} := (Homeomorph.setCongr (D'.surfaceBand_core hS')).trans e'
  obtain ⟨r, hr⟩ := D.exists_edge_homeomorph hh hbd hS.1 hh₁ e
  obtain ⟨r', hr'⟩ := D'.exists_edge_homeomorph hh' hbd' hS' hk e''
  have hr₁ : ∀ y, e.symm (Chartwise.edgeIncl h₁ y) =
      ContinuousMap.inclusion u.edge_subset_core (r.symm y) := fun y =>
    e.injective (by
      rw [e.apply_symm_apply]
      exact ((hr (r.symm y)).trans (congrArg _ (r.apply_symm_apply y))).symm)
  obtain ⟨G, hG, hGΘ⟩ := hrigid h₁ hh₁ hb₁ (fun he => hne (univ_subset_iff.1
    (he.ge.trans (hsub₁.trans fun x (hx : 0 < h x) => hx.le)))) ((r.symm.trans b).trans r')
    ((Θ.precompHomeomorph e.symm (r.symm : C({x // h₁ x = 0}, u.edge)) hr₁).compHomeomorph
      (i'' := Chartwise.edgeIncl k) e'' (r' : C(u'.edge, {x // k x = 0})) hr')
  have hH : ∀ x, ((e.trans G).trans e''.symm) (ContinuousMap.inclusion u.edge_subset_core x) =
      ContinuousMap.inclusion u'.edge_subset_core (b x) := fun x => e''.injective (by
    refine (e''.apply_symm_apply (G (e _))).trans ?_
    refine (congrArg G (hr x)).trans ((hG (r x)).trans ?_)
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, r.symm_apply_apply]
    exact (hr' (b x)).symm)
  refine ⟨(e.trans G).trans e''.symm, hH, fun x y γ => ?_⟩
  obtain ⟨x, rfl⟩ := r.symm.surjective x
  obtain ⟨y, rfl⟩ := r.symm.surjective y
  have hx : ∀ z, e (ContinuousMap.inclusion u.edge_subset_core (r.symm z)) =
      Chartwise.edgeIncl h₁ z := fun z => (hr _).trans (congrArg _ (r.apply_symm_apply z))
  -- read through the two homeomorphisms of the cores onto sides
  have key := hGΘ x y (quotientHomeomorphEquiv e (hx x) (hx y) γ)
  induction γ using Path.Homotopic.Quotient.ind with | mk p => ?_
  refine (quotientHomeomorphEquiv e'' (hr' _) (hr' _)).injective (Eq.trans ?_ (key.trans ?_))
  · refine congrArg (quotientHomeomorphEquiv e'' (hr' _) (hr' _)) (congrArg (Θ.toEquiv _ _) ?_)
    exact congrArg Path.Homotopic.Quotient.mk
      (Path.ext (funext fun t => (e.symm_apply_apply (p t)).symm))
  · exact congrArg Path.Homotopic.Quotient.mk
      (Path.ext (funext fun t => (e''.apply_symm_apply (G (e (p t)))).symm))

end CutFrame

end Canon

end
