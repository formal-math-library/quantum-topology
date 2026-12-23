import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.CutCapConnected

/-!
# Collapsing one side of a cut onto a point

When a component of the capped surface holds only one of the two new points, the old surface maps
onto it by sending everything else to that point. The map is onto on fundamental groups by loops
that stay on that side.
-/

noncomputable section

open Set Function Topology Filter

namespace Canon

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {e : C(Circle × ℝ, X)}
  {he : IsOpenEmbedding e} {j : C(Collar.rest e, Y)} {C : Set Y}

/-- The map that is the capping map on the part over `C` and sends all other points to `p`. -/
def sideCollapse (j : C(Collar.rest e, Y)) (C : Set Y) (p : C) (x : X) : C :=
  open scoped Classical in
  if hx : x ∈ Collar.rest e then if hC : j ⟨x, hx⟩ ∈ C then ⟨j ⟨x, hx⟩, hC⟩ else p else p

/-- On the part over `C` the collapse is the capping map. -/
theorem sideCollapse_of_mem (p : C) {x : Collar.rest e} (hC : j x ∈ C) :
    sideCollapse j C p x = ⟨j x, hC⟩ := by
  rw [sideCollapse, dif_pos x.2, dif_pos (show j ⟨x, x.2⟩ ∈ C from hC)]

/-- Off the part over `C` the collapse is constant. -/
theorem sideCollapse_of_notMem (p : C) {x : Collar.rest e} (hC : j x ∉ C) :
    sideCollapse j C p x = p := by
  rw [sideCollapse, dif_pos x.2, dif_neg (show j ⟨x, x.2⟩ ∉ C from hC)]

/-- The collapse is continuous when the collar over `C` runs into the point. -/
theorem continuous_sideCollapse [T2Space X] (he : IsOpenEmbedding e) (hC : IsClopen C) (p : C)
    (hp : ∀ V ∈ 𝓝 (p : Y), ∃ ε > (0 : ℝ), ∀ u s (hs : s ≠ 0), |s| < ε →
      j ⟨e (u, s), Collar.apply_mem_rest he u hs⟩ ∈ C →
      j ⟨e (u, s), Collar.apply_mem_rest he u hs⟩ ∈ V) :
    Continuous (sideCollapse j C p) := by
  classical
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ Collar.rest e
  · refine ContinuousOn.continuousAt ?_ ((isClosed_wall e).isOpen_compl.mem_nhds hx)
    rw [continuousOn_iff_continuous_domRestrict]
    refine (Topology.IsEmbedding.subtypeVal.continuous_iff).2 (Continuous.congr
      (f := fun y : Collar.rest e => if j y ∈ C then j y else (p : Y)) ?_ fun y => ?_)
    · refine Continuous.if (fun y hy => ?_) j.continuous continuous_const
      rw [show {y : Collar.rest e | j y ∈ C} = j ⁻¹' C from rfl,
        (hC.preimage j.continuous).frontier_eq] at hy
      exact absurd hy (notMem_empty y)
    · simp only [comp_apply, Set.domRestrict_apply]
      split_ifs with hy
      · rw [sideCollapse_of_mem p hy]
      · rw [sideCollapse_of_notMem p hy]
  · rw [mem_compl_iff, not_not] at hx
    obtain ⟨⟨u, s⟩, ⟨-, hs⟩, rfl⟩ := hx
    obtain rfl : s = 0 := hs
    have h0 : sideCollapse j C p (e (u, 0)) = p := by
      rw [sideCollapse, dif_neg fun hr => hr ⟨(u, 0), ⟨mem_univ _, rfl⟩, rfl⟩]
    intro V hV
    rw [h0, nhds_subtype_eq_comap] at hV
    obtain ⟨V', hV', hVV⟩ := mem_comap.1 hV
    obtain ⟨ε, hε, hεV⟩ := hp V' hV'
    have : e '' (univ ×ˢ Ioo (-ε) ε) ∈ 𝓝 (e (u, 0)) :=
      (he.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).mem_nhds
        ⟨(u, 0), ⟨mem_univ _, by simpa using hε⟩, rfl⟩
    refine Filter.mem_map.2 (mem_of_superset this ?_)
    rintro _ ⟨⟨u', s⟩, ⟨-, hs⟩, rfl⟩
    refine hVV ?_
    show ((sideCollapse j C p (e (u', s))) : Y) ∈ V'
    rcases eq_or_ne s 0 with rfl | hs0
    · rw [sideCollapse, dif_neg fun hr => hr ⟨(u', 0), ⟨mem_univ _, rfl⟩, rfl⟩]
      exact mem_of_mem_nhds hV'
    · let z : Collar.rest e := ⟨e (u', s), Collar.apply_mem_rest he u' hs0⟩
      show ((sideCollapse j C p (z : X)) : Y) ∈ V'
      by_cases hz : j z ∈ C
      · rw [sideCollapse_of_mem p hz]
        exact hεV u' s hs0 (abs_lt.2 ⟨hs.1, hs.2⟩) hz
      · rw [sideCollapse_of_notMem p hz]
        exact mem_of_mem_nhds hV'

/-- Every loop of the component comes from a loop on its side. -/
theorem exists_loop_sideCollapse [CompactSpace Y] (hY : IsTopologicalManifoldWithBoundary 2 Y)
    (hj : IsEmbedding j) (hC : IsClopen C) (hCc : IsConnected C) (p : C)
    (hp : (p : Y) ∈ manifoldInterior 2 Y)
    (hrange : ∀ y ∈ C, y ≠ (p : Y) → y ∈ range j) (f : C(X, C))
    (hf : ∀ x, f x = sideCollapse j C p x) {x₀ : Collar.rest e} (hx₀ : j x₀ ∈ C)
    (hne : j x₀ ≠ p) (γ : FundamentalGroup C (f x₀)) :
    ∃ l : Path (x₀ : X) x₀, (∀ t, ∃ z : Collar.rest e, (z : X) = l t ∧ j z ∈ C) ∧
      FundamentalGroup.map f x₀ (FundamentalGroup.fromPath ⟦l⟧) = γ := by
  have hCo := hC.isOpen.isOpenEmbedding_subtypeVal
  have hCm : IsTopologicalManifoldWithBoundary 2 C := hY.of_isOpenEmbedding hCo
  have := hCm.t2Space
  have := hCm.locallyPathConnectedSpace
  have := isConnected_iff_connectedSpace.1 hCc
  have : PathConnectedSpace C := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hpi : p ∈ manifoldInterior 2 C := by
    by_contra hb
    exact (mem_manifoldBoundary_subtype_iff hC.isOpen p).1 hb hp
  obtain ⟨-, hsurj⟩ := isPathConnected_compl_point_and_surjective hpi
  have hfx : f x₀ = ⟨j x₀, hx₀⟩ := (hf _).trans (sideCollapse_of_mem p hx₀)
  have hy₀ : f x₀ ∈ ({p}ᶜ : Set C) := fun h0 =>
    hne ((congrArg Subtype.val hfx).symm.trans (congrArg Subtype.val h0))
  obtain ⟨δ, hδ⟩ := hsurj ⟨f x₀, hy₀⟩ γ
  induction δ using Path.Homotopic.Quotient.ind with | mk m => ?_
  have hm : ∀ t, ((m t : C) : Y) ∈ range j := fun t =>
    hrange _ (m t).1.2 fun hp' => (m t).2 (Subtype.ext hp')
  let ω : unitInterval → Collar.rest e := fun t => hj.toHomeomorph.symm ⟨_, hm t⟩
  have hω : Continuous ω := hj.toHomeomorph.symm.continuous.comp
    ((continuous_subtype_val.comp (continuous_subtype_val.comp m.continuous)).subtype_mk _)
  have hjω : ∀ t, j (ω t) = ((m t : C) : Y) := fun t =>
    congrArg Subtype.val (hj.toHomeomorph.apply_symm_apply ⟨_, hm t⟩)
  have hend : ∀ t, m t = ⟨f x₀, hy₀⟩ → ω t = x₀ := fun t ht => hj.injective
    ((hjω t).trans ((congrArg (fun z : ({p}ᶜ : Set C) => ((z : C) : Y)) ht).trans
      (congrArg Subtype.val hfx)))
  let l : Path (x₀ : X) x₀ :=
    { toFun := fun t => ω t
      continuous_toFun := continuous_subtype_val.comp hω
      source' := congrArg Subtype.val (hend 0 m.source)
      target' := congrArg Subtype.val (hend 1 m.target) }
  have hmem : ∀ t, j (ω t) ∈ C := fun t => hjω t ▸ (m t).1.2
  refine ⟨l, fun t => ⟨ω t, rfl, hmem t⟩, Eq.trans ?_ hδ⟩
  refine congrArg (Quotient.mk _) (Path.ext (funext fun t => ?_))
  show f (ω t) = (m t : C)
  rw [hf, sideCollapse_of_mem p (hmem t)]
  exact Subtype.ext (hjω t)

end Canon
