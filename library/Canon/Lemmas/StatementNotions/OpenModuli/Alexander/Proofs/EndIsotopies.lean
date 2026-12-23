/-
Diffeomorphisms of a surface with ends that keep the arcs of a cut system.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Alexander.ComponentMotion
import Canon.Lemmas.StatementNotions.OpenModuli.Alexander.Proofs.CutMotion
import Canon.Lemmas.StatementNotions.OpenModuli.Alexander.Proofs.EndExtension
import Canon.Lemmas.StatementNotions.OpenModuli.Alexander.Proofs.Isotopy
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.CappedParts
import Canon.Lemmas.StatementNotions.OpenModuli.HalfDiscs

/-!
# Isotopies of surfaces with ends

A diffeomorphism which fixes the ends of a surface and keeps the boundary circles and the classes of
the arcs of a cut system is isotopic to the identity relative to the ends.

## Main results

* `StatementNotions.OpenModuli.CappedSurface.hasMotion_of_components`: the motion of the boundary.
* `StatementNotions.OpenModuli.IsEnds.mem_isotopyGroup_of_isCutSystem`: the isotopy.
-/

open Set Filter Topology Function Manifold Metric FareySet OpenClosedTFT TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {ι : Type} [Finite ι]

section Capped

variable (M : CappedSurface ι) {j : S → M.carrier} {κ' : Type} [Finite κ'] {κ : κ' → Strip S}

/-- **Diffeomorphisms that keep the arcs of a cut system** end motions of the boundary, also on
surfaces with several components. -/
theorem CappedSurface.hasMotion_of_components
    (hb : ∀ x : M.carrier, (connectedComponent x ∩ (𝓡∂ 2).boundary M.carrier).Nonempty)
    (hj : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j) (hji : Injective j) (hjr : range j = M.opened)
    (hκ : IsCutSystem κ) {r : ℝ} (hr : 1 ≤ r)
    {φ : M.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M.carrier} (hφ : M.orientation.Preserves M.orientation φ)
    (hcap : ∀ i y, ‖y.1‖ ≤ r → φ.toHomeomorph (M.cap i y) = M.cap i y)
    (hφb : ∀ x ∈ (𝓡∂ 2).boundary M.carrier,
      φ x ∈ connectedComponentIn ((𝓡∂ 2).boundary M.carrier) x)
    {γ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S} (hγ : ∀ x, φ (j x) = j (γ x))
    (hγκ : ∀ i, mapArcs γ.isLocalDiffeomorph (.mk (κ i).arc) = .mk (κ i).arc) :
    HasMotion (⋃ i, M.cap i '' {y | ‖y.1‖ ≤ r}) φ := by
  have : LocallyConnectedSpace M.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) M.carrier
  have hcl : ∀ a : ConnectedComponents M.carrier, IsClopen (ConnectedComponents.mk ⁻¹' {a}) :=
    fun a => (isClopen_discrete {a}).preimage ConnectedComponents.continuous_coe
  let U : ConnectedComponents M.carrier → Opens M.carrier := fun a => ⟨_, (hcl a).2⟩
  have hU : ∀ a, IsClosed (U a : Set M.carrier) := fun a => (hcl a).1
  have hd : Pairwise fun a a' => Disjoint (M.openedPart hj (U a) : Set S)
      (M.openedPart hj (U a')) := fun a a' haa' =>
    disjoint_left.2 fun x hx hx' => haa' (Eq.trans (Eq.symm hx) hx')
  have hcut := (isCutSystem_iff_forall (fun a => CappedSurface.isClosed_openedPart (hU a) hj) hd
    (fun x => ⟨ConnectedComponents.mk (j x), rfl⟩) κ).1 hκ
  have : SecondCountableTopology (EuclideanHalfSpace 2) := (𝓡∂ 2).secondCountableTopology
  have : SecondCountableTopology M.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) M.carrier
  have : SecondCountableTopology S :=
    (hj.isLocalHomeomorph.isOpenEmbedding_of_injective hji).isEmbedding.secondCountableTopology
  refine OpenModuli.hasMotion_of_components fun x => ?_
  have hx : (U x : Set M.carrier) = connectedComponent x := connectedComponents_preimage_singleton
  have : ConnectedSpace (M.part (hU x)).carrier :=
    isConnected_iff_connectedSpace.1 (hx ▸ isConnected_connectedComponent)
  obtain ⟨b, hbx, hb'⟩ := hb x
  have hbd : ∀ y : U x, y ∈ (𝓡∂ 2).boundary (U x) ↔ (y : M.carrier) ∈ (𝓡∂ 2).boundary M.carrier :=
    fun y => (isLocalDiffeomorph_subtype_val (n := ∞) (U x) y).isBoundaryPoint_iff (by simp)
  have himg : φ '' U x = U x := by
    have h1 : φ b ∈ connectedComponent b :=
      isPreconnected_connectedComponentIn.subset_connectedComponent
        (mem_connectedComponentIn hb') (hφb b hb')
    have h2 := φ.toHomeomorph.image_connectedComponentIn (mem_univ b)
    rw [connectedComponentIn_univ, image_univ, φ.toHomeomorph.range_coe,
      connectedComponentIn_univ] at h2
    rw [hx, connectedComponent_eq hbx]
    exact h2.trans (connectedComponent_eq h1).symm
  obtain ⟨k, hk⟩ := Manifold.exists_diffeomorph_opens (I := 𝓡∂ 2) (J := 𝓡∂ 2) (n := ∞)
    (V := U x) (U := U x) (fun x _ => φ.isLocalDiffeomorph x) φ.injective.injOn himg
  refine ⟨U x, k, hx, hk, ?_⟩
  have hko : (M.orientation.restrictOpens (U x)).Preserves (M.orientation.restrictOpens (U x)) k :=
    Manifold.Orientation.preserves_restrictOpens_of_comp hk
      (k.mdifferentiable (by simp)) (fun y _ => φ.mdifferentiable (by simp) y) fun y _ => hφ y
  have hkb : ∀ y ∈ (𝓡∂ 2).boundary (U x),
      k y ∈ connectedComponentIn ((𝓡∂ 2).boundary (U x)) y := by
    intro y hy
    set A := connectedComponentIn ((𝓡∂ 2).boundary M.carrier) (y : M.carrier) with hA
    have hyA : (y : M.carrier) ∈ A := mem_connectedComponentIn ((hbd y).1 hy)
    have hAC : A ⊆ U x :=
      (isPreconnected_connectedComponentIn.subset_connectedComponent hyA).trans
        (hx.trans (connectedComponent_eq (hx.subset y.2))).symm.subset
    have hA' : (Subtype.val : U x → M.carrier) '' (Subtype.val ⁻¹' A) = A :=
      image_preimage_eq_of_subset fun z hz => ⟨⟨z, hAC hz⟩, rfl⟩
    have hA2 : IsPreconnected ((Subtype.val : U x → M.carrier) ⁻¹' A) :=
      IsInducing.subtypeVal.isPreconnected_image.1 (hA'.symm ▸ isPreconnected_connectedComponentIn)
    refine hA2.subset_connectedComponentIn hyA
      (fun z hz => (hbd z).2 (connectedComponentIn_subset _ _ hz)) ?_
    show (k y : M.carrier) ∈ A
    rw [hk]
    exact hφb y ((hbd y).1 hy)
  have hj' := M.isLocalDiffeomorph_partMap (hU x) hj
  have hr' := M.range_partMap (hU x) hj hjr
  have hcap' : ∀ (i : {i // range (M.cap i) ⊆ U x}) y, ‖y.1‖ ≤ r →
      k.toHomeomorph ((M.part (hU x)).cap i y) = (M.part (hU x)).cap i y := fun i y hy =>
    Subtype.ext ((hk _).trans (hcap i y hy))
  have hK : (Subtype.val ⁻¹' ⋃ i, M.cap i '' {y | ‖y.1‖ ≤ r} : Set (U x)) =
      ⋃ i, (M.part (hU x)).cap i '' {y | ‖y.1‖ ≤ r} := by
    ext z
    constructor
    · intro hz
      obtain ⟨i, y, hy, hyz⟩ := mem_iUnion.1 hz
      exact mem_iUnion.2 ⟨⟨i, M.range_cap_subset (hU x) (hyz ▸ z.2)⟩, y, hy, Subtype.ext hyz⟩
    · intro hz
      obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hz
      exact mem_iUnion.2 ⟨i, y, hy, rfl⟩
  rw [hK]
  refine (M.part (hU x)).hasMotion_of_isCutSystem (j := ⟨_, hj'.contMDiff.continuous⟩)
    (κ := partStrips κ (M.openedPart hj (U x))) ⟨⟨b, hx.ge hbx⟩, (hbd _).2 hb'⟩ hj'
    (M.injective_partMap (hU x) hj hji) hr' (hcut x) hr hko hcap' hkb fun i => ?_
  obtain ⟨Γ⟩ : Joined _ _ := Quotient.exact (hγκ i.1)
  have hjc := hj.contMDiff.continuous
  have h0 : ∀ t, (Γ 0).1 t = γ ((κ i.1).arc.1 t) := fun t => by
    rw [Γ.source]
    rfl
  have h1 : ∀ t, (Γ 1).1 t = (κ i.1).arc.1 t := fun t => by
    rw [Γ.target]
  have hΓ : ∀ z : unitInterval × unitInterval, j ((Γ z.1).1 z.2) ∈ U x :=
    forall_mem_of_preconnectedSpace (hU x) (by fun_prop) (z₀ := (1, 0)) (by
      rw [h1]
      exact i.2 ⟨_, rfl⟩)
  refine ArcClass.mk_eq_mk_of_homotopy ⟨fun z => ⟨j ((Γ z.1).1 z.2), hΓ z⟩, by fun_prop⟩
    (fun t => Subtype.ext ?_) (fun t => Subtype.ext ?_) fun t => ?_
  · exact (congrArg j (h0 t)).trans ((hγ _).symm.trans
      (hk (M.partMap (hU x) hj ⟨(κ i.1).arc.1 t, i.2 ⟨_, rfl⟩⟩)).symm)
  · exact congrArg j (h1 t)
  · have hf := M.mapsTo_free hj hjr.le
    have hf' : ∀ z : U x, (z : M.carrier) ∈ M.free → z ∈ (M.part (hU x)).free := fun z hz =>
      ⟨(hbd z).2 hz.1, fun i u hu h => hz.2 i.1 u hu (congrArg Subtype.val h)⟩
    exact ⟨hf' _ (hf (Γ t).2.1), hf' _ (hf (Γ t).2.2)⟩

end Capped

variable {o : Manifold.Orientation (𝓡∂ 2) S} {e : ι → EuclideanHalfSpace 2 → S} {r R : ℝ}
  {κ' : Type} [Finite κ'] {κ : κ' → Strip S}

/-- **Rigidity of cut systems.** A diffeomorphism which fixes the ends of a surface and keeps the
boundary circles and the classes of the arcs of a cut system is isotopic to the identity. -/
theorem IsEnds.mem_isotopyGroup_of_isCutSystem (h : IsEnds R o e) (hr : 1 < r) (hr' : r < R)
    (hb : ∀ x : S, (connectedComponent x ∩ (𝓡∂ 2).boundary S).Nonempty) (hκ : IsCutSystem κ)
    {γ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S} (hγ : o.Preserves o γ)
    (hγe : ∀ i z, 1 < ‖z.1‖ → ‖z.1‖ < r → γ (e i z) = e i z)
    (hγb : ∀ x ∈ (𝓡∂ 2).boundary S, γ x ∈ connectedComponentIn ((𝓡∂ 2).boundary S) x)
    (hγκ : ∀ i, mapArcs γ.isLocalDiffeomorph (.mk (κ i).arc) = .mk (κ i).arc) :
    γ.toEquiv ∈ isotopyGroup (𝓡∂ 2) (⋃ i, e i '' {z | 1 < ‖z.1‖ ∧ ‖z.1‖ < r}) := by
  obtain ⟨M, j, hj, hji, -, hjr, hje, hext⟩ := h.exists_extension hr hr'
  obtain ⟨φ, hφ, hφj, hcap, hiso⟩ := hext γ hγ hγe
  have hjc := hj.contMDiff.continuous
  have hbj : ∀ x, x ∈ (𝓡∂ 2).boundary S ↔ j x ∈ (𝓡∂ 2).boundary M.carrier := fun x => by
    rw [← mem_preimage, hj.preimage_boundary (by simp)]
  have hbM := M.nonempty_inter_boundary hj hjr hb
  have hφb : ∀ x ∈ (𝓡∂ 2).boundary M.carrier,
      φ x ∈ connectedComponentIn ((𝓡∂ 2).boundary M.carrier) x := fun x hx => by
    by_cases hxj : x ∈ range j
    · obtain ⟨x, rfl⟩ := hxj
      have hx' := (hbj x).2 hx
      rw [hφj]
      refine (isPreconnected_connectedComponentIn.image _ hjc.continuousOn
        ).subset_connectedComponentIn (mem_image_of_mem _ (mem_connectedComponentIn hx')) ?_
        (mem_image_of_mem _ (hγb x hx'))
      rintro _ ⟨y, hy, rfl⟩
      exact (hbj y).1 (connectedComponentIn_subset _ _ hy)
    · rw [hjr, CappedSurface.opened, notMem_compl_iff] at hxj
      obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hxj
      rw [hcap i y (le_trans hy hr.le)]
      exact mem_connectedComponentIn hx
  obtain ⟨H, hH, h0, h1, hHK, hpath⟩ :=
    M.hasMotion_of_components hbM hj hji hjr hκ hr.le hφ hcap hφb hφj hγκ
  refine hiso (mem_isotopyGroup_of_motion M.orientation hbM (isSqueezable_halfDiscs
    M.isLocalDiffeomorph_cap M.injective_cap M.disjoint_cap (by linarith)) ?_ ?_ hH h0 h1
    (fun t x hx => hHK t x ?_) hpath)
  · rintro _ ⟨i, rfl⟩
    rw [← mem_preimage, (M.isLocalDiffeomorph_cap i).preimage_boundary (by simp),
      HalfSpace.mem_boundary_iff, HalfSpace.val_symm (by simp)]
    rfl
  · intro x hx
    obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hx
    exact hcap i y (le_of_lt hy)
  · obtain ⟨i, y, hy, hyx⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨i, y, (show ‖y.1‖ < r from hy).le, hyx⟩

end StatementNotions.OpenModuli
