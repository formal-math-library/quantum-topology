/-
Diffeomorphisms of a surface with several components that keep the paths between boundary points.
-/
import Canon.Lemmas.Manifold.OpensDiffeomorph
import Canon.Lemmas.StatementNotions.OpenModuli.Alexander.Families
import Canon.Lemmas.StatementNotions.OpenModuli.Alexander.Proofs.Rigidity

/-!
# Rigidity of surfaces with several components

On a compact oriented surface all of whose components have boundary, a diffeomorphism which is the
identity near the boundary and keeps the classes of the paths between boundary points is joined to
the identity by diffeomorphisms that fix a neighbourhood of the boundary.

## Main results

* `StatementNotions.OpenModuli.KeepsPaths.exists_mem_isotopyGroup`.
-/

open Set Function Metric Topology Filter TopologicalSpace
open StableMappingClass StableMappingClass.EarleEells
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

/-- Paths of a clopen part which are homotopic in the space are homotopic in the part. -/
theorem homotopic_of_isClopen {X : Type*} [TopologicalSpace X] {U : Set X} (hU : IsClopen U)
    {x y : U} {p q : Path x y}
    (h : (p.map continuous_subtype_val).Homotopic (q.map continuous_subtype_val)) :
    p.Homotopic q := by
  obtain ⟨H⟩ := h
  have hmem : ∀ w, H w ∈ U := eq_univ_iff_forall.1
    ((hU.preimage H.continuous).eq_univ ⟨(0, 0), by
      show H (0, 0) ∈ U
      rw [H.apply_zero]
      exact (p 0).2⟩)
  exact ⟨{ toFun := fun w => ⟨H w, hmem w⟩
           continuous_toFun := H.continuous.subtype_mk _
           map_zero_left := fun t => Subtype.ext (H.apply_zero t)
           map_one_left := fun t => Subtype.ext (H.apply_one t)
           prop' := fun s t ht => Subtype.ext (H.prop' s t ht) }⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [CompactSpace S] [T2Space S]

/-- The part of a diffeomorphism on a component with boundary. -/
theorem KeepsPaths.exists_move_component (o : Manifold.Orientation (𝓡∂ 2) S)
    {φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S} (hφ : KeepsPaths φ.toHomeomorph)
    (hφb : ∀ b ∈ (𝓡∂ 2).boundary S, ∀ᶠ x in 𝓝 b, φ x = x) {b : S} (hb : b ∈ (𝓡∂ 2).boundary S) :
    ∃ (F : Move (𝓡∂ 2) ℝ S) (W : Set S), IsOpen W ∧
      (𝓡∂ 2).boundary S ∩ connectedComponent b ⊆ W ∧ (∀ x, F.toFun (0, x) = x) ∧
      (∀ x ∈ connectedComponent b, F.toFun (1, x) = φ x) ∧
      (∀ t, ∀ x ∉ connectedComponent b, F.toFun (t, x) = x) ∧ ∀ t, ∀ x ∈ W, F.toFun (t, x) = x := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  let C : Opens S := ⟨connectedComponent b, isOpen_connectedComponent⟩
  have hC : IsClopen (C : Set S) := ⟨isClosed_connectedComponent, C.2⟩
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC.1.isCompact
  have : ConnectedSpace C := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hφb' : φ b = b := (hφb b hb).self_of_nhds
  have himg : φ '' C = C := by
    have h1 := φ.continuous.image_connectedComponent_subset b
    have h2 := φ.symm.continuous.image_connectedComponent_subset b
    rw [hφb'] at h1
    rw [show φ.symm b = b by conv_lhs => rw [← hφb', φ.symm_apply_apply]] at h2
    exact h1.antisymm fun x hx => ⟨φ.symm x, h2 (mem_image_of_mem _ hx), φ.apply_symm_apply x⟩
  obtain ⟨k, hk⟩ := Manifold.exists_diffeomorph_opens (I := 𝓡∂ 2) (J := 𝓡∂ 2) (n := ∞)
    (V := C) (U := C) (fun x _ => φ.isLocalDiffeomorph x) φ.injective.injOn himg
  have hbd : ∀ x : C, x ∈ (𝓡∂ 2).boundary C ↔ (x : S) ∈ (𝓡∂ 2).boundary S := fun x =>
    (Manifold.isLocalDiffeomorph_subtype_val (n := ∞) C x).isBoundaryPoint_iff (by simp)
  have hne : ((𝓡∂ 2).boundary C).Nonempty := ⟨⟨b, mem_connectedComponent⟩, (hbd _).2 hb⟩
  have hkb : ∀ x ∈ (𝓡∂ 2).boundary C, ∀ᶠ y in 𝓝 x, k y = y := fun x hx => by
    filter_upwards [continuous_subtype_val.continuousAt.eventually (hφb x ((hbd x).1 hx))] with y hy
    exact Subtype.ext ((hk y).trans hy)
  have hkeep : KeepsPaths k.toHomeomorph := fun x hx y hy hkx hky P => by
    induction P using Path.Homotopic.Quotient.ind with | mk p => ?_
    refine Path.Homotopic.Quotient.eq.2 (homotopic_of_isClopen hC ?_)
    have hx' : φ x = x := (hk x).symm.trans (congrArg Subtype.val hkx)
    have hy' : φ y = y := (hk y).symm.trans (congrArg Subtype.val hky)
    have h1 := Path.Homotopic.Quotient.eq.1 (hφ ((hbd x).1 hx) ((hbd y).1 hy) hx' hy'
      (Path.Homotopic.Quotient.mk (p.map continuous_subtype_val)))
    convert h1 using 1
    exact Path.ext (funext fun t => hk (p t))
  obtain ⟨g, r, hr, hCt⟩ := exists_isOfType (o.restrictOpens C) hne
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  obtain ⟨W, hW, hbW, G, hG0, hG1, hGW⟩ := exists_mem_isotopyGroup
    (KeepsPaths.classHom_eq_one m hCt
      (k := ⟨_, mem_nearFixing (o.restrictOpens C) hne k hkb⟩) hkeep)
  obtain ⟨F, hF, hFoff, -⟩ := Move.exists_implant Subtype.val_injective
    (Manifold.isLocalDiffeomorph_subtype_val C) G
  have hrange : range (Subtype.val : C → S) = connectedComponent b := Subtype.range_coe
  refine ⟨F, Subtype.val '' W, C.2.isOpenMap_subtype_val W hW, fun x hx => ?_, fun x => ?_,
    fun x hx => ?_, fun t x hx => hFoff t x (hrange ▸ hx), ?_⟩
  · exact ⟨⟨x, hx.2⟩, hbW ((hbd _).2 hx.1), rfl⟩
  · by_cases hx : x ∈ connectedComponent b
    · exact (hF 0 ⟨x, hx⟩).trans (congrArg Subtype.val (hG0 _))
    · exact hFoff 0 x (hrange ▸ hx)
  · exact (hF 1 ⟨x, hx⟩).trans ((congrArg Subtype.val (hG1 _)).trans (hk _))
  · rintro t _ ⟨x, hx, rfl⟩
    exact (hF t x).trans (congrArg Subtype.val (hGW t x hx))

/-- **Rigidity.** A diffeomorphism which is the identity near the boundary and keeps the paths
between boundary points is joined to the identity by diffeomorphisms that fix a neighbourhood of the
boundary. -/
theorem KeepsPaths.exists_mem_isotopyGroup (o : Manifold.Orientation (𝓡∂ 2) S)
    (hb : ∀ x : S, (connectedComponent x ∩ (𝓡∂ 2).boundary S).Nonempty)
    {φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S} (hφ : KeepsPaths φ.toHomeomorph)
    (hφb : ∀ b ∈ (𝓡∂ 2).boundary S, ∀ᶠ x in 𝓝 b, φ x = x) :
    ∃ W : Set S, IsOpen W ∧ (𝓡∂ 2).boundary S ⊆ W ∧ φ.toEquiv ∈ isotopyGroup (𝓡∂ 2) W := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  have hfin : Finite (ConnectedComponents S) := finite_of_compact_of_discrete
  choose b hbc hbb using fun i : ConnectedComponents S => hb (Quot.out i)
  have hC : ∀ i x, x ∈ connectedComponent (b i) ↔ (x : ConnectedComponents S) = i := fun i x => by
    have h1 : ((Quot.out i : S) : ConnectedComponents S) = i := Quot.out_eq i
    rw [← connectedComponent_eq (hbc i)]
    conv_rhs => rw [← h1, ConnectedComponents.coe_eq_coe']
  have hmem : ∀ x : S, x ∈ connectedComponent (b x) := fun x => (hC _ x).2 rfl
  choose F W hW hbW hF0 hF1 hFoff hFW using fun i => hφ.exists_move_component o hφb (hbb i)
  obtain ⟨G, hG, -⟩ := exists_move_of_disjoint (R := fun i => connectedComponent (b i))
    (fun i j hij => Set.disjoint_left.2 fun x hx hx' =>
      hij (((hC _ x).1 hx).symm.trans ((hC _ x).1 hx'))) F hFoff
  refine ⟨⋃ i, W i ∩ connectedComponent (b i),
    isOpen_iUnion fun i => (hW i).inter isOpen_connectedComponent,
    fun x hx => mem_iUnion.2 ⟨_, hbW _ ⟨hx, hmem x⟩, hmem x⟩, G,
    fun x => (hG _ 0 x (hmem x)).trans (hF0 _ x),
    fun x => (hG _ 1 x (hmem x)).trans (hF1 _ x (hmem x)), fun t x hx => ?_⟩
  obtain ⟨i, hiW, hiC⟩ := mem_iUnion.1 hx
  exact (hG i t x hiC).trans (hFW i t x hiW)

end StatementNotions.OpenModuli
