/-
Diffeomorphisms of discs and annuli are isotopic to the identity.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Alexander.AnnulusMotion
import Canon.Lemmas.StatementNotions.OpenModuli.Alexander.DiscMotion
import Canon.Lemmas.StatementNotions.OpenModuli.Alexander.Proofs.Isotopy
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Exceptional

/-!
# Diffeomorphisms of discs and annuli

An orientation-preserving diffeomorphism of a surface which carries each boundary circle to itself
is isotopic to the identity if it moves only components that are discs or annuli.

## Main results

* `StatementNotions.OpenModuli.mem_isotopyGroup_of_isExceptional`.
-/

open Set Function Topology Manifold Metric TopologicalSpace
open StableMappingClass StableMappingClass.EarleEells
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S}

/-- A diffeomorphism that carries each boundary circle to itself is isotopic to the identity on the
components that are discs or annuli. -/
theorem exists_move_of_isExceptional (hφ : o.Preserves o φ)
    (hb : ∀ x ∈ (𝓡∂ 2).boundary S, φ x ∈ connectedComponentIn ((𝓡∂ 2).boundary S) x) {x : S}
    (hx : IsExceptional x) : ∃ F : Move (𝓡∂ 2) ℝ S, (∀ y, F.toFun (0, y) = y) ∧
      (∀ y ∈ connectedComponent x, F.toFun (1, y) = φ y) ∧
      ∀ t, ∀ y ∉ connectedComponent x, F.toFun (t, y) = y := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  let C : Opens S := ⟨connectedComponent x, isOpen_connectedComponent⟩
  have hbd : ∀ y : C, y ∈ (𝓡∂ 2).boundary C ↔ (y : S) ∈ (𝓡∂ 2).boundary S := fun y =>
    (Manifold.isLocalDiffeomorph_subtype_val (n := ∞) C y).isBoundaryPoint_iff (by simp)
  have : ConnectedSpace C := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have : CompactSpace C := isCompact_iff_compactSpace.1 hx.isCompact
  obtain ⟨b, hbC⟩ : ((𝓡∂ 2).boundary C).Nonempty := by
    rcases hx with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact ⟨e.symm ⟨1, by simp⟩, (mem_boundary_disc_iff (S := C) e _).2 (by
        rw [e.apply_symm_apply]
        simp)⟩
    · exact ⟨e.symm (annulusHomeo (1, 0)),
        (mem_boundary_cylinder_iff (S := C) (e.trans annulusHomeo.symm) _).2 (Or.inl (by simp))⟩
  -- the diffeomorphism of the component
  have himg : φ '' C = C := by
    have h1 : φ b ∈ connectedComponent (b : S) :=
      isPreconnected_connectedComponentIn.subset_connectedComponent
        (mem_connectedComponentIn ((hbd b).1 hbC)) (hb b ((hbd b).1 hbC))
    have h2 := φ.toHomeomorph.image_connectedComponentIn (mem_univ (b : S))
    rw [connectedComponentIn_univ, image_univ, φ.toHomeomorph.range_coe,
      connectedComponentIn_univ] at h2
    show φ '' connectedComponent x = connectedComponent x
    rw [connectedComponent_eq b.2]
    exact h2.trans (connectedComponent_eq h1).symm
  obtain ⟨k, hk⟩ := Manifold.exists_diffeomorph_opens (I := 𝓡∂ 2) (J := 𝓡∂ 2) (n := ∞)
    (V := C) (U := C) (fun x _ => φ.isLocalDiffeomorph x) φ.injective.injOn himg
  have hko : (o.restrictOpens C).Preserves (o.restrictOpens C) k :=
    Manifold.Orientation.preserves_restrictOpens_of_comp hk
      (k.mdifferentiable (by simp)) (fun y _ => φ.mdifferentiable (by simp) y) fun y _ => hφ y
  have hkb : ∀ y ∈ (𝓡∂ 2).boundary C, k y ∈ connectedComponentIn ((𝓡∂ 2).boundary C) y := by
    intro y hy
    set A := connectedComponentIn ((𝓡∂ 2).boundary S) (y : S) with hA
    have hyA : (y : S) ∈ A := mem_connectedComponentIn ((hbd y).1 hy)
    have hAC : A ⊆ C := (isPreconnected_connectedComponentIn.subset_connectedComponent hyA).trans
      (connectedComponent_eq y.2).symm.subset
    have hA' : (Subtype.val : C → S) '' (Subtype.val ⁻¹' A) = A :=
      image_preimage_eq_of_subset fun z hz => ⟨⟨z, hAC hz⟩, rfl⟩
    have hA2 : IsPreconnected ((Subtype.val : C → S) ⁻¹' A) :=
      IsInducing.subtypeVal.isPreconnected_image.1 (hA'.symm ▸ isPreconnected_connectedComponentIn)
    refine hA2.subset_connectedComponentIn hyA
      (fun z hz => (hbd z).2 (connectedComponentIn_subset _ _ hz)) ?_
    show (k y : S) ∈ A
    rw [hk]
    exact hb y ((hbd y).1 hy)
  obtain ⟨h, hh, h0, h1, hhK, hpath⟩ : HasMotion ∅ k := by
    rcases hx with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact hasMotion_of_disc (S := C) e hko fun x hx => hx.elim
    · exact hasMotion_of_annulus (S := C) (e.trans annulusHomeo.symm) hko hkb
  obtain ⟨F, hF0, hF1, -⟩ := mem_isotopyGroup_of_motion (o.restrictOpens C)
    (fun y => ⟨b, by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial, hbC⟩)
    (K := ∅) (X := ∅) ⟨fun x hx => hx.elim, fun U _ _ => ⟨Move.refl _ _ _, fun _ => rfl,
      fun _ _ _ hx => hx.elim, fun _ hx => hx.elim⟩⟩ (empty_subset _) (φ := k)
    (fun x hx => hx.elim) hh h0 h1 hhK hpath
  obtain ⟨G, hG, hGoff, -⟩ := Move.exists_implant Subtype.val_injective
    (Manifold.isLocalDiffeomorph_subtype_val C) F
  have hrange : range (Subtype.val : C → S) = connectedComponent x := Subtype.range_coe
  refine ⟨G, fun y => ?_, fun y hy => ?_, fun t y hy => hGoff t y (hrange ▸ hy)⟩
  · by_cases hy : y ∈ connectedComponent x
    · exact (hG 0 ⟨y, hy⟩).trans (congrArg Subtype.val (hF0 _))
    · exact hGoff 0 y (hrange ▸ hy)
  · exact (hG 1 ⟨y, hy⟩).trans ((congrArg Subtype.val (hF1 _)).trans (hk _))

/-- **Discs and annuli.** An orientation-preserving diffeomorphism of a surface which carries each
boundary circle to itself, and moves only components that are discs or annuli, is isotopic to the
identity relative to all other components. -/
theorem mem_isotopyGroup_of_isExceptional [Finite (ConnectedComponents S)] (hφ : o.Preserves o φ)
    (hb : ∀ x ∈ (𝓡∂ 2).boundary S, φ x ∈ connectedComponentIn ((𝓡∂ 2).boundary S) x)
    (h : ∀ x, ¬ IsExceptional x → φ x = x) {K : Set S} (hK : ∀ x ∈ K, ¬ IsExceptional x) :
    φ.toEquiv ∈ isotopyGroup (𝓡∂ 2) K := by
  let R : {i : ConnectedComponents S // IsExceptional (Quot.out i)} → Set S := fun i =>
    connectedComponent (Quot.out i.1)
  have hR : ∀ i x, x ∈ R i ↔ (x : ConnectedComponents S) = i := fun i x => by
    have h1 : ((Quot.out i.1 : S) : ConnectedComponents S) = i := Quot.out_eq i.1
    conv_rhs => rw [← h1, ConnectedComponents.coe_eq_coe']
  choose N hN0 hN1 hNoff using
    fun i : {i : ConnectedComponents S // IsExceptional (Quot.out i)} =>
      exists_move_of_isExceptional hφ hb i.2
  obtain ⟨F, hF, hFoff⟩ := exists_move_of_disjoint (R := R) (fun i j hij =>
    Set.disjoint_left.2 fun x hx hx' => hij (Subtype.ext (((hR i x).1 hx).symm.trans
      ((hR j x).1 hx')))) N hNoff
  have hoff : ∀ x, ¬ IsExceptional x → ∀ i, x ∉ R i := fun x hx i hi => hx (by
    unfold IsExceptional
    rw [← connectedComponent_eq hi]
    exact i.2)
  have hon : ∀ x, IsExceptional x → ∃ i, x ∈ R i := fun x hx => by
    have h1 : x ∈ connectedComponent (Quot.out (x : ConnectedComponents S)) :=
      ConnectedComponents.coe_eq_coe'.1 (Quot.out_eq (x : ConnectedComponents S)).symm
    refine ⟨⟨(x : ConnectedComponents S), ?_⟩, h1⟩
    unfold IsExceptional
    rw [connectedComponent_eq h1]
    exact hx
  refine ⟨F, fun x => ?_, fun x => ?_, fun t x hx => hFoff t x (hoff x (hK x hx))⟩
  · by_cases hx : IsExceptional x
    · obtain ⟨i, hi⟩ := hon x hx
      exact (hF i 0 x hi).trans (hN0 i x)
    · exact hFoff 0 x (hoff x hx)
  · by_cases hx : IsExceptional x
    · obtain ⟨i, hi⟩ := hon x hx
      exact (hF i 1 x hi).trans (hN1 i x hi)
    · exact (hFoff 1 x (hoff x hx)).trans (h x hx).symm

end StatementNotions.OpenModuli
