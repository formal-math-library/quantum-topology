/-
Topological curves on a level of genus two and the groups of the level.
-/
import Canon.Lemmas.Manifold.OpensDiffeomorph
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.CurveGroups
import Canon.Lemmas.Skein.FiniteGeneration.ModelTransfer
import Canon.Lemmas.Surface.FiniteOrderSimple.CollarSmoothing
import Canon.Lemmas.Surface.SmoothClassification

/-!
# Two disjoint curves on a surface of genus two

An embedded circle of a closed oriented surface is, up to homotopy and orientation, the core of
a band that misses a given disjoint curve. So for every surface of genus two, with no smooth
structure given, such a circle that is not null homotopic has two subgroups that generate the
group, are commutative modulo the circle, and one of which holds the other curve up to
conjugation.

## Main results

* `Manifold3.SeifertIsotopy.exists_band_off_curve`
* `Manifold3.SeifertIsotopy.exists_subgroups_of_disjoint_curves`

This file contains lemmas and auxiliary definitions only.
-/

open Function Set Topology Surface FundamentalGroup
open Surface.FiniteOrderSimple (annulusMap)
open scoped Manifold ContDiff commutatorElement

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- A representative seen from another base point. -/
theorem representsLoop_transport {X : Type*} [TopologicalSpace X] {x y : X} (p : Path x y)
    {g : FundamentalGroup X y} {γ : C(Circle, X)} (h : RepresentsLoop g γ) :
    RepresentsLoop ((fundamentalGroupMulEquivOfPath p).symm g) γ := by
  obtain ⟨q, hq⟩ := h
  refine ⟨p.trans q, ?_⟩
  rw [fundamentalGroupMulEquivOfPath_trans, MulEquiv.apply_symm_apply, hq]

/-- **The band of a curve off another.** -/
theorem exists_band_off_curve {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    [BoundarylessManifold (𝓡∂ 2) M] (o : Manifold.Orientation (𝓡∂ 2) M) (b c : C(Circle, M))
    (hb : IsEmbedding b) (hd : Disjoint (range b) (range c)) (hess : ¬ b.Nullhomotopic) :
    ∃ (U : TopologicalSpace.Opens M)
      (Ψ : (Circle × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℝ), 𝓡∂ 2⟯ U), (∀ z p, c z ≠ annulusMap Ψ p) ∧
        (RepresentsLoop (circleClass b) (coreMap Ψ) ∨
          RepresentsLoop (circleClass b)⁻¹ (coreMap Ψ)) := by
  let W : TopologicalSpace.Opens M :=
    ⟨(range c)ᶜ, (isCompact_range c.continuous).isClosed.isOpen_compl⟩
  have : BoundarylessManifold (𝓡∂ 2) W := ⟨fun x =>
    (𝓡∂ 2).isInteriorPoint_iff_isInteriorPoint_val.2 BoundarylessManifold.isInteriorPoint⟩
  have hbW : ∀ z, b z ∈ W := fun z => disjoint_left.1 hd (mem_range_self z)
  let b' : C(Circle, W) := ⟨fun z => ⟨b z, hbW z⟩, by fun_prop⟩
  let i : C(W, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hrep : RepresentsLoop (circleClass b') b' := representsLoop_circleClass b'
  have hne : circleClass b' ≠ 1 := fun h =>
    hess ((hrep.map i).eq_one_iff_nullhomotopic.1
      ((congrArg (FundamentalGroup.map i _) h).trans (map_one (FundamentalGroup.map i _))))
  have hemb : IsEmbedding b' := IsEmbedding.of_comp b'.continuous continuous_subtype_val hb
  obtain ⟨U₀, Ψ₀, γ, hγ, hγg⟩ := FiniteOrderSimple.exists_smooth_annulus (o.restrictOpens W)
    (g := circleClass b') ⟨hne, circleLoop b', b', b', rfl, fun _ => rfl,
      ContinuousMap.Homotopic.refl _, hemb⟩
  let U : TopologicalSpace.Opens M :=
    ⟨Subtype.val '' (U₀ : Set W), W.isOpen.isOpenMap_subtype_val _ U₀.isOpen⟩
  obtain ⟨Φ, hΦ⟩ := Manifold.exists_diffeomorph_opens (I := 𝓡∂ 2) (J := 𝓡∂ 2) (n := ∞)
    (j := fun x : W => (x : M)) (V := U₀) (U := U)
    (fun x _ => Manifold.isLocalDiffeomorph_subtype_val W x) Subtype.val_injective.injOn rfl
  refine ⟨U, Ψ₀.trans Φ, fun z p e => ?_, ?_⟩
  · have h : ((Ψ₀.trans Φ) p : M) = ((Ψ₀ p : W) : M) := hΦ (Ψ₀ p)
    have hW : ((Ψ₀ p : W) : M) ∈ W := (Ψ₀ p : W).2
    exact hW ⟨z, e.trans h⟩
  · have hcore : coreMap (Ψ₀.trans Φ) = i.comp γ := by
      ext1 z
      show ((Ψ₀.trans Φ) (z, 0) : M) = ((γ z : W) : M)
      rw [hγ]
      exact hΦ (Ψ₀ (z, 0))
    rw [hcore]
    refine hγg.imp (fun h => h.map i) fun h => ?_
    have h' := h.map i
    rw [map_inv] at h'
    exact h'

/-- A surface of genus two has a smooth model. -/
theorem exists_smooth_genus_two {S : Type} [TopologicalSpace S] (hS : IsOfType S 2 0 0) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
      (_ : ConnectedSpace M) (_ : ChartedSpace (EuclideanHalfSpace 2) M)
      (_ : IsManifold (𝓡∂ 2) ∞ M) (_ : BoundarylessManifold (𝓡∂ 2) M)
      (_ : Manifold.Orientation (𝓡∂ 2) M), IsOfType M 2 0 0 ∧ Nonempty (S ≃ₜ M) := by
  obtain ⟨D, P, -, -, -, hP, ⟨e⟩⟩ := id hS
  rw [Finset.card_eq_zero.1 hP] at e
  have : CompactSpace (standard 2) := isCompact_iff_compactSpace.1 (isCompact_standard 2)
  let e₁ : S ≃ₜ standard 2 := e.trans ((Homeomorph.setCongr (by simp)).trans
    (Homeomorph.Set.univ _))
  obtain ⟨M, _, _, _, o', Φ, -⟩ := Manifold.exists_overHalfSpace (m := 2)
    finrank_euclideanSpace_fin (standardOrientation 2)
  have : T2Space M := Φ.toHomeomorph.t2Space
  have : CompactSpace M := Φ.toHomeomorph.compactSpace
  have hM : IsOfType M 2 0 0 := isOfType_of_homeomorph_standard Φ.toHomeomorph.symm
  exact ⟨M, _, inferInstance, inferInstance, hM.connectedSpace, inferInstance, inferInstance,
    ⟨fun y => ((Φ.symm.isLocalDiffeomorph y).isInteriorPoint_iff (by simp)).2
      BoundarylessManifold.isInteriorPoint⟩, o', hM, ⟨e₁.trans Φ.toHomeomorph⟩⟩

/-- **Two disjoint curves of a surface of genus two.** -/
theorem exists_subgroups_of_disjoint_curves {S : Type} [TopologicalSpace S]
    (hS : IsOfType S 2 0 0) (b c : C(Circle, S)) (hb : Injective b)
    (hd : Disjoint (range b) (range c)) (hess : ¬ b.Nullhomotopic) (x₀ : S) :
    ∃ β : FundamentalGroup S x₀, RepresentsLoop β b ∧
      ∃ A B : Subgroup (FundamentalGroup S x₀), A ⊔ B = ⊤ ∧
        ⁅A, A⁆ ≤ Subgroup.normalClosure {β} ∧ ⁅B, B⁆ ≤ Subgroup.normalClosure {β} ∧
        ∃ g, RepresentsLoop g c ∧ (g ∈ A ∨ g ∈ B) := by
  obtain ⟨M, _, _, _, _, _, _, _, o, hM, ⟨e⟩⟩ := exists_smooth_genus_two hS
  have : LocallyPathConnectedSpace S := hS.locallyPathConnectedSpace
  have : ConnectedSpace S := hS.connectedSpace
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : PathConnectedSpace M := e.surjective.pathConnectedSpace e.continuous
  let f : C(S, M) := e
  have hf : Bijective (FundamentalGroup.map f x₀) := map_homeomorph_bijective e x₀
  let E : FundamentalGroup S x₀ ≃* FundamentalGroup M (f x₀) := MulEquiv.ofBijective _ hf
  have hbe : IsEmbedding (f.comp b) :=
    ((f.comp b).continuous.isClosedEmbedding (e.injective.comp hb)).isEmbedding
  have hd' : Disjoint (range (f.comp b)) (range (f.comp c)) := by
    show Disjoint (range (e ∘ b)) (range (e ∘ c))
    rw [range_comp, range_comp]
    exact disjoint_image_of_injective e.injective hd
  have hne : ¬ (f.comp b).Nullhomotopic := fun h => hess (by
    have h' := h.comp_right (e.symm : C(M, S))
    rwa [show (e.symm : C(M, S)).comp (f.comp b) = b from
      ContinuousMap.ext fun z => e.symm_apply_apply (b z)] at h')
  obtain ⟨U, Ψ, hoff, hcore⟩ := exists_band_off_curve o (f.comp b) (f.comp c) hbe hd' hne
  have hcore1 : circleClass (coreMap Ψ) ≠ 1 := fun h => by
    have h1 : (coreMap Ψ).Nullhomotopic :=
      (representsLoop_circleClass _).eq_one_iff_nullhomotopic.1 h
    refine hne ((representsLoop_circleClass _).eq_one_iff_nullhomotopic.1 ?_)
    rcases hcore with h' | h'
    · exact h'.eq_one_iff_nullhomotopic.2 h1
    · exact inv_eq_one.1 (h'.eq_one_iff_nullhomotopic.2 h1)
  obtain ⟨A, B, htop, hA, hB, hc⟩ := exists_curve_subgroups Ψ o hM hcore1
  obtain ⟨g₁, hg₁, hg₁AB⟩ := hc (f.comp c) fun z p _ => hoff z p
  obtain ⟨q⟩ := PathConnectedSpace.joined (f x₀) (coreMap Ψ 1)
  set T := fundamentalGroupMulEquivOfPath q
  let G : FundamentalGroup M (coreMap Ψ 1) ≃* FundamentalGroup S x₀ := T.symm.trans E.symm
  have hG : ∀ (y : FundamentalGroup M (coreMap Ψ 1)) (γ : C(Circle, S)),
      RepresentsLoop y (f.comp γ) → RepresentsLoop (G y) γ := by
    intro y γ hy
    obtain ⟨p⟩ := PathConnectedSpace.joined x₀ (γ 1)
    have h0 : RepresentsLoop ((fundamentalGroupMulEquivOfPath p).symm (circleClass γ)) γ :=
      representsLoop_transport p (representsLoop_circleClass γ)
    obtain ⟨w, hw⟩ := isConj_iff.1 ((h0.map f).isConj (representsLoop_transport q hy))
    refine (h0.iff_isConj).2 (isConj_iff.2 ⟨E.symm w, ?_⟩)
    apply E.injective
    show E _ = E (E.symm (T.symm y))
    rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    exact hw
  obtain ⟨β₁, hβ₁, hmem⟩ : ∃ β₁, RepresentsLoop β₁ (f.comp b) ∧
      Subgroup.normalClosure {circleClass (coreMap Ψ)} ≤ Subgroup.normalClosure {β₁} := by
    obtain ⟨p⟩ := PathConnectedSpace.joined (coreMap Ψ 1) (f.comp b 1)
    have hb₁ := representsLoop_transport p (representsLoop_circleClass (f.comp b))
    refine ⟨_, hb₁, Subgroup.normalClosure_le_normal (singleton_subset_iff.2 ?_)⟩
    set β₁ := (fundamentalGroupMulEquivOfPath p).symm (circleClass (f.comp b))
    have hn := Subgroup.normalClosure_normal (s := {β₁})
    have hin : β₁ ∈ Subgroup.normalClosure {β₁} := Subgroup.subset_normalClosure rfl
    rcases hcore with h | h
    · obtain ⟨w, hw⟩ := isConj_iff.1
        ((representsLoop_transport p h).isConj (representsLoop_circleClass (coreMap Ψ)))
      rw [SetLike.mem_coe, ← hw]
      exact hn.conj_mem _ hin w
    · obtain ⟨w, hw⟩ := isConj_iff.1
        ((representsLoop_transport p h).isConj (representsLoop_circleClass (coreMap Ψ)))
      rw [SetLike.mem_coe, ← hw, map_inv]
      exact hn.conj_mem _ (inv_mem hin) w
  have key : ∀ C : Subgroup (FundamentalGroup M (coreMap Ψ 1)),
      ⁅C, C⁆ ≤ Subgroup.normalClosure {circleClass (coreMap Ψ)} →
      ⁅C.map G.toMonoidHom, C.map G.toMonoidHom⁆ ≤ Subgroup.normalClosure {G β₁} := by
    intro C hC
    rw [← Subgroup.map_commutator]
    refine (Subgroup.map_mono (hC.trans hmem)).trans ?_
    rw [Subgroup.map_normalClosure _ _ G.surjective, image_singleton]
    rfl
  refine ⟨G β₁, hG _ _ hβ₁, A.map G.toMonoidHom, B.map G.toMonoidHom, ?_, key A hA, key B hB,
    G g₁, hG _ _ hg₁, hg₁AB.imp (Subgroup.mem_map_of_mem _) (Subgroup.mem_map_of_mem _)⟩
  rw [← Subgroup.map_sup, htop, Subgroup.map_top_of_surjective _ G.surjective]

end Manifold3.SeifertIsotopy
