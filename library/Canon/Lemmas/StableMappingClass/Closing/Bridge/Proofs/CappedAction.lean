/-
The mapping class group of a closed surface as the group of the closing system.
-/
import Canon.Lemmas.StableMappingClass.Bridge.BoundaryAction
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.BasedCapping
import Canon.Lemmas.StableMappingClass.Closing.Bridge.Proofs.CappingSurjective
import Canon.Lemmas.StableMappingClass.Closing.Bridge.Proofs.ClosedAction
import Canon.Lemmas.StableMappingClass.Gluing.GluedCircle
import Canon.Lemmas.Surface.DiscFilling
import Canon.Lemmas.Surface.StandardGroup

/-!
# Capping and the closed group

Let `S₀` be `S` with a disc glued on its one boundary circle and `φ` the induced homomorphism of
mapping class groups.  A marking of the fundamental group of `S` in which the circle is the
surface relator gives one of `S₀`, in which `φ` is the passage from automorphisms of the free
group to automorphisms of the surface group up to conjugation.  As `φ` is onto and the action of
`Mod S₀` is faithful, `Mod S₀` is the closed group of the closing system.

## Main results

* `StableMappingClass.exists_closedMarking`: the marking of the closed surface.
* `StableMappingClass.closedAction_apply_eq`: the square.
* `StableMappingClass.exists_mulEquiv_closedGroup`: the closed group.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff
open FundamentalGroup

noncomputable section

namespace StableMappingClass

/-- A homomorphism killing the loop once round an injective closed curve kills that round any
closed curve inside it. -/
theorem apply_circleLoop_eq_one_of_range_subset {X : Type*} [TopologicalSpace X] [T2Space X]
    {H : Type*} [Group H] {c c' : C(Circle, X)} {x : X} (hc : Injective c) (hx : c 1 = x)
    (h1 : c' 1 = x) (hr : range c' ⊆ range c) (f : FundamentalGroup X x →* H)
    (hf : f (fromPath (Path.Homotopic.Quotient.mk ((circleLoop c).cast hx.symm hx.symm))) = 1) :
    f (fromPath (Path.Homotopic.Quotient.mk ((circleLoop c').cast h1.symm h1.symm))) = 1 := by
  subst hx
  let e := (c.continuous.isClosedEmbedding hc).isEmbedding.toHomeomorph
  let σ : C(Circle, Circle) :=
    ⟨fun z => e.symm ⟨c' z, hr (mem_range_self z)⟩,
      e.symm.continuous.comp (c'.continuous.subtype_mk _)⟩
  have hσ : ∀ z, c (σ z) = c' z := fun z =>
    congrArg Subtype.val (e.apply_symm_apply ⟨c' z, hr (mem_range_self z)⟩)
  have hσ1 : σ 1 = 1 := hc ((hσ 1).trans h1)
  have h := apply_map_circle_eq_one c f hf ((circleLoop σ).cast hσ1.symm hσ1.symm)
  rwa [show (circleLoop c').cast h1.symm h1.symm =
    ((circleLoop σ).cast hσ1.symm hσ1.symm).map c.continuous from
      Path.ext (funext fun t => (hσ _).symm)]

/-- The quotient of a free fundamental group by a circle along which a disc is glued. -/
theorem exists_mulEquiv_presentedGroup_of_disc {Y S : Type} [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace S] [PathConnectedSpace S] {α : Type}
    {D : EuclideanSpace ℝ (Fin 2) → Y} (hD : IsOpenEmbedding D)
    (ι : C(S, Y)) (hι : IsEmbedding ι) (hrange : range ι = (D '' ball 0 1)ᶜ)
    (c : C(Circle, S)) (hc : ∀ z, ι (c z) = D (Surface.circlePlane z)) {x : S} (hx : c 1 = x)
    (ψ : FundamentalGroup S x ≃* FreeGroup α) {r : FreeGroup α} {γ : FundamentalGroup S x}
    (hr : ψ γ = r)
    (hγ : ∀ (H : Type) [Group H] (f : FundamentalGroup S x →* H), f γ = 1 ↔
      f (fromPath (Path.Homotopic.Quotient.mk ((circleLoop c).cast hx.symm hx.symm))) = 1) :
    ∃ μ : FundamentalGroup Y (ι x) ≃* PresentedGroup {r},
      ∀ a, μ (map ι x a) = PresentedGroup.mk {r} (ψ a) := by
  subst hx hr
  obtain ⟨hdie, huniv⟩ := Surface.existsUnique_monoidHom_of_compl_disc D hD ι hι hrange c hc
    (circleLoop c) fun _ => rfl
  refine Surface.exists_mulEquiv_presentedGroup_of_existsUnique ψ (map ι (c 1)) γ
    ((hγ _ _).2 hdie) (fun f hf => (huniv f ((hγ _ f).1 hf)).exists) fun Ψ₁ Ψ₂ h => ?_
  refine (huniv (Ψ₁.comp (map ι (c 1))) ?_).unique rfl h.symm
  rw [MonoidHom.comp_apply]
  exact (congrArg Ψ₁ hdie).trans (map_one _)

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S₀] [IsManifold (𝓡 2) ∞ S₀]
  {o : Manifold.Orientation (𝓡∂ 2) S} {o₀ : Manifold.Orientation (𝓡 2) S₀} {e : S → S₀} {g : ℕ}

/-- **The marking of the closed surface**: a marking in which the boundary circle is the surface
relator descends to the surface group. -/
theorem exists_closedMarking (hS : Surface.IsOfType S g 1 0) (hge : IsGluingOn o o₀ e 0 1)
    {c : C(Circle, S)} (hci : Injective c) (hcr : range c = (𝓡∂ 2).boundary S)
    (μ : FundamentalGroup S (c 1) ≃* FreeGroup (Fin g ⊕ Fin g))
    (hμ : μ (fromPath (Path.Homotopic.Quotient.mk (circleLoop c))) = Surface.surfaceRelator g) :
    ∃ μ₀ : FundamentalGroup S₀ (e (c 1)) ≃* Surface.surfaceGroup g,
      ∀ a, μ₀ (map ⟨e, hge.1.continuous⟩ (c 1) a) = PresentedGroup.mk _ (μ a) := by
  have hx : c 1 ∈ (𝓡∂ 2).boundary S := hcr ▸ mem_range_self 1
  obtain ⟨κ, -, hκ1⟩ := exists_basedCapping o hS hx
  obtain ⟨h, hh⟩ := exists_homeomorph_of_compl_disc hge.1 hge.isOfType κ
  obtain ⟨cκ, hcκi, hcκr, hcκ⟩ := exists_boundaryCircle κ
  have h1 : cκ 1 = c 1 := κ.injective_map ((hcκ 1).trans hκ1)
  have := hS.connectedSpace
  have : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) S
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hD : IsOpenEmbedding (h ∘ κ.disc 0) := h.isOpenEmbedding.comp
    (IsOpenEmbedding.of_continuous_injective_isOpenMap (κ.contMDiff_disc 0).continuous
      (κ.injective_disc 0) (Manifold.isOpenMap_of_bijective_mfderiv
        ((κ.contMDiff_disc 0).of_le (by simp)) (κ.bijective_mfderiv_disc 0)))
  have heq : e = h ∘ κ.map := funext fun x => (hh x).symm
  refine exists_mulEquiv_presentedGroup_of_disc hD ⟨e, hge.1.continuous⟩ hge.1.isEmbedding
    ?_ cκ (fun z => ?_) h1 μ hμ fun H _ f => ⟨fun hf => ?_, fun hf => ?_⟩
  · change range e = _
    rw [heq, range_comp, range_map_eq κ, image_compl_eq h.bijective, image_comp]
  · change e (cκ z) = h (κ.disc 0 _)
    rw [← hh, hcκ]
  · exact apply_circleLoop_eq_one_of_range_subset hci rfl h1 (by rw [hcr, hcκr]) f hf
  · exact apply_circleLoop_eq_one_of_range_subset hcκi h1 rfl (by rw [hcr, hcκr]) f hf

/-- **The square**: the class of a diffeomorphism acts on the closed surface group as its marked
action read modulo the relator. -/
theorem closedAction_apply_eq [PathConnectedSpace S₀] (hge : IsGluingOn o o₀ e 0 1) {x₁ : S}
    (hx : x₁ ∈ (𝓡∂ 2).boundary S) (μ : FundamentalGroup S x₁ ≃* FreeGroup (Fin g ⊕ Fin g))
    (μ₀ : FundamentalGroup S₀ (e x₁) ≃* Surface.surfaceGroup g)
    (hμ₀ : ∀ a, μ₀ (map ⟨e, hge.1.continuous⟩ x₁ a) = PresentedGroup.mk _ (μ a))
    {φ : Surface.Mod o (∅ : Set S) →* Surface.Mod o₀ (∅ : Set S₀)}
    (hφ : IsExtensionHom o o₀ e φ) (x : Surface.Mod o (∅ : Set S))
    (A : MulAut (Surface.surfaceGroup g))
    (hA : ∀ y, A (PresentedGroup.mk _ y) = PresentedGroup.mk _ (markedAction hx μ x y)) :
    closedAction μ₀ (φ x) = QuotientGroup.mk A := by
  obtain ⟨k, rfl⟩ := exists_mem_nearFixing_mk_eq x
  rw [hφ.apply_mk hge.2.1 hge.1.injective hge.preserves]
  set f' := extendHom hge.2.1 hge.1.injective (bijective_mfderiv_of_preserves hge.preserves)
    hge.preserves k with hf'
  have hkx : (k : S ≃ₜ S) x₁ = x₁ := (nearFixing_le k.2).1.2 x₁ hx
  have hfix : (f' : S₀ ≃ₜ S₀) (e x₁) = e x₁ :=
    (extendMap_apply hge.1.injective (k : S ≃ₜ S) x₁).trans (congrArg e hkx)
  refine closedAction_mk_eq_of_fixed μ₀ f' hfix A fun b => ?_
  obtain ⟨a, rfl⟩ : ∃ a, map ⟨e, hge.1.continuous⟩ x₁ a = b := by
    obtain ⟨y, hy⟩ := PresentedGroup.mk_surjective _ (μ₀ b)
    exact ⟨μ.symm y, μ₀.injective ((hμ₀ _).trans (by rw [μ.apply_symm_apply, hy]))⟩
  rw [hμ₀, hA, markedAction_mk_apply hx μ ⟨k, nearFixing_le k.2⟩ a, ← hμ₀]
  refine congrArg μ₀ ?_
  let eC : C(S, S₀) := ⟨e, hge.1.continuous⟩
  have hc : eC.comp ((k : S ≃ₜ S) : C(S, S)) = ((f' : S₀ ≃ₜ S₀) : C(S₀, S₀)).comp eC :=
    ContinuousMap.ext fun y => (extendMap_apply hge.1.injective (k : S ≃ₜ S) y).symm
  have h1 := DFunLike.congr_fun (mapOfEq_comp ((k : S ≃ₜ S) : C(S, S)) eC hkx
    (rfl : eC x₁ = e x₁) (show eC ((k : S ≃ₜ S) x₁) = e x₁ from congrArg e hkx)) a
  have h2 := DFunLike.congr_fun (mapOfEq_comp eC ((f' : S₀ ≃ₜ S₀) : C(S₀, S₀))
    (rfl : eC x₁ = e x₁) hfix (show (f' : S₀ ≃ₜ S₀) (eC x₁) = e x₁ from hfix)) a
  simp only [MonoidHom.comp_apply, mapOfEq_rfl_apply, hc] at h1 h2
  exact h1.trans h2.symm

/-- The passage to the closed surface of a class of the disc group. -/
theorem discOut_mk_eq (s : Closing.framedAut g 0) {θ : MulAut (FreeGroup (Fin g ⊕ Fin g))}
    (hs : ∀ y, s.1.right (Closing.handleHom g 0 y) = Closing.handleHom g 0 (θ y)) :
    Closing.discOut g 0 (QuotientGroup.mk s) = QuotientGroup.mk (Closing.closeAut g 0 s) ∧
      ∀ y, Closing.closeAut g 0 s (PresentedGroup.mk _ y) = PresentedGroup.mk _ (θ y) := by
  have hcl : (Closing.closeHom g 0).comp (Closing.handleHom g 0) =
      PresentedGroup.mk {Surface.surfaceRelator g} := FreeGroup.ext_hom _ _ fun a => by
    simp [Closing.handleHom, PresentedGroup.of]
  refine ⟨rfl, fun y => ?_⟩
  rw [← hcl, MonoidHom.comp_apply, MonoidHom.comp_apply, Closing.closeAut_apply,
    Closing.closeEnd_closeHom, hs]

/-- **The mapping class group of the closed surface is the closed group**, compatibly with
capping. -/
theorem exists_mulEquiv_closedGroup (hS : Surface.IsOfType S g 1 0)
    (hS₀ : Surface.IsOfType S₀ g 0 0) (hg : 1 ≤ g) (hge : IsGluingOn o o₀ e 0 1)
    {c : C(Circle, S)} (hci : Injective c) (hcr : range c = (𝓡∂ 2).boundary S)
    (hx : c 1 ∈ (𝓡∂ 2).boundary S)
    (μ : FundamentalGroup S (c 1) ≃* FreeGroup (Fin g ⊕ Fin g))
    (hμ : μ (fromPath (Path.Homotopic.Quotient.mk (circleLoop c))) = Surface.surfaceRelator g)
    (E : Surface.Mod o (∅ : Set S) ≃* Closing.discGroup g 0)
    (hE : ∀ x, ∃ s : Closing.framedAut g 0, E x = QuotientGroup.mk s ∧
      ∀ y, s.1.right (Closing.handleHom g 0 y) = Closing.handleHom g 0 (markedAction hx μ x y))
    {φ : Surface.Mod o (∅ : Set S) →* Surface.Mod o₀ (∅ : Set S₀)}
    (hφ : IsExtensionHom o o₀ e φ) :
    ∃ E₀ : Surface.Mod o₀ (∅ : Set S₀) ≃* Closing.closedGroup g,
      ∀ x, (E₀ (φ x) : Closing.SurfaceOut g) = Closing.discOut g 0 (E x) := by
  have := hS₀.connectedSpace
  have : LocallyPathConnectedSpace S₀ :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S₀
  have : PathConnectedSpace S₀ := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨μ₀, hμ₀⟩ := exists_closedMarking hS hge hci hcr μ hμ
  have hsq : ∀ x, closedAction μ₀ (φ x) = Closing.discOut g 0 (E x) := fun x => by
    obtain ⟨s, hs, hsθ⟩ := hE x
    obtain ⟨h1, h2⟩ := discOut_mk_eq s hsθ
    rw [hs, h1]
    exact closedAction_apply_eq hge hx μ μ₀ hμ₀ hφ x _ h2
  obtain ⟨κ, hκ, -⟩ := exists_basedCapping o hS hx
  have hsurj := surjective_of_isExtensionHom_disc hS₀ hg hge _ κ hκ hφ
  have hrange : (closedAction (o₀ := o₀) μ₀).range = Closing.closedGroup g := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := hsurj y
      exact ⟨E x, (hsq x).symm⟩
    · rintro _ ⟨z, rfl⟩
      exact ⟨φ (E.symm z), by rw [hsq, E.apply_symm_apply]⟩
  exact ⟨(MonoidHom.ofInjective (injective_closedAction hS₀ hg μ₀)).trans
    (MulEquiv.subgroupCongr hrange), hsq⟩

end StableMappingClass
