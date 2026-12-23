/-
Pulling back germs.
-/
import Mathlib.Topology.Germ
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.LocalAtTarget

/-!
# Pulling back germs

A family `D` of germs, one at every point of a space, is pulled back along continuous maps, and
pushed forward along local homeomorphisms.

## Main definitions

* `IsGermPullback f D D' q`: the germ of `D'` at `q` is the pullback of that of `D` at `f q`.

## Main results

* `IsGermPullback.eq`: a local homeomorphism determines the germ that it pulls back.
* `exists_germ_push`: germs are pushed forward along local homeomorphisms.
* `Continuous.isLocalHomeomorphOn_preimage`: the injective parts of a map from a compact space.
-/

open Filter Function Set Topology

/-- Over an open subset of its image over which it is injective, a map from a compact space to a
Hausdorff space is a local homeomorphism. -/
theorem Continuous.isLocalHomeomorphOn_preimage {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace X] [T2Space Y] {f : X → Y} (hf : Continuous f) {V : Set Y}
    (hV : IsOpen V) (hr : V ⊆ range f) (hi : InjOn f (f ⁻¹' V)) :
    IsLocalHomeomorphOn f (f ⁻¹' V) := by
  have h : IsHomeomorph (V.restrictPreimage f) :=
    isHomeomorph_iff_continuous_isClosedMap_bijective.2 ⟨hf.restrictPreimage,
      hf.isClosedMap.restrictPreimage V, fun a b hab =>
        Subtype.ext (hi a.2 b.2 (congrArg Subtype.val hab)), fun ⟨_, hy⟩ => by
        obtain ⟨x, rfl⟩ := hr hy
        exact ⟨⟨x, hy⟩, rfl⟩⟩
  exact (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).2 fun q hq => ⟨f ⁻¹' V,
    (hV.preimage hf).mem_nhds hq, hV.isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding⟩

variable {L T T' T'' : Type*} [TopologicalSpace T] [TopologicalSpace T'] [TopologicalSpace T'']
  {D D₁ : ∀ p : T, Germ (𝓝 p) L} {D' D₁' : ∀ p : T', Germ (𝓝 p) L} {D'' : ∀ p : T'', Germ (𝓝 p) L}
  {f : T' → T} {g : T'' → T'} {q : T'} {r : T''}

/-- The germ of `D'` at the point `q` is the pullback along `f` of that of `D` at `f q`. -/
def IsGermPullback (f : T' → T) (D : ∀ p : T, Germ (𝓝 p) L) (D' : ∀ p : T', Germ (𝓝 p) L)
    (q : T') : Prop :=
  ∀ u : T → L, D (f q) = u → D' q = (u ∘ f : T' → L)

namespace IsGermPullback

theorem value (h : IsGermPullback f D D' q) : (D' q).value = (D (f q)).value := by
  obtain ⟨u, hu⟩ := Quotient.exists_rep (D (f q))
  rw [h u hu.symm, ← hu]
  rfl

theorem unique (h : IsGermPullback f D D' q) (h' : IsGermPullback f D D₁' q) : D' q = D₁' q := by
  obtain ⟨u, hu⟩ := Quotient.exists_rep (D (f q))
  exact (h u hu.symm).trans (h' u hu.symm).symm

theorem comp (h : IsGermPullback f D D' (g r)) (h' : IsGermPullback g D' D'' r) :
    IsGermPullback (f ∘ g) D D'' r :=
  fun u hu => h' _ (h u hu)

theorem of_comp (hg : ContinuousAt g r) (h : IsGermPullback f D D' (g r))
    (h' : IsGermPullback (f ∘ g) D D'' r) : IsGermPullback g D' D'' r := fun v hv => by
  obtain ⟨u, hu⟩ := Quotient.exists_rep (D (f (g r)))
  rw [h' u hu.symm]
  exact Germ.coe_eq.2 (hg.eventually (Germ.coe_eq.1 ((h u hu.symm).symm.trans hv)))

theorem of_comp_right (hg : map g (𝓝 r) = 𝓝 (g r)) (h : IsGermPullback g D' D'' r)
    (h' : IsGermPullback (f ∘ g) D D'' r) : IsGermPullback f D D' (g r) := fun u hu => by
  obtain ⟨v, hv⟩ := Quotient.exists_rep (D' (g r))
  have h1 := Germ.coe_eq.1 ((h v hv.symm).symm.trans (h' u hu))
  rw [← hv]
  refine Germ.coe_eq.2 ?_
  rw [EventuallyEq, ← hg]
  exact h1

/-- A map that is open at a point determines the germ that it pulls back. -/
theorem eq (hf : map f (𝓝 q) = 𝓝 (f q)) (h : IsGermPullback f D D' q)
    (h' : IsGermPullback f D₁ D' q) : D (f q) = D₁ (f q) := by
  obtain ⟨v, hv⟩ := Quotient.exists_rep (D₁ (f q))
  exact (of_comp_right (f := id) hf h h' v hv.symm).trans hv

/-- The inverse of a local homeomorphism pulls back in the other direction. -/
theorem symm {φ : OpenPartialHomeomorph T' T} {p : T} (hp : p ∈ φ.target)
    (h : IsGermPullback φ D D' (φ.symm p)) : IsGermPullback φ.symm D' D p := fun v hv => by
  obtain ⟨u, hu⟩ := Quotient.exists_rep (D p)
  have h1 := h u (by rw [φ.right_inv hp]; exact hu.symm)
  rw [← hu]
  refine Germ.coe_eq.2 ?_
  filter_upwards [(φ.symm.continuousAt hp).eventually (Germ.coe_eq.1 (h1.symm.trans hv)),
    φ.open_target.mem_nhds hp] with p' h3 hp'
  rwa [comp_apply, φ.right_inv hp'] at h3

end IsGermPullback

/-- Germs are pushed forward along local homeomorphisms. -/
theorem exists_germ_push {s : Set T'} (hf : IsLocalHomeomorphOn f s) (hq : q ∈ s)
    (γ : Germ (𝓝 q) L) :
    ∃ δ : Germ (𝓝 (f q)) L, ∀ u : T → L, δ = u → γ = (u ∘ f : T' → L) := by
  obtain ⟨φ, hφ, rfl⟩ := hf q hq
  obtain ⟨v, rfl⟩ := Quotient.exists_rep γ
  refine ⟨(v ∘ φ.symm : T → L), fun u hu => Germ.coe_eq.2 ?_⟩
  filter_upwards [(φ.continuousAt hφ).eventually (Germ.coe_eq.1 hu), φ.open_source.mem_nhds hφ]
    with q' h1 hq'
  rwa [comp_apply, φ.left_inv hq'] at h1
