import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.Clopen

/-!
# Sets made of discs

A set is made of discs with rims on a given set when each of its components is a disc that meets
that set exactly in its rim. Such sets may be united disjointly, and their relatively clopen parts
are made of discs again.

## Main definitions

* `Canon.Chartwise.AreDiscs`
* `Canon.Chartwise.IsClopenPart`

## Main results

* `Canon.Chartwise.AreDiscs.union`, `Canon.Chartwise.AreDiscs.of_isClopenPart`
* `Canon.Chartwise.areDiscs_image`, `Canon.Chartwise.AreDiscs.image`
-/

open Set Metric Filter Topology

namespace Canon.Chartwise

variable {X : Type*} [TopologicalSpace X] {Γ A B C : Set X}

/-- Every component of the set is a disc meeting `Γ` exactly in its rim. -/
def AreDiscs (Γ A : Set X) : Prop :=
  ∀ x ∈ A, ∃ e : closedBall (0 : ℂ) 1 ≃ₜ connectedComponentIn A x, ∀ z, (e z).1 ∈ Γ ↔ ‖z.1‖ = 1

/-- A closed set inside another one that near each of its points holds all of it. -/
structure IsClopenPart (A B : Set X) : Prop where
  subset : A ⊆ B
  isClosed : IsClosed A
  eventually_mem : ∀ x ∈ A, ∀ᶠ y in 𝓝 x, y ∈ B → y ∈ A

theorem IsClopenPart.refl (h : IsClosed A) : IsClopenPart A A :=
  ⟨subset_rfl, h, fun _ _ => .of_forall fun _ => id⟩

theorem IsClopenPart.trans (h₁ : IsClopenPart A B) (h₂ : IsClopenPart B C) : IsClopenPart A C :=
  ⟨h₁.subset.trans h₂.subset, h₁.isClosed, fun x hx =>
    (h₁.eventually_mem x hx).and (h₂.eventually_mem x (h₁.subset hx)) |>.mono
      fun _ h hy => h.1 (h.2 hy)⟩

/-- A clopen part holds the components of its points. -/
theorem IsClopenPart.connectedComponentIn_eq (h : IsClopenPart A B) {x : X} (hx : x ∈ A) :
    connectedComponentIn A x = connectedComponentIn B x := by
  refine (connectedComponentIn_mono x h.subset).antisymm
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (h.subset hx)) fun y hy => ?_)
  by_contra hyA
  set U := {z | ∀ᶠ w in 𝓝 z, w ∈ B → w ∈ A}
  obtain ⟨z, hz, hzU, hzA⟩ := isPreconnected_connectedComponentIn U Aᶜ
    isOpen_setOfPred_eventually_nhds h.isClosed.isOpen_compl
    (fun z _ => (em (z ∈ A)).imp (h.eventually_mem z) id)
    ⟨x, mem_connectedComponentIn (h.subset hx), h.eventually_mem x hx⟩ ⟨y, hy, hyA⟩
  exact hzA (hzU.self_of_nhds (connectedComponentIn_subset _ _ hz))

/-- A clopen part of a set of discs is one. -/
theorem AreDiscs.of_isClopenPart (hB : AreDiscs Γ B) (h : IsClopenPart A B) : AreDiscs Γ A :=
  fun x hx => by
    obtain ⟨e, he⟩ := hB x (h.subset hx)
    exact ⟨e.trans (Homeomorph.setCongr (h.connectedComponentIn_eq hx).symm), he⟩

/-- Two disjoint closed sets are clopen parts of their union. -/
theorem isClopenPart_union_left (hA : IsClosed A) (hB : IsClosed B) (hd : Disjoint A B) :
    IsClopenPart A (A ∪ B) :=
  ⟨subset_union_left, hA, fun _ hx => (hB.isOpen_compl.eventually_mem
    (disjoint_left.1 hd hx)).mono fun _ hy h => h.resolve_right hy⟩

/-- Disjoint closed sets of discs make a set of discs. -/
theorem AreDiscs.union (hA : AreDiscs Γ A) (hB : AreDiscs Γ B) (hAc : IsClosed A)
    (hBc : IsClosed B) (hd : Disjoint A B) : AreDiscs Γ (A ∪ B) := by
  rintro x (hx | hx)
  · obtain ⟨e, he⟩ := hA x hx
    exact ⟨e.trans (Homeomorph.setCongr
      ((isClopenPart_union_left hAc hBc hd).connectedComponentIn_eq hx)), he⟩
  · obtain ⟨e, he⟩ := hB x hx
    refine ⟨e.trans (Homeomorph.setCongr ?_), he⟩
    rw [union_comm]
    exact (isClopenPart_union_left hBc hAc hd.symm).connectedComponentIn_eq hx

/-- The image of an injective continuous map of the closed disc is a disc. -/
theorem areDiscs_image [T2Space X] {d : ℂ → X} (hd : ContinuousOn d (closedBall 0 1))
    (hi : InjOn d (closedBall 0 1)) (hΓ : ∀ z ∈ closedBall (0 : ℂ) 1, d z ∈ Γ ↔ ‖z‖ = 1) :
    AreDiscs Γ (d '' closedBall 0 1) := fun x hx => by
  have he : IsEmbedding fun z : closedBall (0 : ℂ) 1 => d z :=
    ((hd.comp_continuous continuous_subtype_val fun z => z.2).isClosedEmbedding
      fun a b h => Subtype.ext (hi a.2 b.2 h)).isEmbedding
  have hC : connectedComponentIn (d '' closedBall 0 1) x = d '' closedBall 0 1 :=
    ((convex_closedBall (0 : ℂ) 1).isPreconnected.image d hd).connectedComponentIn hx
  refine ⟨he.toHomeomorph.trans (Homeomorph.setCongr (by rw [hC, image_eq_range])), fun z => ?_⟩
  exact hΓ z z.2

/-- An embedding carries sets of discs to sets of discs. -/
theorem AreDiscs.image {Y : Type*} [TopologicalSpace Y] {f : X → Y} (hA : AreDiscs Γ A)
    (hf : IsEmbedding f) : AreDiscs (f '' Γ) (f '' A) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨e, he⟩ := hA x hx
  have hC : f '' connectedComponentIn A x = connectedComponentIn (f '' A) (f x) := by
    refine ((isPreconnected_connectedComponentIn.image f hf.continuous.continuousOn)
      |>.subset_connectedComponentIn (mem_image_of_mem f (mem_connectedComponentIn hx))
        (image_mono (connectedComponentIn_subset A x))).antisymm fun y hy => ?_
    have hsub : connectedComponentIn (f '' A) (f x) ⊆ f '' A := connectedComponentIn_subset _ _
    set S := A ∩ f ⁻¹' connectedComponentIn (f '' A) (f x)
    have hS : f '' S = connectedComponentIn (f '' A) (f x) := by
      rw [image_inter_preimage, inter_eq_right.2 hsub]
    have hSc : IsPreconnected S :=
      hf.isInducing.isPreconnected_image.1 (hS.symm ▸ isPreconnected_connectedComponentIn)
    exact image_mono (hSc.subset_connectedComponentIn (x := x)
      ⟨hx, mem_connectedComponentIn (mem_image_of_mem f hx)⟩ inter_subset_left) (hS.symm.subset hy)
  refine ⟨e.trans ((hf.homeomorphImage _).trans (Homeomorph.setCongr hC)), fun z => ?_⟩
  exact hf.injective.mem_set_image.trans (he z)

end Canon.Chartwise
