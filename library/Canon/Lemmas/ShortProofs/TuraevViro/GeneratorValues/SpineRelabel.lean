/-
The decompositions left on equal spines are isomorphic.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChain
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureSquares
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SpineTransport

/-!
# Decompositions left on equal spines

A decomposition whose darts lie over those of a spine, turning to the next of these, is made by a
chain of vertex erasures and an edge erasure off the spine.  Two such decompositions over spines
that a spine map carries onto each other are isomorphic along it.

## Main results

* `VertexChain.exists_first_return`: turning after a chain and an edge erasure.
* `IsSpineMap.exists_cellRelabel`: the isomorphism.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory StringNet
open TuraevViro.Excision (CellRelabel)

variable {D V E F D' V' E' F' D₁ V₁ E₁ F₁ : Type t} [Finite D] [Finite D'] [Finite D₁]
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁}

section Chain

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] {o : Orientation M} {o' : Orientation M'}
  {base : F → D} {base' : F' → D'} {Z : F → Option (Center C)} {Z' : F' → Option (Center C)}
  {κ : D' → D} {L : List D} {ι : D₁ → D'} {d : D'}
  {T : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C M' o' base' Z'}

/-- **Turning after a chain and the erasure of an edge off a spine.** -/
theorem VertexChain.exists_first_return (P : VertexChain k M o base Z M' o' base' Z' κ L T)
    (he : M'.IsEdgeErasure M₁ ι d) {Γ : Set E}
    (hd : M.edge (κ d) ∉ Γ) (hd' : M.edge (κ (M'.flip d)) ∉ Γ) (x : D₁) :
    ∃ n, κ (ι (M₁.rot x)) = M.rot^[n + 1] (κ (ι x)) ∧
      ∀ m < n, M.edge (M.rot^[m + 1] (κ (ι x))) ∉ Γ := by
  have hrot : ∀ n (y : D'), κ (M'.rot^[n] y) = M.rot^[n] (κ y) := fun n y => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', VertexChain.rot_apply k P,
        ih]
  obtain ⟨n, hn, hm⟩ := he.rot_apply x
  refine ⟨n, (congrArg κ hn).trans (hrot _ _), fun m hlt => ?_⟩
  rw [← hrot]
  rcases hm m hlt with e | e
  · rw [e]
    exact hd
  · rw [Set.mem_singleton_iff.1 e]
    exact hd'

end Chain

variable {A : Set F} {A' : Set F'} {Γ : Set E} {Γ' : Set E'} {g : D → D'}

/-- **The isomorphism over a spine map.** -/
theorem IsSpineMap.exists_cellRelabel {D₂ V₂ E₂ F₂ : Type t} [Finite D₂]
    {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂} (hg : IsSpineMap M A Γ M' A' Γ' g)
    {u : D₁ → D} (hu : Function.Injective u) (hmem : ∀ x, x ∈ Set.range u ↔ M.edge x ∈ Γ)
    (hflip : ∀ x, u (M₁.flip x) = M.flip (u x))
    (hrot : ∀ x, ∃ n, u (M₁.rot x) = M.rot^[n + 1] (u x) ∧
      ∀ m < n, M.edge (M.rot^[m + 1] (u x)) ∉ Γ)
    {u' : D₂ → D'} (hu' : Function.Injective u')
    (hmem' : ∀ x, x ∈ Set.range u' ↔ M'.edge x ∈ Γ')
    (hflip' : ∀ x, u' (M₂.flip x) = M'.flip (u' x))
    (hrot' : ∀ x, ∃ n, u' (M₂.rot x) = M'.rot^[n + 1] (u' x) ∧
      ∀ m < n, M'.edge (M'.rot^[m + 1] (u' x)) ∉ Γ') :
    ∃ R : CellRelabel M₁ M₂, ∀ x, u' (R.dart x) = g (u x) := by
  have hin : ∀ x, M.edge (u x) ∈ Γ := fun x => (hmem _).1 ⟨x, rfl⟩
  choose e he using fun x => (hmem' (g (u x))).2 (hg.edge_mem _ (hin x))
  have hbij : Function.Bijective e := by
    refine ⟨fun x y h => hu (hg.injOn _ _ (hin x) (hin y) (by rw [← he, ← he, h])), fun y => ?_⟩
    obtain ⟨z, hz, hgz⟩ := hg.surj _ ((hmem' _).1 ⟨y, rfl⟩)
    obtain ⟨x, rfl⟩ := (hmem z).2 hz
    exact ⟨x, hu' ((he x).trans hgz)⟩
  refine ⟨CellRelabel.ofDart (Equiv.ofBijective e hbij) (fun x => hu' ?_) fun x => hu' ?_, he⟩
  · show u' (e (M₁.rot x)) = u' (M₂.rot (e x))
    obtain ⟨n, hn, hm⟩ := hrot x
    obtain ⟨n₁, h₁, hm₁⟩ := hg.turn (u x) n (hin x) (hn ▸ hin _) hm
    obtain ⟨n₂, h₂, hm₂⟩ := hrot' (e x)
    rw [← hn] at h₁
    rw [he x] at h₂ hm₂
    rw [he]
    rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
    · exact absurd (h₁ ▸ hg.edge_mem _ (hin _)) (hm₂ n₁ hlt)
    · exact h₁.symm.trans h₂.symm
    · exact absurd (h₂ ▸ (hmem' _).1 ⟨_, rfl⟩) (hm₁ n₂ hgt)
  · show u' (e (M₁.flip x)) = u' (M₂.flip (e x))
    rw [he, hflip, hflip', he, hg.flip_eq _ (hin x)]

end ShortProofs.TuraevViroExtended
