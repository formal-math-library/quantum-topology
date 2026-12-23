/-
Two embeddings that agree on a part are exchanged near it by a homeomorphism.
-/
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Exchange of embeddings

Let `c` and `c'` be two embeddings of a compact space `K` in a compact space `X`, both open off the
frontier of `K`.  If they agree on a part of `K` from which a map of `K` into itself makes room, a
homeomorphism of `X` carries the one to the other near this part.  This is the uniqueness of
collars, by Connelly's trick: pushing `X` along `c` and along `c'` makes the same room.

## Main results

* `EmbeddingExchange.exists_homeomorph`: the homeomorphism, and the sets that it preserves.
-/

open Set Function Topology

namespace EmbeddingExchange

variable {K X Y : Type*} [TopologicalSpace K] [CompactSpace K] [TopologicalSpace X] [T2Space X]
  [TopologicalSpace Y]

/-- A map given on the image of an embedded compact space is continuous there. -/
theorem continuousOn_extend {g : K → X} (hg : Continuous g) (hi : Injective g) {f : K → Y}
    (hf : Continuous f) (e : X → Y) : ContinuousOn (extend g f e) (range g) := by
  let H := (hg.isClosedEmbedding hi).isEmbedding.toHomeomorph
  rw [continuousOn_iff_continuous_domRestrict]
  refine (hf.comp H.symm.continuous).congr fun x => ?_
  obtain ⟨p, rfl⟩ := H.surjective x
  show f (H.symm (H p)) = extend g f e (g p)
  rw [H.symm_apply_apply, hi.extend_apply]

/-- A map of an embedded compact space that fixes its frontier is extended by the identity. -/
theorem continuous_extend_comp {c : K → X} (hc : Continuous c) (hi : Injective c) {k : K → K}
    (hk : Continuous k) {W : Set K} (hW : IsOpen (c '' Wᶜ)) (hkW : ∀ p ∈ W, k p = p) :
    Continuous (extend c (c ∘ k) id) := by
  have hid : EqOn (extend c (c ∘ k) id) id (c '' Wᶜ)ᶜ := fun x hx => by
    by_cases h : ∃ p, c p = x
    · obtain ⟨p, rfl⟩ := h
      have hp : p ∈ W := not_not.1 fun hp => hx ⟨p, hp, rfl⟩
      rw [hi.extend_apply, comp_apply, hkW p hp, id]
    · exact extend_apply' _ _ _ h
  rw [← continuousOn_univ, ← union_compl_self (c '' Wᶜ)]
  refine ((continuousOn_extend hc hi (hc.comp hk) id).union_of_isClosed
    (continuousOn_id.congr hid) (isCompact_range hc).isClosed hW.isClosed_compl).mono ?_
  exact union_subset_union_left _ (image_subset_range _ _)

omit [TopologicalSpace K] [CompactSpace K] [TopologicalSpace X] [T2Space X] in
/-- The extension by the identity is injective. -/
theorem injective_extend_comp {c : K → X} (hi : Injective c) {k : K → K} (hk : Injective k) :
    Injective (extend c (c ∘ k) id) := by
  intro x y hxy
  by_cases hx : ∃ p, c p = x <;> by_cases hy : ∃ p, c p = y
  · obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    rw [hi.extend_apply, hi.extend_apply] at hxy
    rw [hk (hi hxy)]
  · obtain ⟨p, rfl⟩ := hx
    rw [hi.extend_apply, extend_apply' _ _ _ hy] at hxy
    exact absurd ⟨_, hxy⟩ hy
  · obtain ⟨q, rfl⟩ := hy
    rw [hi.extend_apply, extend_apply' _ _ _ hx] at hxy
    exact absurd ⟨_, hxy.symm⟩ hx
  · rwa [extend_apply' _ _ _ hx, extend_apply' _ _ _ hy] at hxy

variable [CompactSpace X]

/-- One half of the exchange of two embeddings. -/
theorem exists_exchange {c c' : K → X} (hc : Continuous c) (hi : Injective c) (hc' : Continuous c')
    (hi' : Injective c') {k : K → K} (hk : Continuous k) (hki : Injective k) {W C : Set K}
    (hW : IsOpen (c '' Wᶜ)) (hW' : IsOpen (c' '' Wᶜ)) (hkW : ∀ p ∈ W, k p = p) (hC : IsClosed C)
    (hCk : ∀ p ∉ C, p ∈ range k) (hcc : ∀ p, k p ∈ C → c p = c' p) :
    ∃ F : X → X, Continuous F ∧ (∀ p ∈ C, F (c p) = c' p) ∧
      ∀ x, F (extend c (c ∘ k) id x) = extend c' (c' ∘ k) id x := by
  classical
  set P := extend c (c ∘ k) id with hP
  set P' := extend c' (c' ∘ k) id with hP'
  have hPc : Continuous P := continuous_extend_comp hc hi hk hW hkW
  have hPi : Injective P := injective_extend_comp hi hki
  have hPc' : Continuous P' := continuous_extend_comp hc' hi' hk hW' hkW
  let F : X → X := (c '' C).piecewise (extend c c' id) (extend P P' id)
  have hF1 : ∀ p ∈ C, F (c p) = c' p := fun p hp => by
    simp only [F, piecewise_eq_of_mem _ _ _ (mem_image_of_mem c hp), hi.extend_apply]
  have hF2 : ∀ x, F (P x) = P' x := fun x => by
    by_cases h : P x ∈ c '' C
    · obtain ⟨p, hp, hpx⟩ := h
      rw [← hpx, hF1 p hp]
      by_cases hx : ∃ q, c q = x
      · obtain ⟨q, rfl⟩ := hx
        rw [hP, hi.extend_apply] at hpx
        have hq : p = k q := hi hpx
        subst hq
        rw [hcc q hp, hP', hi'.extend_apply]
        rfl
      · rw [hP, extend_apply' _ _ _ hx] at hpx
        exact absurd ⟨p, hpx⟩ hx
    · simp only [F, piecewise_eq_of_notMem _ _ _ h, hPi.extend_apply]
  refine ⟨F, ?_, hF1, hF2⟩
  have hcover : univ ⊆ c '' C ∪ range P := fun x _ => by
    by_cases hx : ∃ p, c p = x
    · obtain ⟨p, rfl⟩ := hx
      by_cases hp : p ∈ C
      · exact Or.inl ⟨p, hp, rfl⟩
      · obtain ⟨q, rfl⟩ := hCk p hp
        exact Or.inr ⟨c q, hi.extend_apply _ _ _⟩
    · exact Or.inr ⟨x, extend_apply' _ _ _ hx⟩
  rw [← continuousOn_univ]
  refine ContinuousOn.mono (ContinuousOn.union_of_isClosed
    (((continuousOn_extend hc hi hc' id).mono (image_subset_range _ _)).congr ?_)
    ((continuousOn_extend hPc hPi hPc' id).congr ?_) (hC.isCompact.image hc).isClosed
    (isCompact_range hPc).isClosed) hcover
  · rintro _ ⟨p, hp, rfl⟩
    rw [hF1 p hp, hi.extend_apply]
  · rintro _ ⟨x, rfl⟩
    rw [hF2, hPi.extend_apply]

/-- **Two embeddings of a compact space that agree on a part of it are exchanged near this part.**
The map `k` makes room: it fixes the frontier, and its image misses at most the closed set `C`, near
which the embeddings have to agree before `k` moves them.  Sets which the embeddings meet alike and
from which `k` only moves points where they agree are preserved. -/
theorem exists_homeomorph {c c' : K → X} (hc : Continuous c) (hi : Injective c)
    (hc' : Continuous c') (hi' : Injective c') {k : K → K} (hk : Continuous k) (hki : Injective k)
    {W C : Set K} (hW : IsOpen (c '' Wᶜ)) (hW' : IsOpen (c' '' Wᶜ)) (hkW : ∀ p ∈ W, k p = p)
    (hC : IsClosed C) (hCk : ∀ p ∉ C, p ∈ range k) (hcc : ∀ p, k p ∈ C → c p = c' p) :
    ∃ Ψ : X ≃ₜ X, (∀ p ∈ C, Ψ (c p) = c' p) ∧ ∀ (Z : Set X) (b : Set K), (∀ p, c p ∈ Z ↔ p ∈ b) →
      (∀ p, c' p ∈ Z ↔ p ∈ b) → (∀ p, k p ∈ b → p ∈ b) → (∀ p ∈ b, k p ∈ b ∨ c p = c' p) →
      ∀ x, Ψ x ∈ Z ↔ x ∈ Z := by
  obtain ⟨F, hF, hF1, hF2⟩ := exists_exchange hc hi hc' hi' hk hki hW hW' hkW hC hCk hcc
  obtain ⟨G, hG, hG1, hG2⟩ := exists_exchange hc' hi' hc hi hk hki hW' hW hkW hC hCk
    fun p hp => (hcc p hp).symm
  -- every point is a value of one of the two kinds
  have hcover : ∀ {c : K → X}, Injective c → ∀ x, (∃ p ∈ C, c p = x) ∨
      ∃ y, extend c (c ∘ k) id y = x := fun {c} hi x => by
    by_cases hx : ∃ p, c p = x
    · obtain ⟨p, rfl⟩ := hx
      by_cases hp : p ∈ C
      · exact Or.inl ⟨p, hp, rfl⟩
      · obtain ⟨q, rfl⟩ := hCk p hp
        exact Or.inr ⟨c q, hi.extend_apply _ _ _⟩
    · exact Or.inr ⟨x, extend_apply' _ _ _ hx⟩
  refine ⟨⟨⟨F, G, fun x => ?_, fun x => ?_⟩, hF, hG⟩, hF1, fun Z b hb hb' hkb hbk x => ?_⟩
  · rcases hcover hi x with ⟨p, hp, rfl⟩ | ⟨y, rfl⟩
    · rw [hF1 p hp, hG1 p hp]
    · rw [hF2, hG2]
  · rcases hcover hi' x with ⟨p, hp, rfl⟩ | ⟨y, rfl⟩
    · rw [hG1 p hp, hF1 p hp]
    · rw [hG2, hF2]
  · show F x ∈ Z ↔ x ∈ Z
    rcases hcover hi x with ⟨p, hp, rfl⟩ | ⟨y, rfl⟩
    · rw [hF1 p hp, hb, hb']
    rw [hF2]
    by_cases hy : ∃ q, c q = y <;> by_cases hy' : ∃ q, c' q = y
    · obtain ⟨q, rfl⟩ := hy
      obtain ⟨q', hq'⟩ := hy'
      have hqq : q ∈ b ↔ q' ∈ b := by rw [← hb, ← hb', hq']
      rw [hi.extend_apply, ← hq', hi'.extend_apply, comp_apply, comp_apply, hb, hb']
      constructor <;> intro h
      · rcases hbk q (hqq.2 (hkb _ h)) with h' | e
        · exact h'
        · rwa [← hi' (hq'.trans e)]
      · rcases hbk q' (hqq.1 (hkb _ h)) with h' | e
        · exact h'
        · rwa [hi (e.trans hq')]
    · obtain ⟨q, rfl⟩ := hy
      rw [hi.extend_apply, extend_apply' _ _ _ hy', comp_apply, id, hb, hb]
      exact ⟨fun h => (hbk q h).resolve_right fun e => hy' ⟨q, e.symm⟩, hkb q⟩
    · obtain ⟨q, rfl⟩ := hy'
      rw [hi'.extend_apply, extend_apply' _ _ _ hy, comp_apply, id, hb', hb']
      exact ⟨hkb q, fun h => (hbk q h).resolve_right fun e => hy ⟨q, e⟩⟩
    · rw [extend_apply' _ _ _ hy, extend_apply' _ _ _ hy']

end EmbeddingExchange
