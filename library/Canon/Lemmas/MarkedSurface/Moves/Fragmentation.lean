/-
Fragmentation of the motion of a simple diagram into crosscut moves.
-/
import Canon.Lemmas.Logic.RelationChain
import Canon.Lemmas.MarkedSurface.Moves.Crosscut
import Canon.Lemmas.MarkedSurface.Moves.Partition
import Canon.Lemmas.MarkedSurface.Moves.SmallMotion

/-!
# Fragmentation of the motion of a simple diagram

Let `h` be an isotopy of a compact space `S` which fixes the marked points, and `L` a diagram.
The time interval is cut so finely that every step `(h t_j)⁻¹ ∘ h t_(j+1)` is close to the
identity.  A homeomorphism close to the identity moves `L` by one homeomorphism supported near
the marked points followed by crosscut moves; the chains of the steps are carried along by the
homeomorphisms `h t_j`, and the homeomorphisms supported near the marked points are moved to the
front.  Hence `h 1 '' L` is reached from `L` by one homeomorphism supported near the marked
points followed by finitely many crosscut moves.

## Main results

* `MarkedSurface.exists_chain_isCrosscutMove_of`: the assembly, from the statement for a
  homeomorphism close to the identity.
* `MarkedSurface.exists_chain_isCrosscutMove`: the fragmentation of the motion of a simple
  diagram on a compact Hausdorff space with finitely many marked points.
-/

open scoped Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-- The points which stay in an open set during an isotopy form an open set. -/
theorem isOpen_setOf_forall_apply_mem (h : unitInterval → S ≃ₜ S)
    (hc : Continuous fun x : unitInterval × S => h x.1 x.2) {W : Set S} (hW : IsOpen W) :
    IsOpen {x | ∀ t, h t x ∈ W} := by
  have hcl : IsClosed {p : unitInterval × S | h p.1 p.2 ∉ W} := hW.isClosed_compl.preimage hc
  have h1 := isClosedMap_snd_of_compactSpace _ hcl
  rw [← isClosed_compl_iff]
  convert h1 using 1
  ext x
  constructor
  · intro hx
    obtain ⟨t, ht⟩ := not_forall.1 hx
    exact ⟨(t, x), ht, rfl⟩
  · rintro ⟨⟨t, y⟩, ht, rfl⟩ hx
    exact ht (hx t)

/-- **Fragmentation of the motion of a diagram**, from the statement for a small
homeomorphism.  Let `h` be an isotopy of the compact Hausdorff space `S` which starts at the
identity and fixes the set `M` of marked points, `L` a set and `W` an open set containing `M`.
Suppose that every homeomorphism `σ` fixing `M` and close enough to the identity moves `L` to
`σ '' L` by one homeomorphism fixing `M` and supported in a compact subset of a given open set
around `M`, followed by finitely many crosscut moves (`hsmall`).  Then `h 1 '' L` is reached
from `L` by one homeomorphism `G` which fixes `M` and is supported in a compact subset of `W`,
followed by finitely many crosscut moves. -/
theorem exists_chain_isCrosscutMove_of [T2Space S] [CompactSpace S] {L : Set S}
    (h : unitInterval → S ≃ₜ S) (hc : Continuous fun x : unitInterval × S => h x.1 x.2)
    (h0 : h 0 = Homeomorph.refl S) (hfix : ∀ t, ∀ x ∈ M, h t x = x) {W : Set S} (hW : IsOpen W)
    (hMW : M ⊆ W)
    (hsmall : ∀ W' : Set S, IsOpen W' → M ⊆ W' → ∃ V ∈ 𝓝ˢ (Set.diagonal S), ∀ σ : S ≃ₜ S,
      (∀ x ∈ M, σ x = x) → (∀ x, (x, σ x) ∈ V) →
      ∃ (G : S ≃ₜ S) (n : ℕ) (Λ : ℕ → Set S), (∀ x ∈ M, G x = x) ∧
        (∃ A : Set S, IsCompact A ∧ A ⊆ W' ∧ ∀ x, x ∉ A → G x = x) ∧
        Λ 0 = G '' L ∧ Λ n = σ '' L ∧ ∀ i < n, ∃ B C, IsCrosscutMove M B C (Λ i) (Λ (i + 1))) :
    ∃ (G : S ≃ₜ S) (n : ℕ) (Λ : ℕ → Set S), (∀ x ∈ M, G x = x) ∧
      (∃ A : Set S, IsCompact A ∧ A ⊆ W ∧ ∀ x, x ∉ A → G x = x) ∧
      Λ 0 = G '' L ∧ Λ n = h 1 '' L ∧ ∀ i < n, ∃ B C, IsCrosscutMove M B C (Λ i) (Λ (i + 1)) := by
  -- the points which never leave `W`
  obtain ⟨V, hV, hVσ⟩ := hsmall {x | ∀ t, h t x ∈ W} (isOpen_setOf_forall_apply_mem h hc hW)
    fun x hx t => by rw [hfix t x hx]; exact hMW hx
  obtain ⟨n, t, ht0, htn, hstep⟩ := exists_partition_forall_mem h hc hV
  -- chains of crosscut moves are carried along by homeomorphisms fixing the marked points
  have hlift : ∀ (φ : S ≃ₜ S), (∀ x ∈ M, φ x = x) → ∀ {X Y : Set S},
      Relation.ReflTransGen (fun X Y : Set S => ∃ B C, IsCrosscutMove M B C X Y) X Y →
      Relation.ReflTransGen (fun X Y : Set S => ∃ B C, IsCrosscutMove M B C X Y)
        (φ '' X) (φ '' Y) := fun φ hφ X Y hXY =>
    hXY.lift (φ '' ·) fun X Y ⟨B, C, hBC⟩ => ⟨φ '' B, φ '' C, hBC.image φ hφ⟩
  -- the diagram at the time `t j`
  have key : ∀ j ≤ n, ∃ G : S ≃ₜ S, (∀ x ∈ M, G x = x) ∧
      (∃ A : Set S, IsCompact A ∧ A ⊆ W ∧ ∀ x, x ∉ A → G x = x) ∧
      Relation.ReflTransGen (fun X Y : Set S => ∃ B C, IsCrosscutMove M B C X Y)
        (G '' L) (h (t j) '' L) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨Homeomorph.refl S, fun _ _ => rfl, ⟨∅, isCompact_empty, Set.empty_subset _,
        fun _ _ => rfl⟩, ?_⟩
      rw [ht0, h0]
    | succ j ih =>
      intro hj
      obtain ⟨G, hGM, ⟨A, hA, hAW, hGA⟩, hchain⟩ := ih (by omega)
      set φ : S ≃ₜ S := h (t j) with hφ
      have hφM : ∀ x ∈ M, φ x = x := hfix (t j)
      -- the step, in the pulled back form
      obtain ⟨G₁, n₁, Λ₁, hG₁M, ⟨A₁, hA₁, hA₁W, hG₁A⟩, hΛ0, hΛn, hΛ⟩ :=
        hVσ ((h (t (j + 1))).trans φ.symm)
          (fun x hx => by
            rw [Homeomorph.trans_apply, hfix _ x hx, Homeomorph.symm_apply_eq, hφM x hx])
          (fun x => hstep j (by omega) x)
      have hchain₁ : Relation.ReflTransGen (fun X Y : Set S => ∃ B C, IsCrosscutMove M B C X Y)
          (G₁ '' L) ((h (t (j + 1))).trans φ.symm '' L) := by
        rw [← hΛ0, ← hΛn]
        exact Relation.reflTransGen_iff_exists_nat.2 ⟨n₁, Λ₁, rfl, rfl, hΛ⟩
      -- the homeomorphism of the step, carried to the time `t j`
      have hG'M : ∀ x ∈ M, (φ.symm.trans (G₁.trans φ)) x = x := fun x hx => by
        have h1 : φ.symm x = x := by rw [Homeomorph.symm_apply_eq, hφM x hx]
        simp only [Homeomorph.trans_apply, h1, hG₁M x hx, hφM x hx]
      refine ⟨G.trans (φ.symm.trans (G₁.trans φ)), fun x hx => ?_,
        ⟨A ∪ φ '' A₁, hA.union (hA₁.image φ.continuous), Set.union_subset hAW ?_, fun x hx => ?_⟩,
        ?_⟩
      · rw [Homeomorph.trans_apply, hGM x hx, hG'M x hx]
      · rintro _ ⟨a, ha, rfl⟩
        exact hA₁W ha (t j)
      · have hxA : x ∉ A := fun hxA => hx (Or.inl hxA)
        have hxA₁ : φ.symm x ∉ A₁ := fun hxA₁ =>
          hx (Or.inr ⟨φ.symm x, hxA₁, φ.apply_symm_apply x⟩)
        simp only [Homeomorph.trans_apply, hGA x hxA, hG₁A _ hxA₁, Homeomorph.apply_symm_apply]
      · have e1 : G.trans (φ.symm.trans (G₁.trans φ)) '' L =
            φ.symm.trans (G₁.trans φ) '' (G '' L) := by
          rw [Set.image_image]
          rfl
        have e2 : φ.symm.trans (G₁.trans φ) '' (φ '' L) = φ '' (G₁ '' L) := by
          rw [Set.image_image, Set.image_image]
          simp
        have e3 : φ '' ((h (t (j + 1))).trans φ.symm '' L) = h (t (j + 1)) '' L := by
          rw [Set.image_image]
          simp
        have c1 := hlift _ hG'M hchain
        have c2 := hlift φ hφM hchain₁
        rw [e2] at c1
        rw [e3] at c2
        rw [e1]
        exact c1.trans c2
  obtain ⟨G, hGM, hGA, hchain⟩ := key n le_rfl
  rw [htn] at hchain
  obtain ⟨m, Λ, hΛ0, hΛm, hΛ⟩ := Relation.reflTransGen_iff_exists_nat.1 hchain
  exact ⟨G, m, Λ, hGM, hGA, hΛ0, hΛm, hΛ⟩

/-- **Fragmentation of the motion of a simple diagram.**  Let `L` be a simple diagram of the
compact Hausdorff space `S` with the finite set `M` of marked points, `h` an isotopy of `S`
which starts at the identity and fixes the marked points, and `W` an open set containing `M`.
Then `h 1 '' L` is reached from `L` by one homeomorphism `G` which fixes the marked points and
is supported in a compact subset of `W`, followed by finitely many crosscut moves. -/
theorem exists_chain_isCrosscutMove [T2Space S] [CompactSpace S] (hM : M.Finite) {L : Set S}
    (hL : IsSimpleDiagram M L) (h : unitInterval → S ≃ₜ S)
    (hc : Continuous fun x : unitInterval × S => h x.1 x.2) (h0 : h 0 = Homeomorph.refl S)
    (hfix : ∀ t, ∀ x ∈ M, h t x = x) {W : Set S} (hW : IsOpen W) (hMW : M ⊆ W) :
    ∃ (G : S ≃ₜ S) (n : ℕ) (Λ : ℕ → Set S), (∀ x ∈ M, G x = x) ∧
      (∃ A : Set S, IsCompact A ∧ A ⊆ W ∧ ∀ x, x ∉ A → G x = x) ∧
      Λ 0 = G '' L ∧ Λ n = h 1 '' L ∧ ∀ i < n, ∃ B C, IsCrosscutMove M B C (Λ i) (Λ (i + 1)) :=
  exists_chain_isCrosscutMove_of h hc h0 hfix hW hMW fun _ hW' hMW' =>
    exists_nhdsSet_forall_chain_isCrosscutMove hM hL hW' hMW'

end MarkedSurface
