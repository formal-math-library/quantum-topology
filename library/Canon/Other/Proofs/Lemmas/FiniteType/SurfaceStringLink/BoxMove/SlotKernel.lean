import Canon.Other.Proofs.Lemmas.FiniteType.BandCalculus.SlotTrees
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Kernel
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.ShearChart

/-!
# Heavy trees on sets of slots are in the kernel of the box moves

A tree on some of the slots, conjugated anywhere, is seen as a tree on all the slots in a sheared
chart. When it is heavy enough, its insertions are box moves of the weight.

## Main results

* `Canon.SlabTangle.exists_isCarried_castLE`
* `Canon.SlabTangle.slotSubgroup_le_insertionKernel`
-/

noncomputable section

open Set Function

namespace Canon.SlabTangle

variable {n h M : ℕ}

/-- A word is carried past further strands after the last. -/
theorem exists_isCarried_castLE {m : ℕ} (x : BraidWord m) (hm : m ≤ M) :
    ∃ W, PlaneMotion.IsCarried x (Fin.castLE hm) W ∧
      BraidGroup.ofWord W = BraidGroup.inclusion hm (BraidGroup.ofWord x) := by
  induction M, hm using Nat.le_induction with
  | base =>
    refine ⟨x, ?_, ?_⟩
    · rw [show Fin.castLE (le_refl m) = id from funext fun p => rfl]
      exact .base
    · rw [show BraidGroup.inclusion (le_refl m) = MonoidHom.id _ by ext i; simp]
      rfl
  | succ k hk ih =>
    obtain ⟨W, hW, hWx⟩ := ih
    refine ⟨PlaneMotion.carriedWord (Fin.last k) true W, ?_, ?_⟩
    · have hι : Fin.castLE (hk.trans k.le_succ) = (Fin.last k).succAbove ∘ Fin.castLE hk := by
        funext p
        ext
        simp
      rw [hι]
      exact hW.carry (Fin.last k) true
    · rw [PlaneMotion.braid_carriedWord, hWx, cond_true, Fin.val_last,
        BraidGroup.behindLast_of_le le_rfl, one_mul, inv_one, mul_one,
        BraidGroup.inclusion_inclusion]

/-- The trees on sets of slots heavy enough for the weight are in the kernel of the box moves. -/
theorem slotSubgroup_le_insertionKernel {w : ℕ} {obst : Finset (Fin M)}
    {A : Set (Finset (Fin M))}
    (hA : ∀ S ∈ A, w + 2 ≤ S.card + (S \ obst).card ∧ (S \ obst).Nonempty) :
    BraidGroup.slotSubgroup A ≤ insertionKernel (IsBoxMove (n := n) (h := h) w) obst := by
  refine (Subgroup.closure_le _).2 ?_
  rintro _ ⟨S, hS, N, hN, x, u, hx, hSu, rfl⟩
  obtain ⟨hw, hne⟩ := hA S hS
  set π := BraidGroup.toPerm u
  set obst₁ : Finset (Fin M) := Finset.univ.filter fun p => π p ∈ obst with hobst₁
  set obst₀ : Finset (Fin (N + 2)) := Finset.univ.filter fun p => Fin.castLE hN p ∈ obst₁
    with hobst₀
  refine conj_mem_insertionKernel (obst := obst₁) ?_ u fun p => ?_
  · have hinj : Injective fun p => π (Fin.castLE hN p) :=
      π.injective.comp (Fin.castLE_injective hN)
    have hdiff : S \ obst = obst₀ᶜ.image fun p => π (Fin.castLE hN p) := by
      ext q
      simp only [hSu, hobst₀, hobst₁, Finset.mem_sdiff, Finset.mem_image, Finset.mem_compl,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨p, rfl⟩, hq⟩
        exact ⟨p, hq, rfl⟩
      · rintro ⟨p, hq, rfl⟩
        exact ⟨⟨p, rfl⟩, hq⟩
    have hne₀ : obst₀ ≠ Finset.univ := fun e => by simp [hdiff, e] at hne
    rw [hdiff, hSu, Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, Finset.card_compl, Fintype.card_fin] at hw
    obtain ⟨W, hW, hWx⟩ := exists_isCarried_castLE x hN
    obtain ⟨j, X, X₀, -, -, -, hX, hX₀, hins⟩ := exists_shearChart (n := n) (h := h)
      (.inl hx) hW (obst := obst₁) (obst₀ := obst₀) (fun p => by simp [hobst₀]) hne₀
    rw [hWx] at hX
    exact mem_insertionKernel_of_forall (BraidGroup.toPerm_inclusion hN _ hx.isPure) hX
      fun e γ γ' hI => .rel _ _
        (Or.inl ⟨N, x, obst₀, X₀, e ∘ j, .inl hx, hne₀, by omega, hX₀, hins e γ γ' hI⟩)
  · simp [hobst₁, π]

end Canon.SlabTangle
