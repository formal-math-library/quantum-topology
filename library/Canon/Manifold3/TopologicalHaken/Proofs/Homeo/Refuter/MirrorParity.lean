/-
The parity of the mirror group of a piece, and pieces with and without sides.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.CrossKinds
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.MirrorSurface

/-!
# The parity of a mirror group

The mirror group along walks has the parity that is odd exactly at the mirrors.  An isomorphism
that keeps the parities takes a piece without sides only to pieces without sides.

## Main results

* `LowDimensionalTopology.Refuter.exists_isMirrorParity`.
* `LowDimensionalTopology.Refuter.sideList_eq_nil_of_parity_equiv`.
-/

open LowDimensionalTopology.ListedGroup

noncomputable section

namespace LowDimensionalTopology.Refuter

variable {x y : PieceInput} {P Q : List (List ℕ)} {a b : ℕ}

/-- **The mirror group has its parity.** -/
theorem exists_isMirrorParity (ht : treeTest x.1 a P = true) :
    ∃ π : pieceGroup x P →* Multiplicative (ZMod 2), IsMirrorParity x P π := by
  let s : ℕ → Multiplicative (ZMod 2) := fun v =>
    parityVal (decide (SameMember (x.1.1, sideList x.1) v v))
  obtain ⟨F, hincl, hval⟩ := exists_mirrorHom (L := sideList x.1) ht
    (1 : listedGroup (listPresentation x.1 P) →* Multiplicative (ZMod 2)) s
    (fun v hv => by simp [s, hv, parityVal]; decide)
    (fun v _ hv => by simp [s, hv, parityVal])
    (fun u v huv => by
      have hu : SameMember (x.1.1, sideList x.1) u u := by
        obtain ⟨h, -, m, hm, hum, -⟩ := huv
        exact ⟨h, h, m, hm, hum, hum⟩
      have hv : SameMember (x.1.1, sideList x.1) v v := by
        obtain ⟨-, h, m, hm, -, hvm⟩ := huv
        exact ⟨h, h, m, hm, hvm, hvm⟩
      simp [s, hu, hv])
  refine ⟨F, fun k hk => ?_⟩
  have hk' : k < pairBound x.1 + (x.1.1 + 1) := hk
  rw [getD_mirrorBits hk']
  rcases lt_or_ge k (pairBound x.1) with hlt | hge
  · rw [decide_eq_false (not_le.2 hlt)]
    refine ((congrArg F (mirrorIncl_pair ht hlt).symm).trans
      (DFunLike.congr_fun hincl _)).trans ?_
    rfl
  · obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hge
    refine (hval v (by omega)).trans ?_
    simp [s]

/-- **An isomorphism that keeps the parities keeps the absence of sides.** -/
theorem sideList_eq_nil_of_parity_equiv (hx : sideList x.1 = [])
    {π : pieceGroup x P →* Multiplicative (ZMod 2)}
    {π' : pieceGroup y Q →* Multiplicative (ZMod 2)} (hπ : IsMirrorParity x P π)
    (hπ' : IsMirrorParity y Q π') (Ψ : pieceGroup x P ≃* pieceGroup y Q)
    (hΨ : ∀ g, π' (Ψ g) = π g) : sideList y.1 = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 fun u hu => ?_
  obtain ⟨p, q, r, ⟨hp, -, -⟩, -, rfl⟩ := mem_sideList.1 hu
  have hv : SameMember y.sides p p := ⟨hp, hp, _, hu, by simp, by simp⟩
  have h1 := hπ'.map_mirrorVal hv
  rw [← Ψ.apply_symm_apply (mirrorVal y.1 Q (sideList y.1) p), hΨ,
    parity_eq_one_of_no_sides hx hπ] at h1
  rw [MonoidHom.one_apply] at h1
  exact absurd h1 (by decide)

end LowDimensionalTopology.Refuter
