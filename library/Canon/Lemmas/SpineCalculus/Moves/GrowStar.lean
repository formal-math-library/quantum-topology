/-
Growing makes the star of a vertex larger.
-/
import Canon.Lemmas.SpineCalculus.Moves.Flip.QuasiRegular
import Canon.Lemmas.SpineCalculus.Moves.GrowPatch

/-!
# Growing makes the star larger

After a 2–3 move that grows the star of `v` all three new tetrahedra have a corner at `v` and the
kept ones are in the star as before. So one tetrahedron fewer is outside the star, and the other
growing patches stay growing patches.

## Main results

* `SpineCalculus.IsGrowPatch.card_notMem_vertexStar_flipped`: fewer tetrahedra outside the star.
* `SpineCalculus.IsGrowPatch.lift`: growing patches with other far tetrahedra stay.
-/

open Equiv TuraevViro TuraevViro.GluedTetrahedra SpineCalculus.Flip QuantumHyperbolic

noncomputable section

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] [T2Space M] {T : GluedTetrahedra M} {v : M}
  {hT : T.IsQuasiRegular} {X Y : Patch T poles} {ord : ↥polesᶜ → Perm (Fin 4)}
  {hP : poles.Nonempty} {hQ : polesᶜ.Nonempty}
  (hT' : (X.flipped ord hT.1 hP hQ).IsQuasiRegular)

/-- The star after a flip contains a kept tetrahedron as before. -/
theorem inl_mem_vertexStar_flipped {P : Finset (Fin 5)} {X : Patch T P}
    {ord : ↥Pᶜ → Perm (Fin 4)} {hP : P.Nonempty} {hQ : Pᶜ.Nonempty}
    (hT' : (X.flipped ord hT.1 hP hQ).IsQuasiRegular) (t : {t : T.Tet // t ∉ Set.range X.tet}) :
    (Sum.inl t : X.NewTet) ∈ vertexStar hT' v ↔ t.1 ∈ vertexStar hT v := by
  rw [mem_vertexStar, mem_vertexStar]
  rfl

/-- A vertex with a pole as its name stays in its place. -/
theorem cornerPoint_flipped_inr_pole (q : ↥polesᶜ) :
    cornerPoint hT' (Sum.inr q : X.NewTet) (place q (ord q) 0) =
      cornerPoint hT (X.tet nearPole) (place 1 (X.order nearPole) 0) := by
  have hq0 : (0 : Fin 5) ≠ q := fun h => Finset.mem_compl.1 q.2 (h ▸ by decide)
  have h1 : ((nearPole : ↥poles) : Fin 5) ≠ name q (ord q) (place q (ord q) 0) := by
    rw [name_place _ hq0]; decide
  refine (X.corner_flipped_inr ord hT.1 hP hQ q _ nearPole h1).trans ?_
  rw [name_place _ hq0]
  rfl

variable {hT'} in
/-- All new tetrahedra of a growing move are in the star. -/
theorem IsGrowPatch.inr_mem_vertexStar (h : IsGrowPatch hT v X) (q : ↥polesᶜ) :
    (Sum.inr q : X.NewTet) ∈ vertexStar hT' v :=
  mem_vertexStar.2 ⟨_, (cornerPoint_flipped_inr_pole hT' q).trans h.cornerPoint_eq⟩

variable {hT'} in
/-- A growing patch with another far tetrahedron still grows the star after the move. -/
theorem IsGrowPatch.lift (hX : IsGrowPatch hT v X) (hY : IsGrowPatch hT v Y)
    (hne : X.tet farPole ≠ Y.tet farPole) :
    IsGrowPatch hT' v (Patch.lift ord hT.1 hP hQ (hX.isApart hY hne)) :=
  ⟨(inl_mem_vertexStar_flipped hT' _).2 hY.1,
    fun h => hY.2 ((inl_mem_vertexStar_flipped hT' _).1 h)⟩

variable {hT'} in
/-- A growing move leaves fewer tetrahedra outside the star. -/
theorem IsGrowPatch.card_notMem_vertexStar_flipped (h : IsGrowPatch hT v X) :
    Nat.card {t // t ∉ vertexStar hT' v} < Nat.card {t // t ∉ vertexStar hT v} := by
  classical
  have key : ∀ t : {t : X.NewTet // t ∉ vertexStar hT' v}, ∃ u : {t : T.Tet // t ∉ Set.range X.tet},
      t.1 = Sum.inl u := by
    rintro ⟨t | q, ht⟩
    · exact ⟨t, rfl⟩
    · exact absurd (h.inr_mem_vertexStar q) ht
  choose f hf using key
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine Fintype.card_lt_of_injective_of_notMem
    (fun t => ⟨(f t).1, fun hm => t.2 ?_⟩) (fun t u e => ?_) (b := ⟨_, h.2⟩) ?_
  · rw [hf t]
    exact (inl_mem_vertexStar_flipped hT' _).2 hm
  · refine Subtype.ext ((hf t).trans ((congrArg Sum.inl ?_).trans (hf u).symm))
    have e' : (f t).1 = (f u).1 := congrArg (fun w => w.1) e
    exact Subtype.ext e'
  · rintro ⟨t, ht⟩
    exact (f t).2 ⟨farPole, (congrArg Subtype.val ht).symm⟩

end SpineCalculus
