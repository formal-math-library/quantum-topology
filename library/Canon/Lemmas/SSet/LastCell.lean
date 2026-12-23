import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.Data.Fintype.Lattice
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Removing a cell of top dimension

A nonempty finite simplicial set is the pushout of a subcomplex with fewer nondegenerate
simplices and a standard simplex along its boundary.  This is the induction by which statements
about finite simplicial sets are proved one cell at a time.

## Main results

* `SSet.exists_isPushout_boundary`: the pushout.
* `SSet.finite_cell_induction`: induction on cells.
-/

universe u

open CategoryTheory Simplicial Opposite Limits

namespace SSet

variable (X : SSet.{u}) [X.Finite]

set_option backward.isDefEq.respectTransparency false in
/-- A nonempty finite simplicial set is obtained by attaching a cell to a subcomplex with fewer
nondegenerate simplices. -/
theorem exists_isPushout_boundary [Nonempty X.N] :
    ∃ (A : X.Subcomplex) (n : ℕ) (t : (∂Δ[n] : SSet.{u}) ⟶ A) (b : Δ[n] ⟶ X),
      IsPushout t ∂Δ[n].ι A.ι b ∧ Nat.card (A : SSet.{u}).N < Nat.card X.N ∧
        yonedaEquiv b ∈ X.nonDegenerate n := by
  obtain ⟨x, hx⟩ := Finite.exists_max (fun s : X.N => s.dim)
  obtain ⟨n, ⟨x, hxn⟩, rfl⟩ := x.mk_surjective
  let A : X.Subcomplex := ⨆ (y : X.N) (_ : y ≠ N.mk x hxn), y.subcomplex
  -- the simplices outside `A` are the degeneracies of `x`
  have hA : ∀ {m : ℕ} (z : X _⦋m⦌) {k : ℕ} (y : X.nonDegenerate k) (f : ⦋m⦌ ⟶ ⦋k⦌),
      z = X.map f.op y.1 → N.mk y.1 y.2 ≠ N.mk x hxn → z ∈ A.obj _ := by
    intro m z k y f hz hy
    refine (le_iSup₂ (f := fun (y : X.N) (_ : y ≠ N.mk x hxn) => y.subcomplex)
      (N.mk y.1 y.2) hy) _ ?_
    rw [hz]
    exact (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨f, rfl⟩
  have hxA : x ∉ A.obj _ := by
    intro h
    simp only [A, Subfunctor.iSup_obj, Set.mem_iUnion] at h
    obtain ⟨y, hy, hxy⟩ := h
    refine hy (le_antisymm ?_ ?_)
    · have hle : N.mk x hxn ≤ y := (Subcomplex.ofSimplex_le_iff _ _).2 hxy
      rcases hle.lt_or_eq with h | h
      · exact absurd (N.dim_lt_of_lt h) (not_lt.2 (hx y))
      · exact h.ge
    · exact (Subcomplex.ofSimplex_le_iff _ _).2 hxy
  have hout : ∀ {m : ℕ} (z : X _⦋m⦌), z ∉ A.obj _ →
      ∃ f : ⦋m⦌ ⟶ ⦋n⦌, Epi f ∧ z = X.map f.op x := by
    intro m z hz
    obtain ⟨k, f, hf, y, hy⟩ := X.exists_nonDegenerate z
    have h : N.mk y.1 y.2 = N.mk x hxn := not_not.1 fun h => hz (hA z y f hy h)
    obtain rfl : k = n := congrArg (fun s : X.N => s.dim) h
    obtain rfl : y = ⟨x, hxn⟩ := Subtype.ext (by simpa [N.ext_iff, S.ext_iff'] using h)
    exact ⟨f, hf, hy⟩
  let b : Δ[n] ⟶ X := yonedaEquiv.symm x
  have hb : ∀ {m : ℕ} (s : (Δ[n] : SSet.{u}) _⦋m⦌),
      b.app _ s = X.map (stdSimplex.objEquiv s).op x := fun s => rfl
  have hpre : A.preimage b = ∂Δ[n] := by
    rw [stdSimplex.eq_boundary_iff]
    refine ⟨?_, fun h => hxA ?_⟩
    · rw [Subcomplex.le_iff_contains_nonDegenerate]
      rintro m ⟨s, hs₁⟩ hs₂
      have hm : m < n := dim_lt_of_nonDegenerate (X := ∂Δ[n])
        ⟨⟨s, hs₂⟩, (Subcomplex.mem_nonDegenerate_iff _ _).2 hs₁⟩ n
      by_contra hz
      obtain ⟨f, hf, -⟩ := hout (b.app _ s) hz
      exact absurd (SimplexCategory.len_le_of_epi f) (not_le.2 hm)
    · have := h.symm.le _ (show stdSimplex.objEquiv.symm (𝟙 ⦋n⦌) ∈ _ by simp)
      simpa [hb] using this
  let t : (∂Δ[n] : SSet.{u}) ⟶ A := Subcomplex.lift (∂Δ[n].ι ≫ b) (by
    simp [Subcomplex.range_comp, Subcomplex.image_le_iff, hpre])
  refine ⟨A, n, t, b, ⟨⟨rfl⟩, ⟨evaluationJointlyReflectsColimits _ fun ⟨⟨m⟩⟩ => ?_⟩⟩, ?_,
    (yonedaEquiv.apply_symm_apply x).symm ▸ hxn⟩
  · refine (isColimitMapCoconePushoutCoconeEquiv _ _).2 (IsPushout.isColimit ?_)
    refine Types.isPushout_of_isPullback_of_mono' ?_ ?_ ?_
    · rw [Types.isPullback_iff]
      refine ⟨rfl, fun s₁ s₂ h => Subtype.ext h.2, fun a s h => ?_⟩
      have hs : s ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj _ := by
        rw [← hpre]
        exact (congrArg (· ∈ A.obj _) h).mp a.2
      exact ⟨⟨s, hs⟩, Subtype.ext h.symm, rfl⟩
    · refine Set.eq_univ_of_forall fun z => ?_
      by_cases hz : z ∈ A.obj _
      · exact Or.inl ⟨⟨z, hz⟩, rfl⟩
      · obtain ⟨f, -, hf⟩ := hout z hz
        exact Or.inr ⟨stdSimplex.objEquiv.symm f, hf.symm⟩
    · intro s₁ s₂ hs₁ hs₂ h
      have hepi : ∀ s : (Δ[n] : SSet.{u}) _⦋m⦌,
          s ∉ Set.range (∂Δ[n].ι.app (op ⦋m⦌)) → Epi (stdSimplex.objEquiv s) := by
        intro s hs
        have hs' : s ∉ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj _ :=
          fun h' => hs ⟨⟨s, h'⟩, rfl⟩
        simpa [SimplexCategory.epi_iff_surjective, boundary] using! hs'
      have := hepi s₁ hs₁
      exact stdSimplex.objEquiv.injective (X.unique_nonDegenerate_map _ (stdSimplex.objEquiv s₁)
        ⟨x, hxn⟩ (hb s₁) (stdSimplex.objEquiv s₂) ⟨x, hxn⟩ (h.trans (hb s₂)))
  · have := Fintype.ofFinite (A : SSet.{u}).N
    have := Fintype.ofFinite X.N
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    refine Fintype.card_lt_of_injective_of_notMem
      (fun s : (A : SSet.{u}).N =>
        N.mk s.simplex.1 ((Subcomplex.mem_nonDegenerate_iff _ _).1 s.nonDegenerate))
      (fun s₁ s₂ h => ?_) (b := N.mk x hxn) ?_
    · obtain ⟨k, ⟨⟨z₁, h₁⟩, h₁'⟩, rfl⟩ := s₁.mk_surjective
      obtain ⟨k₂, ⟨⟨z₂, h₂⟩, h₂'⟩, rfl⟩ := s₂.mk_surjective
      obtain rfl : k = k₂ := congrArg (fun s : X.N => s.dim) h
      obtain rfl : z₁ = z₂ := by simpa [N.ext_iff, S.ext_iff'] using h
      rfl
    · rintro ⟨s, hs⟩
      obtain ⟨k, ⟨⟨z, hz⟩, hz'⟩, rfl⟩ := s.mk_surjective
      obtain rfl : k = n := congrArg (fun s : X.N => s.dim) hs
      obtain rfl : z = x := by simpa [N.ext_iff, S.ext_iff'] using hs
      exact hxA hz

/-- Induction on finite simplicial sets, one cell at a time. -/
theorem finite_cell_induction {P : SSet.{u} → Prop}
    (hempty : ∀ K : SSet.{u}, IsEmpty K.N → P K)
    (hcell : ∀ (K : SSet.{u}) (A : K.Subcomplex) (n : ℕ) (t : (∂Δ[n] : SSet.{u}) ⟶ A)
      (b : Δ[n] ⟶ K), IsPushout t ∂Δ[n].ι A.ι b → P (A : SSet.{u}) → P (∂Δ[n] : SSet.{u}) → P K)
    (K : SSet.{u}) [K.Finite] : P K := by
  suffices h : ∀ (d c : ℕ) (K : SSet.{u}) [K.Finite] [K.HasDimensionLT d],
      Nat.card K.N = c → P K by
    obtain ⟨d, hd⟩ := K.hasDimensionLT_of_finite
    exact h d _ K rfl
  intro d
  induction d with
  | zero =>
    intro c K _ _ _
    exact hempty K ⟨fun s => absurd (dim_lt_of_nonDegenerate (X := K) ⟨_, s.nonDegenerate⟩ 0) (by lia)⟩
  | succ d ihd =>
    intro c
    induction c using Nat.strong_induction_on with
    | _ c ih =>
      intro K _ _ hc
      rcases isEmpty_or_nonempty K.N with hK | hK
      · exact hempty K hK
      · obtain ⟨A, n, t, b, sq, hlt, hb⟩ := exists_isPushout_boundary K
        have : (∂Δ[n] : SSet.{u}).HasDimensionLT d :=
          hasDimensionLT_of_le _ n d (Nat.lt_succ_iff.1 (dim_lt_of_nonDegenerate (X := K) ⟨_, hb⟩ (d + 1)))
        exact hcell K A n t b sq (ih _ (hc ▸ hlt) _ rfl) (ihd _ _ rfl)

end SSet
