/-
Elements of the braid representation that live above or below a place.
-/
import Canon.Lemmas.StrandChord.BraidRep

/-!
# Elements that live above or below a place

In the semidirect product of the units of the completed algebra of chord diagrams on `N` strands
with the permutations of the strands, three subgroups are attached to a place `M`.

* `StrandChord.SlicedPlat.low M`: the permutation fixes the places from `M` on and the diagrams
  have no end points there.
* `StrandChord.SlicedPlat.above M`: the permutation fixes the places below `M` and the diagrams
  have no end points there.
* `StrandChord.SlicedPlat.high M`: the permutation fixes the places below `M` and the diagrams
  come from diagrams in which these places are one strand.

An element supported below `M` commutes with `high M`, and an element cabled so that the places
below `M` lie over one strand commutes with `low M`.
-/

namespace StrandChord

namespace SlicedPlat

open CompletedChordAlgebra SemidirectProduct

variable (R : Type*) [CommRing R] {N : ℕ}

/-- The semidirect product of the units of the completed algebra of chord diagrams on `N` strands
with the permutations of the strands. -/
abbrev Strands (N : ℕ) : Type _ :=
  (CompletedChordAlgebra R (Fin N))ˣ ⋊[permAut R (Fin N)] Equiv.Perm (Fin N)

/-- The strands at the places below `M`. -/
def keepBelow (N M : ℕ) : Fin N → Option (Fin N) := fun c =>
  if c.val < M then some c else none

/-- The strands at the places from `M` on. -/
def keepAbove (N M : ℕ) : Fin N → Option (Fin N) := fun c =>
  if c.val < M then none else some c

/-- The places below `M` lie over one strand, the others each over a strand of its own. -/
def collapse (N M : ℕ) : Fin N → Option (Option (Fin N)) := fun c =>
  if c.val < M then some none else some (some c)

/-- A permutation that fixes the places from `M` on keeps the places below `M`. -/
theorem symm_lt_iff_of_fix_above {π : Equiv.Perm (Fin N)} {M : ℕ}
    (h : ∀ c : Fin N, M ≤ c.val → π c = c) (c : Fin N) : (π.symm c).val < M ↔ c.val < M := by
  constructor <;> intro hc <;> by_contra hc'
  · rw [← h c (by omega), Equiv.symm_apply_apply] at hc
    exact hc' hc
  · have := h (π.symm c) (by omega)
    rw [Equiv.apply_symm_apply] at this
    rw [← this] at hc'
    exact hc' hc

/-- A permutation that fixes the places below `M` keeps them. -/
theorem symm_lt_iff_of_fix_below {π : Equiv.Perm (Fin N)} {M : ℕ}
    (h : ∀ c : Fin N, c.val < M → π c = c) (c : Fin N) : (π.symm c).val < M ↔ c.val < M := by
  constructor <;> intro hc
  · have := h (π.symm c) hc
    rw [Equiv.apply_symm_apply] at this
    rwa [← this] at hc
  · rw [show π.symm c = c from (Equiv.symm_apply_eq π).mpr (h c hc).symm]
    exact hc

/-- The inverse of a permutation fixes what it fixes. -/
theorem symm_eq_of_fix {π : Equiv.Perm (Fin N)} {c : Fin N} (h : π c = c) : π.symm c = c :=
  (Equiv.symm_apply_eq π).mpr h.symm

variable {R}

/-- A permutation that commutes with a map of strands acts trivially on what is cabled along
it. -/
theorem permAut_pullU_of_fix {ι : Type*} [DecidableEq ι] (π : Equiv.Perm (Fin N))
    (f : Fin N → Option ι) (h : ∀ c, f (π.symm c) = f c) (y : (CompletedChordAlgebra R ι)ˣ) :
    permAut R (Fin N) π (pullU R f y) = pullU R f y :=
  permAut_pullU_eq R π f f h y

variable (R)

/-- The elements whose permutation fixes the places from `M` on and whose diagrams have no end
points there. -/
def low (M : ℕ) : Subgroup (Strands R N) where
  carrier := {x | (∀ c : Fin N, M ≤ c.val → x.right c = c) ∧
    pullU R (keepBelow N M) x.left = x.left}
  one_mem' := ⟨fun _ _ => rfl, map_one _⟩
  mul_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨fun c hc => ?_, ?_⟩
    · show x.right (y.right c) = c
      rw [hy c hc, hx c hc]
    · rw [mul_left, map_mul, hx']
      conv_rhs => rw [← hy']
      conv_lhs => rw [← hy']
      rw [permAut_pullU R, pullU_pullU]
      refine congrArg (fun f => x.left * pullU R f y.left) (funext fun c => ?_)
      have := symm_lt_iff_of_fix_above hx c
      by_cases hc : c.val < M
      · simp only [keepBelow, if_pos hc, Option.bind_some]
      · simp only [keepBelow, if_neg hc, if_neg (this.not.mpr hc), Option.bind_none]
  inv_mem' := by
    rintro x ⟨hx, hx'⟩
    refine ⟨fun c hc => ?_, ?_⟩
    · rw [inv_right]
      exact symm_eq_of_fix (hx c hc)
    · rw [inv_left, ← hx', ← map_inv (pullU R (keepBelow N M)), permAut_pullU R, pullU_pullU]
      refine congrArg (fun f => pullU R f x.left⁻¹) (funext fun c => ?_)
      have h' : ∀ c : Fin N, M ≤ c.val → x.right⁻¹ c = c := fun c hc => symm_eq_of_fix (hx c hc)
      have := symm_lt_iff_of_fix_above h' c
      by_cases hc : c.val < M
      · simp only [keepBelow, if_pos hc, Option.bind_some]
      · simp only [keepBelow, if_neg hc, if_neg (this.not.mpr hc), Option.bind_none]

/-- The elements whose permutation fixes the places below `M` and whose diagrams have no end
points there. -/
def above (M : ℕ) : Subgroup (Strands R N) where
  carrier := {x | (∀ c : Fin N, c.val < M → x.right c = c) ∧
    pullU R (keepAbove N M) x.left = x.left}
  one_mem' := ⟨fun _ _ => rfl, map_one _⟩
  mul_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨fun c hc => ?_, ?_⟩
    · show x.right (y.right c) = c
      rw [hy c hc, hx c hc]
    · rw [mul_left, map_mul, hx']
      conv_rhs => rw [← hy']
      conv_lhs => rw [← hy']
      rw [permAut_pullU R, pullU_pullU]
      refine congrArg (fun f => x.left * pullU R f y.left) (funext fun c => ?_)
      have := symm_lt_iff_of_fix_below hx c
      by_cases hc : c.val < M
      · simp only [keepAbove, if_pos hc, if_pos (this.mpr hc), Option.bind_none]
      · simp only [keepAbove, if_neg hc, Option.bind_some]
  inv_mem' := by
    rintro x ⟨hx, hx'⟩
    refine ⟨fun c hc => ?_, ?_⟩
    · rw [inv_right]
      exact symm_eq_of_fix (hx c hc)
    · rw [inv_left, ← hx', ← map_inv (pullU R (keepAbove N M)), permAut_pullU R, pullU_pullU]
      refine congrArg (fun f => pullU R f x.left⁻¹) (funext fun c => ?_)
      have h' : ∀ c : Fin N, c.val < M → x.right⁻¹ c = c := fun c hc => symm_eq_of_fix (hx c hc)
      have := symm_lt_iff_of_fix_below h' c
      by_cases hc : c.val < M
      · simp only [keepAbove, if_pos hc, if_pos (this.mpr hc), Option.bind_none]
      · simp only [keepAbove, if_neg hc, Option.bind_some]

/-- A permutation that fixes the places below `M` keeps what comes from diagrams in which they
are one strand. -/
theorem permAut_mem_range_collapse {M : ℕ} {π : Equiv.Perm (Fin N)}
    (hπ : ∀ c : Fin N, c.val < M → π c = c) {x : (CompletedChordAlgebra R (Fin N))ˣ}
    (hx : x ∈ (pullU R (collapse N M)).range) :
    permAut R (Fin N) π x ∈ (pullU R (collapse N M)).range := by
  obtain ⟨y, rfl⟩ := hx
  refine ⟨pullU R (fun o : Option (Fin N) => some (o.map π.symm)) y, ?_⟩
  rw [permAut_pullU R, pullU_pullU]
  refine congrArg (fun f => pullU R f y) (funext fun c => ?_)
  have := symm_lt_iff_of_fix_below hπ c
  by_cases hc : c.val < M
  · simp only [collapse, if_pos hc, if_pos (this.mpr hc)]
    rfl
  · simp only [collapse, if_neg hc, if_neg (this.not.mpr hc)]
    rfl

/-- The elements whose permutation fixes the places below `M` and whose diagrams come from
diagrams in which these places are one strand. -/
def high (M : ℕ) : Subgroup (Strands R N) where
  carrier := {x | (∀ c : Fin N, c.val < M → x.right c = c) ∧
    x.left ∈ (pullU R (collapse N M)).range}
  one_mem' := ⟨fun _ _ => rfl, Subgroup.one_mem _⟩
  mul_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨fun c hc => ?_, ?_⟩
    · show x.right (y.right c) = c
      rw [hy c hc, hx c hc]
    · rw [mul_left]
      exact Subgroup.mul_mem _ hx' (permAut_mem_range_collapse R hx hy')
  inv_mem' := by
    rintro x ⟨hx, hx'⟩
    refine ⟨fun c hc => ?_, ?_⟩
    · rw [inv_right]
      exact symm_eq_of_fix (hx c hc)
    · rw [inv_left]
      refine permAut_mem_range_collapse R (fun c hc => ?_) (Subgroup.inv_mem _ hx')
      exact symm_eq_of_fix (hx c hc)

variable {R}

/-- `low` grows with the place. -/
theorem low_mono {M M' : ℕ} (h : M ≤ M') : low (N := N) R M ≤ low R M' := by
  rintro x ⟨hx, hx'⟩
  refine ⟨fun c hc => hx c (by omega), ?_⟩
  rw [← hx', pullU_pullU]
  refine congrArg (fun f => pullU R f x.left) (funext fun c => ?_)
  by_cases hc : c.val < M'
  · simp only [keepBelow, if_pos hc, Option.bind_some]
  · simp only [keepBelow, if_neg hc, if_neg (show ¬ c.val < M by omega), Option.bind_none]

/-- `above` shrinks as the place grows. -/
theorem above_anti {M M' : ℕ} (h : M ≤ M') : above (N := N) R M' ≤ above R M := by
  rintro x ⟨hx, hx'⟩
  refine ⟨fun c hc => hx c (by omega), ?_⟩
  rw [← hx', pullU_pullU]
  refine congrArg (fun f => pullU R f x.left) (funext fun c => ?_)
  by_cases hc : c.val < M
  · simp only [keepAbove, if_pos hc, if_pos (show c.val < M' by omega), Option.bind_none]
  · simp only [keepAbove, if_neg hc, Option.bind_some]

/-- Diagrams without end points below `M` come from diagrams in which these places are one
strand. -/
theorem mem_range_collapse_of_keepAbove {M : ℕ} {x : (CompletedChordAlgebra R (Fin N))ˣ}
    (h : pullU R (keepAbove N M) x = x) : x ∈ (pullU R (collapse N M)).range := by
  refine ⟨pullU R (fun o : Option (Fin N) => o) x, ?_⟩
  conv_rhs => rw [← h]
  rw [pullU_pullU]
  refine congrArg (fun f => pullU R f x) (funext fun c => ?_)
  unfold collapse keepAbove
  split_ifs <;> rfl

/-- `above` lies in `high`. -/
theorem above_le_high (M : ℕ) : above (N := N) R M ≤ high R M :=
  fun _ hx => ⟨hx.1, mem_range_collapse_of_keepAbove hx.2⟩

/-- What is cabled along a map without strands from `M` on is in `low M`. -/
theorem inl_pullU_mem_low {ι : Type*} [DecidableEq ι] {M : ℕ} (f : Fin N → Option ι)
    (h : ∀ c : Fin N, M ≤ c.val → f c = none) (y : (CompletedChordAlgebra R ι)ˣ) :
    (inl (pullU R f y) : Strands R N) ∈ low R M := by
  refine ⟨fun _ _ => rfl, ?_⟩
  rw [left_inl, pullU_pullU]
  refine congrArg (fun g => pullU R g y) (funext fun c => ?_)
  by_cases hc : c.val < M
  · simp only [keepBelow, if_pos hc, Option.bind_some]
  · simp only [keepBelow, if_neg hc, Option.bind_none, h c (by omega)]

/-- What is cabled along a map that sends the places below `M` to one place is in `high M`. -/
theorem inl_pullU_mem_high {ι : Type*} [DecidableEq ι] {M : ℕ} (f : Fin N → Option ι)
    (o : Option ι) (h : ∀ c : Fin N, c.val < M → f c = o) (y : (CompletedChordAlgebra R ι)ˣ) :
    (inl (pullU R f y) : Strands R N) ∈ high R M := by
  refine ⟨fun _ _ => rfl, pullU R (fun a : Option (Fin N) => a.elim o f) y, ?_⟩
  rw [left_inl, pullU_pullU]
  refine congrArg (fun g => pullU R g y) (funext fun c => ?_)
  by_cases hc : c.val < M
  · simp only [collapse, if_pos hc, Option.bind_some, Option.elim_none, h c hc]
  · simp only [collapse, if_neg hc, Option.bind_some, Option.elim_some]

/-- A permutation that fixes the places from `M` on is in `low M`. -/
theorem inr_mem_low {M : ℕ} {π : Equiv.Perm (Fin N)}
    (h : ∀ c : Fin N, M ≤ c.val → π c = c) : (inr π : Strands R N) ∈ low R M :=
  ⟨h, map_one _⟩

/-- A permutation that fixes the places below `M` is in `above M`. -/
theorem inr_mem_above {M : ℕ} {π : Equiv.Perm (Fin N)}
    (h : ∀ c : Fin N, c.val < M → π c = c) : (inr π : Strands R N) ∈ above R M :=
  ⟨h, map_one _⟩

/-- An element cabled so that the places below `M` all lie over one strand, or over none,
commutes with `low M`. -/
theorem commute_inl_pullU_of_mem_low {ι : Type*} [DecidableEq ι] {M : ℕ} {G : Strands R N}
    (hG : G ∈ low R M) (f : Fin N → Option ι) (o : Option ι)
    (h : ∀ c : Fin N, c.val < M → f c = o) (y : (CompletedChordAlgebra R ι)ˣ) :
    Commute (inl (pullU R f y) : Strands R N) G := by
  rw [← inl_left_mul_inr_right G]
  refine commute_inl_mul_inr ?_ (permAut_pullU_of_fix _ _ (fun c => ?_) y)
  · rw [← hG.2]
    cases o with
    | none =>
      refine commute_pullU_pullU_of_disjoint R _ _ (fun a => ?_) y G.left
      by_cases ha : a.val < M
      · exact Or.inl (h a ha)
      · exact Or.inr (if_neg ha)
    | some j =>
      refine commute_pullU_pullU_of_fibre R _ _ j (fun a ha => h a ?_) y G.left
      by_contra ha'
      exact ha (if_neg ha')
  · by_cases hc : c.val < M
    · rw [h c hc, h _ ((symm_lt_iff_of_fix_above hG.1 c).mpr hc)]
    · rw [symm_eq_of_fix (hG.1 c (by omega))]

/-- An element without end points from `M` on commutes with `high M`. -/
theorem commute_inl_pullU_of_mem_high {ι : Type*} [DecidableEq ι] {M : ℕ} {G : Strands R N}
    (hG : G ∈ high R M) (f : Fin N → Option ι)
    (h : ∀ c : Fin N, M ≤ c.val → f c = none) (y : (CompletedChordAlgebra R ι)ˣ) :
    Commute (inl (pullU R f y) : Strands R N) G := by
  obtain ⟨z, hz⟩ := hG.2
  rw [← inl_left_mul_inr_right G, ← hz]
  refine commute_inl_mul_inr
    (commute_pullU_pullU_of_fibre R _ _ none (fun a ha => ?_) z y).symm
    (permAut_pullU_of_fix _ _ (fun c => ?_) y)
  · refine if_pos ?_
    by_contra ha'
    exact ha (h a (by omega))
  · by_cases hc : c.val < M
    · rw [symm_eq_of_fix (hG.1 c hc)]
    · rw [h c (by omega), h _ (by have := symm_lt_iff_of_fix_below hG.1 c; omega)]

end SlicedPlat

end StrandChord
