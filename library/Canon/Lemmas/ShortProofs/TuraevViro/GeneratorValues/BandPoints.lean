/-
The points inside the paths of the rim of a band, among the darts of a spine.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandTreePaths
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.PantsTurns
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SlideTurns

/-!
# Points of subdivided rims

When the rim of a band runs around a subdivided tree, the listed sides are at points of valency
two of the spine: the dart of a listed side and the one across the next side follow each other in
both orders.  This stays so in every larger spine with no further dart at these points.

## Main results

* `IsNextIn.eq_or_eq`, `IsNextIn.extend`: points with two spine darts, larger spines.
* `IsBandIn.isNextIn_point`: **the points.**
* `isPathThrough_run`: a run of listed sides is a path.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet

section Turns

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {Γ Γ' : Set E}

/-- Two spine darts that follow each other in both orders are all spine darts at their vertex. -/
theorem IsNextIn.eq_or_eq {v w x : D} (h : IsNextIn M Γ v w) (h' : IsNextIn M Γ w v)
    (hx : M.edge x ∈ Γ) (he : M.vert x = M.vert v) : x = v ∨ x = w := by
  obtain ⟨m, hm⟩ := ((M.vert_eq_iff _ _).1 he.symm).exists_nat_pow_eq
  rw [← Equiv.Perm.iterate_eq_pow] at hm
  induction m using Nat.strong_induction_on generalizing v w with
  | _ m ih =>
    rcases m with _ | m
    · exact Or.inl hm.symm
    obtain ⟨n, hn, hoff⟩ := h
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exact absurd (hm ▸ hx) (hoff m hlt)
    · exact Or.inr (hm.symm.trans hn)
    · refine (ih (m - n) (by omega) h' ⟨n, hn, hoff⟩ ?_ ?_).symm
      · rw [he, (IsNextIn.vert_eq ⟨n, hn, hoff⟩ : M.vert w = M.vert v)]
      · rw [← hn, ← Function.iterate_add_apply, ← hm]
        congr 1
        omega

/-- A next dart stays the next one in a larger spine with no more darts at its vertex. -/
theorem IsNextIn.extend {x y : D} (h : IsNextIn M Γ x y)
    (hoff : ∀ z, M.vert z = M.vert x → M.edge z ∈ Γ' → M.edge z ∈ Γ) : IsNextIn M Γ' x y := by
  obtain ⟨n, hn, hm⟩ := h
  refine ⟨n, hn, fun m hm' hmem => hm m hm' (hoff _ ?_ hmem)⟩
  generalize m + 1 = i
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', M.vert_rot_eq, ih]

end Turns

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {Rm κ : Type t} {S : BandShape C Rm κ}
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Y : F → Option (Center C)} {Γ : Set E}
  {j : Rm → D} {disc : κ → F} {pair : Rm → Rm}
  (h : IsBandIn S M o base Y Γ j disc)

include h

/-- The dart of a side is followed by the one across the next side. -/
theorem IsBandIn.isNextIn_next (b : Rm) : IsNextIn M Γ (j b) (M.flip (j (S.next b))) := by
  obtain ⟨n, hn, hm⟩ := h.cutRim.next b
  exact ⟨n, hn.symm, hm⟩

/-- The edges of the sides are in the spine. -/
theorem IsBandIn.edge_mem (b : Rm) : M.edge (j b) ∈ Γ ∧ M.edge (M.flip (j b)) ∈ Γ := by
  rw [M.edge_flip_eq, and_self]
  exact (Set.ext_iff.1 h.cutRim.range_eq (j b) |>.1 ⟨b, rfl⟩).2

/-- A side is in an ordinary cell. -/
theorem IsBandIn.face_side (b : Rm) : Y (M.face (j b)) = none :=
  (Set.ext_iff.1 h.cutRim.range_eq (j b) |>.1 ⟨b, rfl⟩).1

variable (hp : ∀ b, pair b ≠ b → M.flip (j b) = j (pair b))
  (hp' : ∀ b, pair b = b → Y (M.face (M.flip (j b))) ≠ none)

include hp' in
/-- A side is not across a side of a disc. -/
theorem IsBandIn.side_ne_flip {a b : Rm} (hb : pair b = b) : j a ≠ M.flip (j b) := fun e =>
  hp' b hb (e ▸ h.face_side a)

variable {sgn : Rm → Bool} {l : List Rm} {b₀ : Rm} {T : TreeShape} {σ τ : Rm → Rm} {d : Rm → κ}
  (hS : IsTreePathShape { S with sign := sgn } pair l b₀ T σ τ d)

include hp hp' hS in
/-- **A listed side is at a point of valency two.** -/
theorem IsBandIn.isNextIn_point {a : Rm} (ha : a ∈ l) :
    IsNextIn M Γ (j a) (M.flip (j (S.next a))) ∧ IsNextIn M Γ (M.flip (j (S.next a))) (j a) ∧
      M.flip (j (S.next a)) ≠ j a := by
  have hne : M.flip (j (S.next a)) ≠ j a := fun e => by
    by_cases hd : pair (S.next a) = S.next a
    · exact h.side_ne_flip hp' hd e.symm
    · rw [hp _ hd] at e
      exact hS.ne_rot a ha (h.cutRim.injective e)
  refine ⟨h.isNextIn_next a, ?_, hne⟩
  rcases hS.valency a ha with ⟨h₁, h₂, h₃⟩ | ⟨-, i, u, v, hs⟩
  · change pair (S.next a) ≠ S.next a at h₁
    change pair (S.next (pair (S.next a))) = a at h₃
    have h₄ : pair (S.next (pair (S.next a))) ≠ S.next (pair (S.next a)) := fun e => by
      rw [h₃] at e
      rw [← e] at h₃
      exact h₂ h₃
    have hn := h.isNextIn_next (pair (S.next a))
    rwa [← hp _ h₁, hp _ h₄, h₃] at hn
  · change S.side i = u ++ a :: S.next a :: v at hs
    have hit : ∀ m (hm : m < (S.side i).length), M.flip (j ((S.side i)[m])) =
        (⇑(M.rot⁻¹ * M.flip))^[m] (base.1 (disc i)) := fun m hm => by
      have e := List.getElem_of_eq (h.side_eq i) (i := m) (by simpa using hm)
      rw [List.getElem_map] at e
      exact e.trans (List.getElem_iterate ..)
    have e₁ := hit u.length (by simp [hs])
    have e₂ := hit (u.length + 1) (by simp [hs])
    simp only [hs, List.getElem_append_right, le_refl, Nat.sub_self,
      List.getElem_cons_zero] at e₁
    simp only [hs, List.getElem_append_right, Nat.le_add_right,
      Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero] at e₂
    refine ⟨0, ?_, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
    rw [Function.iterate_one, e₂, Function.iterate_succ_apply', ← e₁, Equiv.Perm.mul_apply,
      M.flip_flip]
    exact M.rot.apply_symm_apply _

include hp hp' hS in
/-- The listed sides are at different points. -/
theorem IsBandIn.point_injective {a a' : Rm} (ha : a ∈ l) (ha' : a' ∈ l)
    (e : M.vert (j a') = M.vert (j a)) : a' = a := by
  obtain ⟨h₁, h₂, -⟩ := h.isNextIn_point hp hp' hS ha
  rcases h₁.eq_or_eq h₂ (h.edge_mem a').1 e with e' | e'
  · exact h.cutRim.injective e'
  · by_cases hd : pair (S.next a) = S.next a
    · exact absurd e' (h.side_ne_flip hp' hd)
    · rw [hp _ hd] at e'
      exact absurd (h.cutRim.injective e') (hS.nodup.2 a ha a' ha' hd)

include hp hp' in
/-- A kept side is at none of the points. -/
theorem IsBandIn.kept_ne {b : Rm} (hb : IsKeptSide S pair l b) {a : Rm} (ha : a ∈ l) :
    j b ≠ j a ∧ j b ≠ M.flip (j (S.next a)) := by
  refine ⟨fun e => hb.1 (h.cutRim.injective e ▸ ha), fun e => ?_⟩
  by_cases hd : pair (S.next a) = S.next a
  · exact h.side_ne_flip hp' hd e
  · rw [hp _ hd] at e
    exact hb.2 a ha hd (h.cutRim.injective e)

omit h in
/-- **A run of sides is a path**: from the dart across the first side to the last side. -/
theorem isPathThrough_run {tw : D → D} : ∀ {k : List Rm} {x y : Rm} {z : D},
    (x :: k ++ [y]).IsChain (fun a b => S.next a = b) → M.flip z = j x →
    (∀ a ∈ x :: k, tw (j a) = M.flip (j (S.next a))) →
    IsPathThrough M tw z ((x :: k).map j) (j y) := by
  intro k
  induction k with
  | nil =>
    intro x y z hc hz ht
    simp only [List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton,
      and_true] at hc
    refine ⟨hz, ?_⟩
    show M.flip (tw (j x)) = j y
    rw [ht x List.mem_cons_self, M.flip_flip, hc]
  | cons a k ih =>
    intro x y z hc hz ht
    simp only [List.cons_append, List.isChain_cons_cons] at hc
    refine ⟨hz, ih hc.2 ?_ fun b hb => ht b (List.mem_cons_of_mem _ hb)⟩
    rw [ht x List.mem_cons_self, M.flip_flip, hc.1]

end ShortProofs.TuraevViroExtended
