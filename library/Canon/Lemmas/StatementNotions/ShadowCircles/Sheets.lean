/-
Sheets along the circles of singular edges.
-/
import Canon.Lemmas.StatementNotions.ShadowCircles.Circle
import Canon.Lemmas.StatementNotions.ShadowCircles.CyclicListing

/-!
# Sheets along a circle of singular edges

A triangle at a singular edge goes on along the edge, and round a point of valence two into one
triangle at the other edge.  On a circle of singular edges it comes back to a triangle at the first
edge.  If that is always the same triangle, the three sheets are numbered all round the circle.

## Main definitions

* `StatementNotions.ShadowCircles.SheetStep`: one triangle at a singular edge after another.

## Main results

* `StatementNotions.ShadowCircles.exists_circle`: numbered sheets, if no triangle comes back to
  another one.
-/

open Set

noncomputable section

namespace StatementNotions.ShadowCircles

open Geometry Geometry.SimplicialComplex FurtherTheory.ShadowFrames

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {T : SimplicialComplex ℝ E}

/-- A triangle `w x y` at the singular edge `w x` is followed by itself at the other end of the edge
and by the triangle at another singular edge at `w` that lies in the same corner. -/
inductive SheetStep (T : SimplicialComplex ℝ E) : E × E × E → E × E × E → Prop
  | turn (w x y : E) : SheetStep T (w, x, y) (x, w, y)
  | corner (w x y x' y' : E) (hx : x ≠ x') (h : T.IsSingularEdge w x')
      (hy : T.IsOrderedFace ![w, x', y']) (hc : T.SameCorner w {w, x, y} {w, x', y'}) :
      SheetStep T (w, x, y) (w, x', y')

/-- At a point of valence two every triangle at one singular edge shares a corner with one at the
other. -/
theorem exists_sameCorner (F : T.GermFrame) {w x x' y : E} (hw : (T.branches w).ncard = 2)
    (hx : T.IsSingularEdge w x) (hx' : T.IsSingularEdge w x') (hne : x ≠ x')
    (hy : T.IsOrderedFace ![w, x, y]) :
    ∃ y', T.IsOrderedFace ![w, x', y'] ∧ T.SameCorner w {w, x, y} {w, x', y'} := by
  obtain ⟨hr, hc⟩ := F.pair_spec w hw
  obtain ⟨j, rfl⟩ := ((F.side_spec w x hx).2 y).1 hy
  obtain ⟨p, rfl⟩ := hr.symm.subset (show x ∈ T.branches w from hx)
  obtain ⟨q, rfl⟩ := hr.symm.subset (show x' ∈ T.branches w from hx')
  refine ⟨F.side w (F.pairNumbering w q) j.rev, isOrderedFace_side F hx' _, ?_⟩
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) :=
    (by decide : ∀ p q : Fin 2, p ≠ q → (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0)) p q
      fun e => hne (by rw [e])
  · exact hc j
  · have e := sameCorner_symm (hc j.rev)
    rwa [Fin.rev_rev] at e

/-- **Numbered sheets.**  If along a circle of singular edges without true vertices no triangle
comes back to another one at the same edge, the sheets can be numbered all round. -/
theorem exists_circle (F : T.GermFrame) {K : Set E} (hf : K.Finite) (hK : IsPart T K)
    (h2 : ∀ w ∈ K, (T.branches w).ncard = 2) {a : E} (ha : a ∈ K)
    (hc : ∀ b ∈ K, Relation.ReflTransGen T.IsSingularEdge a b)
    (hs : ∀ w ∈ K, ∀ x y y', T.IsSingularEdge w x → T.IsOrderedFace ![w, x, y] →
      Relation.ReflTransGen (SheetStep T) (w, x, y) (w, x, y') → y = y') :
    ∃ (n : ℕ) (c : Circle T n), range c.point = K := by
  obtain ⟨n, p, hp, rfl, hR⟩ := exists_cyclic_listing (R := T.IsSingularEdge)
    (fun _ _ => isSingularEdge_symm) (fun _ h => h.1 rfl) hf hK h2 ha hc
  let q : ℕ → Fin (n + 3) := Fin.ofNat (n + 3)
  have hq : ∀ m, q (m + 1) = q m + 1 := fun m => by
    ext
    simp [q, Fin.val_add]
  have hne : ∀ m, p (q m) ≠ p (q (m + 1 + 1)) := fun m => hp.ne (by
    rw [hq, hq, add_assoc, Ne, left_eq_add]
    intro h
    have := congrArg Fin.val h
    simp [Fin.val_add, Nat.mod_eq_of_lt] at this)
  have hR' : ∀ m, T.IsSingularEdge (p (q m)) (p (q (m + 1))) := fun m => hq m ▸ hR (q m)
  have turn : ∀ m y, T.IsOrderedFace ![p (q m), p (q (m + 1)), y] →
      T.IsOrderedFace ![p (q (m + 1)), p (q m), y] := fun m y h => by
    rw [isOrderedFace_triple] at h ⊢
    rw [Finset.insert_comm]
    exact ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2⟩
  have next : ∀ m y, ∃ y', T.IsOrderedFace ![p (q m), p (q (m + 1)), y] →
      T.IsOrderedFace ![p (q (m + 1)), p (q (m + 1 + 1)), y'] ∧
        T.SameCorner (p (q (m + 1))) {p (q (m + 1)), p (q m), y}
          {p (q (m + 1)), p (q (m + 1 + 1)), y'} := fun m y => by
    by_cases h : T.IsOrderedFace ![p (q m), p (q (m + 1)), y]
    · obtain ⟨y', hy'⟩ := exists_sameCorner F (h2 _ ⟨_, rfl⟩) (isSingularEdge_symm (hR' m))
        (hR' (m + 1)) (hne m) (turn m y h)
      exact ⟨y', fun _ => hy'⟩
    · exact ⟨y, fun h' => absurd h' h⟩
  choose f hf' using next
  let s : ℕ → Fin 3 → E := fun m j =>
    Nat.rec (F.side (p (q 0)) (p (q 1)) j) (fun m y => f m y) m
  have hs1 : ∀ m j, s (m + 1) j = f m (s m j) := fun _ _ => rfl
  have face : ∀ m j, T.IsOrderedFace ![p (q m), p (q (m + 1)), s m j] := fun m j => by
    induction m with
    | zero => exact isOrderedFace_side F (hR' 0) j
    | succ m ih => exact (hf' m _ ih).1
  have corner : ∀ m j, T.SameCorner (p (q (m + 1))) {p (q (m + 1)), p (q m), s m j}
      {p (q (m + 1)), p (q (m + 1 + 1)), s (m + 1) j} := fun m j => (hf' m _ (face m j)).2
  have inj : ∀ m, Function.Injective (s m) := fun m => by
    induction m with
    | zero => exact (F.side_spec _ _ (hR' 0)).1
    | succ m ih =>
      intro i j hij
      refine ih (sameCorner_unique (hR' (m + 1)) (face (m + 1) i) (isSingularEdge_symm (hR' m))
        (isSingularEdge_symm (hR' m)) (hne m).symm (hne m).symm (turn m _ (face m i))
        (turn m _ (face m j)) (sameCorner_symm (corner m i)) ?_).2
      rw [hij]
      exact sameCorner_symm (corner m j)
  have walk : ∀ m j, Relation.ReflTransGen (SheetStep T) (p (q 0), p (q 1), s 0 j)
      (p (q m), p (q (m + 1)), s m j) := fun m j => by
    induction m with
    | zero => exact .refl
    | succ m ih => exact (ih.tail (.turn _ _ _)).tail (.corner _ _ _ _ _ (hne m) (hR' (m + 1))
        (face (m + 1) j) (corner m j))
  have q0 : q (n + 3) = q 0 := by ext; simp [q]
  have close : s (n + 3) = s 0 := funext fun j => by
    have h := walk (n + 3) j
    rw [hq (n + 3), q0, ← hq 0] at h
    exact (hs _ ⟨_, rfl⟩ _ _ _ (hR' 0) (face 0 j) h).symm
  have hqi : ∀ i : Fin (n + 3), q i.val = i := fun i => by ext; simp [q]
  refine ⟨n, ⟨p, fun i => s i.val, hp, fun i => h2 _ ⟨i, rfl⟩, hR, fun i => inj _, fun i j => ?_,
    fun i j => ?_⟩, rfl⟩
  · have h := face i.val j
    rwa [hq, hqi] at h
  · have h := corner i.val j
    have e : s (i.val + 1) = s (i + 1).val := by
      obtain h | h := Nat.lt_or_ge (i.val + 1) (n + 3)
      · rw [Fin.val_add_one_of_lt' h]
      · obtain rfl : i = Fin.last (n + 2) := Fin.ext (by simp; omega)
        simpa using close
    rwa [e, hq, hq, hqi] at h

end StatementNotions.ShadowCircles

end
