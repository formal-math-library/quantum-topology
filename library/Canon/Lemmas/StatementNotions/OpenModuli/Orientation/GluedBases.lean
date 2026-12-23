/-
Values of glued orientations at bases adapted to the exact sequence of a glued pair of spaces.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.DetGluing
import Canon.StatementNotions.OpenModuli.GluingSequence

/-!
# Bases adapted to the exact sequence of a glued pair of spaces

## Main statements

* `StatementNotions.OpenModuli.IsPairGluing.apply_eq_of_isGlued`: the value of a glued orientation at
  adapted bases.
* `StatementNotions.OpenModuli.IsPairGluing.exists_isAdapted`: adapted bases exist.
-/

open AlgebraicTopology Set Function DetCohomology Module

universe u

namespace StatementNotions.OpenModuli.IsPairGluing

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {A : Set X} {B : Set Y} {C : Set Z} {i : C(X, Z)} {j : C(Y, Z)}

theorem bijective_map_left (h : IsPairGluing A B C i j) :
    ∀ n < 2, Bijective (relativeCohomology.map ℤ ℤ n i h.mapsTo_left) :=
  bijective_map_of_isQuis (isQuis_of_bijective h.bijective_left₀ h.bijective_left₁)

theorem bijective_map_toUnion (h : IsPairGluing A B C i j) :
    ∀ n < 2, Bijective (relativeCohomology.map ℤ ℤ n (toUnion C j) h.mapsTo_toUnion) :=
  bijective_map_of_isQuis (isQuis_of_bijective h.bijective_right₀ h.bijective_right₁)

theorem map_toUnion_map (h : IsPairGluing A B C i j) (n : ℕ) (c : relativeCohomology ℤ Z ℤ C n) :
    relativeCohomology.map ℤ ℤ n (toUnion C j) h.mapsTo_toUnion
      (relativeCohomology.map ℤ ℤ n ((ContinuousMap.id Z).restrict (C ∪ range j))
        (mapsTo_preimage _ _) c) = relativeCohomology.map ℤ ℤ n j h.mapsTo_right c :=
  relativeCohomology.map_map ℤ ℤ n ((ContinuousMap.id Z).restrict (C ∪ range j)) (toUnion C j)
    _ _ c h.mapsTo_right

/-- The value of a glued orientation at adapted bases. -/
theorem apply_eq_of_isGlued (h : IsPairGluing A B C i j) {o : PairOrientation A}
    {o' : PairOrientation B} {o'' : PairOrientation C} (a : Res (relCoboundary A))
    (b : Res (relCoboundary B)) (c : Res (relCoboundary C))
    (H : PairOrientation.IsGlued i j o o' o'') {p q r t e : ℕ} {x x' y y' z z'}
    (hx : IsAdapted (A := A) (B := B) (C := C) i j p q r t e x x' y y' z z') :
    o''.1 _ _ z z' = (-1) ^ (t * (q + e)) * o.1 _ _ x x' * o'.1 _ _ y y' := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hx
  obtain ⟨g, P, P', hg, ⟨hl, hl', rfl⟩, ⟨hr, hr', rfl⟩, H⟩ := H
  obtain rfl : g = toUnion C j := ContinuousMap.ext fun y => Subtype.ext (hg y)
  obtain ⟨a⟩ := nonempty_res_of_bijective h.bijective_left₀ h.bijective_left₁ a
  obtain ⟨b⟩ := nonempty_res_of_bijective h.bijective_right₀ h.bijective_right₁ b
  obtain ⟨P, rfl⟩ := Orientation.exists_toPair_eq a P
  obtain ⟨P', rfl⟩ := Orientation.exists_toPair_eq b P'
  obtain ⟨Q, rfl⟩ := Orientation.exists_toPair_eq c o''
  refine toPair_eq_of_isProduct h.isShortExact_triple
    ((isProduct_toPair_iff h.isShortExact_triple).1 H) (fun k => ?_) (fun k => ?_) (fun k => ?_)
    (fun k => ?_) fun k => ?_
  · obtain ⟨_, w, hw, hz⟩ := h₁ k
    rw [Basis.map_apply, ← hw]
    exact (congrArg _ (LinearEquiv.ofBijective_symm_apply_apply _ _)).trans hz
  · obtain ⟨_, hz⟩ := h₂ k
    rw [Basis.map_apply]
    exact (LinearEquiv.eq_symm_apply _).2 ((h.map_toUnion_map 0 _).trans hz)
  · obtain ⟨g', _, _, w, hg, hw, hx⟩ := h₃ k
    obtain rfl : g' = toUnion C j := ContinuousMap.ext fun y => Subtype.ext (hg y)
    rw [Basis.map_apply, Basis.map_apply, LinearEquiv.eq_symm_apply, ← hw, ← hx]
    exact congrArg (fun w => relativeCohomology.map ℤ ℤ 1 i h.mapsTo_left
      (relativeCohomology.connecting ℤ ℤ _ _ 0 w)) (LinearEquiv.ofBijective_symm_apply_apply _ _)
  · obtain ⟨_, w, hw, hz⟩ := h₄ k
    rw [Basis.map_apply, ← hw]
    exact (congrArg _ (LinearEquiv.ofBijective_symm_apply_apply _ _)).trans hz
  · obtain ⟨_, hz⟩ := h₅ k
    rw [Basis.map_apply]
    exact (LinearEquiv.eq_symm_apply _).2 ((h.map_toUnion_map 1 _).trans hz)

/-- The exact sequence of a glued pair of spaces has adapted bases. -/
theorem exists_isAdapted (h : IsPairGluing A B C i j) (a : Res (relCoboundary A))
    (b : Res (relCoboundary B)) (c : Res (relCoboundary C)) : ∃ p q r t e x x' y y' z z',
      IsAdapted (A := A) (B := B) (C := C) i j p q r t e x x' y y' z z' := by
  obtain ⟨a⟩ := nonempty_res_of_bijective h.bijective_left₀ h.bijective_left₁ a
  obtain ⟨b⟩ := nonempty_res_of_bijective h.bijective_right₀ h.bijective_right₁ b
  obtain ⟨p, q, r, t, e, x, x', y, y', z, z', h₁, h₂, h₃, h₄, h₅⟩ :=
    exists_bases_of_triple h.isShortExact_triple a b c
  have hl := h.bijective_map_left
  have hr := h.bijective_map_toUnion
  refine ⟨p, q, r, t, e, x.map (.ofBijective _ (hl 0 two_pos)),
    x'.map (.ofBijective _ (hl 1 one_lt_two)), y.map (.ofBijective _ (hr 0 two_pos)),
    y'.map (.ofBijective _ (hr 1 one_lt_two)), z, z', fun k => ⟨_, x k, rfl, h₁ k⟩,
    fun k => ⟨h.mapsTo_right, ?_⟩, fun k => ⟨toUnion C j, h.mapsTo_left, _, y (k.castAdd q),
      fun _ => rfl, rfl, ?_⟩, fun k => ⟨_, x' (k.natAdd r), rfl, h₄ k⟩,
    fun k => ⟨h.mapsTo_right, ?_⟩⟩
  · exact (h.map_toUnion_map 0 _).symm.trans (congrArg _ (h₂ k))
  · exact congrArg _ (h₃ k)
  · exact (h.map_toUnion_map 1 _).symm.trans (congrArg _ (h₅ k))

end StatementNotions.OpenModuli.IsPairGluing
