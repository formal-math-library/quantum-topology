/-
The connected sum of two spheres along a face of each.
-/
import Canon.Lemmas.StringNet.GraphBimodule
import Canon.Lemmas.StringNet.Mirror

/-!
# Connected sums of combinatorial maps

Two closed surfaces are cut open along a face each and glued along the boundaries of these faces.

## Main definitions

* `CombinatorialMapB.IsFaceSum`: a combinatorial map is that of a connected sum.

## Main results

* `CombinatorialMapB.IsFaceSum.map_walk_left`, `map_walk_right`: the other faces are kept.
-/

universe t

namespace StringNet

open Function

/-- The walk around a face is carried to a walk around a face. -/
theorem map_walk_of_step {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
    {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {κ : D' → D} {x : D'}
    (hs : ∀ y, M'.face y = M'.face x → κ ((M'.rot⁻¹ * M'.flip) y) = (M.rot⁻¹ * M.flip) (κ y))
    (hi : Set.InjOn κ {y | M'.face y = M'.face x}) : (walk M' x).map κ = walk M (κ x) := by
  have hf (n : ℕ) : M'.face ((M'.rot⁻¹ * M'.flip)^[n] x) = M'.face x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply', ← ih]
      exact (M'.face_eq_iff _ _).2 ⟨-1, by simp⟩
  have hk (n : ℕ) : κ ((M'.rot⁻¹ * M'.flip)^[n] x) = (M.rot⁻¹ * M.flip)^[n] (κ x) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', hs _ (hf n), ih, iterate_succ_apply']
  have hp : minimalPeriod (M'.rot⁻¹ * M'.flip) x = minimalPeriod (M.rot⁻¹ * M.flip) (κ x) :=
    minimalPeriod_eq_minimalPeriod_iff.2 fun n => by
      rw [IsPeriodicPt, IsFixedPt, IsPeriodicPt, IsFixedPt, ← hk, hi.eq_iff (hf n) rfl]
  rw [walk, walk, hp, ← List.range_map_iterate, ← List.range_map_iterate, List.map_map]
  exact List.map_congr_left fun k _ => hk k

end StringNet

namespace CombinatorialMapB

open StringNet

/-- A face with the opposite orientation has the other darts of its sides. -/
theorem face_mirror_rot {D V E F : Type*} [Finite D] (M : CombinatorialMapB D V E F) (x : D) :
    M.mirror.face (M.rot x) = M.face x := by
  change M.face (M.flip (M.rot x)) = M.face x
  rw [M.face_flip_eq, M.rot.symm_apply_apply]

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ D V E F : Type t} [Finite D₁] [Finite D₂] [Finite D]

/-- The surface of `R` is the connected sum of the surfaces of `P` and `Q` along the faces of the
darts `c₁` and `c₂`: its faces are the other faces of `P` and `Q`, and the sides of the two removed
faces are sides of the faces behind them.  The sides of the first face, from `c₁` onwards, are the
other sides of the second face, read backwards. -/
structure IsFaceSum (P : CombinatorialMapB D₁ V₁ E₁ F₁) (Q : CombinatorialMapB D₂ V₂ E₂ F₂)
    (R : CombinatorialMapB D V E F) (κ₁ : D₁ → D) (κ₂ : D₂ → D) (c₁ : D₁) (c₂ : D₂) : Prop where
  flip_left : ∀ x, κ₁ (P.flip x) = R.flip (κ₁ x)
  flip_right : ∀ x, κ₂ (Q.flip x) = R.flip (κ₂ x)
  step_left : ∀ x, P.face x ≠ P.face c₁ →
    κ₁ ((P.rot⁻¹ * P.flip) x) = (R.rot⁻¹ * R.flip) (κ₁ x)
  step_right : ∀ x, Q.face x ≠ Q.face c₂ →
    κ₂ ((Q.rot⁻¹ * Q.flip) x) = (R.rot⁻¹ * R.flip) (κ₂ x)
  bijOn : Set.BijOn (Sum.elim κ₁ κ₂)
    {x | Sum.elim (fun x => P.face x ≠ P.face c₁) (fun x => Q.face x ≠ Q.face c₂) x} Set.univ
  map_walk_rim : (walk P c₁).map κ₁ = ((walk Q c₂).reverse.map Q.flip).map κ₂

namespace IsFaceSum

variable {P : CombinatorialMapB D₁ V₁ E₁ F₁} {Q : CombinatorialMapB D₂ V₂ E₂ F₂}
  {R : CombinatorialMapB D V E F} {κ₁ : D₁ → D} {κ₂ : D₂ → D} {c₁ : D₁} {c₂ : D₂}
  (h : P.IsFaceSum Q R κ₁ κ₂ c₁ c₂)
include h

theorem injOn_left : Set.InjOn κ₁ {x | P.face x ≠ P.face c₁} := fun x hx y hy e =>
  Sum.inl_injective (h.bijOn.injOn (x₁ := .inl x) (x₂ := .inl y) hx hy e)

theorem injOn_right : Set.InjOn κ₂ {x | Q.face x ≠ Q.face c₂} := fun x hx y hy e =>
  Sum.inr_injective (h.bijOn.injOn (x₁ := .inr x) (x₂ := .inr y) hx hy e)

/-- The other faces of the first surface are kept. -/
theorem map_walk_left {x : D₁} (hx : P.face x ≠ P.face c₁) :
    (walk P x).map κ₁ = walk R (κ₁ x) :=
  map_walk_of_step (fun y hy => h.step_left y (hy.trans_ne hx))
    (h.injOn_left.mono fun _ hy => hy.trans_ne hx)

/-- The other faces of the second surface are kept. -/
theorem map_walk_right {x : D₂} (hx : Q.face x ≠ Q.face c₂) :
    (walk Q x).map κ₂ = walk R (κ₂ x) :=
  map_walk_of_step (fun y hy => h.step_right y (hy.trans_ne hx))
    (h.injOn_right.mono fun _ hy => hy.trans_ne hx)

/-- Different faces of the first surface stay different. -/
theorem face_left_eq_iff {x y : D₁} (hx : P.face x ≠ P.face c₁) (hy : P.face y ≠ P.face c₁) :
    R.face (κ₁ x) = R.face (κ₁ y) ↔ P.face x = P.face y := by
  rw [← mem_walk_iff R, ← h.map_walk_left hy, ← mem_walk_iff P, List.mem_map]
  refine ⟨fun ⟨z, hz, e⟩ => ?_, fun hx => ⟨x, hx, rfl⟩⟩
  rwa [← h.injOn_left (((mem_walk_iff P _ _).1 hz).trans_ne hy) hx e]

/-- Different faces of the second surface stay different. -/
theorem face_right_eq_iff {x y : D₂} (hx : Q.face x ≠ Q.face c₂) (hy : Q.face y ≠ Q.face c₂) :
    R.face (κ₂ x) = R.face (κ₂ y) ↔ Q.face x = Q.face y := by
  rw [← mem_walk_iff R, ← h.map_walk_right hy, ← mem_walk_iff Q, List.mem_map]
  refine ⟨fun ⟨z, hz, e⟩ => ?_, fun hx => ⟨x, hx, rfl⟩⟩
  rwa [← h.injOn_right (((mem_walk_iff Q _ _).1 hz).trans_ne hy) hx e]

/-- The faces of the two surfaces are different faces of the sum. -/
theorem face_left_ne_face_right {x : D₁} {y : D₂} (hx : P.face x ≠ P.face c₁)
    (hy : Q.face y ≠ Q.face c₂) : R.face (κ₁ x) ≠ R.face (κ₂ y) := by
  rw [Ne, ← mem_walk_iff R, ← h.map_walk_right hy, List.mem_map]
  rintro ⟨z, hz, e⟩
  exact Sum.inr_ne_inl (h.bijOn.injOn (x₁ := .inr z) (x₂ := .inl x)
    (((mem_walk_iff Q _ _).1 hz).trans_ne hy) hx e)

/-- Every face of the sum is one of the first or of the second surface. -/
theorem exists_face (f : F) : (∃ x, P.face x ≠ P.face c₁ ∧ R.face (κ₁ x) = f) ∨
    ∃ y, Q.face y ≠ Q.face c₂ ∧ R.face (κ₂ y) = f := by
  obtain ⟨d, rfl⟩ := R.face_surjective f
  obtain ⟨x | y, hx, rfl⟩ := h.bijOn.surjOn (Set.mem_univ d)
  · exact .inl ⟨x, hx, rfl⟩
  · exact .inr ⟨y, hx, rfl⟩

/-- Lists of all faces of the two surfaces but the removed ones give a list of all faces of the
sum. -/
theorem nodup_faces {b₁ : F₁ → D₁} (hb₁ : ∀ f, P.face (b₁ f) = f) {b₂ : F₂ → D₂}
    (hb₂ : ∀ f, Q.face (b₂ f) = f) {l₁ : List F₁} {l₂ : List F₂} (hn₁ : l₁.Nodup) (hn₂ : l₂.Nodup)
    (h₁ : ∀ f, f ∈ l₁ ↔ f ≠ P.face c₁) (h₂ : ∀ f, f ∈ l₂ ↔ f ≠ Q.face c₂) :
    ((l₂.map fun f => R.face (κ₂ (b₂ f))) ++ l₁.map fun f => R.face (κ₁ (b₁ f))).Nodup ∧
      ∀ f, f ∈ (l₂.map fun f => R.face (κ₂ (b₂ f))) ++ l₁.map fun f => R.face (κ₁ (b₁ f)) := by
  have h₁' {f : F₁} (hf : f ∈ l₁) : P.face (b₁ f) ≠ P.face c₁ := (hb₁ f).trans_ne ((h₁ f).1 hf)
  have h₂' {f : F₂} (hf : f ∈ l₂) : Q.face (b₂ f) ≠ Q.face c₂ := (hb₂ f).trans_ne ((h₂ f).1 hf)
  refine ⟨List.nodup_append'.2 ⟨hn₂.map_on fun f hf g hg e => ?_, hn₁.map_on fun f hf g hg e => ?_,
    fun f hf hf' => ?_⟩, fun f => List.mem_append.2 ?_⟩
  · rw [← hb₂ f, ← hb₂ g, (h.face_right_eq_iff (h₂' hf) (h₂' hg)).1 e]
  · rw [← hb₁ f, ← hb₁ g, (h.face_left_eq_iff (h₁' hf) (h₁' hg)).1 e]
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
    obtain ⟨g', hg', e⟩ := List.mem_map.1 hf'
    exact h.face_left_ne_face_right (h₁' hg') (h₂' hg) e
  · obtain ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩ := h.exists_face f
    · exact .inr (List.mem_map.2 ⟨P.face x, (h₁ _).2 hx,
        (h.face_left_eq_iff (by rwa [hb₁]) hx).2 (hb₁ _)⟩)
    · exact .inl (List.mem_map.2 ⟨Q.face y, (h₂ _).2 hy,
        (h.face_right_eq_iff (by rwa [hb₂]) hy).2 (hb₂ _)⟩)

omit h in
/-- The rotation at a vertex in terms of the steps around a face. -/
theorem rot_of_step {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
    {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {κ : D' → D} {x : D'}
    (hf : ∀ x, κ (M'.flip x) = M.flip (κ x))
    (hs : ∀ y, M'.face y = M'.face x → κ ((M'.rot⁻¹ * M'.flip) y) = (M.rot⁻¹ * M.flip) (κ y)) :
    κ (M'.rot x) = M.rot (κ x) := by
  obtain ⟨y, rfl⟩ := (M'.rot⁻¹ * M'.flip).surjective x
  rw [hs y ((M'.face_eq_iff _ _).2 ⟨1, by simp⟩), rot_step, rot_step, hf]

/-- The connected sum of the surfaces with the opposite orientations. -/
theorem mirror : P.mirror.IsFaceSum Q.mirror R.mirror κ₁ κ₂ (P.rot c₁) (Q.rot c₂) := by
  have hP := P.face_mirror_rot c₁
  have hQ := Q.face_mirror_rot c₂
  refine ⟨h.flip_left, h.flip_right, fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · replace hx : P.face (P.flip x) ≠ P.face c₁ := hP ▸ hx
    change κ₁ (P.rot (P.flip x)) = R.rot (R.flip (κ₁ x))
    rw [rot_of_step h.flip_left fun y hy => h.step_left y (hy.trans_ne hx), h.flip_left]
  · replace hx : Q.face (Q.flip x) ≠ Q.face c₂ := hQ ▸ hx
    change κ₂ (Q.rot (Q.flip x)) = R.rot (R.flip (κ₂ x))
    rw [rot_of_step h.flip_right fun y hy => h.step_right y (hy.trans_ne hx), h.flip_right]
  · have hτ (x : D₁ ⊕ D₂) : Sum.elim κ₁ κ₂ (x.map P.flip Q.flip) = R.flip (Sum.elim κ₁ κ₂ x) :=
      x.rec h.flip_left h.flip_right
    have hS (x : D₁ ⊕ D₂) : Sum.elim (fun x => P.mirror.face x ≠ P.mirror.face (P.rot c₁))
        (fun x => Q.mirror.face x ≠ Q.mirror.face (Q.rot c₂)) x ↔
          Sum.elim (fun x => P.face x ≠ P.face c₁) (fun x => Q.face x ≠ Q.face c₂)
            (x.map P.flip Q.flip) := by
      rw [hP, hQ]
      cases x <;> rfl
    have hττ (x : D₁ ⊕ D₂) : (x.map P.flip Q.flip).map P.flip Q.flip = x := by
      cases x <;> simp [P.flip_flip, Q.flip_flip]
    refine ⟨fun _ _ => Set.mem_univ _, fun x hx y hy e => ?_, fun d _ => ?_⟩
    · rw [← hττ x, ← hττ y, h.bijOn.injOn ((hS x).1 hx) ((hS y).1 hy) (by rw [hτ, hτ, e])]
    · obtain ⟨x, hx, hd⟩ := h.bijOn.surjOn (Set.mem_univ (R.flip d))
      exact ⟨x.map P.flip Q.flip, (hS _).2 (by rwa [hττ]), by rw [hτ, hd, R.flip_flip]⟩
  · have h₁ : ((walk P c₁).map P.flip).map κ₁ = (walk Q c₂).reverse.map κ₂ := by
      have h₂ := congrArg (List.map R.flip) h.map_walk_rim
      simp only [List.map_map] at h₂ ⊢
      refine Eq.trans ?_ (h₂.trans ?_)
      · exact List.map_congr_left fun x _ => h.flip_left x
      · exact List.map_congr_left fun x _ => by simp [h.flip_right, R.flip_flip]
    rw [walk_mirror_rot P (M' := P.mirror) rfl rfl, walk_mirror_rot Q (M' := Q.mirror) rfl rfl]
    have h₂ := congrArg List.reverse h₁
    simp only [← List.map_reverse, List.reverse_reverse] at h₂ ⊢
    rw [h₂]
    simp only [List.map_map]
    exact List.map_congr_left fun x _ => congrArg κ₂ (Q.flip_flip x).symm

end IsFaceSum

end CombinatorialMapB
