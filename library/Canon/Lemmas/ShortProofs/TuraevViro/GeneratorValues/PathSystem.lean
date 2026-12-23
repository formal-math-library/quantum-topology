/-
Decompositions made of subdivided paths.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BraidPaths
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChainExists

/-!
# Systems of paths

A decomposition consists of paths of equally many steps when every dart is a step or a reversed
step of one of them in one way and at each inner point the rotation exchanges the two darts of
the path.  The darts at the other points are the first steps and the reversed last steps, the ends
of the paths; reversing and turning leads from one end of a path to the other.

## Main definitions

* `IsPathSystem`: the paths; `IsPathSystem.IsEnd`: the ends; `innerDarts`: the darts at the inner
  points of a path, read back along it.

## Main results

* `IsPathSystem.isEnd_iff`: the ends are the darts at no inner point.
* `IsPathSystem.isPathEnd`: a path leads from one end to the other.
* `IsPathSystem.exists_orientation`: the orientation along the paths.
* `IsPathSystem.innerDarts_reached`: the inner points can be erased along the paths.
* `IsPathSystem.exists_isEnd_face`: every cell has an end.
-/

universe t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open StringNet

variable {D V E F : Type t} [Finite D] {m N : ℕ}

/-- Every dart is a step or a reversed step of one of the paths `p` in one way, and at each inner
point of a path the rotation exchanges its two darts. -/
structure IsPathSystem (M : CombinatorialMapB D V E F) (p : Fin m → Fin (N + 1) → D) : Prop where
  bijective : Function.Bijective fun x : Fin m × Fin (N + 1) × Bool =>
    cond x.2.2 (p x.1 x.2.1) (M.flip (p x.1 x.2.1))
  inner : ∀ i (a : Fin N), M.rot (M.flip (p i a.castSucc)) = p i a.succ ∧
    M.rot (p i a.succ) = M.flip (p i a.castSucc)

/-- The darts back along the path `i` at its inner points. -/
def innerDarts (M : CombinatorialMapB D V E F) (p : Fin m → Fin (N + 1) → D) (i : Fin m) :
    List D :=
  (List.finRange N).map fun a => M.flip (p i a.castSucc)

namespace IsPathSystem

variable {M : CombinatorialMapB D V E F} {p : Fin m → Fin (N + 1) → D}

/-- The first step or the reversed last step of a path. -/
def IsEnd (_ : IsPathSystem M p) (x : D) : Prop :=
  ∃ i, x = p i 0 ∨ x = M.flip (p i (Fin.last N))

variable (h : IsPathSystem M p)

include h

/-- A step is no reversed step. -/
theorem ne_flip {i j : Fin m} {a b : Fin (N + 1)} : p i a ≠ M.flip (p j b) := fun e => by
  have := congrArg (fun z => z.2.2) (h.bijective.1 (a₁ := (i, a, true)) (a₂ := (j, b, false)) e)
  simp at this

/-- A step belongs to one place of one path. -/
theorem eq_of_eq {i j : Fin m} {a b : Fin (N + 1)} (e : p i a = p j b) : i = j ∧ a = b := by
  have := h.bijective.1 (a₁ := (i, a, true)) (a₂ := (j, b, true)) e
  simp only [Prod.mk.injEq, and_true] at this
  exact this

/-- A step or a reversed step. -/
theorem eq_or_flip (x : D) : ∃ i a, x = p i a ∨ x = M.flip (p i a) := by
  obtain ⟨⟨i, a, s⟩, rfl⟩ := h.bijective.2 x
  cases s
  exacts [⟨i, a, Or.inr rfl⟩, ⟨i, a, Or.inl rfl⟩]

/-- **The ends are the darts at no inner point.** -/
theorem isEnd_iff (x : D) :
    h.IsEnd x ↔ ∀ i, ∀ v ∈ innerDarts M p i, x ≠ v ∧ x ≠ M.rot v := by
  simp only [innerDarts, List.mem_map, List.mem_finRange, true_and, forall_exists_index,
    forall_apply_eq_imp_iff, (h.inner _ _).1]
  constructor
  · rintro ⟨j, rfl | rfl⟩ i a
    · exact ⟨h.ne_flip, fun e => Fin.succ_ne_zero a (h.eq_of_eq e).2.symm⟩
    · exact ⟨fun e => (Fin.castSucc_lt_last a).ne' (h.eq_of_eq (M.flip.injective e)).2,
        fun e => h.ne_flip e.symm⟩
  · intro hx
    obtain ⟨i, a, rfl | rfl⟩ := h.eq_or_flip x
    · rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨b, rfl⟩
      · exact ⟨i, Or.inl rfl⟩
      · exact absurd rfl (hx i b).2
    · rcases Fin.eq_castSucc_or_eq_last a with ⟨b, rfl⟩ | rfl
      · exact absurd rfl (hx i b).1
      · exact ⟨i, Or.inr rfl⟩

/-- Reversing and turning leads along a path. -/
theorem iterate_flip_rot (i : Fin m) (a : Fin (N + 1)) :
    (⇑(M.flip * M.rot))^[(a : ℕ)] (M.flip (p i 0)) = M.flip (p i a) := by
  induction a using Fin.induction with
  | zero => rfl
  | succ a ih =>
    rw [Fin.val_succ, ← Fin.val_castSucc, Function.iterate_succ_apply', ih,
      Equiv.Perm.mul_apply, (h.inner i a).1]

/-- **A path leads from one end to the other.** -/
theorem isPathEnd (i : Fin m) {S : List D} (hS : ∀ x ∈ S, h.IsEnd x) :
    IsPathEnd M S (p i 0) (M.flip (p i (Fin.last N))) := by
  refine ⟨N, h.iterate_flip_rot i (Fin.last N), fun n hn hmem => ?_⟩
  have hit := h.iterate_flip_rot i (Fin.castSucc ⟨n, hn⟩)
  rw [Fin.val_castSucc, Fin.val_mk] at hit
  rw [hit] at hmem
  exact ((h.isEnd_iff _).1 (hS _ hmem) i _ (List.mem_map_of_mem (List.mem_finRange _))).1 rfl

/-- Each inner point has valency two. -/
theorem rot_innerDarts {i : Fin m} {v : D} (hv : v ∈ innerDarts M p i) :
    M.rot (M.rot v) = v ∧ M.rot v ≠ v := by
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hv
  rw [(h.inner i a).1, (h.inner i a).2]
  exact ⟨rfl, h.ne_flip⟩

/-- **The orientation along the paths.** -/
theorem exists_orientation : ∃ o : Orientation M,
    (∀ i a, o.1 (p i a) = true) ∧
      ∀ i, ∀ v ∈ innerDarts M p i, o.1 (M.rot v) = !o.1 v := by
  let e := Equiv.ofBijective _ h.bijective
  have he : ∀ i a, e.symm (p i a) = (i, a, true) ∧ e.symm (M.flip (p i a)) = (i, a, false) :=
    fun i a => ⟨e.symm_apply_eq.2 rfl, e.symm_apply_eq.2 rfl⟩
  refine ⟨⟨fun x => (e.symm x).2.2, fun x => ?_⟩, fun i a => by simp [(he i a).1], ?_⟩
  · obtain ⟨i, a, rfl | rfl⟩ := h.eq_or_flip x
    · simp [(he i a).1, (he i a).2]
    · simp [(he i a).1, (he i a).2, M.flip_flip]
  · intro i v hv
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hv
    simp [(h.inner i a).1, (he i a.succ).1, (he i a.castSucc).2]

/-- The inner points of some of the paths are different. -/
theorem nodup_vertices {is : List (Fin m)} (his : is.Nodup) :
    ((is.flatMap (innerDarts M p)).map M.vert).Nodup := by
  have hL : is.flatMap (innerDarts M p) = (is.flatMap fun i => (List.finRange N).map
      fun a => (i, a)).map fun x => M.flip (p x.1 x.2.castSucc) := by
    simp only [List.map_flatMap, List.map_map, Function.comp_def]
    rfl
  rw [hL, List.map_map]
  refine List.Nodup.map_on (fun x _ y _ e => ?_) ?_
  · obtain ⟨n, hn⟩ := ((M.vert_eq_iff _ _).1 e).exists_nat_pow_eq
    have hcl := mem_of_sameCycle (π := M.rot)
      (S := ({M.flip (p x.1 x.2.castSucc), p x.1 x.2.succ} : Set D))
      (by rintro z (rfl | rfl) <;> simp [(h.inner x.1 x.2).1, (h.inner x.1 x.2).2])
      (y := M.flip (p y.1 y.2.castSucc)) ⟨(n : ℤ), by rw [zpow_natCast]; exact hn⟩ (by simp)
    rcases hcl with e | e
    · obtain ⟨e₁, e₂⟩ := h.eq_of_eq (M.flip.injective e)
      exact Prod.ext e₁.symm (Fin.castSucc_inj.1 e₂.symm)
    · exact absurd e.symm h.ne_flip
  · refine List.nodup_flatMap.2 ⟨fun i _ => (List.nodup_finRange N).map fun a b e =>
      (Prod.ext_iff.1 e).2, his.imp fun {i j} hij => ?_⟩
    intro x hx hy
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨b, -, e⟩ := List.mem_map.1 hy
    exact hij (congrArg Prod.fst e).symm

/-- The inner darts of one path are at no inner point of another. -/
theorem ne_innerDarts {i j : Fin m} (hij : i ≠ j) {v : D} (hv : v ∈ innerDarts M p i) :
    ∀ x ∈ [v, M.flip v, M.flip (M.rot v)], ∀ u ∈ innerDarts M p j, x ≠ u ∧ x ≠ M.rot u := by
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hv
  intro x hx u hu
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hu
  rw [(h.inner j b).1]
  rw [(h.inner i a).1, M.flip_flip] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨fun e => hij (h.eq_of_eq (M.flip.injective e)).1, fun e => h.ne_flip e.symm⟩
  · exact ⟨h.ne_flip, fun e => hij (h.eq_of_eq e).1⟩
  · exact ⟨fun e => hij (h.eq_of_eq (M.flip.injective e)).1, fun e => h.ne_flip e.symm⟩

/-- **The inner points of a path are erased along it.**  Reversing an inner dart leads to an end
or to the inner point before it. -/
theorem innerDarts_reached {i : Fin m} {l : List D} {v : D} {r : List D}
    (e : innerDarts M p i = l ++ v :: r) :
    h.IsEnd (M.flip v) ∨ ∃ w ∈ l, M.flip v = M.rot w := by
  obtain ⟨l', r', hl, rfl, hr⟩ := List.map_eq_append_iff.1 e
  obtain ⟨a, f₂, rfl, rfl, -⟩ := List.map_eq_cons_iff.1 hr
  rw [M.flip_flip]
  rcases Fin.eq_zero_or_eq_succ a.castSucc with h0 | ⟨b, hb⟩
  · exact Or.inl ⟨i, Or.inl (congrArg (p i) h0)⟩
  · refine Or.inr ⟨_, List.mem_map_of_mem (a := b) ?_, by rw [hb]; exact ((h.inner i b).1).symm⟩
    have hlt : b < a := by
      have := congrArg Fin.val hb
      simp only [Fin.val_succ, Fin.val_castSucc] at this
      exact Fin.lt_def.2 (by omega)
    have hs := List.pairwise_lt_finRange N
    rw [hl, List.pairwise_append] at hs
    have hb' : b ∈ l' ++ a :: f₂ := hl ▸ List.mem_finRange b
    rcases List.mem_append.1 hb' with h' | h'
    · exact h'
    · rcases List.mem_cons.1 h' with rfl | h'
      · exact absurd hlt (lt_irrefl _)
      · exact absurd hlt ((List.pairwise_cons.1 hs.2.1).1 _ h').not_gt

/-- Along a path the cells on either side stay. -/
theorem face_eq (i : Fin m) (a : Fin (N + 1)) :
    M.face (p i a) = M.face (p i 0) ∧
      M.face (M.flip (p i a)) = M.face (M.flip (p i 0)) := by
  induction a using Fin.induction with
  | zero => exact ⟨rfl, rfl⟩
  | succ a ih =>
    obtain ⟨h₁, h₂⟩ := h.inner i a
    have e₁ : (M.rot⁻¹ * M.flip) (p i a.castSucc) = p i a.succ := by
      rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq, h₂]
    have e₂ : (M.rot⁻¹ * M.flip) (M.flip (p i a.succ)) = M.flip (p i a.castSucc) := by
      rw [Equiv.Perm.mul_apply, M.flip_flip, Equiv.Perm.inv_eq_iff_eq, h₁]
    refine ⟨(e₁ ▸ face_next M (p i a.castSucc)).trans ih.1, ?_⟩
    exact ((e₂ ▸ face_next M (M.flip (p i a.succ))).symm).trans ih.2

/-- **Every cell has an end.** -/
theorem exists_isEnd_face (f : F) : ∃ x, h.IsEnd x ∧ M.face x = f := by
  obtain ⟨x, rfl⟩ := M.face_surjective f
  obtain ⟨i, a, rfl | rfl⟩ := h.eq_or_flip x
  · exact ⟨_, ⟨i, Or.inl rfl⟩, (h.face_eq i a).1.symm⟩
  · exact ⟨_, ⟨i, Or.inr rfl⟩,
      (h.face_eq i (Fin.last N)).2.trans (h.face_eq i a).2.symm⟩

end IsPathSystem

end ShortProofs.TuraevViroExtended
