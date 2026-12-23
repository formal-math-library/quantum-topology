import Canon.Lemmas.TuraevViro.GluedFaces
import Mathlib.Data.Sym.Sym2

/-!
# Orientations of the edges and first sides of the 2-cells exist

Faces are glued reversing orientations, so no edge of a combinatorial 3-manifold is glued to
itself reversed. Hence every such manifold has an orientation of its edges, and first sides of its 2-cells that agree across the glued 2-cells.

## Main results

* `TuraevViro.CombinatorialThreeManifold.not_eqvGen_flip`.
* `TuraevViro.CombinatorialThreeManifold.nonempty_edgeOrientation`.
* `TuraevViro.CombinatorialThreeManifold.nonempty_firstSides`.
-/

namespace TuraevViro.CombinatorialThreeManifold

variable (M : CombinatorialThreeManifold)

/-- The flip of a dart in its sphere is an involution. -/
theorem flip_flip' (d : Σ p, M.Dart p) :
    M.toCellGluing.flip (M.toCellGluing.flip d) = d :=
  congrArg (Sigma.mk d.1) ((M.sphere d.1).flip_flip d.2)

/-- **No edge is glued to itself reversed**: faces are glued reversing orientations, so the
oriented edges glued along a chain of sides never close up on the reversed one. -/
theorem not_eqvGen_flip (d : Σ p, M.Dart p) :
    ¬ Relation.EqvGen M.toCellGluing.SameDirection d (M.toCellGluing.flip d) := by
  let φ : (Σ p, M.Dart p) → Σ p, M.Dart p := fun x => M.toCellGluing.flip (M.glue x)
  have hφ : Function.Injective φ := M.toCellGluing.flip.injective.comp M.glue.injective
  let P : ℕ → (Σ p, M.Dart p) → (Σ p, M.Dart p) → Prop := fun n x y =>
    φ^[n] x = y ∧ ∀ i < n, M.toCellGluing.IsInterior (φ^[i] x)
  have hadd : ∀ {n m x y z}, P n x y → P m y z → P (m + n) x z := fun {n m x y z} h h' => by
    refine ⟨by rw [Function.iterate_add_apply, h.1, h'.1], fun i hi => ?_⟩
    by_cases hn : i < n
    · exact h.2 i hn
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + n := ⟨i - n, by omega⟩
      rw [Function.iterate_add_apply, h.1]
      exact h'.2 j (by omega)
  have hsame : ∀ {n m x y z}, n ≤ m → P n x y → P m x z → P (m - n) y z :=
    fun {n m x y z} hnm h h' => by
      refine ⟨by rw [← h.1, ← Function.iterate_add_apply, Nat.sub_add_cancel hnm, h'.1],
        fun i hi => ?_⟩
      rw [← h.1, ← Function.iterate_add_apply]
      exact h'.2 _ (by omega)
  have hend : ∀ {n m x y z}, n ≤ m → P n x z → P m y z → P (m - n) y x :=
    fun {n m x y z} hnm h h' => by
      refine ⟨hφ.iterate n ?_, fun i hi => h'.2 i (by omega)⟩
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hnm, h'.1, h.1]
  let R : (Σ p, M.Dart p) → (Σ p, M.Dart p) → Prop := fun x y => ∃ n, P n x y ∨ P n y x
  have htrans : ∀ {x y z}, R x y → R y z → R x z := by
    rintro x y z ⟨n, h | h⟩ ⟨m, h' | h'⟩
    · exact ⟨m + n, .inl (hadd h h')⟩
    · rcases Nat.le_total n m with hnm | hnm
      · exact ⟨m - n, .inr (hend hnm h h')⟩
      · exact ⟨n - m, .inl (hend hnm h' h)⟩
    · rcases Nat.le_total n m with hnm | hnm
      · exact ⟨m - n, .inl (hsame hnm h h')⟩
      · exact ⟨n - m, .inr (hsame hnm h' h)⟩
    · exact ⟨n + m, .inr (hadd h' h)⟩
  have key : ∀ n x, ¬ P n x (M.toCellGluing.flip x) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hx
      match n, hx with
      | 0, hx =>
        exact (M.sphere x.1).flip_ne x.2
          (eq_of_heq (Sigma.mk.injEq .. ▸ (hx.1 : x = M.toCellGluing.flip x)).2).symm
      | 1, hx => exact hx.2 0 Nat.one_pos (M.toCellGluing.flip.injective hx.1)
      | k + 2, hx =>
        have h1 : M.glue (φ^[k + 1] x) = x :=
          M.toCellGluing.flip.injective ((Function.iterate_succ_apply' φ (k + 1) x).symm.trans hx.1)
        have h2 : φ^[k + 1] x = M.glue x :=
          (M.glue_glue _).symm.trans (congrArg M.glue h1)
        refine ih k (by omega) (φ x) ⟨?_, fun i hi => hx.2 (i + 1) (by omega)⟩
        change φ^[k] (φ x) = M.toCellGluing.flip (M.toCellGluing.flip (M.glue x))
        rw [M.flip_flip', ← h2]
        rfl
  intro h
  have hR : ∀ {x y}, Relation.EqvGen M.toCellGluing.SameDirection x y → R x y := by
    intro x y h
    induction h with
    | rel x y h => exact ⟨1, .inl ⟨h.2.symm, fun i hi => by rw [Nat.lt_one_iff.1 hi]; exact h.1⟩⟩
    | refl x => exact ⟨0, .inl ⟨rfl, fun i hi => absurd hi i.not_lt_zero⟩⟩
    | symm _ _ _ ih => exact ih.imp fun n => Or.symm
    | trans _ _ _ _ _ ih ih' => exact htrans ih ih'
  obtain ⟨n, h | h⟩ := hR h
  · exact key n d h
  · refine key n (M.toCellGluing.flip d) ?_
    rw [M.flip_flip']
    exact h

/-- An orientation of the edges exists. -/
theorem nonempty_edgeOrientation : Nonempty M.EdgeOrientation := by
  classical
  let cl : (Σ p, M.Dart p) → M.toCellGluing.OrientedEdge := Quot.mk _
  let τ : M.toCellGluing.OrientedEdge → M.toCellGluing.OrientedEdge :=
    Quot.lift (fun d => cl (M.toCellGluing.flip d)) (by
      rintro d _ ⟨hd, rfl⟩
      refine (Quot.sound (r := M.toCellGluing.SameDirection) ⟨?_, ?_⟩).symm
      · rw [M.flip_flip', CellGluing.IsInterior, M.glue_glue]
        exact Ne.symm hd
      · rw [M.flip_flip', M.glue_glue])
  have hne : ∀ d, cl d ≠ cl (M.toCellGluing.flip d) := fun d h =>
    M.not_eqvGen_flip d (Quot.eqvGen_exact h)
  let o : (Σ p, M.Dart p) → Bool := fun d =>
    decide ((s(cl d, cl (M.toCellGluing.flip d))).out.1 = cl d)
  have hflip : ∀ d, o (M.toCellGluing.flip d) = !o d := fun d => by
    have hs : s(cl (M.toCellGluing.flip d), cl d) = s(cl d, cl (M.toCellGluing.flip d)) :=
      Sym2.eq_swap
    simp only [o, M.flip_flip', hs]
    rcases Sym2.mem_iff.1 (Sym2.out_fst_mem s(cl d, cl (M.toCellGluing.flip d))) with h | h <;>
      simp [h, hne d, (hne d).symm]
  refine ⟨⟨o, hflip, fun d hd => ?_⟩⟩
  have hc : cl (M.toCellGluing.flip (M.glue d)) = cl d :=
    (Quot.sound (r := M.toCellGluing.SameDirection) ⟨hd, rfl⟩).symm
  have hτ : cl (M.toCellGluing.flip (M.toCellGluing.flip (M.glue d))) =
      cl (M.toCellGluing.flip d) := congrArg τ hc
  have : o (M.toCellGluing.flip (M.glue d)) = o d := by simp only [o, hc, hτ]
  rw [← this, hflip, Bool.not_not]

/-- First sides of the 2-cells exist. -/
theorem nonempty_firstSides : Nonempty M.FirstSides := by
  classical
  have hc : ∀ i : Σ p, M.Face p, ∃ d, M.toCellGluing.faceOf d = i := fun i => by
    obtain ⟨x, hx⟩ := (M.sphere i.1).face_surjective i.2
    exact ⟨⟨i.1, x⟩, congrArg (Sigma.mk i.1) hx⟩
  choose c hc using hc
  let σ : (Σ p, M.Face p) → Σ p, M.Face p := fun i => M.toCellGluing.faceOf (M.glue (c i))
  have hσd : ∀ d, σ (M.toCellGluing.faceOf d) = M.toCellGluing.faceOf (M.glue d) := fun d =>
    M.faceOf_glue_congr (hc _)
  have hσ : ∀ i, σ (σ i) = i := fun i => by
    rw [hσd, M.glue_glue, hc]
  have hint : ∀ i, σ i ≠ i → M.toCellGluing.IsInterior (c i) := fun i h h' => h (by
    simp only [σ, h', hc])
  let t : (Σ p, M.Face p) → Σ p, M.Dart p := fun i =>
    if (s(i, σ i)).out.1 = i then c i else M.glue (M.toCellGluing.step.symm (c (σ i)))
  have ht : ∀ i, M.toCellGluing.faceOf (t i) = i := fun i => by
    by_cases h : (s(i, σ i)).out.1 = i
    · simp [t, h, hc]
    · simp only [t, if_neg h]
      rw [← hσd, ← M.faceOf_step (M.toCellGluing.step.symm _), Equiv.apply_symm_apply, hc, hσ]
  have hex : ∀ i : Σ p, M.Face p, ∃ x : M.Dart i.1, t i = ⟨i.1, x⟩ ∧
      (M.sphere i.1).face x = i.2 := by
    intro i
    have h := ht i
    revert h
    generalize t i = d
    rintro rfl
    exact ⟨d.2, rfl, rfl⟩
  choose x hx hxf using hex
  refine ⟨⟨fun p => ⟨fun f => x ⟨p, f⟩, fun f => hxf ⟨p, f⟩⟩, fun p f q d hd hg => ?_⟩⟩
  have hi : t ⟨p, f⟩ = ⟨p, x ⟨p, f⟩⟩ := hx _
  rw [← hi] at hd
  replace hg : M.glue (M.toCellGluing.step.symm (t ⟨p, f⟩)) = ⟨q, d⟩ := by rw [hi]; exact hg
  have hj : (⟨q, (M.sphere q).face d⟩ : Σ p, M.Face p) = σ ⟨p, f⟩ := by
    change M.toCellGluing.faceOf ⟨q, d⟩ = _
    rw [← hg, ← hσd, ← M.faceOf_step (M.toCellGluing.step.symm _), Equiv.apply_symm_apply, ht]
  refine eq_of_heq (Sigma.mk.injEq .. ▸ ((hx ⟨q, (M.sphere q).face d⟩).symm.trans ?_)).2
  rw [hj, ← hg]
  generalize (⟨p, f⟩ : Σ p, M.Face p) = i at hd ⊢
  have hne : σ i ≠ i := fun h => by
    refine M.faceOf_glue_ne (t i) hd ?_
    rw [← hσd, ht, h]
  have hout : (s(σ i, σ (σ i))).out.1 = (s(i, σ i)).out.1 := by
    rw [hσ, Sym2.eq_swap]
  rcases Sym2.mem_iff.1 (Sym2.out_fst_mem s(i, σ i)) with h | h
  · have h' : (s(σ i, σ (σ i))).out.1 ≠ σ i := by rw [hout, h]; exact Ne.symm hne
    simp only [t, if_pos h, if_neg h', hσ]
  · have h' : (s(i, σ i)).out.1 ≠ i := by rw [h]; exact hne
    have h'' : (s(σ i, σ (σ i))).out.1 = σ i := by rw [hout, h]
    simp only [t, if_pos h'', if_neg h']
    have hd' : M.toCellGluing.IsInterior (c (σ i)) := hint _ (by rw [hσ]; exact Ne.symm hne)
    rw [M.glue_step_symm hd', Equiv.symm_apply_apply, M.glue_glue]

end TuraevViro.CombinatorialThreeManifold
