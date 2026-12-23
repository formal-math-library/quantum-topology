import Canon.Lemmas.Tangle.SubtangleParts
import Canon.Lemmas.Tangle.Ribbon.StackingTangles
import Canon.Lemmas.Tangle.Ribbon.TwistClass

/-!
# The factors of a tensor product of classes as subtangles

A framed tangle that belongs to a tensor product of two classes without closed components falls
into two subtangles, one of each class: the arcs that end among the first letters of the words of
the two lines, and the others.

* `TangleB.FramedHom.IsClassOf.parts_of_tensor`: the two subtangles.
-/

open Set Published2

namespace TangleB.FramedHom

/-- Framed tangles without components form the unit class. -/
theorem isClassOf_strands_nil (E : FramedTangleB 0 0) : (strands []).IsClassOf E :=
  (isClassOf_mk _ _ : (strands []).IsClassOf (FramedTangleB.strands [])).of_freeEndIsotopic <| by
    have hw := div_pos E.width_pos (FramedTangleB.strands []).width_pos
    have hh := div_pos E.height_pos (FramedTangleB.strands []).height_pos
    refine ⟨E, ⟨_, _, ⟨FramedTangleB.isIncrDiffeo_const_mul hw,
      FramedTangleB.isIncrDiffeo_const_mul hh, mul_zero _,
      div_mul_cancel₀ _ (FramedTangleB.strands []).width_pos.ne', mul_zero _,
      div_mul_cancel₀ _ (FramedTangleB.strands []).height_pos.ne', fun i => i.elim0,
      fun j => j.elim0⟩, fun i => i.elim0, fun j => j.elim0⟩, fun _ => E, ?_, ?_, ?_⟩
    · exact ⟨⟨fun _ => rfl, fun _ => rfl, fun i => i.elim0, fun j => j.elim0⟩, fun i => i.elim0,
        fun j => j.elim0⟩
    · exact FramedTangleB.IsReparam.refl _
    · exact FramedTangleB.IsReparam.refl _

/-- Classes that are equal up to equalities of words have the same members. -/
theorem isClassOf_of_heq {a c : ℕ} {T : FramedTangleB a c} {u v u' v' : List Bool}
    {f : FramedHom u v} {f' : FramedHom u' v'} (hu : u' = u) (hv : v' = v) (h : HEq f' f)
    (hT : f'.IsClassOf T) : f.IsClassOf T := by
  subst hu hv
  exact eq_of_heq h ▸ hT

variable {u v w z : List Bool} {f : FramedHom u v} {g : FramedHom w z} {a b b' : ℕ}

/-- **The factors of a tensor product as subtangles.** If the arcs of a member of a tensor product
of two classes are coloured `true` when they end among the letters of the first factor and `false`
when they end among those of the second, the arcs of each colour form a member of the factor. -/
theorem IsClassOf.parts_of_tensor {T : FramedTangleB a 0}
    (hT : (stacking.tensor f g).IsClassOf T) {col : Fin a → Bool}
    (hbot : (T.toTangleB.colWord col false).map Prod.fst =
      List.replicate u.length true ++ List.replicate w.length false)
    (htop : (T.toTangleB.colWord col true).map Prod.fst =
      List.replicate v.length true ++ List.replicate z.length false)
    (e : Fin b ↪ Fin a) (he : ∀ i, i ∈ range e ↔ col i = true)
    (e' : Fin b' ↪ Fin a) (he' : ∀ i, i ∈ range e' ↔ col i = false) :
    f.IsClassOf (framedSubtangle T e (Function.Embedding.refl _)) ∧
      g.IsClassOf (framedSubtangle T e' (Function.Embedding.refl _)) := by
  obtain ⟨a₁, c₁, a₂, c₂, a', c', S, R, U, hS, hR, hU, hP⟩ := (stacking.isTensor_iff f g _).2 rfl
  obtain ⟨rfl, rfl⟩ := hU.components hT
  obtain ⟨rfl, rfl⟩ := hP.1.circles_eq_zero
  obtain ⟨σ, τ, hσ, hs⟩ := (hU.freeEndIsotopic hT).exists_framedSubtangle
  obtain ⟨κ, hκ, k₁, k₂⟩ := hP.1.exists_isColouring (κ₁ := fun _ => true) (κ₂ := fun _ => false)
    ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩ ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩
  have hcol : (fun i => κ (U.arc i 0)) = col ∘ σ := by
    refine U.toTangleB.colWord_injective fun top => ?_
    rw [← hσ.colWord_eq, ← hκ.ptWord_eq_colWord, hP.1.ptWord_eq, S.toTangleB.ptWord_congr k₁,
      R.toTangleB.ptWord_congr k₂, List.map_append]
    have key : ∀ {n : ℕ} (Q : TangleB n 0) (x : Bool),
        (Q.ptWord (fun _ => x) top).map Prod.fst = List.replicate (Q.faceWord top).length x := by
      intro n Q x
      rw [← Q.ptWord_map_snd (fun _ => x) top, List.length_map, ptWord, List.map_map,
        List.length_map]
      exact List.map_const'
    rw [key, key]
    cases top
    · rw [hbot, ← hS.1.1, ← hR.1.1]
      rfl
    · rw [htop, ← hS.1.2, ← hR.1.2]
      rfl
  have sub : ∀ {n : ℕ} (x : Bool) (e : Fin n ↪ Fin a'), (∀ i, i ∈ range e ↔ col i = x) →
      ∃ e₀ : Fin n ↪ Fin a', U.IsPart (fun p => κ p = x)
        (framedSubtangle U e₀ (Function.Embedding.refl _)) ∧
        (framedSubtangle U e₀ (Function.Embedding.refl _)).FreeEndIsotopic
          (framedSubtangle T e (Function.Embedding.refl _)) := by
    intro n x e he
    refine ⟨e.trans σ.symm.toEmbedding, U.isPart_framedSubtangle hκ x _ _ (fun i => ?_)
      fun j => j.elim0, ?_⟩
    · rw [show κ (U.arc i 0) = col (σ i) from congrFun hcol i, ← he]
      exact ⟨fun ⟨k, hk⟩ => ⟨k, (σ.symm_apply_eq.1 hk)⟩, fun ⟨k, hk⟩ => ⟨k, σ.symm_apply_eq.2 hk⟩⟩
    · have h := hs (e.trans σ.symm.toEmbedding) (Function.Embedding.refl (Fin 0))
      rwa [show (e.trans σ.symm.toEmbedding).trans σ.toEmbedding = e by ext i; simp,
        Subsingleton.elim ((Function.Embedding.refl (Fin 0)).trans τ.toEmbedding)
          (Function.Embedding.refl _)] at h
  have hoc : ∀ {n : ℕ} (Q : FramedTangleB n 0), (∀ q ∈ Q.orientedCarrier, q.1 ∈ Q.carrier) ∧
      ∀ q ∈ Q.framing, q.1 ∈ Q.carrier := by
    refine fun Q => ⟨?_, ?_⟩
    · rintro _ (⟨i, t, ht, k, -, rfl⟩ | ⟨j, -⟩)
      exacts [Q.arc_mem_carrier i ht, j.elim0]
    · rintro _ (⟨i, t, ht, rfl⟩ | ⟨j, -⟩)
      exacts [Q.arc_mem_carrier i ht, j.elim0]
  have none : ∀ {n : ℕ} (Q : FramedTangleB n 0) (κ' : ℝ × ℝ × ℝ → Bool) (x : Bool),
      (∀ p ∈ Q.carrier, κ' p ≠ x) →
      Q.IsPart (fun p => κ' p = x) (framedSubtangle Q (b := 0) ⟨Fin.elim0, fun i => i.elim0⟩
        (Function.Embedding.refl _)) := by
    refine fun Q κ' x h => ⟨rfl, rfl, ?_, ?_⟩
    · rw [eq_empty_of_forall_notMem (s := {q | _}) fun q hq => h _ ((hoc Q).1 q hq.1) hq.2]
      exact eq_empty_of_forall_notMem fun q hq => hq.elim (fun h => h.choose.elim0)
        fun h => h.choose.elim0
    · rw [eq_empty_of_forall_notMem (s := {q | _}) fun q hq => h _ ((hoc Q).2 q hq.1) hq.2]
      exact eq_empty_of_forall_notMem fun q hq => hq.elim (fun h => h.choose.elim0)
        fun h => h.choose.elim0
  have all : ∀ {n : ℕ} (Q : FramedTangleB n 0) (κ' : ℝ × ℝ × ℝ → Bool) (x : Bool),
      (∀ p ∈ Q.carrier, κ' p = x) → Q.IsPart (fun p => κ' p = x) Q := fun Q κ' x h =>
    ⟨rfl, rfl, Set.ext fun q => ⟨fun hq => ⟨hq, h _ ((hoc Q).1 q hq)⟩, And.left⟩,
      Set.ext fun q => ⟨fun hq => ⟨hq, h _ ((hoc Q).2 q hq)⟩, And.left⟩⟩
  obtain ⟨e₀, hp, hi⟩ := sub true e he
  obtain ⟨e₁, hp', hi'⟩ := sub false e' he'
  constructor
  · refine IsClassOf.of_freeEndIsotopic ?_ hi
    have h := stacking.isClassOf_tensor hS (isClassOf_strands_nil _)
      (hp.isTensor hP (all S κ true k₁) (none R _ true fun p hp => by simp [k₂ p hp]))
    exact isClassOf_of_heq (List.append_nil u) (List.append_nil v) (stacking.tensor_strands_nil f) h
  · refine IsClassOf.of_freeEndIsotopic ?_ hi'
    have h := stacking.isClassOf_tensor (isClassOf_strands_nil _) hR
      (hp'.isTensor hP (none S κ false fun p hp => by simp [k₁ p hp]) (all R _ false k₂))
    rwa [stacking.strands_nil_tensor] at h

end TangleB.FramedHom
