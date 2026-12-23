/-
Subdivided plane trees read from another corner at the root.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.PantsTree
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TreeAppend

/-!
# The rim read from another corner

When the rim of a band is the word of a subdivided tree of the branches of `P` followed by those
of `Q`, it is also, read from the first side behind `P`, the word of those of `Q` followed by those
of `P`.  So a band gives tree values with any branch at the root first.

## Main results

* `IsTreePathShape.exists_turn`: **the rim read from the other corner.**
* `IsPantsRim.exists_outerTreePathShape`: the rim of the pants read from the outer circle.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat StringNet TreeShape

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {Rm κ : Type t} [Finite Rm]
  {S : BandShape C Rm κ} {pair : Rm → Rm} {l : List Rm} {b₀ : Rm} {σ p : Rm → Rm} {d : Rm → κ}

/-- An orbit read from a later point is the rotated list. -/
theorem iterate_rotate {X : Type t} {f : X → X} {x : X} {m n : ℕ} (h : f^[m + n] x = x) :
    List.iterate f (f^[m] x) (n + m) = List.iterate f (f^[m] x) n ++ List.iterate f x m := by
  rw [List.iterate_add, ← Function.iterate_add_apply, Nat.add_comm n m, h]

open Classical in
/-- **The rim read from the first side behind `P`.** -/
theorem IsTreePathShape.exists_turn {P Q : TreeShape}
    (hS : IsTreePathShape S pair l b₀ (P.append Q) σ p d) (hQ : Q.len 0 ≠ 0) :
    ∃ (b₁ : Rm) (σ' : Rm → Rm), b₁ = P.last σ b₀ ∧
      IsTreePathShape S pair l b₁ (Q.append P) σ' p d ∧
      (Q.append P).leaves σ' b₁ = Q.leaves σ b₁ ++ P.leaves σ b₀ := by
  set T := P.append Q with hT
  set f := (⇑S.next⁻¹)
  set N := Function.minimalPeriod f b₀
  set keep := fun b => decide (IsKeptSide S pair l b)
  set K := List.iterate σ b₀ (T.len 0) with hK
  have hW : (List.iterate f b₀ N).filter keep = K := hS.word
  have hKn : K.Nodup := by
    rw [← hW]
    refine List.Nodup.filter _ (List.nodup_iff_injective_getElem.2 fun m n e => Fin.ext ?_)
    simp only [List.getElem_iterate] at e
    exact Function.iterate_injOn_Iio_minimalPeriod (by simpa using m.2) (by simpa using n.2) e
  -- the successor, closed up
  set σ' : Rm → Rm := fun b => K.formPerm b
  have hlenK : K.length = T.len 0 := List.length_iterate ..
  have hlen : T.len 0 = P.len 0 + Q.len 0 := by
    rw [hT, len_append, P.len_eq_add]
  have hpow : ∀ m, σ'^[m] b₀ = σ^[m % T.len 0] b₀ := fun m => by
    have hpos : 0 < K.length := by omega
    have h := List.formPerm_pow_apply_getElem K hKn m 0 hpos
    rw [← Equiv.Perm.iterate_eq_pow] at h
    simp only [hK, List.getElem_iterate, Function.iterate_zero, id, List.length_iterate,
      Nat.zero_add] at h
    exact h
  have hagree : ∀ m < T.len 0, σ'^[m] b₀ = σ^[m] b₀ := fun m hm => by
    rw [hpow, Nat.mod_eq_of_lt hm]
  have hclose : σ'^[T.len 0] b₀ = b₀ := by
    rw [hpow, Nat.mod_self]
    rfl
  have hagree' : ∀ m < T.len 0, id (σ^[m] b₀) = σ'^[m] b₀ := fun m hm => (hagree m hm).symm
  -- the shape for the closed successor
  have hleaves : T.leaves σ' b₀ = T.leaves σ b₀ := by
    rw [← map_leaves σ σ' id T 0 hagree', List.map_id]
  have hspikes : T.spikes σ' b₀ = T.spikes σ b₀ := by
    rw [← map_spikes σ σ' id T 0 hagree', List.map_id]
  have hpaired : T.Paired σ' p b₀ :=
    paired_map σ σ' id T 0 hagree' hS.paired fun _ _ => rfl
  set b₁ := P.last σ' b₀ with hb₁
  have hb₁m : b₁ = σ'^[P.len 0] b₀ := (P.iterate_len σ' 0 b₀).symm
  have hb₁σ : b₁ = P.last σ b₀ := by
    rw [hb₁m, hagree _ (by omega)]
    exact P.iterate_len σ 0 b₀
  have hback : Q.last σ' b₁ = b₀ :=
    (last_append σ' P Q b₀).symm.trans ((T.iterate_len σ' 0 b₀).symm.trans hclose)
  -- the kept sides before and behind the corner
  set A := List.iterate σ' b₀ (P.len 0)
  set B := List.iterate σ' b₁ (Q.len 0) with hB
  have hKAB : K = A ++ B := by
    have h : K = List.iterate σ' b₀ (T.len 0) := by
      rw [hK, ← List.map_id (List.iterate σ b₀ (T.len 0))]
      exact map_iterate σ σ' id hagree'
    rw [h, hlen, List.iterate_add, ← hb₁m]
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hQ
  have hBcons : B = b₁ :: List.iterate σ' (σ' b₁) q := by
    rw [hB, hq]
    rfl
  obtain ⟨U, V, hUV, hU, hV⟩ := List.filter_eq_append_iff.1 (hW.trans hKAB)
  rw [hBcons] at hV
  obtain ⟨X, V', hXV, hX, hkept, hV'⟩ := List.filter_eq_cons_iff.1 hV
  -- the rim from the corner
  set m := (U ++ X).length
  have hlist : List.iterate f b₀ N = (U ++ X) ++ b₁ :: V' := by
    rw [hUV, hXV, List.append_assoc]
  obtain ⟨n, hn⟩ : ∃ n, (b₁ :: V').length = n := ⟨_, rfl⟩
  have hN : N = m + n := by
    have := congrArg List.length hlist
    rwa [List.length_iterate, List.length_append, hn] at this
  rw [hN, List.iterate_add] at hlist
  obtain ⟨hpre, hsuf⟩ := List.append_inj hlist (List.length_iterate ..)
  have hfm : f^[m] b₀ = b₁ := by
    have h0 : n ≠ 0 := by rw [← hn]; exact Nat.succ_ne_zero _
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
    exact (List.cons.inj hsuf).1
  have hper : Function.minimalPeriod f b₁ = N := by
    rw [← hfm, Function.minimalPeriod_apply_iterate
      ((S.next⁻¹).injective.mem_periodicPts _)]
  have hword : (List.iterate f b₁ N).filter keep = B ++ A := by
    have hN' : N = n + m := by omega
    rw [hN', ← hfm, iterate_rotate (by rw [← hN]; exact Function.iterate_minimalPeriod), hsuf,
      hpre, List.filter_append, List.filter_append, hU, List.filter_eq_nil_iff.2 hX,
      List.append_nil, List.filter_cons, if_pos hkept, hV', ← hBcons]
  have hsplit := paired_append σ' p P Q b₀
  obtain ⟨hpP, hpQ⟩ := hsplit.1 hpaired
  have hperm : ∀ b, b ∈ (Q.append P).spikes σ' b₁ ↔ b ∈ T.spikes σ b₀ := fun b => by
    rw [spikes_append, hback, List.mem_append, or_comm, ← hspikes, hT, spikes_append,
      List.mem_append]
  have hmem : ∀ b, b ∈ (Q.append P).leaves σ' b₁ ↔ b ∈ T.leaves σ b₀ := fun b => by
    rw [leaves_append, hback, List.mem_append, or_comm, ← hleaves, hT, leaves_append,
      List.mem_append]
  refine ⟨b₁, σ', hb₁σ, ⟨hS.valency, hS.ne_rot, hS.sign_eq, hS.nodup, hS.head_ne,
    of_decide_eq_true hkept, hS.path, ?_, (paired_append σ' p Q P b₁).2 ⟨hpQ, hback.symm ▸ hpP⟩,
    fun b hb => hS.spike b ((hperm b).1 hb), fun b hb => hS.leaf b ((hmem b).1 hb),
    fun i => (hS.covered i).imp fun b hb => ⟨(hmem b).2 hb.1, hb.2⟩⟩, ?_⟩
  · rw [hper]
    refine hword.trans ?_
    rw [len_append, Q.len_eq_add, List.iterate_add, Q.iterate_len σ' 0]
    exact congrArg (fun x => B ++ List.iterate σ' x (P.len 0)) hback.symm
  · have hPl : P.leaves σ' b₀ = P.leaves σ b₀ := by
      rw [← map_leaves σ σ' id P 0 fun m hm => hagree' m (by omega), List.map_id]
    have hQl : Q.leaves σ' b₁ = Q.leaves σ b₁ := by
      rw [← map_leaves σ σ' id Q 0 (i := b₁) (i' := b₁) fun m hm => ?_, List.map_id]
      rw [hb₁σ, show P.last σ b₀ = σ^[P.len 0] b₀ from (P.iterate_len σ 0 b₀).symm, id,
        ← Function.iterate_add_apply,
        ← hagree _ (by omega), Function.iterate_add_apply, hagree (P.len 0) (by omega)]
    rw [leaves_append, hback, hPl, hQl]

/-- **The rim of the pants read from the outer circle**: the loop of the outer disc, then the
branches to the left and right discs, as `IsBandIn.exists_pantsEquiv` and the trees of the two
spheres at a tube ask. -/
theorem IsPantsRim.exists_outerTreePathShape {A₁ A₂ CL CR CU : List Rm} {cL cR cU : κ}
    (h : IsPantsRim S pair b₀ A₁ A₂ CL CR CU cL cR cU) :
    ∃ (b₁ : Rm) (σ p : Rm → Rm) (d : Rm → κ),
      IsTreePathShape { S with sign := rimSign pair [A₁, A₂] } pair
        (rimSides S [A₁, A₂] [cL, cR, cU]) b₁
        (.leaf (.spike (.leaf .nil) (.spike (.leaf .nil) .nil))) σ p d ∧
      d b₁ = cU ∧ d (σ (σ b₁)) = cL ∧ d (σ (σ (σ (σ (σ b₁))))) = cR := by
  obtain ⟨σ, p, d, hS, hd, -⟩ := h.exists_treePathShape
  obtain ⟨b₁, σ', hb, hS', hl⟩ := IsTreePathShape.exists_turn
    (P := .spike (.leaf .nil) (.spike (.leaf .nil) .nil)) (Q := .leaf .nil) hS Nat.one_ne_zero
  have hd' : ([b₁, σ' (σ' b₁), σ' (σ' (σ' (σ' (σ' b₁))))]).map d = [cU, cL, cR] := by
    refine (congrArg (List.map d) hl).trans ?_
    subst hb
    simp only [TreeShape.leaves, TreeShape.last, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.append_nil, List.cons.injEq, and_true] at hd ⊢
    exact ⟨hd.2.2, hd.1, hd.2.1⟩
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hd'
  exact ⟨b₁, σ', p, d, hS', hd'.1, hd'.2.1, hd'.2.2⟩

end ShortProofs.TuraevViroExtended

end
