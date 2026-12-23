/-
A triangulated disc with embedded rim is carried to the cone over its rim by elementary steps.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DiscMoves.Fan
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Set.Finite.Basic

/-!
# Triangulated discs and their reduction to a cone

A triangulated disc is built from a triangle by closing a notch of its rim with a triangle and by
gluing two discs along a side.  When none of its vertices is protected, elementary steps carry it
to the cone over its rim from any new vertex: a notch is closed by removing its vertex, and two
cones along a side are merged by a flip, a sweep and a removal.

## Main definitions

* `Disc w D`: the triangles `D` form a disc with rim `w`.

## Main results

* `Disc.reach_cone`: the reduction, inside any outer set of triangles.
-/

namespace ShortProofs.TuraevViroExtended.DiscMoves

variable {V : Type*} [DecidableEq V]

/-- The set of triangles `D` is a disc with the rim `w`. -/
inductive Disc : List V → Finset (Finset V) → Prop
  | triangle {a b c : V} (h : [a, b, c].Nodup) : Disc [a, b, c] {{a, b, c}}
  | notch {a x b : V} {l : List V} {D : Finset (Finset V)} (h : Disc (a :: x :: b :: l) D)
      (hl : l ≠ []) (hab : ∀ t ∈ D, a ∈ t → b ∉ t) :
      Disc (a :: b :: l) (insert {a, x, b} D)
  | glue {u v : V} {l₁ l₂ : List V} {D₁ D₂ : Finset (Finset V)} (h₁ : Disc (u :: v :: l₁) D₁)
      (h₂ : Disc (v :: u :: l₂) D₂)
      (hmeet : ∀ t ∈ D₁, ∀ s ∈ D₂, ∀ x ∈ t, x ∈ s → x = u ∨ x = v) :
      Disc (u :: l₂ ++ v :: l₁) (D₁ ∪ D₂)
  | rotate {a : V} {l : List V} {D : Finset (Finset V)} (h : Disc (a :: l) D) :
      Disc (l ++ [a]) D

omit [DecidableEq V] in
/-- The side along which two cycles are glued is no side of the glued cycle. -/
theorem not_isSide_glue {u v : V} {l₁ l₂ : List V} (h : (u :: l₂ ++ v :: l₁).Nodup)
    (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) : ¬IsSide (u :: l₂ ++ v :: l₁) u v := by
  obtain ⟨z₁, m₁, rfl⟩ := List.exists_cons_of_ne_nil h₁
  obtain ⟨z₂, m₂, rfl⟩ := List.exists_cons_of_ne_nil h₂
  simp only [List.nodup_cons, List.nodup_append, List.cons_append, List.mem_cons,
    List.mem_append, not_or] at h
  rw [IsSide, sides_glue, List.mem_append, List.mem_append]
  rintro ((e | e) | (e | e))
  · have := eq_head_of_mem_pairs (m := z₂ :: m₂ ++ [v]) (by simp; tauto) e
    simp at this
    grind
  · have := snd_mem_tail_of_mem_pairs e
    simp at this
    grind
  · have := snd_mem_tail_of_mem_pairs e
    simp at this
    grind
  · have := eq_head_of_mem_pairs (m := z₁ :: m₁ ++ [u]) (by simp; grind) e
    simp at this
    grind

/-- The apex `c'` of a fan from `c` to `v`, with the triangle `v c c'`, is absorbed by `c`. -/
theorem reach_absorb {P : Set V} {c c' u v : V} {l : List V} {R : Finset (Finset V)}
    (h : (c :: c' :: v :: u :: l).Nodup) (hl : l ≠ []) (hc : ∀ t ∈ R, c ∈ t → ∀ y ∈ l, y ∉ t)
    (hc' : ∀ t ∈ R, c' ∉ t) (hcP : c ∉ P) (hc'P : c' ∉ P) :
    Reach P (insert {v, c, c'} (R ∪ fan c' (c :: (u :: l ++ [v]))))
      (R ∪ fan c (u :: l ++ [v])) := by
  simp only [List.nodup_cons, List.mem_cons, not_or] at h
  obtain ⟨⟨hcc', hcv, hcu, hcl⟩, ⟨hc'v, hc'u, hc'l⟩, ⟨hvu, hvl⟩, hul, hl'⟩ := h
  have hne : u :: l ≠ [] := by simp
  let z := (u :: l).getLast hne
  have hz : z ∈ l := by
    simp only [z, List.getLast_cons hl]
    exact List.getLast_mem hl
  have hzc : z ≠ c := fun e => hcl (e ▸ hz)
  have hzc' : z ≠ c' := fun e => hc'l (e ▸ hz)
  have hzv : z ≠ v := fun e => hvl (e ▸ hz)
  have hsplit : (u :: l).dropLast ++ [z] = u :: l := List.dropLast_append_getLast hne
  have hzdrop : z ∉ (u :: l).dropLast := by
    intro e
    have hn : (u :: l).Nodup := List.nodup_cons.2 ⟨hul, hl'⟩
    rw [← hsplit, List.nodup_append] at hn
    exact hn.2.2 _ e z (by simp) rfl
  have hfan : ∀ a : V, fan a (u :: l ++ [v]) = insert {a, z, v} (fan a (u :: l)) := fun a => by
    have e : u :: l ++ [v] = (u :: l).dropLast ++ z :: [v] := by
      conv_lhs => rw [← hsplit]
      simp
    rw [e, fan_append_cons, hsplit, fan_cons_cons, fan_singleton]
    simp
  let R₁ := insert {c', z, v} (insert {v, c, c'} R)
  have e₁ : insert {v, c, c'} (R ∪ fan c' (c :: (u :: l ++ [v]))) = R₁ ∪ fan c' (c :: u :: l) := by
    rw [show c :: (u :: l ++ [v]) = c :: u :: (l ++ [v]) from rfl, fan_cons_cons,
      show u :: (l ++ [v]) = u :: l ++ [v] from rfl, hfan, fan_cons_cons]
    simp only [R₁, Finset.insert_union, Finset.union_insert]
    ext
    simp only [Finset.mem_insert]
    tauto
  rw [e₁]
  have hsweep := reach_sweep (P := P) (v := c') (q := c) (l := u :: l) hne (R := R₁)
    (by simp [List.nodup_cons, hc'u, hc'l, hcu, hcl, hul, hl', Ne.symm hcc'])
    (fun t ht hct y hy hyt => by
      have hy' : y ∈ u :: l := List.dropLast_subset _ hy
      have hyz : y ≠ z := fun e => hzdrop (e ▸ hy)
      have hyc : y ≠ c := fun e => by simp [e, hcu, hcl] at hy'
      have hyc' : y ≠ c' := fun e => by simp [e, hc'u, hc'l] at hy'
      have hyv : y ≠ v := fun e => by simp [e, hvu, hvl] at hy'
      simp only [R₁, Finset.mem_insert] at ht
      rcases ht with rfl | rfl | ht
      · simp [hyc', hyz, hyv] at hyt
      · simp [hyc', hyc, hyv] at hyt
      · exact hc' t ht hct)
    (fun t ht hct y hy hyt => by
      simp only [List.tail_cons] at hy
      simp only [R₁, Finset.mem_insert] at ht
      rcases ht with rfl | rfl | ht
      · simp [hcc', Ne.symm hzc, hcv] at hct
      · have hyc : y ≠ c := fun e => hcl (e ▸ hy)
        have hyc' : y ≠ c' := fun e => hc'l (e ▸ hy)
        have hyv : y ≠ v := fun e => hvl (e ▸ hy)
        simp [hyc', hyc, hyv] at hyt
      · exact hc t ht hct y hy hyt)
    (fun _ _ => Or.inl hc'P) hcP
  refine hsweep.tail ?_
  have e₂ : insert {c', c, z} (R₁ ∪ fan c (u :: l)) = insert {c', z, v}
      (insert {c, c', v} (insert {c, z, c'} (R ∪ fan c (u :: l)))) := by
    have p₁ : ({c, z, c'} : Finset V) = {c', c, z} := by ext; simp; tauto
    have p₂ : ({c, c', v} : Finset V) = {v, c, c'} := by ext; simp; tauto
    rw [p₁, p₂]
    simp only [R₁, Finset.insert_union]
    ext
    simp only [Finset.mem_insert]
    tauto
  rw [e₂, hfan, Finset.union_insert]
  refine Step.merge (a := c) (b := z) (c := v) (x := c') ?_ ?_ ?_ hc'P
  · simp [List.nodup_cons, Ne.symm hzc, hcv, hcc', hzv, hzc', Ne.symm hc'v]
  · intro e
    rcases Finset.mem_union.1 e with e | e
    · exact hc _ e (by simp) z hz (by simp)
    · rcases (mem_of_mem_fan e).2 v (by simp) with e' | e'
      · exact hcv e'.symm
      · rcases List.mem_cons.1 e' with e' | e'
        exacts [hvu e', hvl e']
  · intro t ht hct
    rcases Finset.mem_union.1 ht with ht | ht
    · exact hc' t ht hct
    · rcases (mem_of_mem_fan ht).2 c' hct with e | e
      · exact hcc' e.symm
      · rcases List.mem_cons.1 e with e | e
        exacts [hc'u e, hc'l e]

/-- **Two cones along a side are merged into one** by a flip, a sweep and a removal. -/
theorem reach_glueCones {P : Set V} {c c' u v : V} {l₁ l₂ : List V} {R : Finset (Finset V)}
    (h : (c :: c' :: u :: v :: (l₁ ++ l₂)).Nodup) (hne : l₁ ≠ [] ∧ l₂ ≠ [])
    (hc : ∀ t ∈ R, c ∉ t) (hc' : ∀ t ∈ R, c' ∉ t)
    (huv : (∀ t ∈ R, u ∈ t → v ∉ t) ∧ (u ∉ P ∨ v ∉ P)) (hcP : c ∉ P) (hc'P : c' ∉ P) :
    Reach P (R ∪ cone c (u :: v :: l₁) ∪ cone c' (v :: u :: l₂))
      (R ∪ cone c (u :: l₂ ++ v :: l₁)) := by
  obtain ⟨hne₁, hne₂⟩ := hne
  obtain ⟨hRuv, huvP⟩ := huv
  simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or] at h
  obtain ⟨⟨hcc', hcu, hcv, hcl₁, hcl₂⟩, ⟨hc'u, hc'v, hc'l₁, hc'l₂⟩, ⟨huv, hul₁, hul₂⟩,
    ⟨hvl₁, hvl₂⟩, hl₁, hl₂, hdl⟩ := h
  let R₀ := R ∪ fan c (v :: l₁ ++ [u]) ∪ fan c' (u :: l₂ ++ [v])
  have e₁ : R ∪ cone c (u :: v :: l₁) ∪ cone c' (v :: u :: l₂) =
      insert {u, v, c} (insert {u, v, c'} R₀) := by
    have p₁ : ({u, v, c} : Finset V) = {c, u, v} := by ext; simp; tauto
    have p₂ : ({u, v, c'} : Finset V) = {c', v, u} := by ext; simp; tauto
    rw [p₁, p₂, cone_cons_cons, cone_cons_cons]
    simp only [R₀, Finset.union_insert, Finset.insert_union]
    ext
    simp only [Finset.mem_insert]
    tauto
  have e₂ : insert {u, c, c'} (insert {v, c, c'} R₀) =
      insert {v, c, c'} (R ∪ fan c (v :: l₁ ++ [u]) ∪ fan c' (c :: (u :: l₂ ++ [v]))) := by
    have p₁ : ({u, c, c'} : Finset V) = {c', c, u} := by ext; simp; tauto
    rw [p₁, show c :: (u :: l₂ ++ [v]) = c :: u :: (l₂ ++ [v]) from rfl, fan_cons_cons,
      Finset.union_insert, Finset.insert_comm]
    rfl
  refine Relation.ReflTransGen.head (b := insert {u, c, c'} (insert {v, c, c'} R₀)) ?_ ?_
  · rw [e₁]
    refine Step.flip ?_ ?_ ?_ huvP (Or.inl hcP)
    · simp [List.nodup_cons, huv, Ne.symm hcu, Ne.symm hc'u, Ne.symm hcv, Ne.symm hc'v, hcc']
    · intro t ht hut hvt
      simp only [R₀, Finset.mem_union] at ht
      rcases ht with (ht | ht) | ht
      · exact hRuv t ht hut hvt
      · obtain ⟨z, m, rfl⟩ := List.exists_cons_of_ne_nil hne₁
        rcases mem_pairs_of_mem_fan ht hut hvt huv (Ne.symm hcu) (Ne.symm hcv) with e | e
        · have := snd_mem_tail_of_mem_pairs e
          simp at this hvl₁
          rcases this with e | e | e
          exacts [hvl₁.1 e, hvl₁.2 e, huv e.symm]
        · have := eq_head_of_mem_pairs (m := z :: m ++ [u])
            (by simpa [Ne.symm huv] using hvl₁) e
          simp at this hul₁
          exact hul₁.1 this.symm
      · obtain ⟨z, m, rfl⟩ := List.exists_cons_of_ne_nil hne₂
        rcases mem_pairs_of_mem_fan ht hut hvt huv (Ne.symm hc'u) (Ne.symm hc'v) with e | e
        · have := eq_head_of_mem_pairs (m := z :: m ++ [v]) (by simpa [huv] using hul₂) e
          simp at this hvl₂
          exact hvl₂.1 this.symm
        · have := snd_mem_tail_of_mem_pairs e
          simp at this hul₂
          rcases this with e | e | e
          exacts [hul₂.1 e, hul₂.2 e, huv e]
    · intro t ht hct hct'
      simp only [R₀, Finset.mem_union] at ht
      rcases ht with (ht | ht) | ht
      · exact hc' t ht hct'
      · rcases (mem_of_mem_fan ht).2 c' hct' with e | e
        · exact hcc' e.symm
        · simp at e
          rcases e with e | e | e
          exacts [hc'v e, hc'l₁ e, hc'u e]
      · rcases (mem_of_mem_fan ht).2 c hct with e | e
        · exact hcc' e
        · simp at e
          rcases e with e | e | e
          exacts [hcu e, hcl₂ e, hcv e]
  rw [e₂]
  have e₃ : R ∪ cone c (u :: l₂ ++ v :: l₁) =
      R ∪ fan c (v :: l₁ ++ [u]) ∪ fan c (u :: l₂ ++ [v]) := by
    rw [cone_glue, Finset.union_assoc, Finset.union_comm (fan c (v :: l₁ ++ [u]))]
  rw [e₃]
  refine reach_absorb ?_ hne₂ ?_ ?_ hcP hc'P
  · simp [List.nodup_cons, hcc', hcv, hcu, hcl₂, hc'v, hc'u, hc'l₂, hvl₂, hul₂, hl₂, Ne.symm huv]
  · intro t ht hct y hy hyt
    rcases Finset.mem_union.1 ht with ht | ht
    · exact hc t ht hct
    · rcases (mem_of_mem_fan ht).2 y hyt with e | e
      · exact hcl₂ (e ▸ hy)
      · simp at e
        rcases e with e | e | e
        exacts [hvl₂ (e ▸ hy), hdl y e y hy rfl, hul₂ (e ▸ hy)]
  · intro t ht hct
    rcases Finset.mem_union.1 ht with ht | ht
    · exact hc' t ht hct
    · rcases (mem_of_mem_fan ht).2 c' hct with e | e
      · exact hcc' e.symm
      · simp at e
        rcases e with e | e | e
        exacts [hc'v e, hc'l₁ e, hc'u e]

/-- A notch of the rim of a cone is closed by removing its vertex. -/
theorem reach_closeNotch {P : Set V} {c a x b : V} {l : List V} {R : Finset (Finset V)}
    (h : (c :: a :: x :: b :: l).Nodup) (hl : l ≠ []) (hc : ∀ t ∈ R, c ∉ t)
    (hx : ∀ t ∈ R, x ∉ t) (hxP : x ∉ P) :
    Reach P (insert {a, x, b} R ∪ cone c (a :: x :: b :: l)) (R ∪ cone c (a :: b :: l)) := by
  simp only [List.nodup_cons, List.mem_cons, not_or] at h
  obtain ⟨⟨hca, hcx, hcb, hcl⟩, ⟨hax, hab, hal⟩, ⟨hxb, hxl⟩, hbl, -⟩ := h
  have e₁ : insert {a, x, b} R ∪ cone c (a :: x :: b :: l) =
      insert {x, b, c} (insert {a, x, c} (insert {a, b, x} (R ∪ fan c (b :: l ++ [a])))) := by
    have p₁ : ({x, b, c} : Finset V) = {c, x, b} := by ext; simp; tauto
    have p₂ : ({a, x, c} : Finset V) = {c, a, x} := by ext; simp; tauto
    have p₃ : ({a, b, x} : Finset V) = {a, x, b} := by ext; simp; tauto
    rw [p₁, p₂, p₃, cone_cons_cons,
      show x :: b :: l ++ [a] = x :: b :: (l ++ [a]) from rfl, fan_cons_cons]
    simp only [Finset.insert_union, Finset.union_insert]
    ext
    simp only [Finset.mem_insert]
    tauto
  have e₂ : R ∪ cone c (a :: b :: l) = insert {a, b, c} (R ∪ fan c (b :: l ++ [a])) := by
    have p₁ : ({a, b, c} : Finset V) = {c, a, b} := by ext; simp; tauto
    rw [p₁, cone_cons_cons, Finset.union_insert]
  rw [e₁, e₂]
  refine .single (Step.merge ?_ ?_ ?_ hxP)
  · simp [List.nodup_cons, hab, hax, Ne.symm hxb, Ne.symm hca, Ne.symm hcb, hcx]
  · intro e
    obtain ⟨z, m, rfl⟩ := List.exists_cons_of_ne_nil hl
    rcases Finset.mem_union.1 e with e | e
    · exact hc _ e (by simp)
    · rcases mem_pairs_of_mem_fan e (x := b) (y := a) (by simp) (by simp) (Ne.symm hab)
        (Ne.symm hcb) (Ne.symm hca) with e | e
      · have := eq_head_of_mem_pairs (m := z :: m ++ [a]) (by simpa [Ne.symm hab] using hbl) e
        simp at this hal
        exact hal.1 this.symm
      · have := snd_mem_tail_of_mem_pairs e
        simp at this hbl
        rcases this with e | e | e
        exacts [hbl.1 e, hbl.2 e, hab e.symm]
  · intro t ht hxt
    rcases Finset.mem_union.1 ht with ht | ht
    · exact hx t ht hxt
    · rcases (mem_of_mem_fan ht).2 x hxt with e | e
      · exact hcx e.symm
      · simp at e
        rcases e with e | e | e
        exacts [hxb e, hxl e, hax e.symm]

omit [DecidableEq V] in
/-- The conditions on the outside of one part `D` of a glued disc: what lies outside it is the
outside `R` of the whole, with rim `W`, and a set `X` that meets `D` only in `u` and `v`. -/
theorem outside_conditions {u v : V} {w W : List V} {R X D : Finset (Finset V)}
    (hu : u ∈ w) (hv : v ∈ w) (huv : IsSide w u v)
    (hint : ∀ t ∈ R, ∀ y ∈ t, ∀ s ∈ D, y ∈ s → y ∈ W)
    (hedge : ∀ t ∈ R, ∀ s ∈ D, ∀ y z, y ∈ t → z ∈ t → y ∈ s → z ∈ s → y ≠ z → IsSide W y z)
    (hW : ∀ y ∈ W, ∀ s ∈ D, y ∈ s → y ∈ w)
    (hWside : ∀ p ∈ sides W, p ∈ sides w ∨
      ∀ y, y = p.1 ∨ y = p.2 → ∀ s ∈ D, y ∈ s → y = u ∨ y = v)
    (hX : ∀ t ∈ X, ∀ y ∈ t, ∀ s ∈ D, y ∈ s → y = u ∨ y = v) :
    (∀ t, t ∈ R ∨ t ∈ X → ∀ y ∈ t, ∀ s ∈ D, y ∈ s → y ∈ w) ∧
      ∀ t, t ∈ R ∨ t ∈ X → ∀ s ∈ D, ∀ y z, y ∈ t → z ∈ t → y ∈ s → z ∈ s → y ≠ z →
        IsSide w y z := by
  have hpair : ∀ {y z}, y ≠ z → (y = u ∨ y = v) → (z = u ∨ z = v) → IsSide w y z :=
    fun hyz hy hz => by
      rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
        first | exact absurd rfl hyz | exact huv | exact huv.symm
  refine ⟨fun t ht y hy s hs hys => ?_, fun t ht s hs y z hy hz hys hzs hyz => ?_⟩
  · rcases ht with ht | ht
    · exact hW y (hint t ht y hy s hs hys) s hs hys
    · rcases hX t ht y hy s hs hys with rfl | rfl <;> assumption
  · rcases ht with ht | ht
    · rcases hedge t ht s hs y z hy hz hys hzs hyz with e | e
      · exact (hWside _ e).elim Or.inl fun h =>
          hpair hyz (h y (Or.inl rfl) s hs hys) (h z (Or.inr rfl) s hs hzs)
      · exact (hWside _ e).elim Or.inr fun h =>
          hpair hyz (h y (Or.inr rfl) s hs hys) (h z (Or.inl rfl) s hs hzs)
    · exact hpair hyz (hX t ht y hy s hs hys) (hX t ht z hz s hs hzs)

namespace Disc

variable {w : List V} {D : Finset (Finset V)}

/-- A rim has at least three vertices. -/
theorem three_le_length (h : Disc w D) : 3 ≤ w.length := by
  induction h with
  | triangle h => simp
  | @notch a x b l D h hl hab ih =>
    have := List.length_pos_iff.2 hl
    simp only [List.length_cons]
    omega
  | glue h₁ h₂ hmeet ih₁ ih₂ =>
    simp only [List.length_cons, List.length_append] at ih₁ ih₂ ⊢
    omega
  | rotate h ih =>
    simp only [List.length_cons, List.length_append, List.length_nil] at ih ⊢
    omega

/-- Every vertex of the rim lies in a triangle. -/
theorem exists_mem (h : Disc w D) {y : V} (hy : y ∈ w) : ∃ t ∈ D, y ∈ t := by
  induction h with
  | @triangle a b c h => exact ⟨{a, b, c}, by simp, by simpa using hy⟩
  | @notch a x b l D h hl hab ih =>
    obtain ⟨t, ht, hyt⟩ := ih (by simp at hy ⊢; tauto)
    exact ⟨t, Finset.mem_insert_of_mem ht, hyt⟩
  | @glue u v l₁ l₂ D₁ D₂ h₁ h₂ hmeet ih₁ ih₂ =>
    simp only [List.mem_append, List.mem_cons] at hy
    rcases hy with (rfl | hy) | rfl | hy
    · obtain ⟨t, ht, hyt⟩ := ih₁ (by simp)
      exact ⟨t, Finset.mem_union_left _ ht, hyt⟩
    · obtain ⟨t, ht, hyt⟩ := ih₂ (by simp [hy])
      exact ⟨t, Finset.mem_union_right _ ht, hyt⟩
    · obtain ⟨t, ht, hyt⟩ := ih₁ (by simp)
      exact ⟨t, Finset.mem_union_left _ ht, hyt⟩
    · obtain ⟨t, ht, hyt⟩ := ih₁ (by simp [hy])
      exact ⟨t, Finset.mem_union_left _ ht, hyt⟩
  | rotate h ih => exact ih (by simp at hy ⊢; tauto)

/-- The rim has no repetition. -/
theorem nodup (h : Disc w D) : w.Nodup := by
  induction h with
  | triangle h => exact h
  | notch h hl hab ih =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at ih ⊢
    tauto
  | @glue u v l₁ l₂ D₁ D₂ h₁ h₂ hmeet ih₁ ih₂ =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at ih₁ ih₂
    simp only [List.nodup_cons, List.nodup_append, List.mem_cons, List.mem_append, not_or,
      List.cons_append]
    have hd : ∀ y ∈ l₁, y ∉ l₂ := fun y hy₁ hy₂ => by
      obtain ⟨t, ht, hyt⟩ := h₁.exists_mem (y := y) (by simp [hy₁])
      obtain ⟨s, hs, hys⟩ := h₂.exists_mem (y := y) (by simp [hy₂])
      rcases hmeet t ht s hs y hyt hys with rfl | rfl <;> tauto
    refine ⟨⟨ih₂.2.1, ih₁.1.1, ih₁.1.2⟩, ih₂.2.2, ⟨ih₁.2.1, ih₁.2.2⟩, ?_⟩
    rintro y hy z (rfl | hz) rfl
    exacts [ih₂.1.2 hy, hd y hz hy]
  | @rotate a l D h ih =>
    exact List.nodup_append_comm.1 (by simpa using ih)

/-- Every side of the rim lies in a triangle. -/
theorem exists_mem_side (h : Disc w D) {p : V × V} (hp : p ∈ sides w) :
    ∃ t ∈ D, p.1 ∈ t ∧ p.2 ∈ t := by
  induction h with
  | @triangle a b c h =>
    obtain ⟨h₁, h₂⟩ := mem_of_mem_sides hp
    exact ⟨{a, b, c}, by simp, by simpa using h₁, by simpa using h₂⟩
  | @notch a x b l D h hl hab ih =>
    rw [sides_cons_cons] at hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨{a, x, b}, by simp, by simp, by simp⟩
    · obtain ⟨t, ht, hpt⟩ := ih (by
        simp only [sides_cons_cons, List.cons_append, pairs_cons_cons] at hp ⊢
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))
      exact ⟨t, Finset.mem_insert_of_mem ht, hpt⟩
  | @glue u v l₁ l₂ D₁ D₂ h₁ h₂ hmeet ih₁ ih₂ =>
    rw [sides_glue, List.mem_append] at hp
    rcases hp with hp | hp
    · obtain ⟨t, ht, hpt⟩ := ih₂ (by rw [sides_cons_cons]; exact List.mem_cons_of_mem _ hp)
      exact ⟨t, Finset.mem_union_right _ ht, hpt⟩
    · obtain ⟨t, ht, hpt⟩ := ih₁ (by rw [sides_cons_cons]; exact List.mem_cons_of_mem _ hp)
      exact ⟨t, Finset.mem_union_left _ ht, hpt⟩
  | @rotate a l D h ih => exact ih ((mem_sides_rotate a l).1 hp)

/-- Every triangle has three vertices. -/
theorem card_eq (h : Disc w D) {t : Finset V} (ht : t ∈ D) : t.card = 3 := by
  induction h with
  | @triangle a b c h =>
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    rw [Finset.mem_singleton.1 ht]
    exact Finset.card_eq_three.2 ⟨a, b, c, h.1.1, h.1.2, h.2.1, rfl⟩
  | @notch a x b l D h hl hab ih =>
    rcases Finset.mem_insert.1 ht with rfl | ht
    · have := h.nodup
      simp only [List.nodup_cons, List.mem_cons, not_or] at this
      exact Finset.card_eq_three.2 ⟨a, x, b, this.1.1, this.1.2.1, this.2.1.1, rfl⟩
    · exact ih ht
  | glue h₁ h₂ hmeet ih₁ ih₂ => exact (Finset.mem_union.1 ht).elim ih₁ ih₂
  | rotate h ih => exact ih ht

/-- **A disc without protected vertices is carried to the cone over its rim.**  The triangles of
`R` outside meet it only along its rim. -/
theorem reach_cone [Infinite V] {P : Set V} (hP : P.Finite) (h : Disc w D) :
    ∀ {R : Finset (Finset V)} {c : V}, (∀ t ∈ D, ∀ y ∈ t, y ∉ P) → c ∉ P →
      (∀ t ∈ R ∪ D, c ∉ t) → (∀ t ∈ R, ∀ y ∈ t, ∀ s ∈ D, y ∈ s → y ∈ w) →
      (∀ t ∈ R, ∀ s ∈ D, ∀ y z, y ∈ t → z ∈ t → y ∈ s → z ∈ s → y ≠ z → IsSide w y z) →
      (∀ t ∈ D, t ∉ R) → Reach P (R ∪ D) (R ∪ cone c w) := by
  induction h with
  | @triangle a b c₀ h =>
    intro R c hD hcP hc hint hedge hdisj
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    have hcs := hc {a, b, c₀} (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcs
    have e₁ : R ∪ {{a, b, c₀}} = insert {a, b, c₀} R := by
      ext; simp [or_comm]
    have e₂ :
        R ∪ cone c [a, b, c₀] = insert {c, b, c₀} (insert {a, c, c₀} (insert {a, b, c} R)) := by
      have p₁ : ({a, c, c₀} : Finset V) = {c, c₀, a} := by ext; simp; tauto
      have p₂ : ({a, b, c} : Finset V) = {c, a, b} := by ext; simp; tauto
      rw [p₁, p₂]
      ext
      simp [cone_cons_cons, fan_cons_cons, fan_singleton]
      tauto
    rw [e₁, e₂]
    refine .single (Step.split ?_ (hdisj _ (by simp)) (fun t ht => hc t (by simp [ht])) hcP)
    simp [List.nodup_cons, h, Ne.symm hcs.1, Ne.symm hcs.2.1, Ne.symm hcs.2.2]
  | @notch a x b l D h hl hab ih =>
    intro R c hD hcP hc hint hedge hdisj
    have hnd := h.nodup
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    obtain ⟨⟨hax, hab', hal⟩, ⟨hxb, hxl⟩, hbl, -⟩ := hnd
    have hcA := hc {a, x, b} (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcA
    have h1 : ∀ t ∈ insert {a, x, b} R, ∀ y ∈ t, ∀ s ∈ D, y ∈ s → y ∈ a :: x :: b :: l := by
      intro t ht y hy s hs hys
      rcases Finset.mem_insert.1 ht with rfl | ht
      · simp at hy ⊢; tauto
      · have := hint t ht y hy s (Finset.mem_insert_of_mem hs) hys
        simp at this ⊢; tauto
    have h2 : ∀ t ∈ insert {a, x, b} R, ∀ s ∈ D, ∀ y z, y ∈ t → z ∈ t → y ∈ s → z ∈ s → y ≠ z →
        IsSide (a :: x :: b :: l) y z := by
      intro t ht s hs y z hy hz hys hzs hyz
      have hab₂ : ¬(a ∈ s ∧ b ∈ s) := fun e => hab s hs e.1 e.2
      rcases Finset.mem_insert.1 ht with rfl | ht
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hy hz
        have hax' : IsSide (a :: x :: b :: l) a x := Or.inl (by simp [sides_cons_cons])
        have hxb' : IsSide (a :: x :: b :: l) x b :=
          Or.inl (by simp [sides_cons_cons, pairs_cons_cons])
        rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl
        all_goals first
          | exact absurd rfl hyz
          | assumption
          | exact hax'.symm
          | exact hxb'.symm
          | exact absurd (And.intro hys hzs) hab₂
          | exact absurd (And.intro hzs hys) hab₂
      · have hs' := hedge t ht s (Finset.mem_insert_of_mem hs) y z hy hz hys hzs hyz
        simp only [IsSide, sides_cons_cons, List.cons_append, pairs_cons_cons, List.mem_cons,
          Prod.mk.injEq] at hs' ⊢
        rcases hs' with (⟨rfl, rfl⟩ | hs') | (⟨rfl, rfl⟩ | hs')
        · exact absurd ⟨hys, hzs⟩ hab₂
        · exact Or.inl (Or.inr (Or.inr hs'))
        · exact absurd ⟨hzs, hys⟩ hab₂
        · exact Or.inr (Or.inr (Or.inr hs'))
    have h3 : ∀ t ∈ D, t ∉ insert {a, x, b} R := fun t ht e => by
      rcases Finset.mem_insert.1 e with rfl | e
      · exact hab _ ht (by simp) (by simp)
      · exact hdisj t (Finset.mem_insert_of_mem ht) e
    have key := ih (R := insert {a, x, b} R) (c := c)
      (fun t ht => hD t (Finset.mem_insert_of_mem ht)) hcP
      (fun t ht => hc t (by simp at ht ⊢; tauto)) h1 h2 h3
    rw [show R ∪ insert {a, x, b} D = insert {a, x, b} R ∪ D by
      rw [Finset.union_insert, Finset.insert_union]]
    have hcw : c ∉ a :: x :: b :: l := fun e => by
      obtain ⟨t, ht, hct⟩ := h.exists_mem e
      exact hc t (Finset.mem_union_right _ (Finset.mem_insert_of_mem ht)) hct
    refine key.trans (reach_closeNotch (List.nodup_cons.2 ⟨hcw, h.nodup⟩) hl
      (fun t ht => hc t (Finset.mem_union_left _ ht)) (fun t ht hxt => ?_)
      (hD _ (Finset.mem_insert_self _ _) x (by simp)))
    have := hint t ht x hxt {a, x, b} (Finset.mem_insert_self _ _) (by simp)
    simp at this
    rcases this with e | e | e
    exacts [hax e.symm, hxb e, hxl e]
  | @glue u v l₁ l₂ D₁ D₂ h₁ h₂ hmeet ih₁ ih₂ =>
    intro R c hD hcP hc hint hedge hdisj
    have hW := Disc.glue h₁ h₂ hmeet
    have hne₁ : l₁ ≠ [] := fun e => by simpa [e] using h₁.three_le_length
    have hne₂ : l₂ ≠ [] := fun e => by simpa [e] using h₂.three_le_length
    obtain ⟨huv', hvl₁⟩ := List.nodup_cons.1 h₁.nodup
    obtain ⟨hvu', hul₂⟩ := List.nodup_cons.1 h₂.nodup
    simp only [List.mem_cons, List.nodup_cons, not_or] at huv' hvl₁ hvu' hul₂
    have hd₁ : ∀ y ∈ l₁, ∀ s ∈ D₂, y ∈ s → False := fun y hy s hs hys => by
      obtain ⟨t, ht, hyt⟩ := h₁.exists_mem (y := y) (by simp [hy])
      rcases hmeet t ht s hs y hyt hys with rfl | rfl
      exacts [huv'.2 hy, hvl₁.1 hy]
    have hd₂ : ∀ y ∈ l₂, ∀ s ∈ D₁, y ∈ s → False := fun y hy t ht hyt => by
      obtain ⟨s, hs, hys⟩ := h₂.exists_mem (y := y) (by simp [hy])
      rcases hmeet t ht s hs y hyt hys with rfl | rfl
      exacts [hul₂.1 hy, hvu'.2 hy]
    obtain ⟨a1, a2⟩ := outside_conditions (u := u) (v := v) (w := u :: v :: l₁) (D := D₁) (X := D₂)
      (by simp) (by simp) (Or.inl (by simp [sides_cons_cons]))
      (fun t ht y hy s hs => hint t ht y hy s (Finset.mem_union_left _ hs))
      (fun t ht s hs => hedge t ht s (Finset.mem_union_left _ hs))
      (fun y hy s hs hys => by
        simp only [List.mem_append, List.mem_cons] at hy ⊢
        rcases hy with (e | e) | e | e
        exacts [Or.inl e, (hd₂ y e s hs hys).elim, Or.inr (Or.inl e), Or.inr (Or.inr e)])
      (fun p hp => by
        rw [sides_glue, List.mem_append] at hp
        rcases hp with hp | hp
        · obtain ⟨m₁, m₂⟩ := mem_of_mem_pairs hp
          refine Or.inr fun y hy s hs hys => ?_
          have hy' : y ∈ u :: l₂ ++ [v] := by rcases hy with rfl | rfl <;> assumption
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy'
          rcases hy' with (e | e) | e
          exacts [Or.inl e, (hd₂ y e s hs hys).elim, Or.inr e]
        · exact Or.inl (by rw [sides_cons_cons]; exact List.mem_cons_of_mem _ hp))
      (fun t ht y hy s hs hys => hmeet s hs t ht y hys hy)
    have a3 : ∀ t ∈ D₁, t ∉ R ∪ D₂ := fun t ht e => by
      rcases Finset.mem_union.1 e with e | e
      · exact hdisj t (Finset.mem_union_left _ ht) e
      · have hsub : t ⊆ ({u, v} : Finset V) := fun y hy => by
          simpa using hmeet t ht t e y hy hy
        have := (Finset.card_le_card hsub).trans Finset.card_le_two
        rw [h₁.card_eq ht] at this
        omega
    have key₁ := ih₁ (R := R ∪ D₂) (c := c) (fun t ht => hD t (Finset.mem_union_left _ ht)) hcP
      (fun t ht => hc t (by simp only [Finset.mem_union] at ht ⊢; tauto))
      (fun t ht => a1 t (Finset.mem_union.1 ht)) (fun t ht => a2 t (Finset.mem_union.1 ht)) a3
    -- a name for the apex over the second disc
    obtain ⟨c', hc'⟩ := Infinite.exists_notMem_finset
      (insert c (hP.toFinset ∪ ((R ∪ (D₁ ∪ D₂)).biUnion id)))
    simp only [Finset.mem_insert, Finset.mem_union, Set.Finite.mem_toFinset, Finset.mem_biUnion,
      id, not_or, not_exists, not_and] at hc'
    obtain ⟨hcc', hc'P, hc'⟩ := hc'
    have hD₂c : ∀ s ∈ D₂, c ∉ s := fun s hs =>
      hc s (Finset.mem_union_right _ (Finset.mem_union_right _ hs))
    have hcw : c ∉ u :: l₂ ++ v :: l₁ := fun e => by
      obtain ⟨t, ht, hct⟩ := hW.exists_mem e
      exact hc t (Finset.mem_union_right _ ht) hct
    have hc'w : c' ∉ u :: l₂ ++ v :: l₁ := fun e => by
      obtain ⟨t, ht, hct⟩ := hW.exists_mem e
      exact hc' t (Or.inr (Finset.mem_union.1 ht)) hct
    obtain ⟨b1, b2⟩ := outside_conditions (u := u) (v := v) (w := v :: u :: l₂) (D := D₂)
      (X := cone c (u :: v :: l₁))
      (by simp) (by simp) (Or.inr (by simp [sides_cons_cons]))
      (fun t ht y hy s hs => hint t ht y hy s (Finset.mem_union_right _ hs))
      (fun t ht s hs => hedge t ht s (Finset.mem_union_right _ hs))
      (fun y hy s hs hys => by
        simp only [List.mem_append, List.mem_cons] at hy ⊢
        rcases hy with (e | e) | e | e
        exacts [Or.inr (Or.inl e), Or.inr (Or.inr e), Or.inl e, (hd₁ y e s hs hys).elim])
      (fun p hp => by
        rw [sides_glue, List.mem_append] at hp
        rcases hp with hp | hp
        · exact Or.inl (by rw [sides_cons_cons]; exact List.mem_cons_of_mem _ hp)
        · obtain ⟨m₁, m₂⟩ := mem_of_mem_pairs hp
          refine Or.inr fun y hy s hs hys => ?_
          have hy' : y ∈ v :: l₁ ++ [u] := by rcases hy with rfl | rfl <;> assumption
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy'
          rcases hy' with (e | e) | e
          exacts [Or.inr e, (hd₁ y e s hs hys).elim, Or.inl e])
      (fun t ht y hy s hs hys => by
        rcases (mem_of_mem_cone ht).2 y hy with rfl | e
        · exact absurd hys (hD₂c s hs)
        · simp only [List.mem_cons] at e
          rcases e with e | e | e
          exacts [Or.inl e, Or.inr e, (hd₁ y e s hs hys).elim])
    have b3 : ∀ t ∈ D₂, t ∉ R ∪ cone c (u :: v :: l₁) := fun t ht e => by
      rcases Finset.mem_union.1 e with e | e
      · exact hdisj t (Finset.mem_union_right _ ht) e
      · exact hD₂c t ht (mem_of_mem_cone e).1
    have key₂ := ih₂ (R := R ∪ cone c (u :: v :: l₁)) (c := c')
      (fun t ht => hD t (Finset.mem_union_right _ ht)) hc'P
      (fun t ht hct => by
        simp only [Finset.mem_union] at ht
        rcases ht with (ht | ht) | ht
        · exact hc' t (Or.inl ht) hct
        · rcases (mem_of_mem_cone ht).2 c' hct with e | e
          · exact hcc' e
          · exact hc'w (by simp only [List.mem_append, List.mem_cons] at e ⊢; tauto)
        · exact hc' t (Or.inr (Or.inr ht)) hct)
      (fun t ht => b1 t (Finset.mem_union.1 ht)) (fun t ht => b2 t (Finset.mem_union.1 ht)) b3
    rw [show R ∪ D₂ ∪ cone c (u :: v :: l₁) = R ∪ cone c (u :: v :: l₁) ∪ D₂ from
      Finset.union_right_comm _ _ _] at key₁
    rw [show R ∪ (D₁ ∪ D₂) = R ∪ D₂ ∪ D₁ by
      rw [Finset.union_comm D₁, Finset.union_assoc]]
    obtain ⟨s, hs, hus, hvs⟩ := h₁.exists_mem_side (p := (u, v)) (by simp [sides_cons_cons])
    refine (key₁.trans key₂).trans (reach_glueCones ?_ ⟨hne₁, hne₂⟩
      (fun t ht => hc t (Finset.mem_union_left _ ht)) (fun t ht => hc' t (Or.inl ht))
      ⟨fun t ht hut hvt => not_isSide_glue hW.nodup hne₁ hne₂ (hedge t ht s
        (Finset.mem_union_left _ hs) u v hut hvt hus hvs huv'.1),
      Or.inl (hD s (Finset.mem_union_left _ hs) u hus)⟩ hcP hc'P)
    have hnd := hW.nodup
    simp only [List.cons_append, List.nodup_cons, List.nodup_append, List.mem_append,
      List.mem_cons, not_or] at hnd hcw hc'w ⊢
    exact ⟨⟨Ne.symm hcc', hcw.1, hcw.2.2.1, hcw.2.2.2, hcw.2.1⟩,
      ⟨hc'w.1, hc'w.2.2.1, hc'w.2.2.2, hc'w.2.1⟩, ⟨hnd.1.2.1, hnd.1.2.2, hnd.1.1⟩,
      ⟨hvl₁.1, hvu'.2⟩, hvl₁.2, hul₂.2,
      fun y hy z hz e => hnd.2.2.2 z hz y (Or.inr hy) e.symm⟩
  | @rotate a l D h ih =>
    intro R c hD hcP hc hint hedge hdisj
    rw [cone_rotate]
    refine ih hD hcP hc (fun t ht y hy s hs hys => ?_) (fun t ht s hs y z hy hz hys hzs hyz => ?_)
      hdisj
    · have := hint t ht y hy s hs hys
      simp at this ⊢
      tauto
    · have := hedge t ht s hs y z hy hz hys hzs hyz
      simpa only [IsSide, mem_sides_rotate] using this

end Disc

end ShortProofs.TuraevViroExtended.DiscMoves
