/-
The outer chain of a leaf component of a product part.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Cap
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.InvolutionWalk
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.NodeTest
import Mathlib.Data.List.Nodup
import Mathlib.Data.ZMod.Basic

/-!
# The outer chain of a leaf

A component of a product part over a disc with fewer than four marked verticals meets the rest in
one run of sides. Walking along the rim of the base lists the regions of the run as an outer
chain, closed when the run is the whole rim, and the marked verticals then number as on a plate.

## Main results

* `PatternedComplex.IsProductSet.exists_runChain`: the chain of a walk along selected sides.
* `PatternedComplex.IsProductSet.exists_leafChain`: the outer chain and the count of the marks.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles

namespace PatternedComplex

variable {C : PatternedComplex} {V : Finset (Fin C.size)}

namespace IsProductSet

variable {h : C.IsProductSet V}

/-- Along sides listed once, in either direction, each region is listed once. -/
theorem nodup_flatMap_regions {l : List V} (hnd : (l ++ l.map h.sidePerm).Nodup) :
    ((l.map fun v => C.next v.1).flatMap fun d =>
      [d, C.next d, C.next (C.next d), C.next (C.next (C.next d))]).Nodup := by
  rw [List.flatMap_map, List.nodup_flatMap]
  obtain ⟨hnl, hna, hdisj⟩ := List.nodup_append.1 hnd
  refine ⟨fun v _ => ?_, ?_⟩
  · have h₁ := h.next_not_mem v.1 v.2
    have h₂ : C.next (C.next v.1) ∈ V := h.next_next_mem v.1 v.2
    have h₃ := h.next_not_mem _ h₂
    have h₄ : C.next (C.next (C.next (C.next v.1))) = v.1 := h.rim v.1 v.2
    have h₅ := h.next_next_ne v.1 v.2
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, h₄]
    refine ⟨⟨fun e => h₁ (e.symm ▸ h₂), fun e => h₅ (C.next.injective e).symm,
      fun e => h₁ (e.symm ▸ v.2)⟩, ⟨fun e => h₃ (e ▸ h₂), h₅⟩,
      fun e => h₃ (e.symm ▸ v.2), not_false⟩
  · refine (List.pairwise_iff_forall_sublist.2 fun {v w} hvw => ?_)
    have hne : v ≠ w := by simpa using hnl.sublist hvw
    have hv' : v ∈ l := hvw.subset (by simp)
    have hw' : w ∈ l := hvw.subset (by simp)
    have hne₁ : v ≠ h.sidePerm w := fun e => hdisj v hv' _ (List.mem_map_of_mem hw') e
    have hne₂ : h.sidePerm v ≠ w := fun e => hdisj w hw' _ (List.mem_map_of_mem hv') e.symm
    have hne₃ : h.sidePerm v ≠ h.sidePerm w := fun e => hne (h.sidePerm.injective e)
    intro d hd hd'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd hd'
    rw [h.rim v.1 v.2] at hd
    rw [h.rim w.1 w.2] at hd'
    have n₁ : ∀ u : V, C.next u.1 ∉ V := fun u => h.next_not_mem u.1 u.2
    rcases hd with rfl | rfl | rfl | rfl <;> rcases hd' with e | e | e | e
    · exact hne (Subtype.ext (C.next.injective e))
    · exact n₁ v (e ▸ (h.sidePerm w).2)
    · exact hne₁ (Subtype.ext (C.next.injective e))
    · exact n₁ v (e ▸ w.2)
    · exact n₁ w (e ▸ (h.sidePerm v).2)
    · exact hne₃ (Subtype.ext e)
    · exact n₁ (h.sidePerm w) (show C.next (C.next (C.next w.1)) ∈ V from e ▸ (h.sidePerm v).2)
    · exact hne₂ (Subtype.ext e)
    · exact hne₂ (Subtype.ext (C.next.injective e))
    · exact n₁ (h.sidePerm v) (show C.next (C.next (C.next v.1)) ∈ V from e ▸ (h.sidePerm w).2)
    · exact hne₃ (Subtype.ext (C.next.injective e))
    · exact n₁ (h.sidePerm v) (show C.next (C.next (C.next v.1)) ∈ V from e ▸ w.2)
    · exact n₁ w (e ▸ v.2)
    · exact hne₁ (Subtype.ext e)
    · exact n₁ (h.sidePerm w) (show C.next (C.next (C.next w.1)) ∈ V from e ▸ v.2)
    · exact hne (Subtype.ext e)

/-- Darts in one class of the base lie in one class of the complex. -/
theorem circleSetoid_of_gluePerm (hglue : ∀ d ∈ V, C.glue d ∈ V) {x y : V}
    (hxy : circleSetoid h.endPerm h.gluePerm x y) : circleSetoid C.flip C.glue x y :=
  (circleSetoid_le (r := Setoid.comap (Subtype.val : V → _) (circleSetoid C.flip C.glue))
    (fun z => circleSetoid_left C.flip C.glue z.1)
    fun z => by
      show circleSetoid C.flip C.glue z.1 (h.gluePerm z).1
      rw [coe_gluePerm hglue]
      exact circleSetoid_right C.flip C.glue z.1) hxy

open scoped Classical in
/-- **The walk along selected sides makes an outer chain.** It runs through an involution that
joins selected sides at unmarked ends, from a side it fixes to the other one it fixes. -/
theorem exists_runChain (hglue : ∀ d ∈ V, C.glue d ∈ V) (hf : C.HasFullEnds V)
    (hlake : ∀ d ∈ V, C.kind d ≠ .glued → C.kind d = .lake) {p : Fin C.size → Prop}
    (hside : ∀ d ∈ V, C.kind d ≠ .glued → (p (C.next (C.next d)) ↔ p d))
    (hmark : ∀ u v : V, C.kind u ≠ .glued → C.kind v ≠ .glued →
      circleSetoid h.endPerm h.gluePerm u v → u ≠ v → p u → (C.mark u = true ↔ ¬ p v))
    {b : Perm V} (hb : ∀ y, b (b y) = y) {x : V} (hbx : b x = x)
    (hSx : C.kind x ≠ .glued ∧ p x)
    (hmove : ∀ y, b y ≠ y → (C.kind y ≠ .glued ∧ p y) ∧ (C.kind (b y).1 ≠ .glued ∧ p (b y).1) ∧
      circleSetoid h.endPerm h.gluePerm y (b y)) :
    ∃ l : List V, l.head? = some (h.sidePerm x) ∧
      (∀ z ∈ l.getLast?, (C.kind z ≠ .glued ∧ p z) ∧ b z = z ∧ z ≠ x) ∧
      (∀ closed : Bool, (∀ z ∈ l.getLast?, if closed then
            C.mark x.1 = false ∧ C.boundaryMate z.1 = x.1
          else C.mark x.1 = true ∧ C.mark z.1 = true) →
        C.IsOuterChain (l.map fun v => C.next v.1) closed) ∧
      (∀ v ∈ l, C.kind v ≠ .glued ∧ p v) ∧
      ∀ v : V, circleSetoid h.sidePerm b x v → v ∈ l ∨ h.sidePerm v ∈ l := by
  have hB := isBorderedSurface_base (h := h) hglue
  set r₀ := h.sidePerm
  let S : V → Prop := fun y => C.kind y ≠ .glued ∧ p y
  have hS₀ : ∀ y, S y → S (r₀ y) := fun y hy => by
    refine ⟨?_, (hside y y.2 hy.1).2 hy.2⟩
    rw [coe_sidePerm, next_apply, C.kind_next, next_apply, C.kind_next]
    exact hy.1
  obtain ⟨l, hnd, hcover, hsteps, hhead, hlast⟩ := exists_walk hB.invol₀ hB.ne₀ hb hbx
  have hS : ∀ y z, circleSetoid r₀ b y z → (S y ↔ S z) := by
    intro y z hyz
    induction hyz with
    | rel y z hyz =>
      rcases hyz with rfl | rfl
      · exact ⟨hS₀ y, fun e => hB.invol₀ y ▸ hS₀ _ e⟩
      · by_cases hy : b y = y
        · rw [hy]
        · exact iff_of_true (hmove y hy).1 (hmove y hy).2.1
    | refl y => exact Iff.rfl
    | symm y z _ ih => exact ih.symm
    | trans y z w _ _ ih ih' => exact ih.trans ih'
  have hlS : ∀ v ∈ l, S v := fun v hv => (hS x v ((hcover v).1 (.inl hv))).1 hSx
  refine ⟨l, hhead, fun z hz => ⟨hlS z (List.mem_of_getLast? hz), hlast z hz⟩, ?_, hlS,
    fun v hv => (hcover v).2 hv⟩
  intro closed hends
  have hv : ∀ v ∈ l, C.kind v.1 = .lake ∧ C.kind (r₀ v).1 = .lake := fun v hv =>
    ⟨hlake v.1 v.2 (hlS v hv).1, hlake _ (r₀ v).2 (hS₀ v (hlS v hv)).1⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Ne, List.map_eq_nil_iff]
    rintro rfl
    simp at hhead
  · exact nodup_flatMap_regions hnd
  · intro o ho
    obtain ⟨v, hvl, rfl⟩ := List.mem_map.1 ho
    rw [next_apply, C.kind_next]
    exact (hv v hvl).1
  · intro o ho
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 ho
    rw [h.rim v.1 v.2]
  · intro o ho
    obtain ⟨v, hvl, rfl⟩ := List.mem_map.1 ho
    exact ⟨by rw [hf v.1 v.2, (hv v hvl).1]; rfl,
      by rw [hf _ (h.next_next_mem v.1 v.2), ← coe_sidePerm h v, (hv v hvl).2]; rfl⟩
  · intro q hq
    rw [← List.map_tail, List.zip_map] at hq
    obtain ⟨⟨v, w⟩, hvw, rfl⟩ := List.mem_map.1 hq
    obtain ⟨he, hne⟩ := hsteps _ hvw
    obtain ⟨hSv, hSv', hvc⟩ := hmove v hne
    simp only [Prod.map_fst, Prod.map_snd, h.rim v.1 v.2]
    have e : C.next (C.next w.1) = (b v).1 := congrArg Subtype.val he.symm
    rw [e]
    have hcirc := circleSetoid_of_gluePerm hglue hvc
    refine ⟨?_, ((eq_or_eq_boundaryMate hSv.1 hSv'.1 hcirc).resolve_left
      fun e' => hne (Subtype.ext e')).symm⟩
    rw [mark_eq_of_circleSetoid hcirc, Bool.eq_false_iff]
    exact fun hmk => (hmark v (b v) hSv.1 hSv'.1 hvc (Ne.symm hne) hSv.2).1 hmk hSv'.2
  · intro a ha z hz
    simp only [List.head?_map, hhead, Option.map_some, Option.mem_some_iff] at ha
    rw [List.getLast?_map] at hz
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hz
    subst ha
    have := hends u hu
    rw [show C.next (C.next (r₀ x).1) = x.1 from congrArg Subtype.val (hB.invol₀ x),
      h.rim u.1 u.2]
    exact this

section Leaf

variable (hglue : ∀ d ∈ V, C.glue d ∈ V) {p : Fin C.size → Prop}

include hglue in
/-- The other end of a chain of the base. -/
private noncomputable def farEnd (x : V) : V :=
  chainEnd h.endPerm h.gluePerm (isBorderedSurface_base hglue).invol₁
    (isBorderedSurface_base hglue).ne₁ (isBorderedSurface_base hglue).invol₂ x

/-- The far end of the far end is the start. -/
private theorem farEnd_farEnd (x : V) : farEnd (h := h) hglue (farEnd (h := h) hglue x) = x :=
  chainEnd_chainEnd _ _ _ x

/-- The far end of an unglued side is the unglued side at its other mate. -/
private theorem farEnd_spec {x : V} (hx : C.kind x ≠ .glued) :
    C.kind (farEnd (h := h) hglue x).1 ≠ .glued ∧
      circleSetoid h.endPerm h.gluePerm x (farEnd (h := h) hglue x) ∧
      farEnd (h := h) hglue x ≠ x ∧
      C.boundaryMate x = (farEnd (h := h) hglue x).1 ∧
      C.mark (farEnd (h := h) hglue x).1 = C.mark x := by
  have hB := isBorderedSurface_base (h := h) hglue
  have hfix := (gluePerm_eq_self_iff (h := h) hglue x).2 hx
  have hk : C.kind (farEnd (h := h) hglue x).1 ≠ .glued :=
    (gluePerm_eq_self_iff hglue _).1 (apply_chainEnd hB.invol₁ hB.ne₁ hB.invol₂ hfix)
  have hc : circleSetoid h.endPerm h.gluePerm x (farEnd (h := h) hglue x) :=
    circleSetoid_chainEnd hB.invol₁ hB.ne₁ hB.invol₂ hfix
  have hne : farEnd (h := h) hglue x ≠ x := chainEnd_ne hB.invol₁ hB.ne₁ hB.invol₂ hfix
  exact ⟨hk, hc, hne, ((eq_or_eq_boundaryMate hx hk
    (circleSetoid_of_gluePerm hglue hc)).resolve_left fun e => hne (Subtype.ext e)).symm,
    mark_eq_of_circleSetoid (circleSetoid_of_gluePerm hglue hc)⟩

/-- A selected side. -/
private def IsChosen (p : Fin C.size → Prop) (x : V) : Prop := C.kind x ≠ .glued ∧ p x

/-- The other side of a selected region is selected. -/
private theorem isChosen_sidePerm
    (hside : ∀ d ∈ V, C.kind d ≠ .glued → (p (C.next (C.next d)) ↔ p d)) {x : V}
    (hx : IsChosen p x) : IsChosen p (h.sidePerm x) := by
  refine ⟨?_, (hside x x.2 hx.1).2 hx.2⟩
  rw [coe_sidePerm, next_apply, C.kind_next, next_apply, C.kind_next]
  exact hx.1

open scoped Classical in
/-- The move to the far end between selected sides. -/
private noncomputable def runMove (p : Fin C.size → Prop) (x : V) : V :=
  if IsChosen p x ∧ IsChosen p (farEnd (h := h) hglue x) then farEnd (h := h) hglue x else x

/-- The move is an involution. -/
private theorem runMove_runMove : Function.Involutive (runMove (h := h) hglue p) := fun x => by
  by_cases hx : IsChosen p x ∧ IsChosen p (farEnd (h := h) hglue x)
  · simp [runMove, hx, farEnd_farEnd]
  · simp [runMove, hx]

/-- The pairing of selected sides at unmarked ends. -/
private noncomputable def runPerm (p : Fin C.size → Prop) : Perm V :=
  (runMove_runMove (h := h) hglue (p := p)).toPerm (runMove (h := h) hglue p)

/-- The pairing moves selected sides to their far ends only. -/
private theorem runPerm_spec {x : V} (hx : runPerm (h := h) hglue p x ≠ x) :
    IsChosen p x ∧ IsChosen p (farEnd (h := h) hglue x) ∧
      runPerm (h := h) hglue p x = farEnd (h := h) hglue x := by
  by_cases hx' : IsChosen p x ∧ IsChosen p (farEnd (h := h) hglue x)
  · exact ⟨hx'.1, hx'.2, by simp [runPerm, runMove, hx']⟩
  · exact absurd (by simp [runPerm, runMove, hx']) hx

/-- Linked selected sides lie on one walk of the pairing. -/
private theorem circleSetoid_runPerm {x y : V} (hxy : RunLinked h p x y) :
    circleSetoid h.sidePerm (runPerm (h := h) hglue p) x y := by
  have hB := isBorderedSurface_base (h := h) hglue
  set r₀ := h.sidePerm
  set b := runPerm (h := h) hglue p with hb
  set τ := farEnd (h := h) hglue with hτdef
  have hfix : ∀ x : V, C.kind x ≠ .glued → h.gluePerm x = x := fun x hx =>
    (gluePerm_eq_self_iff hglue x).2 hx
  induction hxy with
  | rel x y hxy =>
    obtain ⟨hkx, hky, hpx, hpy, rfl | hxy⟩ := hxy
    · exact circleSetoid_left r₀ b x
    rcases eq_or_eq_chainEnd hB.invol₁ hB.ne₁ hB.invol₂ (hfix x hkx) (hfix y hky) hxy with
      rfl | e
    · exact Setoid.refl' _ _
    · have hy : y = τ x := e
      have := circleSetoid_right r₀ b x
      rwa [show b x = y by
        subst hy
        simp [hb, runPerm, runMove, IsChosen, ← hτdef, hkx, hpx, hky, hpy]] at this
  | refl x => exact Setoid.refl' _ _
  | symm x y _ ih => exact Setoid.symm' _ ih
  | trans x y z _ _ ih ih' => exact Setoid.trans' _ ih ih'

include hglue in
/-- A change of the selection needs marks at both lakes. -/
private theorem mark_of_change (hlake : ∀ d ∈ V, C.kind d ≠ .glued → C.kind d = .lake)
    (hmark : ∀ u v : V, C.kind u ≠ .glued → C.kind v ≠ .glued →
      circleSetoid h.endPerm h.gluePerm u v → u ≠ v → p u → (C.mark u = true ↔ ¬ p v))
    {u v : V} (hu : C.kind u ≠ .glued) (hv : C.kind v ≠ .glued)
    (huv : circleSetoid h.endPerm h.gluePerm u v) (hpu : p u) (hpv : ¬ p v) :
    C.mark u = true ∧ C.kind u = .lake ∧ C.mark v = true ∧ C.kind v = .lake := by
  have hm' := (hmark u v hu hv huv (fun e => hpv (e ▸ hpu)) hpu).2 hpv
  exact ⟨hm', hlake u u.2 hu,
    (mark_eq_of_circleSetoid (circleSetoid_of_gluePerm hglue huv)).trans hm', hlake v v.2 hv⟩

open scoped Classical in
/-- The marked verticals as sides. -/
private theorem verticalMarks_eq_card : C.verticalMarks V =
    (Finset.univ.filter fun x : V => C.kind x.1 = .lake ∧ C.mark x.1 = true).card := by
  rw [verticalMarks, ← Finset.card_image_of_injective _ Subtype.val_injective]
  congr 1
  ext d
  simp [and_left_comm]

variable (hf : C.HasFullEnds V) (hlake : ∀ d ∈ V, C.kind d ≠ .glued → C.kind d = .lake)
  (hside : ∀ d ∈ V, C.kind d ≠ .glued → (p (C.next (C.next d)) ↔ p d))
  (hmark : ∀ u v : V, C.kind u ≠ .glued → C.kind v ≠ .glued →
    circleSetoid h.endPerm h.gluePerm u v → u ≠ v → p u → (C.mark u = true ↔ ¬ p v))
  (hall : ∀ x y, IsChosen p x → IsChosen p y →
    circleSetoid h.sidePerm (runPerm (h := h) hglue p) x y)

include hglue hf hlake hside hmark hall in
open scoped Classical in
/-- Sides selected all round make a closed chain. -/
private theorem exists_closedChain (hp : ∀ z : V, C.kind z ≠ .glued → p z)
    (hex : ∃ d ∈ V, C.kind d ≠ .glued ∧ p d) :
    ∃ (out : List (Fin C.size)) (lakes : Fin 3), C.IsOuterChain out (decide (lakes = 0)) ∧
      C.verticalMarks V = (![0, 4, 6] : Fin 3 → ℕ) lakes ∧
      (∀ o ∈ out, ∃ v ∈ V, C.kind v ≠ .glued ∧ p v ∧ o = C.next v) ∧
      ∀ v ∈ V, C.kind v ≠ .glued → p v →
        C.next v ∈ out ∨ C.next (C.next (C.next v)) ∈ out := by
  have hB := isBorderedSurface_base (h := h) hglue
  set r₀ := h.sidePerm
  set τ := farEnd (h := h) hglue with hτdef
  set b := runPerm (h := h) hglue p with hbdef
  set f := runMove (h := h) hglue p with hfdef
  let S : V → Prop := fun x => C.kind x ≠ .glued ∧ p x
  have hτ : ∀ x : V, τ (τ x) = x := farEnd_farEnd hglue
  have hτk : ∀ x : V, C.kind x ≠ .glued → C.kind (τ x).1 ≠ .glued :=
    fun x hx => (farEnd_spec hglue hx).1
  have hτc : ∀ x : V, C.kind x ≠ .glued → circleSetoid h.endPerm h.gluePerm x (τ x) :=
    fun x hx => (farEnd_spec hglue hx).2.1
  have hτne : ∀ x : V, C.kind x ≠ .glued → τ x ≠ x := fun x hx => (farEnd_spec hglue hx).2.2.1
  have hff : Function.Involutive f := runMove_runMove hglue
  have hbf : ∀ x, b x = f x := fun _ => rfl
  have hbτ : ∀ x, b x ≠ x → S x ∧ S (τ x) ∧ b x = τ x := fun x hx => runPerm_spec hglue hx
  have hS₀ : ∀ x, S x → S (r₀ x) := fun x hx => isChosen_sidePerm hside hx
  obtain ⟨d, hd, hk, hpd⟩ := hex
  let x : V := ⟨d, hd⟩
  have hxS : S x := ⟨hk, hpd⟩
  let f' : V → V := fun y => if y = x ∨ y = τ x then y else f y
  have hfx : ∀ y, S y → f y = τ y := fun y hy =>
    if_pos ⟨hy, hτk y hy.1, hp _ (hτk y hy.1)⟩
  have hff' : Function.Involutive f' := fun y => by
    by_cases hy : y = x ∨ y = τ x
    · simp [f', hy]
    · have hy' : ¬ (f y = x ∨ f y = τ x) := by
        rintro (e | e)
        · exact hy (.inr (by rw [← hfx x hxS, ← e, hff y]))
        · exact hy (.inl (by rw [← hff y, e, ← hfx x hxS, hff x]))
      simp [f', hy, hy', hff y]
  let b' : Perm V := hff'.toPerm f'
  have hclosed' : ∀ w, circleSetoid r₀ b' x w → b' w = w → S w → w = x ∨ w = τ x := by
    intro w _ hw hSw
    by_contra hn
    exact hτne w hSw.1 (by rwa [show b' w = τ w by simp [b', f', hn, hfx w hSw]] at hw)
  have hbx : b' x = x := by simp [b', f']
  obtain ⟨y, ⟨hyx, hby, hxy⟩, -⟩ := existsUnique_other_fixed (b := b') hB.invol₀ hB.ne₀ hff' hbx
  have hyS : S y := by
    have key : ∀ u v, circleSetoid r₀ b' u v → (S u ↔ S v) := by
      intro u v huv
      induction huv with
      | rel u v huv =>
        rcases huv with rfl | rfl
        · exact ⟨hS₀ u, fun e => hB.invol₀ u ▸ hS₀ _ e⟩
        · by_cases hu : u = x ∨ u = τ x
          · simp [b', f', hu]
          · by_cases hu' : S u ∧ S (τ u) <;>
              simp [b', f', hfdef, runMove, IsChosen, S, ← hτdef, hu, hu']
      | refl u => exact Iff.rfl
      | symm u v _ ih => exact ih.symm
      | trans u v w _ _ ih ih' => exact ih.trans ih'
    exact (key x y hxy).1 hxS
  have hyτ : y = τ x := (hclosed' y hxy hby hyS).resolve_left hyx
  obtain ⟨l, hhead, hlast, hchain, hlS, hcov⟩ := exists_runChain hglue hf hlake hside hmark
    (b := b') hff' hbx hxS fun w hw => by
      have hw' : ¬ (w = x ∨ w = τ x) := fun e => hw (by simp [b', f', e])
      have : b w ≠ w := fun e => hw (by simpa [b', f', hw', hbf] using e)
      obtain ⟨h₁, h₂, h₃⟩ := hbτ w this
      rw [show b' w = τ w by simpa [b', f', hw', hbf] using h₃]
      exact ⟨h₁, h₂, hτc w h₁.1⟩
  -- the walk left out at one end still reaches every selected side
  have hle : circleSetoid r₀ b ≤ circleSetoid r₀ b' := circleSetoid_le
    (circleSetoid_left r₀ b') fun w => by
      by_cases hw' : w = x ∨ w = τ x
      · rcases hw' with rfl | rfl
        · rw [show b x = τ x from hfx x hxS, ← hyτ]
          exact hxy
        · rw [show b (τ x) = x by rw [← hfx x hxS]; exact hff x, ← hyτ]
          exact Setoid.symm' _ hxy
      · have := circleSetoid_right r₀ b' w
        rwa [show b' w = b w by simp [b', f', hw', hbf]] at this
  have hnone : ∀ w : V, C.kind w ≠ .glued → C.mark w = false := fun w hw =>
    Bool.eq_false_iff.2 fun e =>
      (hmark w (τ w) hw (hτk w hw) (hτc w hw) (hτne w hw).symm (hp w hw)).1 e
        (hp _ (hτk w hw))
  refine ⟨_, 0, hchain (decide ((0 : Fin 3) = 0)) fun z hz => ?_, ?_, ?_, ?_⟩
  · obtain ⟨hzS, hbz, hzx⟩ := hlast z hz
    obtain rfl : z = τ x := by
      by_contra hn
      exact hτne z hzS.1 (by rwa [show b' z = τ z by simp [b', f', hn, hzx, hfx z hzS]] at hbz)
    simp only [decide_true, if_true]
    exact ⟨hnone x hk, (farEnd_spec hglue hzS.1).2.2.2.1.trans (congrArg Subtype.val (hτ x))⟩
  · rw [verticalMarks_eq_card,
      Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun w _ e => ?_)]
    · rfl
    · rw [hnone w (by simp [e.1])] at e
      simp at e
  · intro o ho
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ho
    exact ⟨v.1, v.2, (hlS v hv).1, (hlS v hv).2, rfl⟩
  · intro v hv hkv hpv
    rcases hcov ⟨v, hv⟩ (hle (hall x ⟨v, hv⟩ hxS ⟨hkv, hpv⟩)) with e | e
    exacts [.inl (List.mem_map.2 ⟨_, e, rfl⟩), .inr (List.mem_map.2 ⟨_, e, rfl⟩)]

include hglue hf hlake hside hmark hall in
open scoped Classical in
/-- Where the selection changes the chain is open. -/
private theorem exists_openChain (hc : C.IsBaseConnected V) (hχ : baseEuler h = 1)
    (hm : C.verticalMarks V < 8) (hp : ¬ ∀ z : V, C.kind z ≠ .glued → p z)
    (hex : ∃ d ∈ V, C.kind d ≠ .glued ∧ p d) :
    ∃ (out : List (Fin C.size)) (lakes : Fin 3), C.IsOuterChain out (decide (lakes = 0)) ∧
      C.verticalMarks V = (![0, 4, 6] : Fin 3 → ℕ) lakes ∧
      (∀ o ∈ out, ∃ v ∈ V, C.kind v ≠ .glued ∧ p v ∧ o = C.next v) ∧
      ∀ v ∈ V, C.kind v ≠ .glued → p v →
        C.next v ∈ out ∨ C.next (C.next (C.next v)) ∈ out := by
  have hB := isBorderedSurface_base (h := h) hglue
  set r₀ := h.sidePerm
  set τ := farEnd (h := h) hglue with hτdef
  set b := runPerm (h := h) hglue p with hbdef
  set f := runMove (h := h) hglue p with hfdef
  let S : V → Prop := fun x => C.kind x ≠ .glued ∧ p x
  have hτ : ∀ x : V, τ (τ x) = x := farEnd_farEnd hglue
  have hτk : ∀ x : V, C.kind x ≠ .glued → C.kind (τ x).1 ≠ .glued :=
    fun x hx => (farEnd_spec hglue hx).1
  have hτc : ∀ x : V, C.kind x ≠ .glued → circleSetoid h.endPerm h.gluePerm x (τ x) :=
    fun x hx => (farEnd_spec hglue hx).2.1
  have hτne : ∀ x : V, C.kind x ≠ .glued → τ x ≠ x := fun x hx => (farEnd_spec hglue hx).2.2.1
  have hff : Function.Involutive f := runMove_runMove hglue
  have hbf : ∀ x, b x = f x := fun _ => rfl
  have hbτ : ∀ x, b x ≠ x → S x ∧ S (τ x) ∧ b x = τ x := fun x hx => runPerm_spec hglue hx
  have hS₀ : ∀ x, S x → S (r₀ x) := fun x hx => isChosen_sidePerm hside hx
  have hfix : ∀ x : V, C.kind x ≠ .glued → h.gluePerm x = x := fun x hx =>
    (gluePerm_eq_self_iff hglue x).2 hx
  let M : Finset V := Finset.univ.filter fun x => C.kind x.1 = .lake ∧ C.mark x.1 = true
  have hm : M.card < 8 := verticalMarks_eq_card (V := V) ▸ hm
  obtain ⟨x, hxS, hxp⟩ : ∃ x : V, S x ∧ ¬ p (τ x) := by
    by_contra hn
    simp only [not_exists, not_and, not_not] at hn
    simp only [not_forall] at hp
    obtain ⟨z, hz, hpz⟩ := hp
    obtain ⟨d, hd, hk, hpd⟩ := hex
    have key : ∀ u v, boundarySetoid h.sidePerm h.endPerm h.gluePerm u v → (S u ↔ S v) := by
      intro u v huv
      induction huv with
      | rel u v huv =>
        obtain ⟨hu, hv, rfl | huv⟩ := huv
        · exact ⟨hS₀ u, fun e => hB.invol₀ u ▸ hS₀ _ e⟩
        have hku := (gluePerm_eq_self_iff hglue u).1 hu
        have hkv := (gluePerm_eq_self_iff hglue v).1 hv
        rcases eq_or_eq_chainEnd hB.invol₁ hB.ne₁ hB.invol₂ hu hv huv with rfl | e
        · exact Iff.rfl
        · obtain rfl : v = τ u := e
          exact ⟨fun e => ⟨hkv, hn u e⟩, fun e => ⟨hku, hτ u ▸ hn _ e⟩⟩
      | refl u => exact Iff.rfl
      | symm u v _ ih => exact ih.symm
      | trans u v w _ _ ih ih' => exact ih.trans ih'
    exact hpz ((key ⟨d, hd⟩ z (hB.boundarySetoid_of_eulerChar_eq_one
      (isConnected_base hglue hc) (baseEuler_eq_eulerChar.symm.trans hχ) (hfix _ hk)
      (hfix z hz))).1 ⟨hk, hpd⟩).2
  have hbx : b x = x := by simp [hbdef, runPerm, runMove, IsChosen, ← hτdef, hxp]
  obtain ⟨l, hhead, hlast, hchain, hlS, hcov⟩ := exists_runChain hglue hf hlake hside hmark
    (b := b) hff hbx hxS fun w hw => by
      obtain ⟨h₁, h₂, h₃⟩ := hbτ w hw
      rw [h₃]
      exact ⟨h₁, h₂, hτc w h₁.1⟩
  obtain ⟨z, hz⟩ : ∃ z, z ∈ l.getLast? := by
    cases hl : l.getLast? with
    | none =>
      rw [List.getLast?_eq_none_iff] at hl
      simp [hl] at hhead
    | some z => exact ⟨z, rfl⟩
  obtain ⟨hzS, hbz, hzx⟩ := hlast z hz
  have hzp : ¬ p (τ z) := fun e =>
    hτne z hzS.1 (by rwa [show b z = τ z by
      simp [hbdef, runPerm, runMove, IsChosen, ← hτdef, hzS.1, hzS.2, hτk z hzS.1, e]] at hbz)
  have hmx : x ∈ M ∧ τ x ∈ M ∧ z ∈ M ∧ τ z ∈ M := by
    have h₁ := mark_of_change (u := x) hglue hlake hmark hxS.1 (hτk x hxS.1) (hτc x hxS.1) hxS.2 hxp
    have h₂ := mark_of_change (u := z) hglue hlake hmark hzS.1 (hτk z hzS.1) (hτc z hzS.1) hzS.2 hzp
    simp [M, h₁, h₂]
  have hfour : 4 ≤ M.card := by
    have e : ({x, τ x, z, τ z} : Finset V).card = 4 := Finset.card_eq_four.2
      ⟨x, τ x, z, τ z, (hτne x hxS.1).symm, hzx.symm, fun e => hzp (e ▸ hxS.2),
        fun e => hxp (e.symm ▸ hzS.2), fun e => hzx ((Function.LeftInverse.injective hτ) e).symm,
        (hτne z hzS.1).symm, rfl⟩
    rw [← e]
    refine Finset.card_le_card fun w hw => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    exacts [hmx.1, hmx.2.1, hmx.2.2.1, hmx.2.2.2]
  have hMk : ∀ w ∈ M, C.kind w.1 ≠ .glued := fun w hw => by simp [(Finset.mem_filter.1 hw).2.1]
  have heven : (M.card : ZMod 2) = 0 := by
    rw [Finset.cast_card]
    refine Finset.sum_involution (fun w _ => τ w) (fun _ _ => by decide)
      (fun w hw _ => hτne w (hMk w hw)) (fun w hw => ?_) fun w _ => hτ w
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hlake _ (τ w).2 (hτk w (hMk w hw)),
      (farEnd_spec hglue (hMk w hw)).2.2.2.2.trans (Finset.mem_filter.1 hw).2.2⟩
  obtain ⟨lakes, hl0, hl⟩ : ∃ lakes : Fin 3, lakes ≠ 0 ∧
      M.card = (![0, 4, 6] : Fin 3 → ℕ) lakes := by
    obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff_even).1 heven
    rcases (show M.card = 4 ∨ M.card = 6 by omega) with e | e
    exacts [⟨1, by decide, e⟩, ⟨2, by decide, e⟩]
  refine ⟨_, lakes, hchain (decide (lakes = 0)) fun w hw => ?_,
    verticalMarks_eq_card.trans hl, ?_, ?_⟩
  · obtain rfl : w = z := Option.mem_unique hw hz
    rw [decide_eq_false hl0, if_neg (by simp)]
    exact ⟨(Finset.mem_filter.1 hmx.1).2.2, (Finset.mem_filter.1 hmx.2.2.1).2.2⟩
  · intro o ho
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ho
    exact ⟨v.1, v.2, (hlS v hv).1, (hlS v hv).2, rfl⟩
  · intro v hv hkv hpv
    rcases hcov ⟨v, hv⟩ (hall x ⟨v, hv⟩ hxS ⟨hkv, hpv⟩) with e | e
    exacts [.inl (List.mem_map.2 ⟨_, e, rfl⟩), .inr (List.mem_map.2 ⟨_, e, rfl⟩)]

open scoped Classical in
/-- **The chain of a leaf.** Over a disc with fewer than four marked verticals, sides selected by a
predicate that changes at marks only, with no mark between two of them, make one outer chain, and
the marked verticals number as on a plate of that chain. -/
theorem exists_leafChain (hglue : ∀ d ∈ V, C.glue d ∈ V) (hc : C.IsBaseConnected V)
    (hf : C.HasFullEnds V) (hlake : ∀ d ∈ V, C.kind d ≠ .glued → C.kind d = .lake)
    (hχ : baseEuler h = 1) (hm : C.verticalMarks V < 8) {p : Fin C.size → Prop}
    (hside : ∀ d ∈ V, C.kind d ≠ .glued → (p (C.next (C.next d)) ↔ p d))
    (hmark : ∀ u v : V, C.kind u ≠ .glued → C.kind v ≠ .glued →
      circleSetoid h.endPerm h.gluePerm u v → u ≠ v → p u → (C.mark u = true ↔ ¬ p v))
    (hex : ∃ d ∈ V, C.kind d ≠ .glued ∧ p d) :
    ∃ (out : List (Fin C.size)) (lakes : Fin 3), C.IsOuterChain out (decide (lakes = 0)) ∧
      C.verticalMarks V = (![0, 4, 6] : Fin 3 → ℕ) lakes ∧
      (∀ o ∈ out, ∃ v ∈ V, C.kind v ≠ .glued ∧ p v ∧ o = C.next v) ∧
      ∀ v ∈ V, C.kind v ≠ .glued → p v → C.next v ∈ out ∨ C.next (C.next (C.next v)) ∈ out := by
  have hall : ∀ x y : V, IsChosen p x → IsChosen p y →
      circleSetoid h.sidePerm (runPerm (h := h) hglue p) x y := fun x y hx hy =>
    circleSetoid_runPerm hglue (isConnected_run hglue hc hχ hm hside
      (fun u v hu hv huv => mark_of_change hglue hlake hmark hu hv huv) hx.1 hy.1 hx.2 hy.2)
  by_cases hp : ∀ z : V, C.kind z ≠ .glued → p z
  · exact exists_closedChain hglue hf hlake hside hmark hall hp hex
  · exact exists_openChain hglue hf hlake hside hmark hall hc hχ hm hp hex

end Leaf

end IsProductSet

end PatternedComplex

end NormalSurfaces.Knottedness
