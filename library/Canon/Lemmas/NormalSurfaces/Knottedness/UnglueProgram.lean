/-
Ungluing evaluated on codes of darts.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.CompressedProgram
import Canon.Lemmas.NormalSurfaces.Knottedness.Unglue

/-!
# Ungluing on codes

When darts are named by codes on which the maps of a complex are computed, so are they computed
for the complex with a set of regions unglued: the gluing and the kinds by a test of membership,
and the marks from the darts of the new edge, found by closing the dart under flip and gluing.

## Main definitions

* `Knottedness.UnglueMaps.glueCode`, `kindCode`, `edgeList`, `markCode`: the maps on codes.

## Main results

* `PatternedComplex.IsUngluable.glueCode_code`, `kindCode_code`, `markCode_code`.
* `UnglueMaps.polyTime_glueCode`, `polyTime_kindCode`, `polyTime_markCode`.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles Complexity Complexity.PCode

namespace UnglueMaps

variable {α : Type*} (inW : α → Bool) (flip glue : α → α) (kind : α → Fin 3) (mark : α → Bool)

/-- The gluing off the unglued regions. -/
def glueCode (u : α) : α := bif inW u then u else glue u

/-- The code of a kind after ungluing. -/
def kindCode (u : α) : Fin 3 := bif inW u then 1 else kind u

variable [DecidableEq α]

/-- The darts of the edge of the unglued complex at a dart, for edges no longer than the bound. -/
def edgeList (bound : ℕ) (u : α) : List α :=
  closeList (fun x => [flip x, glueCode inW glue x]) bound [u]

/-- The mark after ungluing: the old one, or a new lake and an old one at the edge. -/
def markCode (bound : ℕ) (u : α) : Bool :=
  mark u || ((edgeList inW flip glue bound u).any inW &&
    (edgeList inW flip glue bound u).any fun v => !inW v && decide (kind v = 1))

end UnglueMaps

namespace PatternedComplex.IsUngluable

open UnglueMaps

variable {C : PatternedComplex} {W : Finset (Fin C.size)} (hW : C.IsUngluable W)
variable {α : Type*} {code : Fin C.size → α} {inW : α → Bool} {L : List (Fin C.size)}

/-- The gluing on codes is that of the unglued complex. -/
theorem glueCode_code {glue : α → α} (hin : ∀ d ∈ L, inW (code d) = decide (d ∈ W))
    (hglue : ∀ d ∈ L, glue (code d) = code (C.glue d)) {d : Fin C.size} (hd : d ∈ L) :
    glueCode inW glue (code d) = code ((C.unglue hW).glue d) := by
  rw [glueCode, hin d hd, glue_unglue]
  by_cases h : d ∈ W
  · simp only [h, decide_true, cond_true, if_true]
  · simp only [h, decide_false, cond_false, if_false]
    exact hglue d hd

/-- The kinds on codes are those of the unglued complex. -/
theorem kindCode_code {kind : α → Fin 3} (hin : ∀ d ∈ L, inW (code d) = decide (d ∈ W))
    (hkind : ∀ d ∈ L, kind (code d) = (C.kind d).code) {d : Fin C.size} (hd : d ∈ L) :
    kindCode inW kind (code d) = ((C.unglue hW).kind d).code := by
  rw [kindCode, hin d hd]
  by_cases h : d ∈ W
  · rw [decide_eq_true h, cond_true, kind_unglue_of_mem hW h]
    rfl
  · rw [decide_eq_false h, cond_false, kind_unglue_of_not_mem hW h]
    exact hkind d hd

/-- The marks on codes are those of the unglued complex, on a short list closed under flip and
gluing. -/
theorem markCode_code [DecidableEq α] {flip glue : α → α} {kind : α → Fin 3} {mark : α → Bool}
    {bound : ℕ} (hlen : L.length ≤ bound) (hflipL : ∀ d ∈ L, C.flip d ∈ L)
    (hglueL : ∀ d ∈ L, C.glue d ∈ L) (hin : ∀ d ∈ L, inW (code d) = decide (d ∈ W))
    (hflip : ∀ d ∈ L, flip (code d) = code (C.flip d))
    (hglue : ∀ d ∈ L, glue (code d) = code (C.glue d))
    (hkind : ∀ d ∈ L, kind (code d) = (C.kind d).code)
    (hmark : ∀ d ∈ L, mark (code d) = C.mark d) {d : Fin C.size} (hd : d ∈ L) :
    markCode inW flip glue kind mark bound (code d) = (C.unglue hW).mark d := by
  let succs : α → List α := fun x => [flip x, UnglueMaps.glueCode inW glue x]
  have hkept : ∀ x ∈ L, hW.keptGlue x ∈ L := fun x hx => by
    rw [hW.keptGlue_apply]
    split_ifs
    exacts [hx, hglueL x hx]
  have hg : ∀ x ∈ L, UnglueMaps.glueCode inW glue (code x) = code (hW.keptGlue x) :=
    fun x hx => hW.glueCode_code hin hglue hx
  have hreach : ∀ u, IsReached succs [code d] u →
      ∃ x ∈ L, hW.splitEdgeSetoid d x ∧ code x = u := by
    rintro u ⟨a, ha, hr⟩
    obtain rfl := List.mem_singleton.1 ha
    induction hr with
    | refl => exact ⟨d, hd, hW.splitEdgeSetoid.refl' d, rfl⟩
    | tail _ h ih =>
      obtain ⟨x, hx, hdx, rfl⟩ := ih
      simp only [succs, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact ⟨C.flip x, hflipL x hx, hW.splitEdgeSetoid.trans' hdx (circleSetoid_left _ _ x),
          (hflip x hx).symm⟩
      · exact ⟨hW.keptGlue x, hkept x hx,
          hW.splitEdgeSetoid.trans' hdx (circleSetoid_right _ _ x), (hg x hx).symm⟩
  have hclass : ∀ x, hW.splitEdgeSetoid d x → x ∈ L ∧ IsReached succs [code d] (code x) := by
    intro x hx
    let T : Setoid (Fin C.size) := Setoid.ker fun x =>
      (x ∈ L ∧ IsReached succs [code d] (code x) : Prop)
    have hle : circleSetoid C.flip hW.keptGlue ≤ T := by
      refine circleSetoid_le (fun x => propext ⟨?_, ?_⟩) fun x => propext ⟨?_, ?_⟩
      · rintro ⟨h, a, ha, hr⟩
        exact ⟨hflipL x h, a, ha, hr.tail (by simp [succs, hflip x h])⟩
      · rintro ⟨h, a, ha, hr⟩
        have h' : x ∈ L := C.flip_flip x ▸ hflipL _ h
        exact ⟨h', a, ha, hr.tail (by simp [succs, hflip _ h, C.flip_flip])⟩
      · rintro ⟨h, a, ha, hr⟩
        exact ⟨hkept x h, a, ha, hr.tail (by simp [succs, hg x h])⟩
      · rintro ⟨h, a, ha, hr⟩
        have h' : x ∈ L := hW.keptGlue_keptGlue x ▸ hkept _ h
        exact ⟨h', a, ha, hr.tail (by simp [succs, hg _ h, hW.keptGlue_keptGlue])⟩
    exact (hle hx).mp ⟨hd, code d, List.mem_singleton_self _, .refl⟩
  have hclosed : isClosedUnder succs (closeList succs bound [code d]) = true :=
    isClosedUnder_closeList fun M hM hMr => by
      refine (List.Nodup.subperm (l₂ := L.map code) hM fun u hu => ?_).length_le.trans
        ((List.length_map code).le.trans hlen)
      obtain ⟨x, hx, -, rfl⟩ := hreach u (hMr u hu)
      exact List.mem_map_of_mem hx
  have hmem : ∀ u, u ∈ edgeList inW flip glue bound (code d) ↔
      ∃ x ∈ L, hW.splitEdgeSetoid d x ∧ code x = u := fun u => by
    refine (mem_closeList_iff hclosed).trans ⟨hreach u, ?_⟩
    rintro ⟨x, -, hdx, rfl⟩
    exact (hclass x hdx).2
  rw [Bool.eq_iff_iff, mark_unglue, IsUnglueMarked]
  simp only [markCode, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, hmem, hmark d hd,
    Bool.not_eq_true', decide_eq_true_eq]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨⟨_, ⟨x, hx, hdx, rfl⟩, hxW⟩, _, ⟨y, hy, hdy, rfl⟩, hyW, hk⟩
    rw [hin x hx, decide_eq_true_eq] at hxW
    rw [hin y hy, decide_eq_false_iff_not] at hyW
    exact ⟨x, y, hdx, hdy, hxW, hyW,
      RegionKind.code_injective ((hkind y hy).symm.trans hk)⟩
  · rintro ⟨x, y, hdx, hdy, hxW, hyW, hk⟩
    have hx := (hclass x hdx).1
    have hy := (hclass y hdy).1
    exact ⟨⟨_, ⟨x, hx, hdx, rfl⟩, (hin x hx).trans (decide_eq_true hxW)⟩, _, ⟨y, hy, hdy, rfl⟩,
      (hin y hy).trans (decide_eq_false hyW), by rw [hkind y hy, hk]; rfl⟩

end PatternedComplex.IsUngluable

namespace UnglueMaps

variable {γ α : Type} [PCode γ] [PCode α]
variable {inW : γ → α → Bool} {flip glue : γ → α → α} {kind : γ → α → Fin 3} {u : γ → α}

/-- The gluing after ungluing is computed in polynomial time. -/
theorem polyTime_glueCode (hin : PolyTime fun p : γ × α => inW p.1 p.2)
    (hglue : PolyTime fun p : γ × α => glue p.1 p.2) (hu : PolyTime u) :
    PolyTime fun c => glueCode (inW c) (glue c) (u c) :=
  PolyTime.bif (hin.comp (polyTime_id.prodMk hu)) hu (hglue.comp (polyTime_id.prodMk hu))

/-- The kind after ungluing is computed in polynomial time. -/
theorem polyTime_kindCode (hin : PolyTime fun p : γ × α => inW p.1 p.2)
    (hkind : PolyTime fun p : γ × α => kind p.1 p.2) (hu : PolyTime u) :
    PolyTime fun c => kindCode (inW c) (kind c) (u c) :=
  PolyTime.bif (hin.comp (polyTime_id.prodMk hu)) (polyTime_const 1)
    (hkind.comp (polyTime_id.prodMk hu))

/-- The mark after ungluing is computed in polynomial time, when the codes met along an edge are
small. -/
theorem polyTime_markCode [DecidableEq α] (heq : PolyTime fun p : α × α => decide (p.1 = p.2))
    {mark : γ → α → Bool} {bound : γ → ℕ} (hin : PolyTime fun p : γ × α => inW p.1 p.2)
    (hflip : PolyTime fun p : γ × α => flip p.1 p.2)
    (hglue : PolyTime fun p : γ × α => glue p.1 p.2)
    (hkind : PolyTime fun p : γ × α => kind p.1 p.2)
    (hmark : PolyTime fun p : γ × α => mark p.1 p.2)
    (hbound : PolyTime fun c => List.replicate (bound c) ()) (hu : PolyTime u) (q : Polynomial ℕ)
    (hq : ∀ c b, IsReached (fun x => [flip c x, glueCode (inW c) (glue c) x]) [u c] b →
      size b ≤ q.eval (size c)) :
    PolyTime fun c => markCode (inW c) (flip c) (glue c) (kind c) (mark c) (bound c) (u c) := by
  have hL : PolyTime fun c => edgeList (inW c) (flip c) (glue c) (bound c) (u c) :=
    polyTime_closeList heq
      (hflip.cons ((polyTime_glueCode (inW := fun p : γ × α => inW p.1)
        (glue := fun p : γ × α => glue p.1) (hin.comp (PolyTime.fst'.fst.prodMk PolyTime.snd'))
        (hglue.comp (PolyTime.fst'.fst.prodMk PolyTime.snd')) PolyTime.snd').cons
          (polyTime_const [])))
      hbound (hu.cons (polyTime_const [])) q hq
  have hany := fun {p : γ → α → Bool} (hp : PolyTime fun x : γ × α => p x.1 x.2) =>
    ((PolyTime.all (p := fun c x => !p c x) hp.bnot hL).bnot).congr
      (g := fun c => (edgeList (inW c) (flip c) (glue c) (bound c) (u c)).any (p c)) fun c => by
        simp [List.all_eq_not_any_not]
  have hor := PolyTime.of_finite fun x : Bool × Bool => x.1 || x.2
  exact hor.comp ((hmark.comp (polyTime_id.prodMk hu)).prodMk ((hany hin).band
    (hany (p := fun c v => !inW c v && decide (kind c v = 1)) (hin.bnot.band
      ((PolyTime.of_fin fun k : Fin 3 => decide (k = 1)).comp hkind)))))

end UnglueMaps

end NormalSurfaces.Knottedness
