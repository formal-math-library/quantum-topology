/-
A complex is useful when a closed part and the product parts left out are.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.EdgeClasses
import Canon.Lemmas.NormalSurfaces.Knottedness.Product.Circle
import Canon.Lemmas.NormalSurfaces.Knottedness.Purge

/-!
# Usefulness from parts

A walk stays in one part of a complex that is closed under the three maps, and so do the cochains
and the lines of marks, so usefulness may be shown part by part. A part of product cells with
useful bases is useful by itself.

## Main results

* `IsClosedList.isPiUseful_of_restrict`: from a closed list and the walks off it.
* `exists_isProductPart`: a useful product set closed under the gluing is a product part.
* `isTrivialWalk_of_productDarts`: walks in product cells with useful bases.
* `isPiUseful_of_parts`: from the complex on what is no product cell.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex}

/-- A property kept along rims and across edges holds at every crossing of a path. -/
theorem IsPath.forall_mem {P : Fin C.size → Prop} (hnext : ∀ d, P d → P (C.next d))
    (hmate : ∀ d, P d → P (C.boundaryMate d)) {x y : Fin C.size} {l : List (Fin C.size)}
    (hp : C.IsPath x l y) (hx : P x) : ∀ d ∈ l, P d := by
  induction l generalizing x with
  | nil => simp
  | cons d l ih =>
    have hd : P d := by
      obtain ⟨n, rfl⟩ := hp.1.exists_nat_pow_eq
      clear hp
      induction n with
      | zero => exact hx
      | succ n ih' => rw [pow_succ', Perm.mul_apply]; exact hnext _ ih'
    exact List.forall_mem_cons.2 ⟨hd, ih hp.2 (hmate d hd)⟩

namespace IsClosedList

variable {L : List (Fin C.size)} (hL : C.IsClosedList L)

include hL

/-- A closed list holds a dart exactly when it holds the next one. -/
theorem next_mem_iff (d : Fin C.size) : C.next d ∈ L ↔ d ∈ L := by
  rw [next_apply, hL.rot_mem_iff, hL.flip_mem_iff]

/-- A closed list holds a dart exactly when it holds the one across. -/
theorem boundaryMate_mem_iff (d : Fin C.size) : C.boundaryMate d ∈ L ↔ d ∈ L :=
  Eq.to_iff ((circleSetoid_le (r := Setoid.ker fun x => x ∈ L)
    (fun x => propext (hL.flip_mem_iff x).symm) (fun x => propext (hL.glue_mem_iff x).symm))
    (circleSetoid_boundaryMate d)).symm

/-- The dart at a place of the list. -/
def placeDart (i : Fin (C.restrict L hL).size) : Fin C.size :=
  L.get i

/-- Different places hold different darts. -/
theorem placeDart_injective : Function.Injective hL.placeDart :=
  hL.get_injective

/-- The darts at the places are listed. -/
theorem placeDart_mem (i : Fin (C.restrict L hL).size) : hL.placeDart i ∈ L :=
  List.get_mem L i

/-- The listed darts have places. -/
theorem exists_placeDart {d : Fin C.size} (hd : d ∈ L) : ∃ i, hL.placeDart i = d :=
  List.get_of_mem hd

/-- The rotation on the places. -/
theorem placeDart_rot (i : Fin (C.restrict L hL).size) :
    hL.placeDart ((C.restrict L hL).rot i) = C.rot (hL.placeDart i) :=
  get_restrict_rot hL i

/-- The flip on the places. -/
theorem placeDart_flip (i : Fin (C.restrict L hL).size) :
    hL.placeDart ((C.restrict L hL).flip i) = C.flip (hL.placeDart i) :=
  get_restrict_flip hL i

/-- The gluing on the places. -/
theorem placeDart_glue (i : Fin (C.restrict L hL).size) :
    hL.placeDart ((C.restrict L hL).glue i) = C.glue (hL.placeDart i) :=
  get_restrict_glue hL i

/-- The next dart on the places. -/
theorem placeDart_next (i : Fin (C.restrict L hL).size) :
    hL.placeDart ((C.restrict L hL).next i) = C.next (hL.placeDart i) := by
  simp only [next_apply, hL.placeDart_rot, hL.placeDart_flip]

/-- The dart across on the places. -/
theorem placeDart_boundaryMate (i : Fin (C.restrict L hL).size) :
    hL.placeDart ((C.restrict L hL).boundaryMate i) = C.boundaryMate (hL.placeDart i) := by
  by_cases hi : C.kind (hL.placeDart i) = .glued
  · rw [boundaryMate_of_glued hi]
    exact congrArg hL.placeDart (boundaryMate_of_glued (C := C.restrict L hL) hi)
  · have hm := kind_boundaryMate_ne (C := C.restrict L hL) (d := i) hi
    have hc : circleSetoid C.flip C.glue (hL.placeDart i)
        (hL.placeDart ((C.restrict L hL).boundaryMate i)) :=
      circleSetoid_le (α := ⇑(C.restrict L hL).flip) (τ := ⇑(C.restrict L hL).glue)
        (r := Setoid.comap hL.placeDart (circleSetoid C.flip C.glue))
        (fun x => by
          change circleSetoid C.flip C.glue (hL.placeDart x)
            (hL.placeDart ((C.restrict L hL).flip x))
          rw [hL.placeDart_flip]
          exact circleSetoid_left _ _ _)
        (fun x => by
          change circleSetoid C.flip C.glue (hL.placeDart x)
            (hL.placeDart ((C.restrict L hL).glue x))
          rw [hL.placeDart_glue]
          exact circleSetoid_right _ _ _)
        (circleSetoid_boundaryMate (C := C.restrict L hL) i)
    exact (eq_or_eq_boundaryMate hi hm hc).resolve_left fun e =>
      boundaryMate_ne (C := C.restrict L hL) hi (hL.placeDart_injective e)

/-- The turn on the places. -/
theorem placeDart_turn_pow (n : ℕ) (i : Fin (C.restrict L hL).size) :
    hL.placeDart (((C.restrict L hL).turn ^ n) i) = (C.turn ^ n) (hL.placeDart i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, turn_apply, turn_apply,
      hL.placeDart_next, hL.placeDart_boundaryMate, ih]

/-- The turn by one. -/
theorem placeDart_turn (i : Fin (C.restrict L hL).size) :
    hL.placeDart ((C.restrict L hL).turn i) = C.turn (hL.placeDart i) := by
  simpa using hL.placeDart_turn_pow 1 i

/-- From the group of the faces of the listed darts to that of the complex. -/
noncomputable def faceHom : (C.restrict L hL).FacePi →* C.FacePi :=
  FaceCochain.hom
    { corner := fun i => C.faceCorner (hL.placeDart i)
      crossing_mate := fun i hk hm => by
        have := C.faceCochain.crossing_mate (hL.placeDart i) hk hm
        simp only [crossing, hL.placeDart_boundaryMate, hL.placeDart_turn]
        exact this }

/-- The potentials at the corners on the places. -/
theorem faceHom_faceCorner (i : Fin (C.restrict L hL).size) :
    hL.faceHom ((C.restrict L hL).faceCorner i) = C.faceCorner (hL.placeDart i) :=
  FaceCochain.hom_corner _ i

/-- The values in the faces on the places. -/
theorem faceHom_faceValue (s : List (Fin (C.restrict L hL).size)) :
    hL.faceHom ((C.restrict L hL).faceValue s) = C.faceValue (s.map hL.placeDart) := by
  rw [faceValue, map_walkValue, faceValue, walkValue, walkValue, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [crossing, Function.comp_apply]
  rw [show hL.faceHom ((C.restrict L hL).faceCochain.corner i) = C.faceCorner (hL.placeDart i) from
    hL.faceHom_faceCorner i, show hL.faceHom ((C.restrict L hL).faceCochain.corner
      ((C.restrict L hL).turn i)) = C.faceCorner (hL.placeDart ((C.restrict L hL).turn i)) from
    hL.faceHom_faceCorner _, hL.placeDart_turn]
  rfl

/-- Sectors of the listed darts are sectors. -/
theorem sector {x y : Fin (C.restrict L hL).size} (hs : (C.restrict L hL).Sector x y) :
    C.Sector (hL.placeDart x) (hL.placeDart y) := by
  obtain ⟨hx, hy, n, hn, e, hm⟩ := hs
  refine ⟨hx, hy, n, hn, by rw [← hL.placeDart_turn_pow, e], fun i h₀ h₁ => ?_⟩
  rw [← hL.placeDart_turn_pow]
  exact hm i h₀ h₁

/-- Slides on the listed darts are slides. -/
theorem slide {d d' : Fin (C.restrict L hL).size} {a b : (C.restrict L hL).FacePi}
    (hs : (C.restrict L hL).Slide d a d' b) :
    C.Slide (hL.placeDart d) (hL.faceHom a) (hL.placeDart d') (hL.faceHom b) := by
  induction hs with
  | refl d => simpa using Slide.refl (C := C) (hL.placeDart d)
  | @vertex d x h₁ h₂ h₃ =>
    simp only [map_mul, map_inv, hL.faceHom_faceCorner, hL.placeDart_boundaryMate,
      hL.placeDart_turn]
    exact .vertex (hL.sector h₁) (hL.sector h₂) (fun e => h₃ (hL.placeDart_injective e))
  | reverse _ ih =>
    simp only [map_inv, hL.placeDart_boundaryMate]
    exact ih.reverse
  | symm _ ih =>
    simp only [map_inv]
    exact ih.symm
  | trans _ _ ih ih' =>
    simp only [map_mul]
    exact ih.trans ih'

/-- Trivial walks on the listed darts are trivial. -/
theorem isTrivialWalk_map {m : List (Fin (C.restrict L hL).size)}
    (hm : (C.restrict L hL).IsTrivialWalk m) :
    C.IsTrivialWalk (m.map hL.placeDart) := by
  have hunmarked : ∀ s : List (Fin (C.restrict L hL).size),
      (∀ e ∈ s, (C.restrict L hL).mark e = false) →
      ∀ e ∈ s.map hL.placeDart, C.mark e = false := fun s hs e he => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
    exact hs i hi
  cases hm with
  | null h₁ h₂ => exact .null (hunmarked m h₁) (by rw [← hL.faceHom_faceValue, h₂, map_one])
  | @line n d x s t a b e hd hx hst hsl e₁ e₂ =>
    refine .line n (d := hL.placeDart d) (x := hL.placeDart x) (s := s.map hL.placeDart)
      (t := t.map hL.placeDart) ?_ hd hx
      (by rw [← List.map_append]; exact hunmarked _ hst) (hL.slide hsl) ?_ ?_
    · have := congrArg (List.map hL.placeDart) e
      rw [List.map_rotate] at this
      simpa [hL.placeDart_boundaryMate] using this
    · rw [← hL.faceHom_faceValue, ← map_mul, e₁, map_one]
    · rw [← hL.faceHom_faceValue, ← map_mul, e₂, map_one]
  | tripod n d x s a b e hd hs hx hform =>
    refine .tripod n (hL.placeDart ∘ d) (hL.placeDart ∘ x) (fun i => (s i).map hL.placeDart)
      (hL.faceHom ∘ a)
      (hL.faceHom ∘ b) ?_ hd (fun i => hunmarked _ (hs i)) (hL.placeDart_injective.comp hx) ?_
    · have := congrArg (List.map hL.placeDart) e
      rw [List.map_rotate] at this
      simpa using this
    · refine hform.imp (fun h i => ?_) fun h i => ?_ <;> obtain ⟨h₁, h₂, h₃⟩ := h i <;>
        refine ⟨hL.sector h₁, ?_, ?_⟩
      · exact hL.slide h₂
      · simpa [hL.faceHom_faceValue, hL.faceHom_faceCorner, hL.placeDart_turn] using
          congrArg hL.faceHom h₃
      · have := hL.slide h₂
        rwa [hL.placeDart_boundaryMate] at this
      · simpa [hL.faceHom_faceValue, hL.faceHom_faceCorner, hL.placeDart_turn] using
          congrArg hL.faceHom h₃

open scoped Classical in
/-- The universal cochain of the listed darts, trivial off the list. -/
noncomputable def partCochain : C.Cochain (C.restrict L hL).Pi :=
  let D := C.restrict L hL
  let ext : (Fin (C.restrict L hL).size → D.Pi) → Fin C.size → D.Pi := fun q x =>
    if hx : x ∈ L then q (hL.placeEquiv ⟨x, hx⟩) else 1
  have hext : ∀ q i, ext q (hL.placeDart i) = q i := fun q i => by
    simp only [ext]
    rw [dif_pos (hL.placeDart_mem i)]
    exact congrArg q (hL.placeEquiv.eq_symm_apply.1 (Subtype.ext (hL.placeEquiv_symm i).symm))
  have hout : ∀ q x, x ∉ L → ext q x = 1 := fun q x hx => dif_neg hx
  { cross := ext D.piCochain.cross
    edge := ext D.piCochain.edge
    corner := ext D.piCochain.corner
    cross_next := fun d => by
      by_cases hd : d ∈ L
      · obtain ⟨i, rfl⟩ := hL.exists_placeDart hd
        rw [← hL.placeDart_next, hext, hext]
        exact D.piCochain.cross_next i
      · rw [hout _ _ hd, hout _ _ (mt (hL.next_mem_iff d).1 hd)]
    cross_glue := fun d hk => by
      by_cases hd : d ∈ L
      · obtain ⟨i, rfl⟩ := hL.exists_placeDart hd
        rw [← hL.placeDart_glue, hext, hext]
        exact D.piCochain.cross_glue i hk
      · rw [hout _ _ hd, hout _ _ (mt (hL.glue_mem_iff d).1 hd), one_mul]
    edge_step := fun d hk => by
      by_cases hd : d ∈ L
      · obtain ⟨i, rfl⟩ := hL.exists_placeDart hd
        rw [← hL.placeDart_glue, ← hL.placeDart_flip, hext, hext, hext]
        exact D.piCochain.edge_step i hk
      · rw [hout _ _ hd, hout _ _ hd, hout _ _ fun e =>
          hd ((hL.glue_mem_iff d).1 ((hL.flip_mem_iff _).1 e)), one_mul]
    edge_corner := fun d hk => by
      by_cases hd : d ∈ L
      · obtain ⟨i, rfl⟩ := hL.exists_placeDart hd
        rw [crossing, ← hL.placeDart_turn, ← hL.placeDart_boundaryMate, ← hL.placeDart_flip, hext,
          hext, hext, hext]
        exact D.piCochain.edge_corner i hk
      · have ht : C.turn d ∉ L := by
          rwa [turn_apply, hL.next_mem_iff, hL.boundaryMate_mem_iff]
        rw [crossing, hout _ _ (mt (hL.flip_mem_iff d).1 hd),
          hout _ _ (mt (hL.boundaryMate_mem_iff d).1 hd), hout _ _ hd, hout _ _ ht] }

/-- The part cochain gives a walk on the list its value there. -/
theorem hom_partCochain_piValue (m : List (Fin (C.restrict L hL).size)) :
    hL.partCochain.hom (C.piValue (m.map hL.placeDart)) = (C.restrict L hL).piValue m := by
  have hext : ∀ i,
      hL.partCochain.corner (hL.placeDart i) = (C.restrict L hL).piCochain.corner i := by
    intro i
    simp only [partCochain]
    rw [dif_pos (hL.placeDart_mem i)]
    exact congrArg _ (hL.placeEquiv.eq_symm_apply.1 (Subtype.ext (hL.placeEquiv_symm i).symm))
  rw [piValue, Cochain.hom_walkValue, piValue, walkValue, walkValue, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, crossing, ← hL.placeDart_turn, hext]

/-- **A walk on the list is trivial when the listed darts make a useful complex.** -/
theorem isTrivialWalk (hU : (C.restrict L hL).IsPiUseful) {l : List (Fin C.size)}
    (hl : C.IsWalk l) (hmem : ∀ d ∈ l, d ∈ L) (hc : l.countP C.mark ≤ 3)
    (hpi : C.piValue l = 1) : C.IsTrivialWalk l := by
  obtain ⟨m, rfl⟩ : ∃ m : List (Fin (C.restrict L hL).size), m.map hL.placeDart = l := by
    clear hl hc hpi
    induction l with
    | nil => exact ⟨[], rfl⟩
    | cons d l ih =>
      obtain ⟨i, rfl⟩ := hL.exists_placeDart (hmem d List.mem_cons_self)
      obtain ⟨m, rfl⟩ := ih fun e he => hmem e (List.mem_cons_of_mem _ he)
      exact ⟨i :: m, rfl⟩
  refine hL.isTrivialWalk_map (hU m ⟨fun i hi => hl.1 _ (List.mem_map.2 ⟨i, hi, rfl⟩), ?_⟩ ?_ ?_)
  · intro p hp
    have hp' : (hL.placeDart p.1, hL.placeDart p.2) ∈
        (m.map hL.placeDart).zip ((m.map hL.placeDart).rotate 1) := by
      rw [← List.map_rotate, List.zip_map]
      exact List.mem_map.2 ⟨p, hp, rfl⟩
    have hs := hl.2 _ hp'
    rw [← hL.placeDart_boundaryMate] at hs
    obtain ⟨n, hn⟩ := hs.exists_nat_pow_eq
    change _ = hL.placeDart p.2 at hn
    refine ⟨n, hL.placeDart_injective ?_⟩
    rw [zpow_natCast, ← hn]
    clear hn
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, hL.placeDart_next, ih]
  · rw [List.countP_map] at hc
    exact hc
  · rw [← hL.hom_partCochain_piValue, hpi, map_one]

/-- **Useful from parts**: the listed darts make a useful complex and the walks off the list are
trivial. -/
theorem isPiUseful_of_restrict (hU : (C.restrict L hL).IsPiUseful)
    (hrest : ∀ l, C.IsWalk l → (∀ d ∈ l, d ∉ L) → l.countP C.mark ≤ 3 → C.piValue l = 1 →
      C.IsTrivialWalk l) : C.IsPiUseful := by
  intro l hl hc hpi
  obtain ⟨-, rfl | ⟨x, hx⟩⟩ := isWalk_iff.1 hl
  · exact .null (by simp) faceValue_nil
  by_cases hxL : x ∈ L
  · exact hL.isTrivialWalk hU hl (hx.forall_mem (fun d => (hL.next_mem_iff d).2)
      (fun d => (hL.boundaryMate_mem_iff d).2) hxL) hc hpi
  · exact hrest l hl (hx.forall_mem (fun d => mt (hL.next_mem_iff d).1)
      (fun d => mt (hL.boundaryMate_mem_iff d).1) hxL) hc hpi

end IsClosedList

open scoped Classical in
/-- A product set with full ends that is closed under the gluing is a product part, caps being
separate. -/
theorem exists_isProductPart (hS : C.HasSeparateCaps) {V : Finset (Fin C.size)}
    (h : C.IsProductSet V) (hglue : ∀ d ∈ V, C.glue d ∈ V) (hfull : C.HasFullEnds V) :
    ∃ top, C.IsProductPart V top := by
  obtain ⟨ε, hf, hs⟩ := exists_alternating (a := h.endPerm) (b := h.sidePerm)
    (fun x => Subtype.ext (C.flip_flip x.1)) (fun x e => C.flip_ne x.1 (congrArg Subtype.val e))
    fun x => Subtype.ext (h.rim x.1 x.2)
  refine ⟨fun d => if hd : d ∈ V then ε ⟨d, hd⟩ else false,
    { toIsProductSet := h
      glue_vert := hglue
      kind_ne_cap := fun v hv hk => ?_
      mark_next := hfull
      top_flip := fun v hv => by
        rw [dif_pos (h.flip_mem v hv), dif_pos hv]
        exact hf ⟨v, hv⟩
      top_opposite := fun v hv => by
        rw [opposite_apply, dif_pos (h.next_next_mem v hv), dif_pos hv]
        exact hs ⟨v, hv⟩ fun e => h.next_next_ne v hv (congrArg Subtype.val e) }⟩
  have hk₁ : C.kind (C.next v) = .cap := (C.kind_next v).trans hk
  have hend := h.kind_end v hv
  have hc : circleSetoid C.flip C.glue (C.flip (C.next v)) (C.next v) := by
    have := circleSetoid_left C.flip C.glue (C.flip (C.next v))
    rwa [C.flip_flip] at this
  rcases eq_or_eq_boundaryMate (by rw [hend]; decide) (by rw [hk₁]; decide) hc with e | e
  · exact C.flip_ne _ e.symm
  · have := hS _ hend
    rw [← e, hk₁] at this
    cases this

/-- **A null walk with few crossings in product cells with useful bases is trivial.** -/
theorem isTrivialWalk_of_productDarts (hS : C.HasSeparateCaps) {V : Finset (Fin C.size)}
    (hglue : ∀ d ∈ V, C.glue d ∈ V)
    (hcomp : ∀ d ∈ V, ∃ h : C.IsProductSet (baseComponent V d), IsUsefulBase _ _ h)
    {l : List (Fin C.size)} (hl : C.IsWalk l) (hmem : ∀ d ∈ l, d ∈ C.productDarts V)
    (hc : l.countP C.mark ≤ 3) (hpi : C.piValue l = 1) : C.IsTrivialWalk l := by
  classical
  obtain ⟨-, rfl | ⟨x, hx⟩⟩ := isWalk_iff.1 hl
  · exact .null (by simp) faceValue_nil
  cases l with
  | nil => exact .null (by simp) faceValue_nil
  | cons d t =>
    have hd : ∃ v ∈ V, d = v ∨ d = C.rot v ∨ d = C.rot (C.rot v) := by
      have := hmem d List.mem_cons_self
      simp only [productDarts, Finset.mem_union, Finset.mem_image] at this
      rcases this with (h | ⟨v, hv, e⟩) | ⟨v, hv, e⟩
      · exact ⟨d, h, .inl rfl⟩
      · exact ⟨v, hv, .inr (.inl e.symm)⟩
      · exact ⟨v, hv, .inr (.inr e.symm)⟩
    obtain ⟨v, hv, hdv⟩ := hd
    obtain ⟨h, hU⟩ := hcomp v hv
    have hvm : v ∈ baseComponent V v := Finset.mem_filter.2 ⟨hv, .refl v⟩
    have hgl : ∀ e ∈ baseComponent V v, C.glue e ∈ baseComponent V v := fun e he => by
      obtain ⟨heV, hve⟩ := Finset.mem_filter.1 he
      exact Finset.mem_filter.2 ⟨hglue e heV,
        hve.trans _ _ _ (.rel _ _ ⟨heV, hglue e heV, .inr (.inr rfl)⟩)⟩
    obtain ⟨top, hP⟩ := exists_isProductPart hS h hgl hU.fullEnds
    have hrot : C.rot v = C.next (C.flip v) := by rw [next_apply, C.flip_flip]
    have hf := h.flip_mem v hvm
    have hdd : hP.dartSet d := by
      rcases hdv with rfl | rfl | rfl
      · exact .inl hvm
      · rw [hrot]
        exact hP.dartSet_next (.inl hf)
      · rw [hrot, show C.rot (C.next (C.flip v)) = C.next (C.endRim (C.flip v)) by
          rw [C.next_apply (C.endRim _), flip_endRim]]
        exact hP.dartSet_next (.inr ⟨_, hf, .inr rfl⟩)
    have hpath : C.IsPath d (d :: t) d :=
      (hx.congr_left hx.1.symm).congr_right hx.1
    exact hP.isTrivialWalk_of_isUsefulBase hU hl
      (hpath.forall_mem (P := hP.dartSet) (fun _ => hP.dartSet_next)
      (fun _ => hP.dartSet_boundaryMate) hdd) hc hpi

/-- **Useful from what is no product cell**, the product cells having useful bases. -/
theorem isPiUseful_of_parts (hS : C.HasSeparateCaps) {V : Finset (Fin C.size)}
    (hglue : ∀ d ∈ V, C.glue d ∈ V)
    (hcomp : ∀ d ∈ V, ∃ h : C.IsProductSet (baseComponent V d), IsUsefulBase _ _ h)
    {L : List (Fin C.size)} (hL : C.IsClosedList L) (hmem : ∀ d, d ∈ L ↔ d ∉ C.productDarts V)
    (hU : (C.restrict L hL).IsPiUseful) : C.IsPiUseful :=
  hL.isPiUseful_of_restrict hU fun _ hl hoff => isTrivialWalk_of_productDarts hS hglue hcomp hl
    fun d hd => by simpa [hmem] using hoff d hd

end NormalSurfaces.Knottedness.PatternedComplex
