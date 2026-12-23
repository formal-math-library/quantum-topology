/-
The cells of the staircase that moves one vertex.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Staircase.Layers

/-!
# The cells of a layer

The staircase collapsed over all vertices but `p` doubles `p` alone.  A simplex that has not both
copies of `p` lies in one of the two ends; the others are the vertical edge, a vertical triangle
over every edge at `p` and a tetrahedron over every triangle at `p`.

## Main definitions

* `ShortProofs.TuraevViroExtended.lowCopy`, `highCopy`: the two ends.
* `ShortProofs.TuraevViroExtended.edgeEnd`: the other end of an edge at `p`.
* `ShortProofs.TuraevViroExtended.verticalEdge`, `verticalTriangle`, `layerTetrahedron`: the cells
  with both copies.

## Main results

* `ShortProofs.TuraevViroExtended.layer_edge_cases`, `layer_triangle_cases`: there are no others.
* `ShortProofs.TuraevViroExtended.bijective_layerTetrahedron`: one tetrahedron for every triangle
  at `p`.
-/

noncomputable section

namespace ShortProofs.TuraevViroExtended

open PreAbstractSimplicialComplex _root_.TuraevViro.RelativeComplex

variable {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)} {p : Fin n}

variable (p) in
/-- The copy of a vertex at the bottom of the layer of `p`. -/
abbrev lowCopy (a : Fin n) : Fin (collapseCount (Finset.univ.erase p)) := bottomCopy _ a

variable (p) in
/-- The copy of a vertex at the top of the layer of `p`. -/
abbrev highCopy (a : Fin n) : Fin (collapseCount (Finset.univ.erase p)) := topCopy _ a

variable (K p) in
/-- The layer of `p`. -/
abbrev layerPre : PreAbstractSimplicialComplex (Fin (collapseCount (Finset.univ.erase p))) :=
  collapsePre (Finset.univ.erase p) K

theorem highCopy_of_ne {a : Fin n} (h : a ≠ p) : highCopy p a = lowCopy p a :=
  topCopy_of_mem (Finset.mem_erase.2 ⟨h, Finset.mem_univ a⟩)

theorem lowCopy_lt_highCopy : lowCopy p p < highCopy p p :=
  bottomCopy_lt_topCopy (Or.inr ⟨rfl, Finset.notMem_erase p _⟩)

theorem lowCopy_injective : Function.Injective (lowCopy p) := strictMono_bottomCopy.injective

theorem highCopy_injective : Function.Injective (highCopy p) := strictMono_topCopy.injective

/-- Only `p` has two copies. -/
theorem lowCopy_eq_highCopy_iff {a b : Fin n} :
    lowCopy p a = highCopy p b ↔ a = b ∧ b ≠ p := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨h₁, h₂⟩ := mem_of_bottomCopy_eq_topCopy h
    exact ⟨h₁, Finset.ne_of_mem_erase h₂⟩
  · rw [highCopy_of_ne h.2, h.1]

/-- A copy is one at the bottom or the top one of `p`. -/
theorem eq_lowCopy_or_eq_highCopy (x : Fin (collapseCount (Finset.univ.erase p))) :
    x = lowCopy p (copyBase _ x) ∨ x = highCopy p p := by
  rcases eq_bottomCopy_or_topCopy x with e | e
  · exact Or.inl e
  · by_cases h : copyBase _ x = p
    · exact Or.inr (e.trans (congrArg (topCopy _) h))
    · exact Or.inl (e.trans (highCopy_of_ne h))

/-- A simplex without both copies of `p` lies in one of the ends. -/
theorem forall_mem_low_or_high {s : Finset (Fin (collapseCount (Finset.univ.erase p)))}
    (h : ¬(lowCopy p p ∈ s ∧ highCopy p p ∈ s)) :
    (∀ x ∈ s, x = lowCopy p (copyBase _ x)) ∨ ∀ x ∈ s, x = highCopy p (copyBase _ x) := by
  by_cases hh : highCopy p p ∈ s
  · refine Or.inr fun x hx => ?_
    rcases eq_lowCopy_or_eq_highCopy x with e | e
    · by_cases hb : copyBase _ x = p
      · rw [hb] at e
        exact absurd ⟨e ▸ hx, hh⟩ h
      · exact e.trans (highCopy_of_ne hb).symm
    · conv_lhs => rw [e]
      exact congrArg _ ((congrArg _ e).trans (copyBase_topCopy p)).symm
  · refine Or.inl fun x hx => ?_
    exact (eq_lowCopy_or_eq_highCopy x).resolve_right fun e => hh (e ▸ hx)

variable (p) in
/-- The other end of an edge at `p`. -/
def edgeEnd (e : K.OrdEdge) : Fin n := if e.1.1 = p then e.1.2 else e.1.1

/-- The other end of an edge at `p` is not `p`. -/
theorem edgeEnd_ne (e : {e : K.OrdEdge // e.1.1 = p ∨ e.1.2 = p}) : edgeEnd p e.1 ≠ p := by
  unfold edgeEnd
  split_ifs with h
  · exact fun h' => e.1.2.1.ne (h.trans h'.symm)
  · exact h

/-- The two vertices of an edge at `p`. -/
theorem edge_eq_edgeEnd (e : {e : K.OrdEdge // e.1.1 = p ∨ e.1.2 = p}) :
    e.1.1 = (p, edgeEnd p e.1) ∨ e.1.1 = (edgeEnd p e.1, p) := by
  unfold edgeEnd
  split_ifs with h
  · exact Or.inl (Prod.ext h rfl)
  · exact Or.inr (Prod.ext rfl (e.2.resolve_left h))

theorem edgeEnd_face (e : {e : K.OrdEdge // e.1.1 = p ∨ e.1.2 = p}) :
    ({p, edgeEnd p e.1} : Finset (Fin n)) ∈ K.faces := by
  have hf := e.1.2.2
  rcases edge_eq_edgeEnd e with h | h <;> rw [h] at hf
  · exact hf
  · rwa [Finset.pair_comm]

/-- An edge at `p` is determined by its other end. -/
theorem edgeEnd_injective :
    Function.Injective fun e : {e : K.OrdEdge // e.1.1 = p ∨ e.1.2 = p} => edgeEnd p e.1 := by
  intro e e' h
  simp only at h
  refine Subtype.ext (Subtype.ext ?_)
  have h₁ := e.1.2.1
  have h₂ := e'.1.2.1
  rcases edge_eq_edgeEnd e with a | a <;> rcases edge_eq_edgeEnd e' with b | b
  all_goals
    rw [a, h] at h₁
    rw [b] at h₂
    dsimp only at h₁ h₂
    rw [a, b, h]
  all_goals first
    | rfl
    | exact absurd h₂ (not_lt.2 h₁.le)

/-- The vertical edge. -/
def verticalEdge (hp : {p} ∈ K.faces) : (layerPre K p).OrdEdge :=
  ⟨(lowCopy p p, highCopy p p), lowCopy_lt_highCopy, by
    refine ⟨?_, fun u hu w hw _ _ _ => ?_⟩
    · simp only [Finset.image_insert, Finset.image_singleton, copyBase_bottomCopy,
        copyBase_topCopy, Finset.insert_eq_of_mem (Finset.mem_singleton_self p)]
      exact hp
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hw
      rcases hu with rfl | rfl <;> rcases hw with rfl | rfl <;>
        simp [copyBase_bottomCopy, copyBase_topCopy]⟩

/-- The corners of a vertical triangle form a simplex. -/
theorem vertical_face {w : Fin n} (hwK : ({p, w} : Finset (Fin n)) ∈ K.faces)
    {s : Finset (Fin (collapseCount (Finset.univ.erase p)))}
    (hs : ∀ x, x ∈ s ↔ x = lowCopy p p ∨ x = highCopy p p ∨ x = lowCopy p w) :
    s ∈ (layerPre K p).faces := by
  refine ⟨?_, fun u hu x hx hc _ hx' => ?_⟩
  · convert hwK using 1
    ext a
    simp only [Finset.mem_image, hs, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨x, rfl | rfl | rfl, rfl⟩ <;> simp [copyBase_bottomCopy, copyBase_topCopy]
    · rintro (rfl | rfl)
      exacts [⟨_, Or.inl rfl, copyBase_bottomCopy _⟩,
        ⟨_, Or.inr (Or.inr rfl), copyBase_bottomCopy _⟩]
  · have h₁ : copyBase _ u = p := by simpa using hc
    have h₂ : copyBase _ x = p := by simpa using notMem_of_copyLevel hx'
    rw [h₁, h₂]

open Classical in
/-- The vertical triangle over an edge at `p`. -/
def verticalTriangle (e : {e : K.OrdEdge // e.1.1 = p ∨ e.1.2 = p}) :
    (layerPre K p).OrdTriangle :=
  if h : p < edgeEnd p e.1 then
    ⟨(lowCopy p p, highCopy p p, lowCopy p (edgeEnd p e.1)), lowCopy_lt_highCopy,
      (strictMono_topCopy h).trans_eq (highCopy_of_ne (edgeEnd_ne e)),
      vertical_face (edgeEnd_face e) fun x => by simp⟩
  else
    ⟨(lowCopy p (edgeEnd p e.1), lowCopy p p, highCopy p p),
      strictMono_bottomCopy (lt_of_le_of_ne (not_lt.1 h) (edgeEnd_ne e)), lowCopy_lt_highCopy,
      vertical_face (edgeEnd_face e) fun x => by simp; tauto⟩

open Classical in
/-- The corners of a vertical triangle in increasing order. -/
theorem verticalTriangle_val (e : {e : K.OrdEdge // e.1.1 = p ∨ e.1.2 = p}) :
    (verticalTriangle e).1 = if p < edgeEnd p e.1 then
        (lowCopy p p, highCopy p p, lowCopy p (edgeEnd p e.1))
      else (lowCopy p (edgeEnd p e.1), lowCopy p p, highCopy p p) :=
  apply_dite (fun t : (layerPre K p).OrdTriangle => t.1) _ _ _

/-- The corners of a vertical triangle. -/
theorem set_verticalTriangle (e : {e : K.OrdEdge // e.1.1 = p ∨ e.1.2 = p}) :
    ({(verticalTriangle e).1.1, (verticalTriangle e).1.2.1, (verticalTriangle e).1.2.2} :
        Set (Fin (collapseCount (Finset.univ.erase p)))) =
      {highCopy p p, lowCopy p p, lowCopy p (edgeEnd p e.1)} := by
  rw [verticalTriangle_val]
  split_ifs <;> ext x <;> simp <;> tauto

theorem verticalTriangle_injective :
    Function.Injective (verticalTriangle (K := K) (p := p)) := fun e e' h => by
  have hs := set_verticalTriangle e
  rw [h, set_verticalTriangle e'] at hs
  have hm : lowCopy p (edgeEnd p e.1) ∈ ({highCopy p p, lowCopy p p,
      lowCopy p (edgeEnd p e'.1)} : Set (Fin (collapseCount (Finset.univ.erase p)))) := by
    rw [hs]; simp
  rcases hm with h' | h' | h'
  · exact absurd (lowCopy_eq_highCopy_iff.1 h').2 (not_not.2 rfl)
  · exact absurd (lowCopy_injective h') (edgeEnd_ne e)
  · exact edgeEnd_injective (lowCopy_injective h')

variable (K p) in
/-- Every simplex of `K` in the lower end. -/
theorem image_lowCopy_mem : ∀ s ∈ K.faces, s.image (lowCopy p) ∈ (layerPre K p).faces :=
  fun _ => image_bottomCopy_mem

variable (K p) in
/-- Every simplex of `K` in the upper end. -/
theorem image_highCopy_mem : ∀ s ∈ K.faces, s.image (highCopy p) ∈ (layerPre K p).faces :=
  fun _ => image_topCopy_mem

/-- **An edge of the layer** lies in an end or is the vertical one. -/
theorem layer_edge_cases (hp : {p} ∈ K.faces) (e : (layerPre K p).OrdEdge) :
    (∃ e' : K.OrdEdge, e = mapEdge (lowCopy p) strictMono_bottomCopy (image_lowCopy_mem K p) e') ∨
      (∃ e' : K.OrdEdge,
          e = mapEdge (highCopy p) strictMono_topCopy (image_highCopy_mem K p) e') ∨
        e = verticalEdge hp := by
  obtain ⟨⟨a, b⟩, hab, hf⟩ := e
  by_cases h : lowCopy p p ∈ ({a, b} : Finset _) ∧ highCopy p p ∈ ({a, b} : Finset _)
  · refine Or.inr (Or.inr (Subtype.ext ?_))
    have hlt : lowCopy p p < highCopy p p := lowCopy_lt_highCopy
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    show (a, b) = (lowCopy p p, highCopy p p)
    rcases h with ⟨h₁ | h₁, h₂ | h₂⟩
    · exact absurd (h₁.trans h₂.symm) hlt.ne
    · rw [h₁, h₂]
    · exact absurd hlt (by rw [h₁, h₂]; exact not_lt.2 hab.le)
    · exact absurd (h₁.trans h₂.symm) hlt.ne
  · have hK : ({copyBase _ a, copyBase _ b} : Finset (Fin n)) ∈ K.faces := by
      simpa [Finset.image_insert] using hf.1
    rcases forall_mem_low_or_high h with h' | h'
    · have ha := h' a (by simp)
      have hb := h' b (by simp)
      refine Or.inl ⟨⟨(copyBase _ a, copyBase _ b), strictMono_bottomCopy.lt_iff_lt.1
          ((ha.symm.trans_lt hab).trans_eq hb), hK⟩, Subtype.ext (Prod.ext ha hb)⟩
    · have ha := h' a (by simp)
      have hb := h' b (by simp)
      refine Or.inr (Or.inl ⟨⟨(copyBase _ a, copyBase _ b), strictMono_topCopy.lt_iff_lt.1
          ((ha.symm.trans_lt hab).trans_eq hb), hK⟩, Subtype.ext (Prod.ext ha hb)⟩)

/-- **A triangle of the layer** lies in an end or is vertical. -/
theorem layer_triangle_cases (t : (layerPre K p).OrdTriangle) :
    (∃ t' : K.OrdTriangle,
        t = mapTriangle (lowCopy p) strictMono_bottomCopy (image_lowCopy_mem K p) t') ∨
      (∃ t' : K.OrdTriangle,
          t = mapTriangle (highCopy p) strictMono_topCopy (image_highCopy_mem K p) t') ∨
        ∃ e, t = verticalTriangle e := by
  obtain ⟨⟨a, b, d⟩, hab, hbd, hf⟩ := t
  dsimp only at hab hbd hf
  have had : a < d := hab.trans hbd
  by_cases h : lowCopy p p ∈ ({a, b, d} : Finset _) ∧ highCopy p p ∈ ({a, b, d} : Finset _)
  · refine Or.inr (Or.inr ?_)
    have hlt : lowCopy p p < highCopy p p := lowCopy_lt_highCopy
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    -- the third corner
    obtain ⟨x, hx₁, hx₂, hset⟩ : ∃ x, x ≠ lowCopy p p ∧ x ≠ highCopy p p ∧
        ∀ y, (y = a ∨ y = b ∨ y = d) ↔ (y = lowCopy p p ∨ y = highCopy p p ∨ y = x) := by
      obtain ⟨h₁ | h₁ | h₁, h₂ | h₂ | h₂⟩ := h
      · exact absurd (h₁.trans h₂.symm) hlt.ne
      · exact ⟨d, (h₁.trans_lt had).ne', (h₂.trans_lt hbd).ne', fun y => by rw [h₁, h₂]⟩
      · exact ⟨b, (h₁.trans_lt hab).ne', (hbd.trans_eq h₂.symm).ne,
          fun y => by rw [h₁, h₂]; tauto⟩
      · exact absurd (h₁.symm.trans_lt (hlt.trans_eq h₂)) (not_lt.2 hab.le)
      · exact absurd (h₁.trans h₂.symm) hlt.ne
      · exact ⟨a, (hab.trans_eq h₁.symm).ne, (had.trans_eq h₂.symm).ne,
          fun y => by rw [h₁, h₂]; tauto⟩
      · exact absurd (h₁.symm.trans_lt (hlt.trans_eq h₂)) (not_lt.2 had.le)
      · exact absurd (h₁.symm.trans_lt (hlt.trans_eq h₂)) (not_lt.2 hbd.le)
      · exact absurd (h₁.trans h₂.symm) hlt.ne
    have hx : x = lowCopy p (copyBase _ x) := (eq_lowCopy_or_eq_highCopy x).resolve_right hx₂
    have hne : copyBase _ x ≠ p := fun e => hx₁ (hx.trans (congrArg (lowCopy p) e))
    have hK : ({p, copyBase _ x} : Finset (Fin n)) ∈ K.faces := by
      convert hf.1 using 1
      ext y
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, hset]
      constructor
      · rintro (rfl | rfl)
        exacts [⟨_, Or.inl rfl, copyBase_bottomCopy _⟩, ⟨x, Or.inr (Or.inr rfl), rfl⟩]
      · rintro ⟨z, rfl | rfl | rfl, rfl⟩ <;> simp [copyBase_bottomCopy, copyBase_topCopy]
    obtain ⟨e, hw⟩ : ∃ e : {e : K.OrdEdge // e.1.1 = p ∨ e.1.2 = p},
        edgeEnd p e.1 = copyBase _ x := by
      rcases hne.lt_or_gt with hl | hl
      · exact ⟨⟨⟨(copyBase _ x, p), hl, by rwa [Finset.pair_comm]⟩, Or.inr rfl⟩,
          if_neg hne⟩
      · exact ⟨⟨⟨(p, copyBase _ x), hl, hK⟩, Or.inl rfl⟩, if_pos rfl⟩
    refine ⟨e, Subtype.ext ?_⟩
    have ha := (hset a).1 (Or.inl rfl)
    have hb := (hset b).1 (Or.inr (Or.inl rfl))
    have hd := (hset d).1 (Or.inr (Or.inr rfl))
    rw [verticalTriangle_val, hw]
    split_ifs with hl
    · have h₃ : highCopy p p < x := by
        rw [hx, ← highCopy_of_ne hne]; exact strictMono_topCopy hl
      rw [← hx]
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        rcases hd with rfl | rfl | rfl <;> first | rfl | order
    · have h₃ : x < lowCopy p p := by
        rw [hx]; exact strictMono_bottomCopy (lt_of_le_of_ne (not_lt.1 hl) hne)
      rw [← hx]
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        rcases hd with rfl | rfl | rfl <;> first | rfl | order
  · have hK : ({copyBase _ a, copyBase _ b, copyBase _ d} : Finset (Fin n)) ∈ K.faces := by
      simpa [Finset.image_insert] using hf.1
    rcases forall_mem_low_or_high h with h' | h'
    · have ha := h' a (by simp)
      have hb := h' b (by simp)
      have hd := h' d (by simp)
      refine Or.inl ⟨⟨(copyBase _ a, copyBase _ b, copyBase _ d),
        strictMono_bottomCopy.lt_iff_lt.1 ((ha.symm.trans_lt hab).trans_eq hb),
        strictMono_bottomCopy.lt_iff_lt.1 ((hb.symm.trans_lt hbd).trans_eq hd), hK⟩, Subtype.ext ?_⟩
      exact Prod.ext ha (Prod.ext hb hd)
    · have ha := h' a (by simp)
      have hb := h' b (by simp)
      have hd := h' d (by simp)
      refine Or.inr (Or.inl ⟨⟨(copyBase _ a, copyBase _ b, copyBase _ d),
        strictMono_topCopy.lt_iff_lt.1 ((ha.symm.trans_lt hab).trans_eq hb),
        strictMono_topCopy.lt_iff_lt.1 ((hb.symm.trans_lt hbd).trans_eq hd), hK⟩, Subtype.ext ?_⟩)
      exact Prod.ext ha (Prod.ext hb hd)

/-- The corners of an ordered triangle increase. -/
theorem strictMono_corners (t : K.OrdTriangle) : StrictMono ![t.1.1, t.1.2.1, t.1.2.2] :=
  Fin.strictMono_iff_lt_succ.2 fun j => by
    fin_cases j
    exacts [t.2.1, t.2.2.1]

theorem image_corners_mem (t : K.OrdTriangle) :
    Finset.univ.image ![t.1.1, t.1.2.1, t.1.2.2] ∈ K.faces := by
  convert t.2.2.2
  ext x
  simp [Fin.exists_fin_succ, eq_comm]

variable (p) in
open Classical in
/-- The place of `p` among the corners. -/
def placeAt (t : K.OrdTriangle) : Fin 3 :=
  if t.1.1 = p then 0 else if t.1.2.1 = p then 1 else 2

theorem corners_placeAt (t : {t : K.OrdTriangle // t.1.1 = p ∨ t.1.2.1 = p ∨ t.1.2.2 = p}) :
    ![t.1.1.1, t.1.1.2.1, t.1.1.2.2] (placeAt p t.1) = p := by
  unfold placeAt
  split_ifs with h₁ h₂
  · exact h₁
  · exact h₂
  · exact t.2.resolve_left h₁ |>.resolve_left h₂

/-- The tetrahedron over a triangle at `p`. -/
def layerTetrahedron (t : {t : K.OrdTriangle // t.1.1 = p ∨ t.1.2.1 = p ∨ t.1.2.2 = p}) :
    (layerPre K p).OrdTetrahedron :=
  let w := stairTetrahedron (Finset.univ.erase p) ![t.1.1.1, t.1.1.2.1, t.1.1.2.2] (placeAt p t.1)
  have hw : StrictMono w := strictMono_stairTetrahedron (strictMono_corners t.1)
    (by rw [corners_placeAt t]; exact Finset.notMem_erase p _)
  ⟨(w 0, w 1, w 2, w 3), hw (by decide), hw (by decide), hw (by decide), by
    show _ ∈ collapseFaces _ K.faces
    convert stairTetrahedron_mem (c := Finset.univ.erase p) (strictMono_corners t.1)
      (image_corners_mem t.1) (placeAt p t.1) using 1
    ext x
    simp [w, Fin.exists_fin_succ, eq_comm]⟩

theorem toFun_layerTetrahedron
    (t : {t : K.OrdTriangle // t.1.1 = p ∨ t.1.2.1 = p ∨ t.1.2.2 = p}) :
    (layerTetrahedron t).toFun = stairTetrahedron (Finset.univ.erase p)
      ![t.1.1.1, t.1.1.2.1, t.1.1.2.2] (placeAt p t.1) := by
  funext j
  fin_cases j <;> rfl

/-- **One tetrahedron for every triangle at `p`.** -/
theorem bijective_layerTetrahedron (hcard : ∀ s ∈ K.faces, s.card ≤ 3) :
    Function.Bijective (layerTetrahedron (K := K) (p := p)) := by
  classical
  have hi : ∀ t : {t : K.OrdTriangle // t.1.1 = p ∨ t.1.2.1 = p ∨ t.1.2.2 = p},
      ![t.1.1.1, t.1.1.2.1, t.1.1.2.2] (placeAt p t.1) ∉ Finset.univ.erase p := fun t => by
    rw [corners_placeAt t]; exact Finset.notMem_erase p _
  refine ⟨fun t t' h => ?_, fun σ => ?_⟩
  · have h' := congrArg (fun σ : (layerPre K p).OrdTetrahedron => σ.toFun) h
    simp only [toFun_layerTetrahedron] at h'
    obtain ⟨h₁, -⟩ := stairTetrahedron_inj (strictMono_corners t.1) (strictMono_corners t'.1)
      (hi t) (hi t') h'
    exact Subtype.ext (Subtype.ext (Prod.ext (congrFun h₁ 0)
      (Prod.ext (congrFun h₁ 1) (congrFun h₁ 2))))
  · obtain ⟨t, i, htm, htK, hti, hσ⟩ :=
      exists_eq_stairTetrahedron hcard (strictMono_toFun σ) (image_toFun_mem σ)
    have hp : t i = p := by simpa using hti
    have hK : ({t 0, t 1, t 2} : Finset (Fin n)) ∈ K.faces := by
      convert htK using 1
      ext x
      simp [Fin.exists_fin_succ, eq_comm]
    let t' : {t : K.OrdTriangle // t.1.1 = p ∨ t.1.2.1 = p ∨ t.1.2.2 = p} :=
      ⟨⟨(t 0, t 1, t 2), htm (by decide), htm (by decide), hK⟩, by
        fin_cases i
        exacts [Or.inl hp, Or.inr (Or.inl hp), Or.inr (Or.inr hp)]⟩
    have ht : ![t'.1.1.1, t'.1.1.2.1, t'.1.1.2.2] = t := by funext j; fin_cases j <;> rfl
    have hpl : placeAt p t'.1 = i := htm.injective (by
      rw [← ht, corners_placeAt t', ht, hp])
    have h' : (layerTetrahedron t').toFun = σ.toFun := by
      rw [toFun_layerTetrahedron, ht, hpl, hσ]
    exact ⟨t', Subtype.ext (Prod.ext (congrFun h' 0) (Prod.ext (congrFun h' 1)
      (Prod.ext (congrFun h' 2) (congrFun h' 3))))⟩

end ShortProofs.TuraevViroExtended
