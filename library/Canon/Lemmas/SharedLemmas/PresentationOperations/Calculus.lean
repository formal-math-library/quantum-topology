/-
Cups, caps and insertions on the boxes of a presented planar algebra.
-/
import Canon.Lemmas.SharedLemmas.PresentationOperations.Boxes

/-!
# Cups, caps and insertions

On the boxes of a planar algebra presented on labelled tangles a cup or a cap is a slice put on top.
This file proves the relations between cups, caps and insertions in which no closed string appears:
the laws of insertion, the exchange of heights and the zigzags. Each of them is an isotopy of lists
of slices.

## Main definitions and results

* `PresentedBoxes.cup`, `PresentedBoxes.cap`: cups and caps.
* `PresentedBoxes.boxOf_interchange`: the exchange of heights.
* `PresentedBoxes.insertBox_insertBox`, `PresentedBoxes.insertBox_comm`: insertion is associative,
  and insertions at different places commute.
-/

noncomputable section

namespace SharedLemmas.PresentedBoxes

open PlanarAlgebraB PlanarAlgebraB.GJS

universe u v

variable {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra ℂ (P k)]
  {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)} {Φ : Presentation ℂ L P incl} {s : Bool}

/-- The two shadings of the regions between points agree. -/
theorem shade_eq (s : Bool) (p : ℕ) : PlanarAlgebraB.shade s p = PlanarEmbedding.shade s p := by
  induction p with
  | zero => rfl
  | succ p ih => exact congrArg (fun x => !x) ih

/-- A list of slices put on another one at a place of its shading. -/
theorem valid_insert {t : Bool} {p m j : ℕ} (ht : t = PlanarEmbedding.shade s p)
    {u v : List (Slice L)} (hu : Valid t j u 0) (hv : Valid s m v 0) (hp : p ≤ m) :
    Valid s (m + j) (u.map (Slice.shift p) ++ v) 0 := by
  have hu' := (show Valid (shade s p) j u 0 by rw [shade_eq, ← ht]; exact hu).shift (m - p)
  exact (hu'.cast (by omega) (by omega)).append hv

/-- A cup on top of a list of slices. -/
theorem valid_cup_cons {p m : ℕ} {w : List (Slice L)} (hw : Valid s m w 0) (hp : p ≤ m) :
    Valid s (m + 2) (Slice.cup p :: w) 0 :=
  ⟨Nat.add_le_add_right hp 2, hw⟩

/-- A cap on top of a list of slices. -/
theorem valid_cap_cons {p m : ℕ} {w : List (Slice L)} (hw : Valid s (m + 2) w 0) (hp : p ≤ m) :
    Valid s m (Slice.cap p :: w) 0 :=
  ⟨hp, hw⟩

variable (Φ s) in
/-- A local minimum that creates the points `p` and `p + 1`. -/
def cup (p : ℕ) : Boxes Φ s →ₗ[ℂ] Boxes Φ s := put Φ s (WordCalc.wd [Slice.cup p])

variable (Φ s) in
/-- A local maximum that joins the points `p` and `p + 1`. -/
def cap (p : ℕ) : Boxes Φ s →ₗ[ℂ] Boxes Φ s := put Φ s (WordCalc.wd [Slice.cap p])

/-- A cup on top of a list of slices is one more slice. -/
theorem cup_boxOf (p : ℕ) (w : List (Slice L)) :
    cup Φ s p (boxOf Φ s w) = boxOf Φ s (Slice.cup p :: w) := put_boxOf _ _

/-- A cap on top of a list of slices is one more slice. -/
theorem cap_boxOf (p : ℕ) (w : List (Slice L)) :
    cap Φ s p (boxOf Φ s w) = boxOf Φ s (Slice.cap p :: w) := put_boxOf _ _

/-- A cup adds two points. -/
theorem cup_mem_gr {p m : ℕ} {y : Boxes Φ s} (hy : y ∈ gr Φ s m) (hp : p ≤ m) :
    cup Φ s p y ∈ gr Φ s (m + 2) :=
  map_mem_gr (fun w hw => by rw [cup_boxOf]; exact boxOf_mem_gr (valid_cup_cons hw hp)) hy

/-- A cap removes two points. -/
theorem cap_mem_gr {p m : ℕ} {y : Boxes Φ s} (hy : y ∈ gr Φ s (m + 2)) (hp : p ≤ m) :
    cap Φ s p y ∈ gr Φ s m :=
  map_mem_gr (fun w hw => by rw [cap_boxOf]; exact boxOf_mem_gr (valid_cap_cons hw hp)) hy

/-- Nested caps on a list of slices. -/
theorem contractWith_boxOf (c b : ℕ) (w : List (Slice L)) :
    PlanarEmbedding.contractWith (W := Boxes Φ) (fun {s} => cap Φ s) c b (boxOf Φ s w) =
      boxOf Φ s ((nestCaps b).map (Slice.shift c) ++ w) := by
  induction b generalizing c with
  | zero => rfl
  | succ b ih =>
    rw [map_shift_nestCaps_succ, List.cons_append, ← cap_boxOf, ← ih]
    rfl

/-- Nested cups on nothing. -/
theorem nestWith_eq_boxOf (n : ℕ) :
    PlanarEmbedding.nestWith (W := Boxes Φ) (fun {s} => cup Φ s) (fun s => boxOf Φ s []) s n =
      boxOf Φ s (nestCups n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [nestCups_succ, ← cup_boxOf, ← ih]
    rfl

section Std

variable [∀ k, InvolutiveStar (L k)] [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] {δ : ℝ}
  (h : Std Φ δ)

include h

/-- Boxes of lists of slices that differ by an exchange of heights. -/
theorem boxOf_interchange {s' : Bool} {m a' b' : ℕ} {t : List (Slice L)}
    (ht : Valid s' a' t b') (r : List (Slice L)) {i j j' : ℕ} (hj : j = i + b') (hj' : j' = i + a')
    {v : List (Slice L)}
    (hw : Valid s m (t.map (Slice.shift i) ++ (r.map (Slice.shift j) ++ v)) 0) :
    boxOf Φ s (t.map (Slice.shift i) ++ (r.map (Slice.shift j) ++ v)) =
      boxOf Φ s (r.map (Slice.shift j') ++ (t.map (Slice.shift i) ++ v)) := by
  have hi := IsotopicB.interchange t ht r i j j' hj hj' [] v (s := s) (a := m) (b := 0)
    (by simpa only [List.nil_append, List.append_assoc] using hw)
  simp only [List.nil_append, List.append_assoc] at hi
  exact boxOf_isotopic h hw hi

variable {t : Bool} {p q m j : ℕ} {x : Boxes Φ t} {y : Boxes Φ s}

/-- Insertion on lists of slices. -/
theorem insertBox_boxOf' (ht : t = PlanarEmbedding.shade s p) {u v : List (Slice L)}
    (hu : Valid t j u 0) (hv : Valid s m v 0) (hp : p ≤ m) :
    insertBox p (boxOf Φ t u) (boxOf Φ s v) = boxOf Φ s (u.map (Slice.shift p) ++ v) :=
  insertBox_boxOf h (by rw [shade_eq, ht]) hu hv hp

/-- The points of an inserted box are added. -/
theorem insertBox_mem_gr (ht : t = PlanarEmbedding.shade s p) (hx : x ∈ gr Φ t j)
    (hy : y ∈ gr Φ s m) (hp : p ≤ m) : insertBox p x y ∈ gr Φ s (m + j) := by
  refine map_mem_gr (f := (insertBox p).flip y) (fun u hu => ?_) hx
  refine map_mem_gr (f := insertBox p (boxOf Φ t u)) (fun v hv => ?_) hy
  rw [insertBox_boxOf' h ht hu hv hp]
  exact boxOf_mem_gr (valid_insert ht hu hv hp)

/-- Insertion into the empty diagram. -/
theorem insertBox_unit {x : Boxes Φ s} (hx : x ∈ gr Φ s j) : insertBox 0 x (boxOf Φ s []) = x :=
  eqOn_gr (f := (insertBox 0).flip (boxOf Φ s [])) (g := LinearMap.id) (fun u hu => by
    rw [LinearMap.flip_apply, insertBox_boxOf' h (t := s) (p := 0) rfl hu
      (show Valid s 0 [] 0 from rfl) le_rfl, map_shift_zero, List.append_nil,
      LinearMap.id_apply]) hx

/-- Insertion of the empty diagram. -/
theorem unit_insertBox (ht : t = PlanarEmbedding.shade s p) (hy : y ∈ gr Φ s m) (hp : p ≤ m) :
    insertBox p (boxOf Φ t []) y = y :=
  eqOn_gr (g := LinearMap.id) (fun v hv => by
    rw [insertBox_boxOf' h ht (show Valid t 0 [] 0 from rfl) hv hp, List.map_nil, List.nil_append,
      LinearMap.id_apply]) hy

/-- A cup of the inserted box is a cup of the result. -/
theorem insertBox_cup (ht : t = PlanarEmbedding.shade s p) (hx : x ∈ gr Φ t j)
    (hy : y ∈ gr Φ s m) (hp : p ≤ m) (hq : q ≤ j) :
    insertBox p (cup Φ t q x) y = cup Φ s (p + q) (insertBox p x y) :=
  eqOn_gr₂ (f := insertBox p ∘ₗ cup Φ t q) (g := (insertBox p).compr₂ (cup Φ s (p + q)))
    (fun u v hu hv => by
      rw [LinearMap.comp_apply, cup_boxOf, LinearMap.compr₂_apply, insertBox_boxOf' h ht hu hv hp,
        cup_boxOf, insertBox_boxOf' h ht (valid_cup_cons hu hq) hv hp]
      rfl) hx hy

/-- A cap of the inserted box is a cap of the result. -/
theorem insertBox_cap (ht : t = PlanarEmbedding.shade s p) (hx : x ∈ gr Φ t (j + 2))
    (hy : y ∈ gr Φ s m) (hp : p ≤ m) (hq : q ≤ j) :
    insertBox p (cap Φ t q x) y = cap Φ s (p + q) (insertBox p x y) :=
  eqOn_gr₂ (f := insertBox p ∘ₗ cap Φ t q) (g := (insertBox p).compr₂ (cap Φ s (p + q)))
    (fun u v hu hv => by
      rw [LinearMap.comp_apply, cap_boxOf, LinearMap.compr₂_apply, insertBox_boxOf' h ht hu hv hp,
        cap_boxOf, insertBox_boxOf' h ht (valid_cap_cons hu hq) hv hp]
      rfl) hx hy

/-- Insertion is associative. -/
theorem insertBox_insertBox {u : Bool} {i : ℕ} {z : Boxes Φ u} (ht : t = PlanarEmbedding.shade s p)
    (hu : u = PlanarEmbedding.shade t q) (hx : x ∈ gr Φ t j) (hz : z ∈ gr Φ u i)
    (hy : y ∈ gr Φ s m) (hp : p ≤ m) (hq : q ≤ j) :
    insertBox p (insertBox q z x) y = insertBox (p + q) z (insertBox p x y) := by
  have hu' : u = PlanarEmbedding.shade s (p + q) := by rw [PlanarEmbedding.shade_add, ← ht, hu]
  refine eqOn_gr (f := (insertBox p).flip y ∘ₗ (insertBox q).flip x)
    (g := (insertBox (p + q)).flip (insertBox p x y)) (fun c hc => ?_) hz
  refine eqOn_gr₂ (f := insertBox p ∘ₗ insertBox q (boxOf Φ u c))
    (g := (insertBox p).compr₂ (insertBox (p + q) (boxOf Φ u c))) (fun a b ha hb => ?_) hx hy
  rw [LinearMap.comp_apply, insertBox_boxOf' h hu hc ha hq, LinearMap.compr₂_apply,
    insertBox_boxOf' h ht ha hb hp, insertBox_boxOf' h ht (valid_insert hu hc ha hq) hb hp,
    insertBox_boxOf' h hu' hc (valid_insert ht ha hb hp) (by omega), List.map_append,
    map_shift_map_shift, List.append_assoc]

/-- Insertions at different places commute. -/
theorem insertBox_comm {u : Bool} {i : ℕ} {z : Boxes Φ u} (ht : t = PlanarEmbedding.shade s p)
    (hu : u = PlanarEmbedding.shade s q) (hu' : u = PlanarEmbedding.shade s (q + j))
    (hx : x ∈ gr Φ t j) (hz : z ∈ gr Φ u i) (hy : y ∈ gr Φ s m) (hpq : p ≤ q) (hq : q ≤ m) :
    insertBox p x (insertBox q z y) = insertBox (q + j) z (insertBox p x y) := by
  refine eqOn_gr (f := (insertBox p x) ∘ₗ (insertBox q).flip y)
    (g := (insertBox (q + j)).flip (insertBox p x y)) (fun c hc => ?_) hz
  refine eqOn_gr₂ (f := (insertBox p).compl₂ (insertBox q (boxOf Φ u c)))
    (g := (insertBox p).compr₂ (insertBox (q + j) (boxOf Φ u c))) (fun a b ha hb => ?_) hx hy
  have hv := valid_insert ht ha (valid_insert hu hc hb hq) (by omega)
  rw [LinearMap.compl₂_apply, insertBox_boxOf' h hu hc hb hq, LinearMap.compr₂_apply,
    insertBox_boxOf' h ht ha hb (hpq.trans hq),
    insertBox_boxOf' h ht ha (valid_insert hu hc hb hq) (by omega),
    insertBox_boxOf' h hu' hc (valid_insert ht ha hb (hpq.trans hq)) (by omega)]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq
  have e := boxOf_interchange h ha (c.map (Slice.shift d)) (i := p) (j := p) (j' := p + j)
    (Nat.add_zero p).symm rfl (v := b) (s := s) (m := m + i + j)
    (by rwa [map_shift_map_shift])
  rwa [map_shift_map_shift, map_shift_map_shift, Nat.add_right_comm] at e

/-- Caps at different places commute. -/
theorem cap_cap (hy : y ∈ gr Φ s (m + 4)) (hpq : p ≤ q) (hq : q ≤ m) :
    cap Φ s p (cap Φ s (q + 2) y) = cap Φ s q (cap Φ s p y) := by
  refine eqOn_gr (f := cap Φ s p ∘ₗ cap Φ s (q + 2)) (g := cap Φ s q ∘ₗ cap Φ s p)
    (fun w hw => ?_) hy
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq
  have hv : Valid s m (Slice.cap p :: Slice.cap (p + d + 2) :: w) 0 :=
    valid_cap_cons (valid_cap_cons hw (by omega)) (by omega)
  have e := boxOf_interchange h (s' := s) (a' := 0) (b' := 2) (t := [Slice.cap 0]) ⟨le_rfl, rfl⟩
    [Slice.cap d] (i := p) (j := p + 2) (j' := p) rfl rfl (v := w) (s := s) (m := m)
    (by simpa [Slice.shift, Slice.cap, Nat.add_right_comm] using hv)
  simpa [cap_boxOf, Slice.shift, Slice.cap, Nat.add_right_comm] using e

/-- A cap commutes with an insertion on its right. -/
theorem cap_insertBox_left (ht : t = PlanarEmbedding.shade s q) (hx : x ∈ gr Φ t j)
    (hy : y ∈ gr Φ s (m + 2)) (hpq : p ≤ q) (hq : q ≤ m) :
    cap Φ s p (insertBox (q + 2) x y) = insertBox q x (cap Φ s p y) := by
  have ht' : t = PlanarEmbedding.shade s (q + 2) := by rw [PlanarEmbedding.shade_add_two, ht]
  refine eqOn_gr₂ (f := (insertBox (q + 2)).compr₂ (cap Φ s p))
    (g := (insertBox q).compl₂ (cap Φ s p)) (fun u v hu hv => ?_) hx hy
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq
  rw [LinearMap.compr₂_apply, insertBox_boxOf' h ht' hu hv (by omega), cap_boxOf,
    LinearMap.compl₂_apply, cap_boxOf,
    insertBox_boxOf' h ht hu (valid_cap_cons hv (by omega)) (by omega)]
  have hw := valid_cap_cons (p := p) (m := m + j) ((valid_insert ht' hu hv (by omega)).cast
    (show m + 2 + j = m + j + 2 by omega) rfl) (by omega)
  have e := boxOf_interchange h (s' := s) (a' := 0) (b' := 2) (t := [Slice.cap 0]) ⟨le_rfl, rfl⟩
    (u.map (Slice.shift d)) (i := p) (j := p + 2) (j' := p) rfl rfl (v := v) (s := s) (m := m + j)
    (by simpa only [map_shift_map_shift, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, Slice.shift_cap, Nat.add_zero, Nat.add_right_comm] using hw)
  simpa only [map_shift_map_shift, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, Slice.shift_cap, Nat.add_zero, Nat.add_right_comm] using e

/-- A cap commutes with an insertion on its left. -/
theorem cap_insertBox_right (ht : t = PlanarEmbedding.shade s p) (hx : x ∈ gr Φ t j)
    (hy : y ∈ gr Φ s (m + 2)) (hpq : p ≤ q) (hq : q ≤ m) :
    cap Φ s (q + j) (insertBox p x y) = insertBox p x (cap Φ s q y) := by
  refine eqOn_gr₂ (f := (insertBox p).compr₂ (cap Φ s (q + j)))
    (g := (insertBox p).compl₂ (cap Φ s q)) (fun u v hu hv => ?_) hx hy
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq
  rw [LinearMap.compr₂_apply, insertBox_boxOf' h ht hu hv (by omega), cap_boxOf,
    LinearMap.compl₂_apply, cap_boxOf,
    insertBox_boxOf' h ht hu (valid_cap_cons hv (by omega)) (by omega)]
  have hw := valid_insert ht hu (valid_cap_cons (p := p + d) hv hq) (by omega)
  have e := boxOf_interchange h hu [Slice.cap d] (i := p) (j := p) (j' := p + j)
    (Nat.add_zero p).symm rfl (v := v) (s := s) (m := m + j)
    (by simpa [Slice.shift, Slice.cap] using hw)
  simpa [Slice.shift, Slice.cap, Nat.add_right_comm] using e.symm

/-- A zigzag is straight. -/
theorem cap_succ_cup (hy : y ∈ gr Φ s m) (hp : p + 1 ≤ m) :
    cap Φ s (p + 1) (cup Φ s p y) = y := by
  refine eqOn_gr (f := cap Φ s (p + 1) ∘ₗ cup Φ s p) (g := LinearMap.id) (fun w hw => ?_) hy
  have hv := valid_cap_cons (valid_cup_cons (p := p) hw (by omega)) hp
  rw [LinearMap.comp_apply, cup_boxOf, cap_boxOf, LinearMap.id_apply]
  exact boxOf_isotopic h hv (IsotopicB.of_snake (u := []) ⟨p, Or.inr rfl⟩ hv)

/-- The other zigzag is straight. -/
theorem cap_cup_succ (hy : y ∈ gr Φ s m) (hp : p + 1 ≤ m) :
    cap Φ s p (cup Φ s (p + 1) y) = y := by
  refine eqOn_gr (f := cap Φ s p ∘ₗ cup Φ s (p + 1)) (g := LinearMap.id) (fun w hw => ?_) hy
  have hv := valid_cap_cons (p := p) (valid_cup_cons hw hp) (by omega)
  rw [LinearMap.comp_apply, cup_boxOf, cap_boxOf, LinearMap.id_apply]
  exact boxOf_isotopic h hv (IsotopicB.of_snake (u := []) ⟨p, Or.inl rfl⟩ hv)

end Std

end SharedLemmas.PresentedBoxes

end
