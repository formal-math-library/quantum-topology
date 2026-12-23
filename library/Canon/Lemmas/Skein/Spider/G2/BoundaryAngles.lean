/-
The exterior angles of the faces of G2 webs with double ends.
-/
import Canon.Lemmas.Skein.Spider.CornerWeight
import Canon.Lemmas.Skein.Spider.G2.DoubleEnds
import Canon.Lemmas.Skein.Spider.G2.Faces
import Canon.Lemmas.Skein.Spider.ShadedParts

/-!
# The exterior angles of the faces of G2 webs with double ends

The exterior angles of a region that does not reach the ends of a non-elliptic G2 web add up to a
full turn at least.  For webs of single strands this counts the vertices of the region.  The double
ends are then added one after the other.  If two single strands are joined to a double one at the
end of a web, then the region between them is followed along its sides.  Either it is a face with
the exterior angles of its corners, or it has so many corners that the angles are large.

No corner of such a region lies beside a double strand, since the double strands reach the ends.

## Main definitions

* `Skein.G2.cornerAngle`: the formal angles of the corners of a vertex.
* `Skein.G2.openFace`: a face that is open at the end.

## Main results

* `Skein.G2.NonElliptic.exists_openFace`: the sides of a region are followed.
* `Skein.G2.openFace_sliceIso`: open faces are faces once they are closed.
* `Skein.G2.NonElliptic.le_of_shaded_cornerAngle`: the exterior angles in a non-elliptic web.
* `Skein.G2.shaded_faceLayers`: the exterior angles of a face.
-/

namespace Skein.G2

open PlanarWebSignature WebDrawing FurtherTheory.G2Spider BoundaryWebs Strand

variable {σ : signature.Vertex → ℕ → ℕ} {g h : ℕ → Bool} {i n : ℕ} {p : Prop}

/-- The shadings of a vertex that is joined to two strands from below. -/
theorem Shaded.of_mergeSlices [IsWeight (S := signature) (Piece.corners σ)] {v : signature.Vertex}
    (hs : Shaded (Piece.corners σ) (shift i (mergeSlices v)) g h n p) :
    Continues i 2 1 g h ∧ (p → (∃ j, g j = true) ∨ ∃ j, h j = true) ∧
      n = (if h i = true then σ v 0 else 0) + (if h (i + 1) = true then σ v 1 else 0) +
        (if g (i + 1) = true then σ v 2 else 0) := by
  have hv : (signature.legs v).length = 3 := (by decide : ∀ v, (signature.legs v).length = 3) v
  obtain ⟨a, b, c, e⟩ := List.length_eq_three.1 hv
  have e : shift i (mergeSlices v) = [(i, .vertex v), (i + 2, .cap c), (i + 1, .cap b)] := by
    rw [mergeSlices, e]
    rfl
  simp only [e, shaded_cons_iff, shaded_nil_iff, Piece.dom, Piece.cod, hv, List.length_cons,
    List.length_nil] at hs
  obtain ⟨g₁, _, _, h₁, ⟨g₂, _, _, h₂, ⟨_, _, _, h₃, ⟨rfl, rfl, e₀⟩, rfl, e₁⟩, rfl, e₂⟩, rfl,
    e₃⟩ := hs
  -- the gaps above the vertex
  have k₀ : g₁ i = h i := ((h₃.1 i (by omega)).trans (h₂.1 i (by omega))).symm
  have k₁ : g₁ (i + 1) = h (i + 1) := ((h₃.1 _ le_rfl).trans (h₂.1 _ (by omega))).symm
  have k₂ : g₁ (i + 2) = g (i + 1) :=
    (h₂.1 _ le_rfl).symm.trans ((h₂.2 (i + 2) le_rfl).trans (h₁.2 (i + 1) (by omega)))
  have k₃ {j : ℕ} (hj : i ≤ j) : h (j + 1) = g (j + 2) :=
    (h₃.2 (j + 1) (by omega)).trans ((h₂.2 (j + 3) (by omega)).trans (h₁.2 (j + 2) (by omega)))
  have k₄ {j : ℕ} (hj : j ≤ i) : h j = g j :=
    (h₃.1 j (by omega)).trans ((h₂.1 j (by omega)).trans (h₁.1 j hj))
  have k₅ {j : ℕ} (hj : g₁ (j + (i + 2)) = true) : ∃ j, g j = true := by
    obtain - | j := j
    · exact ⟨_, k₂.symm.trans ((congrArg g₁ (Nat.zero_add _)).symm.trans hj)⟩
    · exact ⟨_, (h₁.2 (j + i) (by omega)).symm.trans ((congrArg g₁ (by omega)).trans hj)⟩
  refine ⟨⟨fun j hj => k₄ hj, fun j hj => k₃ hj⟩, fun hp => ?_, ?_⟩
  · rcases e₃.1 hp with hp | hp
    · exact .inl hp
    rcases e₂.1 hp with ⟨j, hj⟩ | hp
    · rcases lt_or_ge j (i + 2) with hj' | hj'
      · exact .inr ⟨j, (h₃.1 j (by omega)).trans ((h₂.1 j (by omega)).trans hj)⟩
      · exact .inl (k₅ (j := j - (i + 2)) (by rwa [Nat.sub_add_cancel hj']))
    rcases e₁.1 hp with ⟨j, hj⟩ | hp
    · rcases lt_or_ge j (i + 2) with hj' | hj'
      · exact .inr ⟨j, (h₃.1 j (by omega)).trans hj⟩
      · exact .inl (k₅ (j := j - i) ((congrArg g₁ (by omega)).trans ((h₂.2 j hj').symm.trans hj)))
    · exact .inr (e₀.1 hp)
  · simp [Piece.corners, hv, Finset.sum_range_succ, k₀, k₁, k₂]

/-! ### Exterior angles -/

/-- The corner number `r` of a vertex, between its leg number `r` and the leg before it, lies beside
a double leg. -/
def BesideDouble (v : signature.Vertex) (r : ℕ) : Prop :=
  (signature.legs v)[r]? = some double ∨ (signature.legs v)[(r + 2) % 3]? = some double

instance (v : signature.Vertex) (r : ℕ) : Decidable (BesideDouble v r) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- The formal angle, in degrees, at a vertex between its leg number `r` and the leg before it:
between single legs it depends on the third leg, and beside a double leg it is `150`. -/
def cornerAngle (v : signature.Vertex) (r : ℕ) : ℕ :=
  if BesideDouble v r then 150 else formalAngle ((signature.legs v).getD ((r + 1) % 3) single)

/-- The exterior angle of a corner between single legs, and a full turn beside a double leg. -/
def strictAngle (v : signature.Vertex) (r : ℕ) : ℕ :=
  if BesideDouble v r then 360 else 180 - cornerAngle v r

instance : IsWeight (S := signature) (Piece.corners fun v r => 180 - cornerAngle v r) :=
  isWeight_corners (by decide)

instance : IsWeight (S := signature) (Piece.corners strictAngle) :=
  isWeight_corners (by decide)

/-- At the corners of single strands the exterior angles are at least `60` degrees. -/
theorem exists_shaded_touch {d : List singleSignature.Layer}
    (hs : Shaded (Piece.corners strictAngle) (slicesOf (embedMap.layers d)) g h n p) :
    ∃ m, Shaded Piece.touch (slicesOf d) g h m p ∧ 60 * m ≤ n := by
  induction d generalizing g n p with
  | nil =>
    obtain ⟨rfl, rfl, e⟩ := shaded_nil_iff.1 hs
    exact ⟨0, shaded_nil_iff.2 ⟨rfl, rfl, e⟩, le_rfl⟩
  | cons x d ih =>
    obtain ⟨l, k, r⟩ := x
    obtain ⟨g', n', p', h₁, h₂, rfl, e⟩ := shaded_cons_iff.1 hs
    obtain ⟨m, h₃, h₄⟩ := ih h₂
    have e₀ : (embedMap.word l).length = l.length := List.length_map ..
    have e₁ : (embedMap.piece k).dom.length = k.dom.length := by cases k <;> rfl
    have e₂ : (embedMap.piece k).cod.length = k.cod.length := by cases k <;> rfl
    have hc : Continues l.length k.dom.length k.cod.length g g' := by
      rw [← e₀, ← e₁, ← e₂]
      exact h₁
    refine ⟨_, shaded_cons_iff.2 ⟨g', m, p', hc, h₃, rfl, e⟩, ?_⟩
    have h₅ : 60 * k.touch l.length g' ≤ (embedMap.piece k).corners strictAngle
        (embedMap.word l).length g' := by
      rw [e₀]
      cases k with
      | vertex v =>
        exact Piece.mul_touch_le_corners (S := signature) (w := strictAngle) (k := .vertex none)
          fun v hv => by
            obtain rfl : v = none := (Piece.vertex.inj hv).symm
            exact ⟨by decide, (hc.2 _ le_rfl).trans (hc.1 _ le_rfl).symm,
              fun r hr _ => (by decide : ∀ r < 3, 60 ≤ strictAngle none r) r hr⟩
      | cup => exact Nat.zero_le _
      | cap => exact Nat.zero_le _
    rw [mul_add]
    exact Nat.add_le_add h₅ h₄

/-! ### Corners that are shaded at the end -/

variable {a z : List signature.Slice} {l r t : List Strand}

/-- Two gaps beside a single end belong to corners of a vertex. -/
theorem le_of_shaded_beside (ha : run (S := signature) [] a = some (l ++ single :: r))
    (hs : Shaded (Piece.corners strictAngle) a g h n p)
    (hh : ∀ j, h j = true ↔ j = l.length ∨ j = l.length + 1) : 120 ≤ n := by
  obtain ⟨w, r', x, y, rfl, hx, hy, -, hi⟩ | ⟨l', w, x, y, rfl, hx, hy, -, hi⟩ |
    ⟨v, w, z, hv, hz, hi⟩ := exists_arc_or_vertex (S := signature) ha
  · have h₁ := (hh _).1 ((Shaded.arc_gaps hy (hi.shaded_iff.1 hs)).1.trans ((hh _).2 (.inl rfl)))
    omega
  · have h₁ := (Shaded.arc_gaps hy (hi.shaded_iff.1 hs)).1.symm.trans ((hh _).2 (.inr (by
      simp; omega)))
    have h₂ := (hh _).1 h₁
    simp at h₂
    omega
  · obtain rfl : w = (signature.legs v).tail := by rw [hv]; rfl
    obtain ⟨m, n₁, n₂, p₁, p₂, h₁, h₂, rfl, -⟩ := shaded_append_iff.1 (hi.shaded_iff.1 hs)
    obtain ⟨-, -, rfl⟩ := Shaded.of_mergeSlices h₂
    have h₃ := (by decide : ∀ v, (signature.legs v).head? = some single →
      120 ≤ strictAngle v 0 + strictAngle v 1) v (by rw [hv]; rfl)
    rw [if_pos ((hh _).2 (.inl rfl)), if_pos ((hh _).2 (.inr rfl))]
    omega

/-- The slices of a face that is open at the end, between two single ends, and that the edges `u`
leave downwards. -/
def openFace : List Strand → List signature.Slice
  | [] => [(0, .cup single)]
  | c :: u => shift 1 (openFace u) ++ mergeSlices (cornerVertex 0 c)

/-- **Following the sides of a face** that is open at the end. -/
theorem NonElliptic.exists_openFace (hz : NonElliptic z (l ++ single :: single :: r))
    (hs : Shaded (Piece.corners strictAngle) z g h n p) (hh : ∀ j, h j = true ↔ j = l.length + 1)
    (hn : n < 240) : ∃ u x, run (S := signature) [] x = some (l ++ u ++ r) ∧
      SliceIso (S := signature) [] z (x ++ shift l.length (openFace u)) ∧
        (u.map fun c => 180 - formalAngle c).sum ≤ n := by
  induction n using Nat.strong_induction_on generalizing z l h p with
  | _ n ih =>
  obtain ⟨w, r', x, y, e, hx, hy, -, hi⟩ | ⟨l', w, x, y, rfl, hx, hy, -, hi⟩ |
    ⟨v, w, z', hv, hz', hi⟩ := exists_arc_or_vertex (S := signature) hz.word_run
  · have h₁ := (hh _).1 ((Shaded.arc_gaps hy (hi.shaded_iff.1 hs)).2.trans ((hh _).2 rfl))
    obtain rfl := List.length_eq_zero_iff.1 (by omega : w.length = 0)
    obtain rfl : r = r' := by simpa using e
    have hy' := (hz.of_arc hi hx hy).2
    have hy₀ := hy'.iso_nil (hy'.double_notMem_dom List.not_mem_nil)
    refine ⟨[], x, by simpa using hx, hi.trans ?_, Nat.zero_le _⟩
    have h₄ := (hy₀.shift (l ++ [single]) (single :: r)).append_left
      (by simpa using arc_run hx single)
    simpa [shift, Function.comp_def, Nat.add_assoc, openFace] using h₄
  · have h₁ := (Shaded.arc_gaps hy (hi.shaded_iff.1 hs)).1.symm.trans ((hh _).2 (by simp; omega))
    have h₂ := (hh _).1 h₁
    simp at h₂
    omega
  · have hv₃ := (by decide : ∀ v, (signature.legs v).length = 3) v
    rw [hv] at hv₃
    obtain ⟨b, c, rfl⟩ := List.length_eq_two.1 (Nat.succ_injective hv₃)
    obtain ⟨m, n₁, n₂, p₁, p₂, h₁, h₂, rfl, -⟩ := shaded_append_iff.1 (hi.shaded_iff.1 hs)
    have ev : (0, .vertex v) :: shift 1 (nestedCaps [b, c]) = mergeSlices v := by
      rw [mergeSlices, hv]
      rfl
    rw [ev] at h₂ hi
    obtain ⟨hm, -, e⟩ := Shaded.of_mergeSlices h₂
    have hm₀ {j : ℕ} (hj : j ≤ l.length) : ¬ m j = true := fun h => by
      have h₃ := (hh j).1 ((hm.1 j hj).trans h)
      omega
    have hm₁ {j : ℕ} (hj : l.length + 2 ≤ j) : m j = true ↔ j = l.length + 2 := by
      have h₃ := hm.2 (j - 2) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at h₃
      rw [← h₃, hh]
      omega
    rw [if_neg fun h => absurd ((hh _).1 h) (by omega), if_pos ((hh _).2 rfl)] at e
    obtain ⟨-, h₃⟩ | ⟨rfl, rfl, h₃, h₄, h₅⟩ := (by decide : ∀ v b c,
      signature.legs v = [single, b, c] → b = double ∧ 360 ≤ strictAngle v 1 ∨
        b = single ∧ v = cornerVertex 0 c ∧ strictAngle v 1 = 180 - formalAngle c ∧
          60 ≤ strictAngle v 1 ∧ 60 ≤ strictAngle v 2) v b c hv
    · omega
    have hz₁ : run (S := signature) [] z' = some ((l ++ [c]) ++ single :: single :: r) := by
      simpa using hz'
    by_cases hm₂ : m (l.length + 1) = true
    · have h₆ := le_of_shaded_beside hz₁ h₁ fun j => by
        rw [List.length_append, List.length_singleton]
        obtain hj | rfl | hj : j ≤ l.length ∨ j = l.length + 1 ∨ l.length + 2 ≤ j := by omega
        · exact iff_of_false (hm₀ hj) (by omega)
        · exact iff_of_true hm₂ (.inl rfl)
        · rw [hm₁ hj]
          omega
      rw [if_pos hm₂] at e
      omega
    · obtain ⟨u, x, hx, hi', hu⟩ := ih n₁ (by omega) (h := m) (l := l ++ [c])
        (hz.of_append hi hz₁) h₁ (fun j => by
          rw [List.length_append, List.length_singleton]
          obtain hj | rfl | hj : j ≤ l.length ∨ j = l.length + 1 ∨ l.length + 2 ≤ j := by omega
          · exact iff_of_false (hm₀ hj) (by omega)
          · exact iff_of_false hm₂ (by omega)
          · exact hm₁ hj) (by omega)
      refine ⟨c :: u, x, by simpa using hx, ?_, ?_⟩
      · have h₆ := hi.trans (hi'.append_right _)
        simpa [openFace, shift, Function.comp_def, Nat.add_assoc] using h₆
      · rw [List.map_cons, List.sum_cons]
        omega

/-! ### Open faces are faces -/

/-- An open face fits between the edges that leave it downwards and its two ends. -/
theorem openFace_run (u : List Strand) :
    run (S := signature) u (openFace u) = some [single, single] := by
  induction u with
  | nil => rfl
  | cons c u ih =>
    refine (runs_append_iff (S := signature)).2 ⟨[c, single, single], ?_, by cases c <;> rfl⟩
    simpa using runs_shift ih [c] []

/-- A side of an open face, with its vertex drawn above the edge that leaves downwards. -/
theorem mergeSlices_sliceIso (c : Strand) : SliceIso (S := signature) [c, single, single]
    (mergeSlices (cornerVertex 0 c))
      [(2, .vertex (cornerVertex 1 c)), (1, .cap single), (0, .cap c)] :=
  .of_execScript (os := [(0, .twist (cornerVertex 2 c)), (1, .twist (cornerVertex 1 c)),
    (4, .fromLeft), (3, .fromLeft), (2, .fromLeft), (1, .fromLeft), (0, .straightLeft),
    (3, .fromLeft), (2, .fromLeft), (1, .fromLeft), (0, .straightLeft)]) (by cases c <;> rfl)

/-- A double edge that closes an open face. -/
theorem mergeSlices_double_sliceIso : SliceIso (S := signature) [single, single]
    (mergeSlices (some 2)) (slicesOf (cornerLayers [] [double])) :=
  .of_execScript (os := [(0, .twist (some 1)), (2, .fromLeft), (1, .fromLeft), (0, .straightLeft)])
    rfl

/-- **Open faces are faces** once they are closed, with the lower edges bent down. -/
theorem openFace_sliceIso (u w : List Strand) : SliceIso (S := signature) u
    (openFace u ++ slicesOf (cornerLayers [] w))
      (shift u.length (slicesOf (faceLayers (u.reverse ++ w))) ++ nestedCaps u) := by
  induction u generalizing w with
  | nil =>
    rw [List.length_nil, shift_zero]
    exact (List.append_nil _).symm ▸ .refl _ _
  | cons c u ih =>
    have hX : run (S := signature) [single, single] (slicesOf (cornerLayers [] w)) = some w :=
      runs_slicesOf (S := signature) (cornerLayers_isWeb w [])
    have hu : run (S := signature) (c :: u) (shift 1 (openFace u)) = some [c, single, single] := by
      simpa using runs_shift (openFace_run u) [c] []
    have h₁ := ((mergeSlices_sliceIso c).append_right (slicesOf (cornerLayers [] w))).append_left hu
    have h₂ := ((SliceIso.exchange_list (S := signature) (u := [c, c]) (u' := [])
      (a := [(0, .cap c)]) (by cases c <;> rfl) hX).append_left (w := [c, single, single])
        (p := [(2, .vertex (cornerVertex 1 c)), (1, .cap single)]) (by cases c <;> rfl)).append_left
          hu
    have h₃ := ((ih (c :: w)).shift [c] []).append_right [(0, .cap c)]
    have e : slicesOf (cornerLayers [] (c :: w)) =
        [(1, .vertex (cornerVertex 1 c)), (0, .cap single)] ++
          shift 1 (slicesOf (cornerLayers [] w)) := by
      rw [slicesOf_cornerLayers, slicesOf_cornerLayers, shift_append, shift_cornerSlices]
      simp [cornerSlices, shift, Nat.add_comm]
    rw [e, List.length_singleton, shift_append, shift_append, shift_append, shift_shift,
      shift_shift, Nat.add_comm 1 u.length, show shift (S := signature) 1
        [(1, .vertex (cornerVertex 1 c)), (0, .cap single)] =
          [(2, .vertex (cornerVertex 1 c)), (1, .cap single)] from rfl] at h₃
    rw [List.length_nil, shift_zero] at h₂
    simp only [openFace, nestedCaps, List.append_assoc] at h₁ h₂ h₃ ⊢
    refine h₁.trans (h₂.trans ?_)
    simpa using h₃

/-- A face of less than a full turn is no non-elliptic web. -/
theorem not_isNonElliptic_face {w : List Strand}
    (hw : (w.map fun c => 180 - formalAngle c).sum < 360) :
    ¬ IsNonElliptic (Quot.mk _ (⟨_, faceLayers_isWeb w⟩ : signature.Web [] w)) :=
  fun h => (h _ rfl).2.2 w hw (contains_of_slices (.refl _ _))

/-- **The faces of a non-elliptic web** away from the double strands have at least a full turn. -/
theorem NonElliptic.le_of_shaded (h : NonElliptic a t) (hs : Shaded (S := signature)
      (Piece.corners strictAngle) a (fun _ => false) (fun _ => false) n p) (hp : p) : 360 ≤ n := by
  refine NonElliptic.induction (motive := fun a _ => ∀ n p, Shaded (S := signature)
    (Piece.corners strictAngle) a (fun _ => false) (fun _ => false) n p → p → 360 ≤ n)
      ?_ ?_ ?_ ?_ h n p hs hp
  · exact fun a b t hi h n p hs => h n p (hi.shaded_iff.1 hs)
  · intro a t h ht ha n p hs hp
    obtain ⟨k, d, rfl, rfl, hd⟩ := h.exists_single ht ha
    obtain ⟨m, h₁, h₂⟩ := exists_shaded_touch hs
    have h₃ := (forall_shaded_iff d 6).2 ((isNonElliptic_iff_six_vertices d).1 hd) m p h₁ hp
    omega
  · intro x y l w r _ hy hx' hy' n p hs hp
    obtain ⟨n₁, n₂, p₁, p₂, h₁, h₂, rfl, h₃⟩ := hs.of_arc hy.word_run
    rcases h₃ hp with hp | hp
    · exact (hx' _ _ h₁ hp).trans (Nat.le_add_right ..)
    · exact (hy' _ _ h₂ hp).trans (Nat.le_add_left ..)
  · intro z l r ha hz ih n p hs hp
    obtain ⟨m, n₁, n₂, p₁, p₂, h₁, h₂, rfl, e⟩ := shaded_append_iff.1 hs
    obtain ⟨hm, h₃, rfl⟩ := Shaded.of_mergeSlices h₂
    have hm' (j : ℕ) (hj : m j = true) : j = l.length + 1 := by
      by_contra hne
      rcases le_or_gt j l.length with h | h
      · exact Bool.false_ne_true ((hm.1 j h).trans hj)
      · have h₄ := hm.2 (j - 2) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at h₄
        exact Bool.false_ne_true (h₄.trans hj)
    by_cases hl : m (l.length + 1) = true
    · by_contra hn
      have e₂ : strictAngle (some 2) 2 = 120 := by decide
      rw [if_pos hl, e₂] at hn
      obtain ⟨u, x, hx, hi, hu⟩ := NonElliptic.exists_openFace (l := l) (r := r)
        (by simpa using hz) h₁ (fun j => ⟨hm' j, fun h => h ▸ hl⟩) (by omega)
      have h₄ := ((mergeSlices_double_sliceIso.append_left (openFace_run u)).trans
        (openFace_sliceIso u [double])).shift l r
      have h₅ := h₄.append_left hx
      rw [shift_append, shift_append, shift_shift, ← List.append_assoc, ← List.append_assoc] at h₅
      refine not_isNonElliptic_face (w := u.reverse ++ [double]) ?_ (ha.isNonElliptic (l := l ++ u)
        (pre := x) (r := r) (post := shift l.length (nestedCaps u))
          ((hi.append_right _).trans (by simpa using h₅)) (by simpa using hx))
      have e₃ : ([double].map fun c => 180 - formalAngle c).sum = 120 := rfl
      rw [List.map_append, List.sum_append, e₃, List.map_reverse, List.sum_reverse]
      omega
    · obtain rfl : m = fun _ => false := funext fun j =>
        Bool.eq_false_of_not_eq_true fun hj => hl (hm' j hj ▸ hj)
      refine (ih _ _ h₁ ?_).trans (Nat.le_add_right ..)
      exact (e.1 hp).resolve_right fun hp => by simpa using h₃ hp

/-! ### Corners beside double strands -/

/-- If no double strand ends below, then the regions beside the double strands reach the upper
ends. -/
theorem Shaded.corners_strictAngle {s t : List Strand} (ha : run (S := signature) s a = some t)
    (hd : ∀ x ∈ a, double ∉ x.2.dom) (hs : Shaded (Piece.corners fun v r => 180 - cornerAngle v r) a
      g (fun _ => false) n p) :
    Shaded (Piece.corners strictAngle) a g (fun _ => false) n p ∧
      ∀ j, s[j]? = some double → g j = false ∧ g (j + 1) = false := by
  induction a generalizing s g n p with
  | nil =>
    obtain ⟨rfl, rfl, e⟩ := shaded_nil_iff.1 hs
    exact ⟨shaded_nil_iff.2 ⟨rfl, rfl, e⟩, fun _ _ => ⟨rfl, rfl⟩⟩
  | cons x a ih =>
    obtain ⟨i, k⟩ := x
    obtain ⟨l, m, rfl, rfl, ha'⟩ := (runs_cons_iff (S := signature)).1 ha
    obtain ⟨g', n', p', h₁, h₂, rfl, e⟩ := shaded_cons_iff.1 hs
    obtain ⟨h₃, h₄⟩ := ih ha' (fun x hx => hd x (List.mem_cons_of_mem _ hx)) h₂
    have hk : double ∉ k.dom := hd _ (List.mem_cons_self ..)
    refine ⟨shaded_cons_iff.2 ⟨g', n', p', h₁, h₃, congrArg (· + n') ?_, e⟩, fun j hj => ?_⟩
    · rcases k with c | c | v
      · rfl
      · rfl
      refine Finset.sum_congr rfl fun r hr => ?_
      have hv : (Piece.vertex v : signature.Piece).cod.length = 3 :=
        (by decide : ∀ v, (signature.legs v).length = 3) v
      by_cases hb : BesideDouble v r
      · have h₅ {j : ℕ} (hj : (signature.legs v)[j]? = some double) :
            g' (l.length + j) = false ∧ g' (l.length + j + 1) = false := h₄ _ (by
          rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right ..),
            Nat.add_sub_cancel_left]
          exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 hj).1).trans hj)
        suffices h₆ : g' (l.length + r) = false by
          rw [h₆]
          rfl
        rcases hb with hb | hb
        · exact (h₅ hb).1
        obtain rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 := by
          have hr := Finset.mem_range.1 hr
          rw [show (signature.legs v).length = 3 from hv] at hr
          omega
        · exact (h₁.1 _ le_rfl).trans ((h₁.2 _ le_rfl).symm.trans (hv.symm ▸ (h₅ hb).2))
        · exact (h₅ (j := 0) hb).2
        · exact (h₅ (j := 1) hb).2
      · rw [strictAngle, if_neg hb]
    · rw [List.append_assoc] at hj
      rcases lt_or_ge j l.length with hl | hl
      · rw [List.getElem?_append_left hl] at hj
        rw [← h₁.1 j hl.le, ← h₁.1 (j + 1) hl]
        exact h₄ j (by rwa [List.append_assoc, List.getElem?_append_left hl])
      rw [List.getElem?_append_right hl] at hj
      rcases lt_or_ge (j - l.length) k.dom.length with hk' | hk'
      · rw [List.getElem?_append_left hk'] at hj
        exact absurd (List.mem_of_getElem? hj) hk
      rw [List.getElem?_append_right hk'] at hj
      obtain ⟨q, rfl⟩ : ∃ q, j = q + k.dom.length := ⟨j - k.dom.length, by omega⟩
      have h₅ := h₄ (q + k.cod.length) (by
        rw [List.append_assoc, List.getElem?_append_right (by omega),
          List.getElem?_append_right (by omega), ← hj]
        congr 1
        omega)
      rw [Nat.add_right_comm] at h₅ ⊢
      rwa [← h₁.2 q (by omega), ← h₁.2 (q + 1) (by omega)]

/-- The faces of a non-elliptic web have at least a full turn. -/
theorem NonElliptic.le_of_shaded_cornerAngle (h : NonElliptic a t) (hs : Shaded (S := signature)
    (Piece.corners fun v r => 180 - cornerAngle v r) a (fun _ => false) (fun _ => false) n p)
    (hp : p) : 360 ≤ n := by
  obtain ⟨b, hi, hb⟩ := h.exists_sliceIso
  exact (h.congr hi).le_of_shaded
    (Shaded.corners_strictAngle (h.congr hi).word_run hb (hi.shaded_iff.1 hs)).1 hp

/-- The inside of a face above the arc that starts it. -/
theorem exists_shaded_cornerLayers (w done : List Strand) :
    ∃ q, Shaded (Piece.corners fun v r => 180 - cornerAngle v r) (slicesOf (cornerLayers done w))
      (fun j => decide (j = done.length + 1)) (fun _ => false)
        (w.map fun c => 180 - formalAngle c).sum q := by
  induction w generalizing done with
  | nil =>
    exact ⟨_, .cons ⟨fun j (hj : j ≤ done.length) => (decide_eq_false (by omega)).symm,
      fun j (hj : done.length ≤ j) => (decide_eq_false (by simp [Piece.dom]; omega)).symm⟩ (.nil _)⟩
  | cons c w ih =>
    obtain ⟨q, hq⟩ := ih (done ++ [c])
    refine ⟨_, shaded_cons_iff.2 ⟨fun j => decide (j = done.length + 1 ∨ j = done.length + 4), _, _,
      ⟨fun j hj => ?_, fun j hj => ?_⟩, shaded_cons_iff.2 ⟨_, _, _,
        ⟨fun j (hj : j ≤ done.length) => ?_, fun j (hj : done.length ≤ j) => ?_⟩, hq, rfl, Iff.rfl⟩,
          ?_, Iff.rfl⟩⟩
    · rw [List.length_append, List.length_singleton] at hj
      exact decide_eq_decide.2 (by omega)
    · have hv : (Piece.vertex (if c = double then some 1 else none) : signature.Piece).cod.length =
        3 := (by decide : ∀ v, (signature.legs v).length = 3) _
      rw [List.length_append, List.length_singleton] at hj
      exact decide_eq_decide.2 (by rw [hv]; simp only [Piece.dom, List.length_nil]; omega)
    · rw [List.length_append, List.length_singleton]
      exact decide_eq_decide.2 (by omega)
    · rw [List.length_append, List.length_singleton]
      exact decide_eq_decide.2 (by
        simp only [Piece.dom, Piece.cod, List.length_cons, List.length_nil]
        omega)
    · have h := (by decide : ∀ c, 180 - cornerAngle (if c = double then some 1 else none) 0 =
        180 - formalAngle c) c
      have hv := (by decide : ∀ v, (signature.legs v).length = 3)
      rw [List.map_cons, List.sum_cons, ← h]
      simp [Piece.corners, hv, Finset.sum_range_succ]

/-- The inside of a face has the exterior angles of the face. -/
theorem shaded_faceLayers (w : List Strand) :
    Shaded (Piece.corners fun v r => 180 - cornerAngle v r) (slicesOf (faceLayers w))
      (fun _ => false) (fun _ => false) (w.map fun c => 180 - formalAngle c).sum True := by
  obtain ⟨q, hq⟩ := exists_shaded_cornerLayers w []
  refine shaded_cons_iff.2 ⟨_, _, _, ⟨fun j (hj : j ≤ 0) => ?_, fun j _ => ?_⟩, hq,
    (Nat.zero_add _).symm, iff_of_true trivial (.inr (hq.of_exists ⟨1, rfl⟩))⟩
  · exact decide_eq_false (by simp; omega)
  · exact decide_eq_false (by simp [Piece.cod])

end Skein.G2
