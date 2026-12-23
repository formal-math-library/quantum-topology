/-
The numbering of the components of the code of a framed link diagram.
-/
import Canon.Diagram.Linking
import Canon.Lemmas.Diagram.Component
import Canon.Lemmas.Diagram.PlanarCrossings
import Canon.Lemmas.RefinedNotions.Satellite.CableWrithe
import Canon.Lemmas.RefinedNotions.Satellite.CodeOrientation
import Canon.Lemmas.RefinedNotions.Satellite.SlicedCode

/-!
# The components of the code of a diagram

The components of a framed link diagram have names and directions.  They number and orient the
components of its code, which has the same linking numbers and framings.

## Main results

* `RefinedNotions.exists_direction_names`: the names of the strands are labels of the arcs.
* `RefinedNotions.exists_eq_name`: labels along the strands are labels of the components.
* `RefinedNotions.exists_numbering`: **the numbering of the code**.
-/

open Diagram Diagram.Layered FoamCat BarNatan

namespace RefinedNotions

variable {r : ℕ}

/-- The names of the strands of a row. -/
def rowName (u : List (TangleStrand r)) (a : ℕ) : Option (Fin r) := (u[a]?).elim none Prod.fst

theorem rowName_left (u v : List (TangleStrand r)) {a : ℕ} (h : a < u.length) :
    rowName (u ++ v) a = rowName u a := by
  rw [rowName, List.getElem?_append_left h, rowName]

theorem rowName_right (u v : List (TangleStrand r)) (a : ℕ) :
    rowName (u ++ v) (u.length + a) = rowName v a := by
  rw [rowName, List.getElem?_append_right (by omega), rowName, Nat.add_sub_cancel_left]

theorem rowName_pair (u v : List (TangleStrand r)) (x y : TangleStrand r) :
    (∀ a < u.length, rowName (u ++ [x, y] ++ v) a = rowName u a) ∧
      rowName (u ++ [x, y] ++ v) u.length = x.1 ∧
      rowName (u ++ [x, y] ++ v) (u.length + 1) = y.1 ∧
      ∀ b, rowName (u ++ [x, y] ++ v) (u.length + 2 + b) = rowName v b := by
  rw [List.append_assoc]
  refine ⟨fun a ha => rowName_left _ _ ha, rowName_right u _ 0, rowName_right u _ 1, fun b => ?_⟩
  rw [Nat.add_assoc, rowName_right, Nat.add_comm 2]
  rfl

theorem rowName_skip (u v : List (TangleStrand r)) (x y : TangleStrand r) :
    (∀ a < u.length, rowName (u ++ [x, y] ++ v) a = rowName (u ++ [] ++ v) a) ∧
      ∀ b, rowName (u ++ [x, y] ++ v) (u.length + 2 + b) =
        rowName (u ++ [] ++ v) (u.length + b) := by
  rw [List.append_nil]
  exact ⟨fun a ha => ((rowName_pair u v x y).1 a ha).trans (rowName_left _ _ ha).symm,
    fun b => ((rowName_pair u v x y).2.2.2 b).trans (rowName_right _ _ b).symm⟩

/-- The names of the strands of a layer are constant along its arcs. -/
theorem exists_isConstant_rowName (l : TangleLayer r) {n : ℕ}
    (hn : (l.dom TangleStrand.reverse PEmpty.elim).length = n)
    (h : (PlanarPiece.ofLayer l).place + (PlanarPiece.ofLayer l).ins ≤ n)
    {f : ArcEnd (Fin (PlanarPiece.ofLayer l).crossings) (fun _ => 4)
      (n + (PlanarPiece.ofLayer l).after n) → Bool}
    (hf : ∀ ε : ℤ, (∑ c, if arcSign f (fun _ => pieceOver (PlanarPiece.ofLayer l)) c = ε
        then 1 else 0) = crossingCount ε [l]) :
    ∃ φ : Fin (PlanarPiece.ofLayer l).crossings → Fin 4 → Option (Fin r),
      IsConstant (pieceArcs (PlanarPiece.ofLayer l) h)
        (rowName (l.dom TangleStrand.reverse PEmpty.elim))
        (rowName (l.cod TangleStrand.reverse PEmpty.elim)) φ ∧
      (∀ c d, φ c (d + 2) = φ c d) ∧
      ∀ (P : Option (Fin r) → Option (Fin r) → Prop) [DecidableRel P],
        (∑ c, if P (φ c 0) (φ c 1)
          then arcSign f (fun _ => pieceOver (PlanarPiece.ofLayer l)) c else 0) =
            crossingSum P [l] := by
  obtain ⟨u, p, v⟩ := l
  rcases p with e | x | x | ⟨x, y, o⟩
  · exact e.elim
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := by
      refine ⟨n - 2, ?_⟩
      have h' : u.length + 2 ≤ n := h
      omega
    have hu : u.length ≤ m := by
      have h' : u.length + 2 ≤ m + 2 := h
      omega
    refine ⟨fun c => c.elim0, ?_, fun c => c.elim0, fun P _ => rfl⟩
    have hs := rowName_skip u v x.reverse x
    exact (isConstant_flatArcs_iff (TemperleyLiebB.Diagram.capAt u.length hu) _ _ _).2
      ((constant_capAt_iff hu _ _).2 ⟨hs.1, fun b _ => hs.2 b,
        (rowName_pair u v x.reverse x).2.1.trans (rowName_pair u v x.reverse x).2.2.1.symm⟩)
  · refine ⟨fun c => c.elim0, ?_, fun c => c.elim0, fun P _ => rfl⟩
    have hs := rowName_skip u v x x.reverse
    exact (isConstant_flatArcs_iff (TemperleyLiebB.Diagram.cupAt u.length h) _ _ _).2
      ((constant_flip_iff _ _ _).2 ((constant_capAt_iff h _ _).2 ⟨hs.1, fun b _ => hs.2 b,
        (rowName_pair u v x x.reverse).2.1.trans (rowName_pair u v x x.reverse).2.2.1.symm⟩))
  · have hx := rowName_pair u v x y
    have hy := rowName_pair u v y x
    refine ⟨fun _ => ![x.1, y.1, x.1, y.1], (isConstant_crossingArcs_iff h _ _ _).2
      ⟨fun a ha => (hx.1 a ha).trans (hy.1 a ha).symm,
        fun b _ => (hx.2.2.2 b).trans (hy.2.2.2 b).symm, fun d => ?_⟩, fun _ d => ?_, fun P _ => ?_⟩
    · fin_cases d
      · exact hx.2.1.symm
      · exact hx.2.2.1.symm
      · exact hy.2.2.1.symm
      · exact hy.2.1.symm
    · fin_cases d <;> rfl
    · have h1 := hf (crossingSign x y o)
      have h2 : crossingCount (crossingSign x y o)
          [((u, .inr (.inr (.inr (x, y, o))), v) : TangleLayer r)] = 1 := by
        simp [crossingCount]
      rw [h2] at h1
      have h3 : arcSign f (fun _ => pieceOver (PlanarPiece.ofLayer
          ((u, .inr (.inr (.inr (x, y, o))), v) : TangleLayer r))) (0 : Fin 1) =
            crossingSign x y o := by
        by_contra hne
        exact absurd ((Fin.sum_univ_one _).symm.trans h1) (by rw [if_neg hne]; decide)
      refine (Fin.sum_univ_one _).trans ?_
      rw [h3]
      by_cases hP : P x.1 y.1 <;> simp [crossingSum, hP]

/-- The names of the strands on the lines of a diagram, counted from the top. -/
def lineName (u : List (TangleStrand r)) (ls : List (TangleLayer r)) (j : ℕ) :
    ℕ → Option (Fin r) :=
  rowName (regionWord u ls (ls.length - j))

theorem lineName_cons (u : List (TangleStrand r)) (l : TangleLayer r) (ls : List (TangleLayer r))
    {j : ℕ} (hj : j ≤ ls.length) :
    lineName (l.cod TangleStrand.reverse PEmpty.elim) ls j = lineName u (l :: ls) j := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hj
  have h1 : ls.length - j = k := by omega
  have h2 : (l :: ls).length - j = k + 1 := by rw [List.length_cons]; omega
  rw [lineName, lineName, h1, h2]
  cases k with
  | zero => rfl
  | succ k => rfl

/-- The directions and the names of the strands of a diagram, with the signs of its crossings. -/
theorem exists_direction_names : ∀ (ls : List (TangleLayer r)) {n : ℕ}
    {u v : List (TangleStrand r)} (_ : u.length = n)
    (_ : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim u ls v)
    (hf : Fits n (ls.map PlanarPiece.ofLayer)),
    ∃ f φ, IsDirection (planarArcs n (ls.map PlanarPiece.ofLayer) hf) (up u) (up v) f ∧
      IsWordLabelling (lineName u ls) n (ls.map PlanarPiece.ofLayer) hf φ ∧
      (∀ c d, φ c (d + 2) = φ c d) ∧
      ∀ (P : Option (Fin r) → Option (Fin r) → Prop) [DecidableRel P],
        (∑ c, if P (φ c 0) (φ c 1) then arcSign f (wordOver (ls.map PlanarPiece.ofLayer)) c
          else 0) = crossingSum P ls
  | [], n, u, _, _, h, _ => by
    cases h
    refine ⟨_, fun c => c.elim0, isDirection_flatArcs (TemperleyLiebB.Diagram.id n) _ _ ?_, trivial,
      fun c => c.elim0, fun P _ => rfl⟩
    rintro (i | i)
    · rfl
    · exact (Bool.not_not _).symm
  | l :: ls, n, _, v, hn, ⟨hu, h⟩, hf => by
    subst hu
    obtain ⟨g', hP, hc'⟩ := exists_isDirection_pieceArcs l hn hf.1
    obtain ⟨φ', hφ', hs', hS'⟩ := exists_isConstant_rowName l hn hf.1 hc'
    obtain ⟨g, φ, hW, hφ, hs, hS⟩ := exists_direction_names ls
      ((length_cod l).trans (congrArg _ hn)) h hf.2
    obtain ⟨f, hf', hup, hlow⟩ := exists_isDirection_stack hW hP
    let p := PlanarPiece.ofLayer l
    let w := ls.map PlanarPiece.ofLayer
    let ψ : Fin (p.crossings + wordCrossings w) → Fin 4 → Option (Fin r) := fun c =>
      Fin.addCases φ' φ c
    have e₁ : ∀ c, ψ (Fin.castAdd (wordCrossings w) c) = φ' c := fun c => Fin.addCases_left c
    have e₂ : ∀ c, ψ (Fin.natAdd p.crossings c) = φ c := fun c => Fin.addCases_right c
    have h1 : ∀ q, arcSign f (wordOver (p :: w)) (Fin.castAdd (wordCrossings w) q) =
        arcSign g' (fun _ => pieceOver p) q := fun q =>
      arcSign_congr (hlow q) (Fin.addCases_left (n := wordCrossings w) (motive := fun _ => Bool)
        (left := fun _ => pieceOver p) (right := wordOver w) q)
    have h2 : ∀ q, arcSign f (wordOver (p :: w)) (Fin.natAdd p.crossings q) =
        arcSign g (wordOver w) q := fun q =>
      arcSign_congr (hup q) (Fin.addCases_right (m := p.crossings) (motive := fun _ => Bool)
        (left := fun _ => pieceOver p) (right := wordOver w) q)
    refine ⟨f, ψ, hf', ⟨?_, ?_⟩, fun c d => ?_, fun P _ => ?_⟩
    · have h3 : lineName (l.dom TangleStrand.reverse PEmpty.elim) (l :: ls) (w.length + 1) =
          rowName (l.dom TangleStrand.reverse PEmpty.elim) := by
        rw [lineName, List.length_cons, List.length_map, Nat.sub_self]
        rfl
      have h4 : lineName (l.dom TangleStrand.reverse PEmpty.elim) (l :: ls) w.length =
          rowName (l.cod TangleStrand.reverse PEmpty.elim) := by
        rw [lineName, List.length_cons, List.length_map, Nat.add_sub_cancel_left]
        rfl
      have h5 : (fun c => ψ (Fin.castAdd (wordCrossings w) c)) = φ' := funext e₁
      show IsConstant _ _ _ (fun c => ψ (Fin.castAdd (wordCrossings w) c))
      rw [h5]
      exact h3 ▸ h4 ▸ hφ'
    · have h5 : (fun c => ψ (Fin.natAdd p.crossings c)) = φ := funext e₂
      show IsWordLabelling _ _ _ _ (fun c => ψ (Fin.natAdd p.crossings c))
      rw [h5]
      exact hφ.congr fun j hj => lineName_cons _ l ls (hj.trans_eq (List.length_map _))
    · refine Fin.addCases (fun q => ?_) (fun q => ?_) c
      · exact (congrFun (e₁ q) _).trans ((hs' q d).trans (congrFun (e₁ q) d).symm)
      · exact (congrFun (e₂ q) _).trans ((hs q d).trans (congrFun (e₂ q) d).symm)
    · refine (Fin.sum_univ_add (a := p.crossings) (b := wordCrossings w) _).trans ?_
      refine Eq.trans ?_
        ((congrArg₂ (· + ·) (hS' P) (hS P)).trans (crossingSum_append P [l] ls).symm)
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun q _ => ?_)
        (Finset.sum_congr rfl fun q _ => ?_)
      · have e := e₁ q
        exact (if_congr (by rw [← e]) (h1 q) rfl)
      · have e := e₂ q
        exact (if_congr (by rw [← e]) (h2 q) rfl)

/-! ### Labels along the strands -/

section Labels

variable {S : Type*} {F : ℕ → ℕ → S}

/-- The labels on the two sides of a layer. -/
theorem exists_isConstant_layer : ∀ {ls : List (TangleLayer r)} {n : ℕ}
    {u v : List (TangleStrand r)} (_ : u.length = n)
    (_ : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim u ls v)
    {hf : Fits n (ls.map PlanarPiece.ofLayer)}
    {φ : Fin (wordCrossings (ls.map PlanarPiece.ofLayer)) → Fin 4 → S},
    IsWordLabelling F n (ls.map PlanarPiece.ofLayer) hf φ → (∀ c d, φ c (d + 2) = φ c d) →
    ∀ {j : ℕ} {l : TangleLayer r}, ls[j]? = some l →
      ∃ (h : (PlanarPiece.ofLayer l).place + (PlanarPiece.ofLayer l).ins ≤
          (l.dom TangleStrand.reverse PEmpty.elim).length)
        (φ' : Fin (PlanarPiece.ofLayer l).crossings → Fin 4 → S),
        IsConstant (pieceArcs (PlanarPiece.ofLayer l) h) (F (ls.length - j))
          (F (ls.length - (j + 1))) φ' ∧ ∀ c d, φ' c (d + 2) = φ' c d
  | [], _, _, _, _, _, _, _, _, _, j, l, hl => by simp at hl
  | l :: ls, n, _, v, hn, ⟨hu, h⟩, hf, φ, hφ, hs, j, l', hl => by
    subst hu
    subst hn
    cases j with
    | zero =>
      obtain rfl : l = l' := by simpa using hl
      have h1 := hφ.1
      rw [List.length_map] at h1
      exact ⟨hf.1, _, h1, fun c d => hs _ d⟩
    | succ j =>
      obtain ⟨h', φ', h1, h2⟩ := exists_isConstant_layer (length_cod l) h hφ.2 (fun c d => hs _ d)
        (j := j) (l := l') (by simpa using hl)
      refine ⟨h', φ', ?_, h2⟩
      rwa [List.length_cons, Nat.add_sub_add_right, Nat.add_sub_add_right]

/-- The labels at the two ends of a segment are the same. -/
theorem label_eq_of_mem_layerSegments (l : TangleLayer r) {n : ℕ}
    (hn : (l.dom TangleStrand.reverse PEmpty.elim).length = n)
    (h : (PlanarPiece.ofLayer l).place + (PlanarPiece.ofLayer l).ins ≤ n) (G : ℕ × ℕ → S) (j : ℕ)
    {φ : Fin (PlanarPiece.ofLayer l).crossings → Fin 4 → S}
    (hφ : IsConstant (pieceArcs (PlanarPiece.ofLayer l) h) (fun a => G (j, a))
      (fun a => G (j + 1, a)) φ) (hs : ∀ c d, φ c (d + 2) = φ c d) {σ : Segment r}
    (hσ : σ ∈ layerSegments l j) : G σ.tail = G σ.head := by
  have key : ∀ (x : TangleStrand r) (X Y : ℕ × ℕ), G X = G Y →
      G (Segment.ofUpward x X Y).tail = G (Segment.ofUpward x X Y).head := by
    rintro ⟨c, _ | _⟩ X Y hXY
    · exact hXY.symm
    · exact hXY
  obtain ⟨u, p, v⟩ := l
  rcases p with e | x | x | ⟨x, y, o⟩
  · exact e.elim
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := by
      refine ⟨n - 2, ?_⟩
      have h' : u.length + 2 ≤ n := h
      omega
    have hu : u.length ≤ m := by
      have h' : u.length + 2 ≤ m + 2 := h
      omega
    have hφ' : IsConstant (flatArcs (TemperleyLiebB.Diagram.capAt u.length hu))
      (fun a => G (j, a)) (fun a => G (j + 1, a)) φ := hφ
    have H := (constant_capAt_iff _ _ _).1 ((isConstant_flatArcs_iff _ _ _ _).1 hφ')
    simp only [layerSegments, List.mem_append, List.mem_mapIdx, List.mem_singleton] at hσ
    rcases hσ with (⟨i, hi, rfl⟩ | rfl) | ⟨i, hi, rfl⟩
    · exact key _ _ _ (H.1 i hi)
    · exact key _ _ _ H.2.2.symm
    · exact key _ _ _ (H.2.1 i (by simp [Layer.dom, Piece.dom] at hn; omega))
  · have H := (constant_capAt_iff _ _ _).1 ((constant_flip_iff _ _ _).1
      ((isConstant_flatArcs_iff _ _ _ _).1 hφ))
    simp only [layerSegments, List.mem_append, List.mem_mapIdx, List.mem_singleton] at hσ
    rcases hσ with (⟨i, hi, rfl⟩ | rfl) | ⟨i, hi, rfl⟩
    · exact key _ _ _ (H.1 i hi).symm
    · exact key _ _ _ H.2.2.symm
    · refine key _ _ _ (H.2.1 i ?_).symm
      simp [Layer.dom, Piece.dom] at hn
      show i < n - u.length
      omega
  · have H := (isConstant_crossingArcs_iff _ _ _ _).1 hφ
    simp only [layerSegments, List.mem_append, List.mem_mapIdx, List.mem_cons,
      List.not_mem_nil, or_false] at hσ
    have h0 : G (j, u.length) = G (j + 1, u.length + 1) :=
      (H.2.2 0).symm.trans ((hs (0 : Fin 1) 0).symm.trans (H.2.2 2))
    have h1 : G (j, u.length + 1) = G (j + 1, u.length) :=
      (H.2.2 1).symm.trans ((hs (0 : Fin 1) 1).symm.trans (H.2.2 3))
    rcases hσ with (⟨i, hi, rfl⟩ | rfl | rfl) | ⟨i, hi, rfl⟩
    · exact key _ _ _ (H.1 i hi)
    · exact key _ _ _ h0
    · exact key _ _ _ h1
    · refine key _ _ _ (H.2.1 i ?_)
      simp [Layer.dom, Piece.dom] at hn
      show i < n - u.length - 2
      omega

/-- The label at each dart of a crossing is the label at a point beside it. -/
theorem exists_line_eq : ∀ {n : ℕ} {w : List PlanarPiece} (h : Fits n w)
    (c : Fin (wordCrossings w)) (d : Fin 4), ∃ j ≤ w.length, ∃ a < lineWidth n w j,
      ∀ (S : Type) (F : ℕ → ℕ → S) (φ : Fin (wordCrossings w) → Fin 4 → S),
        IsWordLabelling F n w h φ → φ c d = F j a
  | _, [], _, c, _ => c.elim0
  | n, p :: w, h, c, d => by
    refine Fin.addCases (fun q => ?_) (fun q => ?_) c
    · match p, h, q with
      | .cup _, _, q => exact q.elim0
      | .cap _, _, q => exact q.elim0
      | .cross i o, h, q =>
        have hi : i + 2 ≤ n := h.1
        have e₀ : lineWidth n (.cross i o :: w) (w.length + 1) = n := if_pos rfl
        have e₁ : lineWidth n (.cross i o :: w) w.length = n := by
          rw [lineWidth, if_neg (by omega), lineWidth_length]
          rfl
        have key : ∀ (S : Type) (F : ℕ → ℕ → S) φ, IsWordLabelling F n (.cross i o :: w) h φ →
            φ (Fin.castAdd (wordCrossings w) q) d = ![F (w.length + 1) i, F (w.length + 1) (i + 1),
              F w.length (i + 1), F w.length i] d := fun S F φ hF => by
          obtain rfl : q = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) q 0
          exact ((isConstant_crossingArcs_iff _ _ _ _).1 hF.1).2.2 d
        fin_cases d
        · exact ⟨w.length + 1, le_rfl, i, by omega, fun S F φ hF => key S F φ hF⟩
        · exact ⟨w.length + 1, le_rfl, i + 1, by omega, fun S F φ hF => key S F φ hF⟩
        · exact ⟨w.length, Nat.le_succ _, i + 1, by omega, fun S F φ hF => key S F φ hF⟩
        · exact ⟨w.length, Nat.le_succ _, i, by omega, fun S F φ hF => key S F φ hF⟩
    · obtain ⟨j, hj, a, ha, H⟩ := exists_line_eq h.2 q d
      refine ⟨j, hj.trans (Nat.le_succ _), a, ?_, fun S F φ hF => H S F _ hF.2⟩
      rwa [lineWidth, if_neg (by omega)]

end Labels

/-- The number of points on a line. -/
theorem lineWidth_eq : ∀ {ls : List (TangleLayer r)} {n : ℕ} {u v : List (TangleStrand r)}
    (_ : u.length = n) (_ : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim u ls v) {j : ℕ},
    j ≤ ls.length → lineWidth n (ls.map PlanarPiece.ofLayer) j =
      (regionWord u ls (ls.length - j)).length
  | [], _, _, _, hn, _, j, hj => by
    rw [Nat.le_zero.1 hj]
    exact hn.symm
  | l :: ls, n, _, v, hn, ⟨hu, h⟩, j, hj => by
    subst hu
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hj) with hj | rfl
    · have hj : j ≤ ls.length := Nat.lt_succ_iff.1 hj
      rw [List.map_cons, lineWidth, if_neg (by rw [List.length_map]; omega),
        lineWidth_eq ((length_cod l).trans (congrArg _ hn)) h hj]
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hj
      have h1 : ls.length - j = k := by omega
      have h2 : (l :: ls).length - j = k + 1 := by rw [List.length_cons]; omega
      rw [h1, h2]
      cases k <;> rfl
    · rw [Nat.sub_self, List.map_cons, lineWidth, if_pos (by simp)]
      exact hn.symm

/-- The points of a closed diagram lie on its named components. -/
theorem exists_segment_of_lineWidth (T : FramedTangle r [] []) {j a : ℕ} (hj : j ≤ T.layers.length)
    (ha : a < lineWidth 0 (T.layers.map PlanarPiece.ofLayer) j) :
    ∃ s σ, segmentAt T.layers s = some σ ∧
      (σ.tail = (T.layers.length - j, a) ∨ σ.head = (T.layers.length - j, a)) := by
  have hT : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim [] T.layers [] := T.isPath
  rw [lineWidth_eq (n := 0) rfl hT hj] at ha
  obtain ⟨k, hk⟩ : ∃ k, k = T.layers.length - j := ⟨_, rfl⟩
  rw [← hk] at ha ⊢
  rcases Nat.lt_or_ge k T.layers.length with h | h
  · have hl := List.getElem?_eq_getElem h
    rw [(regionWord_eq hT).1 _ _ hl] at ha
    obtain ⟨t, σ, h1, h2⟩ := (exists_segment_of_mem hl).1 ha
    exact ⟨_, σ, h1, h2⟩
  · obtain rfl : k = T.layers.length := by omega
    rw [(regionWord_eq hT).2] at ha
    exact absurd ha (Nat.not_lt_zero a)

/-- The name at an end of a segment. -/
theorem lineName_of_end (T : FramedTangle r [] []) {s : ℕ × ℕ} {σ : Segment r}
    (hσ : segmentAt T.layers s = some σ) {X : ℕ × ℕ} (hX : σ.tail = X ∨ σ.head = X) :
    X.1 ≤ T.layers.length ∧ lineName [] T.layers (T.layers.length - X.1) X.2 = σ.strand.1 ∧
      X.2 < lineWidth 0 (T.layers.map PlanarPiece.ofLayer) (T.layers.length - X.1) := by
  have h1 : X.1 ≤ T.layers.length := by
    obtain ⟨-, ht, hh, hs⟩ := segmentAt_ends hσ
    rcases hX with rfl | rfl <;> omega
  have hT : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim [] T.layers [] := T.isPath
  have h2 := regionWord_of_end hT hσ hX
  have h3 : T.layers.length - (T.layers.length - X.1) = X.1 := by omega
  refine ⟨h1, ?_, ?_⟩
  · rw [lineName, rowName, h3, h2]
    rfl
  · rw [lineWidth_eq (n := 0) rfl hT (Nat.sub_le _ _), h3]
    exact (List.getElem?_eq_some_iff.1 h2).1

/-- Labels along the strands of a framed link diagram are labels of its components. -/
theorem exists_eq_name {S : Type*} (T : FramedTangle r [] [])
    {hf : Fits 0 (T.layers.map PlanarPiece.ofLayer)} {F : ℕ → ℕ → S}
    {φ : Fin (wordCrossings (T.layers.map PlanarPiece.ofLayer)) → Fin 4 → S}
    (hF : IsWordLabelling F 0 _ hf φ) (hs : ∀ c d, φ c (d + 2) = φ c d) :
    ∃ g : Fin r → S, ∀ j ≤ T.layers.length,
      ∀ a < lineWidth 0 (T.layers.map PlanarPiece.ofLayer) j,
        ∃ i, lineName [] T.layers j a = some i ∧ F j a = g i := by
  have hT : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim [] T.layers [] := T.isPath
  let G : ℕ × ℕ → S := fun X => F (T.layers.length - X.1) X.2
  have hseg : ∀ s σ, segmentAt T.layers s = some σ → G σ.tail = G σ.head := fun s σ hσ => by
    obtain ⟨l, hl, hm⟩ := segmentAt_eq_some.1 hσ
    obtain ⟨h', φ', h1, h2⟩ := exists_isConstant_layer rfl hT hF hs hl
    exact label_eq_of_mem_layerSegments l rfl h' G s.1 h1 h2 (List.mem_of_getElem? hm)
  have hcirc : ∀ i, ∃ g, ∀ s σ, segmentAt T.layers s = some σ → σ.strand.1 = some i →
      G σ.tail = g := by
    intro i
    obtain ⟨path, ⟨hne, -, hsome, hchain⟩, hall⟩ := T.exists_circuit i
    let K : ℕ × ℕ → Option S := fun s => (segmentAt T.layers s).map fun σ => G σ.tail
    have hK : path.IsChain fun s t => K s = K t :=
      (List.isChain_append.1 hchain).1.imp fun s t => by
        rintro ⟨σ, τ, hσ, hτ, h⟩
        show (segmentAt T.layers s).map _ = (segmentAt T.layers t).map _
        rw [hσ, hτ, Option.map_some, Option.map_some, hseg s σ hσ, h]
    have : IsTrans (ℕ × ℕ) fun s t => K s = K t := ⟨fun _ _ _ => Eq.trans⟩
    have hp := List.isChain_iff_pairwise.1 hK
    obtain ⟨s₀, hs₀⟩ := List.exists_mem_of_ne_nil path hne
    obtain ⟨σ₀, hσ₀, -⟩ := hsome s₀ hs₀
    refine ⟨G σ₀.tail, fun s σ hσ hi => ?_⟩
    have : Std.Symm fun s t => K s = K t := ⟨fun _ _ => Eq.symm⟩
    have := List.Pairwise.forall_of_forall (R := fun s t => K s = K t) (fun _ _ => rfl) hp
      (hall s σ hσ hi) hs₀
    simpa [K, hσ, hσ₀] using this
  choose g hg using hcirc
  refine ⟨g, fun j hj a ha => ?_⟩
  obtain ⟨s, σ, hσ, hX⟩ := exists_segment_of_lineWidth T hj ha
  obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 (strand_ne_none T hσ)
  have hjj : T.layers.length - (T.layers.length - j) = j := by omega
  have h1 := (lineName_of_end T hσ hX).2.1
  have h2 : G (T.layers.length - j, a) = g i := by
    rcases hX with h | h
    · rw [← h]
      exact hg i s σ hσ hi
    · rw [← h, ← hseg s σ hσ]
      exact hg i s σ hσ hi
  simp only [G] at h1 h2
  rw [hjj] at h1 h2
  exact ⟨i, h1.trans hi, h2⟩

/-- A diagram has at least as many components as its strands have names. -/
theorem card_le_numComponentsB {ls : List (TangleLayer r)}
    (hp : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim [] ls [])
    (hf : Fits 0 (ls.map PlanarPiece.ofLayer)) (hw : wordAfter 0 (ls.map PlanarPiece.ofLayer) = 0)
    {N : Finset (Option (Fin r))}
    (hN : ∀ i ∈ N, ∃ k ≤ ls.length, ∃ x ∈ regionWord [] ls k, x.1 = i) :
    N.card ≤ (wordCode _ hf hw).numComponentsB := by
  classical
  obtain ⟨-, φ, -, hφ, hs, -⟩ := exists_direction_names ls (n := 0) rfl hp hf
  set P := wordCode _ hf hw with hP
  obtain ⟨hc, T, hT, hcov⟩ := hφ.isConstant
  have hcomp : ∀ d d' : P.Dart, P.componentOf d = P.componentOf d' → φ d.1 d.2 = φ d'.1 d'.2 := by
    intro d d' h
    have h' : Relation.EqvGen (fun d d' => d' = P.edge d ∨ d' = P.opp d) d d' :=
      Quotient.exact (Sum.inl_injective h)
    clear h
    induction h' with
    | rel d d' hd =>
      rcases hd with rfl | rfl
      · exact ((isConstant_planarArcs_iff hf hw).1 hc d.1 d.2).symm
      · exact (hs d.1 d.2).symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  let q : Quotient P.componentSetoid → Option (Fin r) := fun x => φ x.out.1 x.out.2
  have hsub : N ⊆ T ∪ Finset.univ.image q := by
    intro i hi
    obtain ⟨k, hk, x, hx, rfl⟩ := hN i hi
    obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.1 hx
    have hk' : ls.length - (ls.length - k) = k := by omega
    have h1 : lineName [] ls (ls.length - k) a = (regionWord [] ls k)[a].1 := by
      rw [lineName, rowName, hk', List.getElem?_eq_getElem ha]
      rfl
    rw [← h1]
    rcases hcov (ls.length - k) ((Nat.sub_le _ _).trans_eq (List.length_map _).symm) a (by
      rw [lineWidth_eq (n := 0) rfl hp (Nat.sub_le _ _), hk']
      exact ha) with h | ⟨z, hz⟩
    · exact Finset.mem_union_left _ h
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ?_)
      rcases z with y | ⟨c, d⟩
      · have := y.isLt
        omega
      · refine ⟨Quotient.mk _ (c, d), Finset.mem_univ _, ?_⟩
        exact (hcomp _ (c, d) (congrArg Sum.inl (Quotient.out_eq _))).trans hz
  have h1 := ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
    (Nat.add_le_add hT Finset.card_image_le)
  have h2 : P.loops = (planarArcs 0 (ls.map PlanarPiece.ofLayer) hf).loops := loops_castArcs _ _
  have h3 : Fintype.card P.Component = Fintype.card (Quotient P.componentSetoid) + P.loops :=
    Fintype.card_sum.trans (congrArg _ (Fintype.card_fin _))
  rw [← P.card_component, h3, h2, Nat.add_comm]
  exact h1

/-- The strands of a component lie on the lines of the diagram. -/
theorem exists_mem_regionWord (T : FramedTangle r [] []) (i : Fin r) :
    ∃ k ≤ T.layers.length, ∃ x ∈ regionWord [] T.layers k, x.1 = some i := by
  obtain ⟨path, ⟨hne, -, hsome, -⟩, -⟩ := T.exists_circuit i
  obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil path hne
  obtain ⟨σ, hσ, hi⟩ := hsome s hs
  exact ⟨σ.tail.1, (lineName_of_end T hσ (Or.inl rfl)).1, _,
    List.mem_of_getElem? (regionWord_of_end T.isPath hσ (Or.inl rfl)), hi⟩

/-- **The numbering of the code of a diagram**: the names and the directions of the strands number
and orient the components of the code, with the same linking numbers and framings. -/
theorem exists_numbering (T : FramedTangle r [] []) (hf : Fits 0 (T.layers.map PlanarPiece.ofLayer))
    (hw : wordAfter 0 (T.layers.map PlanarPiece.ofLayer) = 0) :
    ∃ (o : (wordCode _ hf hw).Orientation) (e : (wordCode _ hf hw).Component ≃ Fin r),
      IsWordLabelling (lineName [] T.layers) 0 _ hf
        (fun c d => some (e ((wordCode _ hf hw).componentOf (c, d)))) ∧
      ∀ i j, (wordCode _ hf hw).linking o (e.symm i) (e.symm j) = T.linkingNumber i j := by
  have hT : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim [] T.layers [] := T.isPath
  obtain ⟨f, φ, hd, hN, hs, hS⟩ := exists_direction_names T.layers (n := 0) rfl hT hf
  obtain ⟨o, ho⟩ := exists_orientation_codeOfArcs ((zero_add _).trans hw)
    (isDrawable_castArcs _ (isDrawable_planarArcs 0 _ hf)) (wordOver _) hd
  set P := wordCode _ hf hw with hP
  have hlen : (T.layers.map PlanarPiece.ofLayer).length = T.layers.length := List.length_map _
  -- there are not more names than components
  have hcard : Fintype.card (Fin r) ≤ Fintype.card P.Component := by
    have h := card_le_numComponentsB hT hf hw (N := Finset.univ.map .some) fun i hi => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hi
      exact exists_mem_regionWord T i
    rwa [Finset.card_map, Finset.card_univ, ← PD.card_component] at h
  have he : ∃ e : P.Component ≃ Fin r, ∀ (c : P.Crossing) (d : Fin 4),
      φ c d = some (e (P.componentOf (c, d))) := by
    rcases isEmpty_or_nonempty P.Component with hE | hE
    · have : IsEmpty (Fin r) := Fintype.card_eq_zero_iff.1
        (Nat.le_zero.1 (hcard.trans_eq (Fintype.card_eq_zero_iff.2 hE)))
      exact ⟨Equiv.equivOfIsEmpty _ _, fun c _ => (hE.false (P.componentOf (c, 0))).elim⟩
    -- the labels of the points by their components
    let κ : P.Crossing → Fin 4 → P.Component := fun c d => P.componentOf (c, d)
    have hκ : IsConstant (planarArcs 0 (T.layers.map PlanarPiece.ofLayer) hf)
        (fun _ => Classical.arbitrary _) (fun _ => Classical.arbitrary _) κ :=
      (isConstant_planarArcs_iff hf hw).2 fun c d => P.componentOf_edge (c, d)
    obtain ⟨F, -, -, hF, hloops⟩ := exists_isWordLabelling 0 _ hf _ _ κ hκ
      (Finset.univ.image P.loopComponent) (Finset.card_image_le.trans_eq
        ((Finset.card_univ.trans (Fintype.card_fin _)).trans (loops_castArcs _ _)))
    obtain ⟨g, hpt⟩ := exists_eq_name T hF fun c d => P.componentOf_opp (c, d)
    have hsurj : Function.Surjective g := by
      rintro (q | k)
      · obtain ⟨⟨c, d⟩, rfl⟩ := Quotient.exists_rep q
        obtain ⟨j, hj, a, ha, H⟩ := exists_line_eq hf c d
        obtain ⟨i, -, h⟩ := hpt j (hj.trans_eq hlen) a ha
        exact ⟨i, (h.symm.trans (H _ F κ hF).symm)⟩
      · obtain ⟨j, hj, a, ha, h'⟩ := hloops (P.loopComponent k)
          (Finset.mem_image_of_mem _ (Finset.mem_univ k))
        obtain ⟨i, -, h⟩ := hpt j (hj.trans_eq hlen) a ha
        exact ⟨i, h.symm.trans h'⟩
    have hb := (Fintype.bijective_iff_surjective_and_card g).2
      ⟨hsurj, le_antisymm hcard (Fintype.card_le_of_surjective g hsurj)⟩
    refine ⟨(Equiv.ofBijective g hb).symm, fun c d => ?_⟩
    obtain ⟨j, hj, a, ha, H⟩ := exists_line_eq hf c d
    obtain ⟨i, h1, h2⟩ := hpt j (hj.trans_eq hlen) a ha
    rw [H _ _ φ hN, h1]
    refine congrArg some ((Equiv.symm_apply_eq _).2 ?_).symm
    exact (H _ F κ hF).trans h2
  obtain ⟨e, he⟩ := he
  refine ⟨o, e, ?_, fun i j => ?_⟩
  · have h : (fun c d => some (e (P.componentOf (c, d)))) = φ :=
      funext fun c => funext fun d => (he c d).symm
    exact h ▸ hN
  · have hsign : ∀ i j, P.linking o (e.symm i) (e.symm j) + P.linking o (e.symm j) (e.symm i) =
        crossingSum (fun a b => a = some i ∧ b = some j) T.layers +
          crossingSum (fun a b => a = some j ∧ b = some i) T.layers := fun i j => by
      rw [← hS, ← hS]
      unfold PD.linking
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      have h0 : ∀ d k, P.componentOf (c, d) = e.symm k ↔ φ c d = some k := fun d k => by
        rw [he c d, Option.some_inj, Equiv.eq_symm_apply]
      have h1 : P.sign o c = arcSign f (wordOver _) c := ho c
      rw [← h1, PD.overComponent, PD.underComponent]
      cases P.oddOver c
      · exact congrArg₂ (· + ·) (if_congr (and_congr (h0 0 i) (h0 1 j)) rfl rfl)
          (if_congr (and_congr (h0 0 j) (h0 1 i)) rfl rfl)
      · exact (add_comm _ _).trans (congrArg₂ (· + ·)
          (if_congr ((and_congr (h0 1 j) (h0 0 i)).trans and_comm) rfl rfl)
          (if_congr ((and_congr (h0 1 i) (h0 0 j)).trans and_comm) rfl rfl))
    refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
    rw [two_mul_linkingNumber_eq, ← hsign, two_mul]
    refine congrArg (_ + ·) ?_
    unfold PD.linking PD.overComponent PD.underComponent
    exact P.isPlanar.sum_sign_comm o (fun d => P.componentOf d = e.symm i)
      (fun d => P.componentOf d = e.symm j) (fun d => by rw [P.componentOf_edge])
      (fun d => by rw [P.componentOf_opp]) (fun d => by rw [P.componentOf_edge])
      (fun d => by rw [P.componentOf_opp])

end RefinedNotions
