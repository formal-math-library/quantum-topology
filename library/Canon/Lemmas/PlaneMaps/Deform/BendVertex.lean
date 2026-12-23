/-
A strand is carried round its vertex.
-/
import Canon.Lemmas.PlaneMaps.Deform.Corner
import Canon.Lemmas.PlaneMaps.Deform.TurnStar

/-!
# A strand is carried round its vertex

The first strand at a vertex, carried round the vertex to the last place, is deformed to a straight
strand.

## Main results

* `GraphMarks.locallyDeforms_bendVertex`: a vertex with its first strand carried round is deformed
  to the turned vertex.
-/

open CategoryTheory MonoidalCategory StringDiagram Filter Set Topology

universe t v u

namespace CategoryTheory.PivotalCategoryB.GraphMarks

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {L : Type t}
  {obj : L → C}

/-- The marks of strands with a point on each. -/
theorem rowMarks_line_union (a : List (L × Bool)) {A B D : ℕ → ℂ} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (h : ∀ i < a.length, B i = AffineMap.lineMap (A i) (D i) s) :
    rowMarks (obj := obj) a (fun i => line (A i) (B i)) 0 1 ∪
      rowMarks a (fun i => line (B i) (D i)) 0 1 = rowMarks a (fun i => line (A i) (D i)) 0 1 := by
  ext m
  simp only [rowMarks, mem_union, mem_ofPred_eq, ← exists_or, ← and_or_left]
  exact exists_congr fun i => exists_congr fun e => and_congr_right fun he =>
    Set.ext_iff.1 (segMarks_union e hs (h i (List.getElem?_eq_some_iff.1 he).1)) m

variable (K : Empty → SignedCoupon obj) [PivotalCategoryB C]

/-- The marks of a vertex at `1 + 3/2 i` whose first strand begins with the segment to `D`, and
whose other strands are straight. -/
noncomputable def bentMarks (x : L) (b : Bool) (l : List (L × Bool))
    (φ : 𝟙_ C ⟶ rowObj (endRow obj ((x, b) :: l))) (D : ℂ) : Set (Mark obj) :=
  segMarks (x, b) ⟨1, 3 / 2⟩ D ∪ starMarks K ((⟨1, 3 / 2⟩ : ℂ) : OnePoint ℂ) ⟨(x, b) :: l, φ⟩
    (fun j => line ⟨1, 3 / 2⟩ (if j = 0 then D else ⟨j + 1, 2⟩)) 0 ∪
      rowMarks l (fun i => line ⟨1, 3 / 2⟩ ⟨i + 2, 2⟩) 0 1 ∪
        rowMarks (l ++ [(x, b)]) (fun i => line ⟨i + 2, 2⟩ ⟨i, 3⟩) 0 1

/-- The marks of a vertex with its first strand carried round. -/
theorem roomMarks_bendVertex (x : L) (b : Bool) (l : List (L × Bool))
    (φ : 𝟙_ C ⟶ rowObj (endRow obj ((x, b) :: l))) :
    roomMarks K (bendVertex K x b l φ) 0 0 = bentMarks K x b l φ ⟨1, 2⟩ ∪
      segMarks (x, b) ⟨1, 2⟩ ⟨0, 5 / 2⟩ ∪ segMarks (x, b) ⟨0, 5 / 2⟩ ⟨0, 1 / 2⟩ ∪
        segMarks (x, b) ⟨0, 1 / 2⟩ ⟨2, 3 / 2⟩ ∪ segMarks (x, b) ⟨2, 3 / 2⟩ ⟨l.length + 2, 2⟩ := by
  have h₁ : marks K (bendVertex K x b l φ) =
      ∅ ∪ shift ⟨0, (0 : ℕ)⟩ (layerMarks K (⟨([], .inr (.inl (x, !b, false)), []), rfl, by
          cases b <;> rfl⟩ : @Quiver.Hom (Rows (pieceDom K) (pieceCod K)) _ [] [(x, !b), (x, b)])) ∪
      shift ⟨0, (1 : ℕ)⟩ (layerMarks K (leftStrandsHom [(x, !b)] (rightStrandsHom [(x, b)]
        (⟨([], .inl ⟨(x, b) :: l, φ⟩, []), rfl, List.append_nil _⟩ :
          @Quiver.Hom (Rows (pieceDom K) (pieceCod K)) _ [] ((x, b) :: l))))) ∪
      shift ⟨0, (2 : ℕ)⟩ (layerMarks K (rightStrandsHom (l ++ [(x, b)])
        (⟨([], .inr (.inl (x, !b, true)), []), by cases b <;> rfl, rfl⟩ :
          @Quiver.Hom (Rows (pieceDom K) (pieceCod K)) _ [(x, !b), (x, b)] []))) := rfl
  have e₁ : rowMarks (obj := obj) (l ++ [(x, b)]) (fun i =>
      line ⟨(midPlace (0 + 1) (l.length + 1) (i + 1 + 1) : ℕ), (1 : ℕ) + 1 / 2⟩
        ⟨(i + 1 + 1 : ℕ), (1 : ℕ) + 1⟩) 0 1 =
      rowMarks l (fun i => line ⟨1, 3 / 2⟩ ⟨i + 2, 2⟩) 0 1 ∪
        pathMarks (x, b) (line ⟨2, 3 / 2⟩ ⟨l.length + 2, 2⟩) 0 1 := by
    rw [rowMarks_append, rowMarks_singleton]
    refine congrArg₂ (· ∪ ·) (rowMarks_congr fun i hi s _ => congrArg₂ (line · · s) ?_ ?_)
      (congrArg₂ (fun A B => pathMarks (x, b) (line A B) 0 1) ?_ ?_)
    · have : i + 1 + 1 < l.length + 2 := by omega
      refine Complex.ext ?_ ?_ <;> norm_num [midPlace]
      omega
    · refine Complex.ext ?_ ?_ <;> norm_num
      ring
    · have : midPlace (0 + 1) (l.length + 1) (l.length + 0 + 1 + 1) = 2 := by
        unfold midPlace
        split_ifs <;> omega
      refine Complex.ext ?_ ?_ <;> norm_num [this]
    · refine Complex.ext ?_ ?_ <;> norm_num
      ring
  have e₂ : rowMarks (obj := obj) (l ++ [(x, b)]) (fun i => line ⟨(i + 1 + 1 : ℕ), (2 : ℕ)⟩
        ⟨(midPlace 0 (0 + 1 + 1) (i + 1 + 1) : ℕ), (2 : ℕ) + 1 / 2⟩) 0 1 ∪
      rowMarks (l ++ [(x, b)]) (fun i => line ⟨(midPlace 0 0 i : ℕ), (2 : ℕ) + 1 / 2⟩
        ⟨i, (2 : ℕ) + 1⟩) 0 1 = rowMarks (l ++ [(x, b)]) (fun i => line ⟨i + 2, 2⟩ ⟨i, 3⟩) 0 1 := by
    have h₁ : ∀ i, midPlace 0 (0 + 1 + 1) (i + 1 + 1) = i + 1 := fun i => by
      unfold midPlace
      split_ifs <;> omega
    refine Eq.trans ?_ (rowMarks_line_union (l ++ [(x, b)]) (B := fun i => ⟨i + 1, 5 / 2⟩)
      (by norm_num : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1) fun i _ => Complex.ext ?_ ?_)
    · simp only [h₁]
      norm_num [midPlace, add_assoc]
    · simp [AffineMap.lineMap_apply]
      ring
    · norm_num [AffineMap.lineMap_apply]
  have e₃ : shift ⟨0, (1 : ℕ)⟩ (pieceMarks K (0 + 1) (.inl ⟨(x, b) :: l, φ⟩)) =
      starMarks K ((⟨1, 3 / 2⟩ : ℂ) : OnePoint ℂ) ⟨(x, b) :: l, φ⟩
        (fun j => line ⟨1, 3 / 2⟩ (if j = 0 then ⟨1, 2⟩ else ⟨j + 1, 2⟩)) 0 := by
    have h₁ : (⟨(0 + 1 : ℕ), (1 : ℕ) + 1 / 2⟩ : ℂ) = ⟨1, 3 / 2⟩ := by norm_num
    rw [shift_vertexMarks, h₁]
    refine congrArg (starMarks K _ _ · 0) (funext fun j => congrArg (line _) ?_)
    rcases j with _ | j <;> norm_num [add_comm]
  have u₁ : segMarks (obj := obj) (x, b) ⟨0, 5 / 2⟩ ⟨0, 1 / 2⟩ =
      segMarks (x, !b) ⟨0, 1 / 2⟩ ⟨0, 1⟩ ∪ segMarks (x, !b) ⟨0, 1⟩ ⟨0, 3 / 2⟩ ∪
        segMarks (x, !b) ⟨0, 3 / 2⟩ ⟨0, 2⟩ ∪ segMarks (x, !b) ⟨0, 2⟩ ⟨0, 5 / 2⟩ := by
    rw [segMarks_union (x, !b) (A := ⟨0, 1 / 2⟩) (B := ⟨0, 1⟩) (D := ⟨0, 3 / 2⟩) (s := 1 / 2)
      (by norm_num) (Complex.ext (by norm_num [AffineMap.lineMap_apply])
        (by norm_num [AffineMap.lineMap_apply])),
      segMarks_union (x, !b) (A := ⟨0, 1 / 2⟩) (B := ⟨0, 3 / 2⟩) (D := ⟨0, 2⟩) (s := 2 / 3)
      (by norm_num) (Complex.ext (by norm_num [AffineMap.lineMap_apply])
        (by norm_num [AffineMap.lineMap_apply])),
      segMarks_union (x, !b) (A := ⟨0, 1 / 2⟩) (B := ⟨0, 2⟩) (D := ⟨0, 5 / 2⟩) (s := 3 / 4)
      (by norm_num) (Complex.ext (by norm_num [AffineMap.lineMap_apply])
        (by norm_num [AffineMap.lineMap_apply])), segMarks_not (by norm_num)]
  have u₂ := segMarks_union (obj := obj) (x, b) (A := ⟨0, 1 / 2⟩) (B := ⟨1, 1⟩) (D := ⟨2, 3 / 2⟩)
    (s := 1 / 2) (by norm_num) (Complex.ext (by norm_num [AffineMap.lineMap_apply])
      (by norm_num [AffineMap.lineMap_apply]))
  rw [roomMarks, h₁, shift_layerMarks, shift_layerMarks, shift_layerMarks, u₁, ← u₂, bentMarks,
    ← e₂, ← e₃]
  simp only [leftStrandsHom, rightStrandsHom, pieceDom, pieceCod, Sum.elim_inr, Sum.elim_inl,
    cond_true, cond_false, List.nil_append, List.cons_append, rowMarks_cons, rowMarks_nil,
    List.length_nil, List.length_cons, shift_pieceMarks_inr, add_zero, upright_self, segMarks,
    union_empty, empty_union]
  rw [e₁]
  generalize shift ⟨0, (1 : ℕ)⟩ (pieceMarks K (0 + 1) (.inl ⟨(x, b) :: l, φ⟩)) = S
  generalize rowMarks (obj := obj) (l ++ [(x, b)]) (fun i => line ⟨(i + 1 + 1 : ℕ), (2 : ℕ)⟩
    ⟨(midPlace 0 (0 + 1 + 1) (i + 1 + 1) : ℕ), (2 : ℕ) + 1 / 2⟩) 0 1 = R₁
  generalize rowMarks (obj := obj) (l ++ [(x, b)]) (fun i =>
    line ⟨(midPlace 0 0 i : ℕ), (2 : ℕ) + 1 / 2⟩ ⟨i, (2 : ℕ) + 1⟩) 0 1 = R₂
  generalize rowMarks (obj := obj) l (fun i => line ⟨1, 3 / 2⟩ ⟨i + 2, 2⟩) 0 1 = R₃
  norm_num [midPlace]
  rw [shift_zero]
  ac_rfl

/-- **A corner is cut off** the first strand at a vertex inside a convex polygon. -/
theorem exists_bentCut (x : L) (b : Bool) (l : List (L × Bool))
    (v : 𝟙_ C ⟶ rowObj (endRow obj ((x, b) :: l))) {c B : ℂ} (P : List (ℝ × ℝ))
    (h : ∀ p ∈ P, 0 ≤ Homeomorph.side c p ⟨1, 3 / 2⟩ ∧ 0 ≤ Homeomorph.side c p B ∧
      0 < Homeomorph.side c p ⟨1, 3 / 2⟩ + Homeomorph.side c p B)
    (hV : ∃ p ∈ P, Homeomorph.side c p ⟨1, 3 / 2⟩ = 0) (hB : ∃ p ∈ P, Homeomorph.side c p B = 0)
    (h₁ : ∀ i < l.length, ∃ p ∈ P, Homeomorph.side c p ⟨1, 3 / 2⟩ ≤ 0 ∧
      Homeomorph.side c p ⟨i + 2, 2⟩ ≤ 0)
    (h₂ : ∀ i ≤ l.length, ∃ p ∈ P, Homeomorph.side c p ⟨i + 2, 2⟩ ≤ 0 ∧
      Homeomorph.side c p ⟨i, 3⟩ ≤ 0) :
    ∃ φ : OnePoint ℂ ≃ₜ OnePoint ℂ, (Homeomorph.refl _).IsotopicB φ ∧
      Mark.map φ '' (bentMarks K x b l v c ∪ segMarks (x, b) c B) = bentMarks K x b l v B ∧
      (∀ (e : L × Bool) (A' B' : ℂ),
        (∃ p ∈ P, Homeomorph.side c p A' ≤ 0 ∧ Homeomorph.side c p B' ≤ 0) →
          Mark.map φ '' segMarks (obj := obj) e A' B' = segMarks e A' B') ∧
      ∀ z : ℂ, (∃ p ∈ P, Homeomorph.side c p z ≤ 0) → φ z = z := by
  obtain ⟨φ, hφ, h₃, h₄, h₅, h₆⟩ := exists_cut (obj := obj) P h hV hB
  refine ⟨φ, hφ, ?_, h₅, h₆⟩
  have e₁ : bentMarks K x b l v c ∪ segMarks (x, b) c B =
      segMarks (x, b) ⟨1, 3 / 2⟩ c ∪ segMarks (x, b) c B ∪
        starMarks K ((⟨1, 3 / 2⟩ : ℂ) : OnePoint ℂ) ⟨(x, b) :: l, v⟩
          (fun j => line ⟨1, 3 / 2⟩ (if j = 0 then c else ⟨j + 1, 2⟩)) 0 ∪
        rowMarks l (fun i => line ⟨1, 3 / 2⟩ ⟨i + 2, 2⟩) 0 1 ∪
        rowMarks (l ++ [(x, b)]) (fun i => line ⟨i + 2, 2⟩ ⟨i, 3⟩) 0 1 := by
    rw [bentMarks]
    ac_rfl
  have e₂ : Mark.map φ '' starMarks K ((⟨1, 3 / 2⟩ : ℂ) : OnePoint ℂ) ⟨(x, b) :: l, v⟩
      (fun j => line ⟨1, 3 / 2⟩ (if j = 0 then c else ⟨j + 1, 2⟩)) 0 =
        starMarks K ((⟨1, 3 / 2⟩ : ℂ) : OnePoint ℂ) ⟨(x, b) :: l, v⟩
          (fun j => line ⟨1, 3 / 2⟩ (if j = 0 then B else ⟨j + 1, 2⟩)) 0 := by
    refine image_starMarks_germs K (h₆ _ (hV.imp fun p h => ⟨h.1, h.2.le⟩)) fun j hj => ?_
    rcases j with _ | j
    · have h₇ : map (OrderIso.mulLeft₀ (1 / 2 : ℝ) (by norm_num)) (𝓝[>] 0) = 𝓝[>] 0 :=
        (map_nhdsGT _ 0).trans (by simp)
      simp only [if_true]
      conv_rhs => rw [← h₇, Filter.map_map]
      refine Filter.map_congr ?_
      filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs
      exact h₃ s ⟨hs.1.le, hs.2.le⟩
    · refine Filter.map_congr ?_
      filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs
      have h₈ : ((j + 1 : ℕ) : ℝ) + 1 = j + 2 := by
        push_cast
        ring
      rw [if_neg (Nat.succ_ne_zero j), h₈]
      exact map_line_eq_self h₆ (h₁ j (by simpa using hj)) ⟨hs.1.le, hs.2.le⟩
  rw [e₁, image_union, image_union, image_union, h₄, e₂, bentMarks]
  refine congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) rfl ?_) ?_
  · exact image_rowMarks (OrderIso.refl ℝ) fun i hi s hs => map_line_eq_self h₆ (h₁ i hi) hs
  · exact image_rowMarks (OrderIso.refl ℝ) fun i hi s hs =>
      map_line_eq_self h₆ (h₂ i (by simpa using hi)) hs

/-- The vertex with its first strand straight on the right of the others is the turned vertex. -/
theorem bentMarks_right (x : L) (b : Bool) (l : List (L × Bool))
    (v : 𝟙_ C ⟶ rowObj (endRow obj ((x, b) :: l))) :
    bentMarks K x b l v ⟨l.length + 2, 2⟩ =
      rowMarks (l ++ [(x, b)]) (fun i => line ⟨1, 3 / 2⟩ ⟨i + 2, 2⟩) 0 1 ∪
        starMarks K ((⟨1, 3 / 2⟩ : ℂ) : OnePoint ℂ)
          ⟨l ++ [(x, b)], (denote K).map (bendVertex K x b l v)⟩
          (fun j => line ⟨1, 3 / 2⟩ ⟨j + 2, 2⟩) 0 ∪
        rowMarks (l ++ [(x, b)]) (fun i => line ⟨i + 2, 2⟩ ⟨i, 3⟩) 0 1 := by
  rw [bentMarks, starMarks_turn K _ x b l v
    (γ := fun j => line ⟨1, 3 / 2⟩ (if j = 0 then ⟨l.length + 2, 2⟩ else ⟨j + 1, 2⟩)),
    rowMarks_append (y := 0) (y' := 1) l [(x, b)] (fun i => line ⟨1, 3 / 2⟩ ⟨i + 2, 2⟩),
    rowMarks_singleton, segMarks]
  · rw [add_zero]
    ac_rfl
  · intro j _
    rw [if_neg (Nat.succ_ne_zero j)]
    refine congrArg (fun B => map (line _ B) _) (Complex.ext ?_ rfl)
    push_cast
    ring
  · rfl

/-- The marks of a vertex with room below and above it. -/
theorem roomMarks_vertexLayer (a : List (L × Bool)) (v : 𝟙_ C ⟶ rowObj (endRow obj a)) :
    roomMarks K (vertexLayer K a v) 1 1 = rowMarks a (fun i => line ⟨0, 3 / 2⟩ ⟨i, 2⟩) 0 1 ∪
      starMarks K ((⟨0, 3 / 2⟩ : ℂ) : OnePoint ℂ) ⟨a, v⟩ (fun j => line ⟨0, 3 / 2⟩ ⟨j, 2⟩) 0 ∪
        upright a 2 3 := by
  have h₁ : marks K (vertexLayer K a v) = ∅ ∪ shift ⟨0, (0 : ℕ)⟩ (layerMarks K
      (⟨([], .inl ⟨a, v⟩, []), rfl, List.append_nil a⟩ :
        @Quiver.Hom (Rows (pieceDom K) (pieceCod K)) _ [] a)) := rfl
  have h₂ : ((vertexLayer K a v).length : ℝ) = 1 := Nat.cast_one
  have h₃ : shift ⟨0, 1⟩ (marks K (vertexLayer K a v)) =
      rowMarks a (fun i => line ⟨0, 3 / 2⟩ ⟨i, 2⟩) 0 1 ∪
        starMarks K ((⟨0, 3 / 2⟩ : ℂ) : OnePoint ℂ) ⟨a, v⟩ (fun j => line ⟨0, 3 / 2⟩ ⟨j, 2⟩) 0 := by
    have h₄ : (⟨0, (0 : ℕ)⟩ + ⟨0, 1⟩ : ℂ) = ⟨0, 1⟩ := Complex.ext (by simp) (by simp)
    rw [h₁, empty_union, shift_shift, h₄, shift_layerMarks, shift_vertexMarks, rowMarks_nil,
      empty_union]
    refine congrArg₂ (· ∪ ·) (rowMarks_congr fun i hi s _ => congrArg₂ (line · · s) ?_ ?_) ?_
    · have h₅ : midPlace 0 a.length i = 0 := by simp [midPlace, hi]
      exact Complex.ext ((congrArg Nat.cast h₅).trans Nat.cast_zero) (by norm_num)
    · norm_num
    · norm_num
  have h₄ : upright (obj := obj) (ends K (drawingRow K [])) 0 1 = ∅ := rowMarks_nil _ _ _
  rw [roomMarks, h₂, h₃, h₄, empty_union]
  exact congrArg (_ ∪ ·) (congrArg₂ (upright a) (by norm_num) (by norm_num))

/-- The vertex moves to its place in the turned vertex. -/
theorem exists_straightStar (a : List (L × Bool)) (v : 𝟙_ C ⟶ rowObj (endRow obj a)) :
    ∃ φ : OnePoint ℂ ≃ₜ OnePoint ℂ, (Homeomorph.refl _).IsotopicB φ ∧
      (∀ x y : ℝ, x ≤ -1 ∨ a.length + 2 ≤ x ∨ y ≤ 0 ∨ 3 ≤ y → φ (⟨x, y⟩ : ℂ) = (⟨x, y⟩ : ℂ)) ∧
      Mark.map φ '' (rowMarks a (fun i => line ⟨1, 3 / 2⟩ ⟨i + 2, 2⟩) 0 1 ∪
        starMarks K ((⟨1, 3 / 2⟩ : ℂ) : OnePoint ℂ) ⟨a, v⟩ (fun j => line ⟨1, 3 / 2⟩ ⟨j + 2, 2⟩) 0 ∪
          rowMarks a (fun i => line ⟨i + 2, 2⟩ ⟨i, 3⟩) 0 1) =
        roomMarks K (vertexLayer K a v) 1 1 := by
  obtain ⟨φ, hφ, h₁, h₂⟩ := Homeomorph.exists_slide (l := fun _ => -1)
    (a := fun y => max 0 (min (2 * y - 2) (6 - 2 * y))) (b := fun _ => a.length + 1)
    (r := fun _ => a.length + 2) (δ := fun y => -max 0 (min (2 * y - 2) (6 - 2 * y))) (C := 2)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun y => by linarith [le_max_left 0 (min (2 * y - 2) (6 - 2 * y))]) (fun y => by linarith)
    (fun y => by linarith) (fun y => by linarith [le_max_left 0 (min (2 * y - 2) (6 - 2 * y))])
    fun y => by
      rw [abs_neg, abs_of_nonneg (le_max_left _ _)]
      refine max_le zero_le_two ?_
      rcases le_total y 2 with h | h
      · exact (min_le_left _ _).trans (by linarith)
      · exact (min_le_right _ _).trans (by linarith)
  have hφ₁ : ∀ i < a.length, ∀ s ∈ Icc (0 : ℝ) 1,
      φ (line ⟨1, 3 / 2⟩ ⟨i + 2, 2⟩ s) = line ⟨0, 3 / 2⟩ ⟨i, 2⟩ s := fun i hi s hs => by
    have hi' : (i : ℝ) + 1 ≤ a.length := by exact_mod_cast hi
    have e : (AffineMap.lineMap ⟨1, 3 / 2⟩ ⟨i + 2, 2⟩ s : ℂ) = ⟨1 + s * (i + 1), (3 + s) / 2⟩ :=
      Complex.ext (by simp [AffineMap.lineMap_apply]; ring)
        (by simp [AffineMap.lineMap_apply]; ring)
    have e' : max 0 (min (2 * ((3 + s) / 2) - 2) (6 - 2 * ((3 + s) / 2))) = 1 + s := by
      rw [min_eq_left (by linarith [hs.2]), max_eq_right (by linarith [hs.1])]
      ring
    have h₃ : s * (i + 1) ≤ i + 1 := mul_le_of_le_one_left (by linarith) hs.2
    have h₄ : 0 ≤ s * i := mul_nonneg hs.1 (Nat.cast_nonneg i)
    rw [line, e, h₂ _ _ (by rw [e']; linarith) (by linarith), e']
    refine congrArg _ (Complex.ext ?_ ?_) <;> simp [AffineMap.lineMap_apply] <;> ring
  refine ⟨φ, hφ, fun x y h => h₁ x y ?_, ?_⟩
  · rcases h with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (by rw [max_eq_left ((min_le_left _ _).trans (by linarith)), neg_zero]))
    · exact .inr (.inr (by rw [max_eq_left ((min_le_right _ _).trans (by linarith)), neg_zero]))
  · rw [image_union, image_union, roomMarks_vertexLayer]
    refine congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) (image_rowMarks (OrderIso.refl ℝ) hφ₁)
      (image_starMarks K (OrderIso.refl ℝ) ?_ one_pos fun j hj s hs =>
        hφ₁ j hj s ⟨hs.1.le, hs.2.le⟩))
        ((image_rowMarks (OrderIso.addRight 2) (γ' := fun i => graph fun _ => i)
          fun i hi s hs => ?_).trans ?_)
    · have h := h₂ 1 (3 / 2) (by norm_num) (by linarith [(Nat.cast_nonneg a.length : (0 : ℝ) ≤ _)])
      norm_num at h
      exact h
    · have hi' : (i : ℝ) + 1 ≤ a.length := by exact_mod_cast hi
      have hi₀ : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have e : (AffineMap.lineMap ⟨i + 2, 2⟩ ⟨i, 3⟩ s : ℂ) = ⟨i + 2 - 2 * s, 2 + s⟩ :=
        Complex.ext (by simp [AffineMap.lineMap_apply]; ring)
          (by simp [AffineMap.lineMap_apply]; ring)
      have e' : max 0 (min (2 * (2 + s) - 2) (6 - 2 * (2 + s))) = 2 - 2 * s := by
        rw [min_eq_right (by linarith [hs.1]), max_eq_right (by linarith [hs.2])]
        ring
      rw [line, e, h₂ _ _ (by rw [e']; linarith) (by linarith [hs.1]), e']
      refine congrArg _ (Complex.ext ?_ ?_) <;> simp
      ring
    · norm_num [upright]

/-- **A strand is carried round its vertex**: a vertex with its first strand carried round is
deformed to the turned vertex. -/
theorem locallyDeforms_bendVertex (x : L) (b : Bool) (l : List (L × Bool))
    (v : 𝟙_ C ⟶ rowObj (endRow obj ((x, b) :: l))) :
    LocallyDeforms K (bendVertex K x b l v)
      (vertexLayer K (l ++ [(x, b)]) ((denote K).map (bendVertex K x b l v))) := by
  have hn : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
  obtain ⟨t, ht, ht'⟩ : ∃ t : ℝ, 0 < t ∧ t * (2 * l.length + 1) = 1 :=
    ⟨1 / (2 * l.length + 1), by positivity, one_div_mul_cancel (by positivity)⟩
  have hi : ∀ i ≤ l.length,
      (0 : ℝ) ≤ i ∧ (i : ℝ) ≤ l.length ∧ t * i ≤ t * l.length := fun i hi => by
    have : (i : ℝ) ≤ l.length := Nat.cast_le.2 hi
    exact ⟨Nat.cast_nonneg i, this, mul_le_mul_of_nonneg_left this ht.le⟩
  obtain ⟨φ₁, hφ₁, h₁, k₁, m₁⟩ := exists_bentCut K x b l v (c := ⟨1, 2⟩) (B := ⟨0, 5 / 2⟩)
    [(-1, 2), (-1, -2), (1, 0)] (by norm_num [Homeomorph.side]) (by norm_num [Homeomorph.side])
    (by norm_num [Homeomorph.side])
    (fun i h => ⟨(-1, 2), by simp, by
      have := hi i h.le
      constructor <;> unfold Homeomorph.side <;> dsimp only <;> linarith⟩)
    (fun i h => ⟨(-1, -2), by simp, by
      have := hi i h
      constructor <;> unfold Homeomorph.side <;> dsimp only <;> linarith⟩)
  obtain ⟨φ₂, hφ₂, h₂, k₂, m₂⟩ := exists_bentCut K x b l v (c := ⟨0, 5 / 2⟩) (B := ⟨0, 1 / 2⟩)
    [(-2 / 3, 1 / 3), (-1 / 4, 1 / 2), (-1, -2), (1, 0), (0, -2)] (by norm_num [Homeomorph.side])
    (by norm_num [Homeomorph.side]) (by norm_num [Homeomorph.side])
    (fun i h => ⟨(-2 / 3, 1 / 3), by simp, by
      have := hi i h.le
      constructor <;> unfold Homeomorph.side <;> dsimp only <;> linarith⟩)
    (fun i h => ⟨(-1, -2), by simp, by
      have := hi i h
      constructor <;> unfold Homeomorph.side <;> dsimp only <;> linarith⟩)
  obtain ⟨φ₃, hφ₃, h₃, k₃, m₃⟩ := exists_bentCut K x b l v (c := ⟨0, 1 / 2⟩) (B := ⟨2, 3 / 2⟩)
    [(t, -(1 + t)), (-1 / 2, 0), (0, 2), (1, 0), (0, -2 / 3)] (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;>
        unfold Homeomorph.side <;> dsimp only <;> linarith)
    ⟨(t, -(1 + t)), by simp, by
      unfold Homeomorph.side
      dsimp only
      ring⟩
    ⟨(-1 / 2, 0), by simp, by norm_num [Homeomorph.side]⟩
    (fun i h => ⟨(t, -(1 + t)), by simp, by
      have := hi i h.le
      constructor <;> unfold Homeomorph.side <;> dsimp only <;> linarith⟩)
    (fun i h => ⟨(t, -(1 + t)), by simp, by
      have := hi i h
      constructor <;> unfold Homeomorph.side <;> dsimp only <;> linarith⟩)
  obtain ⟨φ₄, hφ₄, h₄, k₄, m₄⟩ := exists_bentCut K x b l v (c := ⟨2, 3 / 2⟩)
    (B := ⟨l.length + 2, 2⟩)
    [(1, -(2 * l.length + 1)), (0, -2), (0, 2 / 3), (1 / 3, 0), (-t, 0)] (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;>
        unfold Homeomorph.side <;> dsimp only <;> linarith)
    ⟨(1, -(2 * l.length + 1)), by simp, by
      unfold Homeomorph.side
      dsimp only
      ring⟩
    ⟨(0, -2), by simp, by norm_num [Homeomorph.side]⟩
    (fun i h => ⟨(1, -(2 * l.length + 1)), by simp, by
      have : (i : ℝ) + 1 ≤ l.length := by exact_mod_cast h
      constructor <;> unfold Homeomorph.side <;> dsimp only <;> linarith⟩)
    (fun i h => ⟨(0, -2), by simp, by
      have := hi i h
      constructor <;> unfold Homeomorph.side <;> dsimp only <;> linarith⟩)
  obtain ⟨φ₅, hφ₅, m₅, h₅⟩ :=
    exists_straightStar K (l ++ [(x, b)]) ((denote K).map (bendVertex K x b l v))
  have q₁ : Mark.map φ₁ '' roomMarks K (bendVertex K x b l v) 0 0 = bentMarks K x b l v ⟨0, 5 / 2⟩ ∪
      segMarks (x, b) ⟨0, 5 / 2⟩ ⟨0, 1 / 2⟩ ∪ segMarks (x, b) ⟨0, 1 / 2⟩ ⟨2, 3 / 2⟩ ∪
        segMarks (x, b) ⟨2, 3 / 2⟩ ⟨l.length + 2, 2⟩ := by
    rw [roomMarks_bendVertex, image_union, image_union, image_union, h₁, k₁, k₁, k₁]
    · exact ⟨(-1, 2), by simp, by unfold Homeomorph.side; constructor <;> dsimp only <;> linarith⟩
    · exact ⟨(-1, 2), by simp, by unfold Homeomorph.side; constructor <;> dsimp only <;> linarith⟩
    · exact ⟨(1, 0), by simp, by unfold Homeomorph.side; constructor <;> dsimp only <;> linarith⟩
  have q₂ : Mark.map φ₂ '' (bentMarks K x b l v ⟨0, 5 / 2⟩ ∪ segMarks (x, b) ⟨0, 5 / 2⟩ ⟨0, 1 / 2⟩ ∪
      segMarks (x, b) ⟨0, 1 / 2⟩ ⟨2, 3 / 2⟩ ∪ segMarks (x, b) ⟨2, 3 / 2⟩ ⟨l.length + 2, 2⟩) =
        bentMarks K x b l v ⟨0, 1 / 2⟩ ∪ segMarks (x, b) ⟨0, 1 / 2⟩ ⟨2, 3 / 2⟩ ∪
          segMarks (x, b) ⟨2, 3 / 2⟩ ⟨l.length + 2, 2⟩ := by
    rw [image_union, image_union, h₂, k₂, k₂]
    · exact ⟨(-2 / 3, 1 / 3), by simp, by
        unfold Homeomorph.side; constructor <;> dsimp only <;> linarith⟩
    · exact ⟨(-1 / 4, 1 / 2), by simp, by
        unfold Homeomorph.side; constructor <;> dsimp only <;> linarith⟩
  have q₃ : Mark.map φ₃ '' (bentMarks K x b l v ⟨0, 1 / 2⟩ ∪ segMarks (x, b) ⟨0, 1 / 2⟩ ⟨2, 3 / 2⟩ ∪
      segMarks (x, b) ⟨2, 3 / 2⟩ ⟨l.length + 2, 2⟩) =
        bentMarks K x b l v ⟨2, 3 / 2⟩ ∪ segMarks (x, b) ⟨2, 3 / 2⟩ ⟨l.length + 2, 2⟩ := by
    rw [image_union, h₃, k₃]
    exact ⟨(-1 / 2, 0), by simp, by unfold Homeomorph.side; constructor <;> dsimp only <;> linarith⟩
  have h₀ : 0 + ((bendVertex K x b l v).length : ℝ) + 0 = 3 :=
    (add_zero _).trans ((zero_add _).trans (Nat.cast_ofNat (n := 3)))
  refine ⟨0, 0, 1, 1, 2 * l.length + 3, φ₁.trans (φ₂.trans (φ₃.trans (φ₄.trans φ₅))), le_rfl,
    le_rfl, zero_le_one, zero_le_one, h₀.trans ?_, hφ₁.trans_homeomorph (hφ₂.trans_homeomorph
      (hφ₃.trans_homeomorph (hφ₄.trans_homeomorph hφ₅))), fun x y h => ?_, ?_⟩
  · refine Eq.trans (b := 1 + (1 : ℝ) + 1) (by norm_num) (congrArg (1 + · + 1) Nat.cast_one.symm)
  · rw [h₀] at h
    simp only [Homeomorph.trans_apply]
    rw [m₁ ⟨x, y⟩, m₂ ⟨x, y⟩, m₃ ⟨x, y⟩, m₄ ⟨x, y⟩, m₅ x y]
    · rw [List.length_append, List.length_singleton]
      push_cast
      exact h.imp_right (Or.imp_left fun h => by linarith)
    all_goals
      by_contra hP
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        not_or, not_le, Homeomorph.side] at hP
      rcases h with h | h | h | h
      · linarith
      · linarith [mul_le_mul_of_nonneg_left h ht.le]
      · linarith
      · linarith
  · rw [image_trans, image_trans, image_trans, image_trans, q₁, q₂, q₃, h₄, bentMarks_right]
    exact h₅

end CategoryTheory.PivotalCategoryB.GraphMarks
