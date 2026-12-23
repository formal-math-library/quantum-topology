import Canon.AlgebraicTopology.Quasicategory.NCategory.Axioms
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Finite posets among the cells for `n = 1`

A strict `1`-category is a category, and a poset gives a gaunt one. The chains `[0]`, …, `[3]`,
the square and the empty poset lie in `Υ_1`. The longer chains are pushouts of arrows end to
end, and the diagonal arrow of the square is the intersection of its two triangles. These are
the ingredients of the four fundamental equations for `n = 1`.

## Main results

* `CategoryTheory.CellsOne.isPushout_spine`, `CategoryTheory.CellsOne.isPushout_long`: the
  chains `[2]` and `[3]` as pushouts in `Υ_1`.
* `CategoryTheory.CellsOne.isPullback_square`, `CategoryTheory.CellsOne.isPullback_diagonal`: the
  square as a product and its diagonal as an intersection.
* `CategoryTheory.CellsOne.isPullback_empty`: the empty category as the boundary of a point.
-/

open CategoryTheory Limits

noncomputable section

namespace CategoryTheory.CellsOne

open CellCategory

variable {P Q : Type} [PartialOrder P] [PartialOrder Q]

/-- The cells of a poset: the pairs `x ≤ y`. -/
abbrev PCell (P : Type) [PartialOrder P] : Type := {q : P × P // q.1 ≤ q.2}

/-- A cell from `x` to `y`. -/
abbrev mkCell (x y : P) (h : x ≤ y) : PCell P := ⟨(x, y), h⟩

open Classical in
/-- The strict `1`-category of a poset; two cells that do not meet compose to the first one. -/
def posetStr (P : Type) [PartialOrder P] : StrictNCategory 1 (PCell P) where
  src j a := match j with | 0 => mkCell a.1.1 a.1.1 le_rfl | _ + 1 => a
  tgt j a := match j with | 0 => mkCell a.1.2 a.1.2 le_rfl | _ + 1 => a
  comp j a b := match j with
    | 0 => if h : a.1.2 = b.1.1 then mkCell a.1.1 b.1.2 (a.2.trans (h ▸ b.2)) else a
    | _ + 1 => a
  src_of_le j a h := by rcases j with _ | j <;> first | omega | rfl
  tgt_of_le j a h := by rcases j with _ | j <;> first | omega | rfl
  bdry_low i j a h := by rcases j with _ | j <;> first | omega | exact ⟨rfl, rfl, rfl, rfl⟩
  bdry_high i j a h := by
    rcases i with _ | i <;> rcases j with _ | j <;> first | omega | exact ⟨rfl, rfl, rfl, rfl⟩
  bdry_comp j a b h := by
    rcases j with _ | j
    · have e : a.1.2 = b.1.1 := congrArg (fun c : PCell P => c.1.1) h
      simp [e]
    · exact ⟨rfl, h⟩
  bdry_comp_high i j a b h h' := by rcases i with _ | i <;> first | omega | exact ⟨rfl, rfl⟩
  id_comp j a := by
    rcases j with _ | j
    · exact dif_pos rfl
    · rfl
  comp_id j a := by
    rcases j with _ | j
    · exact dif_pos rfl
    · rfl
  assoc j a b c h h' := by
    rcases j with _ | j
    · have e : a.1.2 = b.1.1 := congrArg (fun c : PCell P => c.1.1) h
      have e' : b.1.2 = c.1.1 := congrArg (fun c : PCell P => c.1.1) h'
      simp [e, e']
    · rfl
  interchange i j a b c d h h₁ h₂ h₃ := by
    rcases j with _ | j <;> rcases i with _ | i <;> first | omega | rfl

/-- A composite of two cells of a poset that meet. -/
theorem posetStr_comp (x y z : P) (hxy : x ≤ y) (hyz : y ≤ z) :
    (posetStr P).comp 0 (mkCell x y hxy) (mkCell y z hyz) = mkCell x z (hxy.trans hyz) :=
  dif_pos rfl

/-- The gaunt `1`-category of a poset. -/
def posetCat (P : Type) [PartialOrder P] : GauntNCat.{0} 1 :=
  ⟨⟨_, posetStr P⟩, by
    intro j a b h₁ h₂ h₃ h₄ h₅
    rcases j with _ | j
    · have e : a.1.2 = b.1.1 := congrArg (fun c : PCell P => c.1.1) h₂
      have e' : b.1.2 = a.1.1 := congrArg (fun c : PCell P => c.1.1) h₃
      exact Subtype.ext (Prod.ext rfl (le_antisymm a.2 ((e.le.trans b.2).trans e'.le)))
    · rfl⟩

/-- Strict functors between gaunt categories that agree on cells are equal. -/
theorem hom_ext {n : ℕ} {X Y : GauntNCat.{0} n} {f g : X ⟶ Y}
    (h : ∀ x, f.hom.toFun x = g.hom.toFun x) : f = g := by
  refine ObjectProperty.hom_ext _ ?_
  obtain ⟨⟨F, _, _, _⟩⟩ := f
  obtain ⟨⟨G, _, _, _⟩⟩ := g
  have e : F = G := funext h
  subst e
  rfl

/-- The functor out of a poset given on each cell, when it respects ends and composites. -/
def desc {T : GauntNCat.{0} 1} (φ : PCell P → T.obj.carrier)
    (hs : ∀ a, φ (mkCell a.1.1 a.1.1 le_rfl) = T.obj.str.src 0 (φ a))
    (ht : ∀ a, φ (mkCell a.1.2 a.1.2 le_rfl) = T.obj.str.tgt 0 (φ a))
    (hc : ∀ (x y z : P) (hxy : x ≤ y) (hyz : y ≤ z),
      φ (mkCell x z (hxy.trans hyz)) = T.obj.str.comp 0 (φ (mkCell x y hxy)) (φ (mkCell y z hyz))) :
    posetCat P ⟶ T :=
  ObjectProperty.homMk
    { toFun := φ
      map_src := by
        rintro (_ | j) a
        · exact hs a
        · exact (T.obj.str.src_of_le (j + 1) (φ a) (by omega)).symm
      map_tgt := by
        rintro (_ | j) a
        · exact ht a
        · exact (T.obj.str.tgt_of_le (j + 1) (φ a) (by omega)).symm
      map_comp := by
        rintro (_ | j) ⟨⟨x, y⟩, hxy⟩ ⟨⟨y', z⟩, hyz⟩ h
        · obtain rfl : y = y' := congrArg (fun c : PCell P => c.1.1) h
          exact (congrArg φ (dif_pos rfl)).trans (hc x y z hxy hyz)
        · have e : mkCell x y hxy = mkCell y' z hyz := h
          have := T.obj.str.id_comp (j + 1) (φ (mkCell x y hxy))
          rw [T.obj.str.src_of_le _ _ (by omega)] at this
          exact this.symm.trans (congrArg (T.obj.str.comp (j + 1) _) (congrArg φ e)) }

/-- The functor of a monotone map. -/
def posetMap (f : P →o Q) : posetCat P ⟶ posetCat Q :=
  desc (fun a => mkCell (f a.1.1) (f a.1.2) (f.monotone a.2))
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ => (posetStr_comp _ _ _ _ _).symm)

/-- The point is the cell `C_0`: there is only one map to it. -/
theorem hom_ext_point {X : GauntNCat.{0} 1} (f g : X ⟶ globe 1 0) : f = g :=
  hom_ext fun _ => ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)

/-- The map to the point. -/
def toPoint (X : GauntNCat.{0} 1) : X ⟶ globe 1 0 :=
  ObjectProperty.homMk
    ⟨fun _ => ⟨0⟩, fun _ _ => ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _),
      fun _ _ => ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _),
      fun _ _ _ _ => ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)⟩

/-- A product of posets is the fibre product over the point. -/
theorem isPullback_prod :
    IsPullback (posetMap (OrderHom.fst (α := P) (β := Q))) (posetMap OrderHom.snd)
      (toPoint _) (toPoint _) := by
  refine ⟨⟨hom_ext_point _ _⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => ?_) (fun s => ?_)
    (fun s => ?_) (fun s m h₁ h₂ => ?_)⟩⟩
  · let A := fun w => (s.fst.hom.toFun w).1
    let B := fun w => (s.snd.hom.toFun w).1
    exact ObjectProperty.homMk
      { toFun := fun w => mkCell ((A w).1, (B w).1) ((A w).2, (B w).2)
          ⟨(s.fst.hom.toFun w).2, (s.snd.hom.toFun w).2⟩
        map_src := fun j w => by
          have h₁ := congrArg Subtype.val (s.fst.hom.map_src j w)
          have h₂ := congrArg Subtype.val (s.snd.hom.map_src j w)
          rcases j with _ | j <;> simp_all [posetCat, posetStr, A, B]
        map_tgt := fun j w => by
          have h₁ := congrArg Subtype.val (s.fst.hom.map_tgt j w)
          have h₂ := congrArg Subtype.val (s.snd.hom.map_tgt j w)
          rcases j with _ | j <;> simp_all [posetCat, posetStr, A, B]
        map_comp := fun j w w' h => by
          have h₁ := congrArg Subtype.val (s.fst.hom.map_comp j w w' h)
          have h₂ := congrArg Subtype.val (s.snd.hom.map_comp j w w' h)
          have k₁ := congrArg Subtype.val ((s.fst.hom.map_tgt j w).symm.trans
            ((congrArg s.fst.hom.toFun h).trans (s.fst.hom.map_src j w')))
          have k₂ := congrArg Subtype.val ((s.snd.hom.map_tgt j w).symm.trans
            ((congrArg s.snd.hom.toFun h).trans (s.snd.hom.map_src j w')))
          rcases j with _ | j <;> simp_all [posetCat, posetStr, A, B] }
  · exact hom_ext fun w => rfl
  · exact hom_ext fun w => rfl
  · refine hom_ext fun w => ?_
    have e₁ := congrArg (fun φ : s.pt ⟶ posetCat P => (φ.hom.toFun w).1) h₁
    have e₂ := congrArg (fun φ : s.pt ⟶ posetCat Q => (φ.hom.toFun w).1) h₂
    exact Subtype.ext (Prod.ext (Prod.ext (Prod.ext_iff.1 e₁).1 (Prod.ext_iff.1 e₂).1)
      (Prod.ext (Prod.ext_iff.1 e₁).2 (Prod.ext_iff.1 e₂).2))

/-- The map of `[1]` to the cell `C_1`. -/
def chainToCell : posetCat (Fin 2) ⟶ globe 1 1 :=
  desc (fun a => ⟨if a.1.1 = a.1.2 then ⟨a.1.1.val, lt_of_lt_of_le a.1.1.isLt (by decide)⟩
      else ⟨2, by decide⟩⟩)
    (by rintro ⟨⟨i, j⟩, h⟩; fin_cases i <;> fin_cases j <;>
    first | exact absurd h (by decide) | rfl | simp [globe, globeStr])
    (by rintro ⟨⟨i, j⟩, h⟩; fin_cases i <;> fin_cases j <;>
    first | exact absurd h (by decide) | rfl | simp [globe, globeStr])
    (by
      intro i j k hij hjk
      fin_cases i <;> fin_cases j <;> fin_cases k <;> first
        | exact absurd hij (by decide)
        | exact absurd hjk (by decide)
        | simp [globe, globeStr])

/-- The map of the cell `C_1` that picks an arrow `x ≤ y`. -/
def arrowMap (x y : P) (h : x ≤ y) : globe.{0} 1 1 ⟶ posetCat P :=
  ObjectProperty.homMk
    { toFun := fun m => match m.down.val with
        | 0 => mkCell x x le_rfl
        | 1 => mkCell y y le_rfl
        | _ => mkCell x y h
      map_src := by
        rintro (_ | j) ⟨m⟩ <;> fin_cases m <;> simp [globe, globeStr, posetCat, posetStr]
      map_tgt := by
        rintro (_ | j) ⟨m⟩ <;> fin_cases m <;> simp [globe, globeStr, posetCat, posetStr]
      map_comp := by
        rintro (_ | j) ⟨a⟩ ⟨b⟩ hab <;> fin_cases a <;> fin_cases b <;>
          simp_all [globe, globeStr, posetCat, posetStr] }

/-- The chain `[1]` is the cell `C_1`. -/
def chainIso : posetCat (Fin 2) ≅ globe 1 1 where
  hom := chainToCell
  inv := arrowMap 0 1 (by decide)
  hom_inv_id := hom_ext fun ⟨⟨i, j⟩, h⟩ => by
    fin_cases i <;> fin_cases j <;>
    first | exact absurd h (by decide) | rfl
  inv_hom_id := hom_ext fun ⟨m⟩ => by fin_cases m <;> rfl

theorem isCellular_chain : IsCellular 1 (posetCat (Fin 2)) :=
  .of_retract ⟨chainIso.hom, chainIso.inv, chainIso.hom_inv_id⟩ (.cell 1)

/-- A retract of posets gives a retract of their categories. -/
def posetRetract (i : P →o Q) (r : Q →o P) (h : ∀ x, r (i x) = x) :
    Retract (posetCat P) (posetCat Q) where
  i := posetMap i
  r := posetMap r
  retract := hom_ext fun a => Subtype.ext (Prod.ext (h a.1.1) (h a.1.2))

theorem isCellular_prod (hP : IsCellular 1 (posetCat P)) (hQ : IsCellular 1 (posetCat Q)) :
    IsCellular 1 (posetCat (P × Q)) :=
  .of_isPullback 0 isPullback_prod hP hQ

theorem isCellular_tri : IsCellular 1 (posetCat (Fin 3)) :=
  .of_retract (posetRetract (Q := Fin 2 × Fin 2)
    ⟨fun i => (⟨(i.val + 1) / 2, by omega⟩, ⟨i.val / 2, by omega⟩), by decide⟩
    ⟨fun x => ⟨x.1.val + x.2.val, by omega⟩, by decide⟩ (by decide))
    (isCellular_prod isCellular_chain isCellular_chain)

theorem isCellular_tet : IsCellular 1 (posetCat (Fin 4)) :=
  .of_retract (posetRetract (Q := Fin 2 × Fin 3)
    ⟨fun i => (⟨(i.val + 2) / 3, by omega⟩,
      ⟨(i.val + 1) / 3 + i.val / 3, by omega⟩), by decide⟩
    ⟨fun x => ⟨x.1.val + x.2.val, by omega⟩, by decide⟩ (by decide))
    (isCellular_prod isCellular_chain isCellular_tri)

/-- The chain `[2]` in `Υ_1`. -/
abbrev tri : CellCategory.{0} 1 := ⟨posetCat (Fin 3), isCellular_tri⟩

/-- The chain `[3]` in `Υ_1`. -/
abbrev tet : CellCategory.{0} 1 := ⟨posetCat (Fin 4), isCellular_tet⟩

/-- The square in `Υ_1`. -/
abbrev square : CellCategory.{0} 1 :=
  ⟨posetCat (Fin 2 × Fin 2), isCellular_prod isCellular_chain isCellular_chain⟩

/-- The arrow `x ≤ y` of a poset in `Υ_1`, as a map from `C_1`. -/
abbrev arrow {hP : IsCellular 1 (posetCat P)} (x y : P) (h : x ≤ y) :
    cell.{0} (1 : Fin 2) ⟶ (⟨posetCat P, hP⟩ : CellCategory.{0} 1) :=
  ObjectProperty.homMk (arrowMap x y h)

/-- A map out of `C_k` is determined by its value at the top cell. -/
theorem hom_ext_top {k : Fin 2} {X : CellCategory.{0} 1} {f g : cell.{0} k ⟶ X}
    (h : f.hom.hom.toFun (top k) = g.hom.hom.toFun (top k)) : f = g := by
  refine ObjectProperty.hom_ext _ (hom_ext fun ⟨m⟩ => ?_)
  have hs : ∀ φ : cell.{0} k ⟶ X, φ.hom.hom.toFun ((cell k).obj.obj.str.src 0 (top k)) =
      X.obj.obj.str.src 0 (φ.hom.hom.toFun (top k)) := fun φ => φ.hom.hom.map_src 0 _
  have ht : ∀ φ : cell.{0} k ⟶ X, φ.hom.hom.toFun ((cell k).obj.obj.str.tgt 0 (top k)) =
      X.obj.obj.str.tgt 0 (φ.hom.hom.toFun (top k)) := fun φ => φ.hom.hom.map_tgt 0 _
  have h₀ := (hs f).trans ((congrArg _ h).trans (hs g).symm)
  have h₁ := (ht f).trans ((congrArg _ h).trans (ht g).symm)
  fin_cases k <;> fin_cases m
  exacts [h, h₀, h₁, h]

/-- Maps to `C_0` in `Υ_1` are unique. -/
theorem hom_ext_point' {X : CellCategory.{0} 1} (f g : X ⟶ cell (0 : Fin 2)) : f = g :=
  ObjectProperty.hom_ext _ (hom_ext_point _ _)

/-- The face of `C_1` at its source. -/
theorem face_zero_top (h : (0 : Fin 2) < 1) :
    (face.{0} (n := 1) h 0).hom.hom.toFun (top 0) = ⟨⟨0, by decide⟩⟩ := rfl

/-- A functor out of `[2]` is determined by the two arrows of the spine. -/
theorem hom_ext_tri {T : CellCategory.{0} 1} {f g : tri ⟶ T}
    (h₁ : arrow 0 1 (by decide) ≫ f = arrow 0 1 (by decide) ≫ g)
    (h₂ : arrow 1 2 (by decide) ≫ f = arrow 1 2 (by decide) ≫ g) : f = g := by
  refine ObjectProperty.hom_ext _ (hom_ext fun ⟨⟨i, j⟩, h⟩ => ?_)
  have a := fun m => congrArg (fun φ : cell.{0} (1 : Fin 2) ⟶ T => φ.hom.hom.toFun ⟨m⟩) h₁
  have b := fun m => congrArg (fun φ : cell.{0} (1 : Fin 2) ⟶ T => φ.hom.hom.toFun ⟨m⟩) h₂
  have c : ∀ φ : tri ⟶ T, φ.hom.hom.toFun (mkCell 0 2 (by decide)) = T.obj.obj.str.comp 0
      (φ.hom.hom.toFun (mkCell 0 1 (by decide))) (φ.hom.hom.toFun (mkCell 1 2 (by decide))) :=
    fun φ => (congrArg _ (posetStr_comp _ _ _ _ _).symm).trans (φ.hom.hom.map_comp 0 _ _ rfl)
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd h (by decide)
    | exact a ⟨0, by decide⟩
    | exact a ⟨1, by decide⟩
    | exact a ⟨2, by decide⟩
    | exact b ⟨1, by decide⟩
    | exact b ⟨2, by decide⟩
    | exact (c f).trans ((congrArg₂ _ (a ⟨2, by decide⟩) (b ⟨2, by decide⟩)).trans (c g).symm)

/-- A vertex of `C_1` as a cell. -/
abbrev oneCell (m : Fin 3) : (cell.{0} (1 : Fin 2)).obj.obj.carrier := ⟨m⟩

/-- The functor out of `[2]` given by two arrows that meet. -/
def triDesc {T : CellCategory.{0} 1} (f g : cell.{0} (1 : Fin 2) ⟶ T)
    (e : f.hom.hom.toFun (oneCell 1) = g.hom.hom.toFun (oneCell 0)) : tri ⟶ T :=
  ObjectProperty.homMk (desc
    (fun a => ![![f.hom.hom.toFun (oneCell 0), f.hom.hom.toFun (oneCell 2),
        T.obj.obj.str.comp 0 (f.hom.hom.toFun (oneCell 2)) (g.hom.hom.toFun (oneCell 2))],
      ![f.hom.hom.toFun (oneCell 0), f.hom.hom.toFun (oneCell 1), g.hom.hom.toFun (oneCell 2)],
      ![f.hom.hom.toFun (oneCell 0), f.hom.hom.toFun (oneCell 0), g.hom.hom.toFun (oneCell 1)]]
      a.1.1 a.1.2)
    (by
      have hm : T.obj.obj.str.tgt 0 (f.hom.hom.toFun (oneCell 2)) =
          T.obj.obj.str.src 0 (g.hom.hom.toFun (oneCell 2)) :=
        (f.hom.hom.map_tgt 0 (oneCell 2)).symm.trans (e.trans (g.hom.hom.map_src 0 (oneCell 2)))
      rintro ⟨⟨i, j⟩, h⟩
      fin_cases i <;> fin_cases j
      all_goals first
        | exact absurd h (by decide)
        | exact f.hom.hom.map_src 0 (oneCell 0)
        | exact f.hom.hom.map_src 0 (oneCell 1)
        | exact f.hom.hom.map_src 0 (oneCell 2)
        | exact g.hom.hom.map_src 0 (oneCell 1)
        | exact e.trans (g.hom.hom.map_src 0 (oneCell 2))
        | exact (f.hom.hom.map_src 0 (oneCell 2)).trans
            (T.obj.obj.str.bdry_comp 0 _ _ hm).1.symm)
    (by
      have hm : T.obj.obj.str.tgt 0 (f.hom.hom.toFun (oneCell 2)) =
          T.obj.obj.str.src 0 (g.hom.hom.toFun (oneCell 2)) :=
        (f.hom.hom.map_tgt 0 (oneCell 2)).symm.trans (e.trans (g.hom.hom.map_src 0 (oneCell 2)))
      rintro ⟨⟨i, j⟩, h⟩
      fin_cases i <;> fin_cases j
      all_goals first
        | exact absurd h (by decide)
        | exact f.hom.hom.map_tgt 0 (oneCell 0)
        | exact f.hom.hom.map_tgt 0 (oneCell 1)
        | exact f.hom.hom.map_tgt 0 (oneCell 2)
        | exact g.hom.hom.map_tgt 0 (oneCell 1)
        | exact g.hom.hom.map_tgt 0 (oneCell 2)
        | exact (g.hom.hom.map_tgt 0 (oneCell 2)).trans
            (T.obj.obj.str.bdry_comp 0 _ _ hm).2.symm)
    (by
      have hm : T.obj.obj.str.tgt 0 (f.hom.hom.toFun (oneCell 2)) =
          T.obj.obj.str.src 0 (g.hom.hom.toFun (oneCell 2)) :=
        (f.hom.hom.map_tgt 0 (oneCell 2)).symm.trans (e.trans (g.hom.hom.map_src 0 (oneCell 2)))
      have hl := (congrArg (fun z => T.obj.obj.str.comp 0 z _) ((f.hom.hom.map_src 0 (oneCell
        2)).trans
        (T.obj.obj.str.bdry_comp 0 _ _ hm).1.symm)).trans (T.obj.obj.str.id_comp 0
          (T.obj.obj.str.comp 0 (f.hom.hom.toFun (oneCell 2)) (g.hom.hom.toFun (oneCell 2))))
      have hr := (congrArg (T.obj.obj.str.comp 0 _) ((g.hom.hom.map_tgt 0 (oneCell 2)).trans
        (T.obj.obj.str.bdry_comp 0 _ _ hm).2.symm)).trans (T.obj.obj.str.comp_id 0
          (T.obj.obj.str.comp 0 (f.hom.hom.toFun (oneCell 2)) (g.hom.hom.toFun (oneCell 2))))
      intro i j l hij hjl
      fin_cases i <;> fin_cases j <;> fin_cases l
      all_goals first
        | exact absurd hij (by decide)
        | exact absurd hjl (by decide)
        | exact rfl
        | exact (f.hom.hom.map_comp 0 (oneCell 0) (oneCell 0) rfl).trans rfl
        | exact (f.hom.hom.map_comp 0 (oneCell 1) (oneCell 1) rfl).trans rfl
        | exact (f.hom.hom.map_comp 0 (oneCell 0) (oneCell 2) rfl).trans rfl
        | exact (f.hom.hom.map_comp 0 (oneCell 2) (oneCell 1) rfl).trans rfl
        | exact (g.hom.hom.map_comp 0 (oneCell 1) (oneCell 1) rfl).trans rfl
        | exact (g.hom.hom.map_comp 0 (oneCell 2) (oneCell 1) rfl).trans rfl
        | exact ((g.hom.hom.map_comp 0 (oneCell 0) (oneCell 2) rfl).trans
            (congrArg (fun z => T.obj.obj.str.comp 0 z _) e.symm))
        | exact hl.symm
        | exact hr.symm))

/-- The chain `[2]` is two arrows glued end to end. -/
theorem isPushout_spine (hij : (0 : Fin 2) < 1) (hil : (0 : Fin 2) < 1) :
    IsPushout (face.{0} (n := 1) hij 1) (face hil 0)
      (arrow (hP := isCellular_tri) 0 1 (by decide)) (arrow 1 2 (by decide)) := by
  refine ⟨⟨hom_ext_top rfl⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun s => triDesc s.inl s.inr
      (congrArg (fun φ : cell.{0} (0 : Fin 2) ⟶ s.pt => φ.hom.hom.toFun (top 0)) s.condition))
    (fun s => hom_ext_top rfl) (fun s => hom_ext_top rfl) (fun s m h₁ h₂ => ?_)⟩⟩
  exact hom_ext_tri (h₁.trans (hom_ext_top rfl)) (h₂.trans (hom_ext_top rfl))

/-- The inclusion of the chain `[2]` at the start of `[3]`. -/
abbrev triInclusion : tri ⟶ tet :=
  ObjectProperty.homMk (posetMap ⟨Fin.castSucc, fun _ _ h => h⟩)

/-- A cell of `[2]`, from its two numbers. -/
abbrev triCell (x y : ℕ) (hx : x < 3) (hy : y < 3) (h : x ≤ y) : PCell (Fin 3) :=
  mkCell ⟨x, hx⟩ ⟨y, hy⟩ h

/-- The functor out of `[3]` given by one out of `[2]` and an arrow that follows it. -/
def tetDesc {T : CellCategory.{0} 1} (F : tri ⟶ T) (g : cell.{0} (1 : Fin 2) ⟶ T)
    (e : F.hom.hom.toFun (triCell 2 2 (by decide) (by decide) le_rfl) =
      g.hom.hom.toFun (oneCell 0)) : tet ⟶ T :=
  ObjectProperty.homMk (desc
    (fun a => if hj : a.1.2.val < 3 then
        F.hom.hom.toFun (triCell a.1.1.val a.1.2.val (lt_of_le_of_lt a.2 hj) hj a.2)
      else if hi : a.1.1.val < 3 then
        T.obj.obj.str.comp 0 (F.hom.hom.toFun (triCell a.1.1.val 2 hi (by decide) (by omega)))
          (g.hom.hom.toFun (oneCell 2))
      else g.hom.hom.toFun (oneCell 1))
    (by
      rintro ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, h⟩
      dsimp only
      by_cases hy3 : y < 3
      · have hx3 : x < 3 := lt_of_le_of_lt h hy3
        simp only [dif_pos hx3, dif_pos hy3]
        exact F.hom.hom.map_src 0 (triCell x y hx3 hy3 h)
      · by_cases hx3 : x < 3
        · simp only [dif_pos hx3, dif_neg hy3]
          refine (F.hom.hom.map_src 0 (triCell x 2 hx3 (by decide) (by omega))).trans
            (T.obj.obj.str.bdry_comp 0 _ _ ?_).1.symm
          exact (F.hom.hom.map_tgt 0 _).symm.trans (e.trans (g.hom.hom.map_src 0 (oneCell 2)))
        · simp only [dif_neg hx3, dif_neg hy3]
          exact g.hom.hom.map_src 0 (oneCell 1))
    (by
      rintro ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, h⟩
      dsimp only
      by_cases hy3 : y < 3
      · simp only [dif_pos hy3]
        exact F.hom.hom.map_tgt 0 (triCell x y (lt_of_le_of_lt h hy3) hy3 h)
      · by_cases hx3 : x < 3
        · simp only [dif_neg hy3, dif_pos hx3]
          refine (g.hom.hom.map_tgt 0 (oneCell 2)).trans (T.obj.obj.str.bdry_comp 0 _ _ ?_).2.symm
          exact (F.hom.hom.map_tgt 0 _).symm.trans (e.trans (g.hom.hom.map_src 0 (oneCell 2)))
        · simp only [dif_neg hy3, dif_neg hx3]
          exact g.hom.hom.map_tgt 0 (oneCell 1))
    (by
      rintro ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ hxy hyz
      dsimp only
      have hxy' : x ≤ y := hxy
      have hyz' : y ≤ z := hyz
      by_cases hz3 : z < 3
      · simp only [dif_pos hz3, dif_pos (show y < 3 by omega)]
        exact (congrArg _ (posetStr_comp _ _ _ _ _).symm).trans (F.hom.hom.map_comp 0
          (triCell x y (by omega) (by omega) hxy') (triCell y z (by omega) hz3 hyz') rfl)
      have m : ∀ i (hi : i < 3), T.obj.obj.str.tgt 0 (F.hom.hom.toFun
          (triCell i 2 hi (by decide) (by omega))) =
            T.obj.obj.str.src 0 (g.hom.hom.toFun (oneCell 2)) := fun i hi =>
        (F.hom.hom.map_tgt 0 _).symm.trans (e.trans (g.hom.hom.map_src 0 (oneCell 2)))
      by_cases hy3 : y < 3
      · simp only [dif_neg hz3, dif_pos (show x < 3 by omega), dif_pos hy3]
        refine (congrArg (fun v => T.obj.obj.str.comp 0 v _) ?_).trans
          (T.obj.obj.str.assoc 0 _ _ _ ?_ (m y hy3))
        · exact (congrArg _ (posetStr_comp _ _ _ _ _).symm).trans (F.hom.hom.map_comp 0
            (triCell x y (by omega) hy3 hxy') (triCell y 2 hy3 (by decide) (by omega)) rfl)
        · exact (F.hom.hom.map_tgt 0 _).symm.trans (F.hom.hom.map_src 0
            (triCell y 2 hy3 (by decide) (by omega)))
      · simp only [dif_neg hz3, dif_neg hy3]
        by_cases hx3 : x < 3
        · simp only [dif_pos hx3]
          refine ((congrArg (T.obj.obj.str.comp 0 _) ?_).trans (T.obj.obj.str.comp_id 0 _)).symm
          exact (g.hom.hom.map_tgt 0 (oneCell 2)).trans
            (T.obj.obj.str.bdry_comp 0 _ _ (m x hx3)).2.symm
        · simp only [dif_neg hx3]
          exact (g.hom.hom.map_comp 0 (oneCell 1) (oneCell 1) rfl).trans rfl))

/-- A functor out of `[3]` is determined on `[2]` and on the last arrow. -/
theorem hom_ext_tet {T : CellCategory.{0} 1} {f g : tet ⟶ T}
    (h₁ : triInclusion ≫ f = triInclusion ≫ g)
    (h₂ : arrow 2 3 (by decide) ≫ f = arrow 2 3 (by decide) ≫ g) : f = g := by
  refine ObjectProperty.hom_ext _ (hom_ext fun ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, h⟩ => ?_)
  have h' : x ≤ y := h
  have a := fun c => congrArg (fun φ : tri ⟶ T => φ.hom.hom.toFun c) h₁
  have b := fun c => congrArg (fun φ : cell.{0} (1 : Fin 2) ⟶ T => φ.hom.hom.toFun (oneCell c)) h₂
  by_cases hy3 : y < 3
  · exact a (triCell x y (by omega) hy3 h')
  obtain rfl : y = 3 := by omega
  by_cases hx3 : x < 3
  · have c : ∀ φ : tet ⟶ T, φ.hom.hom.toFun (mkCell ⟨x, hx⟩ ⟨3, hy⟩ h) = T.obj.obj.str.comp 0
        ((triInclusion ≫ φ).hom.hom.toFun (triCell x 2 hx3 (by decide) (by omega)))
        ((arrow 2 3 (by decide) ≫ φ).hom.hom.toFun (oneCell 2)) := fun φ =>
      (congrArg _ (posetStr_comp _ _ _ _ _).symm).trans (φ.hom.hom.map_comp 0
        (mkCell ⟨x, hx⟩ 2 (show x ≤ 2 by omega)) (mkCell (2 : Fin 4) 3 (by decide)) rfl)
    exact (c f).trans ((congrArg₂ _ (a _) (b _)).trans (c g).symm)
  · obtain rfl : x = 3 := by omega
    exact b 1

/-- The chain `[3]` is the chain `[2]` with an arrow glued at its end. -/
theorem isPushout_long (hij : (0 : Fin 2) < 1) :
    IsPushout (face.{0} (n := 1) hij 1 ≫ arrow (hP := isCellular_tri) 1 2 (by decide))
      (face hij 0) triInclusion (arrow (hP := isCellular_tet) 2 3 (by decide)) := by
  refine ⟨⟨hom_ext_top rfl⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun s => tetDesc s.inl s.inr
      (congrArg (fun φ : cell.{0} (0 : Fin 2) ⟶ s.pt => φ.hom.hom.toFun (top 0)) s.condition))
    (fun s => hom_ext_tri (hom_ext_top rfl) (hom_ext_top rfl))
    (fun s => hom_ext_top ?_) (fun s m h₁ h₂ => ?_)⟩⟩
  · exact (congrArg (fun v => s.pt.obj.obj.str.comp 0 v _)
      ((congrArg (fun φ : cell.{0} (0 : Fin 2) ⟶ s.pt => φ.hom.hom.toFun (top 0)) s.condition).trans
        (s.inr.hom.hom.map_src 0 (oneCell 2)))).trans (s.pt.obj.obj.str.id_comp 0 _)
  · refine hom_ext_tet (h₁.trans (hom_ext_tri (hom_ext_top rfl) (hom_ext_top rfl)))
      (h₂.trans (hom_ext_top ?_).symm)
    exact (congrArg (fun v => s.pt.obj.obj.str.comp 0 v _)
      ((congrArg (fun φ : cell.{0} (0 : Fin 2) ⟶ s.pt => φ.hom.hom.toFun (top 0)) s.condition).trans
        (s.inr.hom.hom.map_src 0 (oneCell 2)))).trans (s.pt.obj.obj.str.id_comp 0 _)

/-- The square is the fibre product of two copies of `C_1` over `C_0`. -/
theorem isPullback_square (h : (0 : Fin 2) ≤ 1) :
    IsPullback (ObjectProperty.homMk (posetMap OrderHom.fst ≫ chainIso.hom) :
        square ⟶ cell (1 : Fin 2))
      (ObjectProperty.homMk (posetMap OrderHom.snd ≫ chainIso.hom)) (collapse h) (collapse h) := by
  have h' := (isPullback_prod (P := Fin 2) (Q := Fin 2))
  refine IsPullback.of_map (ObjectProperty.ι _) (hom_ext_point' _ _) ?_
  exact h'.of_iso (Iso.refl _) chainIso chainIso (Iso.refl _) (by simp) (by simp)
    (hom_ext_point _ _) (hom_ext_point _ _)

/-- The triangle of the square through `(1, 0)`. -/
abbrev lowerTri : tri ⟶ square :=
  ObjectProperty.homMk (posetMap ⟨fun i => (⟨(i.val + 1) / 2, by omega⟩, ⟨i.val / 2, by omega⟩),
    by decide⟩)

/-- The triangle of the square through `(0, 1)`. -/
abbrev upperTri : tri ⟶ square :=
  ObjectProperty.homMk (posetMap ⟨fun i => (⟨i.val / 2, by omega⟩, ⟨(i.val + 1) / 2, by omega⟩),
    by decide⟩)

/-- The two triangles of the square meet in the diagonal. -/
theorem isPullback_diagonal :
    IsPullback (arrow (hP := isCellular_tri) 0 2 (by decide)) (arrow 0 2 (by decide))
      lowerTri upperTri := by
  have key : ∀ i j : Fin 3, (⟨(i.val + 1) / 2, by omega⟩, ⟨i.val / 2, by omega⟩) =
      ((⟨j.val / 2, by omega⟩, ⟨(j.val + 1) / 2, by omega⟩) : Fin 2 × Fin 2) →
        i = j ∧ (i = 0 ∨ i = 2) := by decide
  let r : tri ⟶ cell.{0} (1 : Fin 2) := ObjectProperty.homMk
    (posetMap (P := Fin 3) (Q := Fin 2) ⟨![0, 0, 1], by decide⟩ ≫ chainIso.hom)
  have hr : ∀ m, (r.hom.hom.toFun ((arrow (hP := isCellular_tri) 0 2 (by decide)).hom.hom.toFun
      (oneCell m))) = oneCell m := by
    intro m; fin_cases m <;> rfl
  have fix : ∀ c : PCell (Fin 3), (c.1.1 = 0 ∨ c.1.1 = 2) → (c.1.2 = 0 ∨ c.1.2 = 2) →
      (arrow (hP := isCellular_tri) 0 2 (by decide)).hom.hom.toFun (r.hom.hom.toFun c) = c := by
    rintro ⟨⟨i, j⟩, h⟩ (hi | hi) (hj | hj) <;> subst hi <;> subst hj <;>
      first | exact absurd h (by decide) | rfl
  have ext : ∀ {Z : CellCategory.{0} 1} (a b : Z ⟶ tri), a ≫ lowerTri = b ≫ upperTri →
      a = b ∧ (a ≫ r) ≫ arrow 0 2 (by decide) = a := by
    intro Z a b hab
    have hc := fun w => congrArg (fun φ : Z ⟶ square => (φ.hom.hom.toFun w).1) hab
    refine ⟨ObjectProperty.hom_ext _ (hom_ext fun w => ?_),
      ObjectProperty.hom_ext _ (hom_ext fun w => ?_)⟩
    · exact Subtype.ext (Prod.ext (key _ _ (Prod.ext_iff.1 (hc w)).1).1
        (key _ _ (Prod.ext_iff.1 (hc w)).2).1)
    · exact fix _ (key _ _ (Prod.ext_iff.1 (hc w)).1).2 (key _ _ (Prod.ext_iff.1 (hc w)).2).2
  refine ⟨⟨hom_ext_top rfl⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => s.fst ≫ r)
    (fun s => (ext _ _ s.condition).2)
    (fun s => (ext _ _ s.condition).2.trans (ext _ _ s.condition).1) (fun s m h₁ h₂ => ?_)⟩⟩
  rw [← h₁, Category.assoc]
  refine ((congrArg (m ≫ ·) ?_).trans (Category.comp_id m)).symm
  exact hom_ext_top (hr _)

/-- The boundary of a point is empty: its two faces into `C_1` do not meet. -/
theorem isEmpty_of_faces {Z : CellCategory.{0} 1} {p q : Z ⟶ cell (0 : Fin 2)}
    {h : (0 : Fin 2) < 1} (e : p ≫ face h 0 = q ≫ face h 1) : IsEmpty Z.obj.obj.carrier :=
  ⟨fun z => by
    have h' := congrArg (fun φ : Z ⟶ cell.{0} (1 : Fin 2) => (φ.hom.hom.toFun z).down.val) e
    have hp : ∀ φ : Z ⟶ cell.{0} (0 : Fin 2), φ.hom.hom.toFun z = top 0 := fun φ =>
      ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)
    simp only [ObjectProperty.FullSubcategory.comp_hom] at h'
    change ((face h 0).hom.hom.toFun (p.hom.hom.toFun z)).down.val =
      ((face h 1).hom.hom.toFun (q.hom.hom.toFun z)).down.val at h'
    rw [hp p, hp q] at h'
    exact Nat.zero_ne_one h'⟩

/-- Functors out of a category without cells are equal. -/
theorem hom_ext_isEmpty {n : ℕ} {Z W : GauntNCat.{0} n} [IsEmpty Z.obj.carrier] (f g : Z ⟶ W) :
    f = g := hom_ext fun z => isEmptyElim z

instance : IsEmpty (posetCat (Fin 0)).obj.carrier := ⟨fun a => a.1.1.elim0⟩

/-- The empty category is the fibre product of the two faces of `C_1`. -/
theorem isPullback_empty_gaunt (h : (0 : Fin 2) < 1) :
    IsPullback (toPoint (posetCat (Fin 0))) (toPoint _) (face.{0} (n := 1) h 0).hom
      (face.{0} (n := 1) h 1).hom := by
  have empty : ∀ s : PullbackCone (face.{0} (n := 1) h 0).hom (face.{0} (n := 1) h 1).hom,
      IsEmpty s.pt.obj.carrier := fun s => ⟨fun z => by
    have h' := congrArg (fun φ : s.pt ⟶ globe 1 1 => (φ.hom.toFun z).down.val) s.condition
    have hp : ∀ φ : s.pt ⟶ globe.{0} 1 0, φ.hom.toFun z = ⟨0⟩ := fun φ =>
      ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)
    change ((face h 0).hom.hom.toFun (s.fst.hom.toFun z)).down.val =
      ((face h 1).hom.hom.toFun (s.snd.hom.toFun z)).down.val at h'
    rw [hp s.fst, hp s.snd] at h'
    exact Nat.zero_ne_one h'⟩
  refine ⟨⟨hom_ext_isEmpty _ _⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => ?_)
    (fun s => hom_ext_point _ _) (fun s => hom_ext_point _ _) (fun s m _ _ => ?_)⟩⟩
  · exact ObjectProperty.homMk ⟨fun z => (empty s).elim z, fun _ z => (empty s).elim z,
      fun _ z => (empty s).elim z, fun _ z => (empty s).elim z⟩
  · have := empty s
    exact hom_ext_isEmpty _ _

/-- The empty category in `Υ_1`. -/
abbrev none' : CellCategory.{0} 1 :=
  ⟨posetCat (Fin 0),
    .of_isPullback (1 : Fin 2) (isPullback_empty_gaunt (by decide)) (.cell 0) (.cell 0)⟩

/-- The empty category is the boundary of a point in `Υ_1`. -/
theorem isPullback_empty (h : (0 : Fin 2) < 1) :
    IsPullback (ObjectProperty.homMk (toPoint _) : none' ⟶ cell (0 : Fin 2))
      (ObjectProperty.homMk (toPoint _)) (face h 0) (face h 1) :=
  IsPullback.of_map (ObjectProperty.ι _) (ObjectProperty.hom_ext _ (hom_ext_isEmpty _ _))
    (isPullback_empty_gaunt h)

end CategoryTheory.CellsOne

end
