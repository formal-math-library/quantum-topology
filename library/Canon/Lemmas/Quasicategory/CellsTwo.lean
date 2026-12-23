import Canon.Lemmas.Quasicategory.CellsOne

/-!
# Suspended chains among the cells for `n = 2`

The suspension of a poset `P` is the gaunt `2`-category with two objects and `P` as the category
of arrows from the first to the second. The suspension of `[1]` is `C_2`, that of a product is
the fibre product over `C_1`, so the suspension of `[2]` lies in `Υ_2`. It is the vertical
composite of two `2`-cells: their pushout along the arrow that they share.

## Main results

* `CategoryTheory.CellsTwo.vert`: the suspension of `[2]` in `Υ_2`.
* `CategoryTheory.CellsTwo.isPushout_vert`: it is two copies of `C_2` glued along `C_1`.
-/

open CategoryTheory Limits

noncomputable section

namespace CategoryTheory.CellsTwo

open CellCategory CellsOne

variable {P Q : Type} [PartialOrder P] [PartialOrder Q]

/-- The cells of the suspension of a poset: two objects, and the cells of the poset. -/
abbrev SCell (P : Type) [PartialOrder P] : Type := Fin 2 ⊕ PCell P

/-- The strict `2`-category structure of the suspension of a poset. -/
def suspStr (P : Type) [PartialOrder P] : StrictNCategory 2 (SCell P) where
  src j a := match j, a with
    | 0, .inr _ => .inl 0
    | j + 1, .inr c => .inr ((posetStr P).src j c)
    | _, .inl x => .inl x
  tgt j a := match j, a with
    | 0, .inr _ => .inl 1
    | j + 1, .inr c => .inr ((posetStr P).tgt j c)
    | _, .inl x => .inl x
  comp j a b := match j, a, b with
    | 0, .inl _, b => b
    | j + 1, .inr c, .inr d => .inr ((posetStr P).comp j c d)
    | _, a, _ => a
  src_of_le j a h := by
    rcases j with _ | j
    · omega
    rcases a with x | c
    · rfl
    · exact congrArg Sum.inr ((posetStr P).src_of_le j c (by omega))
  tgt_of_le j a h := by
    rcases j with _ | j
    · omega
    rcases a with x | c
    · rfl
    · exact congrArg Sum.inr ((posetStr P).tgt_of_le j c (by omega))
  bdry_low i j a h := by
    rcases j with _ | j
    · omega
    rcases a with x | c
    · rcases i with _ | i <;> exact ⟨rfl, rfl, rfl, rfl⟩
    rcases i with _ | i
    · exact ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := (posetStr P).bdry_low i j c (by omega)
    exact
      ⟨congrArg Sum.inr h₁, congrArg Sum.inr h₂, congrArg Sum.inr h₃, congrArg Sum.inr h₄⟩
  bdry_high i j a h := by
    rcases a with x | c
    · rcases i with _ | i <;> rcases j with _ | j <;> exact ⟨rfl, rfl, rfl, rfl⟩
    rcases i with _ | i
    · rcases j with _ | j <;> exact ⟨rfl, rfl, rfl, rfl⟩
    rcases j with _ | j
    · omega
    obtain ⟨h₁, h₂, h₃, h₄⟩ := (posetStr P).bdry_high i j c (by omega)
    exact
      ⟨congrArg Sum.inr h₁, congrArg Sum.inr h₂, congrArg Sum.inr h₃, congrArg Sum.inr h₄⟩
  bdry_comp j a b h := by
    rcases j with _ | j <;> rcases a with x | c <;> rcases b with y | d <;>
      first
        | exact ⟨rfl, rfl⟩
        | exact ⟨h.symm, rfl⟩
        | exact ⟨rfl, h⟩
        | exact absurd h Sum.inl_ne_inr
        | exact absurd h Sum.inr_ne_inl
        | exact ⟨congrArg Sum.inr ((posetStr P).bdry_comp j c d (Sum.inr_injective h)).1,
            congrArg Sum.inr ((posetStr P).bdry_comp j c d (Sum.inr_injective h)).2⟩
  bdry_comp_high i j a b h h' := by
    rcases i with _ | i
    · omega
    rcases j with _ | j <;> rcases a with x | c <;> rcases b with y | d <;>
      first
        | exact ⟨rfl, rfl⟩
        | exact absurd h' Sum.inl_ne_inr
        | exact absurd h' Sum.inr_ne_inl
        | exact ⟨congrArg Sum.inr
              ((posetStr P).bdry_comp_high i j c d (by omega) (Sum.inr_injective h')).1,
            congrArg Sum.inr
              ((posetStr P).bdry_comp_high i j c d (by omega) (Sum.inr_injective h')).2⟩
  id_comp j a := by
    rcases j with _ | j <;> rcases a with x | c <;>
      first | rfl | exact congrArg Sum.inr ((posetStr P).id_comp j c)
  comp_id j a := by
    rcases j with _ | j <;> rcases a with x | c <;>
      first | rfl | exact congrArg Sum.inr ((posetStr P).comp_id j c)
  assoc j a b c h h' := by
    rcases j with _ | j <;> rcases a with x | p <;> rcases b with y | q <;> rcases c with z | r <;>
      first
        | rfl
        | exact absurd h Sum.inl_ne_inr
        | exact absurd h Sum.inr_ne_inl
        | exact absurd h' Sum.inl_ne_inr
        | exact absurd h' Sum.inr_ne_inl
        | exact congrArg Sum.inr
            ((posetStr P).assoc j p q r (Sum.inr_injective h) (Sum.inr_injective h'))
  interchange i j a b c d h h₁ h₂ h₃ := by
    rcases j with _ | j
    · omega
    rcases i with _ | i <;> rcases a with x | p <;> rcases b with y | q <;> rcases c with z | r <;>
      rcases d with w | s <;>
      first
        | rfl
        | exact absurd h₁ Sum.inl_ne_inr
        | exact absurd h₁ Sum.inr_ne_inl
        | exact absurd h₂ Sum.inl_ne_inr
        | exact absurd h₂ Sum.inr_ne_inl
        | exact absurd h₃ Sum.inl_ne_inr
        | exact absurd h₃ Sum.inr_ne_inl
        | exact congrArg Sum.inr ((posetStr P).interchange i j p q r s (by omega)
            (Sum.inr_injective h₁) (Sum.inr_injective h₂) (Sum.inr_injective h₃))

/-- The gaunt `2`-category suspending a poset. -/
def suspCat (P : Type) [PartialOrder P] : GauntNCat.{0} 2 :=
  ⟨⟨_, suspStr P⟩, by
    intro j a b h₁ h₂ h₃ h₄ h₅
    rcases j with _ | j <;> rcases a with x | c <;> rcases b with y | d <;>
      first
        | rfl
        | exact absurd h₂ Sum.inl_ne_inr
        | exact absurd h₂ Sum.inr_ne_inl
        | exact absurd h₃ Sum.inl_ne_inr
        | exact absurd h₃ Sum.inr_ne_inl
        | exact absurd h₄ Sum.inl_ne_inr
        | exact absurd h₄ Sum.inr_ne_inl
        | exact congrArg Sum.inr ((posetCat P).property j c d (Sum.inr_injective h₁)
            (Sum.inr_injective h₂) (Sum.inr_injective h₃) (Sum.inr_injective h₄)
            (Sum.inr_injective h₅))⟩

/-- The suspension of a monotone map. -/
def suspMap (f : P →o Q) : suspCat P ⟶ suspCat Q :=
  ObjectProperty.homMk
    { toFun := Sum.map id (posetMap f).hom.toFun
      map_src := fun j a => by
        rcases j with _ | j <;> rcases a with x | c <;>
          first | rfl | exact congrArg Sum.inr ((posetMap f).hom.map_src j c)
      map_tgt := fun j a => by
        rcases j with _ | j <;> rcases a with x | c <;>
          first | rfl | exact congrArg Sum.inr ((posetMap f).hom.map_tgt j c)
      map_comp := fun j a b h => by
        rcases j with _ | j <;> rcases a with x | c <;> rcases b with y | d <;>
          first
            | rfl
            | exact absurd h Sum.inl_ne_inr
            | exact absurd h Sum.inr_ne_inl
            | exact congrArg Sum.inr ((posetMap f).hom.map_comp j c d (Sum.inr_injective h)) }

/-- The functor that forgets the poset: to the arrow `C_1`. -/
def toArrow (P : Type) [PartialOrder P] : suspCat P ⟶ globe.{0} 2 1 :=
  ObjectProperty.homMk
    { toFun := fun a => ⟨Sum.elim (fun x => ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩)
        (fun _ => ⟨2, Nat.lt_succ_self 2⟩) a⟩
      map_src := fun j a => by
        refine ULift.ext _ _ (Fin.ext ?_)
        rcases j with _ | j <;> rcases a with x | c <;>
          first | (fin_cases x <;> simp [suspCat, suspStr, globe, globeStr]) |
            simp [suspCat, suspStr, globe, globeStr]
      map_tgt := fun j a => by
        refine ULift.ext _ _ (Fin.ext ?_)
        rcases j with _ | j <;> rcases a with x | c <;>
          first | (fin_cases x <;> simp [suspCat, suspStr, globe, globeStr]) |
            simp [suspCat, suspStr, globe, globeStr]
      map_comp := fun j a b h => by
        rcases j with _ | j <;> rcases a with x | c <;> rcases b with y | d <;>
          first
            | exact absurd h Sum.inl_ne_inr
            | exact absurd h Sum.inr_ne_inl
            | (fin_cases x <;> simp_all [suspCat, suspStr, globe, globeStr])
            | simp_all [suspCat, suspStr, globe, globeStr] }

/-- A cell of the suspension of a product from one in each factor over the same cell of `C_1`;
where they lie over different cells the value does not matter. -/
def pairCell : SCell P → SCell Q → SCell (P × Q)
  | .inr c, .inr d => .inr (mkCell (c.1.1, d.1.1) (c.1.2, d.1.2) ⟨c.2, d.2⟩)
  | .inl x, _ => .inl x
  | .inr _, .inl y => .inl y

/-- The suspension of a product is the fibre product over `C_1`. -/
theorem isPullback_prod :
    IsPullback (suspMap (OrderHom.fst (α := P) (β := Q))) (suspMap OrderHom.snd)
      (toArrow P) (toArrow Q) := by
  refine ⟨⟨hom_ext fun w => ?_⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => ?_) (fun s => ?_)
    (fun s => ?_) (fun s m h₁ h₂ => ?_)⟩⟩
  · rcases w with x | c <;> rfl
  · have agree : ∀ z, (∃ x, s.fst.hom.toFun z = .inl x ∧ s.snd.hom.toFun z = .inl x) ∨
        ∃ c d, s.fst.hom.toFun z = .inr c ∧ s.snd.hom.toFun z = .inr d := fun z => by
      have h := congrArg (fun φ : s.pt ⟶ globe.{0} 2 1 => (φ.hom.toFun z).down.val) s.condition
      change ((toArrow P).hom.toFun (s.fst.hom.toFun z)).down.val =
        ((toArrow Q).hom.toFun (s.snd.hom.toFun z)).down.val at h
      rcases hx : s.fst.hom.toFun z with x | c <;> rcases hy : s.snd.hom.toFun z with y | d <;>
        rw [hx, hy] at h
      · exact .inl ⟨x, rfl, congrArg Sum.inl (Fin.ext (Eq.symm h))⟩
      · change x.val = 2 at h
        omega
      · change 2 = y.val at h
        omega
      · exact .inr ⟨c, d, rfl, rfl⟩
    exact ObjectProperty.homMk
      { toFun := fun z => pairCell (s.fst.hom.toFun z) (s.snd.hom.toFun z)
        map_src := fun j z => by
          rw [s.fst.hom.map_src j z, s.snd.hom.map_src j z]
          rcases agree z with ⟨x, hx, hy⟩ | ⟨c, d, hx, hy⟩ <;> rw [hx, hy] <;>
            rcases j with _ | j <;> first | rfl | (rcases j with _ | j <;> rfl)
        map_tgt := fun j z => by
          rw [s.fst.hom.map_tgt j z, s.snd.hom.map_tgt j z]
          rcases agree z with ⟨x, hx, hy⟩ | ⟨c, d, hx, hy⟩ <;> rw [hx, hy] <;>
            rcases j with _ | j <;> first | rfl | (rcases j with _ | j <;> rfl)
        map_comp := fun j z w h => by
          rw [s.fst.hom.map_comp j z w h, s.snd.hom.map_comp j z w h]
          have k₁ := (s.fst.hom.map_tgt j z).symm.trans
            ((congrArg s.fst.hom.toFun h).trans (s.fst.hom.map_src j w))
          have k₂ := (s.snd.hom.map_tgt j z).symm.trans
            ((congrArg s.snd.hom.toFun h).trans (s.snd.hom.map_src j w))
          rcases agree z with ⟨x, hx, hy⟩ | ⟨c, d, hx, hy⟩ <;>
            rcases agree w with ⟨x', hx', hy'⟩ | ⟨c', d', hx', hy'⟩ <;>
            rw [hx, hy, hx', hy'] <;> rw [hx, hx'] at k₁ <;> rw [hy, hy'] at k₂ <;>
            rcases j with _ | j <;>
            first
              | rfl
              | exact absurd k₁ Sum.inl_ne_inr
              | exact absurd k₁ Sum.inr_ne_inl
              | (rcases j with _ | j
                 · have e₁ : c.1.2 = c'.1.1 :=
                     congrArg (fun c : PCell P => c.1.1) (Sum.inr_injective k₁)
                   have e₂ : d.1.2 = d'.1.1 :=
                     congrArg (fun c : PCell Q => c.1.1) (Sum.inr_injective k₂)
                   simp [pairCell, suspCat, suspStr, posetStr, e₁, e₂]
                 · rfl) }
  · refine hom_ext fun z => ?_
    have h := congrArg (fun φ : s.pt ⟶ globe.{0} 2 1 => (φ.hom.toFun z).down.val) s.condition
    change ((toArrow P).hom.toFun (s.fst.hom.toFun z)).down.val =
      ((toArrow Q).hom.toFun (s.snd.hom.toFun z)).down.val at h
    change (suspMap (OrderHom.fst (α := P) (β := Q))).hom.toFun
      (pairCell (s.fst.hom.toFun z) (s.snd.hom.toFun z)) = s.fst.hom.toFun z
    rcases hx : s.fst.hom.toFun z with x | c <;> rcases hy : s.snd.hom.toFun z with y | d <;>
      rw [hx, hy] at h <;> first | rfl | (change 2 = y.val at h; omega)
  · refine hom_ext fun z => ?_
    have h := congrArg (fun φ : s.pt ⟶ globe.{0} 2 1 => (φ.hom.toFun z).down.val) s.condition
    change ((toArrow P).hom.toFun (s.fst.hom.toFun z)).down.val =
      ((toArrow Q).hom.toFun (s.snd.hom.toFun z)).down.val at h
    change (suspMap (OrderHom.snd (α := P) (β := Q))).hom.toFun
      (pairCell (s.fst.hom.toFun z) (s.snd.hom.toFun z)) = s.snd.hom.toFun z
    rcases hx : s.fst.hom.toFun z with x | c <;> rcases hy : s.snd.hom.toFun z with y | d <;>
      rw [hx, hy] at h <;>
      first | rfl | exact congrArg Sum.inl (Fin.ext h) | (change x.val = 2 at h; omega)
  · refine hom_ext fun z => ?_
    have e₁ := congrArg (fun φ : s.pt ⟶ suspCat P => φ.hom.toFun z) h₁
    have e₂ := congrArg (fun φ : s.pt ⟶ suspCat Q => φ.hom.toFun z) h₂
    change (suspMap (OrderHom.fst (α := P) (β := Q))).hom.toFun (m.hom.toFun z) =
      s.fst.hom.toFun z at e₁
    change (suspMap (OrderHom.snd (α := P) (β := Q))).hom.toFun (m.hom.toFun z) =
      s.snd.hom.toFun z at e₂
    refine Eq.trans ?_ (congrArg₂ (pairCell (P := P) (Q := Q)) e₁ e₂)
    rcases m.hom.toFun z with x | ⟨⟨a, b⟩, hab⟩ <;> rfl

/-- The map of the suspension of `[1]` to the cell `C_2`. -/
def chainToCell : suspCat (Fin 2) ⟶ globe.{0} 2 2 :=
  ObjectProperty.homMk
    { toFun := fun a =>
        ⟨Sum.elim (fun x => ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.le_add_left 2 3)⟩)
        (fun c => if c.1.1 = c.1.2 then ⟨2 + c.1.1.val, Nat.add_lt_add_left
            (Nat.lt_succ_of_lt c.1.1.isLt) 2⟩ else ⟨4, Nat.lt_succ_self 4⟩) a⟩
      map_src := by
        rintro (_ | _ | j) (x | ⟨⟨i, k⟩, h⟩) <;> refine ULift.ext _ _ (Fin.ext ?_) <;>
          first
            | (fin_cases x <;> simp [suspCat, suspStr, globe, globeStr])
            | (fin_cases i <;> fin_cases k <;>
                first
                  | exact absurd h (by decide)
                  | simp [suspCat, suspStr, posetStr, globe, globeStr])
      map_tgt := by
        rintro (_ | _ | j) (x | ⟨⟨i, k⟩, h⟩) <;> refine ULift.ext _ _ (Fin.ext ?_) <;>
          first
            | (fin_cases x <;> simp [suspCat, suspStr, globe, globeStr])
            | (fin_cases i <;> fin_cases k <;>
                first
                  | exact absurd h (by decide)
                  | simp [suspCat, suspStr, posetStr, globe, globeStr])
      map_comp := by
        rintro (_ | _ | j) (x | ⟨⟨i, k⟩, h⟩) (y | ⟨⟨i', k'⟩, h'⟩) hab <;>
          first | exact absurd hab Sum.inl_ne_inr | exact absurd hab Sum.inr_ne_inl | skip
        all_goals
          first | (fin_cases x) | (fin_cases i <;> fin_cases k)
        all_goals
          first | (fin_cases y) | (fin_cases i' <;> fin_cases k')
        all_goals
          first
            | exact absurd h (by decide)
            | exact absurd h' (by decide)
            | simp_all [suspCat, suspStr, posetStr, globe, globeStr] }

/-- The map of `C_2` that picks the pair `x ≤ y` of the suspension of a poset. -/
def twoCellMap (x y : P) (h : x ≤ y) : globe.{0} 2 2 ⟶ suspCat P :=
  ObjectProperty.homMk
    { toFun := fun m => match m.down.val with
        | 0 => .inl 0
        | 1 => .inl 1
        | 2 => .inr (mkCell x x le_rfl)
        | 3 => .inr (mkCell y y le_rfl)
        | _ => .inr (mkCell x y h)
      map_src := by
        rintro (_ | _ | j) ⟨m⟩ <;> fin_cases m <;>
          simp [globe, globeStr, suspCat, suspStr, posetStr]
      map_tgt := by
        rintro (_ | _ | j) ⟨m⟩ <;> fin_cases m <;>
          simp [globe, globeStr, suspCat, suspStr, posetStr]
      map_comp := by
        rintro (_ | _ | j) ⟨a⟩ ⟨b⟩ hab <;> fin_cases a <;> fin_cases b <;>
          simp_all [globe, globeStr, suspCat, suspStr, posetStr] }

theorem isCellular_chain : IsCellular 2 (suspCat (Fin 2)) :=
  .of_retract ⟨chainToCell, twoCellMap 0 1 (by decide), hom_ext fun a => by
    rcases a with x | ⟨⟨i, k⟩, h⟩
    · fin_cases x <;> rfl
    · fin_cases i <;> fin_cases k <;> first | exact absurd h (by decide) | rfl⟩ (.cell 2)

theorem isCellular_vert : IsCellular 2 (suspCat (Fin 3)) :=
  .of_retract
    { i := suspMap (Q := Fin 2 × Fin 2)
        ⟨fun i => (⟨(i.val + 1) / 2, by omega⟩, ⟨i.val / 2, by omega⟩), by decide⟩
      r := suspMap ⟨fun x => ⟨x.1.val + x.2.val, by omega⟩, by decide⟩
      retract := hom_ext fun a => by
        rcases a with x | ⟨⟨i, k⟩, h⟩
        · rfl
        · fin_cases i <;> fin_cases k <;> first
            | exact absurd h (by decide)
            | exact congrArg Sum.inr (Subtype.ext (Prod.ext
                (Fin.ext (by simp [posetMap, desc, mkCell]))
                (Fin.ext (by simp [posetMap, desc, mkCell])))) }
    (.of_isPullback 1 isPullback_prod isCellular_chain isCellular_chain)

/-- Two `2`-cells composed vertically, in `Υ_2`. -/
abbrev vert : CellCategory.{0} 2 := ⟨suspCat (Fin 3), isCellular_vert⟩

/-- The `2`-cell from `x` to `y` of the vertical composite. -/
abbrev twoCell (x y : Fin 3) (h : x ≤ y) : cell.{0} (2 : Fin 3) ⟶ vert :=
  ObjectProperty.homMk (twoCellMap x y h)

/-- A cell of `C_2`. -/
abbrev glob (m : Fin 5) : (cell.{0} (2 : Fin 3)).obj.obj.carrier := ⟨m⟩

section Desc

variable {T : CellCategory.{0} 2} (f g : cell.{0} (2 : Fin 3) ⟶ T)

/-- The values of the functor out of the vertical composite given by two `2`-cells. -/
def descFun (a : SCell (Fin 3)) : T.obj.obj.carrier :=
  let F := fun m => f.hom.hom.toFun (glob m)
  let G := fun m => g.hom.hom.toFun (glob m)
  Sum.elim ![F 0, F 1]
    (fun c => ![![F 2, F 4, T.obj.obj.str.comp 1 (F 4) (G 4)], ![F 2, F 3, G 4],
      ![F 2, F 2, G 3]] c.1.1 c.1.2) a

variable {f g}

theorem descFun_src (e₀ : f.hom.hom.toFun (glob 0) = g.hom.hom.toFun (glob 0))
    (e : f.hom.hom.toFun (glob 3) = g.hom.hom.toFun (glob 2)) (j : ℕ) (a : SCell (Fin 3)) :
    descFun f g ((suspStr (Fin 3)).src j a) = T.obj.obj.str.src j (descFun f g a) := by
  have hm : T.obj.obj.str.tgt 1 (f.hom.hom.toFun (glob 4)) =
      T.obj.obj.str.src 1 (g.hom.hom.toFun (glob 4)) :=
    (f.hom.hom.map_tgt 1 (glob 4)).symm.trans (e.trans (g.hom.hom.map_src 1 (glob 4)))
  have hc := (T.obj.obj.str.bdry_comp 1 _ _ hm).1
  rcases j with _ | _ | j
  · rcases a with x | ⟨⟨i, k⟩, h⟩
    · fin_cases x
      exacts [f.hom.hom.map_src 0 (glob 0), f.hom.hom.map_src 0 (glob 1)]
    · fin_cases i <;> fin_cases k <;> first
        | exact absurd h (by decide)
        | exact f.hom.hom.map_src 0 (glob 2)
        | exact f.hom.hom.map_src 0 (glob 3)
        | exact f.hom.hom.map_src 0 (glob 4)
        | exact e₀.trans (g.hom.hom.map_src 0 (glob 3))
        | exact e₀.trans (g.hom.hom.map_src 0 (glob 4))
        | exact (f.hom.hom.map_src 0 (glob 4)).trans
            ((T.obj.obj.str.bdry_low 0 1 _ Nat.one_pos).1.symm.trans
              ((congrArg _ hc.symm).trans (T.obj.obj.str.bdry_low 0 1 _ Nat.one_pos).1))
  · rcases a with x | ⟨⟨i, k⟩, h⟩
    · fin_cases x
      exacts [f.hom.hom.map_src 1 (glob 0), f.hom.hom.map_src 1 (glob 1)]
    · fin_cases i <;> fin_cases k <;> first
        | exact absurd h (by decide)
        | exact f.hom.hom.map_src 1 (glob 2)
        | exact f.hom.hom.map_src 1 (glob 3)
        | exact f.hom.hom.map_src 1 (glob 4)
        | exact g.hom.hom.map_src 1 (glob 3)
        | exact e.trans (g.hom.hom.map_src 1 (glob 4))
        | exact (f.hom.hom.map_src 1 (glob 4)).trans hc.symm
  · rw [T.obj.obj.str.src_of_le _ _ (by omega), (suspStr (Fin 3)).src_of_le _ _ (by omega)]

theorem descFun_tgt
    (e₁ : f.hom.hom.toFun (glob 1) = g.hom.hom.toFun (glob 1))
    (e : f.hom.hom.toFun (glob 3) = g.hom.hom.toFun (glob 2)) (j : ℕ) (a : SCell (Fin 3)) :
    descFun f g ((suspStr (Fin 3)).tgt j a) = T.obj.obj.str.tgt j (descFun f g a) := by
  have hm : T.obj.obj.str.tgt 1 (f.hom.hom.toFun (glob 4)) =
      T.obj.obj.str.src 1 (g.hom.hom.toFun (glob 4)) :=
    (f.hom.hom.map_tgt 1 (glob 4)).symm.trans (e.trans (g.hom.hom.map_src 1 (glob 4)))
  have hc := (T.obj.obj.str.bdry_comp 1 _ _ hm).2
  rcases j with _ | _ | j
  · rcases a with x | ⟨⟨i, k⟩, h⟩
    · fin_cases x
      exacts [f.hom.hom.map_tgt 0 (glob 0), f.hom.hom.map_tgt 0 (glob 1)]
    · fin_cases i <;> fin_cases k <;> first
        | exact absurd h (by decide)
        | exact f.hom.hom.map_tgt 0 (glob 2)
        | exact f.hom.hom.map_tgt 0 (glob 3)
        | exact f.hom.hom.map_tgt 0 (glob 4)
        | exact e₁.trans (g.hom.hom.map_tgt 0 (glob 3))
        | exact e₁.trans (g.hom.hom.map_tgt 0 (glob 4))
        | exact e₁.trans ((g.hom.hom.map_tgt 0 (glob 4)).trans
            ((T.obj.obj.str.bdry_low 0 1 _ Nat.one_pos).2.2.2.symm.trans
              ((congrArg _ hc.symm).trans (T.obj.obj.str.bdry_low 0 1 _ Nat.one_pos).2.2.2)))
  · rcases a with x | ⟨⟨i, k⟩, h⟩
    · fin_cases x
      exacts [f.hom.hom.map_tgt 1 (glob 0), f.hom.hom.map_tgt 1 (glob 1)]
    · fin_cases i <;> fin_cases k <;> first
        | exact absurd h (by decide)
        | exact f.hom.hom.map_tgt 1 (glob 2)
        | exact f.hom.hom.map_tgt 1 (glob 3)
        | exact f.hom.hom.map_tgt 1 (glob 4)
        | exact g.hom.hom.map_tgt 1 (glob 3)
        | exact g.hom.hom.map_tgt 1 (glob 4)
        | exact (g.hom.hom.map_tgt 1 (glob 4)).trans hc.symm
  · rw [T.obj.obj.str.tgt_of_le _ _ (by omega), (suspStr (Fin 3)).tgt_of_le _ _ (by omega)]

/-- The functor out of the vertical composite given by two `2`-cells sharing an arrow. -/
def vertDesc (e₀ : f.hom.hom.toFun (glob 0) = g.hom.hom.toFun (glob 0))
    (e₁ : f.hom.hom.toFun (glob 1) = g.hom.hom.toFun (glob 1))
    (e : f.hom.hom.toFun (glob 3) = g.hom.hom.toFun (glob 2)) : vert ⟶ T :=
  ObjectProperty.homMk <| ObjectProperty.homMk
    { toFun := descFun f g
      map_src := descFun_src e₀ e
      map_tgt := descFun_tgt e₁ e
      map_comp := fun j a b hab => by
        have left : ∀ b, (suspStr (Fin 3)).src j b = a → (suspStr (Fin 3)).comp j a b = b →
            descFun f g ((suspStr (Fin 3)).comp j a b) =
              T.obj.obj.str.comp j (descFun f g a) (descFun f g b) := fun b hs hc => by
          exact (congrArg (descFun f g) hc).trans ((T.obj.obj.str.id_comp j _).symm.trans
            (congrArg (T.obj.obj.str.comp j · _)
              ((descFun_src e₀ e j b).symm.trans (congrArg (descFun f g) hs))))
        have right : ∀ b, (suspStr (Fin 3)).tgt j a = b → (suspStr (Fin 3)).comp j a b = a →
            descFun f g ((suspStr (Fin 3)).comp j a b) =
              T.obj.obj.str.comp j (descFun f g a) (descFun f g b) := fun b hs hc => by
          exact (congrArg (descFun f g) hc).trans ((T.obj.obj.str.comp_id j _).symm.trans
            (congrArg (T.obj.obj.str.comp j _)
              ((descFun_tgt e₁ e j a).symm.trans (congrArg (descFun f g) hs))))
        rcases j with _ | _ | j
        · rcases a with x | c
          · exact left b hab.symm rfl
          · rcases b with y | d
            · exact right _ hab rfl
            · exact absurd (Sum.inl_injective hab) (by decide)
        · rcases a with x | ⟨⟨x, y⟩, hxy⟩
          · rcases b with y | d
            · exact right _ hab rfl
            · exact absurd hab Sum.inl_ne_inr
          · rcases b with w | ⟨⟨y', z⟩, hyz⟩
            · exact absurd hab Sum.inr_ne_inl
            obtain rfl : y = y' :=
              congrArg (fun c : PCell (Fin 3) => c.1.1) (Sum.inr_injective hab)
            by_cases hx : x = y
            · subst hx
              exact left _ rfl ((suspStr (Fin 3)).id_comp 1 (Sum.inr (mkCell x z hyz)))
            by_cases hz : y = z
            · subst hz
              exact right _ rfl ((suspStr (Fin 3)).comp_id 1 (Sum.inr (mkCell x y hxy)))
            obtain ⟨rfl, rfl, rfl⟩ : x = 0 ∧ y = 1 ∧ z = 2 := by
              fin_cases x <;> fin_cases y <;> fin_cases z <;> first
                | exact absurd hxy (by decide)
                | exact absurd hyz (by decide)
                | simp_all
            exact congrArg (descFun f g) (congrArg Sum.inr (posetStr_comp _ _ _ _ _))
        · exact left b (hab.symm.trans ((suspStr (Fin 3)).tgt_of_le _ a (by omega))) (by
            have := ((suspStr (Fin 3)).tgt_of_le (j + 2) a (by omega)).symm.trans
              (hab.trans ((suspStr (Fin 3)).src_of_le _ b (by omega)))
            subst this
            exact (congrArg ((suspStr (Fin 3)).comp (j + 2) · a)
              ((suspStr (Fin 3)).src_of_le (j + 2) a (by omega)).symm).trans
                ((suspStr (Fin 3)).id_comp (j + 2) a)) }

end Desc

/-- A functor out of the vertical composite is determined by its two `2`-cells. -/
theorem hom_ext_vert {T : CellCategory.{0} 2} {f g : vert ⟶ T}
    (h₁ : twoCell 0 1 (by decide) ≫ f = twoCell 0 1 (by decide) ≫ g)
    (h₂ : twoCell 1 2 (by decide) ≫ f = twoCell 1 2 (by decide) ≫ g) : f = g := by
  have a := fun m =>
    congrArg (fun φ : cell.{0} (2 : Fin 3) ⟶ T => φ.hom.hom.toFun (glob m)) h₁
  have b := fun m =>
    congrArg (fun φ : cell.{0} (2 : Fin 3) ⟶ T => φ.hom.hom.toFun (glob m)) h₂
  have c : ∀ φ : vert ⟶ T, φ.hom.hom.toFun (Sum.inr (mkCell 0 2 (by decide))) =
      T.obj.obj.str.comp 1 (φ.hom.hom.toFun (Sum.inr (mkCell 0 1 (by decide))))
        (φ.hom.hom.toFun (Sum.inr (mkCell 1 2 (by decide)))) := fun φ =>
    (congrArg φ.hom.hom.toFun (congrArg Sum.inr (posetStr_comp (0 : Fin 3) 1 2 _ _).symm)).trans
      (φ.hom.hom.map_comp 1 (Sum.inr (mkCell 0 1 (by decide))) (Sum.inr (mkCell 1 2 (by decide)))
        rfl)
  refine ObjectProperty.hom_ext _ (hom_ext fun z => ?_)
  rcases z with x | ⟨⟨i, k⟩, h⟩
  · fin_cases x
    exacts [a 0, a 1]
  · fin_cases i <;> fin_cases k
    all_goals first
      | exact absurd h (by decide)
      | exact a 2
      | exact a 3
      | exact a 4
      | exact b 3
      | exact b 4
      | exact (c f).trans ((congrArg₂ _ (a 4) (b 4)).trans (c g).symm)

/-- A map out of `C_1` or `C_2` in `Υ_2` is determined on the cells. -/
theorem hom_ext_cell {k : Fin 3} {X : CellCategory.{0} 2} {f g : cell.{0} k ⟶ X}
    (h : ∀ m, f.hom.hom.toFun ⟨m⟩ = g.hom.hom.toFun ⟨m⟩) : f = g :=
  ObjectProperty.hom_ext _ (hom_ext fun ⟨m⟩ => h m)

/-- The vertical composite is two copies of `C_2` glued along `C_1`. -/
theorem isPushout_vert (h : (1 : Fin 3) < 2) :
    IsPushout (face.{0} (n := 2) h 1) (face h 0) (twoCell 0 1 (by decide))
      (twoCell 1 2 (by decide)) := by
  refine ⟨⟨hom_ext_cell fun m => by fin_cases m <;> rfl⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun s => vertDesc (f := s.inl) (g := s.inr) ?_ ?_ ?_) (fun s => ?_) (fun s => ?_)
    (fun s m h₁ h₂ => ?_)⟩⟩
  · exact congrArg (fun φ => φ.hom.hom.toFun ⟨⟨0, by decide⟩⟩) s.condition
  · exact congrArg (fun φ => φ.hom.hom.toFun ⟨⟨1, by decide⟩⟩) s.condition
  · exact congrArg (fun φ => φ.hom.hom.toFun ⟨⟨2, by decide⟩⟩) s.condition
  · exact hom_ext_cell fun m => by fin_cases m <;> rfl
  · refine hom_ext_cell fun m => ?_
    fin_cases m
    exacts [congrArg (fun φ => φ.hom.hom.toFun ⟨⟨0, by decide⟩⟩) s.condition,
      congrArg (fun φ => φ.hom.hom.toFun ⟨⟨1, by decide⟩⟩) s.condition,
      congrArg (fun φ => φ.hom.hom.toFun ⟨⟨2, by decide⟩⟩) s.condition, rfl, rfl]
  · refine hom_ext_vert (h₁.trans (hom_ext_cell fun m => by fin_cases m <;> rfl))
      (h₂.trans (hom_ext_cell fun m => ?_))
    fin_cases m
    exacts [(congrArg (fun φ => φ.hom.hom.toFun ⟨⟨0, by decide⟩⟩) s.condition).symm,
      (congrArg (fun φ => φ.hom.hom.toFun ⟨⟨1, by decide⟩⟩) s.condition).symm,
      (congrArg (fun φ => φ.hom.hom.toFun ⟨⟨2, by decide⟩⟩) s.condition).symm, rfl, rfl]

end CategoryTheory.CellsTwo

end
