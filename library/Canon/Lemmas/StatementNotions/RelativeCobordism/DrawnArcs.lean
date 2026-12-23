/-
The arcs of a framed tangle drawn by a diagram join the ends which the diagram joins.
-/
import Canon.Lemmas.FurtherTheory.Kirby.ArcLabels
import Canon.Lemmas.Tangle.Coloured.Classes
import Canon.Lemmas.StatementNotions.RelativeCobordism.DrawsClass

/-!
# The ends joined by a drawn tangle

The colours which the arcs of a drawn framed tangle give to its ends are the labels of the ends of
the diagram.

## Main results

* `TangleB.FT.admits_braid_iff`: a crossing of bundles exchanges the colours of the bundles.
* `StatementNotions.DrawsClass.admits_iff`: the colours of the ends of a drawn class.
-/

open CategoryTheory MonoidalCategory

namespace TangleB.FT

variable {S : Type*} {u v w u' v' : List Bool} {α β : List S}

theorem admits_comp_iff (F : of u ⟶ of v) (G : of v ⟶ of w) :
    FramedHom.Admits (F ≫ G) α β ↔ ∃ γ, FramedHom.Admits F α γ ∧ FramedHom.Admits G γ β :=
  FramedHom.stacking.admits_comp_iff F G

theorem admits_tensor_iff (F : of u ⟶ of v) (G : of u' ⟶ of v') :
    FramedHom.Admits (F ⊗ₘ G) α β ↔ ∃ α₁ α₂ β₁ β₂, α = α₁ ++ α₂ ∧ β = β₁ ++ β₂ ∧
      FramedHom.Admits F α₁ β₁ ∧ FramedHom.Admits G α₂ β₂ :=
  FramedHom.stacking.admits_tensor_iff F G

theorem admits_eqToHom_comp_iff (h : u = v) (F : of v ⟶ of w) :
    FramedHom.Admits ((eqToHom h : of u ⟶ of v) ≫ F) α β ↔ FramedHom.Admits F α β := by
  subst h
  exact iff_of_eq (congrArg (fun G : of u ⟶ of w => FramedHom.Admits G α β) (Category.id_comp F))

theorem admits_comp_eqToHom_iff (F : of u ⟶ of v) (h : v = w) :
    FramedHom.Admits (F ≫ (eqToHom h : of v ⟶ of w)) α β ↔ FramedHom.Admits F α β := by
  subst h
  exact iff_of_eq (congrArg (fun G : of u ⟶ of v => FramedHom.Admits G α β) (Category.comp_id F))

variable [Nonempty S]

theorem admits_eqToHom_iff (h : v = w) :
    FramedHom.Admits (eqToHom h : of v ⟶ of w) α β ↔ α = β ∧ α.length = v.length := by
  subst h
  exact FramedHom.admits_strands_iff v

theorem admits_whiskerLeft_iff (w : List Bool) (F : of u ⟶ of v) :
    FramedHom.Admits (of w ◁ F) α β ↔ ∃ γ α' β', γ.length = w.length ∧ α = γ ++ α' ∧
      β = γ ++ β' ∧ FramedHom.Admits F α' β' := by
  refine (FramedHom.stacking.admits_tensor_iff (FramedHom.strands w) F).trans ?_
  simp only [FramedHom.admits_strands_iff]
  exact ⟨fun ⟨γ, α', _, β', h, h', ⟨e, hl⟩, hF⟩ => ⟨γ, α', β', hl, h, e ▸ h', hF⟩,
    fun ⟨γ, α', β', hl, h, h', hF⟩ => ⟨γ, α', γ, β', h, h', ⟨rfl, hl⟩, hF⟩⟩

theorem admits_whiskerRight_iff (F : of u ⟶ of v) (w : List Bool) :
    FramedHom.Admits (F ▷ of w) α β ↔ ∃ α' β' γ, γ.length = w.length ∧ α = α' ++ γ ∧
      β = β' ++ γ ∧ FramedHom.Admits F α' β' := by
  refine (FramedHom.stacking.admits_tensor_iff F (FramedHom.strands w)).trans ?_
  simp only [FramedHom.admits_strands_iff]
  exact ⟨fun ⟨α', γ, β', _, h, h', hF, e, hl⟩ => ⟨α', β', γ, hl, h, e ▸ h', hF⟩,
    fun ⟨α', β', γ, hl, h, h', hF⟩ => ⟨α', γ, β', γ, h, h', hF, rfl, hl⟩⟩

/-- A strand which crosses a bundle takes its colour along. -/
theorem admits_strandBraid_iff (p s : Bool) : ∀ (w : List Bool) {α β : List S},
    FramedHom.Admits (strandBraid p s w) α β ↔
      ∃ c x, x.length = w.length ∧ α = c :: x ∧ β = x ++ [c]
  | [], α, β => by
    refine ((admits_comp_eqToHom_iff _ rfl).trans
      (admits_eqToHom_iff (List.append_nil [s]))).trans ?_
    constructor
    · rintro ⟨rfl, h⟩
      obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 h
      exact ⟨c, [], rfl, rfl, rfl⟩
    · rintro ⟨c, x, h, rfl, rfl⟩
      obtain rfl := List.eq_nil_of_length_eq_zero h
      exact ⟨rfl, rfl⟩
  | t :: w, α, β => by
    have hx : ∀ {γ δ : List S}, FramedHom.Admits (FramedHom.crossing p s t) γ δ ↔
        ∃ x y, γ = [x, y] ∧ δ = [y, x] := RibbonCat.admits_genClass_iff (.box (p, s, t))
    refine (admits_eqToHom_comp_iff (List.append_assoc [s] [t] w).symm _).trans
      ((admits_comp_iff _ _).trans ((exists_congr fun γ => and_congr (admits_whiskerRight_iff _ w)
        ((admits_eqToHom_comp_iff (List.append_assoc [t] [s] w) _).trans
          ((admits_comp_eqToHom_iff _ (List.append_assoc [t] w [s]).symm).trans
            (admits_whiskerLeft_iff [t] _)))).trans ?_))
    simp only [admits_strandBraid_iff p s w, hx]
    constructor
    · rintro ⟨_, ⟨_, _, x, hl, rfl, rfl, c, d, rfl, rfl⟩, e, _, _, he, h, rfl, c', y, hy, rfl, rfl⟩
      obtain ⟨e, rfl⟩ := List.length_eq_one_iff.1 he
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨c, d :: x, by simp [hl], rfl, rfl⟩
    · rintro ⟨c, x, h, rfl, rfl⟩
      obtain ⟨d, x, rfl⟩ := List.exists_cons_of_length_eq_add_one h
      have hl : x.length = w.length := Nat.succ.inj h
      exact ⟨d :: c :: x, ⟨[c, d], [d, c], x, hl, rfl, rfl, c, d, rfl, rfl⟩,
        [d], c :: x, x ++ [c], rfl, rfl, rfl, c, x, hl, rfl, rfl⟩

/-- **A crossing of bundles exchanges the colours of the bundles.** -/
theorem admits_braid_iff (p : Bool) : ∀ (v w : List Bool) {α β : List S},
    FramedHom.Admits (braid p v w) α β ↔
      ∃ x y, x.length = v.length ∧ y.length = w.length ∧ α = x ++ y ∧ β = y ++ x
  | [], w, α, β => by
    refine ((admits_comp_eqToHom_iff _ (List.append_nil w).symm).trans
      (admits_eqToHom_iff rfl)).trans ?_
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨[], α, rfl, h, rfl, (List.append_nil α).symm⟩
    · rintro ⟨x, y, hx, hy, rfl, rfl⟩
      obtain rfl := List.eq_nil_of_length_eq_zero hx
      exact ⟨(List.append_nil y).symm, hy⟩
  | s :: v, w, α, β => by
    refine (admits_eqToHom_comp_iff (List.append_assoc [s] v w) _).trans
      ((admits_comp_iff _ _).trans ((exists_congr fun γ => and_congr
        (admits_whiskerLeft_iff [s] (braid p v w))
        ((admits_eqToHom_comp_iff (List.append_assoc [s] w v).symm _).trans
          ((admits_comp_eqToHom_iff _ (List.append_assoc w [s] v)).trans
            (admits_whiskerRight_iff (strandBraid p s w) v)))).trans ?_))
    simp only [admits_braid_iff p v w, admits_strandBraid_iff]
    constructor
    · rintro ⟨_, ⟨e, _, _, he, rfl, rfl, x, y, hx, hy, rfl, rfl⟩, _, _, z, hz, h, rfl, c, y', hy',
        rfl, rfl⟩
      obtain ⟨e, rfl⟩ := List.length_eq_one_iff.1 he
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨rfl, rfl⟩ := List.append_inj h (hy.trans hy'.symm)
      exact ⟨e :: x, y, by simp [hx], hy, rfl, by simp⟩
    · rintro ⟨x, y, hx, hy, rfl, rfl⟩
      obtain ⟨c, x, rfl⟩ := List.exists_cons_of_length_eq_add_one hx
      have hl : x.length = v.length := Nat.succ.inj hx
      exact ⟨c :: (y ++ x), ⟨[c], x ++ y, y ++ x, rfl, rfl, rfl, x, y, hl, hy, rfl, rfl⟩,
        c :: y, y ++ [c], x, hl, rfl, by simp, c, y, hy, rfl, rfl⟩

end TangleB.FT

namespace StatementNotions

open TangleB Kirby FurtherTheory.KirbyArcs

variable {α : Type*} {a b : ℕ} {D : KirbyDiagram a b} {v w : FT} {F : v ⟶ w}

/-- An undotted circle round some strands keeps their labels, as the dotted one does. -/
theorem arcLabels_meridianCircle [Nonempty α] (n : ℕ) (x y : List α) :
    arcLabels (KirbyDiagram.meridianCircle n) x y ↔ x = y ∧ x.length = n := by
  constructor
  · rintro ⟨z, ⟨z', h₁, h₂⟩, h₃⟩
    rw [arcLabels_comp_strands, arcLabels_strands_comp] at h₁
    rw [arcLabels_comp_strands] at h₂ h₃
    obtain ⟨_, x', _, _, rfl, rfl, ⟨rfl, c, rfl⟩, rfl, hx⟩ := h₁
    obtain ⟨u, v, _, _, e, rfl, ⟨rfl, hu⟩, _, ⟨p, q, hp, hq, rfl, rfl⟩,
      r, t, hr, ht, e', rfl⟩ := h₂
    obtain ⟨_, y', _, _, e'', rfl, ⟨rfl, d, rfl⟩, rfl, hy⟩ := h₃
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.1 hu
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 hp
    obtain ⟨rfl, rfl⟩ := List.append_inj e' (hq.trans hr.symm)
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at e e''
    exact ⟨e.2.2.trans e''.2.2, hx⟩
  · rintro ⟨rfl, h⟩
    let c : α := Classical.arbitrary α
    refine ⟨[c, c] ++ x, ⟨[c, c] ++ x, ?_, ?_⟩, ?_⟩
    · rw [arcLabels_comp_strands, arcLabels_strands_comp]
      exact ⟨[], x, [c, c], x, rfl, rfl, ⟨rfl, c, rfl⟩, rfl, h⟩
    · rw [arcLabels_comp_strands]
      exact ⟨[c], [c] ++ x, [c], [c] ++ x, rfl, rfl, ⟨rfl, rfl⟩, x ++ [c],
        ⟨[c], x, rfl, h, rfl, rfl⟩, x, [c], h, rfl, rfl, rfl⟩
    · rw [arcLabels_comp_strands]
      exact ⟨[c, c], x, [], x, rfl, rfl, ⟨rfl, c, rfl⟩, rfl, h⟩

/-- **The colours of the ends of a drawn class** are the labels of the ends of the diagram. -/
theorem DrawsClass.admits_iff [Nonempty α] (h : DrawsClass D F) {x y : List α} :
    FramedHom.Admits F x y ↔ arcLabels D x y := by
  induction h generalizing x y with
  | id v => exact FramedHom.admits_strands_iff v
  | comp _ _ ih ih' =>
    exact (FT.admits_comp_iff _ _).trans (exists_congr fun z => and_congr ih ih')
  | tensor _ _ ih ih' =>
    refine (FT.admits_tensor_iff _ _).trans ?_
    simp only [ih, ih']
    rfl
  | crossing v w => exact FT.admits_braid_iff true v w
  | crossingInv v w =>
    refine (FT.admits_braid_iff false w v).trans ?_
    exact ⟨fun ⟨p, q, hp, hq, e, e'⟩ => ⟨q, p, hq, hp, e, e'⟩,
      fun ⟨p, q, hp, hq, e, e'⟩ => ⟨q, p, hq, hp, e, e'⟩⟩
  | cup s =>
    refine (RibbonCat.admits_genClass_iff (.cup s)).trans ?_
    exact ⟨fun ⟨c, e, e'⟩ => ⟨e, c, e'⟩, fun ⟨e, c, e'⟩ => ⟨c, e, e'⟩⟩
  | cap s =>
    refine (RibbonCat.admits_genClass_iff (.cap s)).trans ?_
    exact ⟨fun ⟨c, e, e'⟩ => ⟨e', c, e⟩, fun ⟨e, c, e'⟩ => ⟨c, e', e⟩⟩
  | ring _ ih => exact ih.trans (arcLabels_meridianCircle _ x y)

end StatementNotions
