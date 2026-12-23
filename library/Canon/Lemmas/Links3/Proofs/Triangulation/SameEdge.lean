import Canon.Lemmas.NormalSurfaces.OrbitCount.Cells
import Canon.Published3.Triangulation.GluingEdge

/-!
# Edges of a glued space named by oriented edges of tetrahedra

The count of the components of a normal surface by orbits names an edge of the glued space by a
tetrahedron and two corners.  Two such names stand for the same edge, `SameEdge`, exactly when the
edges of the tetrahedra form one edge of the glued space.

## Main results

* `Published3.Links.SameEdge.sameEdge_iff`: the relation is equality in `Published3.GluingEdge`.
-/

open TuraevViro NormalSurfaces.OrbitCount Relation

namespace Published3.Links.SameEdge

variable {n : ℕ} {G : PartialGluing n}

/-- The oriented edge of a tetrahedron, run through the other way. -/
def reverse (e : Edge n) : Edge n := (e.1, e.2.2, e.2.1)

/-- The gluings carry reversed edges to reversed edges. -/
theorem eqvGen_reverse {e e' : Edge n} (h : EqvGen (EdgeGlued G) e e') :
    EqvGen (EdgeGlued G) (reverse e) (reverse e') := by
  induction h with
  | rel _ _ h =>
    obtain ⟨a, f, σ, hp, hb, hc, rfl⟩ := h
    exact .rel _ _ ⟨a, f, σ, hp, hc, hb, rfl⟩
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- The relation is symmetric. -/
theorem symm {e e' : Edge n} (h : SameEdge G e e') : SameEdge G e' e :=
  h.imp (.symm _ _) fun h => .symm _ _ (eqvGen_reverse h)

/-- The relation is transitive. -/
theorem trans {e e' e'' : Edge n} (h : SameEdge G e e') (h' : SameEdge G e' e'') :
    SameEdge G e e'' := by
  rcases h with h | h <;> rcases h' with h' | h'
  · exact Or.inl (.trans _ _ _ h h')
  · exact Or.inr (.trans _ _ _ h h')
  · exact Or.inr (.trans _ _ _ h (eqvGen_reverse h'))
  · exact Or.inl (.trans _ _ _ h (eqvGen_reverse h'))

open Classical in
/-- The edge of the glued space that an oriented edge of a tetrahedron names. -/
noncomputable def name (G : PartialGluing n) (e : Edge n) : Option (GluingEdge G) :=
  if h : e.2.1 ≠ e.2.2 then some (Quot.mk _ (e.1, tetrahedronEdge e.2.1 e.2.2 h)) else none

/-- Glued edges name one edge of the glued space. -/
theorem name_eq {e e' : Edge n} (h : EqvGen (EdgeGlued G) e e') : name G e = name G e' := by
  induction h with
  | rel e _ h =>
    obtain ⟨a, f, σ, hp, hb, hc, rfl⟩ := h
    by_cases hne : e.2.1 ≠ e.2.2
    · rw [name, name, dif_pos hne, dif_pos (σ.injective.ne hne)]
      exact congrArg some
        (Quot.sound ⟨a, f, σ, hp, fun h => (Sym2.mem_iff.1 h).elim hb hc, rfl, rfl⟩)
    · rw [name, name, dif_neg hne, dif_neg fun h => hne fun h' => h (congrArg σ h')]
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Edges of tetrahedra that the gluings identify have names that stand for the same edge. -/
theorem sameEdge_of_eqvGen {x y : Fin n × TetrahedronEdge} (h : EqvGen (GluesEdge G) x y) :
    ∀ b c b' c', x.2.1 = s(b, c) → y.2.1 = s(b', c') → SameEdge G (x.1, b, c) (y.1, b', c') := by
  have key : ∀ (t : Fin n) (b c b' c' : Fin 4), s(b, c) = s(b', c') →
      SameEdge G (t, b, c) (t, b', c') := fun t b c b' c' h => by
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Or.inl (.refl _), Or.inr (.refl _)]
  induction h with
  | rel x y h =>
    intro b c b' c' hx hy
    obtain ⟨a, f, σ, hp, ha, hf, hs⟩ := h
    rw [hx, Sym2.mem_iff, not_or] at ha
    rw [hx, hy, Sym2.map_mk] at hs
    exact trans (Or.inl (.rel _ _ ⟨a, f, σ, hp, ha.1, ha.2, by rw [hf]⟩)) (key y.1 _ _ _ _ hs)
  | refl x => exact fun b c b' c' hx hy => key x.1 _ _ _ _ (hx.symm.trans hy)
  | symm _ _ _ ih => exact fun b c b' c' hx hy => symm (ih b' c' b c hy hx)
  | trans _ y _ _ _ ih ih' =>
    intro b c b' c' hx hz
    obtain ⟨t, ⟨s, hs⟩⟩ := y
    induction s using Sym2.ind with
    | _ k l => exact trans (ih b c k l hx rfl) (ih' k l b' c' rfl hz)

/-- **Edges of the glued space.** Two oriented edges of tetrahedra stand for the same edge, in
either direction, exactly when they form the same edge of the glued space. -/
theorem sameEdge_iff {t t' : Fin n} {b c b' c' : Fin 4} (h : b ≠ c) (h' : b' ≠ c') :
    SameEdge G (t, b, c) (t', b', c') ↔
      (Quot.mk _ (t, tetrahedronEdge b c h) : GluingEdge G) =
        Quot.mk _ (t', tetrahedronEdge b' c' h') := by
  refine ⟨fun hs => ?_, fun hs => sameEdge_of_eqvGen (Quot.eqvGen_exact hs) _ _ _ _ rfl rfl⟩
  rcases hs with hs | hs
  · have hn := name_eq hs
    rw [name, name, dif_pos h, dif_pos h'] at hn
    exact Option.some.inj hn
  · have hn := name_eq hs
    rw [name, name, dif_pos h, dif_pos h'.symm] at hn
    exact (Option.some.inj hn).trans
      (congrArg (fun s => Quot.mk _ (t', s)) (Subtype.ext Sym2.eq_swap))

end Published3.Links.SameEdge
