import Canon.Tangle.Category
import Canon.Lemmas.Tangle.EndInvariants
import Canon.Lemmas.Tangle.FramedIsotopy

/-!
# Classes of framed tangles and their members

The class `TangleB.FramedHom.mk T h` of a framed tangle from a sign word `v` to a sign word `w`
and the relation `f.IsClassOf T`: every class has a member, two framed tangles with the same
numbers of components have the same class exactly when they are isotopic with free ends, and
the members of one class have the same numbers of components.
-/

namespace TangleB

namespace FramedHom

variable {v w : List Bool} {a c : ℕ}

/-- Framed tangles that are isotopic with free ends have the same class. -/
theorem mk_eq_mk_of_freeEndIsotopic {T T' : FramedTangleB a c} (h : T.HasEnds v w)
    (h' : T'.HasEnds v w) (hT : T.FreeEndIsotopic T') : mk T h = mk T' h' :=
  Quot.sound ⟨a, c, T, T', rfl, rfl, hT⟩

/-- Every class of framed tangles is the class of a framed tangle. -/
theorem exists_isClassOf (f : FramedHom v w) :
    ∃ (a c : ℕ) (T : FramedTangleB a c), f.IsClassOf T := by
  obtain ⟨S, rfl⟩ := Quot.exists_rep f
  exact ⟨S.1.1, S.1.2.1, S.1.2.2, S.2, rfl⟩

/-- A framed tangle is a member of its own class. -/
theorem isClassOf_mk (T : FramedTangleB a c) (h : T.HasEnds v w) : (mk T h).IsClassOf T :=
  ⟨h, rfl⟩

/-- Two classes with a common member are equal. -/
theorem IsClassOf.eq {f g : FramedHom v w} {T : FramedTangleB a c} (hf : f.IsClassOf T)
    (hg : g.IsClassOf T) : f = g := by
  obtain ⟨h, rfl⟩ := hf
  obtain ⟨h', rfl⟩ := hg
  rfl

/-- A framed tangle that is isotopic with free ends to a member of a class is a member of
it. -/
theorem IsClassOf.of_freeEndIsotopic {f : FramedHom v w} {T T' : FramedTangleB a c}
    (hf : f.IsClassOf T) (hT : T.FreeEndIsotopic T') : f.IsClassOf T' := by
  obtain ⟨h, rfl⟩ := hf
  have h' : T'.HasEnds v w := ⟨hT.botWord_eq.symm.trans h.1, hT.topWord_eq.symm.trans h.2⟩
  exact ⟨h', mk_eq_mk_of_freeEndIsotopic h h' hT⟩

/-- Framed tangles with the same class have the same numbers of interval and circle
components. -/
theorem mk_components {a' c' : ℕ} {T : FramedTangleB a c} {T' : FramedTangleB a' c'}
    (h : T.HasEnds v w) (h' : T'.HasEnds v w) (e : mk T h = mk T' h') : a = a' ∧ c = c' := by
  have key : ∀ S S' : {S : Σ a c : ℕ, FramedTangleB a c // S.2.2.HasEnds v w},
      (∃ (a c : ℕ) (T T' : FramedTangleB a c), S.1 = ⟨a, c, T⟩ ∧ S'.1 = ⟨a, c, T'⟩ ∧
        T.FreeEndIsotopic T') → (S.1.1, S.1.2.1) = (S'.1.1, S'.1.2.1) := by
    rintro ⟨_, _⟩ ⟨_, _⟩ ⟨a, c, T, T', rfl, rfl, -⟩
    rfl
  have := congrArg (Quot.lift
    (fun S : {S : Σ a c : ℕ, FramedTangleB a c // S.2.2.HasEnds v w} => (S.1.1, S.1.2.1)) key) e
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

/-- Two framed tangles with the same numbers of components have the same class exactly when
they are isotopic with free ends. -/
theorem mk_eq_mk_iff {T T' : FramedTangleB a c} (h : T.HasEnds v w) (h' : T'.HasEnds v w) :
    mk T h = mk T' h' ↔ T.FreeEndIsotopic T' := by
  refine ⟨fun e => ?_, mk_eq_mk_of_freeEndIsotopic h h'⟩
  have key : ∀ S S' : {S : Σ a c : ℕ, FramedTangleB a c // S.2.2.HasEnds v w},
      Relation.EqvGen (fun S S' : {S : Σ a c : ℕ, FramedTangleB a c // S.2.2.HasEnds v w} =>
        ∃ (a c : ℕ) (T T' : FramedTangleB a c), S.1 = ⟨a, c, T⟩ ∧ S'.1 = ⟨a, c, T'⟩ ∧
          T.FreeEndIsotopic T') S S' →
      ∃ (a c : ℕ) (T T' : FramedTangleB a c), S.1 = ⟨a, c, T⟩ ∧ S'.1 = ⟨a, c, T'⟩ ∧
        T.FreeEndIsotopic T' := by
    intro S S' hSS
    induction hSS with
    | rel S S' h => exact h
    | refl S =>
      exact ⟨S.1.1, S.1.2.1, S.1.2.2, S.1.2.2, rfl, rfl,
        FramedTangleB.freeEndIsotopic_equivalence.refl _⟩
    | symm S S' _ ih =>
      obtain ⟨a, c, T, T', h₁, h₂, hT⟩ := ih
      exact ⟨a, c, T', T, h₂, h₁, FramedTangleB.freeEndIsotopic_equivalence.symm hT⟩
    | trans S S' S'' _ _ ih ih' =>
      obtain ⟨a, c, T, T', h₁, h₂, hT⟩ := ih
      obtain ⟨a', c', T₁, T'', h₃, h₄, hT'⟩ := ih'
      rw [h₂] at h₃
      obtain ⟨rfl, h₃⟩ := Sigma.mk.inj_iff.1 h₃
      obtain ⟨rfl, h₃⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h₃)
      obtain rfl := eq_of_heq h₃
      exact ⟨a, c, T, T'', h₁, h₄, FramedTangleB.freeEndIsotopic_equivalence.trans hT hT'⟩
  obtain ⟨a', c', T₁, T₂, h₁, h₂, hT⟩ := key _ _ (Quot.eqvGen_exact e)
  obtain ⟨rfl, h₁⟩ := Sigma.mk.inj_iff.1 h₁
  obtain ⟨rfl, h₁⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h₁)
  obtain rfl := eq_of_heq h₁
  obtain ⟨-, h₂⟩ := Sigma.mk.inj_iff.1 h₂
  obtain ⟨-, h₂⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h₂)
  obtain rfl := eq_of_heq h₂
  exact hT

/-- Two members of one class with the same numbers of components are isotopic with free
ends. -/
theorem IsClassOf.freeEndIsotopic {f : FramedHom v w} {T T' : FramedTangleB a c}
    (hf : f.IsClassOf T) (hf' : f.IsClassOf T') : T.FreeEndIsotopic T' := by
  obtain ⟨h, rfl⟩ := hf
  obtain ⟨h', e⟩ := hf'
  exact (mk_eq_mk_iff h h').1 e

/-- Two members of one class have the same numbers of interval and circle components. -/
theorem IsClassOf.components {f : FramedHom v w} {a' c' : ℕ} {T : FramedTangleB a c}
    {T' : FramedTangleB a' c'} (hf : f.IsClassOf T) (hf' : f.IsClassOf T') :
    a = a' ∧ c = c' := by
  obtain ⟨h, rfl⟩ := hf
  obtain ⟨h', e⟩ := hf'
  exact mk_components h h' e

end FramedHom

end TangleB
