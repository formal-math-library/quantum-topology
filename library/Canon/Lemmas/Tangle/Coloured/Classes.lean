import Canon.Lemmas.Tangle.Coloured.Elementary
import Canon.Lemmas.Tangle.Coloured.Tensor
import Canon.Lemmas.Tangle.Ribbon.Stacking

/-!
# The colours admitted by a class of framed tangles

A class of framed tangles admits a list of colours on its lower line and a list of colours on its
upper line when the strings of a member can be coloured accordingly
(`TangleB.FramedHom.Admits`); this does not depend on the member. For a stacking of classes:

* a composite admits the composites of the colours admitted by its factors
  (`TangleB.FramedHom.Stacking.admits_comp_iff`), and for a composite without closed components
  the colours on the middle line are determined by those on the outer lines
  (`admits_comp_mid_unique`);
* a tensor product admits the concatenations (`admits_tensor_iff`);
* vertical strands admit equal colours below and above, a crossing exchanges two colours, a cup
  and a cap have one colour (`TangleB.FramedHom.admits_strands_iff`,
  `TangleB.RibbonCat.admits_genClass_iff`), and the class of a slab admits the colours that agree
  on the passive strands and are admitted by its generator (`admits_slabClass_iff`).
-/

namespace TangleB

open Autonomous.WordCat RibbonCat

variable {S : Type*} {u v w z : List Bool}

namespace FramedHom

/-- A class of framed tangles admits a list of colours on the lower line and a list of colours
on the upper line when some member of the class admits them. -/
def Admits (f : FramedHom v w) (α β : List S) : Prop :=
  ∃ (a c : ℕ) (T : FramedTangleB a c), f.IsClassOf T ∧ T.toTangleB.Admits α β

/-- A class admits the colours that any one of its members admits. -/
theorem IsClassOf.admits_iff {f : FramedHom v w} {a c : ℕ} {T : FramedTangleB a c}
    (h : f.IsClassOf T) {α β : List S} : f.Admits α β ↔ T.toTangleB.Admits α β := by
  constructor
  · rintro ⟨a', c', T', h', hT'⟩
    obtain ⟨rfl, rfl⟩ := h.components h'
    exact (h'.freeEndIsotopic h).toTangleB.admits_iff.1 hT'
  · exact fun hT => ⟨a, c, T, h, hT⟩

/-- The colours admitted by a class may be changed along a map. -/
theorem Admits.map {S' : Type*} {f : FramedHom v w} {α β : List S} (h : f.Admits α β)
    (g : S → S') : f.Admits (α.map g) (β.map g) := by
  obtain ⟨a, c, T, hT, hA⟩ := h
  exact ⟨a, c, T, hT, hA.map g⟩

/-- The lists of colours admitted by a class have the lengths of its sign words. -/
theorem Admits.length_eq {f : FramedHom v w} {α β : List S} (h : f.Admits α β) :
    α.length = v.length ∧ β.length = w.length := by
  obtain ⟨a, c, T, ⟨hE, -⟩, hA⟩ := h
  have hl := hA.length_eq
  exact ⟨hl.1.trans (congrArg List.length hE.1), hl.2.trans (congrArg List.length hE.2)⟩

/-- A class of framed tangles has no closed components when some member, hence every member,
has none. -/
def NoCircles (f : FramedHom v w) : Prop :=
  ∃ (a : ℕ) (T : FramedTangleB a 0), f.IsClassOf T

/-- Vertical strands admit exactly the same colours on the two lines. -/
theorem admits_strands_iff [Nonempty S] (w : List Bool) {α β : List S} :
    (strands w).Admits α β ↔ α = β ∧ α.length = w.length :=
  (isClassOf_mk _ _).admits_iff.trans (TangleB.admits_strands_iff w)

namespace Stacking

variable (G : Stacking)

/-- A composite of classes admits the composites of the colours admitted by its factors. -/
theorem admits_comp_iff (f : FramedHom u v) (g : FramedHom v w) {α γ : List S} :
    (G.comp f g).Admits α γ ↔ ∃ β, f.Admits α β ∧ g.Admits β γ := by
  obtain ⟨a₁, c₁, a₂, c₂, a, c, S₀, T₀, U₀, hS, hT, hU, hP⟩ := (G.isComp_iff f g _).2 rfl
  rw [hU.admits_iff, hP.1.admits_iff]
  exact exists_congr fun β => and_congr hS.admits_iff.symm hT.admits_iff.symm

/-- The factors of a composite without closed components have no closed components. -/
theorem noCircles_comp {f : FramedHom u v} {g : FramedHom v w} (h : (G.comp f g).NoCircles) :
    f.NoCircles ∧ g.NoCircles := by
  obtain ⟨a₁, c₁, a₂, c₂, a, c, S₀, T₀, U₀, hS, hT, hU, hP⟩ := (G.isComp_iff f g _).2 rfl
  obtain ⟨a', T', hT'⟩ := h
  obtain ⟨rfl, rfl⟩ := hT'.components hU
  obtain ⟨rfl, rfl⟩ := hP.1.circles_eq_zero
  exact ⟨⟨_, S₀, hS⟩, ⟨_, T₀, hT⟩⟩

/-- For a composite without closed components, the colours on the middle line are determined by
the colours on the outer lines. -/
theorem admits_comp_mid_unique {f : FramedHom u v} {g : FramedHom v w}
    (h : (G.comp f g).NoCircles) {α γ β β' : List S} (h₁ : f.Admits α β) (h₂ : g.Admits β γ)
    (h₁' : f.Admits α β') (h₂' : g.Admits β' γ) : β = β' := by
  obtain ⟨a₁, c₁, a₂, c₂, a, c, S₀, T₀, U₀, hS, hT, hU, hP⟩ := (G.isComp_iff f g _).2 rfl
  obtain ⟨a', T', hT'⟩ := h
  obtain ⟨rfl, rfl⟩ := hT'.components hU
  exact hP.1.admits_mid_unique (hS.admits_iff.1 h₁) (hT.admits_iff.1 h₂) (hS.admits_iff.1 h₁')
    (hT.admits_iff.1 h₂')

/-- A tensor product of classes admits the concatenations of the colours admitted by its
factors. -/
theorem admits_tensor_iff (f : FramedHom u v) (g : FramedHom w z) {α β : List S} :
    (G.tensor f g).Admits α β ↔ ∃ α₁ α₂ β₁ β₂, α = α₁ ++ α₂ ∧ β = β₁ ++ β₂ ∧
      f.Admits α₁ β₁ ∧ g.Admits α₂ β₂ := by
  obtain ⟨a₁, c₁, a₂, c₂, a, c, S₀, T₀, U₀, hS, hT, hU, hP⟩ := (G.isTensor_iff f g _).2 rfl
  rw [hU.admits_iff, hP.1.admits_iff]
  simp only [hS.admits_iff, hT.admits_iff]

/-- The factors of a tensor product without closed components have no closed components. -/
theorem noCircles_tensor {f : FramedHom u v} {g : FramedHom w z} (h : (G.tensor f g).NoCircles) :
    f.NoCircles ∧ g.NoCircles := by
  obtain ⟨a₁, c₁, a₂, c₂, a, c, S₀, T₀, U₀, hS, hT, hU, hP⟩ := (G.isTensor_iff f g _).2 rfl
  obtain ⟨a', T', hT'⟩ := h
  obtain ⟨rfl, rfl⟩ := hT'.components hU
  obtain ⟨rfl, rfl⟩ := hP.1.circles_eq_zero
  exact ⟨⟨_, S₀, hS⟩, ⟨_, T₀, hT⟩⟩

end Stacking

end FramedHom

namespace RibbonCat

/-- The colours admitted by a generator: a crossing exchanges two colours, the two ends of a cup
or of a cap have one colour. -/
def GenAdmits : Gen sig → List S → List S → Prop
  | .box _, α, β => ∃ x y, α = [x, y] ∧ β = [y, x]
  | .cup _, α, β => ∃ x, α = [] ∧ β = [x, x]
  | .cap _, α, β => ∃ x, α = [x, x] ∧ β = []

/-- The class of a generator admits the colours of the generator. -/
theorem admits_genClass_iff (g : Gen sig) {α β : List S} :
    (genClass g).Admits α β ↔ GenAdmits g α β := by
  cases g with
  | box g =>
    obtain ⟨p, s, t⟩ := g
    exact (FramedHom.isClassOf_mk _ _).admits_iff.trans (admits_crossing_iff p (!s) (!t))
  | cup s => exact (FramedHom.isClassOf_mk _ _).admits_iff.trans (admits_cup_iff s)
  | cap s => exact (FramedHom.isClassOf_mk _ _).admits_iff.trans (admits_cap_iff s)

/-- The class of a slab admits the colours that agree on the passive strands and are admitted
by the generator in the middle. -/
theorem admits_slabClass_iff [Nonempty S] (G : FramedHom.Stacking) (s : Slab sig)
    {α β : List S} :
    (G.slabClass s).Admits α β ↔ ∃ l m m' r : List S, α = l ++ (m ++ r) ∧ β = l ++ (m' ++ r) ∧
      l.length = s.left.length ∧ r.length = s.right.length ∧ GenAdmits s.gen m m' := by
  change (G.tensor (FramedHom.strands s.left)
    (G.tensor (genClass s.gen) (FramedHom.strands s.right))).Admits α β ↔ _
  rw [G.admits_tensor_iff]
  simp only [G.admits_tensor_iff, FramedHom.admits_strands_iff, admits_genClass_iff]
  constructor
  · rintro ⟨l, _, _, _, rfl, rfl, ⟨rfl, hl⟩, m, r, m', _, rfl, rfl, hg, rfl, hr⟩
    exact ⟨l, m, m', r, rfl, rfl, hl, hr, hg⟩
  · rintro ⟨l, m, m', r, rfl, rfl, hl, hr, hg⟩
    exact ⟨l, _, l, _, rfl, rfl, ⟨rfl, hl⟩, m, r, m', r, rfl, rfl, hg, rfl, hr⟩

end RibbonCat

end TangleB
