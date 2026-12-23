import Canon.Lemmas.StatementNotions.PLFields.TransverseCuts

/-!
# The cut of a gluing

## Main definitions

* `PLBlob.Gluing.trans g e`: a gluing, followed by a homeomorphism.

## Main results

* `PLBlob.Gluing.mem_cut_iff`: the cut consists of the points that are glued from two points.
* `PLBlob.Gluing.cut_eq_level`: a manifold that is glued from the points below a level of a function
  and those above it is cut along this level.
* `PLBlob.Gluing.cut_trans`: homeomorphisms move the cut.
-/

open Set Function

noncomputable section

namespace PLBlob.Gluing

variable {k : ℕ} {X W : Manifold (k + 1)} (g : Gluing X W)

/-- The cut consists of the points that are glued from two points. -/
theorem mem_cut_iff {w : W} : w ∈ g.cut ↔ ∃ x y, x ≠ y ∧ g.proj x = w ∧ g.proj y = w := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨X.incl (g.fst p), X.incl (g.snd p), fun h => disjoint_left.1 g.disjoint_range ⟨p, rfl⟩
      ⟨p, (X.incl_injective h).symm⟩, rfl, (g.proj_eq_iff _ _).2 (.inr ⟨p, .inr ⟨rfl, rfl⟩⟩)⟩
  · rintro ⟨x, y, hxy, rfl, h⟩
    obtain h' | ⟨p, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (g.proj_eq_iff _ _).1 h
    exacts [absurd h'.symm hxy, ⟨p, h⟩, ⟨p, rfl⟩]

/-- A manifold that is glued from the points below a level and those above it is cut along this
level. -/
theorem cut_eq_level {L U : Manifold (k + 1)} {i : L → X} {j : U → X} (hij : Manifold.IsSum i j)
    (hi : Injective (g.proj ∘ i)) (hj : Injective (g.proj ∘ j)) {h : W → ℝ} {t : ℝ}
    (hL : range (g.proj ∘ i) = {p | h p ≤ t}) (hU : range (g.proj ∘ j) = {p | t ≤ h p}) :
    g.cut = {p | h p = t} := by
  ext w
  rw [mem_cut_iff]
  constructor
  · rintro ⟨x, y, hxy, hx, hy⟩
    have hij' (p : X) : p ∈ range i ∨ p ∈ range j := hij.isCompl_range.sup_eq_top.superset trivial
    suffices key : w ∈ range (g.proj ∘ i) ∧ w ∈ range (g.proj ∘ j) from
      le_antisymm (hL.subset key.1) (hU.subset key.2)
    obtain ⟨⟨a, rfl⟩ | ⟨a, rfl⟩, ⟨b, rfl⟩ | ⟨b, rfl⟩⟩ := And.intro (hij' x) (hij' y)
    exacts [absurd (congrArg i (hi (hx.trans hy.symm))) hxy, ⟨⟨a, hx⟩, b, hy⟩, ⟨⟨b, hy⟩, a, hx⟩,
      absurd (congrArg j (hj (hx.trans hy.symm))) hxy]
  · intro hw
    obtain ⟨a, ha⟩ := hL.superset (le_of_eq hw)
    obtain ⟨b, hb⟩ := hU.superset (ge_of_eq hw)
    exact ⟨i a, j b, fun hab => disjoint_left.1 hij.isCompl_range.disjoint ⟨a, rfl⟩ ⟨b, hab.symm⟩,
      ha, hb⟩

/-- A gluing, followed by a homeomorphism. -/
def trans {W' : Manifold (k + 1)} (e : W.Homeo W') : Gluing X W' where
  __ := g
  proj := e ∘ g.proj
  isPL_proj := e.isPL.comp g.isPL_proj
  proj_surjective := (EquivLike.surjective e).comp g.proj_surjective
  proj_eq_iff x y := (EquivLike.injective e).eq_iff.trans (g.proj_eq_iff x y)

theorem cut_trans {W' : Manifold (k + 1)} (e : W.Homeo W') : (g.trans e).cut = e '' g.cut :=
  range_comp e _

end PLBlob.Gluing

end
