import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Tactic.Choose

/-!
# Groups and torsors from relations

A commutative and associative operation with division on a set that is not empty makes it an abelian
group, and an associative action of such a group with division is a torsor. The operations are given
by relations here, `r x y z` for the equation `x * y = z`.

* `TensorCat.exists_commGroup_of_relation`: the group.
* `TensorCat.exists_mulAction_of_relation`: the torsor.
-/

universe u v

namespace TensorCat

/-- **A commutative group from a relation.** -/
theorem exists_commGroup_of_relation {G : Type u} [Nonempty G] {r : G → G → G → Prop}
    (hmul : ∀ x y, ∃! z, r x y z) (hdiv : ∀ x z, ∃ y, r x y z) (hcomm : ∀ x y z, r x y z → r y x z)
    (hassoc : ∀ x y z a b c, r x y a → r a z c → r y z b → r x b c) :
    ∃ _ : CommGroup G, ∀ x y z, r x y z → x * y = z := by
  choose m hm hm' using hmul
  choose d hd using hdiv
  have hr {x y z : G} (h : r x y z) : m x y = z := (hm' x y z h).symm
  have comm (x y : G) : m x y = m y x := hr (hcomm _ _ _ (hm y x))
  have assoc (x y z : G) : m (m x y) z = m x (m y z) :=
    (hr (hassoc _ _ _ _ _ _ (hm x y) (hm (m x y) z) (hm y z))).symm
  obtain ⟨a⟩ := ‹Nonempty G›
  have one (x : G) : m (d a a) x = x := by
    rw [← hr (hd a x), ← assoc, comm (d a a) a, hr (hd a a)]
  let _ : Mul G := ⟨m⟩
  let _ : One G := ⟨d a a⟩
  let _ : Inv G := ⟨fun x => d x (d a a)⟩
  let _ : Group G := Group.ofLeftAxioms assoc one fun x => (comm _ _).trans (hr (hd x (d a a)))
  exact ⟨{ mul_comm := comm }, fun _ _ _ => hr⟩

/-- **A torsor from a relation.** -/
theorem exists_mulAction_of_relation {G : Type u} [CommGroup G] {X : Type v}
    {r : X → G → X → Prop} (hmul : ∀ x g, ∃! y, r x g y) (hdiv : ∀ x y, ∃! g, r x g y)
    (hassoc : ∀ x g h y z, r x g y → r y h z → r x (g * h) z) :
    ∃ _ : MulAction G X, (∀ (x : X) (g : G) (y : X), r x g y → g • x = y) ∧
      ∀ x y : X, ∃! g : G, g • x = y := by
  choose m hm hm' using hmul
  have hr {x : X} {g : G} {y : X} : r x g y ↔ m x g = y :=
    ⟨fun h => (hm' x g y h).symm, fun h => h ▸ hm x g⟩
  have assoc (x : X) (g h : G) : m x (g * h) = m (m x g) h :=
    hr.1 (hassoc _ _ _ _ _ (hm x g) (hm (m x g) h))
  have one (x : X) : m x 1 = x := by
    obtain ⟨g, hg, hg'⟩ := hdiv x x
    have h : g * g = g := hg' _ (hassoc _ _ _ _ _ hg hg)
    rw [← mul_eq_left.1 h]
    exact hr.1 hg
  let _ : SMul G X := ⟨fun g x => m x g⟩
  refine ⟨{ one_smul := one, mul_smul := fun g h x => ?_ }, fun _ _ _ => hr.1, fun x y => ?_⟩
  · change m x (g * h) = m (m x h) g
    rw [mul_comm, assoc]
  · obtain ⟨g, hg, hg'⟩ := hdiv x y
    exact ⟨g, hr.1 hg, fun h hh => hg' h (hr.2 hh)⟩

end TensorCat
