import Canon.Other.Proofs.Lemmas.HigherCategory.Discrete.Diagram
import Canon.Other.Proofs.Lemmas.HigherCategory.Homotopic

/-!
# Weak equivalences over a discrete space

A map over a discrete space is a weak equivalence when it is one over each point: maps and
homotopies out of a space over a discrete space are glued from their restrictions to the parts
over the points.

## Main results

* `Canon.IsWeakEquivalence.of_overPoints`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace Canon

variable {R Z : SSet.{0}} {T : Type} {R' : T → SSet.{0}}

/-- Maps agree when they agree on the parts over the points. -/
theorem hom_ext_overPoints (label : R ⟶ discreteSSet T) (i : ∀ t, R' t ⟶ R)
    (hi : ∀ t l, Set.range ((i t).app l) = {x | (label.app l x : T) = t}) {v w : R ⟶ Z}
    (h : ∀ t, i t ≫ v = i t ≫ w) : v = w := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  obtain ⟨y, hy⟩ := (hi _ l).superset (rfl : (label.app l x : T) = label.app l x)
  rw [← hy]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h _) l) y

/-- A family of maps on the parts over the points glues to a map. -/
theorem exists_glue_overPoints (label : R ⟶ discreteSSet T) (i : ∀ t, R' t ⟶ R)
    (hi : ∀ t l, Function.Injective ((i t).app l) ∧
      Set.range ((i t).app l) = {x | (label.app l x : T) = t})
    (u : ∀ t, R' t ⟶ Z) : ∃ v : R ⟶ Z, ∀ t, i t ≫ v = u t := by
  let pre : ∀ l (x : R.obj l), ∃ y, (i (label.app l x)).app l y = x := fun l x ↦
    (hi _ l).2.superset (rfl : (label.app l x : T) = label.app l x)
  have key : ∀ l x t (y : (R' t).obj l), (i t).app l y = x →
      (u (label.app l x)).app l (pre l x).choose = (u t).app l y := by
    intro l x t y hy
    obtain rfl : (label.app l x : T) = t := (hi t l).2.subset ⟨y, hy⟩
    exact congrArg _ ((hi _ l).1 ((pre l x).choose_spec.trans hy.symm))
  refine ⟨{ app := fun l ↦ ↾fun x ↦ (u (label.app l x)).app l (pre l x).choose
            naturality := fun l l' a ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_ },
    fun t ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦ key l _ t y rfl⟩
  show (u _).app l' _ = Z.map a ((u _).app l _)
  rw [← NatTrans.naturality_apply (u (label.app l x)) a (pre l x).choose]
  refine key l' _ _ _ ?_
  rw [NatTrans.naturality_apply (i (label.app l x)) a, (pre l x).choose_spec]
  rfl

/-- A map over a discrete space is a weak equivalence when it is one over each point. -/
theorem IsWeakEquivalence.of_overPoints {P Q : SSet.{0}} {P' Q' : T → SSet.{0}} {f : P ⟶ Q}
    (q : Q ⟶ discreteSSet T) (ι : ∀ t, P' t ⟶ P) (κ : ∀ t, Q' t ⟶ Q) (f' : ∀ t, P' t ⟶ Q' t)
    (w : ∀ t, ι t ≫ f = f' t ≫ κ t)
    (hι : ∀ t l, Function.Injective ((ι t).app l) ∧
      Set.range ((ι t).app l) = {x | (q.app l (f.app l x) : T) = t})
    (hκ : ∀ t l, Function.Injective ((κ t).app l) ∧
      Set.range ((κ t).app l) = {x | (q.app l x : T) = t})
    (hf : ∀ t, IsWeakEquivalence (f' t)) : IsWeakEquivalence f := by
  intro Z hZ
  have hcyl : ∀ {A : SSet.{0}} {A' : T → SSet.{0}} (lA : A ⟶ discreteSSet T)
      (j : ∀ t, A' t ⟶ A), (∀ t l, Function.Injective ((j t).app l) ∧
        Set.range ((j t).app l) = {x | (lA.app l x : T) = t}) →
      ∀ {v v' : A ⟶ Z}, (∀ t, IsHomotopic (j t ≫ v) (j t ≫ v')) → IsHomotopic v v' := by
    intro A A' lA j hj v v' h
    choose H h₀ h₁ using fun t ↦ (h t).exists_homotopy
    have hj' : ∀ t l, Function.Injective ((j t ▷ Δ[1]).app l) ∧
        Set.range ((j t ▷ Δ[1]).app l) = {x | ((fst A Δ[1] ≫ lA).app l x : T) = t} := fun t l ↦
      ⟨fun x y e ↦ Prod.ext ((hj t l).1 (congrArg Prod.fst e)) (congrArg Prod.snd e :),
        Set.ext fun x ↦ ⟨fun ⟨y, hy⟩ ↦ (hj t l).2.subset ⟨y.1, congrArg Prod.fst hy⟩,
          fun hx ↦ by
            obtain ⟨y, hy⟩ := (hj t l).2.superset hx
            exact ⟨(y, x.2), Prod.ext hy rfl⟩⟩⟩
    obtain ⟨G, hG⟩ := exists_glue_overPoints _ _ hj' H
    exact IsHomotopic.of_homotopy G
      (hom_ext_overPoints lA j (fun t l ↦ (hj t l).2) fun t ↦ by
        rw [← SSet.ι₀_comp_assoc, hG, h₀])
      (hom_ext_overPoints lA j (fun t l ↦ (hj t l).2) fun t ↦ by
        rw [← SSet.ι₁_comp_assoc, hG, h₁])
  refine ⟨fun a b h ↦ ?_, fun a ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := a.mk_surjective
    obtain ⟨v₀, rfl⟩ := ihomVertex_surjective a
    obtain ⟨b, rfl⟩ := b.mk_surjective
    obtain ⟨v₁, rfl⟩ := ihomVertex_surjective b
    rw [mapπ₀_pre_ihomVertex, mapπ₀_pre_ihomVertex] at h
    refine hcyl q κ hκ fun t ↦ (hf t Z hZ).1 ?_
    rw [mapπ₀_pre_ihomVertex, mapπ₀_pre_ihomVertex, ← Category.assoc, ← Category.assoc, ← w,
      Category.assoc, Category.assoc]
    exact IsHomotopic.precomp h (ι t)
  · obtain ⟨a, rfl⟩ := a.mk_surjective
    obtain ⟨u, rfl⟩ := ihomVertex_surjective a
    have hex : ∀ t, ∃ v : Q' t ⟶ Z, IsHomotopic (f' t ≫ v) (ι t ≫ u) := fun t ↦ by
      obtain ⟨b, hb⟩ := (hf t Z hZ).2 (.mk (ihomVertex (ι t ≫ u)))
      obtain ⟨b, rfl⟩ := b.mk_surjective
      obtain ⟨v, rfl⟩ := ihomVertex_surjective b
      exact ⟨v, by rwa [mapπ₀_pre_ihomVertex] at hb⟩
    choose v hv using hex
    obtain ⟨V, hV⟩ := exists_glue_overPoints q κ hκ v
    refine ⟨.mk (ihomVertex V), (mapπ₀_pre_ihomVertex f V).trans ?_⟩
    refine hcyl (f ≫ q) ι hι fun t ↦ ?_
    rw [← Category.assoc, w, Category.assoc, hV]
    exact hv t

end Canon
