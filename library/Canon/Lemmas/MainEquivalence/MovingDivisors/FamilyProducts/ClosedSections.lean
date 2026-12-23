import Canon.Lemmas.MainEquivalence.MovingDivisors.FamilyProducts.ClosedCoproducts
import Canon.Lemmas.MainEquivalence.MovingDivisors.FamilyProducts.OverBase

/-!
# Closed sections of products of families

In the product of two families over an affine scheme, the part where the points of a separated
prestack under them agree is closed. It is the base of their coproduct.

## Main result

* `SatakeTheory.MainEquivalence.FamilyProduct.exists_closedSection`
-/

universe u

open CategoryTheory Limits
open DerivedGeometry (ClassicalPrestack)
open DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {S : CommAlgCat.{u} k}

variable {T₁ T₂ B : ClassicalPrestack k} {τ₁ : T₁.toBasedCategory ⥤ᵇ B.toBasedCategory}
  {τ₂ : T₂.toBasedCategory ⥤ᵇ B.toBasedCategory}
  {b : (affineBase S).toBasedCategory ⥤ᵇ B.toBasedCategory} {g : (fiberProduct τ₁ b).obj}
  {y' z' d' : (fiberProduct τ₂ b).obj}

/-- **A closed section of a product** of families, over which two points agree. -/
theorem FamilyProduct.exists_closedSection {Q : ClassicalPrestack k} [Q.p.Faithful] {y z d : Q.obj}
    {i : y ⟶ d} {j : z ⟶ d}
    (hd : ∀ {w : Q.obj} (f : y ⟶ w) (g : z ⟶ w), ∃! h : d ⟶ w, i ≫ h = f ∧ j ≫ h = g)
    (i' : y' ⟶ d') (j' : z' ⟶ d') {α : Q.p.obj y ⟶ (fiberProduct τ₂ b).p.obj y'} [IsIso α]
    {β : Q.p.obj z ⟶ (fiberProduct τ₂ b).p.obj z'} [IsIso β]
    (γ : Q.p.obj d ⟶ (fiberProduct τ₂ b).p.obj d') [IsIso γ]
    (hi : α ≫ (fiberProduct τ₂ b).p.map i' = Q.p.map i ≫ γ)
    (hj : β ≫ (fiberProduct τ₂ b).p.map j' = Q.p.map j ≫ γ)
    (q : (fiberProduct τ₁ b).p.obj g ⟶ (fiberProduct τ₂ b).p.obj y') [IsIso q]
    {σ : FiberProductPoint (fiberProductSnd τ₁ b) (fiberProductSnd τ₂ b)} {l : g ⟶ σ.fst}
    {e : y' ≅ σ.snd}
    (hl : (fiberProduct τ₁ b).p.map l = q ≫ (fiberProduct τ₂ b).p.map e.hom ≫ eqToHom σ.base_eq)
    (c : FamilyProduct g z') {I : Ideal ((fiberProduct τ₁ b).p.obj c.point.fst)}
    (hI : ∀ {w : Q.obj} (n : z ⟶ w) (u : (fiberProduct τ₁ b).p.obj c.point.fst ⟶ Q.p.obj w),
      (β ≫ (fiberProduct τ₂ b).p.map c.right ≫ eqToHom c.point.base_eq) ≫ u = Q.p.map n →
        ((∃ f : y ⟶ w, Q.p.map f = (α ≫ inv q ≫ (fiberProduct τ₁ b).p.map c.left) ≫ u) ↔
          I ≤ RingHom.ker u.hom)) :
    ∃ (w : FiberProductPoint (fiberProductSnd τ₁ b) (fiberProductSnd τ₂ b)) (n : d' ≅ w.snd)
      (m : σ ⟶ w) (v : c.point ⟶ w),
      c.left ≫ v.fst = l ≫ m.fst ∧ c.right ≫ v.snd = j' ≫ n.hom ∧ e.hom ≫ m.snd = i' ≫ n.hom ∧
      Function.Surjective ((fiberProduct τ₁ b).p.map v.fst).hom ∧
        RingHom.ker ((fiberProduct τ₁ b).p.map v.fst).hom = I := by
  obtain ⟨w, n, m, hm⟩ := exists_map_overBase σ e i'
  obtain ⟨v, hv, hv'⟩ := c.exists_hom (w := w) (l ≫ m.fst) (j' ≫ n.hom)
  have hv₁ := congrArg (fiberProduct τ₁ b).p.map hv
  have hv₂ := congrArg (fiberProduct τ₂ b).p.map hv'
  have hm₁ := congrArg (fiberProduct τ₂ b).p.map hm
  have sv := map_snd_overBase v
  have sm := map_snd_overBase m
  rw [Functor.map_comp, Functor.map_comp] at hv₁ hv₂ hm₁
  let δ : (fiberProduct τ₁ b).p.obj w.fst ≅ Q.p.obj d := eqToIso w.base_eq.symm ≪≫
    (fiberProduct τ₂ b).p.mapIso n.symm ≪≫ (asIso γ).symm
  have key := surjective_of_coproduct hd (φ := α ≫ inv q ≫ (fiberProduct τ₁ b).p.map c.left)
    (ζ := β ≫ (fiberProduct τ₂ b).p.map c.right ≫ eqToHom c.point.base_eq)
    (τ := (fiberProduct τ₁ b).p.map v.fst ≫ δ.hom) (fun {R u v} h h' => ?_) hI ?_ ?_
  · have hδ (a) : ((fiberProduct τ₁ b).p.map v.fst ≫ δ.hom).hom a =
        δ.hom.hom (((fiberProduct τ₁ b).p.map v.fst).hom a) := rfl
    have hi' : Function.Injective δ.hom.hom := (ConcreteCategory.bijective_of_isIso δ.hom).1
    refine ⟨w, n, m, v, hv, hv', hm, fun a => ?_, ?_⟩
    · obtain ⟨x, hx⟩ := key.1 (δ.hom.hom a)
      exact ⟨x, hi' hx⟩
    · rw [← key.2]
      exact Ideal.ext fun x => (map_eq_zero_iff δ.hom.hom hi').symm
  · exact c.isPushout.hom_ext ((cancel_epi (α ≫ inv q)).1 (by simpa using h))
      ((cancel_epi β).1 (by simpa using h'))
  · have h : (fiberProduct τ₁ b).p.map c.left ≫ (fiberProduct τ₁ b).p.map v.fst =
        q ≫ (fiberProduct τ₂ b).p.map i' ≫ (fiberProduct τ₂ b).p.map n.hom ≫ eqToHom w.base_eq := by
      rw [hv₁, hl, Category.assoc, Category.assoc, ← sm, reassoc_of% hm₁]
    rw [Category.assoc, Category.assoc, reassoc_of% h]
    simp [δ, reassoc_of% hi]
  · have h : (fiberProduct τ₂ b).p.map c.right ≫ eqToHom c.point.base_eq ≫
        (fiberProduct τ₁ b).p.map v.fst =
          (fiberProduct τ₂ b).p.map j' ≫ (fiberProduct τ₂ b).p.map n.hom ≫ eqToHom w.base_eq := by
      rw [← sv, reassoc_of% hv₂]
    rw [Category.assoc, Category.assoc, reassoc_of% h]
    simp [δ, reassoc_of% hj]

end SatakeTheory.MainEquivalence
