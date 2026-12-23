import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.LeftFibration

/-!
# Coproducts of points of a separated prestack

Let two points of a prestack in groupoids be isomorphic over a closed part of the product of their
affine schemes. Then this part is the affine scheme of their coproduct.

## Main result

* `SatakeTheory.MainEquivalence.surjective_of_coproduct`
-/

universe u

open CategoryTheory
open DerivedGeometry (ClassicalPrestack)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k]

/-- **The coproduct of two points** is the closed part where they are isomorphic. -/
theorem surjective_of_coproduct {Q : ClassicalPrestack k} [Q.p.Faithful] {y z d : Q.obj} {i : y ⟶ d}
    {j : z ⟶ d} (hd : ∀ {w : Q.obj} (f : y ⟶ w) (g : z ⟶ w), ∃! h : d ⟶ w, i ≫ h = f ∧ j ≫ h = g)
    {B : CommAlgCat.{u} k} {φ : Q.p.obj y ⟶ B} {ζ : Q.p.obj z ⟶ B}
    (hB : ∀ {R : CommAlgCat.{u} k} {u v : B ⟶ R}, φ ≫ u = φ ≫ v → ζ ≫ u = ζ ≫ v → u = v)
    {I : Ideal B} (hI : ∀ {w : Q.obj} (n : z ⟶ w) (u : B ⟶ Q.p.obj w), ζ ≫ u = Q.p.map n →
      ((∃ f : y ⟶ w, Q.p.map f = φ ≫ u) ↔ I ≤ RingHom.ker u.hom))
    {τ : B ⟶ Q.p.obj d} (h₁ : φ ≫ τ = Q.p.map i) (h₂ : ζ ≫ τ = Q.p.map j) :
    Function.Surjective τ.hom ∧ RingHom.ker τ.hom = I := by
  have hτ : I ≤ RingHom.ker τ.hom := (hI j τ h₂).1 ⟨i, h₁.symm⟩
  obtain ⟨D, π, hπ, hk, τ', hτ'⟩ : ∃ (D : CommAlgCat.{u} k) (π : B ⟶ D),
      Function.Surjective π.hom ∧ RingHom.ker π.hom = I ∧ ∃ τ' : D ⟶ Q.p.obj d, π ≫ τ' = τ :=
    ⟨.of k (B ⧸ I), CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I), Ideal.Quotient.mk_surjective,
      Ideal.mk_ker, CommAlgCat.ofHom (Ideal.Quotient.liftₐ I τ.hom hτ), rfl⟩
  obtain ⟨w, n, hn⟩ := Q.exists_lift z (ζ ≫ π)
  obtain rfl : Q.p.obj w = D := @IsHomLift.codomain_eq _ _ _ _ Q.p _ _ _ _ _ n hn
  replace hn : ζ ≫ π = Q.p.map n := @IsHomLift.eq_of_isHomLift _ _ _ _ Q.p _ _ _ n hn
  obtain ⟨f, hf⟩ := (hI n π hn).2 hk.ge
  obtain ⟨δ, ⟨hδ₁, hδ₂⟩, -⟩ := hd f n
  obtain ⟨κ, ⟨hκ, hκ'⟩, -⟩ := Q.existsUnique_factor n j τ' (by rw [← hn, Category.assoc, hτ', h₂])
  have e : δ ≫ κ = 𝟙 _ := (hd i j).unique ⟨Q.p.map_injective (by
    rw [reassoc_of% hδ₁, Q.p.map_comp, hf, hκ, Category.assoc, hτ', h₁]), by
      rw [reassoc_of% hδ₂, hκ']⟩ ⟨Category.comp_id _, Category.comp_id _⟩
  have e₁ : τ ≫ Q.p.map δ = π := hB (by rw [← Category.assoc, h₁, ← Q.p.map_comp, hδ₁, hf])
    (by rw [← Category.assoc, h₂, ← Q.p.map_comp, hδ₂, hn])
  have e₂ : Q.p.map δ ≫ τ' = 𝟙 _ := by rw [← hκ, ← Q.p.map_comp, e, Q.p.map_id]
  refine ⟨fun a => ?_, le_antisymm (fun b hb => ?_) hτ⟩
  · obtain ⟨b, hb⟩ := hπ ((Q.p.map δ).hom a)
    refine ⟨b, ?_⟩
    rw [← hτ', CommAlgCat.comp_apply, hb, ← CommAlgCat.comp_apply, e₂, CommAlgCat.id_apply]
  · rw [← hk, RingHom.mem_ker, ← e₁, CommAlgCat.comp_apply, (RingHom.mem_ker).1 hb, map_zero]

end SatakeTheory.MainEquivalence
