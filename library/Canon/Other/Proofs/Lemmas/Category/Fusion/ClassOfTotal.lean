import Canon.Other.Proofs.Category.Fusion.GrothendieckRing

/-!
# The class of a split sum of two objects

## Main statements

* `Canon.GrothendieckRing.classOf_eq_add_of_total`
-/

open CategoryTheory Limits

namespace Canon.GrothendieckRing

universe w v u

/-- The class of a split sum of two objects is the sum of their classes. -/
theorem classOf_eq_add_of_total (k : Type w) {C : Type u} [Category.{v} C] [Abelian C]
    [∀ X : C, IsArtinianObject X] [∀ X : C, IsNoetherianObject X] {X A B : C} (i : A ⟶ X)
    (p : X ⟶ A) (j : B ⟶ X) (q : X ⟶ B) (hip : i ≫ p = 𝟙 A) (hjq : j ≫ q = 𝟙 B)
    (htot : p ≫ i + q ≫ j = 𝟙 X) :
    classOf k X = classOf k A + classOf k B := by
  have hjp : j ≫ p = 0 := by
    have h := congrArg (fun f => j ≫ f ≫ p) htot
    simpa [Preadditive.add_comp, Preadditive.comp_add, hip, reassoc_of% hjq] using h
  have : IsSplitEpi p := IsSplitEpi.mk' ⟨i, hip⟩
  let e : B ≅ kernel p :=
    { hom := kernel.lift p j hjp
      inv := kernel.ι p ≫ q
      hom_inv_id := by rw [kernel.lift_ι_assoc, hjq]
      inv_hom_id := by
        rw [← cancel_mono (kernel.ι p), Category.assoc, Category.assoc, kernel.lift_ι,
          Category.id_comp]
        have h := congrArg (fun f => kernel.ι p ≫ f) htot
        simpa [Preadditive.comp_add, kernel.condition_assoc] using h }
  rw [classOf_of_epi k p, classOf_congr k e.symm]

end Canon.GrothendieckRing
