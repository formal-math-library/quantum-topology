import Canon.Lemmas.StableHomotopy.HomotopyGroupAdditive
import Canon.Lemmas.StableHomotopy.HomotopyGroupCommGrp
import Canon.Lemmas.StableHomotopy.Preadditive

/-!
# The homotopy groups are additive functors on the homotopy category of spectra

The functor `π_n` from the preadditive category `ho S` to abelian groups takes the sum of two
morphisms to the product of the induced homomorphisms, the zero morphism to the trivial
homomorphism and the opposite of a morphism to the inverse homomorphism.  In particular the
reversal of loops induces the inversion on the homotopy groups of a loop spectrum.
-/

universe u

open CategoryTheory

namespace SequentialSpectrum

variable {A B : HomotopyCategory.{u}}

/-- The functor `π_n` on `ho S` is additive: it sends the sum of two morphisms to the product of
the induced homomorphisms of homotopy groups. -/
theorem hoHomotopyGroupCommGrp_map_add (n : ℤ) (f g : A ⟶ B)
    (x : (hoHomotopyGroupCommGrp n).obj A) :
    ((hoHomotopyGroupCommGrp n).map (f + g)).hom x =
      ((hoHomotopyGroupCommGrp n).map f).hom x * ((hoHomotopyGroupCommGrp n).map g).hom x :=
  map_hoAdd_hom_apply (F := hoHomotopyGroupCommGrp n)
    (inferInstanceAs (Subsingleton (point.{u}.homotopyGroup n)))
    (fun _ _ _ _ h₁ h₂ => homotopyGroupMap_prod_injective n h₁ h₂) (ofHo B) f g x

variable (A B) in
/-- The functor `π_n` on `ho S` sends the zero morphisms to the trivial homomorphisms. -/
theorem hoHomotopyGroupCommGrp_map_zero (n : ℤ) (x : (hoHomotopyGroupCommGrp n).obj A) :
    ((hoHomotopyGroupCommGrp n).map (0 : A ⟶ B)).hom x = 1 := by
  have h := hoHomotopyGroupCommGrp_map_add n (0 : A ⟶ B) 0 x
  rwa [add_zero, left_eq_mul] at h

/-- The functor `π_n` on `ho S` sends the opposite of a morphism to the inverse of the induced
homomorphism of homotopy groups. -/
theorem hoHomotopyGroupCommGrp_map_neg (n : ℤ) (f : A ⟶ B)
    (x : (hoHomotopyGroupCommGrp n).obj A) :
    ((hoHomotopyGroupCommGrp n).map (-f)).hom x =
      (((hoHomotopyGroupCommGrp n).map f).hom x)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← hoHomotopyGroupCommGrp_map_add, neg_add_cancel,
    hoHomotopyGroupCommGrp_map_zero]

/-- Reversal of loops induces the inversion on the homotopy groups of a loop spectrum. -/
theorem homotopyGroupMap_loopInv (Z : SequentialSpectrum.{u}) (n : ℤ)
    (z : Z.loop.homotopyGroup n) : Hom.homotopyGroupMap (loopInv Z) n z = z⁻¹ := by
  have h := neg_map_loop (𝟙 Z.loop)
  rw [Category.id_comp, CategoryTheory.Functor.map_id] at h
  have h2 := hoHomotopyGroupCommGrp_map_neg n (𝟙 (toHomotopyCategory.obj Z.loop)) z
  rw [h, CategoryTheory.Functor.map_id] at h2
  exact h2

end SequentialSpectrum
