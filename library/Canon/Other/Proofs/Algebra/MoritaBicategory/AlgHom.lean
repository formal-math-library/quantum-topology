import Canon.Other.Proofs.Algebra.MoritaBicategory.Elements

/-!
# The bimodule of an algebra map
-/

namespace Canon.Alg2

universe u

variable {k : Type u} [CommRing k] {A B : Alg2 k}

/-- The bimodule of an algebra map `h : A → B`: the algebra `B` with its left multiplication, on
which `A` acts on the right through `h`.

-/
noncomputable def ofAlgHom (h : A →ₐ[k] B) : A ⟶ B :=
  ofActions k A B (ModuleCat.of k B) (LinearMap.mul k B)
    ((LinearMap.mul k B).compl₂ h.toLinearMap)
    one_mul mul_assoc (fun x => (congrArg (x * ·) (map_one h)).trans (mul_one x))
    (fun x a a' => (congrArg (x * ·) (map_mul h a a')).trans (mul_assoc x (h a) (h a')).symm)
    (fun b x a => mul_assoc b x (h a))

end Canon.Alg2
