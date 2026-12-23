/-
Juxtaposition of morphisms of the Temperley–Lieb category: the laws of `tensorLin`, restated
for `tensorHom` on the morphism spaces of the category (interchange, identities, linearity).
-/
import Canon.TemperleyLieb.TensorIdeal
import Canon.Lemmas.TemperleyLieb.TensorLaws
import Canon.Lemmas.TemperleyLieb.MarkovTrace

namespace TemperleyLiebB

open CategoryTheory

universe u

variable {k : Type u} [CommRing k] {δ : k} {l m n l' m' n' : ℕ}

/-- `tensorHom` is `tensorLin` on the underlying combinations of diagrams. -/
theorem tensorHom_eq (x : TLCat.obj k δ m ⟶ TLCat.obj k δ n)
    (y : TLCat.obj k δ m' ⟶ TLCat.obj k δ n') : tensorHom x y = tensorLin x y :=
  rfl

/-- Interchange law: the composite of two juxtapositions is the juxtaposition of the two
composites. -/
theorem tensorHom_comp_tensorHom (x : TLCat.obj k δ l ⟶ TLCat.obj k δ m)
    (y : TLCat.obj k δ m ⟶ TLCat.obj k δ n) (x' : TLCat.obj k δ l' ⟶ TLCat.obj k δ m')
    (y' : TLCat.obj k δ m' ⟶ TLCat.obj k δ n') :
    tensorHom x x' ≫ tensorHom y y' = tensorHom (x ≫ y) (x' ≫ y') :=
  compose_tensorLin δ x y x' y'

/-- The juxtaposition of two identities is the identity. -/
theorem tensorHom_id_id (a b : ℕ) :
    tensorHom (𝟙 (TLCat.obj k δ a)) (𝟙 (TLCat.obj k δ b)) = 𝟙 (TLCat.obj k δ (a + b)) :=
  tensorLin_id_id a b

/-- Juxtaposition is additive in the first morphism. -/
theorem tensorHom_add_left (x x' : TLCat.obj k δ m ⟶ TLCat.obj k δ n)
    (y : TLCat.obj k δ m' ⟶ TLCat.obj k δ n') :
    tensorHom (x + x') y = tensorHom x y + tensorHom x' y :=
  LinearMap.map_add₂ tensorLin x x' y

/-- Juxtaposition is additive in the second morphism. -/
theorem tensorHom_add_right (x : TLCat.obj k δ m ⟶ TLCat.obj k δ n)
    (y y' : TLCat.obj k δ m' ⟶ TLCat.obj k δ n') :
    tensorHom x (y + y') = tensorHom x y + tensorHom x y' :=
  map_add (tensorLin x) y y'

/-- Juxtaposition commutes with scalars in the first morphism. -/
theorem tensorHom_smul_left (r : k) (x : TLCat.obj k δ m ⟶ TLCat.obj k δ n)
    (y : TLCat.obj k δ m' ⟶ TLCat.obj k δ n') : tensorHom (r • x) y = r • tensorHom x y :=
  LinearMap.map_smul₂ tensorLin r x y

/-- Juxtaposition commutes with scalars in the second morphism. -/
theorem tensorHom_smul_right (r : k) (x : TLCat.obj k δ m ⟶ TLCat.obj k δ n)
    (y : TLCat.obj k δ m' ⟶ TLCat.obj k δ n') : tensorHom x (r • y) = r • tensorHom x y :=
  map_smul (tensorLin x) r y

/-- Juxtaposition with zero on the left is zero. -/
theorem tensorHom_zero_left (y : TLCat.obj k δ m' ⟶ TLCat.obj k δ n') :
    tensorHom (0 : TLCat.obj k δ m ⟶ TLCat.obj k δ n) y = 0 :=
  LinearMap.map_zero₂ tensorLin y

/-- Juxtaposition with zero on the right is zero. -/
theorem tensorHom_zero_right (x : TLCat.obj k δ m ⟶ TLCat.obj k δ n) :
    tensorHom x (0 : TLCat.obj k δ m' ⟶ TLCat.obj k δ n') = 0 :=
  map_zero (tensorLin x)

/-- Juxtaposition is subtractive in the first morphism. -/
theorem tensorHom_sub_left (x x' : TLCat.obj k δ m ⟶ TLCat.obj k δ n)
    (y : TLCat.obj k δ m' ⟶ TLCat.obj k δ n') :
    tensorHom (x - x') y = tensorHom x y - tensorHom x' y :=
  LinearMap.map_sub₂ tensorLin x x' y

/-- Juxtaposition is subtractive in the second morphism. -/
theorem tensorHom_sub_right (x : TLCat.obj k δ m ⟶ TLCat.obj k δ n)
    (y y' : TLCat.obj k δ m' ⟶ TLCat.obj k δ n') :
    tensorHom x (y - y') = tensorHom x y - tensorHom x y' :=
  map_sub (tensorLin x) y y'

/-- The Markov trace is multiplicative for the juxtaposition of endomorphisms. -/
theorem markovTrace_tensorHom (x : TLCat.obj k δ m ⟶ TLCat.obj k δ m)
    (y : TLCat.obj k δ n ⟶ TLCat.obj k δ n) :
    markovTrace k δ (m + n) (tensorHom x y) = markovTrace k δ m x * markovTrace k δ n y :=
  markovTrace_tensorLin x y

namespace TensorIdeal

variable (I : TensorIdeal k δ)

/-- A morphism of a tensor ideal preceded by any morphism is in the ideal. -/
theorem comp_mem_left {a b c : TLCat k δ} (u : a ⟶ b) {x : b ⟶ c} (hx : x ∈ I.hom b c) :
    u ≫ x ∈ I.hom a c :=
  (I.comp_mem hx (0 : c ⟶ a) u).1

/-- A morphism of a tensor ideal followed by any morphism is in the ideal. -/
theorem comp_mem_right {a b c : TLCat k δ} {x : a ⟶ b} (u : b ⟶ c) (hx : x ∈ I.hom a b) :
    x ≫ u ∈ I.hom a c :=
  (I.comp_mem hx u (0 : c ⟶ a)).2

/-- Any morphism placed to the left of a morphism of a tensor ideal gives a morphism of the
ideal. -/
theorem tensor_mem_left (u : TLCat.obj k δ m' ⟶ TLCat.obj k δ n')
    {x : TLCat.obj k δ m ⟶ TLCat.obj k δ n}
    (hx : x ∈ I.hom (TLCat.obj k δ m) (TLCat.obj k δ n)) :
    tensorHom u x ∈ I.hom (TLCat.obj k δ (m' + m)) (TLCat.obj k δ (n' + n)) :=
  (I.tensor_mem hx u).2

/-- Any morphism placed to the right of a morphism of a tensor ideal gives a morphism of the
ideal. -/
theorem tensor_mem_right {x : TLCat.obj k δ m ⟶ TLCat.obj k δ n}
    (u : TLCat.obj k δ m' ⟶ TLCat.obj k δ n')
    (hx : x ∈ I.hom (TLCat.obj k δ m) (TLCat.obj k δ n)) :
    tensorHom x u ∈ I.hom (TLCat.obj k δ (m + m')) (TLCat.obj k δ (n + n')) :=
  (I.tensor_mem hx u).1

end TensorIdeal

end TemperleyLiebB
