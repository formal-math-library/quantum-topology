/-
Computation with maps of bimodules on the tensor square of an algebra over a subalgebra.
-/
import Canon.Subfactor.EvenPartAlgebra

/-!
# The tensor square of an algebra over a subalgebra

For a subalgebra `N` of an algebra `M` the tensor product `M ⊗_N M` is a bimodule over `N`.  This
file has the lemmas by which maps into it and out of it are computed.  The main result is
`Published3.Subfactor.sum_inclusionTmul_eq`: an element `∑ b i ⊗ c i` given by dual bases for an
`N`-bilinear map `E : M → N` commutes with the elements of `M`.
-/

namespace Published3.Subfactor

open CategoryTheory MonoidalCategory TensorProduct MulOpposite ModuleCat.Algebra _root_.Subfactor

universe w u

variable {k : Type w} [CommRing k]

section Bimodule

variable {A : Type u} [Ring A] [Algebra k A] {ι : Type*} [Fintype ι]

theorem comp_hom_apply {X Y Z : BimodCatB k A} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.toModuleCat) :
    (f ≫ g).hom x = g.hom (f.hom x) := rfl

theorem hom_sum_apply {X Y : BimodCatB k A} (f : X ⟶ Y) (x : ι → X.toModuleCat)
    (y : ι → Y.toModuleCat) (h : ∀ i, f.hom (x i) = y i) :
    f.hom (Finset.sum (M := X.toModuleCat) Finset.univ x) =
      Finset.sum (M := Y.toModuleCat) Finset.univ y := by
  have h' := map_sum (show X.toModuleCat ⟶ Y.toModuleCat from f).hom x Finset.univ
  exact h'.trans (Finset.sum_congr rfl fun i _ => h i)

theorem whiskerRight_hom_tmul {X Y : BimodCatB k A} (f : X ⟶ Y) (Z : BimodCatB k A)
    (x : X.toModuleCat) (z : Z.toModuleCat) :
    (f ▷ Z).hom (bimodTensor.tmul x z) = bimodTensor.tmul (f.hom x) z :=
  BimodCatB.tensorHom_tmul f (𝟙 Z) x z

theorem whiskerLeft_hom_tmul {X Y : BimodCatB k A} (f : X ⟶ Y) (Z : BimodCatB k A)
    (x : X.toModuleCat) (z : Z.toModuleCat) :
    (Z ◁ f).hom (bimodTensor.tmul z x) = bimodTensor.tmul z (f.hom x) :=
  BimodCatB.tensorHom_tmul (𝟙 Z) f z x

theorem associator_inv_tmul (X Y Z : BimodCatB k A) (x : X.toModuleCat) (y : Y.toModuleCat)
    (z : Z.toModuleCat) :
    (α_ X Y Z).inv.hom (bimodTensor.tmul x (bimodTensor.tmul y z)) =
      bimodTensor.tmul (bimodTensor.tmul x y) z := by
  rw [← BimodCatB.associator_hom_tmul, ← comp_hom_apply, Iso.hom_inv_id]
  rfl

theorem tmul_sum (X Y : BimodCatB k A) (x : X.toModuleCat) (y : ι → Y.toModuleCat) :
    bimodTensor.tmul x (∑ i, y i) =
      Finset.sum (M := (X ⊗ Y).toModuleCat) Finset.univ fun i => bimodTensor.tmul x (y i) :=
  map_sum (bimodTensor.tmulₗ X.toModuleCat Y.toModuleCat x) y Finset.univ

theorem sum_tmul (X Y : BimodCatB k A) (x : ι → X.toModuleCat) (y : Y.toModuleCat) :
    bimodTensor.tmul (∑ i, x i) y =
      Finset.sum (M := (X ⊗ Y).toModuleCat) Finset.univ fun i => bimodTensor.tmul (x i) y :=
  map_sum ((bimodTensor.tmulₗ X.toModuleCat Y.toModuleCat).flip y) x Finset.univ

end Bimodule

variable {M : Type u} [Ring M] [Algebra k M] (N : Subalgebra k M)

/-- The class of `m ⊗ m'` in `M ⊗_N M`. -/
noncomputable def inclusionTmul (m m' : M) :
    (inclusionBimodule N ⊗ inclusionBimodule N).toModuleCat :=
  bimodTensor.tmul (inclusionBimodule.equiv N m) (inclusionBimodule.equiv N m')

theorem inclusionTmul_mul (m m' : M) (a : N) :
    inclusionTmul N (m * a) m' = inclusionTmul N m (a * m') := by
  have h := bimodTensor.tmul_balanced (A := N) (B := N) (C := N)
    (X := (inclusionBimodule N).toModuleCat) (Y := (inclusionBimodule N).toModuleCat)
    (inclusionBimodule.equiv N m) a (inclusionBimodule.equiv N m')
  rw [inclusionBimodule.smul_equiv, inclusionBimodule.smul_equiv] at h
  simpa [inclusionTmul] using h

theorem smul_inclusionTmul (a : N) (b : Nᵐᵒᵖ) (m m' : M) :
    (a ⊗ₜ[k] b) • inclusionTmul N m m' = inclusionTmul N (a * m) (m' * (b.unop : M)) := by
  have h := bimodTensor.smul_tmul (A := N) (B := N) (C := N)
    (X := (inclusionBimodule N).toModuleCat) (Y := (inclusionBimodule N).toModuleCat) a b
    (inclusionBimodule.equiv N m) (inclusionBimodule.equiv N m')
  rw [inclusionBimodule.smul_equiv, inclusionBimodule.smul_equiv] at h
  simpa [inclusionTmul] using h

variable {N}

theorem inclusion_ext {Z : BimodCatB k N} {f g : inclusionBimodule N ⟶ Z}
    (h : ∀ m : M, f.hom (inclusionBimodule.equiv N m) = g.hom (inclusionBimodule.equiv N m)) :
    f = g := by
  refine ModuleCat.hom_ext (M := (inclusionBimodule N).toModuleCat) (N := Z.toModuleCat)
    (LinearMap.ext fun x => ?_)
  obtain ⟨m, rfl⟩ := (inclusionBimodule.equiv N).surjective x
  exact h m

theorem inclusion_ext₂ {Z : BimodCatB k N} {f g : inclusionBimodule N ⊗ inclusionBimodule N ⟶ Z}
    (h : ∀ m m' : M, f.hom (inclusionTmul N m m') = g.hom (inclusionTmul N m m')) : f = g := by
  refine bimodTensor.hom_ext (A := N) (B := N) (C := N) (fun x y => ?_)
  obtain ⟨m, rfl⟩ := (inclusionBimodule.equiv N).surjective x
  obtain ⟨m', rfl⟩ := (inclusionBimodule.equiv N).surjective y
  exact h m m'

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {E : M →ₗ[k] N}

/-- The element `∑ b i ⊗ c i` of `M ⊗_N M` given by dual bases for `E` can be written with any
other dual bases, and it commutes with the elements of `M`. -/
theorem sum_inclusionTmul_eq {b c : ι → M} {b' c' : κ → M}
    (hb : ∀ m, ∑ i, b i * (E (c i * m) : M) = m)
    (hc : ∀ m, ∑ i, (E (m * b' i) : M) * c' i = m) (x m : M) :
    ∑ i, inclusionTmul N (x * b i) (c i * m) = ∑ i, inclusionTmul N (x * m * b' i) (c' i) := by
  calc ∑ i, inclusionTmul N (x * b i) (c i * m)
      = ∑ i, ∑ j, inclusionTmul N (x * b i * (E (c i * m * b' j) : M)) (c' j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => rw [← hc (c i * m)]
        rw [inclusionTmul, map_sum, tmul_sum]
        exact Finset.sum_congr rfl fun j _ => (inclusionTmul_mul N _ _ _).symm
    _ = ∑ j, inclusionTmul N (x * m * b' j) (c' j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h := congrArg (x * ·) (hb (m * b' j))
        simp only [Finset.mul_sum, ← mul_assoc] at h
        rw [← h, inclusionTmul, map_sum, sum_tmul]
        exact Finset.sum_congr rfl fun i _ => by rw [inclusionTmul]

end Published3.Subfactor
