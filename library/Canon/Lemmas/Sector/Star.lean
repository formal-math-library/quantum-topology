import Canon.Lemmas.Sector.BimoduleMonoidal
import Canon.Lemmas.Subfactor.InnerProductBimoduleTensor
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Star sectors and the inner products of their bimodules

Let `N` be a complex algebra with an involution. A sector `(J, λ)` of `N` is a *star sector* when
`λ (x⋆) = (λ x)ᴴ` for all `x`; the star sectors contain the unit sector and are closed under the
tensor product. The bimodule of a star sector, the columns `v : J → N` fixed by the idempotent
`λ 1`, has the inner product `⟨v, w⟩ = ∑ j, (v j)⋆ (w j)` with values in `N`, and the columns of
`λ 1` form a finite frame for it.

For these inner products the bimodule functor of sectors is unitary: the adjoint of the map of
bimodules of a morphism `f` of star sectors is the map of the conjugate transpose of the matrix
of `f`, which is again a morphism of sectors, and the tensorator and the unit of the bimodule
functor preserve the inner products.

## Main definitions

* `Subfactor.Sect.IsStar X`: the sector `X` commutes with the involutions.
* `Subfactor.Sect.form X hX`: the inner product of the bimodule of a star sector.
* `Subfactor.Sect.Hom.conjTranspose hX hY f`: the conjugate transpose of a morphism of star
  sectors.

## Main results

* `Subfactor.Sect.adjoint_bim_map`: the adjoint of the map of bimodules of a morphism of star
  sectors is the map of its conjugate transpose.
* `Subfactor.Sect.form_bim_μ`, `Subfactor.Sect.form_bim_ε`: the tensorator and the unit of the
  bimodule functor preserve the inner products.
-/

universe u

open CategoryTheory MonoidalCategory Matrix TensorProduct MulOpposite ModuleCat.Algebra

namespace Subfactor

variable {N : Type u} [Ring N] [Algebra ℂ N] [StarRing N]

namespace Sect

/-! ### Star sectors -/

/-- A sector `(J, λ)` of an algebra with an involution is a star sector when `λ` commutes with
the involutions: `λ (x⋆) = (λ x)ᴴ`. -/
def IsStar (X : Sect ℂ N) : Prop :=
  ∀ x, X.toFun (star x) = (X.toFun x)ᴴ

/-- The conjugate transpose of a matrix of a star sector `(J, λ)`: `(λ x)ᴴ = λ (x⋆)`. -/
theorem IsStar.conjTranspose_toFun {X : Sect ℂ N} (hX : X.IsStar) (x : N) :
    (X.toFun x)ᴴ = X.toFun (star x) :=
  (hX x).symm

/-- The idempotent matrix `λ 1` of a star sector is hermitian. -/
theorem IsStar.conjTranspose_toFun_one {X : Sect ℂ N} (hX : X.IsStar) :
    (X.toFun 1)ᴴ = X.toFun 1 := by
  rw [hX.conjTranspose_toFun, star_one]

/-- The tensor product of two star sectors is a star sector. -/
theorem IsStar.tensorObj {X Y : Sect ℂ N} (hX : X.IsStar) (hY : Y.IsStar) : (X ⊗ Y).IsStar := by
  intro x
  refine Matrix.ext fun p q => ?_
  show Y.toFun (X.toFun (star x) p.1 q.1) p.2 q.2 = star (Y.toFun (X.toFun x q.1 p.1) q.2 p.2)
  rw [hX x, conjTranspose_apply, hY, conjTranspose_apply]

/-- The unit sector is a star sector. -/
theorem isStar_tensorUnit : (𝟙_ (Sect ℂ N)).IsStar :=
  fun _ => rfl

/-! ### The inner product of the bimodule of a star sector -/

/-- The inner product `⟨x, y⟩ = ∑ j, (x j)⋆ (y j)` of the bimodule of a star sector `(J, λ)`, on
the columns fixed by the idempotent `λ 1`. The columns of `λ 1` form a frame. -/
def form (X : Sect ℂ N) (hX : X.IsStar) : BimodPairing X.bimod :=
  .mk
    (toFun := fun x y => star (X.vec x) ⬝ᵥ X.vec y)
    (map_add_right' := fun x y z => by rw [map_add, dotProduct_add])
    (map_rsmul_right' := fun x y a => by
      rw [vec_right_smul]
      simp only [dotProduct, Finset.sum_mul, mul_assoc])
    (star_apply' := fun x y => (star_dotProduct _ _).symm)
    (map_lsmul_left' := fun a x y => by
      rw [vec_left_smul, vec_left_smul, star_mulVec, ← dotProduct_mulVec, hX.conjTranspose_toFun])
    (exists_frame' := ⟨X.J, inferInstance, unitElt X, fun x => by
      have h : ∀ j, star (X.vec (unitElt X j)) ⬝ᵥ X.vec x = X.vec x j := fun j => by
        have h1 : star (X.vec (unitElt X j)) ⬝ᵥ X.vec x = ((X.toFun 1)ᴴ *ᵥ X.vec x) j :=
          Finset.sum_congr rfl fun j' _ =>
            congrArg (fun a => star a * X.vec x j') (vec_unitElt X j j')
        rw [h1, hX.conjTranspose_toFun_one, one_mulVec_vec]
      simp only [h]
      exact sum_smul_unitElt X x⟩)

/-- The inner product of the bimodule of a star sector in terms of the columns of the
elements. -/
theorem form_apply (X : Sect ℂ N) (hX : X.IsStar) (x y : X.bimod) :
    X.form hX x y = star (X.vec x) ⬝ᵥ X.vec y := rfl

/-! ### The conjugate transpose of a morphism -/

/-- The conjugate transpose of a morphism of star sectors: the morphism in the opposite direction
whose matrix is the conjugate transpose of the matrix of the morphism. -/
def Hom.conjTranspose {X Y : Sect ℂ N} (hX : X.IsStar) (hY : Y.IsStar) (f : X ⟶ Y) : Y ⟶ X where
  mat := f.matᴴ
  comm x := by
    have h := congrArg Matrix.conjTranspose (f.comm (star x))
    rw [conjTranspose_mul, conjTranspose_mul, hX.conjTranspose_toFun, hY.conjTranspose_toFun,
      star_star] at h
    exact h.symm
  one_mul := by
    have h := congrArg Matrix.conjTranspose f.mul_one
    rwa [conjTranspose_mul, hX.conjTranspose_toFun_one] at h

/-- The matrix of the conjugate transpose of a morphism of star sectors. -/
@[simp] theorem Hom.conjTranspose_mat {X Y : Sect ℂ N} (hX : X.IsStar) (hY : Y.IsStar)
    (f : X ⟶ Y) : (f.conjTranspose hX hY).mat = f.matᴴ := rfl

/-- The map of bimodules of the conjugate transpose of a morphism of star sectors is adjoint to
the map of bimodules of the morphism: `⟨f† y, x⟩ = ⟨y, f x⟩`. -/
theorem form_map_conjTranspose {X Y : Sect ℂ N} (hX : X.IsStar) (hY : Y.IsStar) (f : X ⟶ Y)
    (y : Y.bimod) (x : X.bimod) :
    X.form hX ((Sect.bim.map (f.conjTranspose hX hY)).hom y) x =
      Y.form hY y ((Sect.bim.map f).hom x) := by
  rw [form_apply, form_apply, vec_map, vec_map, Hom.conjTranspose_mat, star_mulVec,
    conjTranspose_conjTranspose, dotProduct_mulVec]

/-- The adjoint of the map of bimodules of a morphism of star sectors is the map of bimodules of
its conjugate transpose. -/
theorem adjoint_bim_map {X Y : Sect ℂ N} (hX : X.IsStar) (hY : Y.IsStar) (f : X ⟶ Y) :
    BimodPairing.adjoint (X.form hX) (Y.form hY) (Sect.bim.map f) =
      Sect.bim.map (f.conjTranspose hX hY) :=
  (BimodPairing.eq_adjoint (form_map_conjTranspose hX hY f)).symm

/-- The map of bimodules of a morphism of star sectors whose conjugate transpose is a left
inverse preserves the inner products. -/
theorem form_map_of_comp_conjTranspose {X Y : Sect ℂ N} (hX : X.IsStar) (hY : Y.IsStar)
    (f : X ⟶ Y) (h : f ≫ f.conjTranspose hX hY = 𝟙 X) (x x' : X.bimod) :
    Y.form hY ((Sect.bim.map f).hom x) ((Sect.bim.map f).hom x') = X.form hX x x' := by
  have hmat : f.matᴴ * f.mat = X.toFun 1 := congrArg Sect.Hom.mat h
  rw [form_apply, form_apply, vec_map, vec_map, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
    hmat, one_mulVec_vec]

/-! ### The structure maps of the bimodule functor preserve the inner products -/

/-- The inner product of two product columns: for columns `v`, `v'` of `(J, λ)` and `w`, `w'` of
a star sector `(K, κ)`, the sum over `(j, l)` of `((κ (v j) *ᵥ w) l)⋆ (κ (v' j) *ᵥ w') l` is the
inner product of `w` with `κ (∑ j, (v j)⋆ (v' j)) *ᵥ w'`. -/
theorem star_mulCol_dotProduct_mulCol (X : Sect ℂ N) {Y : Sect ℂ N} (hY : Y.IsStar)
    (v v' : X.J → N) (w w' : Y.J → N) :
    star (mulCol X Y v w) ⬝ᵥ mulCol X Y v' w' = star w ⬝ᵥ Y.toFun (star v ⬝ᵥ v') *ᵥ w' := by
  have h : ∀ j, ∑ l, star (mulCol X Y v w (X.pair Y j l)) * mulCol X Y v' w' (X.pair Y j l) =
      star w ⬝ᵥ Y.toFun (star (v j) * v' j) *ᵥ w' := fun j => by
    show star (Y.toFun (v j) *ᵥ w) ⬝ᵥ Y.toFun (v' j) *ᵥ w' = _
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hY.conjTranspose_toFun, ← map_mul]
  show ∑ p, star (mulCol X Y v w p) * mulCol X Y v' w' p = _
  rw [sum_tensorObj, Finset.sum_congr rfl fun j _ => h j, ← dotProduct_sum, ← Matrix.sum_mulVec,
    ← map_sum]
  rfl

open Functor.LaxMonoidal

/-- The tensorator of the bimodule functor of sectors preserves the inner products: on star
sectors `X` and `Y` it carries the inner product `⟨x ⊗ y, x' ⊗ y'⟩ = ⟨y, ⟨x, x'⟩ y'⟩` of the
tensor product of the bimodules to the inner product of the bimodule of `X ⊗ Y`. -/
theorem form_bim_μ {X Y : Sect ℂ N} (hX : X.IsStar) (hY : Y.IsStar)
    (s t : bimodTensor X.bimod Y.bimod) :
    (X ⊗ Y).form (hX.tensorObj hY) ((μ (Sect.bim (k := ℂ) (N := N)) X Y).hom s)
        ((μ (Sect.bim (k := ℂ) (N := N)) X Y).hom t) =
      BimodPairing.tensor (X.form hX) (Y.form hY) s t := by
  have hμ : ∀ u, (μ (Sect.bim (k := ℂ) (N := N)) X Y).hom u = (mu X Y).hom u := fun u => by
    rw [bim_μ]
    rfl
  rw [hμ, hμ]
  induction s using bimodTensor.induction with
  | h x y =>
    induction t using bimodTensor.induction with
    | h x' y' =>
      rw [mu_hom_tmul, mu_hom_tmul, BimodPairing.tensor_tmul, form_apply, form_apply,
        vec_mulElt, vec_mulElt, star_mulCol_dotProduct_mulCol X hY, vec_left_smul, form_apply]
    | hadd t t' ht ht' =>
      rw [map_add, BimodPairing.map_add_right, BimodPairing.map_add_right, ht, ht']
  | hadd s s' hs hs' =>
    rw [map_add, BimodPairing.map_add_left, BimodPairing.map_add_left, hs, hs']

/-- The unit of the bimodule functor of sectors preserves the inner products: it carries the
inner product `⟨a, b⟩ = a⋆ b` of the unit bimodule to the inner product of the bimodule of the
unit sector. -/
theorem form_bim_ε (a b : regularBimod ℂ N) :
    (𝟙_ (Sect ℂ N)).form isStar_tensorUnit ((ε (Sect.bim (k := ℂ) (N := N))).hom a)
        ((ε (Sect.bim (k := ℂ) (N := N))).hom b) =
      BimodPairing.unit N a b := by
  obtain ⟨a, rfl⟩ := (regularBimod.equiv ℂ N).surjective a
  obtain ⟨b, rfl⟩ := (regularBimod.equiv ℂ N).surjective b
  rw [BimodPairing.unit_apply, form_apply]
  show ∑ i, star ((𝟙_ (Sect ℂ N)).vec _ i) * (𝟙_ (Sect ℂ N)).vec _ i = _
  rw [sum_tensorUnit, vec_bim_ε_hom_apply, vec_bim_ε_hom_apply]

end Sect

end Subfactor
