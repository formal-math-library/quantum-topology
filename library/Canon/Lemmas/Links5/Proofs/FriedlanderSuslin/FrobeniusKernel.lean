import Canon.Lemmas.AlgebraicGroup.GeneralLinearHopf
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.GeneralLinear.FrobeniusKernel
import Canon.Published5.UniversalClass

/-!
# The Frobenius kernels of the general linear group

The algebras `GarsideBaxter.FiniteGeneration.GeneralLinear.Coordinate` are the Hopf algebras of
functions on the Frobenius kernels of the general linear group.

## Main definitions

* `Published5.FriedlanderSuslin.kernelHom`: the restriction of functions to a Frobenius kernel.
* `Published5.FriedlanderSuslin.kernelEquiv`: the isomorphism.

## Main statements

* `Published5.FriedlanderSuslin.ker_kernelHom`: the functions that vanish on a Frobenius kernel.
-/

noncomputable section

universe u

open TensorProduct GarsideBaxter.FiniteGeneration HopfAlgebra HopfAlgebra.GeneralLinearQuotient
  Module.GeneralLinearBasis

namespace Published5.FriedlanderSuslin

/-- The coordinate functions of the general linear group form a comatrix. -/
theorem isComatrix_entry (k : Type u) [Field k] (n : ℕ) :
    FDComod.IsComatrix (k := k) (entry k n) :=
  ⟨comul_entry, counit_entry⟩

variable {k : Type u} [Field k] {n : ℕ}

section Comatrix

variable {B : Type u} [CommRing B] [Bialgebra k B] (M : (Matrix (Fin n) (Fin n) B)ˣ)

/-- The value of a point of `GL_n` on an entry. -/
theorem points_symm_entry (i j : Fin n) : (points k n B).symm M (entry k n i j) = M.val i j :=
  congrArg (fun U : (Matrix (Fin n) (Fin n) B)ˣ => U.val i j) ((points k n B).apply_symm_apply M)

variable (hM : FDComod.IsComatrix (k := k) M.val)

/-- The homomorphism of bialgebras from the functions on `GL_n` given by an invertible comatrix. -/
def comatrixHom : CoordRing k n →ₐc[k] B :=
  BialgHom.ofAlgHom ((points k n B).symm M)
    (algHom_ext fun i j => by simp [points_symm_entry, hM.2, HopfAlgebra.counit_entry])
    (algHom_ext fun i j => by simp [points_symm_entry, hM.1, HopfAlgebra.comul_entry])

/-- The value of the homomorphism on an entry. -/
theorem comatrixHom_entry (i j : Fin n) : comatrixHom M hM (entry k n i j) = M.val i j :=
  points_symm_entry M i j

end Comatrix

variable (k n) (p r : ℕ) [Fact p.Prime] [CharP k p]

/-- The restriction of functions from `GL_n` to its Frobenius kernel of level `r`. -/
def kernelHom : CoordRing k n →ₐc[k] GeneralLinear.Coordinate k (Fin n) p r :=
  comatrixHom ⟨GeneralLinear.Coordinate.entry k (Fin n) p r,
      GeneralLinear.Coordinate.inverseEntry k (Fin n) p r,
      GeneralLinear.Coordinate.mul_inverseEntry, GeneralLinear.Coordinate.inverseEntry_mul⟩
    ⟨GeneralLinear.Coordinate.comul_entry, fun i j =>
      (GeneralLinear.Coordinate.counit_entry i j).trans Matrix.one_apply⟩

variable {k n p r}

/-- The entries restrict to the entries. -/
theorem kernelHom_entry (i j : Fin n) : kernelHom k n p r (entry k n i j) =
    GeneralLinear.Coordinate.entry k (Fin n) p r i j :=
  comatrixHom_entry _ _ i j

/-- Restriction to a lower level. -/
theorem restrict_kernelHom {s : ℕ} (h : s ≤ r) (x : CoordRing k n) :
    GeneralLinear.Coordinate.restrict k (Fin n) p h (kernelHom k n p r x) =
      kernelHom k n p s x := by
  let f : CoordRing k n →ₐ[k] GeneralLinear.Coordinate k (Fin n) p s :=
    ((GeneralLinear.Coordinate.restrict k (Fin n) p h).comp (kernelHom k n p r) :)
  have hf : f = (kernelHom k n p s :) := algHom_ext fun i j =>
    (congrArg (GeneralLinear.Coordinate.restrict k (Fin n) p h) (kernelHom_entry i j)).trans
      ((GeneralLinear.Coordinate.restrict_entry h i j).trans (kernelHom_entry i j).symm)
  exact DFunLike.congr_fun hf x

/-- **The restriction is onto.** -/
theorem kernelHom_surjective : Function.Surjective (kernelHom k n p r) := fun y => by
  obtain ⟨f, rfl⟩ := GeneralLinear.Coordinate.mk_surjective k (Fin n) p r y
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨algebraMap k _ a, AlgHomClass.commutes (kernelHom k n p r) a⟩
  | add f g hf hg =>
    obtain ⟨x, hx⟩ := hf
    obtain ⟨y, hy⟩ := hg
    exact ⟨x + y, by rw [map_add, map_add, hx, hy]⟩
  | mul_X f a hf =>
    obtain ⟨x, hx⟩ := hf
    refine ⟨x * (entry k n a.1 a.2 - if a.1 = a.2 then 1 else 0), ?_⟩
    rw [map_mul, map_mul, hx, map_sub, kernelHom_entry, GeneralLinear.Coordinate.entry_apply,
      Matrix.one_apply, apply_ite (kernelHom k n p r), map_one, map_zero, add_sub_cancel_left]
    rfl

/-- On a Frobenius kernel the powers of the functions are constant. -/
theorem coordinate_pow_eq (y : GeneralLinear.Coordinate k (Fin n) p r) :
    y ^ p ^ r = algebraMap k _ (Coalgebra.counit (R := k) y ^ p ^ r) := by
  obtain ⟨f, rfl⟩ := GeneralLinear.Coordinate.mk_surjective k (Fin n) p r y
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [show GeneralLinear.Coordinate.mk k (Fin n) p r (MvPolynomial.C a) = algebraMap k _ a from
      AlgHom.commutes _ a, Bialgebra.counit_algebraMap, map_pow]
  | add f g hf hg =>
    rw [map_add, map_add, GeneralLinear.add_pow_prime_pow k, hf, hg, add_pow_char_pow, map_add]
  | mul_X f a hf =>
    have h := GeneralLinear.Coordinate.counit_entry (k := k) (p := p) (r := r) a.1 a.2
    rw [GeneralLinear.Coordinate.entry_apply, map_add, Matrix.one_apply, Matrix.one_apply,
      apply_ite (Coalgebra.counit (R := k)), Bialgebra.counit_one, map_zero, add_eq_left] at h
    rw [map_mul, mul_pow, Bialgebra.counit_mul, mul_pow,
      show GeneralLinear.Coordinate.mk k (Fin n) p r (MvPolynomial.X a) =
        GeneralLinear.Coordinate.coord k p r a from rfl, GeneralLinear.Coordinate.coord_pow, h,
      zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), mul_zero, mul_zero, map_zero]

/-- **Its kernel is the ideal of the Frobenius kernel.** -/
theorem ker_kernelHom :
    RingHom.ker (kernelHom k n p r) = frobeniusKernelIdeal k (CoordRing k n) p r := by
  refine le_antisymm (fun x hx => ?_) (Ideal.span_le.2 ?_)
  · let σ : GeneralLinear.Coordinate k (Fin n) p r →ₐ[k]
        CoordRing k n ⧸ frobeniusKernelIdeal k (CoordRing k n) p r :=
      GeneralLinear.Coordinate.lift (.of fun i j => Ideal.Quotient.mk _ (entry k n i j)) <| by
        ext i j
        rw [Matrix.map_apply, Matrix.of_apply, mk_pow_eq, counit_entry, Matrix.one_apply]
        split_ifs <;> simp [(Fact.out : p.Prime).ne_zero]
    have hσ : σ.comp (kernelHom k n p r : CoordRing k n →ₐ[k] _) = Ideal.Quotient.mkₐ k _ :=
      algHom_ext fun i j =>
        (congrArg σ (kernelHom_entry i j)).trans (GeneralLinear.Coordinate.lift_entry _ _ i j)
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact (DFunLike.congr_fun hσ x).symm.trans ((congrArg σ hx).trans (map_zero σ))
  · rintro _ ⟨x, hx, rfl⟩
    have h : Coalgebra.counit (R := k) (kernelHom k n p r x) = 0 :=
      (CoalgHomClass.counit_comp_apply (kernelHom k n p r) x).trans hx
    rw [SetLike.mem_coe, RingHom.mem_ker, map_pow, coordinate_pow_eq, h,
      zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), map_zero]

variable (k n p r) in
/-- The map of algebras from the functions on the Frobenius kernel of level `r`. -/
def quotientAlgHom : (CoordRing k n ⧸ frobeniusKernelIdeal k (CoordRing k n) p r) →ₐ[k]
    GeneralLinear.Coordinate k (Fin n) p r :=
  Ideal.Quotient.liftₐ _ (kernelHom k n p r : CoordRing k n →ₐ[k] _) fun _ hx =>
    RingHom.mem_ker.1 (ker_kernelHom (k := k) (n := n) (p := p) (r := r) ▸ hx)

/-- The value on a restricted function. -/
theorem quotientAlgHom_mk (x : CoordRing k n) :
    quotientAlgHom k n p r (Ideal.Quotient.mk _ x) = kernelHom k n p r x :=
  rfl

variable (k n p r) in
/-- **The functions on the Frobenius kernel of level `r`.** -/
def kernelEquiv : (CoordRing k n ⧸ frobeniusKernelIdeal k (CoordRing k n) p r) ≃ₐc[k]
    GeneralLinear.Coordinate k (Fin n) p r :=
  .ofBijective
    (BialgHom.ofAlgHom (quotientAlgHom k n p r)
      (Ideal.Quotient.algHom_ext k (algHom_ext fun i j => by
        simp [quotientAlgHom_mk, kernelHom_entry, GeneralLinear.Coordinate.counit_entry,
          counit_entry, Matrix.one_apply]))
      (Ideal.Quotient.algHom_ext k (algHom_ext fun i j => by
        simp [quotientAlgHom_mk, kernelHom_entry, GeneralLinear.Coordinate.comul_entry,
          comul_entry])))
    ⟨(injective_iff_map_eq_zero _).2 fun x hx => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [Ideal.Quotient.eq_zero_iff_mem, ← ker_kernelHom]
      exact hx, fun y => by
        obtain ⟨x, rfl⟩ := kernelHom_surjective y
        exact ⟨Ideal.Quotient.mk _ x, rfl⟩⟩

end Published5.FriedlanderSuslin
