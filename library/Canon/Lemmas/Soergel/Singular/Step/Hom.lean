import Canon.Soergel.Singular.SquareMaps
import Canon.Lemmas.Soergel.Singular.Step.Residue
import Mathlib.Algebra.Algebra.Subalgebra.Pointwise
import Mathlib.Algebra.Polynomial.Lifts

/-!
# Homomorphisms out of the bimodules of a crossing

An algebra homomorphism out of `M_i` is five monic polynomials satisfying the relation
(`Soergel.Singular.squareHom`).  A linear map “class times pullback” is a homomorphism to a ring
modulo the elements that kill the class, followed by the multiplication by the class
(`Soergel.Singular.classMap`).

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Soergel.Singular.squareRing_algHom_ext`: the five polynomials determine a homomorphism.
* `Soergel.Singular.classMap_mul`: a map “class times pullback” is linear over matched elements.
* `Soergel.Singular.submodule_eq_top_of_mul_mem`: a test on generators.
-/

open Polynomial

noncomputable section

namespace Soergel.Singular

variable (k : Type) [CommRing k] {a b i : ℕ} {U : Type*} [CommRing U] [Algebra k U]

/-- The images of the coefficients of the five polynomials. -/
def squareImage (Y A B C' D : U[X]) : SquareGen a b i → U
  | .common r => Y.coeff r
  | .leftFirst r => A.coeff r
  | .leftSecond r => B.coeff r
  | .rightFirst r => C'.coeff r
  | .rightSecond r => D.coeff r

section SquareHom

variable (Y : U[X]) {A B C' D : U[X]} (hA : HasTop (a - i) A) (hB : HasTop b B)
  (hC : HasTop (b - i) C') (hD : HasTop a D) (h : A * B = C' * D)

include hA hB hC hD h in
theorem squareIdeal_le_ker_squareImage : ∀ f ∈ squareIdeal k a b i,
    MvPolynomial.aeval (squareImage Y A B C' D : SquareGen a b i → U) f = 0 := by
  change squareIdeal k a b i ≤ RingHom.ker
    (MvPolynomial.aeval (squareImage Y A B C' D : SquareGen a b i → U)).toRingHom
  rw [squareIdeal, Ideal.span_le]
  rintro _ ⟨t, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker, ← coeff_map, squareRelation]
  simp only [Polynomial.map_sub, Polynomial.map_mul, map_freePoly, squareImage, monicOf_coeff hA,
    monicOf_coeff hB, monicOf_coeff hC, monicOf_coeff hD, h, sub_self, coeff_zero]

/-- The homomorphism out of `M_i` given by five polynomials satisfying the relation. -/
def squareHom : SquareRing k a b i →ₐ[k] U :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval (squareImage Y A B C' D))
    (squareIdeal_le_ker_squareImage k Y hA hB hC hD h)

theorem map_squareHom {n : ℕ} (g : Fin n → SquareGen a b i) :
    (squarePoly k a b i g).map (squareHom k Y hA hB hC hD h).toRingHom =
      monicOf fun r => squareImage Y A B C' D (g r) := by
  rw [map_squarePoly]
  exact congrArg monicOf (funext fun r => MvPolynomial.aeval_X _ _)

theorem map_squareHom_common (hY : HasTop i Y) :
    (squarePoly k a b i .common).map (squareHom k Y hA hB hC hD h).toRingHom = Y := by
  rw [map_squareHom]
  exact monicOf_coeff hY

theorem map_squareHom_leftFirst :
    (squarePoly k a b i .leftFirst).map (squareHom k Y hA hB hC hD h).toRingHom = A := by
  rw [map_squareHom]
  exact monicOf_coeff hA

theorem map_squareHom_leftSecond :
    (squarePoly k a b i .leftSecond).map (squareHom k Y hA hB hC hD h).toRingHom = B := by
  rw [map_squareHom]
  exact monicOf_coeff hB

theorem map_squareHom_rightFirst :
    (squarePoly k a b i .rightFirst).map (squareHom k Y hA hB hC hD h).toRingHom = C' := by
  rw [map_squareHom]
  exact monicOf_coeff hC

theorem map_squareHom_rightSecond :
    (squarePoly k a b i .rightSecond).map (squareHom k Y hA hB hC hD h).toRingHom = D := by
  rw [map_squareHom]
  exact monicOf_coeff hD

end SquareHom

/-- The five polynomials determine a homomorphism out of `M_i`. -/
theorem squareRing_algHom_ext {φ ψ : SquareRing k a b i →ₐ[k] U}
    (hY : (squarePoly k a b i .common).map φ.toRingHom =
      (squarePoly k a b i .common).map ψ.toRingHom)
    (hA : (squarePoly k a b i .leftFirst).map φ.toRingHom =
      (squarePoly k a b i .leftFirst).map ψ.toRingHom)
    (hB : (squarePoly k a b i .leftSecond).map φ.toRingHom =
      (squarePoly k a b i .leftSecond).map ψ.toRingHom)
    (hC : (squarePoly k a b i .rightFirst).map φ.toRingHom =
      (squarePoly k a b i .rightFirst).map ψ.toRingHom)
    (hD : (squarePoly k a b i .rightSecond).map φ.toRingHom =
      (squarePoly k a b i .rightSecond).map ψ.toRingHom) : φ = ψ := by
  refine Ideal.Quotient.algHom_ext k (MvPolynomial.algHom_ext fun g => ?_)
  have key : ∀ {n : ℕ} (g : Fin n → SquareGen a b i),
      (squarePoly k a b i g).map φ.toRingHom = (squarePoly k a b i g).map ψ.toRingHom →
      ∀ r, φ (Ideal.Quotient.mk _ (MvPolynomial.X (g r))) =
        ψ (Ideal.Quotient.mk _ (MvPolynomial.X (g r))) := fun g h r => by
    have := congrArg (fun F : U[X] => F.coeff r) h
    simp only [coeff_map, coeff_squarePoly] at this
    exact this
  rcases g with r | r | r | r | r
  exacts [key _ hY r, key _ hA r, key _ hB r, key _ hC r, key _ hD r]

/-! ### Class times pullback -/

/-- The elements that kill `c`. -/
abbrev killing (c : U) : Ideal U := (Ideal.span {c}).annihilator

omit [Algebra k U] in
/-- The class kills them. -/
theorem mul_eq_zero_of_mem_killing {c x : U} (hx : x ∈ killing c) : c * x = 0 := by
  rw [mul_comm]
  exact (Submodule.mem_annihilator_span_singleton _ _).mp hx

omit [Algebra k U] in
/-- An element killed by the class vanishes modulo them. -/
theorem mk_killing_eq_zero {c x : U} (h : c * x = 0) :
    Ideal.Quotient.mk (killing c) x = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr
    ((Submodule.mem_annihilator_span_singleton _ _).mpr (by rwa [smul_eq_mul, mul_comm]))

/-- Multiplication by the class on the ring modulo what kills it. -/
def classMul (c : U) : (U ⧸ killing c) →ₗ[U] U :=
  (killing c).liftQ (LinearMap.mulLeft U c) fun _ hx => mul_eq_zero_of_mem_killing hx

omit [Algebra k U] in
theorem classMul_mk (c x : U) : classMul c (Ideal.Quotient.mk _ x) = c * x := rfl

variable {T : Type*} [CommRing T] [Algebra k T] {k}

/-- A map “class times pullback”. -/
def classMap (c : U) (H : T →ₐ[k] U ⧸ killing c) : T →ₗ[k] U :=
  (classMul c).restrictScalars k ∘ₗ H.toLinearMap

theorem classMap_eq_of_mk {c : U} (H : T →ₐ[k] U ⧸ killing c) {x : T} {u : U}
    (h : H x = Ideal.Quotient.mk _ u) : classMap c H x = c * u := by
  show classMul c (H x) = _
  rw [h, classMul_mk]

/-- The map is linear over elements that pull back to given ones. -/
theorem classMap_mul {c : U} (H : T →ₐ[k] U ⧸ killing c) {r : T} {u : U}
    (h : H r = Ideal.Quotient.mk _ u) (x : T) :
    classMap c H (r * x) = u * classMap c H x := by
  obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (H x)
  rw [classMap_eq_of_mk H (u := u * v) (by rw [map_mul, h, ← hv, map_mul]),
    classMap_eq_of_mk H hv.symm]
  ring

/-- Dividing two sides of a relation by a common root. -/
theorem divided_cross {A B C' D : U[X]} {z : U} (h : A * B = C' * D) (hA : A.eval z = 0)
    (hC : C'.eval z = 0) : A /ₘ (X - Polynomial.C z) * B = C' /ₘ (X - Polynomial.C z) * D := by
  refine (monic_X_sub_C z).isRegular.left ?_
  change (X - Polynomial.C z) * _ = (X - Polynomial.C z) * _
  rw [← mul_assoc, ← mul_assoc, mul_divByMonic_eq_iff_isRoot.mpr hA,
    mul_divByMonic_eq_iff_isRoot.mpr hC, h]

/-! ### Polynomials in the coefficients of the common alphabet -/

variable (k)

/-- A polynomial evaluated at the lower coefficients of `Y`. -/
def commonValue (Y : U[X]) (ξ : MvPolynomial (Fin i) k) : U :=
  MvPolynomial.aeval (fun r : Fin i => Y.coeff r) ξ

theorem map_commonValue {V : Type*} [CommRing V] [Algebra k V] (φ : U →+* V)
    (hφ : ∀ c, φ (algebraMap k U c) = algebraMap k V c) (Y : U[X])
    (ξ : MvPolynomial (Fin i) k) : φ (commonValue k Y ξ) = commonValue k (Y.map φ) ξ := by
  simp only [commonValue, coeff_map]
  exact MvPolynomial.comp_aeval_apply _ ({ φ with commutes' := hφ } : U →ₐ[k] V) ξ

/-! ### A test on generators -/

variable {k}

/-- A submodule that is stable under multiplication by a set and contains a subalgebra is all of
the algebra when the two generate it. -/
theorem submodule_eq_top_of_mul_mem (L : Submodule k T) {s : Set T} {W : Subalgebra k T}
    (htop : Algebra.adjoin k s ⊔ W = ⊤) (hW : ∀ u ∈ W, u ∈ L)
    (hs : ∀ v ∈ s, ∀ x ∈ L, v * x ∈ L) : L = ⊤ := by
  have hV : ∀ v ∈ Algebra.adjoin k s, ∀ x ∈ L, v * x ∈ L := by
    intro v hv
    induction hv using Algebra.adjoin_induction with
    | mem v hv => exact hs v hv
    | algebraMap r => intro x hx; rw [← Algebra.smul_def]; exact L.smul_mem r hx
    | add u v _ _ hu hv => intro x hx; rw [add_mul]; exact L.add_mem (hu x hx) (hv x hx)
    | mul u v _ _ hu hv => intro x hx; rw [mul_assoc]; exact hu _ (hv x hx)
  refine top_unique ?_
  rw [← Algebra.top_toSubmodule, ← htop, ← Subalgebra.mul_toSubmodule, Submodule.mul_le]
  exact fun v hv u hu => hV v hv u (hW u hu)

/-- Linear maps that agree on a subalgebra and intertwine a set with the same maps are equal. -/
theorem linearMap_eq_of_mul {N : Type*} [AddCommGroup N] [Module k N] {f g : T →ₗ[k] N}
    {s : Set T} {W : Subalgebra k T} (htop : Algebra.adjoin k s ⊔ W = ⊤)
    (hW : ∀ u ∈ W, f u = g u)
    (hs : ∀ v ∈ s, ∃ ψ : N → N, (∀ x, f (v * x) = ψ (f x)) ∧ ∀ x, g (v * x) = ψ (g x)) :
    f = g := by
  have h := submodule_eq_top_of_mul_mem (LinearMap.eqLocus f g) htop hW fun v hv x hx => by
    obtain ⟨ψ, hf, hg⟩ := hs v hv
    show f (v * x) = g (v * x)
    rw [hf, hg, show f x = g x from hx]
  exact LinearMap.ext fun x => show x ∈ LinearMap.eqLocus f g from h ▸ Submodule.mem_top

variable (k)

/-- The polynomials whose coefficients lie in a subalgebra. -/
abbrev coeffsIn (V : Subalgebra k T) : Subsemiring T[X] := lifts V.val.toRingHom

theorem mem_coeffsIn {V : Subalgebra k T} {F : T[X]} :
    F ∈ coeffsIn k V ↔ ∀ n, F.coeff n ∈ V := by
  rw [coeffsIn, lifts_iff_coeff_lifts]
  exact forall_congr' fun n => ⟨fun ⟨x, hx⟩ => hx ▸ x.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩

theorem X_sub_C_mem_coeffsIn {V : Subalgebra k T} {z : T} (hz : z ∈ V) :
    X - Polynomial.C z ∈ coeffsIn k V :=
  ⟨X - Polynomial.C ⟨z, hz⟩, by simp⟩

/-- Division keeps the coefficients in a subalgebra. -/
theorem divByMonic_mem_coeffsIn {V : Subalgebra k T} {F G : T[X]} (hF : F ∈ coeffsIn k V)
    (hG : G ∈ coeffsIn k V) (hGm : G.Monic) : F /ₘ G ∈ coeffsIn k V := by
  obtain ⟨f, rfl⟩ := (mem_lifts _).mp hF
  obtain ⟨g, rfl, -, hg⟩ := lifts_and_natDegree_eq_and_monic hG hGm
  rw [← map_divByMonic _ hg]
  exact (mem_lifts _).mpr ⟨_, rfl⟩

/-- The monic polynomial with coefficients in a subalgebra. -/
theorem monicOf_mem_coeffsIn {V : Subalgebra k T} {n : ℕ} {c : Fin n → T}
    (hc : ∀ r, c r ∈ V) : monicOf c ∈ coeffsIn k V :=
  ⟨monicOf fun r => (⟨c r, hc r⟩ : V), by simp [map_monicOf]⟩

/-- A subalgebra contains the image of `M_i` when it contains the coefficients of the five
polynomials. -/
theorem squareRing_map_mem {φ : SquareRing k a b i →ₐ[k] T} {V : Subalgebra k T}
    (hY : (squarePoly k a b i .common).map φ.toRingHom ∈ coeffsIn k V)
    (hA : (squarePoly k a b i .leftFirst).map φ.toRingHom ∈ coeffsIn k V)
    (hB : (squarePoly k a b i .leftSecond).map φ.toRingHom ∈ coeffsIn k V)
    (hC : (squarePoly k a b i .rightFirst).map φ.toRingHom ∈ coeffsIn k V)
    (hD : (squarePoly k a b i .rightSecond).map φ.toRingHom ∈ coeffsIn k V)
    (x : SquareRing k a b i) : φ x ∈ V := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  have key : ∀ {n : ℕ} (g : Fin n → SquareGen a b i),
      (squarePoly k a b i g).map φ.toRingHom ∈ coeffsIn k V →
      ∀ r, φ (Ideal.Quotient.mk _ (MvPolynomial.X (g r))) ∈ V := fun g h r => by
    have := (mem_coeffsIn k).mp h r
    rw [coeff_map, coeff_squarePoly] at this
    exact this
  induction f using MvPolynomial.induction_on with
  | C c => exact (φ.commutes c).symm ▸ V.algebraMap_mem c
  | add f g hf hg => rw [map_add, map_add]; exact add_mem hf hg
  | mul_X f g hf =>
    rw [map_mul, map_mul]
    refine mul_mem hf ?_
    rcases g with r | r | r | r | r
    exacts [key _ hY r, key _ hA r, key _ hB r, key _ hC r, key _ hD r]

end Soergel.Singular
