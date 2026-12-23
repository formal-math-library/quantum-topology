/-
Two closed subschemes in one divisor, in a pushout.
-/
import Canon.Lemmas.RingTheory.ExcessIntersection
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.RingHom.Flat

/-!
# Two closed subschemes in one divisor, in a pushout

The statements of `Canon.Lemmas.RingTheory.ExcessIntersection` for a ring that two algebras
generate freely over the base, and the coordinates in which a product of three factors is generated
by the products of the middle factor with each of the outer two.

## Main results

* `AlgHom.inf_le_span_sup_mul_of_pushout`, `AlgHom.mem_sup_of_mul_mem_mul_of_pushout`
* `Algebra.TensorProduct.bijective_productMap_middle`
-/

open TensorProduct

namespace AlgHom

open Algebra.TensorProduct

variable {P A C T : Type*} [CommRing P] [CommRing A] [CommRing C] [CommRing T] [Algebra P A]
  [Algebra P C] [Algebra P T] {f : C →ₐ[P] T} {g : A →ₐ[P] T}

/-- The extension of an ideal of the second factor. -/
theorem map_productMap_includeRight (I : Ideal A) :
    (I.map (includeRight : A →ₐ[P] C ⊗[P] A)).map (productMap f g) = I.map g := by
  show (I.map (includeRight : A →ₐ[P] C ⊗[P] A).toRingHom).map (productMap f g).toRingHom = _
  rw [Ideal.map_map]
  exact congrArg (Ideal.map · I) (congrArg AlgHom.toRingHom (productMap_right f g))

/-- The extension of an ideal of the first factor. -/
theorem map_productMap_includeLeft (K : Ideal C) :
    (K.map (includeLeft : C →ₐ[P] C ⊗[P] A)).map (productMap f g) = K.map f := by
  show (K.map (includeLeft : C →ₐ[P] C ⊗[P] A).toRingHom).map (productMap f g).toRingHom = _
  rw [Ideal.map_map]
  exact congrArg (Ideal.map · K) (congrArg AlgHom.toRingHom (productMap_left f g))

/-- The two factors of a pushout may be exchanged. -/
theorem bijective_productMap_swap (hbij : Function.Bijective (productMap f g)) :
    Function.Bijective (productMap g f) := by
  let c := Algebra.TensorProduct.comm P A C
  have h : productMap g f = (productMap f g).comp c.toAlgHom :=
    Algebra.TensorProduct.ext' fun x y => by
      show productMap g f (x ⊗ₜ y) = productMap f g (c (x ⊗ₜ y))
      rw [show c (x ⊗ₜ y) = y ⊗ₜ x from comm_tmul P A C x y, productMap_apply_tmul,
        productMap_apply_tmul, mul_comm]
  rw [h]
  exact hbij.comp c.bijective

/-- A pushout of a flat algebra is flat. -/
theorem flat_of_pushout [Module.Flat P A] (hbij : Function.Bijective (productMap f g)) :
    f.toRingHom.Flat := by
  have h₁ : (includeLeft : C →ₐ[P] C ⊗[P] A).toRingHom.Flat := by
    show (algebraMap C (C ⊗[P] A)).Flat
    exact RingHom.flat_algebraMap_iff.2 inferInstance
  have h₂ : (productMap f g).toRingHom.Flat := RingHom.Flat.of_bijective hbij
  rw [show f.toRingHom = (productMap f g).toRingHom.comp
      (includeLeft : C →ₐ[P] C ⊗[P] A).toRingHom from
    (congrArg AlgHom.toRingHom (productMap_left f g)).symm]
  exact RingHom.Flat.comp h₁ h₂

variable [Module.Flat P C] {e : P} {I : Ideal A} {K : Ideal C}
  [Module (P ⧸ Ideal.span {e}) (C ⧸ K.restrictScalars P)]
  [IsScalarTower P (P ⧸ Ideal.span {e}) (C ⧸ K.restrictScalars P)]
  [Module.Flat (P ⧸ Ideal.span {e}) (C ⧸ K.restrictScalars P)]

omit [Module.Flat P C] in
/-- **The two ideals meet in `e` and their product.** -/
theorem inf_le_span_sup_mul_of_pushout (hbij : Function.Bijective (productMap f g))
    (hI : algebraMap P A e ∈ I) :
    I.map g ⊓ K.map f ≤ Ideal.span {algebraMap P T e} ⊔ I.map g * K.map f := by
  rintro x ⟨hx, hx'⟩
  obtain ⟨z, rfl⟩ := hbij.2 x
  rw [← map_productMap_includeRight (f := f)] at hx
  rw [← map_productMap_includeLeft (g := g)] at hx'
  have hker : RingHom.ker (productMap f g).toRingHom = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).1 hbij.1
  have key {J : Ideal (C ⊗[P] A)} (h : productMap f g z ∈ J.map (productMap f g)) : z ∈ J := by
    obtain ⟨y, hy, e⟩ := (Ideal.mem_map_iff_of_surjective _ hbij.2).1 h
    rwa [← hbij.1 e]
  have := Ideal.mem_map_of_mem (productMap f g)
    (inf_le_span_sup_mul (e := e) I K hI ⟨key hx, key hx'⟩)
  rwa [Ideal.map_sup, Ideal.map_mul, map_productMap_includeRight, map_productMap_includeLeft,
    Ideal.map_span, Set.image_singleton, (productMap f g).commutes] at this

/-- **`e` times a function is in the product only if it is in the sum.** -/
theorem mem_sup_of_mul_mem_mul_of_pushout (hbij : Function.Bijective (productMap f g))
    (hI : algebraMap P A e ∈ I) (hA : IsSMulRegular A e) {a : T}
    (ha : algebraMap P T e * a ∈ I.map g * K.map f) : a ∈ I.map g ⊔ K.map f := by
  obtain ⟨z, rfl⟩ := hbij.2 a
  have ha' : productMap f g (algebraMap P (C ⊗[P] A) e * z) ∈
      ((I.map (includeRight : A →ₐ[P] C ⊗[P] A)) *
        K.map (includeLeft : C →ₐ[P] C ⊗[P] A)).map (productMap f g) := by
    rw [Ideal.map_mul, map_productMap_includeRight, map_productMap_includeLeft, map_mul,
      (productMap f g).commutes]
    exact ha
  obtain ⟨y, hy, hyz⟩ := (Ideal.mem_map_iff_of_surjective _ hbij.2).1 ha'
  rw [hbij.1 hyz] at hy
  have := Ideal.mem_map_of_mem (productMap f g) (mem_sup_of_mul_mem_mul I K hI hA hy)
  rwa [Ideal.map_sup, map_productMap_includeRight, map_productMap_includeLeft] at this

end AlgHom

namespace Algebra.TensorProduct

variable {k P R Q : Type*} [CommRing k] [CommRing P] [CommRing R] [CommRing Q] [Algebra k P]
  [Algebra k R] [Algebra k Q] [Algebra P (R ⊗[k] P)] [IsScalarTower k P (R ⊗[k] P)]

/-- **Three factors are generated by the middle one with each outer one.** -/
theorem bijective_productMap_middle
    (hP : ∀ p, algebraMap P (R ⊗[k] P) p = (1 : R) ⊗ₜ[k] p)
    (f : R ⊗[k] P →ₐ[P] P ⊗[k] (R ⊗[k] Q)) (g : P ⊗[k] Q →ₐ[P] P ⊗[k] (R ⊗[k] Q))
    (hf : ∀ r, f (r ⊗ₜ 1) = 1 ⊗ₜ (r ⊗ₜ 1)) (hg : ∀ s, g (1 ⊗ₜ s) = 1 ⊗ₜ (1 ⊗ₜ s)) :
    Function.Bijective (productMap f g) := by
  let a : R →ₐ[k] (R ⊗[k] P) ⊗[P] (P ⊗[k] Q) :=
    ((includeLeft : R ⊗[k] P →ₐ[P] _).restrictScalars k).comp includeLeft
  let b : P →ₐ[k] (R ⊗[k] P) ⊗[P] (P ⊗[k] Q) := IsScalarTower.toAlgHom k P _
  let c : Q →ₐ[k] (R ⊗[k] P) ⊗[P] (P ⊗[k] Q) :=
    ((includeRight : P ⊗[k] Q →ₐ[P] _).restrictScalars k).comp includeRight
  let ψ := productMap b (productMap a c)
  let Θ := (productMap f g).restrictScalars k
  have h₁ : Θ.comp ψ = AlgHom.id k _ := by
    refine ext (AlgHom.ext fun p => ?_) (ext (AlgHom.ext fun r => ?_) (AlgHom.ext fun s => ?_))
    · show productMap f g (b p * productMap a c 1) = p ⊗ₜ 1
      rw [map_one, mul_one]
      exact (productMap f g).commutes p
    · show productMap f g (b 1 * (a r * c 1)) = 1 ⊗ₜ (r ⊗ₜ 1)
      rw [map_one, map_one, one_mul, mul_one]
      show productMap f g ((r ⊗ₜ 1) ⊗ₜ 1) = _
      rw [productMap_apply_tmul, map_one, mul_one, hf]
    · show productMap f g (b 1 * (a 1 * c s)) = 1 ⊗ₜ (1 ⊗ₜ s)
      rw [map_one, map_one, one_mul, one_mul]
      show productMap f g (1 ⊗ₜ (1 ⊗ₜ s)) = _
      rw [productMap_apply_tmul, map_one, one_mul, hg]
  have hψ (p : P) : ψ (algebraMap P _ p) = algebraMap P _ p := by
    show b p * productMap a c 1 = _
    rw [map_one, mul_one]
    rfl
  have h₂ : ∀ z, ψ (Θ z) = z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul u v =>
      have hu : ∀ u, ψ (f u) = u ⊗ₜ[P] 1 := fun u => by
        induction u using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => rw [map_add, map_add, hx, hy, TensorProduct.add_tmul]
        | tmul r p =>
          have e : r ⊗ₜ[k] p = r ⊗ₜ[k] 1 * algebraMap P (R ⊗[k] P) p := by
            rw [hP, tmul_mul_tmul, mul_one, one_mul]
          rw [e, map_mul, f.commutes, map_mul, hψ, hf]
          show b 1 * (a r * c 1) * _ = _
          rw [map_one, map_one, one_mul, mul_one, show a r = (r ⊗ₜ[k] (1 : P)) ⊗ₜ[P] 1 from rfl,
            algebraMap_apply, tmul_mul_tmul, mul_one]
      have hv : ∀ v, ψ (g v) = 1 ⊗ₜ[P] v := fun v => by
        induction v using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => rw [map_add, map_add, hx, hy, TensorProduct.tmul_add]
        | tmul p s =>
          have e : p ⊗ₜ[k] s = algebraMap P (P ⊗[k] Q) p * (1 ⊗ₜ[k] s) := by
            rw [algebraMap_apply, tmul_mul_tmul, mul_one, one_mul]
            rfl
          rw [e, map_mul, g.commutes, map_mul, hψ, hg]
          show _ * (b 1 * (a 1 * c s)) = _
          rw [map_one, map_one, one_mul, one_mul]
          rw [← (includeRight : P ⊗[k] Q →ₐ[P] (R ⊗[k] P) ⊗[P] (P ⊗[k] Q)).commutes p]
          exact (map_mul (includeRight : P ⊗[k] Q →ₐ[P] (R ⊗[k] P) ⊗[P] (P ⊗[k] Q)) _ _).symm
      show ψ (f u * g v) = _
      rw [map_mul, hu, hv, tmul_mul_tmul, mul_one, one_mul]
  exact ⟨fun x y h => by rw [← h₂ x, ← h₂ y, show Θ x = Θ y from h],
    fun t => ⟨ψ t, DFunLike.congr_fun h₁ t⟩⟩

end Algebra.TensorProduct
