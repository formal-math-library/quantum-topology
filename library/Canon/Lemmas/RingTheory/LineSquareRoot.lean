import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# The double cover of a line with trivial square

Let two be invertible in `A` and let `L` be an invertible module with an isomorphism `s` of its
square with `A`.  Then `A ⊕ L` is an étale algebra over `A`, surjective on spectra, and it is
universal among the algebras with a linear map from `L` that multiplies as `s` does.  Over it `L`
has a generator whose square is one.

## Main results

* `Module.Invertible.exists_doubleCover`: the algebra.
* `Module.Invertible.existsUnique_generator`: the generator.
-/

universe u

open CategoryTheory TensorProduct

noncomputable section

namespace Module.Invertible

variable {A L : Type u} [CommRing A] [AddCommGroup L] [Module A L]

/-- The module `A ⊕ L`, with the multiplication of `L` that a form on it gives. -/
@[ext]
structure DoubleCover (s : L ⊗[A] L →ₗ[A] A) : Type u where
  /-- The scalar. -/
  scalar : A
  /-- The vector. -/
  vector : L

namespace DoubleCover

variable {s : L ⊗[A] L →ₗ[A] A}

/-- The pair of a scalar and a vector. -/
def equivProd : DoubleCover s ≃ A × L where
  toFun x := (x.scalar, x.vector)
  invFun x := ⟨x.1, x.2⟩

instance : AddCommGroup (DoubleCover s) :=
  equivProd.addCommGroup

instance : Mul (DoubleCover s) :=
  ⟨fun x y => ⟨x.scalar * y.scalar + s (x.vector ⊗ₜ y.vector),
    x.scalar • y.vector + y.scalar • x.vector⟩⟩

instance : One (DoubleCover s) :=
  ⟨⟨1, 0⟩⟩

variable (x y z : DoubleCover s)

@[simp] theorem scalar_add : (x + y).scalar = x.scalar + y.scalar := rfl
@[simp] theorem vector_add : (x + y).vector = x.vector + y.vector := rfl
@[simp] theorem scalar_zero : (0 : DoubleCover s).scalar = 0 := rfl
@[simp] theorem vector_zero : (0 : DoubleCover s).vector = 0 := rfl
@[simp] theorem scalar_one : (1 : DoubleCover s).scalar = 1 := rfl
@[simp] theorem vector_one : (1 : DoubleCover s).vector = 0 := rfl
@[simp] theorem scalar_mul :
    (x * y).scalar = x.scalar * y.scalar + s (x.vector ⊗ₜ y.vector) := rfl
@[simp] theorem vector_mul :
    (x * y).vector = x.scalar • y.vector + y.scalar • x.vector := rfl

variable [Module.Invertible A L]

variable (s) in
/-- In a line the form moves from one side to the other. -/
theorem form_smul (x y z : L) : s (x ⊗ₜ y) • z = s (y ⊗ₜ z) • x := by
  let h : L ⊗[A] L →ₗ[A] L := TensorProduct.lift
    (LinearMap.mk₂ A (fun x z => s (x ⊗ₜ y) • z)
      (fun a b z => by simp [TensorProduct.add_tmul, add_smul])
      (fun c a z => by rw [← TensorProduct.smul_tmul', map_smul, smul_assoc]) (fun a b z => by simp)
      (fun c a z => smul_comm _ _ _))
  have := congrArg h (tmul_comm (R := A) (m₁ := x) (m₂ := z))
  simp only [h, TensorProduct.lift.tmul, LinearMap.mk₂_apply] at this
  rw [this, tmul_comm (m₁ := y)]

instance : CommRing (DoubleCover s) :=
  { (inferInstance : AddCommGroup (DoubleCover s)), (inferInstance : Mul (DoubleCover s)),
    (inferInstance : One (DoubleCover s)) with
    left_distrib := fun x y z => DoubleCover.ext
      (by simp [TensorProduct.tmul_add]; ring) (by simp; module)
    right_distrib := fun x y z => DoubleCover.ext
      (by simp [TensorProduct.add_tmul]; ring) (by simp; module)
    zero_mul := fun x => by ext <;> simp
    mul_zero := fun x => by ext <;> simp
    mul_assoc := fun x y z => DoubleCover.ext
      (by simp [TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul']; ring)
      (by simp [add_smul, mul_smul, form_smul s x.vector]; module)
    one_mul := fun x => by ext <;> simp
    mul_one := fun x => by ext <;> simp
    mul_comm := fun x y => DoubleCover.ext
      (by simp [mul_comm, tmul_comm (m₁ := x.vector)]) (by simp [add_comm]) }

instance : Algebra A (DoubleCover s) where
  algebraMap :=
    { toFun := fun a => ⟨a, 0⟩
      map_one' := rfl
      map_mul' := fun a b => by ext <;> simp
      map_zero' := rfl
      map_add' := fun a b => by ext <;> simp }
  smul a x := ⟨a * x.scalar, a • x.vector⟩
  commutes' _ _ := mul_comm _ _
  smul_def' a x := DoubleCover.ext
    (show a * x.scalar = a * x.scalar + s (0 ⊗ₜ x.vector) by simp)
    (show a • x.vector = a • x.vector + x.scalar • (0 : L) by simp)

@[simp] theorem scalar_algebraMap (a : A) : (algebraMap A (DoubleCover s) a).scalar = a := rfl
@[simp] theorem vector_algebraMap (a : A) : (algebraMap A (DoubleCover s) a).vector = 0 := rfl
@[simp] theorem scalar_smul (a : A) : (a • x).scalar = a * x.scalar := rfl
@[simp] theorem vector_smul (a : A) : (a • x).vector = a • x.vector := rfl

variable (s) in
/-- The module of the double cover. -/
def linearEquiv : DoubleCover s ≃ₗ[A] A × L :=
  { equivProd with
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

variable (s) in
/-- The line in its double cover. -/
def incl : L →ₗ[A] DoubleCover s where
  toFun x := ⟨0, x⟩
  map_add' x y := by ext <;> simp
  map_smul' a x := by ext <;> simp

/-- The line multiplies as the form does. -/
theorem incl_mul_incl (x y : L) : incl s x * incl s y = algebraMap A _ (s (x ⊗ₜ y)) := by
  ext <;> simp [incl]

/-- An element is the sum of its scalar and its vector. -/
theorem eq_add (x : DoubleCover s) : x = algebraMap A _ x.scalar + incl s x.vector := by
  ext <;> simp [incl]

variable {C : Type*} [CommRing C] [Algebra A C]

/-- The map of algebras of a linear map that multiplies as the form does. -/
def lift (ψ : L →ₗ[A] C) (h : ∀ x y, ψ x * ψ y = algebraMap A C (s (x ⊗ₜ y))) :
    DoubleCover s →ₐ[A] C where
  toFun x := algebraMap A C x.scalar + ψ x.vector
  map_one' := by simp
  map_mul' x y := by
    simp only [scalar_mul, vector_mul, map_add, map_mul, map_smul, Algebra.smul_def, ← h]
    ring
  map_zero' := by simp
  map_add' x y := by
    simp only [scalar_add, vector_add, map_add]
    ring
  commutes' a := by simp

/-- The map extends the linear map. -/
theorem lift_incl (ψ : L →ₗ[A] C) (h) (x : L) : lift (s := s) ψ h (incl s x) = ψ x := by
  simp [lift, incl]

/-- A map of algebras is fixed by its values on the line. -/
theorem algHom_ext {f g : DoubleCover s →ₐ[A] C} (h : ∀ x, f (incl s x) = g (incl s x)) : f = g :=
  AlgHom.ext fun x => by rw [eq_add x, map_add, map_add, f.commutes, g.commutes, h]

omit [Module.Invertible A L] in
/-- The element of the square that the form sends to one, a basis of it. -/
theorem exists_sq_eq_one (hs : Function.Bijective s) : ∃ t, s t = 1 ∧ ∀ u, u = s u • t := by
  obtain ⟨t, ht⟩ := hs.2 1
  exact ⟨t, ht, fun u => hs.1 (by rw [map_smul, ht, smul_eq_mul, mul_one])⟩

/-- The double cover of a line is formally étale where two is invertible. -/
theorem formallyEtale (hs : Function.Bijective s) (h₂ : IsUnit (2 : A)) :
    Algebra.FormallyEtale A (DoubleCover s) := by
  obtain ⟨t, ht, htu⟩ := exists_sq_eq_one hs
  refine Algebra.FormallyEtale.iff_comp_bijective.2 fun B _ _ I hI => ⟨fun f g h => ?_, fun f => ?_⟩
  · have hsq {a b : B} (ha : a ∈ I) (hb : b ∈ I) : a * b = 0 := by
      simpa [← pow_two, hI] using Ideal.mul_mem_mul ha hb
    let φ : L →ₗ[A] B := f.toLinearMap ∘ₗ incl s
    let δ : L →ₗ[A] B := g.toLinearMap ∘ₗ incl s - φ
    have hφ (x y : L) : φ x * φ y = algebraMap A B (s (x ⊗ₜ y)) := by
      simp [φ, ← map_mul, incl_mul_incl]
    have hδI (x : L) : δ x ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      simpa [δ, φ, sub_eq_zero] using (DFunLike.congr_fun h (incl s x)).symm
    have hδ (x y : L) : φ x * δ y = - (δ x * φ y) := by
      have h₁ : (φ x + δ x) * (φ y + δ y) = φ x * φ y := by
        rw [hφ]
        simp [δ, ← map_mul, incl_mul_incl]
      linear_combination h₁ - hsq (hδI x) (hδI y)
    let E : L ⊗[A] L →ₗ[A] B := LinearMap.mul' A B ∘ₗ TensorProduct.map φ δ
    have h₁ (u : L ⊗[A] L) (z : L) : algebraMap A B (s u) * δ z = - (E u * φ z) := by
      induction u with
      | zero => simp
      | add u v hu hv => simp only [map_add, add_mul, hu, hv]; ring
      | tmul x y =>
        rw [← hφ, mul_assoc, hδ]
        simp [E, mul_assoc]
    have h₂' (u : L ⊗[A] L) : E u = - (E t * algebraMap A B (s u)) := by
      induction u with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]; ring
      | tmul x y =>
        have := h₁ t y
        rw [ht, map_one, one_mul] at this
        simp only [E, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply] at this ⊢
        rw [this, ← hφ]
        ring
    have hE : E t = 0 := by
      have h₃ := h₂' t
      rw [ht, map_one, mul_one, eq_neg_iff_add_eq_zero, ← two_mul] at h₃
      have := h₂.map (algebraMap A B)
      rw [map_ofNat] at this
      exact (this.mul_right_eq_zero).1 h₃
    refine algHom_ext fun x => ?_
    have := h₁ t x
    rw [ht, map_one, one_mul, hE, zero_mul, neg_zero] at this
    exact (sub_eq_zero.1 this).symm
  · let φ : L →ₗ[A] B ⧸ I := f.toLinearMap ∘ₗ incl s
    obtain ⟨ψ, hψ⟩ := Module.projective_lifting_property (Ideal.Quotient.mkₐ A I).toLinearMap φ
      (Ideal.Quotient.mkₐ_surjective A I)
    let E : L ⊗[A] L →ₗ[A] B :=
      LinearMap.mul' A B ∘ₗ TensorProduct.map ψ ψ - Algebra.linearMap A B ∘ₗ s
    have hψ' (x : L) : Ideal.Quotient.mk I (ψ x) = f (incl s x) := DFunLike.congr_fun hψ x
    have hEI (u : L ⊗[A] L) : E u ∈ I := by
      induction u with
      | zero => simp
      | add u v hu hv => rw [map_add]; exact I.add_mem hu hv
      | tmul x y =>
        rw [← Ideal.Quotient.eq_zero_iff_mem,
          show E (x ⊗ₜ y) = ψ x * ψ y - algebraMap A B (s (x ⊗ₜ y)) by simp [E], map_sub, map_mul,
          hψ', hψ', ← map_mul, incl_mul_incl, AlgHom.commutes, sub_eq_zero]
        rfl
    obtain ⟨b, hb⟩ := h₂.exists_right_inv
    have hb' : 2 * algebraMap A B b = 1 := by
      rw [← map_ofNat (algebraMap A B), ← map_mul, hb, map_one]
    have hsq : E t * E t = 0 := by
      simpa [← pow_two, hI] using Ideal.mul_mem_mul (hEI t) (hEI t)
    have hE (x y : L) : ψ x * ψ y = algebraMap A B (s (x ⊗ₜ y)) * (1 + E t) := by
      have : E (x ⊗ₜ y) = algebraMap A B (s (x ⊗ₜ y)) * E t := by
        conv_lhs => rw [htu (x ⊗ₜ y), map_smul, Algebra.smul_def]
      rw [mul_add, ← this]
      simp [E]
    have h (x y : L) : (LinearMap.mulLeft A (1 - algebraMap A B b * E t) ∘ₗ ψ) x *
        (LinearMap.mulLeft A (1 - algebraMap A B b * E t) ∘ₗ ψ) y =
          algebraMap A B (s (x ⊗ₜ y)) := by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
      linear_combination (1 - algebraMap A B b * E t) ^ 2 * hE x y +
        algebraMap A B (s (x ⊗ₜ y)) * ((algebraMap A B b ^ 2 * (1 + E t) - 1) * hsq -
          (1 + E t) * E t * hb')
    refine ⟨lift _ h, algHom_ext fun x => ?_⟩
    change Ideal.Quotient.mkₐ A I (lift _ h (incl s x)) = _
    rw [lift_incl]
    simp [hψ', Ideal.Quotient.eq_zero_iff_mem.2 (hEI t)]

end DoubleCover

/-- **The étale double cover of a line**: on it the line has a generator whose square is one, and it
is universal for this. -/
theorem exists_doubleCover {k : Type u} [CommRing k] {A : CommAlgCat.{u} k} {L : Type u}
    [AddCommGroup L] [Module A L] [Module.Invertible A L] {s : L ⊗[A] L →ₗ[A] A}
    (hs : Function.Bijective s) (h₂ : IsUnit (2 : A)) :
    ∃ (B : CommAlgCat.{u} k) (c : A ⟶ B) (i : L →ₛₗ[c.hom.toRingHom] B),
      c.hom.toRingHom.Etale ∧ Function.Surjective (PrimeSpectrum.comap c.hom.toRingHom) ∧
      (∀ x y, i x * i y = c.hom (s (x ⊗ₜ y))) ∧
      ∀ (C : CommAlgCat.{u} k) (f : A ⟶ C) (j : L →ₛₗ[f.hom.toRingHom] C),
        (∀ x y, j x * j y = f.hom (s (x ⊗ₜ y))) →
        ∃! g : B ⟶ C, c ≫ g = f ∧ ∀ x, g.hom (i x) = j x := by
  have := Module.finitePresentation_of_projective A (A × L)
  have : Module.FinitePresentation A (DoubleCover s) :=
    Module.FinitePresentation.of_equiv (DoubleCover.linearEquiv s).symm
  have : Algebra.FinitePresentation A (DoubleCover s) := .of_finitePresentation A _
  have := DoubleCover.formallyEtale hs h₂
  have : Algebra.Etale A (DoubleCover s) := .mk inferInstance inferInstance
  have : FaithfulSMul A (DoubleCover s) :=
    (faithfulSMul_iff_algebraMap_injective A _).2 fun a b h => congrArg DoubleCover.scalar h
  let _ : Algebra k (DoubleCover s) := .compHom _ (algebraMap k A)
  have : IsScalarTower k A (DoubleCover s) := .of_algebraMap_eq' rfl
  refine ⟨.of k (DoubleCover s), CommAlgCat.ofHom (IsScalarTower.toAlgHom k A _),
    { DoubleCover.incl s with
      map_smul' := fun a x => ((DoubleCover.incl s).map_smul a x).trans (Algebra.smul_def a _) },
    RingHom.etale_algebraMap.2 ‹_›, Algebra.IsIntegral.comap_surjective _ _,
    DoubleCover.incl_mul_incl, fun C f j hj => ?_⟩
  let _ : Algebra A C := f.hom.toRingHom.toAlgebra
  have : IsScalarTower k A C := .of_algebraMap_eq' f.hom.comp_algebraMap.symm
  let ψ : L →ₗ[A] C := { j with map_smul' := fun a x => j.map_smulₛₗ a x }
  refine ⟨CommAlgCat.ofHom ((DoubleCover.lift ψ hj).restrictScalars k),
    ⟨CommAlgCat.hom_ext (AlgHom.ext (DoubleCover.lift ψ hj).commutes), DoubleCover.lift_incl ψ hj⟩,
    fun g hg => CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)⟩
  let g' : DoubleCover s →ₐ[A] C :=
    { g.hom.toRingHom with commutes' := fun a => congrArg (fun h => h.hom a) hg.1 }
  exact DFunLike.congr_fun (DoubleCover.algHom_ext (f := g') (g := DoubleCover.lift ψ hj) fun x =>
    (hg.2 x).trans (DoubleCover.lift_incl ψ hj x).symm) x

/-- **Over a cover on which a line has a generator of square one**: a map of the line has one value
at the generator. -/
theorem existsUnique_generator {B N : Type*} [CommRing B] {c : A →+* B} [Module.Invertible A L]
    {s : L ⊗[A] L →ₗ[A] A} (hs : Function.Surjective s) (i : L →ₛₗ[c] B)
    (hi : ∀ x y, i x * i y = c (s (x ⊗ₜ y))) [AddCommGroup N] [Module B N] (φ : L →ₛₗ[c] N) :
    ∃! e : N, ∀ z, φ z = i z • e := by
  obtain ⟨t, ht⟩ := hs 1
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset t
  rw [map_sum] at ht
  refine ⟨∑ p ∈ S, i p.2 • φ p.1, fun z => ?_, fun e he => ?_⟩
  · have h (p : L × L) : i z • i p.2 • φ p.1 = φ (s (p.1 ⊗ₜ p.2) • z) := by
      rw [smul_smul, hi, ← map_smulₛₗ, DoubleCover.form_smul, tmul_comm]
    rw [Finset.smul_sum, Finset.sum_congr rfl fun p _ => h p, ← map_sum, ← Finset.sum_smul, ht,
      one_smul]
  · have h (p : L × L) : i p.2 • φ p.1 = c (s (p.1 ⊗ₜ p.2)) • e := by
      rw [he, smul_smul, mul_comm, hi]
    rw [Finset.sum_congr rfl fun p _ => h p, ← Finset.sum_smul, ← map_sum, ht, map_one, one_smul]

end Module.Invertible
