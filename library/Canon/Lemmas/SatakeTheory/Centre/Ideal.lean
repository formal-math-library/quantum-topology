/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.RingTheory.HopfAlgebra.Center
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Existence of the centre of an affine group scheme over a field

A point `g` of `G = Spec A` in `R` is central after every change of the algebra exactly when it
commutes with the universal point in `R ⊗ A`, that is, when `g ⊗ 1` kills the difference of the
comultiplication and the opposite comultiplication.  In a basis of `A` over the field this is the
vanishing of `g` on the ideal spanned by the coefficients of that difference, which is a Hopf
ideal, since central points form a subgroup.

## Main results

* `SatakeTheory.exists_isCenterPair_center`: every commutative Hopf algebra over a field has an
  ideal cutting out the centre.
-/

noncomputable section

universe u

open scoped TensorProduct
open WithConv

namespace SatakeTheory

variable {k : Type*} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {R : Type u} [CommRing R] [Algebra k R]

/-- The point `g` is central after every change of the algebra. -/
def IsCentralPoint (g : WithConv (A →ₐ[k] R)) : Prop :=
  ∀ (S : Type u) [CommRing S] [Algebra k S] (φ : R →ₐ[k] S) (h : WithConv (A →ₐ[k] S)),
    toConv (φ.comp g.ofConv) * h = h * toConv (φ.comp g.ofConv)

/-- The difference of the comultiplication and the opposite comultiplication. -/
def comulSkew : A →ₗ[k] A ⊗[k] A :=
  Coalgebra.comul - (TensorProduct.comm k A A).toLinearMap ∘ₗ Coalgebra.comul

/-- A product with the second factor is evaluation of both on the comultiplication, and the
product in the other order evaluation on the opposite one. -/
theorem convMul_includeRight_apply {S : Type u} [CommRing S] [Algebra k S] (φ : R →ₐ[k] S)
    (g : WithConv (A →ₐ[k] R)) (h : WithConv (A →ₐ[k] S)) (a : A) :
    (toConv (φ.comp g.ofConv) * h) a - (h * toConv (φ.comp g.ofConv)) a =
      Algebra.TensorProduct.lift φ h.ofConv (fun _ _ => .all ..)
        (Algebra.TensorProduct.map g.ofConv (AlgHom.id k A) (comulSkew a)) := by
  have key : ∀ x : A ⊗[k] A,
      Algebra.TensorProduct.lift (φ.comp g.ofConv) h.ofConv (fun _ _ => .all ..) x -
        Algebra.TensorProduct.lift h.ofConv (φ.comp g.ofConv) (fun _ _ => .all ..) x =
      Algebra.TensorProduct.lift φ h.ofConv (fun _ _ => .all ..)
        (Algebra.TensorProduct.map g.ofConv (AlgHom.id k A)
          (x - TensorProduct.comm k A A x)) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp [map_sub, Algebra.TensorProduct.lift_tmul, mul_comm]
    | add x y hx hy =>
      simp only [map_add, map_sub] at hx hy ⊢
      linear_combination hx + hy
  rw [AlgHom.convMul_apply, AlgHom.convMul_apply]
  exact key _

/-- A point is central exactly when it kills the skew part of the comultiplication. -/
theorem isCentralPoint_iff_map_comulSkew (g : WithConv (A →ₐ[k] R)) :
    IsCentralPoint g ↔
      ∀ a, Algebra.TensorProduct.map g.ofConv (AlgHom.id k A) (comulSkew a) = 0 := by
  refine ⟨fun hg a => ?_, fun hg S _ _ φ h => WithConv.ext (AlgHom.ext fun a => ?_)⟩
  · have h := hg (R ⊗[k] A) Algebra.TensorProduct.includeLeft
      (toConv Algebra.TensorProduct.includeRight)
    have := convMul_includeRight_apply
      (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] A) g
      (toConv Algebra.TensorProduct.includeRight) a
    rw [h, sub_self, ofConv_toConv, Algebra.TensorProduct.lift_includeLeft_includeRight] at this
    exact this.symm
  · exact sub_eq_zero.1 ((convMul_includeRight_apply φ g h a).trans (by rw [hg a, map_zero]))

variable (k A) in
/-- The ideal spanned by the coefficients of the skew part of the comultiplication. -/
def centreIdeal : Ideal A :=
  Ideal.span (Set.range fun p : A × Module.Free.ChooseBasisIndex k A =>
    TensorProduct.equivFinsuppOfBasisRight (Module.Free.chooseBasis k A) (comulSkew p.1) p.2)

/-- Coefficients in a basis of the second factor commute with maps of the first. -/
theorem equivFinsuppOfBasisRight_map {ι : Type*} [DecidableEq ι] (b : Module.Basis ι k A)
    (g : A →ₐ[k] R) (x : A ⊗[k] A) (i : ι) :
    TensorProduct.equivFinsuppOfBasisRight b
        (Algebra.TensorProduct.map g (AlgHom.id k A) x) i =
      g (TensorProduct.equivFinsuppOfBasisRight b x i) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a c => simp [map_smul]
  | add x y hx hy => simp [hx, hy]

/-- The central points are those that vanish on the ideal of the centre. -/
theorem forall_mem_centreIdeal_iff (g : WithConv (A →ₐ[k] R)) :
    (∀ a ∈ centreIdeal k A, g.ofConv a = 0) ↔ IsCentralPoint g := by
  classical
  rw [isCentralPoint_iff_map_comulSkew]
  refine ⟨fun h a => ?_, fun h => ?_⟩
  · refine (TensorProduct.equivFinsuppOfBasisRight
      (Module.Free.chooseBasis k A)).map_eq_zero_iff.1 (Finsupp.ext fun i => ?_)
    rw [equivFinsuppOfBasisRight_map]
    exact h _ (Ideal.subset_span ⟨(a, i), rfl⟩)
  · intro a ha
    refine Submodule.span_induction ?_ (map_zero _) (fun x y _ _ hx hy => ?_)
      (fun c x _ hx => ?_) ha
    · rintro _ ⟨⟨a, i⟩, rfl⟩
      rw [← equivFinsuppOfBasisRight_map, h a, map_zero, Finsupp.zero_apply]
    · rw [map_add, hx, hy, add_zero]
    · rw [smul_eq_mul, map_mul, hx, mul_zero]

/-- Moving a central point along a map keeps it central. -/
theorem IsCentralPoint.comp {g : WithConv (A →ₐ[k] R)} (hg : IsCentralPoint g)
    {S : Type u} [CommRing S] [Algebra k S] (φ : R →ₐ[k] S) :
    IsCentralPoint (toConv (φ.comp g.ofConv)) :=
  fun T _ _ ψ h => by
    rw [ofConv_toConv, ← AlgHom.comp_assoc]
    exact hg T (ψ.comp φ) h

/-- A product of central points is central. -/
theorem IsCentralPoint.mul {g g' : WithConv (A →ₐ[k] R)} (hg : IsCentralPoint g)
    (hg' : IsCentralPoint g') : IsCentralPoint (g * g') := fun S _ _ φ h => by
  rw [AlgHom.comp_convMul_distrib, toConv_ofConv]
  exact Commute.mul_left (hg S φ h) (hg' S φ h)

/-- The neutral point is central. -/
theorem isCentralPoint_one : IsCentralPoint (1 : WithConv (A →ₐ[k] R)) := fun S _ _ φ h => by
  have : toConv (φ.comp (1 : WithConv (A →ₐ[k] R)).ofConv) = 1 :=
    WithConv.ext (AlgHom.ext fun a => by simp [AlgHom.convOne_def])
  rw [this, one_mul, mul_one]

/-- The antipode gives left inverses of points. -/
theorem convMul_comp_antipode_left {S : Type u} [CommRing S] [Algebra k S] (x : A →ₐ[k] S) :
    toConv (x.comp (HopfAlgebra.antipodeAlgHom k A)) * toConv x = 1 := by
  have h := AlgHom.comp_convMul_distrib x (toConv (HopfAlgebra.antipodeAlgHom k A))
    (toConv (AlgHom.id k A))
  rw [AlgHom.antipode_id_cancel, AlgHom.comp_id] at h
  exact WithConv.ofConv_injective (h.symm.trans (AlgHom.ext fun a => by simp [AlgHom.convOne_def]))

/-- The antipode gives right inverses of points. -/
theorem convMul_comp_antipode_right {S : Type u} [CommRing S] [Algebra k S] (x : A →ₐ[k] S) :
    toConv x * toConv (x.comp (HopfAlgebra.antipodeAlgHom k A)) = 1 := by
  have h := AlgHom.comp_convMul_distrib x (toConv (AlgHom.id k A))
    (toConv (HopfAlgebra.antipodeAlgHom k A))
  have h₁ : toConv (AlgHom.id k A) * toConv (HopfAlgebra.antipodeAlgHom k A) = 1 :=
    WithConv.ofConv_injective (AlgHom.toLinearMap_injective (WithConv.toConv_injective
      (by rw [AlgHom.toLinearMap_convMul, AlgHom.toLinearMap_convOne]
          simp [LinearMap.id_mul_antipode])))
  rw [h₁, AlgHom.comp_id] at h
  exact WithConv.ofConv_injective (h.symm.trans (AlgHom.ext fun a => by simp [AlgHom.convOne_def]))

/-- Inverses of central points are central. -/
theorem IsCentralPoint.inv {g : WithConv (A →ₐ[k] R)} (hg : IsCentralPoint g) :
    IsCentralPoint (toConv (g.ofConv.comp (HopfAlgebra.antipodeAlgHom k A))) :=
  fun S _ _ φ h => by
    rw [ofConv_toConv, ← AlgHom.comp_assoc]
    have hx := hg S φ h
    generalize φ.comp g.ofConv = x at hx ⊢
    have h₁ : toConv (x.comp (HopfAlgebra.antipodeAlgHom k A)) * toConv x = 1 :=
      convMul_comp_antipode_left x
    have h₂ : toConv x * toConv (x.comp (HopfAlgebra.antipodeAlgHom k A)) = 1 :=
      convMul_comp_antipode_right x
    generalize toConv (x.comp (HopfAlgebra.antipodeAlgHom k A)) = y at h₁ h₂ ⊢
    calc y * h = y * (h * (toConv x * y)) := by rw [h₂, mul_one]
      _ = y * (h * toConv x * y) := by simp only [mul_assoc]
      _ = y * (toConv x * h * y) := by rw [hx]
      _ = y * toConv x * (h * y) := by simp only [mul_assoc]
      _ = h * y := by rw [h₁, one_mul]

/-- The square of a quotient map, as an algebra map. -/
theorem map_mkQ_eq_lift (I : Ideal A) (x : A ⊗[k] A) :
    TensorProduct.map (I.restrictScalars k).mkQ (I.restrictScalars k).mkQ x =
      Algebra.TensorProduct.lift
        (Algebra.TensorProduct.includeLeft.comp (Ideal.Quotient.mkₐ k I))
        ((Algebra.TensorProduct.includeRight :
          (A ⧸ I) →ₐ[k] (A ⧸ I) ⊗[k] (A ⧸ I)).comp (Ideal.Quotient.mkₐ k I))
        (fun _ _ => .all ..) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]; rfl
  | tmul a b =>
    simp only [TensorProduct.map_tmul, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]; rfl

/-- The product of the two points of the square of a quotient. -/
def squarePoint (I : Ideal A) : WithConv (A →ₐ[k] (A ⧸ I) ⊗[k] (A ⧸ I)) :=
  toConv (Algebra.TensorProduct.includeLeft.comp (Ideal.Quotient.mkₐ k I)) *
    toConv ((Algebra.TensorProduct.includeRight :
      (A ⧸ I) →ₐ[k] (A ⧸ I) ⊗[k] (A ⧸ I)).comp (Ideal.Quotient.mkₐ k I))

/-- It is central when the quotient point is. -/
theorem isCentralPoint_convMul_include (I : Ideal A)
    (hI : IsCentralPoint (toConv (Ideal.Quotient.mkₐ k I))) :
    IsCentralPoint (squarePoint (k := k) I) := by
  have h₁ := hI.comp (Algebra.TensorProduct.includeLeft : (A ⧸ I) →ₐ[k] (A ⧸ I) ⊗[k] (A ⧸ I))
  have h₂ := hI.comp (Algebra.TensorProduct.includeRight : (A ⧸ I) →ₐ[k] (A ⧸ I) ⊗[k] (A ⧸ I))
  rw [ofConv_toConv] at h₁ h₂
  exact h₁.mul h₂

/-- An ideal whose vanishing cuts out the central points is a Hopf ideal. -/
theorem isHopfIdeal_of_isCentralPoint_iff (I : Ideal A)
    (h : ∀ (R : Type u) [CommRing R] [Algebra k R] (g : WithConv (A →ₐ[k] R)),
      (∀ a ∈ I, g.ofConv a = 0) ↔ IsCentralPoint g) : I.IsHopfIdeal k := by
  have hI : IsCentralPoint (toConv (Ideal.Quotient.mkₐ k I)) :=
    (h _ _).1 fun a ha => Ideal.Quotient.eq_zero_iff_mem.2 ha
  refine { counit_eq_zero := ?_, map_mkQ_comul_eq_zero := ?_, antipode_mem := ?_ }
  · intro a ha
    -- the neutral point in the field, read in a universe of `A`
    by_contra hne
    have : Nontrivial A := ⟨⟨1, 0, fun h => one_ne_zero (α := k)
      (by simpa using congrArg (Bialgebra.counitAlgHom k A) h)⟩⟩
    have := (h A (1 : WithConv (A →ₐ[k] A))).2 isCentralPoint_one a ha
    rw [AlgHom.convOne_apply, Algebra.algebraMap_eq_smul_one, smul_eq_zero] at this
    exact one_ne_zero (this.resolve_left hne)
  · intro a ha
    have hg := (h _ (squarePoint I)).2 (isCentralPoint_convMul_include I hI) a ha
    rw [squarePoint, AlgHom.convMul_apply] at hg
    rw [map_mkQ_eq_lift I]
    exact hg
  · intro a ha
    exact Ideal.Quotient.eq_zero_iff_mem.1 ((h _ _).2 hI.inv a ha)

variable (k A) in
/-- The ideal of the centre is a Hopf ideal. -/
theorem isHopfIdeal_centreIdeal : (centreIdeal k A).IsHopfIdeal k :=
  isHopfIdeal_of_isCentralPoint_iff _ fun _ _ _ g => forall_mem_centreIdeal_iff g

variable (k A) in
/-- **Every affine group scheme over a field has a centre**: some Hopf ideal cuts it out. -/
theorem exists_isCenterPair_center :
    ∃ I : Ideal A, HopfAlgebra.IsCenterPair.center k I :=
  ⟨centreIdeal k A, isHopfIdeal_centreIdeal k A,
    fun _ _ _ g => forall_mem_centreIdeal_iff (toConv g)⟩

end SatakeTheory

end
