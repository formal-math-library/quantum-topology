/-
The Lie algebra of an affine complex algebraic group as a Lie algebra of matrices.
-/
import Canon.AffineGroup.LieAlgebra.Sanity
import Canon.Lemmas.Hopf.ReductivePoints.Matrices
import Canon.Lemmas.Hopf.SmoothReduced
import Canon.Lemmas.LinearAlgebraicGroup.DualNumbers

/-!
# The Lie algebra of an affine group and of its group of matrices

The library has the Lie algebra of an affine group scheme, the point derivations of its coordinate
ring at the unit, and the Lie algebra of a Zariski closed group of complex matrices.  A point matrix
of a smooth affine complex group, which always exists (`HopfPoint.exists_isPointMatrix`), identifies
its complex points with such a group of matrices, and the two Lie algebras with each other.

## Main results

* `SharedLemmasB.AffineLieAlgebra.exists_lieEquiv`: the isomorphism of the two Lie algebras.
-/

open Coalgebra HopfPoint LinearAlgebraicGroup TensorProduct TrivSqZeroExt WithConv

attribute [local instance] LieRing.ofAssociativeRing

namespace SharedLemmasB.AffineLieAlgebra

variable {H : Type*} [CommRing H] [HopfAlgebra ℂ H] [Algebra.Smooth ℂ H] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {c : Matrix ι ι H}

/-- The comultiplication of the entries of a point matrix is the multiplication of matrices. -/
theorem comul_entry (hc : IsPointMatrix c) (i j : ι) :
    comul (R := ℂ) (c i j) = ∑ l, c i l ⊗ₜ[ℂ] c l j := by
  have : Algebra.Smooth ℂ (H ⊗[ℂ] H) := Algebra.Smooth.comp ℂ H (H ⊗[ℂ] H)
  refine sub_eq_zero.1 (eq_zero_of_forall_algHom_eq_zero_of_smooth (K := ℂ) fun e => ?_)
  let f : WithConv (H →ₐ[ℂ] ℂ) := toConv (e.comp Algebra.TensorProduct.includeLeft)
  let g : WithConv (H →ₐ[ℂ] ℂ) := toConv (e.comp Algebra.TensorProduct.includeRight)
  have he (x y : H) : e (x ⊗ₜ y) = f.ofConv x * g.ofConv y := by
    simp [f, g, ← map_mul]
  have h (t : H ⊗[ℂ] H) :
      LinearMap.mul' ℂ ℂ (TensorProduct.map f.ofConv.toLinearMap g.ofConv.toLinearMap t) = e t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [he]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  have hm := congrFun₂ (hc.map_point_mul f g) i j
  rw [Matrix.map_apply, Matrix.mul_apply] at hm
  rw [map_sub, map_sum, sub_eq_zero]
  simp only [he]
  exact (h _).symm.trans hm

/-- Two functions that agree at the points are equal. -/
theorem eq_of_forall_apply {x y : H} (h : ∀ g : WithConv (H →ₐ[ℂ] ℂ), g.ofConv x = g.ofConv y) :
    x = y :=
  sub_eq_zero.1 <| eq_zero_of_forall_algHom_eq_zero_of_smooth (K := ℂ) fun e => by
    rw [map_sub, sub_eq_zero]
    exact h (toConv e)

/-- The restriction of the regular functions on the invertible matrices to the group. -/
theorem exists_restriction (hc : IsPointMatrix c) :
    ∃ ρ : regularFunctions ι ℂ →ₐ[ℂ] H, Function.Surjective ρ ∧
      (∀ f, counit (R := ℂ) (ρ f) = (f : GL ι ℂ → ℂ) 1) ∧
      (∀ f, ρ f = 0 ↔ ∀ g ∈ hc.pointGroup, (f : GL ι ℂ → ℂ) g = 0) ∧
      ∀ i j, ρ ⟨_, entry_mem_regularFunctions ℂ i j⟩ = c i j := by
  let ev : H →ₐ[ℂ] (WithConv (H →ₐ[ℂ] ℂ) → ℂ) := AlgHom.pi fun g => g.ofConv
  have hev : Function.Injective ev := fun x y h => eq_of_forall_apply fun g => congrFun h g
  let pull : (GL ι ℂ → ℂ) →ₐ[ℂ] (WithConv (H →ₐ[ℂ] ℂ) → ℂ) :=
    AlgHom.pi fun g => Pi.evalAlgHom ℂ _ (hc.pointHom g)
  have hle : ∀ f ∈ regularFunctions ι ℂ, pull f ∈ ev.range := by
    suffices h : regularFunctions ι ℂ ≤ ev.range.comap pull from h
    refine Algebra.adjoin_le ?_
    rintro _ (⟨p, rfl⟩ | rfl)
    · exact ⟨c p.1 p.2, rfl⟩
    · refine ⟨HopfAlgebra.antipode ℂ c.det, funext fun g => ?_⟩
      have h : (g⁻¹).ofConv c.det = (hc.pointHom g⁻¹ : Matrix ι ι ℂ).det := AlgHom.map_det _ c
      refine eq_inv_of_mul_eq_one_left ?_
      change (g⁻¹).ofConv c.det * _ = 1
      rw [h, ← Matrix.det_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one,
        Matrix.det_one]
  let ρ : regularFunctions ι ℂ →ₐ[ℂ] H :=
    (AlgEquiv.ofInjective ev hev).symm.toAlgHom.comp
      ((pull.comp (regularFunctions ι ℂ).val).codRestrict ev.range fun f => hle f f.2)
  have hρ : ∀ (f : regularFunctions ι ℂ) (g : WithConv (H →ₐ[ℂ] ℂ)),
      g.ofConv (ρ f) = (f : GL ι ℂ → ℂ) (hc.pointHom g) := fun f g =>
    congrFun (congrArg Subtype.val
      ((AlgEquiv.ofInjective ev hev).apply_symm_apply ⟨pull f, hle f f.2⟩)) g
  refine ⟨ρ, fun x => ?_, fun f => ?_, fun f => ⟨?_, fun h => ?_⟩, fun i j => ?_⟩
  · obtain ⟨f, hf, h⟩ := hc.exists_regular x
    exact ⟨⟨f, hf⟩, eq_of_forall_apply fun g => (hρ _ g).trans (h g).symm⟩
  · have h := hρ f 1
    rwa [map_one] at h
  · rintro h _ ⟨g, rfl⟩
    rw [← hρ, h, map_zero]
  · exact eq_of_forall_apply fun g => by rw [hρ, map_zero, h _ (hc.pointHom_mem g)]
  · exact eq_of_forall_apply fun g => hρ _ g

/-- The matrix of a point derivation is in the Lie algebra of the group of matrices. -/
theorem map_mem (hc : IsPointMatrix c) (D : AffineGroup.lieAlgebra ℂ H) :
    c.map D.1 ∈ lieAlgebra hc.pointGroup := by
  obtain ⟨ρ, -, h1, h0, hρ⟩ := exists_restriction hc
  obtain ⟨φ, hφ, -⟩ := AffineGroup.existsUnique_point_of_mem_lieAlgebra D.2
  refine (mem_lieAlgebra_iff_exists_dualNumber hc.isClosed_pointGroup _).2
    ⟨φ.ofConv.comp ρ, fun f => ?_, fun f hf => ?_, fun i j => ?_⟩
  · rw [AlgHom.comp_apply, ← h1]
    exact (congrArg fst (hφ _)).trans (by simp)
  · rw [AlgHom.comp_apply, (h0 f).2 hf, map_zero]
  · rw [AlgHom.comp_apply, hρ]
    exact (congrArg snd (hφ _)).trans (by simp)

/-- Every matrix in the Lie algebra of the group of matrices is that of a point derivation. -/
theorem exists_map_eq (hc : IsPointMatrix c) {X : Matrix ι ι ℂ}
    (hX : X ∈ lieAlgebra hc.pointGroup) : ∃ D : AffineGroup.lieAlgebra ℂ H, c.map D.1 = X := by
  obtain ⟨ρ, hs, h1, h0, hρ⟩ := exists_restriction hc
  obtain ⟨φ, e1, e0, hφ⟩ := (mem_lieAlgebra_iff_exists_dualNumber hc.isClosed_pointGroup X).1 hX
  let ψ : H →ₐ[ℂ] DualNumber ℂ := AlgHom.liftOfSurjective ρ hs φ fun f hf => e0 f ((h0 f).1 hf)
  have hψ : ∀ f, ψ (ρ f) = φ f := AlgHom.liftOfSurjective_apply ρ hs φ _
  have hfst : ∀ a, fst (ψ a) = counit (R := ℂ) a := fun a => by
    obtain ⟨f, rfl⟩ := hs a
    rw [hψ, e1, h1]
  refine ⟨⟨toConv (sndHom ℂ ℂ ∘ₗ ψ.toLinearMap), fun a b => ?_⟩, Matrix.ext fun i j => ?_⟩
  · change snd (ψ (a * b)) = counit a * snd (ψ b) + snd (ψ a) * counit b
    simp [hfst, mul_comm]
  · change snd (ψ (c i j)) = X i j
    rw [← hρ, hψ, hφ]

/-- **The two Lie algebras of an affine complex algebraic group.**  The point derivations of its
coordinate ring correspond to the matrices in the Lie algebra of its group of matrices, and the
convolution bracket to the commutator. -/
theorem exists_lieEquiv (hc : IsPointMatrix c) :
    ∃ e : AffineGroup.lieAlgebra ℂ H ≃ₗ⁅ℂ⁆ lieAlgebra hc.pointGroup,
      ∀ D, (e D : Matrix ι ι ℂ) = c.map D.1 := by
  let e : AffineGroup.lieAlgebra ℂ H →ₗ⁅ℂ⁆ lieAlgebra hc.pointGroup :=
    { toFun := fun D => ⟨c.map D.1, map_mem hc D⟩
      map_add' := fun D D' => rfl
      map_smul' := fun a D => rfl
      map_lie' := fun {D D'} =>
        Subtype.ext (AffineGroup.map_lie_eq_commutator c (comul_entry hc) D D') }
  have he : Function.Bijective e := by
    refine ⟨fun D D' h => Subtype.ext ?_, fun ⟨X, hX⟩ => ?_⟩
    · exact AffineGroup.eq_of_map_eq_of_adjoin_eq_top c hc.adjoin_eq_top D.2 D'.2
        (congrArg Subtype.val h)
    · obtain ⟨D, rfl⟩ := exists_map_eq hc hX
      exact ⟨D, rfl⟩
  exact ⟨LieEquiv.ofBijective e he, fun D => rfl⟩

end SharedLemmasB.AffineLieAlgebra
