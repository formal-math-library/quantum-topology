import Canon.Lemmas.LanglandsTheory.ChartDetect.SmoothPointCover

/-!
# A versal point with values in a finite projective algebra

Let `T` be an algebra of finite presentation over an algebra `Γ` that is finite projective over `B`.
The `B`-algebras over which `T` has a point in `Γ` are those under the Weil restriction of `T`.
Adding coordinates along a complement of `Γ` in a free module gives a `B`-algebra with a point of
`T` to which every other point lifts, along every surjection.  When `T` is smooth over `Γ` with
non-empty fibres, this algebra is smooth over `B` with surjective spectrum.

## Main definitions and results

* `LanglandsTheory.IsVersalPoint`: the points to which all others lift.
* `LanglandsTheory.exists_isVersalPoint`: they exist.
* `LanglandsTheory.IsVersalPoint.smooth`, `LanglandsTheory.IsVersalPoint.surjective_comap`
-/

universe u

open scoped TensorProduct

namespace LanglandsTheory

variable {B Γ T W : Type u} [CommRing B] [CommRing Γ] [Algebra B Γ] [CommRing T] [Algebra Γ T]
  [CommRing W] [Algebra B W]

/-- **Versal points**: each point over the source of a surjection that comes from the given one over
its target does so over its source. -/
def IsVersalPoint (u : T →ₐ[Γ] Γ ⊗[B] W) : Prop :=
  ∀ ⦃C C₀ : Type u⦄ [CommRing C] [Algebra B C] [CommRing C₀] [Algebra B C₀] (p : C →ₐ[B] C₀),
    Function.Surjective p → ∀ (φ₀ : W →ₐ[B] C₀) (x : T →ₐ[Γ] Γ ⊗[B] C),
      (Algebra.TensorProduct.map (AlgHom.id Γ Γ) p).comp x =
        (Algebra.TensorProduct.map (AlgHom.id Γ Γ) φ₀).comp u →
      ∃ φ : W →ₐ[B] C, p.comp φ = φ₀ ∧ (Algebra.TensorProduct.map (AlgHom.id Γ Γ) φ).comp u = x

open PointCover in
/-- **Versal points exist.** -/
theorem exists_isVersalPoint (B Γ T : Type u) [CommRing B] [CommRing Γ] [Algebra B Γ]
    [Module.Finite B Γ] [Module.Projective B Γ] [CommRing T] [Algebra Γ T]
    [hT : Algebra.FinitePresentation Γ T] :
    ∃ (W : Type u) (_ : CommRing W) (_ : Algebra B W) (u : T →ₐ[Γ] Γ ⊗[B] W),
      Algebra.FinitePresentation B W ∧ IsVersalPoint u := by
  classical
  obtain ⟨N, π, s, -, -, hs⟩ := Module.Finite.exists_comp_eq_id_of_projective B Γ
  obtain ⟨m, θ, hθ, F, hF'⟩ := hT.out
  have hF : Ideal.span (F : Set (MvPolynomial (Fin m) Γ)) = RingHom.ker θ := hF'
  let V := MvPolynomial (Fin m × Fin N) B
  let E : Finset V := (F ×ˢ (Finset.univ : Finset (Fin N))).image fun p =>
    coord s V p.2 (MvPolynomial.aeval (element π MvPolynomial.X) p.1)
  let I : Ideal V := Ideal.span E
  have hev : ∀ {C : Type u} [CommRing C] [Algebra B C] (φ : V →ₐ[B] C) (f : MvPolynomial (Fin m) Γ),
      Algebra.TensorProduct.map (AlgHom.id Γ Γ) φ
          (MvPolynomial.aeval (element π MvPolynomial.X) f) =
        MvPolynomial.aeval (element π (φ ∘ MvPolynomial.X)) f := fun φ f => by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    simp only [element_map]
  -- the point of the quotient
  have hker : RingHom.ker θ ≤ RingHom.ker (MvPolynomial.aeval (R := Γ)
      (element π (Ideal.Quotient.mkₐ B I ∘ MvPolynomial.X))) := by
    rw [← hF, Submodule.span_le]
    intro f hf
    rw [SetLike.mem_coe, RingHom.mem_ker, ← hev,
      ← sum_coord π s hs (MvPolynomial.aeval (element π MvPolynomial.X) f), map_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [Algebra.TensorProduct.map_tmul, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.subset_span (Finset.mem_image.2 ⟨(f, l), Finset.mem_product.2
        ⟨hf, Finset.mem_univ _⟩, rfl⟩)), TensorProduct.tmul_zero]
  let u : T →ₐ[Γ] Γ ⊗[B] (V ⧸ I) := AlgHom.liftOfSurjective θ hθ _ hker
  have hu : ∀ i, u (θ (MvPolynomial.X i)) =
      element π (Ideal.Quotient.mkₐ B I ∘ MvPolynomial.X) i := fun i =>
    (AlgHom.liftOfSurjective_apply θ hθ _ hker _).trans (MvPolynomial.aeval_X _ _)
  refine ⟨V ⧸ I, inferInstance, inferInstance, u, Algebra.FinitePresentation.quotient ⟨E, rfl⟩,
    fun C C₀ _ _ _ _ p hp φ₀ x hx => ?_⟩
  -- lift the coordinates and correct them
  choose a ha using fun j => hp (φ₀ (Ideal.Quotient.mk I (MvPolynomial.X j)))
  let v : Fin m × Fin N → C := fun j =>
    a j + coord s C j.2 (x (θ (MvPolynomial.X j.1)) - element π a j.1)
  have hv : ∀ i, element π v i = x (θ (MvPolynomial.X i)) := fun i => by
    simp only [element, v, TensorProduct.tmul_add, Finset.sum_add_distrib, sum_coord π s hs]
    abel
  have hva : ∀ j, p (v j) = φ₀ (Ideal.Quotient.mk I (MvPolynomial.X j)) := fun j => by
    have hz : Algebra.TensorProduct.map (AlgHom.id Γ Γ) p
        (x (θ (MvPolynomial.X j.1)) - element π a j.1) = 0 := by
      rw [map_sub, sub_eq_zero, element_map, ← AlgHom.comp_apply, hx, AlgHom.comp_apply, hu,
        element_map]
      exact congrArg (element π · j.1) (funext fun j => (ha j).symm)
    simp only [v, map_add, ha]
    rw [← coord_map, hz, map_zero, add_zero]
  have hI : ∀ e ∈ I, MvPolynomial.aeval (R := B) v e = 0 := by
    refine fun e he => RingHom.mem_ker.1 (Ideal.span_le.2 (fun e he => ?_) he)
    obtain ⟨⟨f, l⟩, hfl, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 he)
    have hx : MvPolynomial.aeval (R := Γ) (element π v) = x.comp θ :=
      MvPolynomial.algHom_ext fun i => by simp [hv i]
    have hX : MvPolynomial.aeval (R := B) v ∘ MvPolynomial.X = v := funext fun j => by simp
    have h0 : θ f = 0 := RingHom.mem_ker.1 (hF ▸ Ideal.subset_span (Finset.mem_product.1 hfl).1)
    rw [SetLike.mem_coe, RingHom.mem_ker, ← coord_map, hev, hX, hx, AlgHom.comp_apply, h0,
      map_zero, map_zero]
  refine ⟨Ideal.Quotient.liftₐ I (MvPolynomial.aeval v) hI, ?_, ?_⟩
  · refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun j => ?_)
    exact (congrArg p (MvPolynomial.aeval_X v j)).trans (hva j)
  · refine (AlgHom.cancel_right hθ).1 (MvPolynomial.algHom_ext fun i => ?_)
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hu, element_map, AlgHom.comp_apply, ← hv]
    exact congrArg (element π · i) (funext fun j => MvPolynomial.aeval_X v j)

namespace IsVersalPoint

variable {u : T →ₐ[Γ] Γ ⊗[B] W} (hu : IsVersalPoint u)

include hu

/-- Every point comes from the versal one. -/
theorem exists_map {C : Type u} [CommRing C] [Algebra B C] (x : T →ₐ[Γ] Γ ⊗[B] C) :
    ∃ φ : W →ₐ[B] C, (Algebra.TensorProduct.map (AlgHom.id Γ Γ) φ).comp u = x := by
  let z : ∀ (R : Type u) [CommRing R] [Algebra B R], R →ₐ[B] PUnit := fun R _ _ =>
    { toFun := fun _ => 0, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
  have : Subsingleton (Γ ⊗[B] PUnit.{u + 1}) := subsingleton_of_zero_eq_one
    (((congrArg (1 ⊗ₜ ·) (Subsingleton.elim _ _)).trans (TensorProduct.tmul_zero _ 1)).symm)
  obtain ⟨φ, -, h⟩ := hu (z C) (fun _ => ⟨0, Subsingleton.elim _ _⟩) (z W) x
    (AlgHom.ext fun _ => Subsingleton.elim _ _)
  exact ⟨φ, h⟩

/-- **The algebra of a versal point of a smooth algebra is smooth.** -/
theorem smooth [Algebra.Smooth Γ T] [Algebra.FinitePresentation B W] : Algebra.Smooth B W := by
  have : Algebra.FormallySmooth B W := by
    refine Algebra.FormallySmooth.of_comp_surjective fun C _ _ J hJ g => ?_
    let q : Γ ⊗[B] C →ₐ[Γ] Γ ⊗[B] (C ⧸ J) :=
      Algebra.TensorProduct.map (AlgHom.id Γ Γ) (Ideal.Quotient.mkₐ B J)
    have hq : Function.Surjective q :=
      Algebra.TensorProduct.map_surjective _ _ Function.surjective_id Ideal.Quotient.mk_surjective
    have hq2 : IsNilpotent (RingHom.ker (q : Γ ⊗[B] C →+* Γ ⊗[B] (C ⧸ J))) := by
      refine ⟨2, le_bot_iff.1 (le_trans (Ideal.pow_right_mono (le_of_eq ?_) 2) (le_of_eq
        (by rw [← Ideal.map_pow, hJ, Ideal.map_bot] :
          (J.map (Algebra.TensorProduct.includeRight : C →ₐ[B] Γ ⊗[B] C)) ^ 2 = ⊥)))⟩
      have h := Algebra.TensorProduct.lTensor_ker (A := Γ) (Ideal.Quotient.mkₐ B J)
        Ideal.Quotient.mk_surjective
      rw [show RingHom.ker (Ideal.Quotient.mkₐ B J) = J from Ideal.mk_ker] at h
      exact h
    let x₀ := (Algebra.TensorProduct.map (AlgHom.id Γ Γ) g).comp u
    obtain ⟨φ, hφ, -⟩ := hu (Ideal.Quotient.mkₐ B J) Ideal.Quotient.mk_surjective g
      (Algebra.FormallySmooth.liftOfSurjective x₀ q hq hq2) (AlgHom.ext fun t =>
        Algebra.FormallySmooth.liftOfSurjective_apply x₀ q hq hq2 t)
    exact ⟨φ, hφ⟩
  exact {}

/-- **It has points over every prime ideal** when the algebra has non-empty fibres. -/
theorem surjective_comap [Module.Finite B Γ] [Algebra.Smooth Γ T] [Module.FaithfullyFlat Γ T] :
    Function.Surjective (PrimeSpectrum.comap (algebraMap B W)) := by
  intro p
  let K := AlgebraicClosure p.asIdeal.ResidueField
  obtain ⟨x⟩ := nonempty_algHom_closedFibre (B := B) (Γ := Γ) (T := T) K
  obtain ⟨f, -⟩ := hu.exists_map x
  refine ⟨PrimeSpectrum.comap f.toRingHom ⟨⊥, Ideal.isPrime_bot⟩, ?_⟩
  rw [← PrimeSpectrum.comap_comp_apply]
  refine PrimeSpectrum.ext ?_
  show (⊥ : Ideal K).comap (f.toRingHom.comp (algebraMap B W)) = _
  rw [show f.toRingHom.comp (algebraMap B W) = algebraMap B K from f.comp_algebraMap,
    IsScalarTower.algebraMap_eq B p.asIdeal.ResidueField K]
  exact (RingHom.ker_comp_of_injective _ (RingHom.injective _)).trans
    (Ideal.ker_algebraMap_residueField p.asIdeal)

end IsVersalPoint

end LanglandsTheory
