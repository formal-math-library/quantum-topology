/-
The functions on a basic open set of the multiplicative quiver variety.
-/
import Canon.Lemmas.ShortProofs.QuiverReduction.FrobeniusVariety
import Canon.Lemmas.ShortProofs.QuiverSheaf.QuantumAlgebra

/-!
# The functions on `D(f)`

Evaluation of the grading variable at one identifies the functions on the basic open set of a
semi-invariant `f` with the degree zero part of `S[f⁻¹]` inside the localisation of the fibre
ring.

## Main results

* `ShortProofs.QuiverSheaf.exists_functionsEquiv`: the isomorphism.
-/

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry QuantumGroup

namespace ShortProofs.QuiverSheaf

variable {Q : SourceTargetQuiver.{0, 0}} {d : Q.I₀ → ℕ} {Z : Type*} [CommRing Z] [Algebra ℂ Z]
  {σ : GlModuleAlgebra d Z} {I : Ideal Z} {θ : Q.I₀ → ℤ} {m : ℕ} (f : σ.semiInvariants I θ m)

/-- The value at one of the grading variable. -/
def evalOne (σ : GlModuleAlgebra d Z) (I : Ideal Z) (θ : Q.I₀ → ℤ) :
    σ.semiInvariantAlgebra I θ →+* Z ⧸ I :=
  (Polynomial.evalRingHom 1).comp (σ.semiInvariantAlgebra I θ).val.toRingHom

/-- A homogeneous element is evaluated to its class. -/
theorem evalOne_homogeneous {n : ℕ} (z : σ.semiInvariants I θ n) :
    evalOne σ I θ (σ.homogeneous I θ n z) = Ideal.Quotient.mk I z.1 := by
  change (Polynomial.monomial n _).eval 1 = _
  rw [Polynomial.eval_monomial, one_pow, mul_one]

/-- A homogeneous element with value zero is zero. -/
theorem eq_zero_of_evalOne {n : ℕ} {s : σ.semiInvariantAlgebra I θ}
    (hs : s ∈ σ.semiInvariantGrading I θ n) (h : evalOne σ I θ s = 0) : s = 0 := by
  obtain ⟨z, rfl⟩ := QuiverReduction.exists_eq_homogeneous hs
  rw [evalOne_homogeneous] at h
  refine Subtype.ext ?_
  change Polynomial.monomial n (Ideal.Quotient.mk I z.1) = 0
  rw [h, map_zero]

/-- The comparison with the localisation of the fibre ring. -/
def awayEval : HomogeneousLocalization.Away (σ.semiInvariantGrading I θ)
      (σ.homogeneous I θ m f) →+* Localization.Away (Ideal.Quotient.mk I f.1) :=
  (IsLocalization.map (M := Submonoid.powers (σ.homogeneous I θ m f))
    (T := Submonoid.powers (Ideal.Quotient.mk I f.1))
    (S := Localization.Away (σ.homogeneous I θ m f)) _ (evalOne σ I θ)
      (Submonoid.powers_le.2 ⟨1, by
        change Ideal.Quotient.mk _ f.1 ^ 1 = evalOne σ I θ _
        rw [pow_one, evalOne_homogeneous]⟩)).comp (algebraMap _ _)

/-- The image of a fraction. -/
theorem awayEval_mk_mul {k : ℕ} {a : σ.semiInvariantAlgebra I θ}
    (ha : a ∈ σ.semiInvariantGrading I θ (k • m)) :
    awayEval f (HomogeneousLocalization.Away.mk (σ.semiInvariantGrading I θ)
        (σ.homogeneous_mem _ θ m f) k a ha) *
      algebraMap _ _ (Ideal.Quotient.mk I f.1) ^ k =
      algebraMap _ _ (evalOne σ I θ a) := by
  rw [awayEval, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk', IsLocalization.map_mk',
    ← map_pow]
  have e : Ideal.Quotient.mk I f.1 ^ k = evalOne σ I θ (σ.homogeneous I θ m f ^ k) := by
    rw [map_pow, evalOne_homogeneous]
  conv_lhs => arg 2; arg 2; rw [e]
  exact IsLocalization.mk'_spec (M := Submonoid.powers (Ideal.Quotient.mk I f.1)) _ _ ⟨_, _⟩

/-- The comparison is injective. -/
theorem awayEval_injective : Function.Injective (awayEval f) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨k, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective _
    (σ.homogeneous_mem _ θ m f) x
  have h0 := awayEval_mk_mul f ha
  rw [hx, zero_mul, eq_comm, IsLocalization.map_eq_zero_iff
    (Submonoid.powers (Ideal.Quotient.mk I f.1))] at h0
  obtain ⟨⟨_, j, rfl⟩, hj⟩ := h0
  set F := σ.homogeneous I θ m f with hF
  have h1 : F ^ j * a = 0 := eq_zero_of_evalOne (n := j • m + k • m)
    (SetLike.mul_mem_graded (SetLike.pow_mem_graded j (σ.homogeneous_mem _ θ m f)) ha)
    (by rw [map_mul, map_pow, hF, evalOne_homogeneous]; exact hj)
  refine HomogeneousLocalization.val_injective _ ?_
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_zero,
    Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff]
  exact ⟨⟨F ^ j, j, rfl⟩, h1⟩

/-- The comparison lands in the degree zero part of `S[f⁻¹]`. -/
theorem awayEval_mem (x) : awayEval f x ∈ σ.sections I θ f := by
  obtain ⟨k, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective _
    (σ.homogeneous_mem _ θ m f) x
  obtain ⟨z, hz⟩ := QuiverReduction.exists_eq_homogeneous ha
  refine Algebra.subset_adjoin ⟨k, z.1, ?_, ?_⟩
  · have := z.2
    rwa [← show k • m = m * k by rw [smul_eq_mul, mul_comm]]
  · rw [awayEval_mk_mul, hz, evalOne_homogeneous]

/-- **The functions on `D(f)` are the degree zero part of `S[f⁻¹]`.** -/
theorem exists_functionsEquiv (hm : 0 < m) :
    ∃ τ : Γ(Proj (σ.semiInvariantGrading I θ), basicLocus f) ≃+* σ.sections I θ f,
      ∀ k r, (τ (fractionFunction f k r) : Localization.Away (Ideal.Quotient.mk I f.1)) *
          algebraMap _ _ (Ideal.Quotient.mk I f.1) ^ k =
        algebraMap _ _ (Ideal.Quotient.mk I r.1) := by
  let τ₀ := (awayEval f).codRestrict (σ.sections I θ f) (awayEval_mem f)
  have hgen : ∀ (k : ℕ) (r : σ.semiInvariants I θ (m * k)),
      awayEval f (HomogeneousLocalization.Away.mk (σ.semiInvariantGrading I θ)
        (σ.homogeneous_mem _ θ m f) k (σ.homogeneous _ θ (m * k) r)
        (by rw [smul_eq_mul, mul_comm]
            exact σ.homogeneous_mem _ θ (m * k) r)) *
          algebraMap _ _ (Ideal.Quotient.mk I f.1) ^ k =
        algebraMap _ _ (Ideal.Quotient.mk I r.1) := fun k r =>
    (awayEval_mk_mul f _).trans (congrArg _ (evalOne_homogeneous r))
  have hsurj : Function.Surjective τ₀ := by
    rintro ⟨z, hz⟩
    suffices ∃ x, awayEval f x = z from this.imp fun x hx => Subtype.ext hx
    induction hz using Algebra.adjoin_induction with
    | mem z h =>
      obtain ⟨k, r, hr, e⟩ := h
      exact ⟨_, ((IsLocalization.map_units _ (⟨_, Submonoid.mem_powers _⟩ :
        Submonoid.powers (Ideal.Quotient.mk I f.1))).pow k).mul_left_inj.1
          ((hgen k ⟨r, hr⟩).trans e.symm)⟩
    | algebraMap c =>
      have h := hgen 0 ⟨algebraMap ℂ _ c, σ.algebraMap_semiInvariant _ θ c⟩
      rw [pow_zero, mul_one] at h
      exact ⟨_, h.trans rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := And.intro hx hy
      exact ⟨a + b, map_add _ _ _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := And.intro hx hy
      exact ⟨a * b, map_mul _ _ _⟩
  let σ₀ := RingEquiv.ofBijective τ₀
    ⟨fun x y e => awayEval_injective f (congrArg Subtype.val e), hsurj⟩
  let e := (Proj.basicOpenIsoAway (σ.semiInvariantGrading I θ) _
    (σ.homogeneous_mem _ θ m f) hm).commRingCatIsoToRingEquiv
  refine ⟨e.symm.trans σ₀, fun k r => ?_⟩
  refine Eq.trans ?_ (hgen k r)
  refine congrArg (· * _) (congrArg (fun w => Subtype.val (σ₀ w)) ?_)
  refine e.symm_apply_eq.2 ?_
  change _ = (Proj.basicOpenIsoAway (σ.semiInvariantGrading I θ) _
    (σ.homogeneous_mem _ θ m f) hm).hom _
  rw [Proj.basicOpenIsoAway_hom]
  rfl

end ShortProofs.QuiverSheaf

end
