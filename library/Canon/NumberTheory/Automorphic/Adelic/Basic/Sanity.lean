import Canon.NumberTheory.Automorphic.Adelic.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

open MeasureTheory Matrix.GeneralLinearGroup
open scoped TensorProduct RestrictedProduct Topology FourierTransform Real ENNReal

noncomputable section

namespace Matrix.GeneralLinearGroup

/-- `n₀ᵏ = (1 k; 0 1)` over any commutative ring: `n₀` is the upper unipotent generator.
Catalogue: nt-not-n0-standard-generator-of-the-unipotent-subgroup. -/
theorem unipotentGenerator_pow (R : Type*) [CommRing R] (k : ℕ) :
    (((unipotentGenerator : GL (Fin 2) R) ^ k : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      !![1, (k : R); 0, 1] := by
  induction k with
  | zero => simp [Matrix.one_fin_two]
  | succ k ih =>
    rw [pow_succ, Units.val_mul, ih]
    simp [unipotentGenerator, upperRightHom_apply, add_comm]

/-- Over `𝔽₂`, `n₀` has order exactly `2` (the characteristic).
Catalogue: nt-not-n0-standard-generator-of-the-unipotent-subgroup. -/
theorem unipotentGenerator_zmod_two :
    (unipotentGenerator : GL (Fin 2) (ZMod 2)) ≠ 1 ∧
      (unipotentGenerator : GL (Fin 2) (ZMod 2)) ^ 2 = 1 := by
  have h1 := unipotentGenerator_pow (ZMod 2) 1
  have h2 := unipotentGenerator_pow (ZMod 2) 2
  refine ⟨fun h => ?_, Units.ext ?_⟩
  · rw [pow_one, h] at h1
    have := congrFun (congrFun h1 0) 1
    simp at this
  · have h0 : ((2 : ℕ) : ZMod 2) = 0 := by decide
    rw [h2, Units.val_one, Matrix.one_fin_two, h0]

end Matrix.GeneralLinearGroup

namespace MeasureTheory

/-- The discrete σ-algebra on the circle (helper for the `L¹(η)` examples). -/
@[instance_reducible] def circleTop : MeasurableSpace Circle := ⊤

attribute [local instance] circleTop

/-- The Dirac measure on `Z\G` for `G = Z = 𝕋`. -/
abbrev μ₀ : Measure (Quotient (QuotientGroup.rightRel (⊤ : Subgroup Circle))) :=
  Measure.dirac (Quotient.mk _ 1)

/-- The function `f₀(g) = g⁻¹` on `𝕋`. -/
def f₀ (g : Circle) : ℂ := ((g⁻¹ : Circle) : ℂ)

/-- For `G = Z = 𝕋` and `η = id`, `f₀(g) = g⁻¹` lies in `L¹(η)`: it transforms by `η⁻¹`.
Catalogue: nt-def-the-convolution-algebra-l-1-of-a-locally-compact-unimodular. -/
theorem f₀_mem_centralCharL1 : f₀ ∈ centralCharL1 ⊤ (⊤ : Subgroup Circle).subtype μ₀ := by
  refine ⟨measurable_from_top, fun γ hγ g => ?_, fun a g => ?_, fun _ => 1, memLp_const 1,
    fun g => ?_⟩
  · rw [Subgroup.mem_bot.1 hγ, one_mul]
  · simp [f₀]
    ring
  · simp [f₀, Circle.norm_coe]

/-- The involution `f*(g) = conj f(g⁻¹)` preserves `L¹(η)` on the example (`η` not real-valued).
Catalogue: nt-def-the-convolution-algebra-l-1-of-a-locally-compact-unimodular. -/
theorem centralCharInvolution_f₀_mem :
    centralCharInvolution f₀ ∈ centralCharL1 ⊤ (⊤ : Subgroup Circle).subtype μ₀ := by
  have : centralCharInvolution f₀ = f₀ := by
    funext g
    simp only [centralCharInvolution, f₀, inv_inv, Circle.coe_inv_eq_conj]
    rfl
  rw [this]
  exact f₀_mem_centralCharL1

/-- On the example, `f₀ * f₀ = f₀` for the convolution `∫_{Z\G} f₁(gh⁻¹) f₂(h) dh` (`Z\G` a point
of mass one). Catalogue: nt-def-the-convolution-algebra-l-1-of-a-locally-compact-unimodular. -/
theorem centralCharConvolution_f₀ : centralCharConvolution ⊤ μ₀ f₀ f₀ = f₀ := by
  funext g
  have h : ∀ o : Circle, f₀ (g * o⁻¹) * f₀ o = f₀ g := by
    intro o
    simp only [f₀, ← Circle.coe_mul]
    congr 1
    rw [mul_inv_rev, inv_inv, mul_comm o, mul_assoc, mul_inv_cancel, mul_one]
  simp [centralCharConvolution, h]

end MeasureTheory

namespace AutomorphicForm

variable (F A : Type*) [Field F] [CommRing A] [Algebra F A]

/-- `A(η) = 0` when `η` is non-trivial on `F^×`: the centre `Z_F ⊆ G_F` forces `φ = η(a)φ`.
Catalogue: nt-def-the-hilbert-space-a-of-automorphic-forms-on-gf-ga-with-centr. -/
theorem gl2L2_eq_bot [MeasurableSpace (GL (Fin 2) A)] (η : Aˣ →* Circle)
    (μ : Measure (Quotient (QuotientGroup.rightRel (gl2RationalCentre F A))))
    (h : ∃ a : Fˣ, η (Units.map (algebraMap F A : F →* A) a) ≠ 1) : gl2L2 F A η μ = ⊥ := by
  obtain ⟨a, ha⟩ := h
  refine eq_bot_iff.2 fun φ hφ => ?_
  obtain ⟨-, hΓ, hη, -⟩ : Measurable φ ∧ _ := hφ
  rw [Submodule.mem_bot]
  funext g
  have h1 := hη (Units.map (algebraMap F A : F →* A) a) g
  rw [← map_scalar, hΓ _ ⟨scalar (Fin 2) a, rfl⟩ g] at h1
  have h2 : (1 - (η (Units.map (algebraMap F A : F →* A) a) : ℂ)) * φ g = 0 := by
    linear_combination h1
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd (Circle.ext (by rw [Circle.coe_one]; linear_combination -h3)) ha
  · simpa using h3

/-- `G_F Z_A \ G_A` identifies `γg` with `g` for `γ ∈ G_F` (the quotient is by `G_F`, not only
`Z_A`). Catalogue: nt-def-the-hilbert-space-a-of-automorphic-forms-on-gf-ga-with-centr. -/
theorem gl2RationalCentre_mk_mul (γ : GL (Fin 2) F) (g : GL (Fin 2) A) :
    Quotient.mk (QuotientGroup.rightRel (gl2RationalCentre F A))
      (map (n := Fin 2) (algebraMap F A) γ * g) = Quotient.mk _ g := by
  apply Quotient.sound
  refine QuotientGroup.rightRel_apply.2 ?_
  rw [mul_inv_rev, mul_inv_cancel_left]
  exact inv_mem (Subgroup.mem_sup_left ⟨γ, rfl⟩)

/-- For trivial `η` and a finite invariant measure, the constant function `1` lies in `A(η)`.
Catalogue: nt-def-the-hilbert-space-a-of-automorphic-forms-on-gf-ga-with-centr. -/
theorem one_mem_gl2L2 [MeasurableSpace (GL (Fin 2) A)]
    (μ : Measure (Quotient (QuotientGroup.rightRel (gl2RationalCentre F A)))) [IsFiniteMeasure μ] :
    (fun _ => (1 : ℂ)) ∈ gl2L2 F A 1 μ :=
  ⟨measurable_const, fun _ _ _ => rfl, fun _ _ => by simp, fun _ => 1, memLp_const 1,
    fun _ => by simp⟩

/-- Constants are not cusp forms: their constant term is `vol(F\A) ≠ 0`.
Catalogue: nt-def-cuspidal-automorphic-form. -/
theorem one_not_mem_gl2Cuspidal [MeasurableSpace (GL (Fin 2) A)] [MeasurableSpace A]
    (μ : Measure (Quotient (QuotientGroup.rightRel (gl2RationalCentre F A))))
    (ν : Measure (GL (Fin 2) A)) (dx : Measure (A ⧸ (algebraMap F A).range.toAddSubgroup))
    [NeZero ν] [IsFiniteMeasure dx] [NeZero dx] :
    (fun _ => (1 : ℂ)) ∉ gl2Cuspidal F A 1 μ ν dx := by
  intro h
  have h2 : ∀ᵐ _ ∂ν, Integrable (fun _ : A ⧸ (algebraMap F A).range.toAddSubgroup => (1 : ℂ)) dx ∧
      ∫ _ : A ⧸ (algebraMap F A).range.toAddSubgroup, (1 : ℂ) ∂dx = 0 := (Submodule.mem_inf.1 h).2
  have h3 : ∀ᵐ _ ∂ν, False := h2.mono fun _ hg => by
    obtain ⟨-, h0⟩ := hg
    rw [integral_const, smul_eq_zero] at h0
    rcases h0 with h0 | h0
    · exact measureReal_univ_ne_zero h0
    · exact one_ne_zero h0
  rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot] at h3
  exact NeZero.ne ν h3

/-- `A₀(η) = 0` when `η` is non-trivial on `F^×`: cusp forms lie in `A(η)`.
Catalogue: nt-def-cuspidal-automorphic-form. -/
theorem gl2Cuspidal_eq_bot [MeasurableSpace (GL (Fin 2) A)] [MeasurableSpace A] (η : Aˣ →* Circle)
    (μ : Measure (Quotient (QuotientGroup.rightRel (gl2RationalCentre F A))))
    (ν : Measure (GL (Fin 2) A)) (dx : Measure (A ⧸ (algebraMap F A).range.toAddSubgroup))
    (h : ∃ a : Fˣ, η (Units.map (algebraMap F A : F →* A) a) ≠ 1) :
    gl2Cuspidal F A η μ ν dx = ⊥ :=
  eq_bot_iff.2 (inf_le_left.trans (gl2L2_eq_bot F A η μ h).le)

section CuspModel

/-- The sign character of `GL₂(𝔽₂) ≅ S₃`, through its action on `𝔽₂²`. -/
def sgnTwo : GL (Fin 2) (ZMod 2) →* ℤˣ :=
  Equiv.Perm.sign.comp (MulAction.toPermHom _ (Fin 2 → ZMod 2))

/-- `sgn n₀ = -1`: `n₀` acts on `𝔽₂²` as a transposition. -/
theorem sgnTwo_upperRightHom_one : sgnTwo (upperRightHom 1) = -1 := by
  have h : MulAction.toPermHom _ (Fin 2 → ZMod 2) (upperRightHom (1 : ZMod 2)) =
      Equiv.swap ![0, 1] ![1, 1] := by
    ext v : 1
    revert v
    decide
  simp only [sgnTwo, MonoidHom.comp_apply, h]
  exact Equiv.Perm.sign_swap (by decide)

/-- `n(x)` commutes with ring maps. -/
theorem map_upperRightHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : R) :
    map f (upperRightHom x) = upperRightHom (f x) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.map_apply]

/-- The discrete σ-algebra on `GL₂(𝔽₂ × 𝔽₂)`. -/
@[instance_reducible] def gl2ZModTwoProdTop : MeasurableSpace (GL (Fin 2) (ZMod 2 × ZMod 2)) :=
  ⊤

attribute [local instance] gl2ZModTwoProdTop

/-- `φ(g) = sgn(g₁⁻¹ g₂)` on `GL₂(𝔽₂ × 𝔽₂) = GL₂(𝔽₂) × GL₂(𝔽₂)`. -/
def cuspTwo (g : GL (Fin 2) (ZMod 2 × ZMod 2)) : ℂ :=
  ((sgnTwo ((map (RingHom.fst (ZMod 2) (ZMod 2)) g)⁻¹ * map (RingHom.snd (ZMod 2) (ZMod 2)) g) :
    ℤ) : ℂ)

/-- `φ` is left-invariant under `G_F`, embedded diagonally. -/
theorem cuspTwo_rational (γ : GL (Fin 2) (ZMod 2)) (g : GL (Fin 2) (ZMod 2 × ZMod 2)) :
    cuspTwo (map (algebraMap (ZMod 2) (ZMod 2 × ZMod 2)) γ * g) = cuspTwo g := by
  have h1 : (map (RingHom.fst (ZMod 2) (ZMod 2))) (map (algebraMap (ZMod 2) (ZMod 2 × ZMod 2)) γ)
      = γ := by
    ext i j; simp [Matrix.GeneralLinearGroup.map_apply, Prod.algebraMap_apply]
  have h2 : (map (RingHom.snd (ZMod 2) (ZMod 2))) (map (algebraMap (ZMod 2) (ZMod 2 × ZMod 2)) γ)
      = γ := by
    ext i j; simp [Matrix.GeneralLinearGroup.map_apply, Prod.algebraMap_apply]
  simp only [cuspTwo, map_mul, h1, h2, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- `φ` is invariant under the centre `Z_A`. -/
theorem cuspTwo_scalar (a : (ZMod 2 × ZMod 2)ˣ) (g : GL (Fin 2) (ZMod 2 × ZMod 2)) :
    cuspTwo (scalar (Fin 2) a * g) = cuspTwo g := by
  have h1 : map (RingHom.fst (ZMod 2) (ZMod 2)) (scalar (Fin 2) a) = 1 := by
    rw [map_scalar, Subsingleton.elim (Units.map _ a) 1, map_one]
  have h2 : map (RingHom.snd (ZMod 2) (ZMod 2)) (scalar (Fin 2) a) = 1 := by
    rw [map_scalar, Subsingleton.elim (Units.map _ a) 1, map_one]
  simp only [cuspTwo, map_mul, h1, h2, one_mul]

/-- `φ(n(1, 0) g) = -φ(g)`, since `sgn n₀ = -1`. -/
theorem cuspTwo_upperRightHom (g : GL (Fin 2) (ZMod 2 × ZMod 2)) :
    cuspTwo (upperRightHom ((1, 0) : ZMod 2 × ZMod 2) * g) = -cuspTwo g := by
  have h1 : map (RingHom.fst (ZMod 2) (ZMod 2)) (upperRightHom ((1, 0) : ZMod 2 × ZMod 2)) =
      upperRightHom 1 := map_upperRightHom _ _
  have h2 : map (RingHom.snd (ZMod 2) (ZMod 2)) (upperRightHom ((1, 0) : ZMod 2 × ZMod 2)) = 1 :=
    (map_upperRightHom _ _).trans (AddChar.map_zero_eq_one _)
  simp only [cuspTwo, map_mul, h1, h2, one_mul, mul_inv_rev, map_inv, sgnTwo_upperRightHom_one,
    inv_neg, inv_one, Units.val_mul, Units.val_neg, Units.val_one, Int.cast_mul, Int.cast_neg,
    Int.cast_one]
  ring

/-- Positive membership: over `F = 𝔽₂`, `A = 𝔽₂ × 𝔽₂` (diagonally), `η = 1` and `dx` the
counting measure on `A/F`, the function `φ(g) = sgn(g₁⁻¹ g₂)` is a non-zero cusp form: it is
`G_F`-invariant, and its constant term `φ(g) + φ(n(1, 0) g)` vanishes because `sgn n₀ = -1`.
Catalogue: nt-def-cuspidal-automorphic-form. -/
theorem exists_ne_zero_mem_gl2Cuspidal
    (μ : Measure (Quotient (QuotientGroup.rightRel
      (gl2RationalCentre (ZMod 2) (ZMod 2 × ZMod 2))))) [IsFiniteMeasure μ]
    (ν : Measure (GL (Fin 2) (ZMod 2 × ZMod 2))) :
    ∃ φ ∈ gl2Cuspidal (ZMod 2) (ZMod 2 × ZMod 2) 1 μ ν Measure.count, φ ≠ 0 := by
  classical
  set S := (algebraMap (ZMod 2) (ZMod 2 × ZMod 2)).range.toAddSubgroup
  have hsing : MeasurableSingletonClass ((ZMod 2 × ZMod 2) ⧸ S) :=
    ⟨fun _ => measurableSet_quotient.2 (MeasurableSet.of_discrete)⟩
  have hfin : Finite ((ZMod 2 × ZMod 2) ⧸ S) := inferInstance
  let _ : Fintype ((ZMod 2 × ZMod 2) ⧸ S) := Fintype.ofFinite _
  have hrat : ∀ (a : ZMod 2 × ZMod 2) (g : GL (Fin 2) (ZMod 2 × ZMod 2)),
      cuspTwo (upperRightHom (Quotient.out (QuotientAddGroup.mk (s := S) a)) * g) =
        cuspTwo (upperRightHom a * g) := by
    intro a g
    obtain ⟨b, hb⟩ : -a + Quotient.out (QuotientAddGroup.mk (s := S) a) ∈ S := by
      rw [← QuotientAddGroup.eq]
      exact (Quotient.out_eq _).symm
    have : Quotient.out (QuotientAddGroup.mk (s := S) a) = algebraMap _ _ b + a := by
      rw [hb]; abel
    rw [this, AddChar.map_add_eq_mul, mul_assoc, ← map_upperRightHom, cuspTwo_rational]
  refine ⟨cuspTwo, Submodule.mem_inf.2 ⟨⟨measurable_from_top, ?_, ?_, fun _ => 1,
    memLp_const 1, fun g => ?_⟩, ?_⟩, ?_⟩
  · rintro _ ⟨γ, rfl⟩ g
    exact cuspTwo_rational γ g
  · intro a g
    simp only [MonoidHom.one_apply, Circle.coe_one, one_mul]
    exact cuspTwo_scalar a g
  · simp only [cuspTwo]
    generalize sgnTwo _ = u
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  · change ∀ᵐ g ∂ν, _
    refine Filter.Eventually.of_forall fun g => ⟨Integrable.of_finite, ?_⟩
    rw [integral_fintype Integrable.of_finite]
    simp only [count_real_singleton, one_smul]
    set c : (ZMod 2 × ZMod 2) ⧸ S := QuotientAddGroup.mk ((1, 0) : ZMod 2 × ZMod 2)
    have hshift : ∀ x : (ZMod 2 × ZMod 2) ⧸ S,
        cuspTwo (upperRightHom (Quotient.out (x + c)) * g) =
          -cuspTwo (upperRightHom (Quotient.out x) * g) := by
      intro x
      have hx : x + c = QuotientAddGroup.mk (s := S) ((1, 0) + Quotient.out x) := by
        conv_lhs => rw [← Quotient.out_eq x]
        rw [add_comm]; rfl
      rw [hx, hrat, AddChar.map_add_eq_mul, mul_assoc, cuspTwo_upperRightHom]
    have hsum := Fintype.sum_equiv (Equiv.addRight c)
      (fun x => cuspTwo (upperRightHom (Quotient.out (x + c)) * g))
      (fun x => cuspTwo (upperRightHom (Quotient.out x) * g)) (fun _ => rfl)
    simp only [hshift, Finset.sum_neg_distrib] at hsum
    linear_combination -hsum / 2
  · intro h
    have := congrFun h 1
    simp [cuspTwo] at this

end CuspModel

variable (M : Type*) [Ring M] [Algebra F M]

/-- `A'(η) = 0` when `η` is non-trivial on `F^×` (`F^× ⊆ M'^×` is central).
Catalogue: nt-def-the-hilbert-space-a-of-automorphic-forms-on-g-f-g-a. -/
theorem innerFormL2_eq_bot [MeasurableSpace (A ⊗[F] M)ˣ] (η : Aˣ →* Circle)
    (μ : Measure (Quotient (QuotientGroup.rightRel (innerFormRationalCentre F A M))))
    (h : ∃ a : Fˣ, η (Units.map (algebraMap F A : F →* A) a) ≠ 1) : innerFormL2 F A M η μ = ⊥ := by
  obtain ⟨a, ha⟩ := h
  refine eq_bot_iff.2 fun φ hφ => ?_
  obtain ⟨-, hΓ, hη, -⟩ : Measurable φ ∧ _ := hφ
  rw [Submodule.mem_bot]
  funext g
  have h1 := hη (Units.map (algebraMap F A : F →* A) a) g
  have hmem : Units.map (Algebra.TensorProduct.includeLeft (S := F) : A →ₐ[F] A ⊗[F] M).toMonoidHom
      (Units.map (algebraMap F A : F →* A) a) ∈
      (Units.map (Algebra.TensorProduct.includeRight : M →ₐ[F] A ⊗[F] M).toMonoidHom).range := by
    refine ⟨Units.map (algebraMap F M : F →* M) a, Units.ext ?_⟩
    change Algebra.TensorProduct.includeRight (algebraMap F M a) =
      Algebra.TensorProduct.includeLeft (S := F) (algebraMap F A a)
    exact (AlgHom.commutes _ _).trans (AlgHom.commutes _ _).symm
  rw [hΓ _ hmem g] at h1
  have h2 : (1 - (η (Units.map (algebraMap F A : F →* A) a) : ℂ)) * φ g = 0 := by
    linear_combination h1
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd (Circle.ext (by rw [Circle.coe_one]; linear_combination -h3)) ha
  · simpa using h3

/-- `G'_F Z'_A \ G'_A` identifies `γg` with `g` for `γ ∈ G'_F = M'^×`.
Catalogue: nt-def-the-hilbert-space-a-of-automorphic-forms-on-g-f-g-a. -/
theorem innerFormRationalCentre_mk_mul (γ : Mˣ) (g : (A ⊗[F] M)ˣ) :
    Quotient.mk (QuotientGroup.rightRel (innerFormRationalCentre F A M))
      (Units.map (Algebra.TensorProduct.includeRight : M →ₐ[F] A ⊗[F] M).toMonoidHom γ * g) =
      Quotient.mk _ g := by
  apply Quotient.sound
  refine QuotientGroup.rightRel_apply.2 ?_
  rw [mul_inv_rev, mul_inv_cancel_left]
  exact inv_mem (Subgroup.mem_sup_left ⟨γ, rfl⟩)

/-- For trivial `η` and a finite invariant measure, the constant `1` lies in `A'(η)`.
Catalogue: nt-def-the-hilbert-space-a-of-automorphic-forms-on-g-f-g-a. -/
theorem one_mem_innerFormL2 [MeasurableSpace (A ⊗[F] M)ˣ]
    (μ : Measure (Quotient (QuotientGroup.rightRel (innerFormRationalCentre F A M))))
    [IsFiniteMeasure μ] : (fun _ => (1 : ℂ)) ∈ innerFormL2 F A M 1 μ :=
  ⟨measurable_const, fun _ _ _ => rfl, fun _ _ => by simp, fun _ => 1, memLp_const 1,
    fun _ => by simp⟩

section Component

variable {V : Type*} (K : V → Type*) [∀ v, Field (K v)] (O : ∀ v, Subring (K v))

/-- The local component `g_v` of `g ∈ GL₂(∏'_v K_v)` has entries the `v`-components of those of `g`.
Catalogue: nt-def-tamagawa-measure. -/
theorem gl2Component_apply (v : V) (g : GL (Fin 2) (Πʳ v, [K v, O v])) (i j : Fin 2) :
    (gl2Component K O v g : Matrix (Fin 2) (Fin 2) (K v)) i j =
      (g : Matrix (Fin 2) (Fin 2) (Πʳ v, [K v, O v])) i j v := rfl

end Component

section Tamagawa

variable (F : Type*) [Field F] {V : Type*} (K : V → Type*) [∀ v, Field (K v)]
  [∀ v, TopologicalSpace (K v)] [∀ v, IsTopologicalDivisionRing (K v)]
  [∀ v, LocallyCompactSpace (K v)] [∀ v, T2Space (K v)] [∀ v, (𝓝[≠] (0 : K v)).NeBot]
  (O : ∀ v, Subring (K v)) (ι : ∀ v, F →+* K v) [Algebra F (Πʳ v, [K v, O v])]
  [∀ v, MeasurableSpace (K v)] [∀ v, BorelSpace (K v)]
  [∀ v, MeasurableSpace (GL (Fin 2) (K v))] [∀ v, BorelSpace (GL (Fin 2) (K v))]
  [MeasurableSpace (GL (Fin 2) (Πʳ v, [K v, O v]))]
  [BorelSpace (GL (Fin 2) (Πʳ v, [K v, O v]))]

/-- With no places there is no Tamagawa datum: the adèle ring is the zero ring, so it has no
non-trivial character `ψ`. Catalogue: nt-def-tamagawa-measure. -/
theorem isEmpty_tamagawaMeasure [IsEmpty V] : IsEmpty (TamagawaMeasure F K O ι) := by
  refine ⟨fun t => t.ψ_ne_one ?_⟩
  ext a
  obtain rfl : a = 0 := Subtype.ext (funext fun v => isEmptyElim v)
  simp only [AddChar.map_zero_eq_one]

/-- Over a finite field there is no Tamagawa datum: a dense finite image of `F` is closed, so
some `K_v` would be finite, hence discrete, contradicting `(𝓝[≠] 0).NeBot`; and with no places
the adèle ring has no non-trivial character. So every degenerate choice of `F` is excluded.
Catalogue: nt-def-tamagawa-measure. -/
theorem isEmpty_tamagawaMeasure_of_finite [Finite F] : IsEmpty (TamagawaMeasure F K O ι) := by
  refine ⟨fun t => ?_⟩
  rcases isEmpty_or_nonempty V with hV | hV
  · exact (isEmpty_tamagawaMeasure F K O ι).false t
  obtain ⟨v⟩ := hV
  have hfin : (Set.range (ι v)).Finite := Set.finite_range _
  have huniv : Set.range (ι v) = Set.univ := by
    have := (t.denseRange_ι v).closure_eq
    rwa [hfin.isClosed.closure_eq] at this
  have : Finite (K v) := by
    rw [← Set.finite_univ_iff, ← huniv]
    exact hfin
  have h := (discreteTopology_iff_nhds_ne.mp inferInstance) (0 : K v)
  exact (inferInstance : (𝓝[≠] (0 : K v)).NeBot).ne h

end Tamagawa

end AutomorphicForm

namespace MeasureTheory.Measure

/-- The transform `x ↦ ∫ 𝐞(xy) f(y) dy` is Mathlib's inverse Fourier transform. -/
theorem integral_fourierChar_mul (f : ℝ → ℂ) (x : ℝ) :
    ∫ y, ((Real.fourierChar (x * y) : Circle) : ℂ) * f y = 𝓕⁻ f x := by
  rw [Real.fourierInv_eq]
  simp only [Circle.smul_def, smul_eq_mul, RCLike.inner_apply, conj_trivial, mul_comm x]

/-- Lebesgue measure on `ℝ` is self-dual for `𝐞(x) = e^{2πix}` (Fourier inversion at `0`).
Catalogue: nt-def-tamagawa-measure. -/
theorem isSelfDual_volume : (volume : Measure ℝ).IsSelfDual fun x => Real.fourierChar x := by
  intro f hf hfi hFi
  simp only [integral_fourierChar_mul] at hFi ⊢
  set g : ℝ → ℂ := fun x => f (-x)
  have hg : 𝓕⁻ f = 𝓕 g := Real.fourierInv_eq_fourier_comp_neg f
  rw [hg] at hFi ⊢
  have hgi : Integrable g := hfi.comp_neg
  have := congrFun (Continuous.fourierInv_fourier_eq (hf.comp continuous_neg) hgi hFi) 0
  rw [Real.fourierInv_eq] at this
  simpa only [g, Function.comp_def, neg_zero, Real.fourierInv_eq, inner_zero_right,
    AddChar.map_zero_eq_one, one_smul] using this

/-- The wrong normalisation `2 dx` is not self-dual on `ℝ` for `𝐞`: the Gaussian
`f(x) = e^{-πx²}` gives `∫∫ = 4 f(0) ≠ f(0)`. Catalogue: nt-def-tamagawa-measure. -/
theorem not_isSelfDual_two_smul_volume :
    ¬ ((2 : ℝ≥0∞) • (volume : Measure ℝ)).IsSelfDual fun x => Real.fourierChar x := by
  intro h
  set f : ℝ → ℂ := fun x => Complex.exp (-π * 1 * x ^ 2)
  have hb : 0 < (1 : ℂ).re := by norm_num
  have hfc : Continuous f := by fun_prop
  have hfi : Integrable f := by
    simpa only [f, mul_one] using integrable_cexp_neg_mul_sq (b := (π : ℂ)) (by simp [Real.pi_pos])
  have hinv : 𝓕⁻ f = 𝓕 f := by
    rw [Real.fourierInv_eq_fourier_comp_neg]
    congr 1
    funext x
    simp only [f, neg_sq, Complex.ofReal_neg]
  have hFi : Integrable (𝓕⁻ f) := by
    rw [hinv, fourier_gaussian_pi hb]
    refine ((integrable_cexp_neg_mul_sq (b := (π : ℂ)) (by simp [Real.pi_pos])).const_mul
      (1 / 1 ^ (1 / 2 : ℂ))).congr (Filter.Eventually.of_forall fun t => ?_)
    simp only [div_one, neg_mul]
  have h0 := isSelfDual_volume f hfc hfi (by simpa only [integral_fourierChar_mul] using hFi)
  have key := h f hfc (hfi.smul_measure (by simp))
    (by
      simp only [integral_smul_measure, integral_fourierChar_mul]
      exact (hFi.smul _).smul_measure (by simp))
  simp only [integral_smul_measure, integral_fourierChar_mul, integral_smul] at key h0
  rw [h0] at key
  simp only [f, Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, Complex.exp_zero] at key
  norm_num at key

end MeasureTheory.Measure

