/-
The laws of the Hermitian form of the skein-theoretic space of a surface.
-/
import Canon.WRT.SkeinHermitianForm
import Canon.Lemmas.WRT.EmptyVector
import Canon.Lemmas.Skein.MirrorConj

/-!
# The laws of the Hermitian form

The form pairs links to the bracket of the closed manifold glued from two fillings, which is a
bracket in the 3-sphere once meridians are coloured by the Kirby colour.  So, where the operators
of the surface move the vector of the handlebody to every vector, one system of meridians fixes
the form, mirror images of skeins are adjoint, and the handlebody has the norm `D ^ (g - 1)`.
Conversely these three laws give the form wherever the coloured meridians project onto the
line of the handlebody.

## Main results

* `WRT.IsBHMVHermitianForm.apply_skeinOperator`: all the values of the form.
* `WRT.IsBHMVHermitianForm.adjoint`: mirror images are adjoint.
* `WRT.IsBHMVHermitianForm.norm_empty`: the norm of the handlebody.
* `WRT.IsBHMVHermitianForm.eq_of_cyclic`: at most one form.
* `WRT.IsBHMVHermitianForm.of_adjoint`: the converse.
-/

open scoped Manifold ContDiff
open Metric Polynomial Set Skein QuantumRep

noncomputable section

namespace WRT

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ}

/-- At a primitive `2p`-th root of unity, `p ≥ 3`, the number `A² - A⁻²` is not zero. -/
theorem sq_sub_inv_sq_ne_zero {A : ℂˣ} {p : ℕ} (hA : IsPrimitiveRoot A (2 * p)) (hp : 3 ≤ p) :
    (A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 ≠ 0 := fun h => by
  refine hA.pow_ne_one_of_pos_of_lt (show (4 : ℕ) ≠ 0 by norm_num) (by omega) (Units.ext ?_)
  have h' : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := Units.mul_inv A
  push_cast
  linear_combination (A : ℂ) ^ 2 * h + ((A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) + 1) * h'

/-- The positive total quantum dimension is not zero. -/
theorem totalDimension_ne_zero {A : ℂˣ} {p : ℕ} (hA : IsPrimitiveRoot A (2 * p)) (hp : 3 ≤ p) :
    Real.sqrt p / ‖(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2‖ ≠ 0 :=
  div_ne_zero (Real.sqrt_ne_zero'.2 (by exact_mod_cast (by omega : 0 < p)))
    (norm_ne_zero_iff.2 (sq_sub_inv_sq_ne_zero hA hp))

/-- The conjugate of a root of unity is its inverse. -/
theorem conj_eq_inv_of_isPrimitiveRoot {A : ℂˣ} {n : ℕ} (hA : IsPrimitiveRoot A n) (hn : n ≠ 0) :
    starRingEnd ℂ (A : ℂ) = ((A⁻¹ : ℂˣ) : ℂ) := by
  rw [Units.val_inv_eq_inv_val, Complex.inv_eq_conj
    (Complex.norm_eq_one_of_pow_eq_one (IsPrimitiveRoot.coe_units_iff.2 hA).pow_eq_one hn)]

/-- **The bracket of a vector**: a skein of the first handlebody and its class in the sphere. -/
theorem HeegaardSplitting.exists_sphereValue (s : HeegaardSplitting oF g) (R : Type*) [CommRing R]
    (A : Rˣ) :
    ∃ ζ : BHMVSpace s R A →ₗ[R] R, ζ (BHMVSpace.ofLink s R A ∅) = 1 ∧
      (∀ u, SkeinModule.map s.lowerOrientation s.orientation R A Subtype.val u =
        ζ (BHMVSpace.mk s R A u) • SkeinModule.mk s.orientation R A ∅) ∧
      ∀ a b : R, a • SkeinModule.mk s.orientation R A ∅ = b • SkeinModule.mk s.orientation R A ∅ →
        a = b := by
  obtain ⟨e, -, -, he, -⟩ := SkeinModule.exists_linearEquiv_sphere (R := R) s.orientation A
  have hincl : SkeinModule.map s.lowerOrientation s.orientation R A Subtype.val =
      (BHMVSpace.hopfPairing s R A).flip (SkeinModule.mk s.upperOrientation R A ∅) := by
    refine SkeinModule.hom_ext _ R A fun L => ?_
    obtain ⟨K, hK⟩ : ∃ K : FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) = Subtype.val '' (L : Set s.lower) :=
      ⟨⟨_, FramedLink.exists_bands_image_of_preserves contMDiff_subtype_val
        Subtype.val_injective s.preserves_lower L⟩, rfl⟩
    rw [SkeinModule.map_mk_of_coe_eq contMDiff_subtype_val Subtype.val_injective
      s.preserves_lower hK, LinearMap.flip_apply]
    exact (s.isUnionPairing_hopfPairing R A L ∅ K
      (by rw [hK, FramedLink.coe_empty, Set.image_empty, Set.union_empty])).symm
  let f : SkeinModule s.lowerOrientation R A →ₗ[R] R :=
    e.toLinearMap ∘ₗ SkeinModule.map s.lowerOrientation s.orientation R A Subtype.val
  have hf : BHMVSpace.kernel s R A ≤ LinearMap.ker f := fun u hu => by
    show e _ = 0
    rw [hincl, LinearMap.flip_apply, LinearMap.mem_ker.1 hu, LinearMap.zero_apply, map_zero]
  refine ⟨(BHMVSpace.kernel s R A).liftQ f hf, ?_, fun u => e.injective ?_, fun a b h => ?_⟩
  · show e (SkeinModule.map _ _ R A Subtype.val _) = 1
    rw [SkeinModule.map_mk_of_coe_eq contMDiff_subtype_val Subtype.val_injective
      s.preserves_lower (L' := ∅)
      (by rw [FramedLink.coe_empty, FramedLink.coe_empty, Set.image_empty]), he]
  · rw [map_smul, he, smul_eq_mul, mul_one]
    rfl
  · simpa [map_smul, he] using congrArg e h

/-- The vector of the empty link reaches every vector when the skeins give all endomorphisms. -/
theorem HeegaardSplitting.exists_skeinOperator_eq (s : HeegaardSplitting oF g) {A : ℂˣ}
    (hsurj : ∀ X : Module.End ℂ (BHMVSpace s ℂ A), ∃ x, skeinOperator s ℂ A x = X)
    (w : BHMVSpace s ℂ A) : ∃ x, skeinOperator s ℂ A x (BHMVSpace.ofLink s ℂ A ∅) = w := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℂ
    (x := BHMVSpace.ofLink s ℂ A ∅) (s.mk_mk_empty_ne_zero ℂ A)
  obtain ⟨x, hx⟩ := hsurj (f.smulRight w)
  exact ⟨x, by rw [hx, LinearMap.smulRight_apply, hf, one_smul]⟩

variable [T2Space F] {s : HeegaardSplitting oF g} {p : ℕ} {A : ℂˣ}

/-- The mirror with conjugation fixes the class of a system of curves with vertical framing. -/
theorem mirrorConj_curveClass (hc : starRingEnd ℂ (A : ℂ) = ((A⁻¹ : ℂˣ) : ℂ)) (C : Set F) :
    mirrorConj oF hc (curveClass oF ℂ A C) = curveClass oF ℂ A C := by
  refine mirrorConj_mk oF hc ?_
  rw [FramedLink.ofSet]
  split
  · show inwardCopy J C ×ˢ Icc (-1 : ℝ) 1 = heightMirror '' (inwardCopy J C ×ˢ Icc (-1 : ℝ) 1)
    rw [heightMirror, prodMap_image_prod, image_id, image_neg_Icc, neg_neg]
  · rw [FramedLink.coe_empty, image_empty]

/-- The mirror with conjugation turns a coloured system round. -/
theorem mirrorConj_kirbyColouredSystem (hc : starRingEnd ℂ (A : ℂ) = ((A⁻¹ : ℂˣ) : ℂ))
    (γ : Fin g → Set F) :
    mirrorConj oF hc (kirbyColouredSystem oF p A γ) =
      kirbyColouredSystem oF p A (γ ∘ Fin.rev) := by
  have hpoly : ∀ P : ℂ[X], P.map (starRingEnd ℂ) = P → ∀ C : Set F,
      mirrorConj oF hc (aeval (R := ℂ) (A := SkeinAlgebra oF ℂ A) (curveClass oF ℂ A C) P) =
        aeval (R := ℂ) (A := SkeinAlgebra oF ℂ A) (curveClass oF ℂ A C) P := by
    intro P hP C
    rw [aeval_eq_sum_range, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smulₛₗ, mirrorConj_pow oF hc, mirrorConj_curveClass hc,
      show starRingEnd ℂ (P.coeff i) = P.coeff i by
        conv_rhs => rw [← hP, coeff_map]]
  have hreal : (twistedColor A (levelColours p) 0).map (starRingEnd ℂ) =
      twistedColor A (levelColours p) 0 := by
    simp only [twistedColor, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Chebyshev.map_S, zpow_zero, Units.val_one, mul_one]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    rw [← Polynomial.eval_map_apply, Chebyshev.map_S]
    simp [hc]
    ring_nf
  have hlist : ∀ l : List (Fin g),
      mirrorConj oF hc ((l.map fun i => aeval (R := ℂ) (A := SkeinAlgebra oF ℂ A)
        (curveClass oF ℂ A (γ i)) (twistedColor A (levelColours p) 0)).prod) =
      ((l.reverse.map fun i => aeval (R := ℂ) (A := SkeinAlgebra oF ℂ A)
        (curveClass oF ℂ A (γ i)) (twistedColor A (levelColours p) 0)).prod) := by
    intro l
    induction l with
    | nil => simpa using mirrorConj_one oF hc
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons, mirrorConj_mul oF hc, ih, hpoly _ hreal,
        List.reverse_cons, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton]
  rw [kirbyColouredSystem, hlist, List.finRange_reverse, List.map_map]
  rfl

/-- A system of meridians numbered backwards is a system of meridians. -/
theorem HeegaardSplitting.IsMeridianSystem.rev {γ : Fin g → Set F}
    (h : s.IsMeridianSystem γ) : s.IsMeridianSystem (γ ∘ Fin.rev) :=
  ⟨fun _ => h.1 _, fun i j hij => h.2.1 fun e => hij (Fin.rev_injective e),
    by rw [show (⋃ i, (γ ∘ Fin.rev) i) = ⋃ i, γ i from Fin.rev_surjective.iUnion_comp γ]
       exact h.2.2.1,
    fun _ => h.2.2.2 _⟩

/-- Meridians that multiply the vector of the handlebody by the value of a circle multiply it,
coloured, by a power of the value of the coloured circle. -/
theorem skeinOperator_kirbyColouredSystem_empty {γ : Fin g → Set F}
    (hδ : ∀ i, skeinOperator s ℂ A (curveClass oF ℂ A (γ i)) (BHMVSpace.ofLink s ℂ A ∅) =
      (-((A : ℂ) ^ 2) - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) • BHMVSpace.ofLink s ℂ A ∅) :
    skeinOperator s ℂ A (kirbyColouredSystem oF p A γ) (BHMVSpace.ofLink s ℂ A ∅) =
      colouredStabilizer A (levelColours p) 0 ^ g • BHMVSpace.ofLink s ℂ A ∅ := by
  obtain ⟨ρ, hρ⟩ := s.exists_algHom_skeinOperator ℂ A
  set e := BHMVSpace.ofLink s ℂ A ∅
  have h1 : ∀ i, ρ (aeval (R := ℂ) (A := SkeinAlgebra oF ℂ A) (curveClass oF ℂ A (γ i))
      (twistedColor A (levelColours p) 0)) e = colouredStabilizer A (levelColours p) 0 • e := by
    intro i
    rw [← aeval_algHom_apply]
    refine (Module.End.aeval_apply_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2
      ((congrArg (fun T : Module.End ℂ (BHMVSpace s ℂ A) => T e) (hρ _)).trans (hδ i)),
      s.mk_mk_empty_ne_zero ℂ A⟩).trans ?_
    simp [colouredStabilizer, e]
  have hlist : ∀ l : List (Fin g),
      ρ ((l.map fun i => aeval (R := ℂ) (A := SkeinAlgebra oF ℂ A)
        (curveClass oF ℂ A (γ i)) (twistedColor A (levelColours p) 0)).prod) e =
        colouredStabilizer A (levelColours p) 0 ^ l.length • e := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply, ih, map_smul, h1,
        smul_smul, List.length_cons, pow_succ]
  rw [← hρ, kirbyColouredSystem, hlist, List.length_finRange]

section Values

variable {B : BHMVSpace s ℂ A →ₗ[ℂ] BHMVSpace s ℂ A →ₛₗ[starRingEnd ℂ] ℂ}

/-- **The values of the form** on all skeins. -/
theorem IsBHMVHermitianForm.apply_skeinOperator (hB : IsBHMVHermitianForm s p A B)
    {γ : Fin g → Set F} (hγ : s.IsMeridianSystem γ) {ζ : BHMVSpace s ℂ A →ₗ[ℂ] ℂ}
    (hζ : ∀ u, SkeinModule.map s.lowerOrientation s.orientation ℂ A Subtype.val u =
      ζ (BHMVSpace.mk s ℂ A u) • SkeinModule.mk s.orientation ℂ A ∅)
    (hc : starRingEnd ℂ (A : ℂ) = ((A⁻¹ : ℂˣ) : ℂ))
    (x : SkeinAlgebra oF ℂ A) (v : BHMVSpace s ℂ A) :
    B v (skeinOperator s ℂ A x (BHMVSpace.ofLink s ℂ A ∅)) =
      (((Real.sqrt p / ‖(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2‖) ^ (g + 1) : ℝ) : ℂ)⁻¹ *
        ζ (skeinOperator s ℂ A (kirbyColouredSystem oF p A γ * mirrorConj oF hc x) v) := by
  obtain ⟨ρ, hρ⟩ := s.exists_algHom_skeinOperator ℂ A
  set k : ℂ := (((Real.sqrt p / ‖(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2‖) ^ (g + 1) : ℝ) : ℂ)⁻¹
  set Ω := kirbyColouredSystem oF p A γ
  simp only [← hρ]
  obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (BHMVSpace.kernel s ℂ A) v
  show B (BHMVSpace.mk s ℂ A u) _ = _ * ζ (ρ _ (BHMVSpace.mk s ℂ A u))
  induction x using SkeinModule.induction_on with
  | hmk L =>
    obtain ⟨L', hL'⟩ : ∃ L' : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ),
        (L' : Set (F × ℝ)) = heightMirror '' (L : Set (F × ℝ)) :=
      ⟨_, SkeinAlgebra.coe_map_heightMirror oF L⟩
    rw [mirrorConj_mk oF hc hL']
    induction u using SkeinModule.induction_on with
    | hmk K =>
      obtain ⟨w, hw⟩ := Submodule.mkQ_surjective (BHMVSpace.kernel s ℂ A)
        (skeinOperator s ℂ A (Ω * SkeinModule.mk (thickenedOrientation oF) ℂ A L')
          (BHMVSpace.ofLink s ℂ A K))
      rw [hρ, hρ]
      refine (hB.2.2 γ hγ K L L' w (ζ (BHMVSpace.mk s ℂ A w)) hL' hw (hζ w)).trans ?_
      exact congrArg (fun t => k * ζ t) hw
    | hadd u₁ u₂ h₁ h₂ =>
      simp only [map_add, LinearMap.add_apply, h₁, h₂, mul_add]
    | hsmul r u h =>
      simp only [map_smul, LinearMap.smul_apply, h, smul_eq_mul, mul_left_comm]
  | hadd x y hx hy =>
    simp only [map_add, LinearMap.add_apply, mul_add, hx, hy]
  | hsmul r x h =>
    simp only [map_smul, map_smulₛₗ, LinearMap.smul_apply, mul_smul_comm, smul_eq_mul, h,
      mul_left_comm]

/-- The conjugate of the parameter of a form is its inverse. -/
theorem IsBHMVHermitianForm.conj_parameter (hB : IsBHMVHermitianForm s p A B) :
    starRingEnd ℂ (A : ℂ) = ((A⁻¹ : ℂˣ) : ℂ) :=
  conj_eq_inv_of_isPrimitiveRoot hB.1.2.2 (by have := hB.1.2.1; omega)

/-- **Mirror images are adjoint.** -/
theorem IsBHMVHermitianForm.adjoint (hB : IsBHMVHermitianForm s p A B)
    (hex : ∃ γ, s.IsMeridianSystem γ)
    (hcyc : ∀ w, ∃ x, skeinOperator s ℂ A x (BHMVSpace.ofLink s ℂ A ∅) = w)
    (L L' : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ))
    (hL : (L' : Set (F × ℝ)) = Prod.map id (Neg.neg : ℝ → ℝ) '' (L : Set (F × ℝ)))
    (v w : BHMVSpace s ℂ A) :
    B (skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L) v) w =
      B v (skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L') w) := by
  obtain ⟨γ, hγ⟩ := hex
  obtain ⟨ζ, -, hζ, -⟩ := s.exists_sphereValue ℂ A
  obtain ⟨ρ, hρ⟩ := s.exists_algHom_skeinOperator ℂ A
  have hc := hB.conj_parameter
  obtain ⟨x, rfl⟩ := hcyc w
  have h2 : skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L')
      (skeinOperator s ℂ A x (BHMVSpace.ofLink s ℂ A ∅)) =
      skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L' * x)
        (BHMVSpace.ofLink s ℂ A ∅) := by
    simp only [← hρ, map_mul, Module.End.mul_apply]
  rw [h2, hB.apply_skeinOperator hγ hζ hc, hB.apply_skeinOperator hγ hζ hc, mirrorConj_mul oF hc,
    mirrorConj_mk oF hc (K' := L) ?_]
  · simp only [← hρ, map_mul, Module.End.mul_apply]
  · rw [hL, ← image_comp]
    simp [Function.comp_def, heightMirror, Prod.map]

/-- **The norm of the handlebody.** -/
theorem IsBHMVHermitianForm.norm_empty (hB : IsBHMVHermitianForm s p A B)
    {γ : Fin g → Set F} (hγ : s.IsMeridianSystem γ)
    (hδ : ∀ i, skeinOperator s ℂ A (curveClass oF ℂ A (γ i)) (BHMVSpace.ofLink s ℂ A ∅) =
      (-((A : ℂ) ^ 2) - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) • BHMVSpace.ofLink s ℂ A ∅)
    (hst : colouredStabilizer A (levelColours p) 0 =
      ((p / ‖(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2‖ ^ 2 : ℝ) : ℂ)) :
    B (BHMVSpace.ofLink s ℂ A ∅) (BHMVSpace.ofLink s ℂ A ∅) =
      (((Real.sqrt p / ‖(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2‖) ^ ((g : ℤ) - 1) : ℝ) : ℂ) := by
  obtain ⟨ζ, hζe, hζ, -⟩ := s.exists_sphereValue ℂ A
  have hc := hB.conj_parameter
  have h := hB.apply_skeinOperator hγ hζ hc 1 (BHMVSpace.ofLink s ℂ A ∅)
  rw [s.skeinOperator_one, Module.End.one_apply, mirrorConj_one oF hc, mul_one,
    skeinOperator_kirbyColouredSystem_empty hδ, map_smul, hζe, smul_eq_mul, mul_one, hst] at h
  rw [h]
  set D := Real.sqrt p / ‖(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2‖ with hD
  have hsq : (p / ‖(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2‖ ^ 2 : ℝ) = D ^ 2 := by
    rw [hD, div_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
  rw [hsq, ← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  congr 1
  have h0 : D ≠ 0 := totalDimension_ne_zero hB.1.2.2 hB.1.2.1
  rw [← pow_mul, zpow_sub₀ h0, zpow_natCast, zpow_one, pow_succ]
  field_simp
  ring

/-- **There is at most one form.** -/
theorem IsBHMVHermitianForm.eq_of_cyclic (hB : IsBHMVHermitianForm s p A B)
    {B' : BHMVSpace s ℂ A →ₗ[ℂ] BHMVSpace s ℂ A →ₛₗ[starRingEnd ℂ] ℂ}
    (hB' : IsBHMVHermitianForm s p A B') (hex : ∃ γ, s.IsMeridianSystem γ)
    (hcyc : ∀ w, ∃ x, skeinOperator s ℂ A x (BHMVSpace.ofLink s ℂ A ∅) = w) : B = B' := by
  obtain ⟨γ, hγ⟩ := hex
  obtain ⟨ζ, -, hζ, -⟩ := s.exists_sphereValue ℂ A
  refine LinearMap.ext fun v => LinearMap.ext fun w => ?_
  obtain ⟨x, rfl⟩ := hcyc w
  rw [hB.apply_skeinOperator hγ hζ hB.conj_parameter,
    hB'.apply_skeinOperator hγ hζ hB.conj_parameter]

end Values

/-- **The converse**: a Hermitian form with adjoint mirror images and the norm of the handlebody
is the form of the theory where the coloured meridians project onto the line of the
handlebody. -/
theorem IsBHMVHermitianForm.of_adjoint (hp : Odd p) (h3 : 3 ≤ p)
    (hA : IsPrimitiveRoot A (2 * p))
        {B : BHMVSpace s ℂ A →ₗ[ℂ] BHMVSpace s ℂ A →ₛₗ[starRingEnd ℂ] ℂ}
    (hherm : ∀ v w, B w v = starRingEnd ℂ (B v w))
    (hadj : ∀ L L' : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (L' : Set (F × ℝ)) = Prod.map id (Neg.neg : ℝ → ℝ) '' (L : Set (F × ℝ)) →
        ∀ v w, B (skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L) v) w =
          B v (skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L') w))
    (hnorm : B (BHMVSpace.ofLink s ℂ A ∅) (BHMVSpace.ofLink s ℂ A ∅) =
      (((Real.sqrt p / ‖(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2‖) ^ ((g : ℤ) - 1) : ℝ) : ℂ))
    (hst : colouredStabilizer A (levelColours p) 0 =
      ((p / ‖(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2‖ ^ 2 : ℝ) : ℂ))
    (hline : ∀ γ : Fin g → Set F, s.IsMeridianSystem γ →
      (∀ i, skeinOperator s ℂ A (curveClass oF ℂ A (γ i)) (BHMVSpace.ofLink s ℂ A ∅) =
        (-((A : ℂ) ^ 2) - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) • BHMVSpace.ofLink s ℂ A ∅) ∧
      ∀ w, ∃ a : ℂ, skeinOperator s ℂ A (kirbyColouredSystem oF p A γ) w =
        a • BHMVSpace.ofLink s ℂ A ∅) :
    IsBHMVHermitianForm s p A B := by
  refine ⟨⟨hp, h3, hA⟩, hherm, fun γ hγ L₁ L₂ L₂' u z hL hu hz => ?_⟩
  obtain ⟨ζ, hζe, hζ, hinj⟩ := s.exists_sphereValue ℂ A
  obtain ⟨ρ, hρ⟩ := s.exists_algHom_skeinOperator ℂ A
  have hc := conj_eq_inv_of_isPrimitiveRoot hA (by omega)
  set e := BHMVSpace.ofLink s ℂ A ∅
  -- adjoints of all skeins
  have hadjx : ∀ x v w, B (ρ x v) w = B v (ρ (mirrorConj oF hc x) w) := by
    intro x
    induction x using SkeinModule.induction_on with
    | hmk L =>
      intro v w
      rw [mirrorConj_mk oF hc (SkeinAlgebra.coe_map_heightMirror oF L), hρ, hρ]
      exact hadj L _ (SkeinAlgebra.coe_map_heightMirror oF L) v w
    | hadd x y hx hy => intro v w; simp [hx, hy]
    | hsmul r x hx => intro v w; simp [hx]
  set Ω := kirbyColouredSystem oF p A γ
  set v := ρ (SkeinModule.mk (thickenedOrientation oF) ℂ A L₂') (BHMVSpace.ofLink s ℂ A L₁)
  obtain ⟨a, ha⟩ := (hline γ hγ).2 v
  have hza : z = a := by
    refine (hinj _ _ ((hζ u).symm.trans hz)).symm.trans ?_
    rw [hu, ← hρ, map_mul, Module.End.mul_apply, hρ, ha, map_smul, hζe, smul_eq_mul, mul_one]
  have hΩ : ρ (mirrorConj oF hc Ω) e =
      ((p / ‖(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2‖ ^ 2 : ℝ) : ℂ) ^ g • e := by
    rw [mirrorConj_kirbyColouredSystem hc, hρ,
      skeinOperator_kirbyColouredSystem_empty (hline _ hγ.rev).1, hst]
  have key := hadjx Ω v e
  rw [hΩ, hρ Ω, ha, map_smul, LinearMap.smul_apply, map_smulₛₗ, map_pow, Complex.conj_ofReal,
    hnorm, smul_eq_mul, smul_eq_mul] at key
  rw [← hρ, hρ, ← hadj L₂' L₂ ?_, ← hρ]
  · show B v e = _
    rw [hza]
    set D := Real.sqrt p / ‖(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2‖ with hDdef
    have hD : D ≠ 0 := totalDimension_ne_zero hA h3
    have hsq : (p / ‖(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2‖ ^ 2 : ℝ) = D ^ 2 := by
      rw [hDdef, div_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
    rw [hsq, zpow_sub₀ hD, zpow_natCast, zpow_one] at key
    push_cast at key ⊢
    have hD' : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hD
    rw [← pow_mul, two_mul, pow_add, pow_succ] at *
    field_simp at key ⊢
    linear_combination -key
  · rw [hL, ← image_comp]
    simp [Prod.map]

end WRT

end
