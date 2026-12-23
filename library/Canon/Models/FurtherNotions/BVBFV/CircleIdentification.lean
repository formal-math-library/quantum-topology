/-
The residual fields of the circle glued from two intervals.
-/
import Canon.Lemmas.FieldTheory.BVBFV.IntervalClasses
import Canon.Lemmas.FieldTheory.BVBFV.SeamForm
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.FurtherNotions.BVBFV.CircleArcs
import Canon.Lemmas.FurtherNotions.BVBFV.CompatibleIff

/-!
# The residual fields of the circle

The circle is glued from an interval with `𝔹` at both ends and one with `𝔸` at both ends.  Both
pieces carry residual fields, and together these are the residual fields of the circle: constants
`a` belong to the first piece and constants `b` to the second, forms `a` of degree one to the second
and forms `b` of degree one to the first, with the same integral.

## Main results

* `FurtherNotions.BVBFV.CircleGluing.identification_circle`: the values of the identification.
* `FurtherNotions.BVBFV.CircleGluing.bijective_identification_circle`
* `FurtherNotions.BVBFV.CircleGluing.seamForm_circle`: the quadratic form of the seam is zero.
-/

open Set Function Topology Module Manifold
open scoped Manifold ContDiff
open BVBFV IntervalModel IntervalEdge

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.BVBFV.CircleGluing

/-- **The circle glued from two intervals**, the first with `𝔹` and the second with `𝔸` at both
ends. -/
def gluing : BoundaryGluing (interval ∅) (interval univ) circle where
  S := (interval ∅).N
  seamOrientation := (interval ∅).boundaryOrientation
  seam₁ := id
  seam₁_spec := ⟨contMDiff_id, IsEmbedding.id, fun x => Orientation.preservesAt_id _ x,
    range_id (α := (interval ∅).N) ▸ isClopen_univ, fun x _ => id⟩
  seam₂ := (Sum.swap : Ends → Ends)
  seam₂_spec := ⟨ContMDiff.swap, (Homeomorph.sumComm _ _).isEmbedding, reverses_swap,
    isClopen_discrete (X := Ends) _, subset_univ _⟩
  seam := seam
  fold := Sum.elim (arc 0) (arc 1)
  isCutAlong := isCutAlong_arcs
  preserves_fold := (Orientation.preserves_sum_iff _ _ _ _).2 ⟨preserves_arc 0, preserves_arc 1⟩
  outer := fun x => (x : Empty).elim
  outer_spec := by
    refine ⟨fun x => (x : Empty).elim, fun x => (x : Empty).elim, ?_, fun x => (x : Empty).elim,
      (eq_univ_of_forall fun x => (x : Empty).elim).symm⟩
    refine (eq_empty_of_forall_notMem fun x hx => (hx.choose : Empty).elim).trans
      (eq_empty_of_forall_notMem ?_).symm
    rintro _ (⟨x, hx, -⟩ | ⟨x, hx, -⟩)
    exacts [hx ⟨x, rfl⟩, hx ⟨Sum.swap (x : Ends), Sum.swap_swap _⟩]

/-- The constant one on the circle. -/
def one (s : Set circle.N) : LinearMap.ker
    (relativeExtDerivLinear (𝓡∂ (0 + 1)) circle.M (𝓡 0) circle.incl s 0) :=
  ⟨⟨fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡∂ (0 + 1)) x) (Fin 0) 1,
    isSmoothForm_constOfIsEmpty_const 1, fun x => (x : Empty).elim⟩,
    LinearMap.mem_ker.2 (extDeriv_constOfIsEmpty_const 1)⟩

/-- The integral of a form of degree one over the circle. -/
def period (η : (x : circle.M) → TangentSpace (𝓡∂ (0 + 1)) x [⋀^Fin 1]→L[ℝ] ℝ) : ℝ :=
  Manifold.integral (𝓡∂ (0 + 1)) circle.orientation η

/-- The product with the constant one on the left does not change the integral. -/
theorem wedgeIntegral_one_left
    (η : (x : circle.M) → TangentSpace (𝓡∂ (0 + 1)) x [⋀^Fin 1]→L[ℝ] ℝ) :
    circle.wedgeIntegral (one circle.bPart).1.1 η = period η := by
  refine congrArg (Manifold.integral (𝓡∂ (0 + 1)) circle.orientation) (funext fun z => ?_)
  ext v
  exact (LocalCohomology.wedgeAt_degree_zero (E := EuclideanSpace ℝ (Fin 1)) _ _ v).trans
    (one_mul _)

/-- The product with the constant one on the right does not change the integral. -/
theorem wedgeIntegral_one_right
    (η : (x : circle.M) → TangentSpace (𝓡∂ (0 + 1)) x [⋀^Fin 1]→L[ℝ] ℝ) :
    circle.wedgeIntegral η (one circle.aPart).1.1 = period η := by
  refine congrArg (Manifold.integral (𝓡∂ (0 + 1)) circle.orientation) (funext fun z => ?_)
  ext v
  exact (wedgeAt_one_zero_apply (V := EuclideanSpace ℝ (Fin 1)) (η z) _ v).trans (mul_one _)

/-- A multiple of a vector is determined by a pairing. -/
theorem eq_smul_of_pairing {A A' B B' : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup A']
    [Module ℝ A'] [AddCommGroup B] [Module ℝ B] [AddCommGroup B'] [Module ℝ B']
    (Q : A →ₗ[ℝ] B →ₗ[ℝ] ℝ) (Q' : A' →ₗ[ℝ] B' →ₗ[ℝ] ℝ) {x : A} {y : B} {x' e : A'} {y' u : B'}
    {r : ℝ} (hx : x = 0) (h : Q x y + Q' x' y' = r) (hu : y' = u) (he : ∃ c : ℝ, c • e = x')
    (h1 : Q' e u = 1) : x' = r • e := by
  obtain ⟨c, rfl⟩ := he
  rw [hx, hu, map_zero, LinearMap.zero_apply, zero_add, map_smul, LinearMap.smul_apply, h1,
    smul_eq_mul, mul_one] at h
  rw [h]

variable {b₁ : ∀ g h, ResidualFields none g →ₗ[ℝ] ResidualFields none h →ₗ[ℝ] ℝ}
  {b₂ : ∀ g h, ResidualFields both g →ₗ[ℝ] ResidualFields both h →ₗ[ℝ] ℝ}
  {b : ∀ g h, ResidualFields circle g →ₗ[ℝ] ResidualFields circle h →ₗ[ℝ] ℝ}
  {Φ : ∀ g, ResidualFields circle g →ₗ[ℝ] PairResidual none both g}

/-- **The compatible identification for the circle**, glued from two intervals which both carry
residual fields. -/
theorem identification_circle (hb₁ : IsResidualPairing none b₁) (hb₂ : IsResidualPairing both b₂)
    (hb : IsResidualPairing circle b) (hΦ : IsCompatibleIdentification gluing b₁ b₂ b Φ) :
    Φ _ (residualA circle 0 (circle.classA 0 (one _))) = (residualA none 0 oneClass, 0) ∧
    Φ _ (residualB circle 0 (circle.classB 0 (one _))) = (0, residualB both 0 oneClassB) ∧
    (∀ α : circle.closedA 1, Φ _ (residualA circle 1 (circle.classA 1 α)) =
      (0, residualA both 1 (period α.1.1 • dtClass))) ∧
    ∀ β : circle.closedB 1, Φ _ (residualB circle 1 (circle.classB 1 β)) =
      (residualB none 1 (period β.1.1 • dtClassB), 0) := by
  choose resA rA hresA hrA using gluing.exists_restrictionA
  choose resB rB hresB hrB using gluing.exists_restrictionB
  have hrA' : ∀ (p : ℕ) (α : circle.closedA p) (α₁ : none.closedA p),
      α₁.1.1 = pullback (𝓡∂ (0 + 1)) (𝓡∂ (0 + 1)) (gluing.fold ∘ Sum.inl) α.1.1 →
      rA p (circle.classA p α) = none.classA p α₁ := fun p α α₁ h => by
    rw [hrA, show resA p α = α₁ from Subtype.ext (Subtype.ext ((hresA p α).trans h.symm))]
  have hrB' : ∀ (q : ℕ) (β : circle.closedB q) (β₂ : both.closedB q),
      β₂.1.1 = pullback (𝓡∂ (0 + 1)) (𝓡∂ (0 + 1)) (gluing.fold ∘ Sum.inr) β.1.1 →
      rB q (circle.classB q β) = both.classB q β₂ := fun q β β₂ h => by
    rw [hrB, show resB q β = β₂ from Subtype.ext (Subtype.ext ((hresB q β).trans h.symm))]
  obtain ⟨τ, σ, h, hA, hB⟩ := exists_maps_of_compatible gluing hrA' hrB' hb₁ hb₂ hb hΦ
  have hA0 : rA 0 (circle.classA 0 (one _)) = oneClass := hrA' 0 _ _ (by
    funext x
    ext v
    refine Eq.trans ?_ (pullback_apply _ _ _ _).symm
    rfl)
  have hB0 : rB 0 (circle.classB 0 (one _)) = oneClassB := hrB' 0 _ _ (by
    funext x
    ext v
    refine Eq.trans ?_ (pullback_apply _ _ _ _).symm
    rfl)
  have hτ0 : ∀ x, τ 0 x = 0 := fun x => (subsingleton_cohomologyA_both (by decide)).elim _ _
  have hσ0 : ∀ y, σ 0 y = 0 := fun y => (subsingleton_cohomologyB_none (by decide)).elim _ _
  have hA1 : ∀ x, rA 1 x = 0 := fun x => (subsingleton_cohomologyA_none (by decide)).elim _ _
  have hB1 : ∀ y, rB 1 y = 0 := fun y => (subsingleton_cohomologyB_both (by decide)).elim _ _
  refine ⟨(hA 0 _).trans (Prod.ext (congrArg (residualA none 0) hA0)
      ((congrArg (residualA both 0) (hτ0 _)).trans (map_zero _))),
    (hB 0 _).trans (Prod.ext ((congrArg (residualB none 0) (hσ0 _)).trans (map_zero _))
      (congrArg (residualB both 0) hB0)),
    fun α => (hA 1 _).trans (Prod.ext ((congrArg (residualA none 1) (hA1 _)).trans (map_zero _))
      (congrArg (residualA both 1) ?_)),
    fun β => (hB 1 _).trans (Prod.ext (congrArg (residualB none 1) ?_)
      ((congrArg (residualB both 1) (hB1 _)).trans (map_zero _)))⟩
  · exact eq_smul_of_pairing (classPairing none 1 0).flip (classPairing both 1 0).flip
      (hA1 (circle.classA 1 α)) ((h 1 0 (circle.classA 1 α) (circle.classB 0 (one _))).trans
        ((classPairing_apply circle _ _).trans (wedgeIntegral_one_left _))) hB0
      ((IntervalForms.bijective_smul_classDt rfl).2 _)
      ((classPairing_apply both _ _).trans wedgeIntegral_one_dt)
  · exact eq_smul_of_pairing (classPairing both 0 1) (classPairing none 0 1)
      (hB1 (circle.classB 1 β)) ((add_comm _ _).trans
        ((h 0 1 (circle.classA 0 (one _)) (circle.classB 1 β)).trans
        ((classPairing_apply circle _ _).trans (wedgeIntegral_one_right _)))) hA0
      (bijective_smul_dtClassB.2 _) ((classPairing_apply none _ _).trans wedgeIntegral_dt_one)

/-- A generator of a line is not zero. -/
theorem ne_zero_of_bijective_smul {X : Type*} [AddCommGroup X] [Module ℝ X] {x : X}
    (h : Bijective fun a : ℝ => a • x) : x ≠ 0 :=
  fun hx => one_ne_zero (h.1 (by simp [hx]))

/-- A linear map from the residual fields is onto when all classes are values. -/
theorem range_eq_top_of_classes {n : ℕ} {P₁ P₂ : PolarisedManifold n} {V : ℤ → Type}
    [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)] {Φ : ∀ g, V g →ₗ[ℝ] PairResidual P₁ P₂ g}
    (hA₁ : ∀ (p : ℕ) x, (residualA P₁ p x, 0) ∈ LinearMap.range (Φ (1 - p)))
    (hB₁ : ∀ (q : ℕ) y, (residualB P₁ q y, 0) ∈ LinearMap.range (Φ ((n : ℤ) - 1 - q)))
    (hA₂ : ∀ (p : ℕ) x, (0, residualA P₂ p x) ∈ LinearMap.range (Φ (1 - p)))
    (hB₂ : ∀ (q : ℕ) y, (0, residualB P₂ q y) ∈ LinearMap.range (Φ ((n : ℤ) - 1 - q))) (g : ℤ) :
    Surjective (Φ g) := by
  have h₁ : (fun g => (LinearMap.range (Φ g)).mkQ ∘ₗ LinearMap.inl ℝ (ResidualFields P₁ g)
      (ResidualFields P₂ g)) = fun g => 0 :=
    residual_ext P₁ (fun p x => (Submodule.Quotient.mk_eq_zero _).2 (hA₁ p x))
      fun q y => (Submodule.Quotient.mk_eq_zero _).2 (hB₁ q y)
  have h₂ : (fun g => (LinearMap.range (Φ g)).mkQ ∘ₗ LinearMap.inr ℝ (ResidualFields P₁ g)
      (ResidualFields P₂ g)) = fun g => 0 :=
    residual_ext P₂ (fun p x => (Submodule.Quotient.mk_eq_zero _).2 (hA₂ p x))
      fun q y => (Submodule.Quotient.mk_eq_zero _).2 (hB₂ q y)
  rintro ⟨v, w⟩
  have e₁ : ((v, 0) : PairResidual P₁ P₂ g) ∈ LinearMap.range (Φ g) :=
    (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun (congrFun h₁ g) v)
  have e₂ : ((0, w) : PairResidual P₁ P₂ g) ∈ LinearMap.range (Φ g) :=
    (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun (congrFun h₂ g) w)
  have e := Submodule.add_mem _ e₁ e₂
  rwa [show ((v, 0) : PairResidual P₁ P₂ g) + (0, w) = (v, w) from
    Prod.ext (add_zero v) (zero_add w)] at e

/-- A linear map of a line has values in a submodule when it has one at a non-zero vector. -/
theorem mem_of_line {X W : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup W] [Module ℝ W]
    (L : X →ₗ[ℝ] W) {R : Submodule ℝ W} {e : X} (he : Bijective fun a : ℝ => a • e) {c : ℝ}
    (hc : c ≠ 0) {w : W} (hw : w ∈ R) (h : w = L (c • e)) (x : X) : L x ∈ R := by
  obtain ⟨a, rfl⟩ := he.2 x
  have h' := R.smul_mem (a / c) hw
  rwa [h, ← map_smul, smul_smul, div_mul_cancel₀ a hc] at h'

/-- **The residual fields of the circle are those of the two pieces together.** -/
theorem bijective_identification_circle (hb₁ : IsResidualPairing none b₁)
    (hb₂ : IsResidualPairing both b₂) (hb : IsResidualPairing circle b)
    (hΦ : IsCompatibleIdentification gluing b₁ b₂ b Φ) (g : ℤ) : Bijective (Φ g) := by
  obtain ⟨hA0, hB0, hA1, hB1⟩ := identification_circle hb₁ hb₂ hb hΦ
  have e₁ : Bijective fun a : ℝ => a • oneClass := IntervalForms.bijective_smul_classOne rfl
  have e₂ : Bijective fun a : ℝ => a • dtClass := IntervalForms.bijective_smul_classDt rfl
  obtain ⟨β, hβ⟩ : ∃ β : circle.closedB 1, period β.1.1 ≠ 0 := by
    by_contra! h
    have h0 : circle.classA 0 (one _) = 0 :=
      eq_zero_of_classPairing_left circle (q := 1) rfl _ fun y => by
        obtain ⟨β, rfl⟩ := classB_surjective circle _ y
        exact (classPairing_apply circle _ _).trans ((wedgeIntegral_one_right _).trans (h β))
    refine ne_zero_of_bijective_smul e₁ ?_
    refine (componentA_residualA none 0 oneClass).symm.trans ?_
    have h1 := hA0
    rw [h0, map_zero, map_zero] at h1
    exact (congrArg (fun z => componentA none 0 z.1) h1.symm).trans rfl
  obtain ⟨α, hα⟩ : ∃ α : circle.closedA 1, period α.1.1 ≠ 0 := by
    by_contra! h
    have h0 : circle.classB 0 (one _) = 0 :=
      eq_zero_of_classPairing_right circle (p := 1) rfl _ fun x => by
        obtain ⟨α, rfl⟩ := classA_surjective circle _ x
        exact (classPairing_apply circle _ _).trans ((wedgeIntegral_one_left _).trans (h α))
    refine ne_zero_of_bijective_smul bijective_smul_oneClassB ?_
    refine (componentB_residualB both 0 oneClassB).symm.trans ?_
    have h1 := hB0
    rw [h0, map_zero, map_zero] at h1
    exact (congrArg (fun z => componentB both 0 z.2) h1.symm).trans rfl
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv =>
    (hb.isOddSymplectic circle).2.2.2.2 g v fun h w => by
      rw [← hΦ.1, hv, map_zero, LinearMap.zero_apply],
    range_eq_top_of_classes (fun p x => ?_) (fun q y => ?_) (fun p x => ?_) (fun q y => ?_) g⟩
  · by_cases hp : p = 0
    · subst hp
      exact mem_of_line (LinearMap.inl ℝ (ResidualFields none (1 - (0 : ℕ)))
        (ResidualFields both (1 - (0 : ℕ))) ∘ₗ residualA none 0) e₁ one_ne_zero
        (LinearMap.mem_range_self (Φ (1 - (0 : ℕ))) _)
        (hA0.trans (congrArg (fun z => (residualA none 0 z, 0)) (one_smul ℝ oneClass).symm)) x
    · rw [(subsingleton_cohomologyA_none hp).elim x 0, map_zero]
      exact Submodule.zero_mem _
  · by_cases hq : q = 1
    · subst hq
      exact mem_of_line (LinearMap.inl ℝ (ResidualFields none (((0 : ℕ) : ℤ) - 1 - (1 : ℕ)))
        (ResidualFields both (((0 : ℕ) : ℤ) - 1 - (1 : ℕ))) ∘ₗ residualB none 1)
        bijective_smul_dtClassB hβ (LinearMap.mem_range_self (Φ (((0 : ℕ) : ℤ) - 1 - (1 : ℕ))) _)
        (hB1 β) y
    · rw [(subsingleton_cohomologyB_none hq).elim y 0, map_zero]
      exact Submodule.zero_mem _
  · by_cases hp : p = 1
    · subst hp
      exact mem_of_line (LinearMap.inr ℝ (ResidualFields none (1 - (1 : ℕ)))
        (ResidualFields both (1 - (1 : ℕ))) ∘ₗ residualA both 1) e₂ hα
        (LinearMap.mem_range_self (Φ (1 - (1 : ℕ))) _) (hA1 α) x
    · rw [(subsingleton_cohomologyA_both hp).elim x 0, map_zero]
      exact Submodule.zero_mem _
  · by_cases hq : q = 0
    · subst hq
      exact mem_of_line (LinearMap.inr ℝ (ResidualFields none (((0 : ℕ) : ℤ) - 1 - (0 : ℕ)))
        (ResidualFields both (((0 : ℕ) : ℤ) - 1 - (0 : ℕ))) ∘ₗ residualB both 0)
        bijective_smul_oneClassB one_ne_zero
        (LinearMap.mem_range_self (Φ (((0 : ℕ) : ℤ) - 1 - (0 : ℕ))) _)
        (hB0.trans (congrArg (fun z => (0, residualB both 0 z)) (one_smul ℝ oneClassB).symm)) y
    · rw [(subsingleton_cohomologyB_both hq).elim y 0, map_zero]
      exact Submodule.zero_mem _

/-- **The two points of the seam cancel:** the quadratic form of the circle is zero. -/
theorem seamForm_circle (G₁ : GaugeFixing none) (G₂ : GaugeFixing both) (g h : ℤ)
    (v : PairResidual none both g) (w : PairResidual none both h) :
    seamForm gluing G₁ G₂ g h v w = 0 := by
  have hc : ∀ (y : both.cohomologyB 0) (x : none.cohomologyA 0),
      gluing.classSeamPairing 0 0 y x = 0 := fun y x => by
    obtain ⟨β, rfl⟩ := classB_surjective both _ y
    obtain ⟨c, rfl⟩ := (IntervalForms.bijective_smul_classOne rfl).2 x
    have h0 : gluing.classSeamPairing 0 0 (both.classB 0 β) oneClass = 0 := by
      refine (gluing.classSeamPairing_apply _ _).trans
        (Eq.trans (congrArg _ (congrArg _ (funext fun s => ?_)))
          (gluing.seam_eq_zero_of_restriction₁ (p := 0) rfl β (one _)))
      ext v
      exact (pullback_apply _ _ _ _).trans (pullback_apply _ _ _ _).symm
    exact (map_smul _ c oneClass).trans ((congrArg (c • ·) h0).trans (smul_zero c))
  have key : ∀ (g h : ℤ) (v : PairResidual none both g) (w : PairResidual none both h),
      gluing.seamLinear g h v w = 0 := fun g h v w =>
    gluing.seamLinear_eq_zero fun p q _ _ hpq => by
      obtain ⟨rfl, rfl⟩ : q = 0 ∧ p = 0 := by omega
      exact hc _ _
  rw [gluing.seamForm_eq, gluing.seamBilin_apply, key, key, mul_zero, add_zero]

end FurtherNotions.BVBFV.CircleGluing

end
