/-
The operators of the skeins with Laurent polynomial coefficients of a surface without marked
points.
-/
import Canon.Skein.SkeinModuleAt
import Canon.Lemmas.Skein.AlgebraMap
import Canon.Lemmas.QuantumRep.TorusTwelfthRoot
import Canon.Lemmas.QuantumRep.OperatorAlgebra

/-!
# The operators of skeins with Laurent polynomial coefficients

Let `S` be an oriented surface and `A` a non-zero complex number.  A skein of the thickened
surface `S × ℝ` with coefficients in the Laurent polynomials `ℂ[t, t⁻¹]`, the variable `t` being
the parameter of the skein relations, has a class in the operator space of `S` without marked
points at the parameter `A`: the variable is sent to `A` and a framed link to its class.  This
file constructs this map and proves that it is the only one.

## Main definitions and results

* `QuantumRep.closedSkeinAlgEquiv o A`: the skein algebra of the surface without marked points,
  from which the operator space is made, is the skein algebra of the surface.
* `QuantumRep.operatorMap o A c d`: the linear map from the skein algebra of `S` over `ℂ` at `A`
  onto the operator space, sending the class of a framed link to its class.
* `Skein.SkeinModule.specialize o A`: the map from the skein module over `ℂ[t, t⁻¹]` to the skein
  module over `ℂ` at `A` which is the identity on framed links and evaluates the coefficients at
  `A`.
* `QuantumRep.laurentOperator o A c d`: their composite.
* `QuantumRep.existsUnique_semilinearMap_operatorSpace`: it is the only additive map which sends
  the class of a framed link to its class in the operator space and a product `p • x` to
  `p(A) • x`.
-/

open Set Function
open scoped Manifold ContDiff LaurentPolynomial

noncomputable section

namespace Skein.SkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- The value of the variable `t` at a non-zero complex number `A` is `A`. -/
theorem eval₂_laurentVariable (A : ℂˣ) :
    LaurentPolynomial.eval₂ (RingHom.id ℂ) A (laurentVariable : ℂ[T;T⁻¹]) = A := by
  change LaurentPolynomial.eval₂ (RingHom.id ℂ) A (LaurentPolynomial.T 1) = A
  rw [LaurentPolynomial.eval₂_T, zpow_one]

/-- The value of the inverse of the variable `t` at a non-zero complex number `A` is `A⁻¹`. -/
theorem eval₂_laurentVariable_inv (A : ℂˣ) :
    LaurentPolynomial.eval₂ (RingHom.id ℂ) A ((laurentVariable⁻¹ : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) =
      ((A⁻¹ : ℂˣ) : ℂ) := by
  change LaurentPolynomial.eval₂ (RingHom.id ℂ) A (LaurentPolynomial.T (-1)) = _
  rw [LaurentPolynomial.eval₂_T, zpow_neg, zpow_one]

/-- The skein relation over `ℂ` at `A`, with the coefficients written as the values at `A` of
the variable `t` and of its inverse. -/
theorem mk_skeinTriple_eval₂ (o : Manifold.Orientation I M) (A : ℂˣ) {Lp L0 Li : FramedLink I M}
    (h : IsSkeinTriple o Lp L0 Li) :
    mk o ℂ A Lp =
      LaurentPolynomial.eval₂ (RingHom.id ℂ) A (laurentVariable : ℂ[T;T⁻¹]) • mk o ℂ A L0 +
        LaurentPolynomial.eval₂ (RingHom.id ℂ) A ((laurentVariable⁻¹ : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) •
          mk o ℂ A Li := by
  rw [eval₂_laurentVariable, eval₂_laurentVariable_inv]
  exact mk_skeinTriple o ℂ A h

/-- The trivial component relation over `ℂ` at `A`, with the coefficient written as the value at
`A` of a Laurent polynomial. -/
theorem mk_trivialUnion_eval₂ (o : Manifold.Orientation I M) (A : ℂˣ) {L L' : FramedLink I M}
    (h : IsTrivialUnion o L L') :
    mk o ℂ A L' = -(LaurentPolynomial.eval₂ (RingHom.id ℂ) A
      ((laurentVariable : ℂ[T;T⁻¹]) * (laurentVariable : ℂ[T;T⁻¹]) +
        ((laurentVariable⁻¹ : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) *
          ((laurentVariable⁻¹ : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹])) • mk o ℂ A L) := by
  rw [map_add, map_mul, map_mul, eval₂_laurentVariable, eval₂_laurentVariable_inv]
  exact mk_trivialUnion o ℂ A h

/-- The specialisation of the skein module with Laurent polynomial coefficients at a non-zero
complex number `A`: the additive map to the skein module over `ℂ` at `A` which sends the class
of a framed link to the class of the same framed link, and a product `p • x` to `p(A) • x`. -/
def specialize (o : Manifold.Orientation I M) (A : ℂˣ) :
    SkeinModule o ℂ[T;T⁻¹] laurentVariable →ₛₗ[LaurentPolynomial.eval₂ (RingHom.id ℂ) A]
      SkeinModule o ℂ A :=
  letI : Module ℂ[T;T⁻¹] (SkeinModule o ℂ A) :=
    Module.compHom (SkeinModule o ℂ A) (LaurentPolynomial.eval₂ (RingHom.id ℂ) A)
  let F : SkeinModule o ℂ[T;T⁻¹] laurentVariable →ₗ[ℂ[T;T⁻¹]] SkeinModule o ℂ A :=
    lift o ℂ[T;T⁻¹] laurentVariable (fun L => mk o ℂ A L)
      (fun _ _ h => mk_eq_of_isotopic o ℂ A h) (fun _ _ _ h => mk_skeinTriple_eval₂ o A h)
      (fun _ _ h => mk_trivialUnion_eval₂ o A h)
  { toFun := F
    map_add' := F.map_add
    map_smul' := fun p x => F.map_smul p x }

/-- The specialisation sends the class of a framed link to the class of the same framed link. -/
theorem specialize_mk (o : Manifold.Orientation I M) (A : ℂˣ) (L : FramedLink I M) :
    specialize o A (mk o ℂ[T;T⁻¹] laurentVariable L) = mk o ℂ A L :=
  letI : Module ℂ[T;T⁻¹] (SkeinModule o ℂ A) :=
    Module.compHom (SkeinModule o ℂ A) (LaurentPolynomial.eval₂ (RingHom.id ℂ) A)
  lift_mk o ℂ[T;T⁻¹] laurentVariable (fun L => mk o ℂ A L)
    (fun _ _ h => mk_eq_of_isotopic o ℂ A h) (fun _ _ _ h => mk_skeinTriple_eval₂ o A h)
    (fun _ _ h => mk_trivialUnion_eval₂ o A h) L

/-- The specialisation is surjective. -/
theorem specialize_surjective (o : Manifold.Orientation I M) (A : ℂˣ) :
    Surjective (specialize o A) := by
  intro y
  induction y using induction_on with
  | hmk L => exact ⟨_, specialize_mk o A L⟩
  | hadd y z hy hz =>
    obtain ⟨y', rfl⟩ := hy
    obtain ⟨z', rfl⟩ := hz
    exact ⟨y' + z', map_add _ _ _⟩
  | hsmul r y hy =>
    obtain ⟨y', rfl⟩ := hy
    refine ⟨LaurentPolynomial.C r • y', ?_⟩
    rw [map_smulₛₗ, LaurentPolynomial.eval₂_C, RingHom.id_apply]

/-- Two additive maps out of the skein module with Laurent polynomial coefficients which send a
product `p • x` to `p(A) • x` and agree on the classes of framed links are equal. -/
theorem semilinearMap_ext {A : ℂˣ} {o : Manifold.Orientation I M} {N : Type*} [AddCommGroup N]
    [Module ℂ N]
    {F G : SkeinModule o ℂ[T;T⁻¹] laurentVariable →ₛₗ[LaurentPolynomial.eval₂ (RingHom.id ℂ) A] N}
    (h : ∀ L, F (mk o ℂ[T;T⁻¹] laurentVariable L) = G (mk o ℂ[T;T⁻¹] laurentVariable L)) :
    F = G := by
  refine LinearMap.ext fun x => ?_
  induction x using induction_on with
  | hmk L => exact h L
  | hadd y z hy hz => rw [map_add, map_add, hy, hz]
  | hsmul r y hy => rw [map_smulₛₗ, map_smulₛₗ, hy]

end Skein.SkeinModule

namespace Skein.SkeinAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]

/-- The specialisation of the skein algebra with Laurent polynomial coefficients at a non-zero
complex number is multiplicative for the stacking products. -/
theorem specialize_mul (o : Manifold.Orientation I F) (A : ℂˣ)
    (x y : SkeinAlgebra o ℂ[T;T⁻¹] laurentVariable) :
    SkeinModule.specialize (thickenedOrientation o) A (x * y) =
      SkeinModule.specialize (thickenedOrientation o) A x *
        SkeinModule.specialize (thickenedOrientation o) A y := by
  induction x using SkeinModule.induction_on with
  | hmk L₁ =>
    induction y using SkeinModule.induction_on with
    | hmk L₂ =>
      rw [mk_mul_mk, SkeinModule.specialize_mk, SkeinModule.specialize_mk,
        SkeinModule.specialize_mk, mk_mul_mk]
    | hadd y z hy hz => rw [mul_add, map_add, map_add, hy, hz, mul_add]
    | hsmul r y hy => rw [mul_smul_comm, map_smulₛₗ, map_smulₛₗ, hy, mul_smul_comm]
  | hadd x z hx hz => rw [add_mul, map_add, map_add, hx, hz, add_mul]
  | hsmul r x hx => rw [smul_mul_assoc, map_smulₛₗ, map_smulₛₗ, hx, smul_mul_assoc]

/-- The specialisation sends the unit of the skein algebra to the unit. -/
theorem specialize_one (o : Manifold.Orientation I F) (A : ℂˣ) :
    SkeinModule.specialize (thickenedOrientation o) A
      (1 : SkeinAlgebra o ℂ[T;T⁻¹] laurentVariable) = 1 := by
  rw [one_def, SkeinModule.specialize_mk, one_def]

end Skein.SkeinAlgebra

namespace QuantumRep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  (o : Manifold.Orientation I S) (A : ℂˣ)
  (c : ConnectedComponents (I.boundary S) → ℕ) (d : S → ℕ)

/-- The isomorphism from the skein algebra of the surface without marked points, from which the
operator space is made, onto the skein algebra of the surface, induced by the inclusion. -/
def closedSkeinAlgEquiv :
    Skein.SkeinAlgebra (o.restrictOpens (punctured (∅ : Set S))) ℂ A ≃ₐ[ℂ]
      Skein.SkeinAlgebra o ℂ A :=
  Skein.SkeinAlgebra.mapAlgEquiv (puncturedEmptyDiffeomorph I S)
    (o.restrictOpens_preserves (punctured (∅ : Set S)))

/-- The isomorphism onto the skein algebra of the surface sends the class of a framed link of
the thickened surface without marked points to the class of the framed link of the thickened
surface with the same points. -/
theorem closedSkeinAlgEquiv_mk
    {L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set S) × ℝ)}
    {L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} (h : shadow L' = (L : Set (S × ℝ))) :
    closedSkeinAlgEquiv o A (Skein.SkeinModule.mk
        (Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set S)))) ℂ A L') =
      Skein.SkeinModule.mk (Skein.thickenedOrientation o) ℂ A L :=
  Skein.SkeinModule.map_prodMap_id_mk_of_coe_eq (puncturedEmptyDiffeomorph I S).contMDiff
    (puncturedEmptyDiffeomorph I S).injective (o.restrictOpens_preserves (punctured (∅ : Set S)))
    h.symm

/-- Every framed link of the thickened surface is the shadow of a framed link of the thickened
surface without marked points. -/
theorem exists_shadow_eq_coe (o : Manifold.Orientation I S)
    (L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) :
    ∃ L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set S) × ℝ),
      shadow L' = (L : Set (S × ℝ)) := by
  refine ⟨L.map (Prod.map (puncturedEmptyDiffeomorph I S).symm id), ?_⟩
  have hco := Skein.FramedLink.coe_map_prodMap_id (puncturedEmptyDiffeomorph I S).symm.contMDiff
    (puncturedEmptyDiffeomorph I S).symm.injective
    (Manifold.Orientation.Preserves.diffeomorph_symm (f := puncturedEmptyDiffeomorph I S)
      (o.restrictOpens_preserves (punctured (∅ : Set S)))) L
  unfold shadow
  rw [hco, image_image]
  exact image_id' _

/-- The linear map from the skein algebra of the surface over `ℂ` at `A` onto the operator space
of the surface without marked points, sending the class of a framed link to its class. -/
def operatorMap : Skein.SkeinAlgebra o ℂ A →ₗ[ℂ] OperatorSpace o (∅ : Set S) A c d :=
  (relations (Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set S)))) A c d).mkQ ∘ₗ
    (closedSkeinAlgEquiv o A).symm.toLinearMap

/-- The map onto the operator space sends the class of a framed link of the thickened surface
to the class of the framed link of the thickened surface without marked points with the same
points. -/
theorem operatorMap_mk {L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set S) × ℝ)}
    {L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} (h : shadow L' = (L : Set (S × ℝ))) :
    operatorMap o A c d (Skein.SkeinModule.mk (Skein.thickenedOrientation o) ℂ A L) =
      OperatorSpace.mk o ∅ A c d L' := by
  rw [← closedSkeinAlgEquiv_mk o A h]
  change Submodule.Quotient.mk ((closedSkeinAlgEquiv o A).symm (closedSkeinAlgEquiv o A _)) = _
  rw [AlgEquiv.symm_apply_apply]
  rfl

/-- The map onto the operator space is surjective. -/
theorem operatorMap_surjective : Surjective (operatorMap o A c d) :=
  (Submodule.mkQ_surjective _).comp (closedSkeinAlgEquiv o A).symm.surjective

/-- The operator of a skein with Laurent polynomial coefficients at the parameter `A`: the
skein is specialised at `A` and sent to its class in the operator space of the surface without
marked points. -/
def laurentOperator :
    Skein.SkeinModule (Skein.thickenedOrientation o) ℂ[T;T⁻¹] Skein.laurentVariable
      →ₛₗ[LaurentPolynomial.eval₂ (RingHom.id ℂ) A] OperatorSpace o (∅ : Set S) A c d :=
  (operatorMap o A c d).comp (Skein.SkeinModule.specialize (Skein.thickenedOrientation o) A)

/-- The operator of the class of a framed link of the thickened surface is the class of the
framed link of the thickened surface without marked points with the same points. -/
theorem laurentOperator_mk {L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set S) × ℝ)}
    {L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} (h : shadow L' = (L : Set (S × ℝ))) :
    laurentOperator o A c d (Skein.SkeinModule.mk (Skein.thickenedOrientation o) ℂ[T;T⁻¹]
        Skein.laurentVariable L) = OperatorSpace.mk o ∅ A c d L' := by
  change operatorMap o A c d (Skein.SkeinModule.specialize _ A _) = _
  rw [Skein.SkeinModule.specialize_mk, operatorMap_mk o A c d h]

/-- An additive map which sends a product `p • x` to `p(A) • x` and the class of a framed link
to its class in the operator space is the map `QuantumRep.laurentOperator`. -/
theorem eq_laurentOperator
    {F : Skein.SkeinModule (Skein.thickenedOrientation o) ℂ[T;T⁻¹] Skein.laurentVariable
      →ₛₗ[LaurentPolynomial.eval₂ (RingHom.id ℂ) A] OperatorSpace o (∅ : Set S) A c d}
    (hF : ∀ (L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
      (L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set S) × ℝ)),
      shadow L' = (L : Set (S × ℝ)) →
        F (Skein.SkeinModule.mk (Skein.thickenedOrientation o) ℂ[T;T⁻¹]
          Skein.laurentVariable L) = OperatorSpace.mk o ∅ A c d L') :
    F = laurentOperator o A c d := by
  refine Skein.SkeinModule.semilinearMap_ext fun L => ?_
  obtain ⟨L', hL'⟩ := exists_shadow_eq_coe o L
  rw [hF L L' hL', laurentOperator_mk o A c d hL']

/-- The operator of the product of a skein by the variable `t` is `A` times the operator of the
skein. -/
theorem laurentOperator_T_smul
    (f : Skein.SkeinModule (Skein.thickenedOrientation o) ℂ[T;T⁻¹] Skein.laurentVariable) :
    laurentOperator o A c d ((LaurentPolynomial.T 1 : ℂ[T;T⁻¹]) • f) =
      (A : ℂ) • laurentOperator o A c d f := by
  rw [map_smulₛₗ, LaurentPolynomial.eval₂_T, zpow_one]

/-- Every element of the operator space of a surface without marked points is the operator of a
skein with Laurent polynomial coefficients. -/
theorem laurentOperator_surjective : Surjective (laurentOperator o A c d) :=
  (operatorMap_surjective o A c d).comp (Skein.SkeinModule.specialize_surjective _ A)

/-- **The operators of skeins with Laurent polynomial coefficients.**  There is exactly one
additive map from the skein module of the thickened surface over `ℂ[t, t⁻¹]` to the operator
space of the surface without marked points at the parameter `A` which sends a product `p • x`
to `p(A) • x` and the class of a framed link to the class of the framed link of the thickened
surface without marked points with the same points. -/
theorem existsUnique_semilinearMap_operatorSpace :
    ∃! F : Skein.SkeinModule (Skein.thickenedOrientation o) ℂ[T;T⁻¹] Skein.laurentVariable
        →ₛₗ[LaurentPolynomial.eval₂ (RingHom.id ℂ) A] OperatorSpace o (∅ : Set S) A c d,
      ∀ (L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
        (L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set S) × ℝ)),
        shadow L' = (L : Set (S × ℝ)) →
          F (Skein.SkeinModule.mk (Skein.thickenedOrientation o) ℂ[T;T⁻¹]
            Skein.laurentVariable L) = OperatorSpace.mk o ∅ A c d L' := by
  exact ⟨laurentOperator o A c d, fun L L' h => laurentOperator_mk o A c d h,
    fun G hG => eq_laurentOperator o A c d hG⟩

/-- **The operators of skeins multiply by stacking.**  On a surface without boundary there is a
bilinear product `μ` on the operator space without marked points for which the product of the
classes of two framed links is the class of the first stacked above the second; it is
associative, the class of the empty link is a unit, and the map from the skein algebra over `ℂ`
at `A` onto the operator space carries products to products. -/
theorem exists_mul_operatorMap [IsEmpty (I.boundary S)] :
    ∃ μ : OperatorSpace o (∅ : Set S) A c d →ₗ[ℂ] OperatorSpace o (∅ : Set S) A c d →ₗ[ℂ]
        OperatorSpace o (∅ : Set S) A c d,
      (∀ L₁ L₂ : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set S) × ℝ),
        μ (OperatorSpace.mk o ∅ A c d L₁) (OperatorSpace.mk o ∅ A c d L₂) =
          OperatorSpace.mk o ∅ A c d (L₁.stack L₂)) ∧
      (∀ x y z, μ (μ x y) z = μ x (μ y z)) ∧
      (∀ x, μ (OperatorSpace.mk o ∅ A c d ∅) x = x) ∧
      (∀ x, μ x (OperatorSpace.mk o ∅ A c d ∅) = x) ∧
      ∀ x y : Skein.SkeinAlgebra o ℂ A,
        operatorMap o A c d (x * y) = μ (operatorMap o A c d x) (operatorMap o A c d y) := by
  obtain ⟨μ, hμ, hassoc, hl, hr⟩ := OperatorSpace.exists_mul o A c d
  refine ⟨μ, hμ, hassoc, hl, hr, fun x y => ?_⟩
  let q : Skein.SkeinAlgebra (o.restrictOpens (punctured (∅ : Set S))) ℂ A →ₗ[ℂ]
      OperatorSpace o (∅ : Set S) A c d :=
    (relations (Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set S)))) A c d).mkQ
  have hq : ∀ L, q (Skein.SkeinModule.mk _ ℂ A L) = OperatorSpace.mk o ∅ A c d L := fun _ => rfl
  have key : ∀ x' y' : Skein.SkeinAlgebra (o.restrictOpens (punctured (∅ : Set S))) ℂ A,
      μ (q x') (q y') = q (x' * y') := by
    intro x' y'
    induction x' using Skein.SkeinModule.induction_on with
    | hmk L₁ =>
      induction y' using Skein.SkeinModule.induction_on with
      | hmk L₂ => rw [Skein.SkeinAlgebra.mk_mul_mk, hq, hq, hq, hμ L₁ L₂]
      | hadd y z hy hz => rw [mul_add, map_add, map_add, map_add, hy, hz]
      | hsmul r y hy => rw [mul_smul_comm, map_smul, map_smul, map_smul, hy]
    | hadd x z hx hz => rw [add_mul, map_add, map_add, map_add, LinearMap.add_apply, hx, hz]
    | hsmul r x hx =>
      rw [smul_mul_assoc, map_smul, map_smul, map_smul, LinearMap.smul_apply, hx]
  change q ((closedSkeinAlgEquiv o A).symm (x * y)) = _
  rw [map_mul, ← key]
  rfl

/-- On a surface without boundary the operators of skeins with Laurent polynomial coefficients
multiply by stacking: with the product `μ` of the operator space for which the product of the
classes of two framed links is the class of the first stacked above the second, the operator of
a product of two skeins is the product of their operators, and the operator of the unit is the
class of the empty link. -/
theorem exists_mul_laurentOperator [IsEmpty (I.boundary S)] :
    ∃ μ : OperatorSpace o (∅ : Set S) A c d →ₗ[ℂ] OperatorSpace o (∅ : Set S) A c d →ₗ[ℂ]
        OperatorSpace o (∅ : Set S) A c d,
      (∀ L₁ L₂ : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set S) × ℝ),
        μ (OperatorSpace.mk o ∅ A c d L₁) (OperatorSpace.mk o ∅ A c d L₂) =
          OperatorSpace.mk o ∅ A c d (L₁.stack L₂)) ∧
      (∀ x y z, μ (μ x y) z = μ x (μ y z)) ∧
      (∀ x, μ (OperatorSpace.mk o ∅ A c d ∅) x = x) ∧
      (∀ x, μ x (OperatorSpace.mk o ∅ A c d ∅) = x) ∧
      laurentOperator o A c d 1 = OperatorSpace.mk o ∅ A c d ∅ ∧
      ∀ x y : Skein.SkeinAlgebra o ℂ[T;T⁻¹] Skein.laurentVariable,
        laurentOperator o A c d (x * y) =
          μ (laurentOperator o A c d x) (laurentOperator o A c d y) := by
  obtain ⟨μ, hμ, hassoc, hl, hr, hmul⟩ := exists_mul_operatorMap o A c d
  refine ⟨μ, hμ, hassoc, hl, hr, ?_, fun x y => ?_⟩
  · rw [Skein.SkeinAlgebra.one_def]
    refine laurentOperator_mk o A c d ?_
    unfold shadow
    rw [Skein.FramedLink.coe_empty, Skein.FramedLink.coe_empty, image_empty]
  · change operatorMap o A c d (Skein.SkeinModule.specialize _ A (x * y)) = _
    rw [Skein.SkeinAlgebra.specialize_mul, hmul]
    rfl

/-- **The operators factor through the skein module at `A`.**  The operator of a skein with
Laurent polynomial coefficients depends only on its class in the skein module at `A`, the
quotient by the multiples of `t - A`: there is a linear map `ρ` from the skein module at `A` to
the operator space such that the operator of `f` is `ρ` of the class of `f`. -/
theorem exists_linearMap_skeinModuleAt :
    ∃ ρ : Skein.SkeinModuleAt (Skein.thickenedOrientation o) A →ₗ[ℂ]
        OperatorSpace o (∅ : Set S) A c d,
      ∀ f : Skein.SkeinModule (Skein.thickenedOrientation o) ℂ[T;T⁻¹] Skein.laurentVariable,
        laurentOperator o A c d f =
          ρ (Skein.SkeinModuleAt.mkQ (Skein.thickenedOrientation o) A f) := by
  let _ : Module ℂ[T;T⁻¹] (OperatorSpace o (∅ : Set S) A c d) :=
    Module.compHom (OperatorSpace o (∅ : Set S) A c d) (LaurentPolynomial.eval₂ (RingHom.id ℂ) A)
  have hsm : ∀ (p : ℂ[T;T⁻¹]) (n : OperatorSpace o (∅ : Set S) A c d),
      p • n = LaurentPolynomial.eval₂ (RingHom.id ℂ) A p • n := fun _ _ => rfl
  let F₀ : Skein.SkeinModule (Skein.thickenedOrientation o) ℂ[T;T⁻¹] Skein.laurentVariable
      →ₗ[ℂ[T;T⁻¹]] OperatorSpace o (∅ : Set S) A c d :=
    { toFun := laurentOperator o A c d
      map_add' := map_add _
      map_smul' := fun p x => map_smulₛₗ (laurentOperator o A c d) p x }
  have hF₀ : ∀ x, F₀ x = laurentOperator o A c d x := fun _ => rfl
  have hker : Skein.specializationSubmodule (Skein.thickenedOrientation o) A ≤
      LinearMap.ker F₀ := by
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.lsmul_apply, map_smul, hsm, map_sub,
      LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_C, zpow_one, RingHom.id_apply, sub_self,
      zero_smul]
  let f₀ : Skein.SkeinModuleAt (Skein.thickenedOrientation o) A →ₗ[ℂ[T;T⁻¹]]
      OperatorSpace o (∅ : Set S) A c d :=
    (Skein.specializationSubmodule (Skein.thickenedOrientation o) A).liftQ F₀ hker
  have hf₀ : ∀ y, f₀ (Skein.SkeinModuleAt.mkQ (Skein.thickenedOrientation o) A y) = F₀ y :=
    fun y => Submodule.liftQ_apply _ _ _
  refine ⟨{ toFun := f₀
            map_add' := f₀.map_add
            map_smul' := fun a x => ?_ }, fun f => ?_⟩
  · rw [← algebraMap_smul ℂ[T;T⁻¹] a x, map_smul, hsm, LaurentPolynomial.algebraMap_apply,
      LaurentPolynomial.eval₂_C]
    rfl
  · exact ((hf₀ f).trans (hF₀ f)).symm

end QuantumRep
