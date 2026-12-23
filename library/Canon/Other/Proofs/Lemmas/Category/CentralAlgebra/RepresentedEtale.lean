import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.Represented
import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.Separable
import Canon.Other.Proofs.Lemmas.Category.Rigidity.MonoidalFunctorPairing

/-!
# Representing algebras are connected and étale

The algebra representing the functionals of a monoidal functor into a fusion category is connected,
and its pairing is nondegenerate when the source has duals. Its twist is trivial when the twists of
its summands fix their functionals, and it is then separable in positive dimensions.
-/

open CategoryTheory MonoidalCategory Limits ExactPairing
open Functor.LaxMonoidal (ε μ)
open Functor.OplaxMonoidal (η δ)

namespace Canon.HomRepresentation

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {E : Type u₁} [Category.{v₁} E] [MonoidalCategory E]
  {Q : Type u₂} [Category.{v₂} Q] [Abelian Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]
  {T : Type u₃} [Category.{v₃} T] [Abelian T] [Linear ℂ T] [MonoidalCategory T]
  [MonoidalPreadditive T] [MonoidalLinear ℂ T] [RigidCategory T] [IsFusionCategory ℂ T]
  {J : E ⥤ Q} [J.Monoidal] {H : E ⥤ T} [H.Monoidal] {L : Q} (R : HomRepresentation ℂ J H L)

omit [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] in
/-- The unit of the algebra is non-zero. -/
theorem one_ne_zero : R.one ≠ 0 := by
  intro h
  rw [one, Preadditive.IsIso.comp_left_eq_zero, LinearEquiv.map_eq_zero_iff] at h
  have := simple_unit ℂ (C := T)
  refine id_nonzero (𝟙_ T) ?_
  rw [← Functor.Monoidal.ε_η H, h, comp_zero]

omit [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] in
include R in
/-- The algebra is connected. -/
theorem finrank_hom_unit : Module.finrank ℂ (𝟙_ Q ⟶ L) = 1 := by
  let e : (𝟙_ Q ⟶ L) ≃ₗ[ℂ] (H.obj (𝟙_ E) ⟶ 𝟙_ T) :=
    (Linear.homCongr ℂ (Functor.Monoidal.εIso J) (Iso.refl L)).trans (R.ι (𝟙_ E)).symm
  rw [e.finrank_eq, HomFinrank.finrank_hom_congr (Functor.Monoidal.εIso H).symm (Iso.refl _),
    IsFusionCategory.finrank_end_unit]

/-- The algebra has a functional splitting its unit, and the pairing of any such functional is
nondegenerate. -/
theorem exists_nondegenerate [IsSemisimpleCategory Q] [Simple (𝟙_ Q)]
    (dual : ∀ x : E, ∃ y, Nonempty (ExactPairing x y)) :
    letI := R.monObj
    ∃ t : L ⟶ 𝟙_ Q, R.one ≫ t = 𝟙 _ ∧ ∀ (P : Q) (x : P ⟶ L), x ▷ L ≫ R.mul ≫ t = 0 → x = 0 := by
  let := R.monObj
  have hone := R.one_ne_zero
  have := mono_of_nonzero_from_simple hone
  obtain ⟨t, ht⟩ := exists_retraction_of_simple R.one
  refine ⟨t, ht, fun P x hx => ?_⟩
  have := simple_unit ℂ (C := T)
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := T)
  by_contra hne
  obtain ⟨n, f, p, i, hf, -, hsum⟩ := (IsSemisimpleCategory.isSemisimpleObject P).exists_total
  obtain ⟨a, ha⟩ : ∃ a, i a ≫ x ≠ 0 := by
    by_contra! h
    refine hne ?_
    rw [← Category.id_comp x, ← hsum, Preadditive.sum_comp]
    simp [h]
  obtain ⟨c, hc⟩ : ∃ c, (i a ≫ x) ≫ R.proj c ≠ 0 := by
    by_contra! h
    refine ha ?_
    rw [← Category.comp_id (i a ≫ x), ← R.total, Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun c _ => by rw [← Category.assoc, h, zero_comp]
  have := hf a
  have := mono_of_nonzero_from_simple hc
  obtain ⟨q₀, hq₀⟩ := exists_retraction_of_simple ((i a ≫ x) ≫ R.proj c)
  let x' := q₀ ≫ i a ≫ x
  let u := (R.ι (R.index c)).symm x'
  have hu : R.ι (R.index c) u = x' := LinearEquiv.apply_symm_apply _ _
  have hu0 : u ≠ 0 := fun h => by
    rw [LinearEquiv.map_eq_zero_iff] at h
    refine ha ?_
    rw [← Category.id_comp (i a ≫ x), ← hq₀, Category.assoc _ q₀]
    exact (congrArg (((i a ≫ x) ≫ R.proj c) ≫ ·) h).trans comp_zero
  obtain ⟨y, ⟨hy⟩⟩ := dual (R.index c)
  let := mapExactPairing H (R.index c) y
  let m : 𝟙_ T ⟶ H.obj y := η_ (H.obj (R.index c)) (H.obj y) ≫ u ▷ _ ≫ (λ_ _).hom
  have hm : m ≠ 0 := fun h => by
    refine hu0 ?_
    have h0 : tensorRightHomEquiv (𝟙_ T) (H.obj (R.index c)) (H.obj y) (𝟙_ T) ((λ_ _).hom ≫ u) =
        m ≫ (λ_ _).inv := by
      simp only [tensorRightHomEquiv, Equiv.coe_fn_mk, m]
      monoidal
    rw [h, zero_comp] at h0
    have h1 := congrArg
      (tensorRightHomEquiv (𝟙_ T) (H.obj (R.index c)) (H.obj y) (𝟙_ T)).symm h0
    rw [Equiv.symm_apply_apply] at h1
    rw [← cancel_epi (λ_ (H.obj (R.index c))).hom, h1]
    simp [tensorRightHomEquiv]
  have := mono_of_nonzero_from_simple hm
  obtain ⟨q, hq⟩ := exists_retraction_of_simple m
  let z : 𝟙_ Q ⟶ L :=
    ε J ≫ J.map (η_ (R.index c) y) ≫ δ J _ _ ≫ (R.ι _ u ⊗ₘ R.ι y q) ≫ R.mul
  have hz : z = 0 := by
    obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_nonzero' R.one hone).1 R.finrank_hom_unit z
    have hzt : z ≫ t = 0 := by
      simp only [z, hu, x', tensorHom_def', comp_whiskerRight, Category.assoc, hx, comp_zero]
    rw [← hr, Linear.smul_comp, ht] at hzt
    rw [← hr, (smul_eq_zero.1 hzt).resolve_right (id_nonzero _), zero_smul]
  simp only [z, R.ι_tensor_mul, Functor.Monoidal.δ_μ_assoc, R.natural,
    Preadditive.IsIso.comp_left_eq_zero, LinearEquiv.map_eq_zero_iff] at hz
  refine id_nonzero (𝟙_ T) ?_
  calc 𝟙 (𝟙_ T) = m ≫ q := hq.symm
    _ = η_ (H.obj (R.index c)) (H.obj y) ≫ (u ⊗ₘ q) ≫ (λ_ _).hom := by
        simp [m, tensorHom_def]
    _ = ε H ≫ H.map (η_ (R.index c) y) ≫ pair u q := by
        show (ε H ≫ H.map (η_ (R.index c) y) ≫ δ H _ _) ≫ _ = _
        simp [pair]
    _ = 0 := by rw [hz, comp_zero]

omit [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [MonoidalPreadditive T] [MonoidalLinear ℂ T]
  [RigidCategory T] [IsFusionCategory ℂ T] [MonoidalCategory E] [J.Monoidal] [H.Monoidal] in
include R in
/-- The twist of the algebra is trivial when the twists of its summands fix their functionals. -/
theorem twist_eq_id [RightRigidCategory Q] [BraidedCategory Q] [RibbonCategory Q]
    (h : ∀ i, (RibbonCategory.twist (J.obj (R.index i))).hom ≫ R.ι _ (R.functional i) =
      R.ι _ (R.functional i)) :
    (RibbonCategory.twist L).hom = 𝟙 L := by
  rw [← Category.comp_id (RibbonCategory.twist L).hom, ← R.total, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← RibbonCategory.twist_naturality_assoc, h]

/-- The algebra of a central functor is étale: connected, commutative, separable and self-dual. -/
theorem isSeparableAlgebraObject [RigidCategory Q] [BraidedCategory Q] [RibbonCategory Q]
    [IsFusionCategory ℂ Q] (hpos : HasPositiveDimensions Q)
    (dual : ∀ x : E, ∃ y, Nonempty (ExactPairing x y))
    (hc : letI := R.monObj; IsCommMonObj L)
    (hθ : ∀ i, (RibbonCategory.twist (J.obj (R.index i))).hom ≫ R.ι _ (R.functional i) =
      R.ι _ (R.functional i)) :
    letI := R.monObj
    IsSeparableAlgebraObject L ∧ ∃ (t : L ⟶ 𝟙_ Q) (p : ExactPairing L L),
      R.one ≫ t = 𝟙 _ ∧ p.evaluation' = R.mul ≫ t := by
  let := R.monObj
  have := simple_unit ℂ (C := Q)
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := Q)
  obtain ⟨t, ht, he⟩ := R.exists_nondegenerate dual
  obtain ⟨hs, p, hp⟩ := isSeparableAlgebraObject_of_nondegenerate hpos R.finrank_hom_unit
    R.one_ne_zero t ht he (R.twist_eq_id hθ)
  exact ⟨hs, t, p, ht, hp⟩

end Canon.HomRepresentation
