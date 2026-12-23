/-
The products of the two skein algebras of a surface.
-/
import Canon.Lemmas.Skein.MarkedEmpty
import Canon.Lemmas.Skein.MarkedRetraction
import Canon.Skein.MarkedStackingProduct

/-!
# The products of the two skein algebras of a surface

In the skein algebra of an oriented surface the first factor of a product lies on top, in the skein
algebra of a marked surface the second one.  Up to this order the two products are the same: the
first algebra lies in the second one, and without marked points both are equal.

* `SharedLemmasB.exists_injective_stackingProduct`: the inclusion, for any marked points.
* `SharedLemmasB.exists_linearEquiv_stackingProduct`: the isomorphism, without marked points.
-/

open scoped Manifold ContDiff

namespace SharedLemmasB

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] (o : Manifold.Orientation I F) (B : Set F)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- The stacking product is the multiplication of the skein algebra of the marked surface. -/
theorem stackingProduct_eq_mul (x y : MarkedSkeinModule o B R A) :
    MarkedSkeinModule.stackingProduct o B R A x y = x * y := by
  let μ := LinearMap.mk₂ R (fun x y : MarkedSkeinModule o B R A => x * y)
    (fun x x' y => add_mul x x' y) (fun r x y => smul_mul_assoc r x y)
    (fun x y y' => mul_add x y y') fun r x y => mul_smul_comm r x y
  have h := MarkedSkeinModule.existsUnique_bilinear_stacked o B R A
  exact congrArg (fun ν => ν x y) (h.unique h.exists.choose_spec (y₂ := μ) fun L₁ L₂ L hL =>
    (MarkedSkeinModule.mk_mul_mk o R A L₁ L₂).trans (congrArg _
      (Subtype.ext ((MarkedSkeinModule.stack_coe_eq_union B L₁ L₂).trans hL.symm))))

variable [T2Space F]

/-- **The skein algebra of a surface lies in that of the marked surface**, with the order of the
factors exchanged. -/
theorem exists_injective_stackingProduct :
    ∃ f : SkeinModule (thickenedOrientation o) R A →ₗ[R] MarkedSkeinModule o B R A,
      Function.Injective f ∧
      (∀ (K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (L : MarkedLink I B), (K : Set (F × ℝ)) = L.1 →
        f (SkeinModule.mk (thickenedOrientation o) R A K) = MarkedSkeinModule.mk o R A L) ∧
      ∀ x y, f (SkeinAlgebra.mul o R A x y) =
        MarkedSkeinModule.stackingProduct o B R A (f y) (f x) := by
  obtain ⟨f, hf⟩ := MarkedSkeinModule.exists_algHom_skeinAlgebra o R A B
  have h : ∀ (K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (L : MarkedLink I B),
      (K : Set (F × ℝ)) = L.1 → ((MulOpposite.opLinearEquiv R).symm.toLinearMap ∘ₗ f.toLinearMap)
        (SkeinModule.mk (thickenedOrientation o) R A K) = MarkedSkeinModule.mk o R A L :=
    fun K L hK => congrArg MulOpposite.unop (hf K L hK)
  refine ⟨_, (MarkedSkeinModule.injective_of_forall_mk o R A h).1, h, fun x y => ?_⟩
  rw [stackingProduct_eq_mul]
  exact congrArg MulOpposite.unop (map_mul f x y)

/-- **Without marked points the two skein algebras are the same**, with the order of the factors
exchanged. -/
theorem exists_linearEquiv_stackingProduct :
    ∃ e : SkeinModule (thickenedOrientation o) R A ≃ₗ[R] MarkedSkeinModule o (∅ : Set F) R A,
      (∀ (K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (L : MarkedLink I (∅ : Set F)),
        (K : Set (F × ℝ)) = L.1 →
          e (SkeinModule.mk (thickenedOrientation o) R A K) = MarkedSkeinModule.mk o R A L) ∧
      ∀ x y, e (SkeinAlgebra.mul o R A x y) =
        MarkedSkeinModule.stackingProduct o ∅ R A (e y) (e x) := by
  obtain ⟨f, hf, h, hmul⟩ := exists_injective_stackingProduct o (∅ : Set F) R A
  refine ⟨.ofBijective f ⟨hf, LinearMap.range_eq_top.1 (top_le_iff.1 ?_)⟩, h, hmul⟩
  rw [← MarkedSkeinModule.span_range_mk o R A, Submodule.span_le]
  rintro _ ⟨L, rfl⟩
  exact ⟨_, h L.toFramedLink L rfl⟩

end SharedLemmasB
