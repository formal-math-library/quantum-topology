import Canon.Lemmas.Supplements.LevinWen.SplitConfigurations
import Canon.Lemmas.FurtherNotions.LevinWen.Constraints

/-!
# The Levin–Wen model with split links as a part of that of the halved graph

The configurations of split links on a graph are configurations of whole links on the graph with a
new vertex in the middle of every link. The Hamiltonian of the latter model preserves the span of
these configurations and restricts there to the Hamiltonian of the former.

## Main results

* `Supplements.LevinWen.latticeHamiltonian_extend`: the restriction.
* `Supplements.LevinWen.exists_linearIsometry_halved`: the isometry onto this span.
-/

universe v u

namespace Supplements.LevinWen

open CategoryTheory MonoidalCategory TensorCat CombinatorialMapB StringNet FurtherNotions.LevinWen
open scoped Classical Matrix

/-- A matrix that leads from the indices `f x` only to such indices acts on the vectors supported
there as its submatrix does. -/
theorem mulVec_extend_zero {X Y : Type*} [Fintype X] {_ : Fintype Y} {f : X → Y}
    (hf : Function.Injective f) {A : Matrix Y Y ℂ} (hA : ∀ x y, A y (f x) ≠ 0 → y ∈ Set.range f)
    (ψ : X → ℂ) : A *ᵥ Function.extend f ψ 0 = Function.extend f (A.submatrix f f *ᵥ ψ) 0 := by
  have h0 (φ : X → ℂ) {y : Y} (hy : y ∉ Set.range f) : Function.extend f φ 0 y = 0 :=
    Function.extend_apply' _ _ _ hy
  funext y
  by_cases hy : y ∈ Set.range f
  · obtain ⟨x, rfl⟩ := hy
    rw [hf.extend_apply]
    exact (Fintype.sum_of_injective f hf _ _ (fun y hy => mul_eq_zero_of_right _ (h0 ψ hy))
      fun x' => congrArg (_ * ·) (hf.extend_apply ψ 0 x').symm).symm
  · rw [h0 _ hy]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz : z ∈ Set.range f
    · obtain ⟨x, rfl⟩ := hz
      exact mul_eq_zero_of_left (by_contra fun h => hy (hA x y h)) _
    · exact mul_eq_zero_of_right _ (h0 ψ hz)

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsFusion ℂ C] [DaggerCategory C] [IsUnitarySphericalFusion C]
  {D V E F : Type} [Fintype D] [Fintype V] [Fintype E] [Fintype F]
  {Γ : CombinatorialMapB D V E F} {o : Orientation Γ.dual}
  {first : {a : V → D // ∀ v, Γ.vert (a v) = v}}
  (B : {B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W) //
    ∀ W, IsOrthonormalFamily (B W)})

/-- The Hamiltonian of the halved graph restricts to the states of split links. -/
theorem latticeHamiltonian_extend
    (ψ : EuclideanSpace ℂ (∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s)) :
    latticeHamiltonian (halved Γ) (halvedOrientation o) (halvedFirst o first) B false
        (WithLp.toLp 2 (Function.extend halvedConfig ψ 0)) =
      WithLp.toLp 2 (Function.extend halvedConfig (latticeHamiltonian Γ o first B true ψ) 0) := by
  refine congrArg (WithLp.toLp 2)
    (mulVec_extend_zero halvedConfig_injective (fun c x h => ?_) ψ.ofLp)
  by_contra hx
  have hne : x ≠ halvedConfig c := fun h => hx ⟨c, h.symm⟩
  have hp (p : F) : plaquetteEntry B p (halvedConfig c) x = 0 :=
    by_contra fun h => hx (mem_range_halvedConfig_of_ne_zero B h)
  exact h (by simp [hamiltonianMatrix, Matrix.sum_apply, hne, hp, -Finset.sum_sub_distrib])

/-- **The model with split links is a part of that of the halved graph.** -/
theorem exists_linearIsometry_halved :
    ∃ I : EuclideanSpace ℂ (∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s) →ₗᵢ[ℂ]
        EuclideanSpace ℂ (∀ s : D ⊕ (V ⊕ E), SplitEdgeSite C (halved Γ) (halvedOrientation o)
          (halvedFirst o first) false s),
      (∀ c, I (EuclideanSpace.single c 1) = EuclideanSpace.single (halvedConfig c) 1) ∧
        ∀ ψ, latticeHamiltonian (halved Γ) (halvedOrientation o) (halvedFirst o first) B false
          (I ψ) = I (latticeHamiltonian Γ o first B true ψ) := by
  let L := (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap ∘ₗ
    Function.ExtendByZero.linearMap ℂ (halvedConfig (C := C) (o := o) (first := first)) ∘ₗ
      (WithLp.linearEquiv 2 ℂ _).toLinearMap
  have hL (ψ) : (L ψ).ofLp = Function.extend halvedConfig ψ.ofLp 0 := rfl
  refine ⟨⟨L, fun ψ => ?_⟩, fun c => PiLp.ext fun x => ?_, fun ψ => PiLp.ext fun x => ?_⟩
  · rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, hL]
    refine congrArg Real.sqrt (Fintype.sum_of_injective _ halvedConfig_injective _ _
      (fun x hx => ?_) fun c => ?_).symm
    · rw [Function.extend_apply' _ _ _ hx]
      simp
    · rw [halvedConfig_injective.extend_apply]
  · change L (EuclideanSpace.single c 1) x = EuclideanSpace.single (halvedConfig c) (1 : ℂ) x
    rw [hL, PiLp.ofLp_single, PiLp.single_apply]
    by_cases hx : x ∈ Set.range halvedConfig
    · obtain ⟨c', rfl⟩ := hx
      rw [halvedConfig_injective.extend_apply, Pi.single_apply]
      exact if_congr halvedConfig_injective.eq_iff.symm rfl rfl
    · rw [Function.extend_apply' _ _ _ hx, if_neg fun h => hx ⟨c, h.symm⟩]
      rfl
  · exact congrFun (congrArg WithLp.ofLp (latticeHamiltonian_extend B ψ)) x

end Supplements.LevinWen
