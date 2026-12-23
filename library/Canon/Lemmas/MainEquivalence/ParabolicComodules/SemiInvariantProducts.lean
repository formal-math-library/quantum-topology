import Canon.Lemmas.MainEquivalence.ParabolicComodules.SemiInvariants
import Canon.Lemmas.SatakeTheory.Existence.Haar.InjectiveComodules

/-!
# Products of semi-invariant vectors

Let `P` be the attractor of a dominant one-parameter group of a reductive group.  If `P` multiplies
vectors of `V` and `U` by characters, and a vector of an irreducible representation `W` by their
product, then `V ⊗ U` has a map to `W` that is not zero.

## Main results

* `MainEquivalence.exists_product_of_semiInvariant`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory HopfAlgebra SatakeTheory SatakeTheory.Parabolic
open scoped TensorProduct

namespace MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- A subgroup multiplies products of vectors by products of characters. -/
theorem lTensor_coact_tmul {A : Type u} [CommRing A] [Algebra k A] {q : H →ₐ[k] A}
    {V U : FDComod.{u, u} k H} {v : V} {a : A} (hv : q.toLinearMap.lTensor V (V.coact v) = v ⊗ₜ a)
    {u : U} {b : A} (hu : q.toLinearMap.lTensor U (U.coact u) = u ⊗ₜ b) :
    q.toLinearMap.lTensor (V ⊗[k] U) ((V ⊗ U).coact (v ⊗ₜ[k] u)) = (v ⊗ₜ u) ⊗ₜ (a * b) := by
  have h (x : V ⊗[k] H) (y : U ⊗[k] H) : q.toLinearMap.lTensor (V ⊗[k] U)
      (FDComod.mulTensor k V U H (x ⊗ₜ y)) =
        FDComod.mulTensor k V U A (q.toLinearMap.lTensor V x ⊗ₜ q.toLinearMap.lTensor U y) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' => simp only [map_add, TensorProduct.add_tmul, hx, hx']
    | tmul v a =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y y' hy hy' => simp only [map_add, TensorProduct.tmul_add, hy, hy']
      | tmul u b => simp [FDComod.mulTensor_tmul]
  refine (h (V.coact v) (U.coact u)).trans ?_
  rw [hv, hu, FDComod.mulTensor_tmul]

variable [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {T : BorelTorus k H Λ}
  {l : Λ →+ ℤ} {g g' : GroupLike k (ParabolicFunctions T.torus l)}

/-- **Products of semi-invariant vectors.** -/
theorem exists_product_of_semiInvariant (hH : IsReductive k H) (hl : T.IsDominant l)
    {V U W : FDComod.{u, u} k H} [Simple W] {v : V} (hv₀ : v ≠ 0)
    (hv : (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction T.torus) l)).toLinearMap.lTensor V
      (V.coact v) = v ⊗ₜ[k] (g : ParabolicFunctions T.torus l)) {u : U} (hu₀ : u ≠ 0)
    (hu : (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction T.torus) l)).toLinearMap.lTensor U
      (U.coact u) = u ⊗ₜ[k] (g' : ParabolicFunctions T.torus l)) {w : W} (hw₀ : w ≠ 0)
    (hw : (Ideal.Quotient.mkₐ k (attractorIdeal (innerAction T.torus) l)).toLinearMap.lTensor W
      (W.coact w) = w ⊗ₜ[k] ((g * g' : GroupLike k _) : ParabolicFunctions T.torus l)) :
    ∃ p : V ⊗ U ⟶ W, p ≠ 0 := by
  obtain ⟨i, hi⟩ := exists_hom_apply_eq_of_semiInvariant hH hl hw₀ hw (U := V ⊗ U)
    (lTensor_coact_tmul hv hu)
  have hi₀ : i ≠ 0 := by
    rintro rfl
    obtain ⟨ξ, hξ⟩ := Module.Projective.exists_dual_ne_zero k hv₀
    obtain ⟨ζ, hζ⟩ := Module.Projective.exists_dual_ne_zero k hu₀
    exact mul_ne_zero hξ hζ
      ((congrArg (LinearMap.mul' k k ∘ₗ TensorProduct.map ξ ζ) hi.symm).trans (map_zero _))
  have := mono_of_nonzero_from_simple hi₀
  let j : W.toComod ⟶ FDComod.toComod (V ⊗ U) := Comod.ofHom i.1 i.2
  have : Mono j := (Comod.forget k H).mono_of_mono_map
    ((ModuleCat.mono_iff_injective _).2 (FDComod.injective_of_mono i))
  have := injective_comod hH W.toComod
  let p := Injective.factorThru (𝟙 _) j
  refine ⟨FDComod.ofHom p.1 p.2, fun h => hw₀ ?_⟩
  have h₁ : Comod.Hom.toLinearMap p (Comod.Hom.toLinearMap j w) = w :=
    LinearMap.congr_fun (congrArg Comod.Hom.toLinearMap (Injective.comp_factorThru (𝟙 _) j)) w
  rw [← h₁]
  exact LinearMap.congr_fun (congrArg FDComod.Hom.toLinearMap h) _

end MainEquivalence

end
