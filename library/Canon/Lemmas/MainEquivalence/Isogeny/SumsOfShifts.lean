import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick

/-!
# Maps to sums of shifts of an object

## Main result

* `MainEquivalence.nonempty_linearEquiv_of_isColimit`
-/

universe w

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated.CompactThick

namespace MainEquivalence

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ] [HasCoproducts.{w} C]
  {k : Type*} [Field k] [Linear k C]

/-- **Maps to a sum of shifts** of `N`, from a compact object with one map to `N` up to scalars and
none to its shifts, count the shifts. -/
theorem nonempty_linearEquiv_of_isColimit {O N W : C} (hO : factorsFiniteSums.{w} C O)
    {u : O ⟶ N} (hu : u ≠ 0) (hu' : ∀ v : O ⟶ N, ∃ c : k, v = c • u)
    (h : ∀ n : ℤ, n ≠ 0 → ∀ v : O ⟶ N⟦n⟧, v = 0) {J : Type w} {ν : J → ℤ} {i : ∀ j, N⟦ν j⟧ ⟶ W}
    (hi : IsColimit (Cofan.mk W i)) (p : ℤ) :
    Nonempty ((O ⟶ W⟦p⟧) ≃ₗ[k] ({j // ν j = -p} →₀ k)) := by
  let Y (j : J) : C := N⟦ν j⟧⟦p⟧
  let e : ∐ Y ≅ W⟦p⟧ := (coproductIsCoproduct Y).coconePointUniqueUpToIso
    (isColimitCofanMkObjOfIsColimit (shiftFunctor C p) _ i hi)
  let t (j : {j // ν j = -p}) : N ≅ Y j.1 :=
    ((shiftFunctorCompIsoId C (ν j.1) p (by rw [j.2, neg_add_cancel])).app N).symm
  let b (j : {j // ν j = -p}) : O ⟶ ∐ Y := u ≫ (t j).hom ≫ Sigma.ι Y j.1
  let Φ := Finsupp.linearCombination k b
  have hΦ (c : {j // ν j = -p} →₀ k) (j : {j // ν j = -p}) :
      Φ c ≫ sigmaProj Y j.1 ≫ (t j).inv = c j • u := by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, Preadditive.add_comp, hx, hy, Finsupp.add_apply, add_smul]
    | single l x =>
      rw [Finsupp.linearCombination_single, Linear.smul_comp]
      obtain rfl | hl := eq_or_ne l j
      · simp [b]
      · have h₀ := ι_sigmaProj_of_ne_assoc Y (fun h => hl (Subtype.ext h)) (t j).inv
        simp [b, h₀, hl]
  suffices hΦ' : Function.Bijective Φ from
    ⟨(Linear.homCongr k (Iso.refl O) e).symm ≪≫ₗ (LinearEquiv.ofBijective Φ hΦ').symm⟩
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => Finsupp.ext fun j => ?_, fun x => ?_⟩
  · have := hΦ c j
    rw [hc, zero_comp] at this
    exact (smul_eq_zero.1 this.symm).resolve_right hu
  · obtain ⟨s, hs⟩ := hO Y x
    rw [← LinearMap.mem_range, ← hs, sigmaRestrict, Preadditive.comp_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hj : ν j = -p
    · obtain ⟨c, hc⟩ := hu' (x ≫ sigmaProj Y j ≫ (t ⟨j, hj⟩).inv)
      refine ⟨.single ⟨j, hj⟩ c, ?_⟩
      rw [Finsupp.linearCombination_single, ← Linear.smul_comp, ← hc]
      simp
    · let a := (shiftFunctorAdd C (ν j) p).app N
      have h₀ : x ≫ sigmaProj Y j = 0 := (cancel_mono a.inv).1 ((Category.assoc _ _ _).trans
        ((h (ν j + p) (by lia) _).trans zero_comp.symm))
      rw [← Category.assoc, h₀, zero_comp]
      exact zero_mem _

end MainEquivalence
