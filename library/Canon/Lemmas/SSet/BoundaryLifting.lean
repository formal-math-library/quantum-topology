import Canon.Lemmas.SSet.EdgeExtension.Basic

/-!
# Lifting against an inclusion by lifting against boundaries

A map lifts against the inclusion of a simplicial subset as soon as it lifts against the
boundary inclusions in the dimensions of the nondegenerate simplices outside the subset.

## Main results

* `SSet.exists_lift_of_nonDegenerate`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace SSet

variable {X E S : SSet.{u}}

open relativeCellComplexOfMono in
/-- A lifting problem along the inclusion of a subcomplex has a solution when every problem on
the boundary of a nondegenerate simplex outside it has one. -/
theorem exists_lift_of_nonDegenerate (p : E ⟶ S) (A : X.Subcomplex) (f : (A : SSet.{u}) ⟶ E)
    (v : X ⟶ S) (hfv : f ≫ p = A.ι ≫ v)
    (hfill : ∀ (n : ℕ) (b : X _⦋n⦌), b ∈ X.nonDegenerate n → b ∉ A.obj (op ⦋n⦌) →
      ∀ a : (∂Δ[n] : SSet.{u}) ⟶ E, a ≫ p = ∂Δ[n].ι ≫ yonedaEquiv.symm b ≫ v →
        ∃ τ : Δ[n] ⟶ E, ∂Δ[n].ι ≫ τ = a ∧ τ ≫ p = yonedaEquiv.symm b ≫ v) :
    ∃ F : X ⟶ E, A.ι ≫ F = f ∧ F ≫ p = v := by
  classical
  have hA : skeletonOfMono A.ι 0 = A := by rw [skeletonOfMono_zero]; simp
  have hle : A ≤ skeletonOfMono A.ι 0 := hA.ge
  let g : (skeletonOfMono A.ι 0 : SSet.{u}) ⟶ E := Subcomplex.homOfLE hA.le ≫ f
  have hg : g ≫ p = (skeletonOfMono A.ι 0).ι ≫ v := by rw [Category.assoc, hfv]; rfl
  have key : ∀ c : Cell A.ι 0, ∃ τ : Δ[0] ⟶ E,
      ∂Δ[0].ι ≫ τ = c.ιSigmaBoundary ≫ t A.ι 0 ≫ g ∧ τ ≫ p = c.map ≫ v := fun c => by
    refine hfill 0 c.simplex c.nonDegenerate (fun h => c.notMem ⟨⟨c.simplex, h⟩, rfl⟩) _ ?_
    rw [Category.assoc, Category.assoc, hg, Cell.ι_t_ι_eq_ι_l_b_ι_assoc]
    exact congrArg (fun φ => ∂Δ[0].ι ≫ φ ≫ v) c.ι_b_ι
  choose τ hτ₁ hτ₂ using key
  have hw : t A.ι 0 ≫ g = l A.ι 0 ≫ Limits.Sigma.desc τ :=
    Limits.Sigma.hom_ext _ _ fun c ↦ by rw [Cell.ι_l_assoc, Limits.Sigma.ι_desc, hτ₁ c]
  let g₁ := (isPushout A.ι 0).desc g (Limits.Sigma.desc τ) hw
  have hg₁ : g₁ ≫ p = (skeletonOfMono A.ι 1).ι ≫ v := by
    refine (isPushout A.ι 0).hom_ext ?_ ?_
    · rw [(isPushout A.ι 0).inl_desc_assoc, hg]
      rfl
    · rw [(isPushout A.ι 0).inr_desc_assoc]
      refine Limits.Sigma.hom_ext _ _ fun c ↦ ?_
      rw [Limits.Sigma.ι_desc_assoc, hτ₂ c]
      exact (congrArg (· ≫ v) c.ι_b_ι).symm.trans (by simp only [Category.assoc])
  have hA₁ : A ≤ skeletonOfMono A.ι 1 := hle.trans ((skeletonOfMono A.ι).monotone (Nat.zero_le 1))
  obtain ⟨F, hF₁, hF⟩ := EdgeExtension.exists_lift_of_boundaries p
    (fun w => (skeletonOfMono_obj_eq_top A.ι Nat.zero_lt_one).symm ▸ Set.mem_univ w) g₁ v hg₁
    fun n b hb hbA a ha _ => hfill (n + 1) b hb (fun h => hbA (hA₁ _ h)) a ha
  refine ⟨F, ?_, hF⟩
  have h := congrArg (Subcomplex.homOfLE hle ≫ r A.ι 0 ≫ ·) hF₁
  rw [(isPushout A.ι 0).inl_desc] at h
  exact h

end SSet
