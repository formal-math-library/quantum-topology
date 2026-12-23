import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Curve.Union
import Canon.MainEquivalence.ParabolicComodules

/-!
# Unions in a kernel class

Let an object of a Grothendieck abelian category be the union of a sequence of subobjects, such that
each inclusion of one in the next factors through an object of a class that is closed like the
kernel of an exact functor.  Then the union lies in the class.

## Main results

* `MainEquivalence.IsKernelClass.prop_of_union`: the statement.
-/

universe u v w

open CategoryTheory Limits SatakeTheory.CoarseFunctor Triangulated.CompactThick

namespace MainEquivalence

variable {C : Type w} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{u} C]

/-- A union of subobjects lies in a kernel class if the inclusion of each in the next factors
through the class. -/
theorem IsKernelClass.prop_of_union {Z : ObjectProperty C} (hZ : IsKernelClass.{u} Z) {F X : ℕ → C}
    {Q : C} (c : ∀ n, F n ⟶ Q) [∀ n, Mono (c n)]
    (hc : Epi (Sigma.desc fun n : ULift.{u} ℕ => c n.down)) (i : ∀ n, F n ⟶ X n)
    (r : ∀ n, X n ⟶ F (n + 1)) (hr : ∀ n, i n ≫ r n ≫ c (n + 1) = c n) (hX : ∀ n, Z (X n)) :
    Z Q := by
  let t (n : ℕ) : X n ⟶ X (n + 1) := r n ≫ i (n + 1)
  let T (n : ULift.{u} ℕ) : C := X n.down
  let d : ∐ T ⟶ ∐ T := telescopeMap X t
  have hd (n : ℕ) : Sigma.ι T ⟨n⟩ ≫ d = Sigma.ι T ⟨n⟩ - t n ≫ Sigma.ι T ⟨n + 1⟩ := Sigma.ι_desc _ _
  have : Mono d := by
    refine Preadditive.mono_of_cancel_zero _ fun z hz => eq_zero_of_comp_sigmaProj fun n => ?_
    rw [← telescopeMap_telescopeTo X t]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hz).trans zero_comp)
  have hS : (ShortComplex.mk d (cokernel.π d) (cokernel.condition d)).ShortExact :=
    { exact := ShortComplex.exact_cokernel d }
  have hT : Z (∐ T) := hZ.sigma _ fun n => hX n.down
  have hπ (n : ℕ) : t n ≫ Sigma.ι T ⟨n + 1⟩ ≫ cokernel.π d = Sigma.ι T ⟨n⟩ ≫ cokernel.π d := by
    have h := Sigma.ι T ⟨n⟩ ≫= cokernel.condition d
    rw [reassoc_of% hd, Preadditive.sub_comp, comp_zero, sub_eq_zero, Category.assoc] at h
    exact h.symm
  obtain ⟨f, hf⟩ := exists_desc_union F (fun n => i n ≫ r n) c (fun n => by simp [hr]) hc
    (fun n => i n ≫ Sigma.ι T ⟨n⟩ ≫ cokernel.π d) fun n => by simp [← hπ n, t]
  let q : ∐ T ⟶ Q := Sigma.desc fun n => r n.down ≫ c (n.down + 1)
  have hq (n : ℕ) : Sigma.ι T ⟨n⟩ ≫ q = r n ≫ c (n + 1) := Sigma.ι_desc _ _
  have hdq : d ≫ q = 0 := Sigma.hom_ext _ _ fun ⟨n⟩ => by
    rw [reassoc_of% hd, Preadditive.sub_comp, Category.assoc, hq, hq, comp_zero, sub_eq_zero]
    simp [t, hr]
  refine hZ.of_retract { i := f, r := cokernel.desc d q hdq, retract := ?_ }
    (hZ.of_shortExact₃ hS hT hT)
  refine (cancel_epi (Sigma.desc fun n : ULift.{u} ℕ => c n.down)).1
    (Sigma.hom_ext _ _ fun ⟨n⟩ => ?_)
  rw [Sigma.ι_desc_assoc, Sigma.ι_desc_assoc, reassoc_of% hf, cokernel.π_desc, hq, hr,
    Category.comp_id]

end MainEquivalence
