import Canon.Lemmas.MainEquivalence.Reducible.Codimension

/-!
# Maps to objects that finitely many localisations see

Let `T i` be finitely many localisations of a triangulated category that commute enough, and let an
object `Q` have no maps to the objects that all `T i` kill.  If all `T i Q` lie in large degrees,
then `Q` has no maps to objects in small degrees: `Q` loses one degree for each `i` but the first.

## Main results

* `CategoryTheory.Triangulated.eq_zero_of_localizations`
-/

universe v u

open CategoryTheory Limits Pretriangulated

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C) {ι : Type*}
  {T : ι → C ⥤ C} [∀ i, (T i).CommShift ℤ] [∀ i, (T i).IsTriangulated] (τ : ∀ i, 𝟭 C ⟶ T i)

/-- **Maps to objects that finitely many localisations see.** -/
theorem eq_zero_of_localizations (hτ : ∀ i K, IsIso ((T i).map ((τ i).app K)))
    (hT : ∀ i j K, IsZero ((T j).obj K) → IsZero ((T j).obj ((T i).obj K))) {Q : C} {a : ℤ}
    (hQ : ∀ i, t.ge a ((T i).obj Q))
    (hQ' : ∀ K, (∀ i, IsZero ((T i).obj K)) → ∀ φ : Q ⟶ K, φ = 0) (s : Finset ι)
    {S : ObjectProperty C} {m : ℤ} (hS : ∀ i K, S K → S ((T i).obj K))
    (hm : ∀ K, S K → ∀ X, t.ge (m + 1) X → ∀ φ : X ⟶ K, φ = 0) (hs : m + s.card ≤ a) {K : C}
    (hK : S K) (hK' : ∀ i ∉ s, IsZero ((T i).obj K)) (φ : Q ⟶ K) : φ = 0 := by
  classical
  induction s using Finset.induction_on generalizing S m K with
  | empty => exact hQ' K (fun i => hK' i (Finset.notMem_empty i)) φ
  | insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi] at hs
    obtain ⟨K', f, g, hT'⟩ := distinguished_cocone_triangle₁ ((τ i).app K)
    have h₀ : φ ≫ (τ i).app K = 0 := by
      have h : (T i).map φ = 0 := hm _ (hS i K hK) _ (t.ge_antitone (by push_cast at hs; omega) _
        (hQ i)) _
      have h' := (τ i).naturality φ
      rw [h, comp_zero] at h'
      exact h'
    obtain ⟨ψ, rfl⟩ := Triangle.coyoneda_exact₂ _ hT' φ h₀
    let S' : ObjectProperty C := fun Y => ∃ X ∈ distTriang C, X.obj₁ = Y ∧ S X.obj₂ ∧ S X.obj₃
    have hψ : ψ = 0 := by
      refine ih (S := S') (m := m + 1) ?_ ?_ (by push_cast at hs; omega)
        ⟨_, hT', rfl, hK, hS i K hK⟩ (fun j hj => ?_) ψ
      · rintro j _ ⟨X, hX, rfl, h₂, h₃⟩
        exact ⟨_, (T j).map_distinguished X hX, rfl, hS j _ h₂, hS j _ h₃⟩
      · rintro _ ⟨X, hX, rfl, h₂, h₃⟩ Z hZ
        exact eq_zero_of_distinguished hX (hm _ h₂ Z (t.ge_antitone (by omega) _ hZ))
          (hm _ h₃ _ (t.ge_shift (m + 1 + 1) 1 (m + 1) (by omega) Z hZ))
      · have h := (T j).map_distinguished _ hT'
        obtain rfl | hji := eq_or_ne j i
        · exact Triangle.isZero₁_of_isIso₂ _ h (hτ j K)
        · have hj' := hK' j (by simp [hj, hji])
          exact Triangle.isZero₁_of_isZero₂₃ _ h hj' (hT i j K hj')
    exact (congrArg (· ≫ f) hψ).trans zero_comp

end CategoryTheory.Triangulated
