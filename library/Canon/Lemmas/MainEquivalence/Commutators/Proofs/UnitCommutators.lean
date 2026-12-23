import Canon.Lemmas.MainEquivalence.Commutators.Proofs.SameLabels

/-!
# Commutators with the unit

The unit is its own square, so a map with a commutator with the unit for one label commutes with it,
by the Leibniz rule.  The units for more labels are exterior products of this one.

## Main definitions and results

* `SatakeTheory.MainEquivalence.HasAdditiveJoins`: joins are additive in each colour.
* `SatakeTheory.MainEquivalence.IsCommutator.zero_of_unit`: **maps commute with the unit.**
* `SatakeTheory.MainEquivalence.isCommutator_unit`: the units for more labels.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement InfinityCat InfinityCat.Operators
  LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor FactorisationOperad
open CategoryTheory.Functor (BaseChange)
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal
open LanglandsTheory.RanTuples (Labels wholeObj)
open SatakeTheory.CoarseFunctor.SheafReading (sheafRelabel)
open FactorisationColour (whole)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {r s t n : ℕ} {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ FactorisationOperad.{u + 1}} {𝒞 : ℕ → Type*}
  [∀ n, Category* (𝒞 n)] {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}} {R : SheafReading hm X W P O}
  {𝒳 : Type*} [Category* 𝒳] {Q : 𝒳 ⥤ FactorisationOperad.{u + 1}} {Φ : 𝒴 ⥤ 𝒳}
  {hΦ : KeepsOperations P Q Φ}
  {A A' : ColoursQCoh hm (spreadPrestack X W (Labels.{u} r))}
  {V : ColoursQCoh hm (spreadPrestack X W (Labels.{u} s))}
  {φ : Fin (r + 1) → Fin (n + 1)} {ψ : Fin (s + 1) → Fin (n + 1)}
  {h : AreJointlySurjective φ ψ} [∀ n, Preadditive (Q.Fiber (wholeObj.{u} n))]

/-- A commutator is known up to the functor `Φ`. -/
theorem IsCommutator.map_eq (hP : HasTuples P) (hQ : HasTuples Q)
    {κ : (colourImage R hΦ r).obj A ⟶ (colourImage R hΦ r).obj A'} {d d'}
    (hd : IsCommutator hΦ V h κ d) (hd' : IsCommutator hΦ V h κ d') :
    (colourImage R hΦ n).map d = (colourImage R hΦ n).map d' := by
  obtain ⟨E, E', f, g, hf, hg, e⟩ := hd
  obtain ⟨f', g', hf', hg', e'⟩ := hd'.exists_isMap hP E E'
  rw [e, e', (MemberJoin.existsUnique_isMap hQ _ _ _).unique hf hf',
    (MemberJoin.existsUnique_isMap hQ _ _ _).unique hg hg']

/-- Another map with the same image is a commutator too. -/
theorem IsCommutator.congr_map
    {κ : (colourImage R hΦ r).obj A ⟶ (colourImage R hΦ r).obj A'} {d d'}
    (hd : IsCommutator hΦ V h κ d)
    (e : (colourImage R hΦ n).map d' = (colourImage R hΦ n).map d) :
    IsCommutator hΦ V h κ d' := by
  obtain ⟨E, E', f, g, hf, hg, e'⟩ := hd
  exact ⟨E, E', f, g, hf, hg, e.trans e'⟩

/-- Maps that commute with a sheaf do so at equal labels. -/
theorem IsCommutator.congr_labels [Preadditive (ColoursQCoh hm (spreadPrestack X W (Labels.{u} n)))]
    {κ : (colourImage R hΦ r).obj A ⟶ (colourImage R hΦ r).obj A'} {ψ' : Fin (s + 1) → Fin (n + 1)}
    {h' : AreJointlySurjective φ ψ'} (hV : IsCommutator hΦ V h κ 0) (e : ψ = ψ') :
    IsCommutator hΦ V h' κ 0 := by
  subst e
  exact hV

variable [∀ n, HasFiniteCoproducts (Q.Fiber (wholeObj.{u} n))]
  [∀ n, Preadditive (ColoursQCoh hm (spreadPrestack X W (Labels.{u} n)))]
  [∀ n, (colourImage R hΦ n).Additive]

/-- **Maps commute with the unit** if they have a commutator with it. -/
theorem IsCommutator.zero_of_unit (hP : HasTuples P) (hQ : HasTuples Q)
    {k₁ : AreJointlySurjective id ψ} {k₂ : AreJointlySurjective ψ id}
    (s₁ : MemberJoin.KeepsMemberSums Q (joinPair.{u + 1} k₁ (Equiv.refl _)) (0 : Fin 2))
    (s₂ : MemberJoin.KeepsMemberSums Q (joinPair.{u + 1} k₂ (Equiv.refl _)) (1 : Fin 2))
    {κ : (colourImage R hΦ r).obj (𝟙_ _) ⟶ (colourImage R hΦ r).obj A}
    {x : (sheafRelabel ψ).obj (𝟙_ _) ⟶ (sheafRelabel ψ).obj (𝟙_ _) ⊗ (sheafRelabel φ).obj A}
    (hx : IsCommutator hΦ (𝟙_ _) h κ (atUnit φ x)) : IsCommutator hΦ (𝟙_ _) h κ 0 := by
  have h₀ := (hx.leibniz hP hQ s₁ s₂ hx).of_iso hP (λ_ _) (d' := atUnit φ (x + x)) ?_
  · refine hx.congr_map ?_
    have e := h₀.map_eq hP hQ hx
    have h₁ : atUnit φ (x + x) = atUnit φ x + atUnit φ x := by simp [atUnit]
    rw [h₁, Functor.map_add, add_eq_left] at e
    rw [e, Functor.map_zero]
  · rw [← whisker_exchange_assoc, rightUnitor_naturality_assoc]
    refine Eq.trans ?_ ((Category.assoc _ _ _).symm)
    refine congrArg (_ ≫ ·) (Eq.trans ?_ ((Category.assoc _ _ _).symm))
    refine congrArg (_ ≫ ·) ((leibniz_comp_unit (sheafRelabel ψ) x).symm.trans ?_)
    simp only [Category.assoc]

variable (Q) in
/-- Joins of two colours are additive in each of them. -/
def HasAdditiveJoins : Prop :=
  ∀ ⦃r s n : ℕ⦄ ⦃φ : Fin (r + 1) → Fin (n + 1)⦄ ⦃ψ : Fin (s + 1) → Fin (n + 1)⦄
    (h : AreJointlySurjective φ ψ) (b : Fin 2),
      MemberJoin.KeepsMemberSums Q (joinPair.{u + 1} h (Equiv.refl _)) b

section Zero

variable {l₁ l₂ l₃ : ℕ} {φ₁ : Fin (r + 1) → Fin (l₁ + 1)} {ψ₁ : Fin (s + 1) → Fin (l₁ + 1)}
  {h₁ : AreJointlySurjective φ₁ ψ₁} {φ₂ : Fin (r + 1) → Fin (l₂ + 1)}
  {ψ₂ : Fin (t + 1) → Fin (l₂ + 1)} {h₂ : AreJointlySurjective φ₂ ψ₂}
  {φ₃ : Fin (s + 1) → Fin (l₃ + 1)} {ψ₃ : Fin (t + 1) → Fin (l₃ + 1)}
  {χ₃ : Fin (l₃ + 1) → Fin (n + 1)} {ω₁ : Fin (r + 1) → Fin (n + 1)}
  {U : ColoursQCoh hm (spreadPrestack X W (Labels.{u} t))}
  [∀ n, MonoidalPreadditive (ColoursQCoh hm (spreadPrestack X W (Labels.{u} n)))]
  [∀ {m n : ℕ} (χ : Fin (m + 1) → Fin (n + 1)),
    (sheafRelabel (hm := hm) (X := X) (W := W) χ).Additive]

/-- Maps that commute with two sheaves commute with their exterior product. -/
theorem IsCommutator.tensor_zero (hP : HasTuples P) (hQ : HasTuples Q) (hs : HasAdditiveJoins Q)
    {κ : (colourImage R hΦ r).obj A ⟶ (colourImage R hΦ r).obj A'}
    (hV : IsCommutator hΦ V h₁ κ 0) (hU : IsCommutator hΦ U h₂ κ 0)
    (h₃ : AreJointlySurjective φ₃ ψ₃) (k₃ : AreJointlySurjective ω₁ χ₃)
    (χ₁ : Fin (l₁ + 1) → Fin (n + 1)) (χ₂ : Fin (l₂ + 1) → Fin (n + 1))
    (e₁ : ∀ i, χ₁ (φ₁ i) = ω₁ i) (e₁' : ∀ i, χ₁ (ψ₁ i) = χ₃ (φ₃ i))
    (e₂ : ∀ i, χ₂ (φ₂ i) = ω₁ i) (e₂' : ∀ i, χ₂ (ψ₂ i) = χ₃ (ψ₃ i)) :
    IsCommutator hΦ ((sheafRelabel ψ₃).obj U ⊗ (sheafRelabel φ₃).obj V) k₃ κ 0 := by
  have k₁ : AreJointlySurjective χ₁ fun i => χ₃ (ψ₃ i) := fun j => by
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := k₃ j
    · exact .inl ⟨φ₁ i, e₁ i⟩
    · obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := h₃ i
      · exact .inl ⟨ψ₁ i, e₁' i⟩
      · exact .inr ⟨i, rfl⟩
  have k₂ : AreJointlySurjective (fun i => χ₃ (φ₃ i)) χ₂ := fun j => by
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := k₃ j
    · exact .inr ⟨φ₂ i, e₂ i⟩
    · obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := h₃ i
      · exact .inl ⟨i, rfl⟩
      · exact .inr ⟨ψ₂ i, e₂' i⟩
  refine IsCommutator.tensor h₃ k₁ k₂ k₃ e₁ e₁' e₂ e₂' (fun _ => rfl) (fun _ => rfl) hP hQ
    (hs k₁ 0) (hs k₂ 1) hV hU ?_
  simp

/-- A new label, and the others. -/
theorem areJointlySurjective_succ (m : ℕ) :
    AreJointlySurjective (fun _ : Fin 1 => (0 : Fin (m + 2))) Fin.succ :=
  Fin.cases (.inl ⟨0, rfl⟩) fun i => .inr ⟨i, rfl⟩

/-- **Maps that commute with the unit** for one label commute with that for any labels. -/
theorem isCommutator_unit (hP : HasTuples P) (hQ : HasTuples Q) (hs : HasAdditiveJoins Q)
    {B B' : ColoursQCoh hm (spreadPrestack X W (Labels.{u} 0))}
    {κ : (colourImage R hΦ 0).obj B ⟶ (colourImage R hΦ 0).obj B'}
    (h : IsCommutator hΦ (𝟙_ _) (areJointlySurjective_succ 0) κ 0) (m : ℕ) :
    IsCommutator hΦ (𝟙_ _) (areJointlySurjective_succ m) κ 0 := by
  induction m with
  | zero => exact h
  | succ m ih =>
    have h₀ := ih.tensor_zero hP hQ hs h (φ₃ := Fin.castSucc) (ψ₃ := fun _ => Fin.last (m + 1))
      (fun j => Fin.lastCases (.inr ⟨0, rfl⟩) (fun i => .inl ⟨i, rfl⟩) j)
      (areJointlySurjective_succ (m + 1)) Fin.castSucc (Fin.cases 0 fun _ => Fin.last (m + 2))
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    refine h₀.of_iso hP (tensorIso (Functor.Monoidal.εIso _).symm (Functor.Monoidal.εIso _).symm ≪≫
      λ_ _) ?_
    simp

end Zero

end SatakeTheory.MainEquivalence
