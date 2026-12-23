import Canon.Lemmas.MainEquivalence.Commutators.Proofs.JoinActions

/-!
# Maps recovered from a coevaluation commute with the same sheaves

Let `A` be a sheaf with a dual sheaf `D`.  A map `r` of colours from that of `A`, after `D` and the
coevaluation, gives a map from the colour of the unit.  If this commutes with a sheaf, then so does
`r`, since `r` is recovered by the evaluation.

## Main results

* `SatakeTheory.MainEquivalence.IsCommutator.of_coevaluation`
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement InfinityCat InfinityCat.Operators
  LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor FactorisationOperad
open LanglandsTheory.RanTuples (Labels wholeObj)
open SatakeTheory.CoarseFunctor.SheafReading (sheafRelabel)

noncomputable section

namespace SatakeTheory.MainEquivalence

private theorem map_conj_eq {C D : Type*} [Category* C] [Category* D] (S : C ⥤ D)
    {a a' b b' c c' : C} (i : a ≅ b) (i' : a' ≅ b') (j : b ≅ c) {z : b' ⟶ c'}
    {f : S.obj b ⟶ S.obj b'} {r : S.obj c ⟶ S.obj c'} (e : S.map j.hom ≫ r = f ≫ S.map z) :
    S.map (j.inv ≫ i.inv) ≫ (S.map i.hom ≫ f ≫ S.map i'.inv) ≫ S.map (i'.hom ≫ z) = r := by
  simp [← e]

variable {r s n : ℕ} {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ FactorisationOperad.{u + 1}} {𝒞 : ℕ → Type*}
  [∀ n, Category* (𝒞 n)] {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}} {R : SheafReading hm X W P O}
  {𝒳 : Type*} [Category* 𝒳] {Q : 𝒳 ⥤ FactorisationOperad.{u + 1}} {Φ : 𝒴 ⥤ 𝒳}
  {hΦ : KeepsOperations P Q Φ} [∀ n, Preadditive (Q.Fiber (wholeObj.{u} n))]
  [∀ n, Preadditive (ColoursQCoh hm (spreadPrestack X W (Labels.{u} n)))]
  [∀ n, (colourImage R hΦ n).Additive]

omit [∀ n, (colourImage R hΦ n).Additive] in
/-- Maps that commute with a sheaf, between maps of sheaves. -/
theorem IsCommutator.map_comp_map_zero (hP : HasTuples P)
    {A₁ A A' A₁' : ColoursQCoh hm (spreadPrestack X W (Labels.{u} r))}
    {M : ColoursQCoh hm (spreadPrestack X W (Labels.{u} s))}
    {φ : Fin (r + 1) → Fin (n + 1)} {ψ : Fin (s + 1) → Fin (n + 1)}
    {h : AreJointlySurjective φ ψ}
    {κ : (colourImage R hΦ r).obj A ⟶ (colourImage R hΦ r).obj A'}
    (hκ : IsCommutator hΦ M h κ 0) (a : A₁ ⟶ A) (a' : A' ⟶ A₁') :
    IsCommutator hΦ M h ((colourImage R hΦ r).map a ≫ κ ≫ (colourImage R hΦ r).map a') 0 := by
  have := (hκ.comp_map hP a').map_comp hP a
  rwa [zero_comp, comp_zero] at this

variable {A B D M : ColoursQCoh hm (spreadPrestack X W (Labels.{u} 0))} [ExactPairing D A]
  {h : AreJointlySurjective (fun _ : Fin 1 => (0 : Fin 2)) fun _ : Fin 1 => 1}
  {h₀ : AreJointlySurjective (id : Fin 1 → Fin 1) id}

/-- **A map commutes with the sheaves** with which its coevaluation commutes. -/
theorem IsCommutator.of_coevaluation (hP : HasTuples P) (hQ : HasTuples Q)
    (hU : ∀ {A B : ColoursQCoh hm (spreadPrestack X W (Labels.{u} 0))}
      {r q : (colourImage R hΦ 0).obj A ⟶ (colourImage R hΦ 0).obj B},
      (joinAction hΦ h₀ hP hQ).act (𝟙_ _) r = (joinAction hΦ h₀ hP hQ).act (𝟙_ _) q → r = q)
    {r : (colourImage R hΦ 0).obj A ⟶ (colourImage R hΦ 0).obj B}
    (hr : IsCommutator hΦ M h ((colourImage R hΦ 0).map (η_ D A) ≫
      (joinAction hΦ h₀ hP hQ).act D r) 0) : IsCommutator hΦ M h r 0 := by
  have e := (joinAction hΦ h₀ hP hQ).comp_eq_act_coevaluation hU D r
  obtain ⟨F⟩ := SheafPair.nonempty R hP (𝟙_ _) A
  obtain ⟨F'⟩ := SheafPair.nonempty R hP (D ⊗ B) A
  have hA := hr.zero_of_isMap hP hQ (h₁ := h₀) (k₁ := h) h (χ₂ := id) (χ₃ := id)
    (ω₂ := fun _ => 0) (fun i => .inr ⟨i, rfl⟩) (fun i => .inr ⟨i, rfl⟩) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (isActed_act hP hQ A _ F F')
  exact map_conj_eq (colourImage R hΦ 0) (relabelIdTensor A _) (relabelIdTensor A _) (ρ_ A) e ▸
    hA.map_comp_map_zero hP _ _

end SatakeTheory.MainEquivalence
