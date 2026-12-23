import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedTriangulated
import Canon.Lemmas.StatementNotions.WebsterWilliamson.StrataIsogenies
import Canon.StatementNotions.WebsterWilliamson.Charts.Site

/-!
# The restriction to a stratum as a functor

The restrictions of complexes to the strata of the stack of a closed braid are triangulated
functors. So the fibres of a shifted complex are the fibres of the complex in other degrees.

## Main results

* `WebsterWilliamson.exists_isTriangulated_stratumPart`
* `WebsterWilliamson.Charts.HasFibre.shift`
-/

open CategoryTheory Limits

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack DerivedCategory

section

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C] [HasZeroObject C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The composition of a list of triangulated functors is triangulated. -/
theorem exists_functor_foldr {ι : Type*} {Φ : ι → C ⥤ C}
    (hΦ : ∀ a, ∃ _ : (Φ a).CommShift ℤ, (Φ a).IsTriangulated) (l : List ι) {H : C → C}
    (hH : ∃ (G : C ⥤ C) (_ : G.CommShift ℤ), G.IsTriangulated ∧ ∀ K, G.obj K = H K) :
    ∃ (G : C ⥤ C) (_ : G.CommShift ℤ), G.IsTriangulated ∧
      ∀ K, G.obj K = l.foldr (fun a ↦ (Φ a).obj) (H K) := by
  induction l with
  | nil => exact hH
  | cons a l ih =>
    obtain ⟨G, _, _, hG⟩ := ih
    obtain ⟨_, _⟩ := hΦ a
    exact ⟨G ⋙ Φ a, inferInstance, inferInstance, fun K ↦ congrArg (Φ a).obj (hG K)⟩

end

namespace QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (R : Type) [CommRing R] (U : OpenPart S)

theorem exists_isTriangulated_closedPart (b : Bool) :
    ∃ _ : (closedPart F R U b).CommShift ℤ, (closedPart F R U b).IsTriangulated := by
  cases b
  · exact ⟨Functor.rightDerivedPlusCommShift _, Functor.isTriangulated_rightDerivedFunctorPlus _⟩
  · exact ⟨Functor.rightDerivedPlusCommShift _, Functor.isTriangulated_rightDerivedFunctorPlus _⟩

theorem exists_isTriangulated_extension (b : Bool) :
    ∃ _ : (extension F R U b).CommShift ℤ, (extension F R U b).IsTriangulated := by
  cases b
  · exact ⟨Functor.rightDerivedPlusCommShift _, Functor.isTriangulated_rightDerivedFunctorPlus _⟩
  · exact ⟨Functor.rightDerivedPlusCommShift _, Functor.isTriangulated_rightDerivedFunctorPlus _⟩

end QuotientStack

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] {O : Type} [CommRing O]

/-- The restriction to a stratum is a triangulated functor. -/
theorem exists_isTriangulated_stratumPart (J : Finset (Fin w.length)) (b : Bool) :
    ∃ (G : DerivedCategory.Plus (WeilSheaf (braidStack w k) F O) ⥤
      DerivedCategory.Plus (WeilSheaf (braidStack w k) F O)) (_ : G.CommShift ℤ),
      G.IsTriangulated ∧ ∀ K, G.obj K = stratumPart J b K :=
  exists_functor_foldr (fun _ ↦ exists_isTriangulated_extension F O _ false) _
    (exists_functor_foldr (fun _ ↦ exists_isTriangulated_closedPart F O _ b) _
      ⟨𝟭 _, inferInstance, inferInstance, fun _ ↦ rfl⟩)

variable {ℓ : ℕ} {J : Finset (Fin w.length)} {b : Bool}
  {K : DerivedCategory.Plus (WeilSheaf (braidStack w k) F O)} {j : ℤ} {V : ModuleCat.{0} O}
  {φ : Aut V}

/-- The fibres of a shifted complex. -/
theorem Charts.HasFibre.shift (h : HasFibre ℓ J b K j φ) {a i : ℤ} (hi : a + i = j) :
    HasFibre ℓ J b (K⟦a⟧) i φ := by
  obtain ⟨G, _, _, hG⟩ := exists_isTriangulated_stratumPart (k := k) (F := F) (O := O) J b
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨h₁, h₂, ?_⟩
  rw [← hG] at h₃ ⊢
  obtain ⟨g, hg⟩ := h₃
  let e : (Plus.homologyFunctor _ i).obj (G.obj (K⟦a⟧)) ≅
      (Plus.homologyFunctor _ j).obj (G.obj K) :=
    (Plus.homologyFunctor _ i).mapIso ((G.commShiftIso a).app K) ≪≫
      ((Plus.homologyFunctor _ 0).shiftIso a i j hi).app _
  exact ⟨e.hom ≫ g, isogenies_comp ⟨e.inv, 0, by simp, by simp⟩ hg⟩

theorem isLE_stratumPart_shift {a i : ℤ} (hi : a + i = j) (h : (stratumPart J b K).IsLE j) :
    (stratumPart J b (K⟦a⟧)).IsLE i := by
  obtain ⟨G, _, _, hG⟩ := exists_isTriangulated_stratumPart (k := k) (F := F) (O := O) J b
  rw [← hG] at h ⊢
  have := Plus.TStructure.t.isLE_shift (G.obj K) j a i hi
  exact Plus.TStructure.t.isLE_of_iso (X := (G.obj K)⟦a⟧) ((G.commShiftIso a).app K).symm i

theorem isGE_stratumPart_shift {a i : ℤ} (hi : a + i = j) (h : (stratumPart J b K).IsGE j) :
    (stratumPart J b (K⟦a⟧)).IsGE i := by
  obtain ⟨G, _, _, hG⟩ := exists_isTriangulated_stratumPart (k := k) (F := F) (O := O) J b
  rw [← hG] at h ⊢
  have := Plus.TStructure.t.isGE_shift (G.obj K) j a i hi
  exact Plus.TStructure.t.isGE_of_iso (X := (G.obj K)⟦a⟧) ((G.commShiftIso a).app K).symm i

variable [IsDomain O] [CharZero O] {U : Set ℤ}

theorem Charts.HasStratumWeights.shift (h : HasStratumWeights ℓ J b K j U) {a i : ℤ}
    (hi : a + i = j) : HasStratumWeights ℓ J b (K⟦a⟧) i U := by
  obtain ⟨V, φ, hφ, hU⟩ := h
  exact ⟨V, φ, hφ.shift hi, hU⟩

end WebsterWilliamson
