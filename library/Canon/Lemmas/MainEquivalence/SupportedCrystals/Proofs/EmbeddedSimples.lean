import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.EmbeddedPerverse
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.CoverTriangles

/-!
# Simple perverse crystals along embeddings

Let a morphism of prestacks in groupoids be an embedding on reduced points along which points over
domains lift generically or not at all.  Perverse crystals on the source extend by zero to perverse
crystals.  So a perverse crystal that is not zero, with a map to the pullback of a simple perverse
crystal whose fibre has no homology in the degrees of perverse crystals, is this pullback.

## Main results

* `MainEquivalence.exists_isPerverse_of_pointsOff`: extension of perverse crystals.
* `MainEquivalence.isIso_of_isSimplePerverse_of_distTriang`: maps to pullbacks of simple perverse
  crystals.
-/

universe u

open CategoryTheory Limits Pretriangulated Simplicial Opposite SSet DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsStatement LanglandsTheory
open SatakeTheory hiding hoPullback
open DerivedGeometry.ClassicalPrestack (deRhamMap dmodPullback restrictPointsι)
open LanglandsTheory.Kashiwara (zeroCrystals)
open SatakeTheory.MainEquivalence (exists_isTriangulated_pullbackCrystals isZero_restrictCrystals_iff
  pullbackCrystals)
open SatakeTheory.OneLabel (mem_zeroCrystals_iff)

namespace MainEquivalence

/-- Maps into the second object of a triangle are known by their composites if there are no maps
into the first one. -/
theorem injective_comp_mor₂ {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ]
    [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {T : Triangle C}
    (hT : T ∈ distTriang C) {W : C} (hW : Subsingleton (W ⟶ T.obj₁)) :
    Function.Injective fun g : W ⟶ T.obj₂ => g ≫ T.mor₂ := fun g g' h => by
  obtain ⟨c, hc⟩ := Triangle.coyoneda_exact₂ _ hT (g - g') (by simpa [sub_eq_zero] using h)
  rw [← sub_eq_zero, hc, Subsingleton.elim c 0, zero_comp]

variable {k : Type u} [Field k] [CharZero k] {E P : ClassicalPrestack k}
  {Φ : E.toBasedCategory ⥤ᵇ P.toBasedCategory}

/-- **The first crystal of a triangle** vanishes over a class of points if the others do. -/
theorem mem_zeroCrystals_of_distTriang {O : ObjectProperty P.obj}
    (hO : ∀ {a b : P.obj}, (a ⟶ b) → O a → O b)
    {T : Triangle (StableHomotopy (isStableCategory_qcoh P.deRham))} (hT : T ∈ distTriang _)
    (h₂ : T.obj₂.as.as ∈ zeroCrystals P {a | O a}) (h₃ : T.obj₃.as.as ∈ zeroCrystals P {a | O a}) :
    T.obj₁.as.as ∈ zeroCrystals P {a | O a} := by
  obtain ⟨_, _⟩ := exists_isTriangulated_pullbackCrystals (restrictPointsι P O hO)
  have h {M : StableHomotopy (isStableCategory_qcoh P.deRham)} :
      IsZero ((pullbackCrystals (restrictPointsι P O hO)).obj M) ↔
        M.as.as ∈ zeroCrystals P {a | O a} :=
    (isZero_restrictCrystals_iff hO).trans mem_zeroCrystals_iff.symm
  exact h.1 (Triangle.isZero₁_of_isZero₂₃ _
    ((pullbackCrystals (restrictPointsι P O hO)).map_distinguished _ hT) (h.2 h₂) (h.2 h₃))

variable (hff : ∀ a b : E.obj, IsReduced (E.p.obj b) →
    Function.Bijective (Φ.map : (a ⟶ b) → (Φ.obj a ⟶ Φ.obj b)))
  (hΦ : IsUniversallyLeftAdjointable (deRhamMap Φ)) (hP : IsSeenAtFields P)
  (hg : LiftsGenerically Φ)

include hff hΦ hP hg

/-- **Perverse crystals extend by zero** along an embedding. -/
theorem exists_isPerverse_of_pointsOff [IsAlgClosed k] {K : HoCrystals E}
    (hK : IsPerverse E K.as.as) :
    ∃ N : HoCrystals P, N.as.as ∈ zeroCrystals P (pointsOff Φ) ∧ IsPerverse P N.as.as ∧
      Nonempty ((hoPullback Φ).obj N ≅ K) := by
  obtain ⟨N, hN, ⟨e⟩⟩ := exists_hoPullback_iso_of_pointsOff hff hΦ K
  obtain ⟨hb, h'⟩ := isPerverse_iff.1 (isPerverse_of_retract (Retract.ofIso e) hK)
  exact ⟨N, hN, isPerverse_iff.2 ⟨hasChartBound_of_pullback hg hN hb, fun K hK =>
    @Equiv.subsingleton _ _ (Equiv.ofBijective _ (bijective_hoPullback_map_of_pointsOff hff hΦ hP
      (N := hoObj K) hN)) (h' _ (hK.pullback Φ fun _ _ hb ⟨i⟩ =>
        nonempty_iso_of_iso_obj hff hb i))⟩, ⟨e⟩⟩

/-- **Maps to the pullback of a simple perverse crystal** along an embedding are invertible if their
sources are perverse and not zero, and their fibres have the next bound. -/
theorem isIso_of_isSimplePerverse_of_distTriang [IsAlgClosed k]
    {M : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌} (hM : M ∈ zeroCrystals P (pointsOff Φ))
    (h : IsSimplePerverse P M) {T : Triangle (StableHomotopy (isStableCategory_qcoh E.deRham))}
    (hT : T ∈ distTriang _) (h₁ : HasChartBound E (-1) T.obj₁.as.as)
    (h₂ : IsPerverse E T.obj₂.as.as) (h₂' : ¬ IsZero T.obj₂)
    (h₃ : T.obj₃ = hoObj ((dmodPullback Φ).app _ M)) : IsIso T.mor₂ := by
  let F := pullbackCrystals Φ
  obtain ⟨_, _⟩ := exists_isTriangulated_pullbackCrystals Φ
  obtain ⟨N, hN, hN', ⟨i⟩⟩ := exists_isPerverse_of_pointsOff hff hΦ hP hg (K := T.obj₂) h₂
  let N₀ : StableHomotopy (isStableCategory_qcoh P.deRham) := N
  let M₀ : StableHomotopy (isStableCategory_qcoh P.deRham) := hoObj M
  let i₀ : F.obj N₀ ≅ T.obj₂ := i
  let j₀ : T.obj₃ ≅ F.obj M₀ := eqToIso h₃
  obtain ⟨f, hf⟩ : ∃ f : N₀ ⟶ M₀, F.map f = i₀.hom ≫ T.mor₂ ≫ j₀.hom :=
    (bijective_hoPullback_map_of_pointsOff hff hΦ hP (M := N) (N := hoObj M) hN).2 _
  obtain ⟨A, a, b, hA⟩ := distinguished_cocone_triangle₁ f
  have hA₁ : HasChartBound E (-1) (F.obj A).as.as := by
    obtain ⟨e, -⟩ := exists_iso_of_arrow_iso _ _
      (rot_of_distTriang _ (F.map_distinguished _ hA)) (rot_of_distTriang _ hT)
      (Arrow.isoMk i₀ j₀.symm (show i₀.hom ≫ T.mor₂ = F.map f ≫ j₀.inv by simp [hf]))
    let e₁ : (F.obj A)⟦(1 : ℤ)⟧ ≅ T.obj₁⟦(1 : ℤ)⟧ := Triangle.π₃.mapIso e
    let e₀ : F.obj A ≅ T.obj₁ := (shiftFunctor _ (1 : ℤ)).preimageIso e₁
    exact h₁.of_retract (Retract.ofIso e₀)
  have hA₂ : HasChartBound P (-1) A.as.as := hasChartBound_of_pullback hg
    (mem_zeroCrystals_of_distTriang mem_pointsOff_of_hom hA hN hM) hA₁
  have : IsIso f := (h.2 N.as.as hN' f fun W hW g g' hgg' =>
    injective_comp_mor₂ hA (W := hoObj W) ((isPerverse_iff.1 hW).2 A.as.as hA₂) hgg').2 fun h₀ =>
      h₂' ((F.map_isZero ((FurtherTheory.isZeroVertex_iff_isZero
        (isStableCategory_qcoh P.deRham)).1 h₀ : IsZero N₀)).of_iso i₀.symm)
  have e : T.mor₂ = i₀.inv ≫ F.map f ≫ j₀.inv := by simp [hf]
  rw [e]
  infer_instance

end MainEquivalence
