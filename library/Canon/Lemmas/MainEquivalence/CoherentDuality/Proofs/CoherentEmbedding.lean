import Canon.Lemmas.DerivedGeometry.ArtinStack.QuasiSmooth
import Canon.Lemmas.MainEquivalence.Coherent.Proofs.Subcategory
import Canon.Lemmas.MainEquivalence.CoherentDuality.Proofs.DualisingSheaf
import Canon.Lemmas.MainEquivalence.CoherentDuality.UpperShriek
import Canon.Lemmas.MainEquivalence.FiniteAction.Proofs.CoherentApproximation
import Canon.Lemmas.MainEquivalence.FiniteAction.Proofs.StackDimension
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.DualisableClasses

/-!
# Coherent sheaves embed in compact ones

Let `i : L ⟶ Y` be an affine map from a quasi-smooth stack to a smooth one such that the pushforward
`i_*` has a right adjoint `i^!` and `i_* 𝟙` has a dual, and suppose that `i^!` keeps sheaves with a
dual.  The unit `M ⟶ i^! (i_* M)` embeds a coherent sheaf `M ≥ 0` in a compact one, with a coherent
cone `≥ 0`, and maps out of `i^! (i_* M)` are maps out of `i_* M`, up to a twist.

## Main results

* `SatakeTheory.MainEquivalence.exists_embedding_of_isCoherent`
-/

universe u

open CategoryTheory Limits Pretriangulated Triangulated MonoidalCategory Simplicial Opposite SSet
  InfinityCat InfinityCat.Operators DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  LanglandsSpectral.RankOne SatakeTheory.Tori SatakeTheory.CoarseFunctor
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.MainEquivalence

section

variable {C D : Type*} [Category* C] [Category* D] [HasZeroObject C] [HasZeroObject D]
  [HasShift C ℤ] [HasShift D ℤ] [Preadditive C] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

/-- Distinguished triangles on an object lift along a triangulated equivalence, with bounds. -/
theorem exists_triangle_of_isEquivalence (E : C ⥤ D) [E.CommShift ℤ] [E.IsTriangulated]
    [E.IsEquivalence] {T : TStructure C} {s : TStructure D}
    (hs : ∀ M n, (s.le n (E.obj M) ↔ T.le n M) ∧ (s.ge n (E.obj M) ↔ T.ge n M)) {M : C} {B Z : D}
    {f : E.obj M ⟶ B} {g : B ⟶ Z} {δ : Z ⟶ (E.obj M)⟦(1 : ℤ)⟧}
    (h : Triangle.mk f g δ ∈ distTriang D) (hZ : s.ge 0 Z) {d : ℤ}
    (hB : ∀ Q m, s.le m Q → m < d → ∀ φ : B ⟶ Q, φ = 0) :
    ∃ (B' M' : C) (_ : E.obj B' ≅ B) (f : M ⟶ B') (g : B' ⟶ M') (δ : M' ⟶ M⟦(1 : ℤ)⟧),
      Triangle.mk f g δ ∈ distTriang C ∧ T.ge 0 M' ∧
        ∀ Q m, T.le m Q → m < d → ∀ φ : B' ⟶ Q, φ = 0 := by
  let b := E.objObjPreimageIso B
  obtain ⟨M', g', δ', h'⟩ := distinguished_cocone_triangle (E.preimage (f ≫ b.inv))
  let e := isoTriangleOfIso₁₂ _ _ (E.map_distinguished _ h') h (Iso.refl _) b
    (by change E.map (E.preimage _) ≫ b.hom = 𝟙 _ ≫ f; simp)
  refine ⟨_, M', b, _, g', δ', h',
    (hs M' 0).2.1 ((s.ge 0).prop_of_iso (Triangle.π₃.mapIso e).symm hZ), fun Q m hQ hm φ => ?_⟩
  exact E.map_injective (by
    simpa using congrArg (b.hom ≫ ·) (hB _ m ((hs Q m).1.2 hQ) hm (b.inv ≫ E.map φ)))

end

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap isTriangulatedColours hasCoproductsColours

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {L Y : Prestack k}

/-- Compact objects of the monoidal homotopy category are compact sheaves. -/
theorem factorsFiniteSums_of_toColours {K : StableHomotopy (isStableCategory_qcoh L)}
    (hK : factorsFiniteSums.{u} _ ((toColours hm L).obj K)) : factorsFiniteSums.{u} _ K := by
  have hC := isStableCategory_qcoh L
  have := hC.quasicategory
  let := hoPreadditive hC
  let := suspensionHasShift hC
  have := hasZeroObject_hoFunctor hC.exists_zero
  have := additive_shiftFunctor_hoFunctor hC
  let := cofiberPretriangulated hC (suspensionShiftIso hC)
  exact (isCardinalCompact_iff_factorsFiniteSums_of_isCocomplete hC (isCocomplete_qcoh L) _).1
    (isCardinalCompact_of_factorsFiniteSums hK)

/-- Sheaves with a dual are coherent. -/
theorem coherentSheaves_of_exactPairing (hL : IsQuasiSmoothStack L)
    {K : StableHomotopy (isStableCategory_qcoh L)} (K' : ColoursQCoh hm L)
    (_ : ExactPairing ((toColours hm L).obj K) K') : coherentSheaves ⊤ K := by
  have hft := finiteType_zeroHomology_smoothPoints hL.2.1
  exact mem_supportedCoherent_of_isPerfectObject
    (fun y => have := hft y
      ⟨Algebra.FiniteType.isNoetherianRing k _, isCoherent_self _ (hL.isQuasiSmoothAlgebra y)⟩)
    (fun _ => Set.subset_univ _) (isPerfectObject_of_isDualisable L
      ((isDualisable_iff_exactPairing (C := qcohMonoidal hm L)).2 ⟨K', ⟨‹_›⟩⟩))

/-- **Coherent sheaves embed in compact ones**, general form. -/
theorem exists_embedding_of_isCoherent (hqs : IsQuasiSmoothStack L) (hL : IsPerfectArtinStack L)
    {u : PUnit.{u + 2} → L.points _⦋0⦌} (hu : IsSmoothAtlas L u)
    (hY : IsPerfectArtinStack Y) (hsm : IsSmoothStack Y)
    {t₀ : TStructure (StableHomotopy (isStableCategory_qcoh Y))}
    (ht₀ : ∀ E, t₀.le 0 E ↔ connectiveHo Y E) {d : ℤ}
    (hd : ∀ K Q : StableHomotopy (isStableCategory_qcoh Y),
      sheafClass K.as.as ∈ dualisableClasses Y → t₀.ge 0 K → ∀ m < -d, t₀.le m Q →
        ∀ φ : K ⟶ Q, φ = 0)
    {i : L ⟶ Y} (hi : IsAffineMorphism (Hom.points i))
    {F : ColoursQCoh hm L ⥤ ColoursQCoh hm Y} (adj : pullbackColourMap hm i ⊣ F)
    {P₀ : ColoursQCoh hm Y} [ExactPairing (F.obj (𝟙_ _)) P₀]
    {G : ColoursQCoh hm Y ⥤ ColoursQCoh hm L} (adjG : F ⊣ G)
    (hG : ∀ K K' : ColoursQCoh hm Y, ∀ _ : ExactPairing K K',
      ∃ Q, Nonempty (ExactPairing (G.obj K) Q))
    {T : TStructure (StableHomotopy (isStableCategory_qcoh L))}
    (hT : ∀ E, T.le 0 E ↔ connectiveHo L E) : ∃ d : ℤ,
    ∀ M : StableHomotopy (isStableCategory_qcoh L),
      M.as.as ∈ (supportedCoherent L ⊤).obj (op ⦋0⦌) →
      T.ge 0 M → ∃ (B M' : StableHomotopy (isStableCategory_qcoh L))
        (f : M ⟶ B) (g : B ⟶ M') (δ : M' ⟶ M⟦(1 : ℤ)⟧), Triangle.mk f g δ ∈ distTriang _ ∧
          M'.as.as ∈ (supportedCoherent L ⊤).obj (op ⦋0⦌) ∧
          T.ge 0 M' ∧ factorsFiniteSums.{u} _ B ∧
          ∀ Q m, T.le m Q → m < -d → ∀ φ : B ⟶ Q, φ = 0 := by
  let E := toColours hm L
  let : E.CommShift ℤ := (chosenColours hm L).commShift
  have : E.IsTriangulated := (chosenColours hm L).isTriangulated
  let E' := toColours hm Y
  let : E'.CommShift ℤ := (chosenColours hm Y).commShift
  have : E'.IsTriangulated := (chosenColours hm Y).isTriangulated
  obtain ⟨s, hs⟩ := exists_tStructure_of_equivalence T E fun K n => ⟨(E.commShiftIso n).app K⟩
  obtain ⟨t, ht⟩ := exists_tStructure_of_equivalence t₀ E' fun K n => ⟨(E'.commShiftIso n).app K⟩
  have hs₀ (M) : s.le 0 (E.obj M) ↔ connectiveHo L M := (hs M 0).1.trans (hT M)
  have ht₁ (M) : t.le 0 (E'.obj M) ↔ connectiveHo Y M := (ht M 0).1.trans (ht₀ M)
  have := reflectsIsomorphisms_pushforward hi adj
  have hF := isTExact_pushforward ht₁ hs₀ hi adj
  let := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have := adj.isTriangulated_rightAdjoint
  obtain ⟨ω, ⟨_⟩⟩ := hG (𝟙_ _) (𝟙_ _) exactPairingUnit
  obtain ⟨c, hc⟩ : ∃ c, s.le c ω := by
    let e := E.objObjPreimageIso ω
    let _ := BraidedCategory.exactPairing_swap (G.obj (𝟙_ _)) ω
    obtain ⟨n, hn⟩ := exists_connectiveHo_shift hu
      (coherentSheaves_of_exactPairing hqs (G.obj (𝟙_ _)) (exactPairingCongrLeft e))
    have : T.IsLE ((E.objPreimage ω)⟦n⟧) 0 := ⟨(hT _).2 hn⟩
    exact ⟨n, (s.le n).prop_of_iso e ((hs _ n).1.2 (T.isLE_of_shift _ n n 0).le)⟩
  refine ⟨d + c, fun M hM hM₀ => ?_⟩
  obtain ⟨P, ⟨_⟩⟩ := exists_exactPairing_pushforward hY.1 hsm hi adj (P₀ := P₀) hM
  have hM₁ : s.ge 0 (E.obj M) := (hs M 0).2.2 hM₀
  have hd' (Q m) (hQ : t.le m Q) (hm : m < -d) (φ : F.obj (E.obj M) ⟶ Q) : φ = 0 := by
    let a := E'.objObjPreimageIso (F.obj (E.obj M))
    let b := E'.objObjPreimageIso Q
    have h := hd _ _ ⟨_, P, ⟨exactPairingCongrLeft a⟩, rfl⟩
      ((ht _ 0).2.1 ((t.ge 0).prop_of_iso a.symm (hF.isGE _ ⟨hM₁⟩).ge)) m hm
      ((ht _ m).1.1 ((t.le m).prop_of_iso b.symm hQ)) (E'.preimage (a.hom ≫ φ ≫ b.inv))
    have h' : a.hom ≫ φ ≫ b.inv = 0 := (E'.map_preimage _).symm.trans
      ((congrArg E'.map h).trans (E'.map_zero _ _))
    rwa [← cancel_epi a.hom, ← cancel_mono b.inv, Category.assoc, comp_zero, zero_comp]
  obtain ⟨Z, g, δ, hT', hZ, hB⟩ := exists_embedding_rightAdjoint adj adjG hF ω
    (fun m Q hQ => le_tensor_add hs₀ hQ hc) hM₁ P hd'
  obtain ⟨B, M', (b : _ ≅ G.obj (F.obj (E.obj M))), f, g, δ, hT'', hM', hB'⟩ :=
    exists_triangle_of_isEquivalence E hs hT' hZ hB
  obtain ⟨Q, ⟨_⟩⟩ := hG (F.obj (E.obj M)) P ‹_›
  have := isTriangulated_coherentSheaves hqs ⊤
  have hM'' := (coherentSheaves ⊤).ext_of_isTriangulatedClosed₃
    (Triangle.mk f g δ) hT'' hM (coherentSheaves_of_exactPairing hqs Q (exactPairingCongrLeft b))
  exact ⟨B, M', f, g, δ, hT'', hM'', hM',
    factorsFiniteSums_of_toColours ((factorsFiniteSums.{u} _).prop_of_iso b.symm
      (factorsFiniteSums_of_exactPairing hL _ Q)), hB'⟩

end SatakeTheory.MainEquivalence

end
