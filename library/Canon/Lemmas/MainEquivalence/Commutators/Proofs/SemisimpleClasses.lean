import Canon.Lemmas.MainEquivalence.Commutators.Proofs.CoevaluationCommutators
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.VacuumOperators

/-!
# Natural maps of Hecke colours at semisimple representations

A natural map of Hecke colours at the sheaf of a representation gives a map from the colour of the
unit, by the coevaluation of a dual sheaf.  At a sum of representations this is the sum of those at
the summands.  So if, over small open parts of the curve, these maps act on a half-twisted crystal
as zero for irreducible representations, they do so over an affine open part for each
representation of a reductive group.

## Main definitions

* `SatakeTheory.MainEquivalence.ActsAsZero`: maps of Hecke colours that act on a crystal as zero.

## Main results

* `SatakeTheory.MainEquivalence.LeftAction.exists_coevaluation_eq_sum`: natural maps at sums.
* `SatakeTheory.MainEquivalence.exists_affine_actsAsZero`: from irreducible representations to all.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement SSet DerivedGeometry
  DerivedGeometry.Prestack InfinityCat MonoidalCategory LanglandsSpectral SatakeTheory.Tori
  SatakeTheory.CoarseFunctor
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.RanTuples (Labels wholeObj)

namespace SatakeTheory.MainEquivalence

namespace LeftAction

variable {𝒮 𝒯 : Type*} [Category* 𝒮] [MonoidalCategory 𝒮] [Category* 𝒯] {S : 𝒮 ⥤ 𝒯}
  (J : LeftAction S) {F : 𝒮 ⥤ 𝒮} (ρ : S ⟶ F ⋙ S)

/-- A natural map at an object, after the coevaluation of a dual, is natural in the object. -/
theorem exists_coevaluation_comp_map {A A' D D' : 𝒮} [ExactPairing D A] [ExactPairing D' A']
    (p : A ⟶ A') : ∃ q : D' ⟶ D, (S.map (η_ D A) ≫ J.act D (ρ.app A)) ≫ S.map (D ◁ F.map p) =
      (S.map (η_ D' A') ≫ J.act D' (ρ.app A')) ≫ S.map (q ▷ F.obj A') := by
  let _ : HasLeftDual A := ⟨D⟩
  let _ : HasLeftDual A' := ⟨D'⟩
  have e : η_ D' A' ≫ (ᘁp) ▷ A' = η_ D A ≫ D ◁ p := coevaluation_comp_leftAdjointMate p
  let r (A : 𝒮) : S.obj A ⟶ S.obj (F.obj A) := ρ.app A
  have h : S.map p ≫ r A' = r A ≫ S.map (F.map p) := ρ.naturality p
  refine ⟨ᘁp, ?_⟩
  change (_ ≫ J.act D (r A)) ≫ _ = (_ ≫ J.act D' (r A')) ≫ _
  rw [Category.assoc, Category.assoc, ← J.act_map, ← J.act_comp, ← h, J.act_comp, J.act_map,
    ← S.map_comp_assoc, ← e, S.map_comp_assoc, J.act_natural]

/-- **A natural map at a sum of objects**, after the coevaluation of a dual and with a coefficient,
is the sum of those at the objects. -/
theorem exists_coevaluation_eq_sum [Preadditive 𝒮] [MonoidalPreadditive 𝒮] [Preadditive 𝒯]
    [S.Additive] [F.Additive] {A D : 𝒮} [ExactPairing D A] {n : ℕ} {A' D' : Fin n → 𝒮}
    [∀ j, ExactPairing (D' j) (A' j)] {p : ∀ j, A ⟶ A' j} {i : ∀ j, A' j ⟶ A}
    (h : ∑ j, p j ≫ i j = 𝟙 A) : ∃ g : ∀ j, D' j ⊗ F.obj (A' j) ⟶ D ⊗ F.obj A,
      ∀ {P : 𝒮} (υ : 𝟙_ 𝒮 ⟶ P),
        (S.map (η_ D A) ≫ J.act D (ρ.app A)) ≫ S.map ((ρ_ _).inv ≫ _ ◁ υ) =
          ∑ j, ((S.map (η_ (D' j) (A' j)) ≫ J.act (D' j) (ρ.app (A' j))) ≫
            S.map ((ρ_ _).inv ≫ _ ◁ υ)) ≫ S.map (g j ▷ P) := by
  choose q hq using fun j => J.exists_coevaluation_comp_map ρ (D := D) (D' := D' j) (p j)
  refine ⟨fun j => q j ▷ _ ≫ D ◁ F.map (i j), fun {P} υ => ?_⟩
  have e : ∑ j, D ◁ F.map (p j) ≫ D ◁ F.map (i j) = 𝟙 (D ⊗ F.obj A) := by
    rw [← MonoidalCategory.whiskerLeft_id, ← F.map_id, ← h, F.map_sum, whiskerLeft_sum]
    simp
  have h₁ (x : S.obj (𝟙_ 𝒮) ⟶ S.obj (D ⊗ F.obj A)) :
      x = ∑ j, (x ≫ S.map (D ◁ F.map (p j))) ≫ S.map (D ◁ F.map (i j)) := by
    simp only [Category.assoc, ← S.map_comp]
    rw [← Preadditive.comp_sum, ← S.map_sum, e, S.map_id, Category.comp_id]
  have h₂ {B B' : 𝒮} (g : B ⟶ B') (x : S.obj (𝟙_ 𝒮) ⟶ S.obj B) :
      (x ≫ S.map g) ≫ S.map ((ρ_ B').inv ≫ B' ◁ υ) =
        (x ≫ S.map ((ρ_ B).inv ≫ B ◁ υ)) ≫ S.map (g ▷ P) := by
    rw [Category.assoc, Category.assoc, ← S.map_comp, ← S.map_comp,
      rightUnitor_inv_naturality_assoc, Category.assoc, whisker_exchange]
  refine (congrArg (· ≫ _) (h₁ _)).trans ((Preadditive.sum_comp _ _ _).trans
    (Finset.sum_congr rfl fun j _ => ?_))
  rw [hq, Category.assoc _ (S.map (q j ▷ _)), ← S.map_comp, h₂]

end LeftAction

attribute [local instance] additiveColours quasicategory_dgAlgebra

section Zero

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hG : HopfAlgebra.IsReductive k H)
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hΦ : KeepsOperations (indexFunctor (representationFamily.proj X BG))
    (indexFunctor (automorphicFamily.proj k H X)) (mapHo S))
  {L : StackLine (bunStack X (hopfGroup k H))}
  (a₀ : heckeColours k H X 0 ⊗ (halfTwisted L : SSet.{u + 1}) ⟶
    halfTwistedProd L (pointsStack X (Labels.{u} 0))) (y : HoHalfTwisted L)

/-- A map from the Hecke colour of the unit acts as zero on a half-twisted crystal. -/
def ActsAsZero {B : sheafColours (spreadPrestack X BG (Labels.{u} 0))}
    (x : (colourImage (spreadReading X BG) hΦ 0).obj (𝟙_ _) ⟶
      (colourImage (spreadReading X BG) hΦ 0).obj B) : Prop :=
  ∀ {K : StableHomotopy (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} 0)))}
    {a : (toSheafColours _).obj (hoObj (structureSheaf (spreadPrestack X BG (Labels.{u} 0)))) ≅
      𝟙_ _} {b : (toSheafColours _).obj K ≅ B}
    {κ : (hoSatake hG hS 0).obj (hoObj (structureSheaf _)) ⟶ (hoSatake hG hS 0).obj K},
    hoSatakeHom hG hS hΦ a b κ = x → ((hoHeckeValue hG a₀).map κ).app y = 0

variable {hG hS hΦ a₀ y}

/-- A map that acts as zero, followed by a map of sheaves, acts as zero. -/
theorem ActsAsZero.comp_map {B B' : sheafColours (spreadPrestack X BG (Labels.{u} 0))}
    {x : (colourImage (spreadReading X BG) hΦ 0).obj (𝟙_ _) ⟶
      (colourImage (spreadReading X BG) hΦ 0).obj B} (hx : ActsAsZero hG hS hΦ a₀ y x)
    (g : B ⟶ B') : ActsAsZero hG hS hΦ a₀ y (x ≫ (colourImage _ hΦ 0).map g) := by
  intro K' a b' κ' hκ'
  have : (toSheafColours (spreadPrestack X BG (Labels.{u} 0))).IsEquivalence :=
    Operators.isEquivalence_underlyingToColours _
  let b := (toSheafColours (spreadPrestack X BG (Labels.{u} 0))).objObjPreimageIso B
  obtain ⟨f, hf⟩ := (toSheafColours _).map_surjective (b.hom ≫ g ≫ b'.inv)
  obtain ⟨κ, hκ⟩ := (hoSatakeHom hG hS hΦ a b).surjective x
  have h : κ' = κ ≫ (hoSatake hG hS 0).map f := (hoSatakeHom hG hS hΦ a b').injective
    (hκ'.trans ((congrArg (· ≫ _) hκ.symm).trans (hoSatakeHom_comp_map hG hS hΦ a b b' κ
      ((Iso.eq_comp_inv b').1 (hf.trans (Category.assoc _ _ _).symm))).symm))
  rw [h]
  exact (NatTrans.congr_app ((hoHeckeValue hG a₀).map_comp κ _) _).trans
    ((congrArg (· ≫ _) (hx hκ)).trans Limits.zero_comp)

/-- Sums of maps that act as zero act as zero. -/
theorem ActsAsZero.sum {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
    {hR : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))} (ha₀ : IsHeckeValue hR a₀)
    [Preadditive ((indexFunctor (automorphicFamily.proj k H X)).Fiber (wholeObj.{u} 0))]
    {B : sheafColours (spreadPrestack X BG (Labels.{u} 0))} {ι : Type*} [Fintype ι]
    {x : ι → ((colourImage (spreadReading X BG) hΦ 0).obj (𝟙_ _) ⟶
      (colourImage (spreadReading X BG) hΦ 0).obj B)} (hx : ∀ j, ActsAsZero hG hS hΦ a₀ y (x j)) :
    ActsAsZero hG hS hΦ a₀ y (∑ j, x j) := by
  intro K a b κ hκ
  choose κ' hκ' using fun j => (hoSatakeHom hG hS hΦ a b).surjective (x j)
  have h : κ = ∑ j, κ' j := by
    refine (hoSatakeHom hG hS hΦ a b).injective (hκ.trans ?_)
    simp only [← hκ', hoSatakeHom, Equiv.trans_apply, Functor.FullyFaithful.homEquiv_apply,
      Iso.homCongr_apply, Functor.map_sum, Preadditive.comp_sum, Preadditive.sum_comp]
    rfl
  have := additive_hoHeckeValue hG ha₀ y
  rw [h]
  refine (((hoHeckeValue hG a₀).flip.obj y).map_sum κ' _).trans (Finset.sum_eq_zero fun j _ => ?_)
  exact hx j (hκ' j)

end Zero

/-- Finitely many open parts of an irreducible scheme that are not empty have a common affine open
part. -/
theorem exists_isAffineOpen_forall_le {X : Scheme.{u}} [IrreducibleSpace X] {ι : Type*} [Finite ι]
    {U : ι → X.Opens} (hU : ∀ i, (U i : Set X).Nonempty) :
    ∃ W : X.Opens, IsAffineOpen W ∧ (W : Set X).Nonempty ∧ ∀ i, W ≤ U i := by
  have h (i) : genericPoint X ∈ U i :=
    ((genericPoint_spec X).mem_open_set_iff (U i).2).2 (by simpa using hU i)
  let V : X.Opens := ⟨⋂ i, U i, isOpen_iInter_of_finite fun i => (U i).2⟩
  have hV : genericPoint X ∈ V := Set.mem_iInter.2 h
  obtain ⟨W, hW, hx, hWV⟩ := exists_isAffineOpen_mem_and_subset hV
  exact ⟨W, hW, ⟨_, hx⟩, fun i => hWV.trans (Set.iInter_subset _ i)⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  [Algebra.FiniteType k Hd] {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hG : HopfAlgebra.IsReductive k H) (hGd : HopfAlgebra.IsReductive k Hd)
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hΦ : KeepsOperations (indexFunctor (representationFamily.proj X BG))
    (indexFunctor (automorphicFamily.proj k H X)) (mapHo S))
  [∀ n, Preadditive ((indexFunctor (automorphicFamily.proj k H X)).Fiber (wholeObj.{u} n))]
  {V : FDComod.{u, u} k Hd ⥤ sheafColours BG} [V.Monoidal] [V.Additive]
  {ℓ : sheafColours (point k)} {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hR : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {a₀ : heckeColours k H X 0 ⊗ (halfTwisted L : SSet.{u + 1}) ⟶
    halfTwistedProd L (pointsStack X (Labels.{u} 0))} (ha₀ : IsHeckeValue hR a₀)
  (hP : HasTuples (indexFunctor (representationFamily.proj X BG)))
  (hQ : HasTuples (indexFunctor (automorphicFamily.proj k H X)))
  {h' : AreJointlySurjective (id : Fin 1 → Fin 1) id} {y : HoHalfTwisted L}
  {ρ : colourImage (spreadReading X BG) hΦ 0 ⟶
    tensorRight ((constantColour _).obj ℓ) ⋙ colourImage (spreadReading X BG) hΦ 0}
  {ι : Type*} {E : ι → sheafColours (spreadPrestack X BG (Labels.{u} 0))} {υ : ∀ i, 𝟙_ _ ⟶ E i}
  {Q : X.left.Opens → ι → Prop}

include hGd ha₀ in
/-- **A natural map of Hecke colours acts as zero at all representations**, over an affine open part
of the curve, when it does so at irreducible ones over open parts. -/
theorem exists_affine_actsAsZero (h : ∀ (M : FDComod.{u, u} k Hd) [Simple M]
    {D : sheafColours (spreadPrestack X BG (Labels.{u} 0))}
    [ExactPairing D ((labelValues X V).obj M)],
    ∃ U : X.left.Opens, (U : Set X.left).Nonempty ∧ ∀ {W : X.left.Opens}, IsAffineOpen W →
      (W : Set X.left).Nonempty → W ≤ U → ∀ i, Q W i → ActsAsZero hG hS hΦ a₀ y
        (((colourImage _ hΦ 0).map (η_ D ((labelValues X V).obj M)) ≫
          (joinAction hΦ h' hP hQ).act D (ρ.app ((labelValues X V).obj M))) ≫
            (colourImage _ hΦ 0).map ((ρ_ _).inv ≫ _ ◁ υ i))) (M : FDComod.{u, u} k Hd)
    {D : sheafColours (spreadPrestack X BG (Labels.{u} 0))}
    [ExactPairing D ((labelValues X V).obj M)] :
    ∃ W : X.left.Opens, IsAffineOpen W ∧ (W : Set X.left).Nonempty ∧
      ∀ i, Q W i → ActsAsZero hG hS hΦ a₀ y
        (((colourImage _ hΦ 0).map (η_ D ((labelValues X V).obj M)) ≫
          (joinAction hΦ h' hP hQ).act D (ρ.app ((labelValues X V).obj M))) ≫
            (colourImage _ hΦ 0).map ((ρ_ _).inv ≫ _ ◁ υ i)) := by
  have : IsIntegral X.left := CurveBridge.isIntegral X.hom
  have := monoidalPreadditive_colours (spreadPrestack X BG (Labels.{u} 0))
  have := additive_colourImage (n := 0) hG hS hΦ
  have := additive_colourPullback (entryValue X BG (⟨0⟩ : Labels.{u} 0))
  obtain ⟨n, N, b, hN, ⟨hb⟩, ⟨e⟩⟩ := (hGd.isActSemisimple M).isSemisimpleObject
  have hD (j) : ∃ D', Nonempty (ExactPairing D' ((labelValues X V).obj (N j))) := by
    obtain ⟨⟨N', _⟩⟩ := FDComod.nonempty_hasRightDual (N j)
    have := BraidedCategory.exactPairing_swap (N j) N'
    exact ⟨_, ⟨Functor.Monoidal.mapExactPairing (labelValues X V) N' (N j)⟩⟩
  choose D' hD' using hD
  have hD₀ j := (hD' j).some
  choose U hU hU' using fun j => h (N j) (D := D' j)
  obtain ⟨W, hW, hW₀, hWU⟩ := exists_isAffineOpen_forall_le hU
  have hsum : ∑ j, (labelValues X V).map (e.hom ≫ b.π j) ≫ (labelValues X V).map (b.ι j ≫ e.inv) =
      𝟙 ((labelValues X V).obj M) := by
    have h₁ : ∑ j, (e.hom ≫ b.π j) ≫ b.ι j ≫ e.inv = 𝟙 M := by
      have h₂ := congrArg (e.hom ≫ · ≫ e.inv) (Limits.IsBilimit.total hb)
      simpa [Preadditive.comp_sum, Preadditive.sum_comp] using h₂
    rw [← (labelValues X V).map_id M, ← h₁, Functor.map_sum]
    exact Finset.sum_congr rfl fun j _ => (Functor.map_comp _ _ _).symm
  obtain ⟨g, hg⟩ := (joinAction hΦ h' hP hQ).exists_coevaluation_eq_sum ρ (D := D) (D' := D') hsum
  refine ⟨W, hW, hW₀, fun i hi => ?_⟩
  rw [hg]
  exact ActsAsZero.sum ha₀ fun j => ActsAsZero.comp_map (hU' j hW hW₀ (hWU j) i hi) _

end SatakeTheory.MainEquivalence
