import Canon.Lemmas.LanglandsSpectral.RK1.Component.Proofs.PointTriangle
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.CommutatorIntegrals
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ShiftClasses
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.ProperPoint

/-!
# Operators on integrals that kill the maps from an object

The operators that the Leibniz rule gives on integrals of products factor through the integrals of
commutators, up to a shift.  So they kill all maps from the shifts of an object if these do.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_shift_comp_toColours_iso`: shifts as tensor products.
* `SatakeTheory.MainEquivalence.comp_map_eq_zero_of_isProductOperator`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry LanglandsStatement LanglandsSpectral
  AlgebraicGeometry SatakeTheory.Tori DerivedGeometry.Prestack ClassicalLanglands InfinityCat SSet
open Functor.LaxMonoidal Functor.OplaxMonoidal
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

/-- A map whose shift kills all maps from shifts of an object kills them, too. -/
theorem comp_map_eq_zero_of_shift {C 𝒯 : Type*} [Category* C] [Category* 𝒯] [HasShift C ℤ]
    [HasShift 𝒯 ℤ] [Preadditive 𝒯] [∀ n : ℤ, (shiftFunctor 𝒯 n).Additive] {e : C ⥤ 𝒯}
    [e.CommShift ℤ] {y : 𝒯} {N N' : C} {g : N ⟶ N'} (n : ℤ)
    (h : ∀ (i : ℤ) (a : y⟦i⟧ ⟶ e.obj (N⟦n⟧)), a ≫ e.map ((shiftFunctor C n).map g) = 0) {i : ℤ}
    (a : y⟦i⟧ ⟶ e.obj N) : a ≫ e.map g = 0 := by
  refine (shiftFunctor 𝒯 n).map_injective ?_
  have h₁ := h (i + n) ((shiftFunctorAdd 𝒯 i n).hom.app y ≫ a⟦n⟧' ≫
    (e.commShiftIso n).inv.app N)
  have h₂ := (e.commShiftIso n).inv.naturality g
  simp only [Functor.comp_map] at h₂
  rw [Category.assoc, Category.assoc, ← h₂] at h₁
  rw [Functor.map_comp, Functor.map_zero]
  refine (cancel_epi ((shiftFunctorAdd 𝒯 i n).hom.app y)).1
    ((cancel_mono ((e.commShiftIso n).inv.app N')).1 ?_)
  simpa using h₁

/-- The integral of a map, in equivalent categories. -/
theorem exists_universal_integral {S S₁ S₂ C C₁ C₂ : Type*} [Category* S] [Category* S₁]
    [Category* S₂] [Category* C] [Category* C₁] [Category* C₂] {L : S ⥤ C} {L₁ : S₁ ⥤ C₁}
    {L₂ : S₂ ⥤ C₂} [L.IsEquivalence] [L₁.IsEquivalence] {P : S ⥤ S₁} {P' : C ⥤ C₁}
    (ν : L ⋙ P' ≅ P ⋙ L₁) {K : S₂ ⥤ S₁} {K' : C₂ ⥤ C₁} (κ : L₂ ⋙ K' ≅ K ⋙ L₁) {I : S₁ ⥤ S}
    (adj : I ⊣ P) {B B' : S₂} {f : B ⟶ B'} {U U' : C₂} {d : U ⟶ U'} (b : L₂.obj B ≅ U)
    (b' : L₂.obj B' ≅ U') (hd : L₂.map f ≫ b'.hom = b.hom ≫ d) :
    ∃ (ζ : K'.obj U ⟶ P'.obj (L.obj (I.obj (K.obj B))))
      (ζ' : K'.obj U' ⟶ P'.obj (L.obj (I.obj (K.obj B')))), P'.IsUniversalArrowTo ζ' ∧
        ζ ≫ P'.map (L.map (I.map (K.map f))) = K'.map d ≫ ζ' := by
  let u (B : S₂) : L₁.obj (K.obj B) ⟶ P'.obj (L.obj (I.obj (K.obj B))) :=
    L₁.map (adj.unit.app (K.obj B)) ≫ ν.inv.app (I.obj (K.obj B))
  have hu (B : S₂) : P'.IsUniversalArrowTo (u B) :=
    (Functor.IsUniversalArrowTo.map_equivalence_iff ν.symm _).2 (adj.isUniversalArrowTo_unit _)
  have h₁ : u B ≫ P'.map (L.map (I.map (K.map f))) = L₁.map (K.map f) ≫ u B' := by
    have h₁ := ν.inv.naturality (I.map (K.map f))
    have h₂ := adj.unit.naturality (K.map f)
    simp only [Functor.comp_map, Functor.id_map] at h₁ h₂
    simp only [u, Category.assoc, ← h₁, ← L₁.map_comp_assoc, h₂]
  have h₂ := κ.hom.naturality f
  simp only [Functor.comp_map] at h₂
  have h₃ : K'.map d ≫ K'.map b'.inv = K'.map b.inv ≫ K'.map (L₂.map f) := by
    rw [← K'.map_comp, ← K'.map_comp, ← cancel_mono (K'.map b'.hom), ← K'.map_comp, ← K'.map_comp,
      Category.assoc, Category.assoc, hd]
    simp
  exact ⟨K'.map b.inv ≫ κ.hom.app B ≫ u B, K'.map b'.inv ≫ κ.hom.app B' ≫ u B',
    (Functor.IsUniversalArrowTo.precomp_iff _ _).2 ((Functor.IsUniversalArrowTo.precomp_iff _ _).2
      (hu B')), by simp only [Category.assoc, h₁, reassoc_of% h₂, reassoc_of% h₃]⟩

/-- Factors of a tensor product, in an equivalent category. -/
theorem exists_comp_eq_map {S C : Type*} [Category* S] [Category* C] [MonoidalCategory C]
    {L : S ⥤ C} [L.Full] [L.Faithful] {σ : S ⥤ S} {ℓ T : C} (s : σ ⋙ L ≅ L ⋙ tensorRight ℓ)
    {N N' F Z : S} {g : N ⟶ N'} {φ : F ⟶ Z} (j : L.obj N' ≅ L.obj N ⊗ T)
    {p : L.obj N ⊗ ℓ ⟶ L.obj F} {p' : L.obj Z ⟶ L.obj N ⊗ T ⊗ ℓ}
    (hp : p ≫ L.map φ ≫ p' = (L.map g ≫ j.hom) ▷ ℓ ≫ (α_ _ _ _).hom) :
    ∃ (q : σ.obj N ⟶ F) (q' : Z ⟶ σ.obj N'), q ≫ φ ≫ q' = σ.map g := by
  refine ⟨L.preimage (s.hom.app N ≫ p),
    L.preimage (p' ≫ (α_ _ _ _).inv ≫ j.inv ▷ _ ≫ s.inv.app N'), L.map_injective ?_⟩
  have h₂ := s.hom.naturality g
  simp only [Functor.comp_map] at h₂
  rw [Functor.map_comp, Functor.map_comp, Functor.map_preimage, Functor.map_preimage,
    ← cancel_mono (s.hom.app N'), h₂]
  simp only [Category.assoc]
  rw [reassoc_of% hp]
  simp

attribute [local instance] additiveColours

variable {k : Type u} [Field k] [CharZero k]

/-- Shifts of sheaves are tensor products with a sheaf from the point. -/
theorem nonempty_shift_comp_toColours_iso {ℓ : sheafColours (point k)} {n : ℤ}
    (i : Nonempty (ℓ ≅ (toColours _).obj ((hoObj (structureSheaf (point k)) :
      StableHomotopy (isStableCategory_qcoh (point k)))⟦n⟧))) (Y : Prestack k) :
    Nonempty (shiftFunctor (StableHomotopy (isStableCategory_qcoh Y)) n ⋙ toColours Y ≅
      toColours Y ⋙ tensorRight ((constantColour Y).obj ℓ)) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨u, hu⟩ := CoarseFunctor.exists_shift_iso_tensorClass k n
  have h₁ : toSkeleton ℓ = pullbackClass (toPoint (point k)) u := by
    obtain ⟨a⟩ := i
    obtain ⟨o, ho⟩ := Quotient.exists_rep (pullbackClass (toPoint (point k)) u)
    obtain ⟨i⟩ := hu (point k)
    obtain ⟨j⟩ := nonempty_toSheafColours_comp_tensorRight_iso o
    obtain ⟨b⟩ := RankOne.nonempty_objColour_structureSheaf_iso
      (isCoCartesianFamily_moduleFamilyProj k) (point k)
    replace ho : toSkeleton o = _ := ho
    rw [ho] at j
    rw [← ho, CategoryTheory.toSkeleton_eq_toSkeleton_iff]
    exact ⟨a ≪≫ (toColours (point k)).mapIso (i.app _) ≪≫ j.symm.app _ ≪≫
      whiskerRightIso b o ≪≫ λ_ o⟩
  obtain ⟨i⟩ := hu Y
  obtain ⟨j⟩ := nonempty_toSheafColours_comp_tensorRight_iso ((constantColour Y).obj ℓ)
  have h₂ : toSkeleton ((constantColour Y).obj ℓ) = pullbackClass (toPoint Y) u := by
    rw [toSkeleton_colourPullback, h₁, pullbackClass_pullbackClass]
    exact congrArg (pullbackClass · u) (toPoint_ext _ _)
  rw [h₂] at j
  exact ⟨Functor.isoWhiskerRight i _ ≪≫ j.symm⟩

variable {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {W : Prestack k}
  {T' : sheafColours (tuplesDeRham X (Labels.{u} 1))} {H ℓ : sheafColours (point k)}
  {τ : 𝟙_ _ ⟶ T'} {χ : T' ⟶ (constantColour _).obj ℓ}
  {h : 𝟙_ _ ⟶ (constantColour (tuplesDeRham X (Labels.{u} 0))).obj H} {c : ℓ ⟶ H}
  {A : Type*} [Category* A] {V : A ⥤ sheafColours W}
  {E : sheafColours (spreadPrestack X W (Labels.{u} 0))} {T : sheafColours (localSystems X W)}
  (t : (atOnePoint X W).obj E ⟶ (colourPullback (forgetTuple X W PUnit)).obj T)
  {ω : ∀ U : A, (labelValues X V).obj U ⟶ (labelValues X V).obj U ⊗ E}
  {θ : ∀ U : A, (atLabel (⟨1⟩ : Labels.{u} 1)).obj ((labelValues X V).obj U) ⟶
    (atLabel (⟨1⟩ : Labels.{u} 1)).obj ((labelValues X V).obj U) ⊗
      (atLabel (⟨0⟩ : Labels.{u} 1)).obj (E ⊗ (constantColour _).obj ℓ)}

/-- **Operators on integrals of products that kill maps from an object**: they do so if the
integrals of commutators do. -/
theorem comp_map_eq_zero_of_isProductOperator (hc : IsDiagonalClass τ χ h c)
    (hℓ : Nonempty (ℓ ≅ (toColours _).obj ((hoObj (structureSheaf (point k)) :
      StableHomotopy (isStableCategory_qcoh (point k)))⟦(2 : ℤ)⟧)))
    (hθ : ∀ U, IsGysinOperator τ χ (ω U) (θ U))
    {𝒯 : Type*} [Category* 𝒯] [HasShift 𝒯 ℤ] [Preadditive 𝒯] [∀ n : ℤ, (shiftFunctor 𝒯 n).Additive]
    {e : StableHomotopy (isStableCategory_qcoh (localSystems X W)) ⥤ 𝒯} [e.CommShift ℤ] {y : 𝒯}
    (hy : ∀ {m : ℕ} (M : ColourProduct A X (Labels.{u} m))
      {I : StableHomotopy (isStableCategory_qcoh
          (localSystemsWithTuples X W (Labels.{u} (m + 1)))) ⥤
        StableHomotopy (isStableCategory_qcoh (localSystems X W))}
      (_ : I ⊣ StableHomotopy.map _ _ (underlyingPullback (forgetTuple X W (Labels.{u} (m + 1)))))
      {B B' : StableHomotopy (isStableCategory_qcoh (spreadPrestack X W (Labels.{u} (m + 1))))}
      {f : B ⟶ B'} (b : (toColours _).obj B ≅ (afterLabel X W m).obj (M.spreadColour _))
      (b' : (toColours _).obj B' ≅ (afterLabel X W m).obj (M.spreadColour _) ⊗
        (atLabel (⟨0⟩ : Labels.{u} (m + 1))).obj (E ⊗ (constantColour _).obj ℓ))
      (_ : (toColours _).map f ≫ b'.hom = b.hom ≫ M.commutator θ) (i : ℤ)
      (a : y⟦i⟧ ⟶ e.obj (I.obj ((StableHomotopy.map _ _
        (underlyingPullback (restrictToTuple X W (Labels.{u} (m + 1))))).obj B))),
      a ≫ e.map (I.map ((StableHomotopy.map _ _
        (underlyingPullback (restrictToTuple X W (Labels.{u} (m + 1))))).map f)) = 0)
    {N N' : StableHomotopy (isStableCategory_qcoh (localSystems X W))} {g : N ⟶ N'}
    (hg : IsProductOperator (fun U => pointOperator (ω U) t) g)
    {i : ℤ} (a : y⟦i⟧ ⟶ e.obj N) : a ≫ e.map g = 0 := by
  have := quasicategory_dgAlgebra k
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  obtain ⟨m, M, η, j, hη, hη'⟩ := hg
  have hL (Y : Prestack k) : (toColours Y).IsEquivalence :=
    Operators.isEquivalence_underlyingToColours (sheafTensor _)
  have : (StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _)
      (underlyingPullback (forgetTuple X W (Labels.{u} (m + 1))))).IsRightAdjoint :=
    CoarseFunctor.isRightAdjoint_sheafPullback _ (isRightAdjoint_colourPullback
      (isCoCartesianFamily_moduleFamilyProj k) (isUniversallyLeftAdjointable_forgetTuple X W _))
  let adj := Adjunction.ofIsRightAdjoint (StableHomotopy.map (isStableCategory_qcoh _)
    (isStableCategory_qcoh _) (underlyingPullback (forgetTuple X W (Labels.{u} (m + 1)))))
  let U := (afterLabel X W m).obj (M.spreadColour (labelValues X V))
  let b := (toColours _).objObjPreimageIso U
  let b' := (toColours _).objObjPreimageIso (U ⊗
    (atLabel (⟨0⟩ : Labels.{u} (m + 1))).obj (E ⊗ (constantColour _).obj ℓ))
  obtain ⟨f, hf⟩ := (toColours _).map_surjective (b.hom ≫ M.commutator θ ≫ b'.inv)
  replace hf : (toColours _).map f ≫ b'.hom = b.hom ≫ M.commutator θ := by
    rw [hf, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have ν {Y Y' : Prestack k} (f : Y ⟶ Y') : Nonempty (toColours Y' ⋙ colourPullback f ≅
      StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _)
        (underlyingPullback f) ⋙ toColours Y) :=
    ⟨Operators.underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback f)⟩
  obtain ⟨ζ, ζ', hζ', hφ⟩ := exists_universal_integral (ν (forgetTuple X W _)).some
    (ν (restrictToTuple X W _)).some adj b b' hf
  obtain ⟨p, p', hp⟩ := exists_comp_commutator t hc hθ M hη hη' hζ' hφ
  obtain ⟨s⟩ := nonempty_shift_comp_toColours_iso hℓ (localSystems X W)
  obtain ⟨q, q', hq⟩ := exists_comp_eq_map s j hp
  refine comp_map_eq_zero_of_shift 2 (fun i a => ?_) a
  rw [← hq, e.map_comp, e.map_comp, ← Category.assoc a, ← Category.assoc (a ≫ _),
    hy M adj b b' hf i (a ≫ e.map q), Limits.zero_comp]

end SatakeTheory.MainEquivalence
