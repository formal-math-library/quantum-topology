import Canon.Lemmas.MainEquivalence.CompactValues.CompactRetract
import Canon.Lemmas.MainEquivalence.CompactValues.IteratedFibre
import Canon.Lemmas.MainEquivalence.CompactValues.RelativeAdjoint
import Canon.Lemmas.MainEquivalence.TStructure.ExactTruncation
import Canon.Lemmas.MainEquivalence.TStructure.StableTruncations
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.RepresentedMaps

/-!
# Retracts of values over an open part

Let `P` be pullback of crystals to a tower of bundles over a stack, and let `j` be restriction to
the part of the tower over an open part of the stack.  Then the values of `P ⋙ j` have universal
arrows to those of iterated fibres of the truncations to the open part.  So an object is a retract
of the value of a compact object if it is one of the value of such a truncation, as soon as
endomorphisms of positive degree are nilpotent and truncations of compact objects restrict to
compact objects.

## Main results

* `SatakeTheory.MainEquivalence.exists_isUniversalArrowTo_truncLE`: the universal arrows.
* `SatakeTheory.MainEquivalence.exists_compact_retract_of_truncLE`: the conclusion about retracts.
-/

universe w v v' v₁ v₂ u u' u₁ u₂

open CategoryTheory Limits Pretriangulated Triangulated Triangulated.CompactThick

namespace SatakeTheory.MainEquivalence

section

variable {C E E' : Type*} [Category* C] [Category* E] [Category* E'] [Preadditive C]
  [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [Preadditive E] [HasZeroObject E] [HasShift E ℤ]
  [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E] [Preadditive E'] [HasZeroObject E']
  [HasShift E' ℤ] [∀ n : ℤ, (shiftFunctor E' n).Additive] [Pretriangulated E']
  {τ : TStructure C} (hτ : ∀ n, τ.ge n = τ.ge 0)
  {l : List ℤ} {P : C ⥤ E} [P.CommShift ℤ] [P.IsTriangulated] (hP : HasIteratedFibres P l)
  {j : E ⥤ E'} [j.CommShift ℤ] [j.IsTriangulated] {r : E' ⥤ E} (adj : j ⊣ r) [r.Full] [r.Faithful]
  (h₀ : ∀ X, τ.ge 0 X → IsZero (j.obj (P.obj X)))
  (h₁ : ∀ X, τ.le 0 X → j.kernel.leftOrthogonal (P.obj X))

include adj h₁ in
omit [P.CommShift ℤ] [P.IsTriangulated] in
/-- Universal arrows out of the values of objects that an open part sees restrict to universal
arrows there. -/
theorem isUniversalArrowTo_map_of_le {X Y : C} (hX : τ.le 0 X) {η : P.obj X ⟶ P.obj Y}
    (hη : P.IsUniversalArrowTo η) :
    (P ⋙ j).IsUniversalArrowTo (j.map η : (P ⋙ j).obj X ⟶ (P ⋙ j).obj Y) := fun W =>
  (funext fun φ => j.map_comp η (P.map φ) : j.map ∘ (fun φ => η ≫ P.map φ) = _) ▸
    (bijective_map_of_leftOrthogonal adj (h₁ _ hX) (P.obj W)).comp (hη W)

include hτ hP adj h₀ h₁ in
/-- **Universal arrows over an open part**: their targets are iterated fibres of the truncations. -/
theorem exists_isUniversalArrowTo_truncLE (X : C) :
    ∃ (Y : C) (η : (P ⋙ j).obj X ⟶ (P ⋙ j).obj Y), (P ⋙ j).IsUniversalArrowTo η ∧
      IsIteratedFibre ((τ.truncLE 0).obj X) l Y := by
  obtain ⟨Y, η, hη, hY⟩ := hP ((τ.truncLE 0).obj X)
  have hi : IsIso ((P ⋙ j).map ((τ.truncLEι 0).app X)) :=
    (Triangle.isZero₃_iff_isIso₁ _ ((P ⋙ j).map_distinguished _
      (τ.triangleLEGE_distinguished 0 1 rfl X))).1
      (h₀ _ (hτ 1 ▸ (τ.isGE_truncGE_obj X 1 1 le_rfl).ge))
  exact ⟨Y, inv ((P ⋙ j).map ((τ.truncLEι 0).app X)) ≫ j.map η,
    (Functor.IsUniversalArrowTo.precomp_iff _ _).2
      (isUniversalArrowTo_map_of_le adj h₁ (τ.isLE_truncLE_obj X 0 0 le_rfl).le hη), hY⟩

variable [IsTriangulated C]

include hτ hP adj h₁ in
/-- **What is built from its universal arrow is so over an open part.** -/
theorem prop_truncLE_of_isUniversalArrowTo {R Y : C} {η : P.obj R ⟶ P.obj Y}
    (hη : P.IsUniversalArrowTo η)
    (hR : ∀ Q : ObjectProperty C, Q.IsTriangulated → Q.IsStableUnderRetracts → Q Y → Q R)
    {Y' : C} {η' : (P ⋙ j).obj ((τ.truncLE 0).obj R) ⟶ (P ⋙ j).obj Y'}
    (hη' : (P ⋙ j).IsUniversalArrowTo η') (Q : ObjectProperty C) [Q.IsTriangulated]
    [Q.IsStableUnderRetracts] (hQ : Q Y') : Q ((τ.truncLE 0).obj R) := by
  refine prop_truncLE_of_forall hτ hR Q ?_
  obtain ⟨Y₁, η₁, hη₁, hY₁⟩ := hP ((τ.truncLE 0).obj R)
  obtain ⟨Y₂, η₂, hη₂, hY₂⟩ := hP ((τ.truncGE 1).obj R)
  have := isTriangulated_le_zero hτ
  have := isTriangulated_ge_zero hτ
  have hle : τ.le 0 Y₁ := hY₁.prop _ (τ.isLE_truncLE_obj R 0 0 le_rfl).le
  have hge : τ.ge 0 Y₂ := hY₂.prop _ (hτ 1 ▸ (τ.isGE_truncGE_obj R 1 1 le_rfl).ge)
  have hT := τ.triangleLEGE_distinguished 0 1 rfl R
  obtain ⟨a, ha⟩ : ∃ a : Y₁ ⟶ Y, η₁ ≫ P.map a = P.map ((τ.truncLEι 0).app R) ≫ η := (hη₁ Y).2 _
  obtain ⟨Y₃, b, δ, hY₃⟩ := distinguished_cocone_triangle a
  obtain ⟨η₃, hb, hδ⟩ := complete_distinguished_triangle_morphism _ _ (P.map_distinguished _ hT)
    (P.map_distinguished _ hY₃) η₁ η ha.symm
  have hη₃ : P.IsUniversalArrowTo η₃ :=
    P.bijective_comp_map_obj₃ (P.map_distinguished _ hT) hY₃ hη₁ hη ha.symm hb hδ
  obtain ⟨e₃⟩ := CoarseFunctor.nonempty_iso_of_isUniversalArrowTo (Iso.refl _) hη₂ hη₃
  obtain ⟨e, -⟩ := τ.triangle_iso_exists hY₃ (τ.triangleLEGE_distinguished 0 1 rfl Y) (Iso.refl Y)
    0 1 ⟨hle⟩ ⟨hτ 1 ▸ (τ.ge 0).prop_of_iso e₃ hge⟩ (τ.isLE_truncLE_obj Y 0 0 le_rfl)
    (τ.isGE_truncGE_obj Y 1 1 le_rfl)
  obtain ⟨e'⟩ := CoarseFunctor.nonempty_iso_of_isUniversalArrowTo (Iso.refl _) hη'
    (isUniversalArrowTo_map_of_le adj h₁ (τ.isLE_truncLE_obj R 0 0 le_rfl).le hη₁)
  exact Q.prop_of_iso (e' ≪≫ Triangle.π₁.mapIso e) hQ

end

section

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  [HasCoproducts.{w} C] [LocallySmall.{w} C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [HasCoproducts.{w} D]
  {E : Type u₁} [Category.{v₁} E] [Preadditive E] [HasZeroObject E] [HasShift E ℤ]
  [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]
  {E' : Type u₂} [Category.{v₂} E'] [Preadditive E'] [HasZeroObject E'] [HasShift E' ℤ]
  [∀ n : ℤ, (shiftFunctor E' n).Additive] [Pretriangulated E'] [HasCoproducts.{w} E']
  {ι : Type w} {G : ι → C} (s : TStructure C) (t : TStructure D)
  (hG : ∀ i, factorsFiniteSums.{w} C (G i))
  (hgen : ∀ X, (∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ X), f = 0) → IsZero X)
  {τ : TStructure C} (hτ : ∀ n, τ.ge n = τ.ge 0)
  (hs : ∀ n : ℤ, ∃ m : ℤ, ∀ X, s.ge n X → s.ge m ((τ.truncLE 0).obj X))
  {l : List ℤ} (hl : ∀ m ∈ l, 0 < m) {P : C ⥤ E} [P.CommShift ℤ] [P.IsTriangulated]
  (hP : HasIteratedFibres P l) {j : E ⥤ E'} [j.CommShift ℤ] [j.IsTriangulated]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) (P ⋙ j)]
  {r : E' ⥤ E} (adj : j ⊣ r) [r.Full] [r.Faithful]
  (h₀ : ∀ X, τ.ge 0 X → IsZero (j.obj (P.obj X)))
  (h₁ : ∀ X, τ.le 0 X → j.kernel.leftOrthogonal (P.obj X))
  (hK : ∀ K, factorsFiniteSums.{w} C K → ∀ b : ℤ,
    factorsFiniteSums.{w} E' ((P ⋙ j).obj ((s.truncGE b).obj K)))

include hG hgen hτ hs hl hP adj h₀ h₁ hK in
/-- **A retract of the value of a truncation to an open part** is a retract of the value of a
compact object, if the object has nilpotent endomorphisms of positive degree. -/
theorem exists_compact_retract_of_truncLE (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) F]
    (hfull : ∀ K K', factorsFiniteSums.{w} C K → factorsFiniteSums.{w} C K' →
      Function.Surjective (F.map : (K ⟶ K') → _))
    {S : ObjectProperty D} [S.IsTriangulated] [S.IsClosedUnderIsomorphisms]
    (hFS : ∀ K, factorsFiniteSums.{w} C K → S (F.obj K))
    (hS : ∀ M, S M → ∀ a : ℤ, ∃ (P N : D) (p : P ⟶ M) (q : M ⟶ N) (δ : N ⟶ P⟦(1 : ℤ)⟧),
      Triangle.mk p q δ ∈ distTriang D ∧ factorsFiniteSums.{w} D P ∧ t.le a N)
    (hF : ∀ n : ℤ, ∃ m : ℤ, ∀ X, s.ge n X → t.ge m (F.obj X)) {R : C} {b : ℤ} (hR : s.ge b R)
    {T : ObjectProperty C} [T.IsTriangulated] [T.IsClosedUnderIsomorphisms]
    (hT : ∀ Z, T Z → ∀ m, 0 < m → ∀ φ : ShiftedHom Z Z m, ∃ n, shiftedPow φ n = 0) (hTR : T R)
    {M : D} (hM : S M) (ρ : Retract M (F.obj ((τ.truncLE 0).obj R))) :
    ∃ K, factorsFiniteSums.{w} C K ∧ Nonempty (Retract M (F.obj K)) := by
  have h := exists_isUniversalArrowTo_truncLE hτ hP adj h₀ h₁
  obtain ⟨B, _, η, _, _, hη⟩ := exists_functor_of_universalArrows.{w} (P ⋙ j) fun X =>
    ⟨_, _, (h X).choose_spec.choose_spec.1⟩
  obtain ⟨a, ha⟩ := hs b
  obtain ⟨a', ha'⟩ := hs a
  obtain ⟨c, hc⟩ := exists_ge_of_isIteratedFibre s l a'
  obtain ⟨d, hd⟩ := hF c
  obtain ⟨Y, ζ, hζ, hY⟩ := hP R
  refine exists_compact_retract s t hG hgen F hfull hFS hS B (b := a) (r := d)
    (fun K hK' => factorsFiniteSums_of_isUniversalArrowTo _ (hη _) (hK K hK' a)) (fun X hX => ?_)
    (ha R hR) (fun Q _ _ hQ => prop_truncLE_of_isUniversalArrowTo hτ hP adj h₁ hζ
      (fun Q _ _ => hY.prop_of_nilpotent hl T hT hTR Q) (hη _) Q hQ) hM ρ
  obtain ⟨Z, θ, hθ, hZ⟩ := h X
  obtain ⟨e⟩ := CoarseFunctor.nonempty_iso_of_isUniversalArrowTo (Iso.refl _) hθ (hη X)
  exact (t.ge d).prop_of_iso (F.mapIso e) (hd Z (hc hZ (ha' X hX)))

end

end SatakeTheory.MainEquivalence
