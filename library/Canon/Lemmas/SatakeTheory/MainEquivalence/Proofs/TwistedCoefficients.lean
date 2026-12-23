import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.PairCoefficients
import Canon.Lemmas.SatakeTheory.TorusTorsors.PairTwists
import Canon.Lemmas.SatakeTheory.TorusTorsors.TwistExistence

/-!
# Coefficients of twists

If every dominant cocharacter twists coefficients through the action of a representation, then the
coefficients of a crystal for the twists of a pair without zeros are coefficients of other crystals
for this pair.

## Main definition and result

* `SatakeTheory.MainEquivalence.HasShifts`: enough representations twist coefficients.
* `SatakeTheory.MainEquivalence.exists_forall_hasCoefficient_of_isTwist`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory CartesianMonoidalCategory
  ClassicalLanglands HopfAlgebra LanglandsStatement DerivedGeometry InfinityCat SSet
  DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor LanglandsSpectral SatakeTheory.Tori
  Triangulated
open DerivedGeometry.Prestack (QCoh)
open LanglandsTheory.RanTuples (Labels)

/-- Retracts of objects without maps. -/
theorem CategoryTheory.Triangulated.NoMaps.of_retract_right {C : Type*} [Category* C]
    [Preadditive C] [HasShift C ℤ] {y M N : C} {m : ℤ} (h : NoMaps y N m) (r : Retract M N) : NoMaps y M m :=
  fun f => by
    have h₁ : f = (f ≫ r.i⟦m⟧' ) ≫ r.r⟦m⟧' := by
      rw [Category.assoc, ← Functor.map_comp, r.retract, CategoryTheory.Functor.map_id,
        Category.comp_id]
    rw [h₁, h (f ≫ r.i⟦m⟧' ), zero_comp]

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  {U₀ U₁ : X.left.Opens} {r : Γ(Scheme.canonicalBundle X.hom, U₀ ⊓ U₁) → k}
  {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}

/-- A crystal has the coefficients of its retracts. -/
theorem LanglandsStatement.CharacterPair.HasCoefficient.of_retract {w : CharacterPair P X}
    {M M' : HoHalfTwisted L} {n : ℤ} (h : w.HasCoefficient r e M n) (i : Retract M M') :
    w.HasCoefficient r e M' n :=
  fun coeff hc h' => h coeff hc (h'.of_retract_right (i.map _))

namespace SatakeTheory.MainEquivalence

variable (P η b r e) in
/-- For every dominant cocharacter there are two representations that twist coefficients: the first
one by this cocharacter, and all crystals are retracts of their values under both. -/
def HasShifts : Prop :=
  ∀ ⦃l : Λ →+ ℤ⦄, P.IsDominant l → ∃ (l' : Λ →+ ℤ) (O O' : RepresentationSheaf X η),
    P.IsDominant l' ∧ ShiftsCoefficients P η b r e O l ∧ ShiftsCoefficients P η b r e O' l' ∧
      ∀ p (M : HoHalfTwisted L), Nonempty (Retract M ((representationActions η b p O).obj
        ((representationActions η b p O').obj M)))

/-- **Coefficients for twists of a pair without zeros** are coefficients of other crystals for this
pair. -/
theorem exists_forall_hasCoefficient_of_isTwist (h : HasShifts P η b r e)
    {C : ObjectProperty (HoHalfTwisted L)}
    (hC : ∀ M, C M → ∀ p O, C ((representationActions η b p O).obj M)) {w₀ w : CharacterPair P X}
    (hw₀ : ∀ x, w₀.IsRegularAt x) {E : (testScheme (.of k k) ⟶ X) →₀ (Λ →+ ℤ)}
    (hE : ∀ p, P.IsDominant (E p)) (hw : w₀.IsTwist w (-E)) :
    ∃ V : HoHalfTwisted L → HoHalfTwisted L, (∀ N, C N → C (V N)) ∧
      ∀ N m, w.HasCoefficient r e N m → w₀.HasCoefficient r e (V N) m := by
  induction E using Finsupp.induction generalizing w with
  | zero =>
    have := infinite_curvePoint X
    obtain ⟨p⟩ := Infinite.nonempty (testScheme (.of k k) ⟶ X)
    obtain ⟨l', O, O', -, hO, -⟩ := h (l := 0) fun _ _ => le_rfl
    exact ⟨(representationActions η b (fun _ => p) O).obj, fun N hN => hC N hN _ _,
      fun N m h => (hO p w₀ w (hw₀ _) (by rwa [Finsupp.single_zero]) N m).2 h⟩
  | single_add p l E hp hl ih =>
    have hE' : ∀ q, P.IsDominant (E q) := fun q => by
      obtain rfl | h := eq_or_ne p q
      · rw [Finsupp.notMem_support_iff.1 hp]
        exact fun _ _ => le_rfl
      · have := hE q
        rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne' h, zero_add] at this
    have hl' : P.IsDominant l := by
      have := hE p
      rwa [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.1 hp,
        add_zero] at this
    obtain ⟨w₁, hw₁⟩ := w₀.exists_isTwist hE'
    obtain ⟨V, hV, hV'⟩ := ih hE' hw₁
    have h₁ := hw₁.symm.trans hw
    rw [neg_neg, neg_add, add_comm, neg_add_cancel_right] at h₁
    have hp' : w₁.IsRegularAt (p.left (IsLocalRing.closedPoint k)) := hw₁.isRegularAt (by
      rw [Finsupp.neg_apply, Finsupp.notMem_support_iff.1 hp, neg_zero]) (hw₀ _)
    obtain ⟨l', O, O', -, hO, -⟩ := h hl'
    exact ⟨fun N => V ((representationActions η b (fun _ => p) O).obj N),
      fun N hN => hV _ (hC N hN _ _), fun N m h => hV' _ _ ((hO p w₁ w hp' h₁ N m).2 h)⟩

end SatakeTheory.MainEquivalence

end
