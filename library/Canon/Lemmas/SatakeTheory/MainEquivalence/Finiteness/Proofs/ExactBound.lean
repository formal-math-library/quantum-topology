import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.CompactColours
import Canon.Lemmas.SatakeTheory.MainEquivalence.Finiteness.AdjointValues
import Canon.Lemmas.SatakeTheory.MainEquivalence.Finiteness.Proofs.ConnectiveBound

/-!
# Bounds of exact functors at connective sheaves

Let finitely many affine maps generate the sheaves on a prestack.  If an exact functor takes the
direct images of connective sheaves to degrees below one bound, then it does so for all connective
sheaves.

## Main result

* `SatakeTheory.exists_forall_le_of_isGenerating`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial SSet InfinityCat DerivedGeometry
open DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne Triangulated
open SatakeTheory.CoarseFunctor

namespace SatakeTheory

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Y : Prestack k} {ι : Type} [Finite ι]
  {U : ι → Prestack k} {p : ∀ i, U i ⟶ Y}

/-- **A bound of an exact functor at connective sheaves.** -/
theorem exists_forall_le_of_isGenerating (hp : IsGenerating hm p)
    (hl : ∀ i, leftFibrations (Hom.points (p i))) (ha : ∀ i, IsAffineMorphism (Hom.points (p i)))
    {D : Type*} [Category* D] [Preadditive D] [Limits.HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D] {s : TStructure D}
    {e : StableHomotopy (isStableCategory_qcoh Y) ⥤ D} [e.CommShift ℤ] [e.IsTriangulated] {d : ℤ}
    (he : ∀ i {E : StableHomotopy (isStableCategory_qcoh Y)}
      {N : StableHomotopy (isStableCategory_qcoh (U i))} (ε : (hoPull (p i)).obj E ⟶ N),
      connectiveHo (U i) N → (∀ Z, Function.Bijective fun g : Z ⟶ E => (hoPull (p i)).map g ≫ ε) →
        s.le d (e.obj E)) :
    ∃ b : ℤ, ∀ M, connectiveHo Y M → s.le b (e.obj M) := by
  choose S adj hS using fun i => exists_affineProjection hm (p i) (hl i) (ha i)
  have hgen : GeneratesUnit fun i => (S i).obj (𝟙_ _) := by
    obtain ⟨S', adj', h⟩ := hp.exists_generatesUnit hl ha
    exact fun Q hQ h' =>
      have := hQ.isStableUnderRetracts
      h Q hQ fun i => Q.prop_of_iso (((adj i).rightAdjointUniq (adj' i)).app _) (h' i)
  obtain ⟨n, hn⟩ := hgen.exists_killedComposites_eq_zero adj hS
  have := isTriangulatedColours hm Y
  obtain ⟨m, h⟩ := exists_forall_prop_shift adj (P := connectiveColours hm Y)
    (fun N => connectiveColours_shift) (fun i N hN => connectiveColours_affinePushforward (hl i)
      (ha i) (adj i) (connectiveColours_pullback _ hN)) hn
  obtain ⟨_, _⟩ := exists_isTriangulated_inv_toColours (hm := hm) (Y := Y)
  let F := (toColours hm Y).inv ⋙ e
  have hle {X : ColoursQCoh hm Y} (hX : ∀ (Z : D) (f : F.obj X ⟶ Z), s.IsGE Z (d + 1) → f = 0) :
      s.le d (F.obj X) := ((s.isLE_iff_orthogonal d (d + 1) rfl _).2 hX).le
  have h₀ : ((s.le d).inverseImage F).ContainsZero :=
    ⟨_, Limits.isZero_zero _, hle fun _ _ _ => (F.map_isZero (Limits.isZero_zero _)).eq_of_src _ _⟩
  have h₂ : ((s.le d).inverseImage F).IsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ =>
    (s.isLE₂ _ (F.map_distinguished T hT) d ⟨h₁⟩ ⟨h₃⟩).le
  have hr : ((s.le d).inverseImage F).IsStableUnderRetracts := ⟨fun {X X'} r hX => by
    have : s.IsLE (F.obj X') d := ⟨hX⟩
    refine hle fun Z f hZ => ?_
    rw [← Category.id_comp f, ← (r.map F).retract, Category.assoc,
      s.zero ((r.map F).r ≫ f) d (d + 1), Limits.comp_zero]⟩
  refine ⟨d + m, fun M hM => ?_⟩
  have h₃ := h ((s.le d).inverseImage F) (fun X hX => ?_) (fun i X hX => ?_)
    ((toColours hm Y).obj M) (connectiveColours_toColours_iff.2 hM)
  · have h₄ : s.IsLE ((F.obj ((toColours hm Y).obj M))⟦(m : ℤ)⟧) d :=
      ⟨(s.le d).prop_of_iso ((F.commShiftIso (m : ℤ)).app _) h₃⟩
    have h₅ := s.isLE_of_shift (F.obj ((toColours hm Y).obj M)) (d + m) m d
    exact (s.le (d + m)).prop_of_iso
      (e.mapIso ((toColours hm Y).asEquivalence.unitIso.app M).symm) h₅.le
  · have h₄ : s.IsLE (F.obj X) d := ⟨hX⟩
    have h₅ := s.isLE_shift (F.obj X) d 1 (d - 1)
    have h₆ := s.isLE_of_le ((F.obj X)⟦(1 : ℤ)⟧) (d - 1) d
    exact (s.le d).prop_of_iso ((F.commShiftIso (1 : ℤ)).app X).symm h₆.le
  · let N : StableHomotopy (isStableCategory_qcoh (U i)) :=
      (toColours hm (U i)).inv.obj ((pullbackColourMap hm (p i)).obj X)
    let a := hoPullAdjunction (adj i)
    have h₄ := he i (a.counit.app N) (connectiveColours_pullback (p i) hX) fun Z =>
      (congrArg Function.Bijective (funext fun f => a.homEquiv_counit Z N f)).mp
        (a.homEquiv Z N).symm.bijective
    exact (s.le d).prop_of_iso (F.mapIso ((S i).mapIso
      ((toColours hm (U i)).asEquivalence.counitIso.app _))) h₄

end SatakeTheory
