import Canon.Lemmas.LanglandsStatement.Proofs.TuplesAdjointable
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.DiagonalLocus
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.SplitIntegrals
import Canon.Lemmas.MainEquivalence.Lines.Proofs.LineClassPullback
import Canon.Lemmas.MainEquivalence.LocallyClosed.Proofs.VanishingOff
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.LabelSquares
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.TuplePoint
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.SchemeDetermined

/-!
# The class of the diagonal of a curve, from a line

A line on the pairs of points of a curve that is trivial off the diagonal has a class that comes
from the diagonal.  If the class does not vanish on the pairs with some given second point, then it
is a class of the diagonal.

## Main results

* `SatakeTheory.MainEquivalence.exists_isDiagonalClass_of_line`
* `SatakeTheory.MainEquivalence.IsDiagonalClass.ne_zero`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry SSet InfinityCat InfinityCat.Operators
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RK1
  LanglandsStatement ClassicalLanglands
open SatakeTheory.Tori hiding unitSheaf
open DerivedGeometry.ClassicalPrestack (restrictPointsι)
open LanglandsTheory.Kashiwara (locusPoints locusPoints_of_hom)
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra preadditive_hoSheaves hasShift_hoSheaves
  additiveColours

variable {k : Type u} [Field k] [CharZero k]

section Transport

variable {Q Y Q₁ Y₁ : Prestack k} {s : Q ⟶ Y} {s₁ : Q₁ ⟶ Y₁} [IsIso s] [IsIso s₁] {φ : Q₁ ⟶ Q}
  {Δ : Y₁ ⟶ Y}

/-- Sheaves on an isomorphic prestack, as objects of the monoidal category. -/
abbrev transportColours (s : Q ⟶ Y) [IsIso s] : qcohHo.obj (Opposite.op Q) ⥤ sheafColours Y :=
  sheafPullback (inv s) ⋙ toSheafColours Y

instance : (transportColours s).IsEquivalence :=
  have := isEquivalence_sheafPullback_of_isIso (inv s)
  have : (toSheafColours Y).IsEquivalence := isEquivalence_underlyingToColours (sheafTensor Y)
  inferInstanceAs (sheafPullback (inv s) ⋙ toSheafColours Y).IsEquivalence

/-- Isomorphisms of prestacks are compatible with pullback. -/
def transportColoursPull (w : φ ≫ s = s₁ ≫ Δ) :
    transportColours s ⋙ colourPullback Δ ≅ sheafPullback φ ⋙ transportColours s₁ :=
  have w' : Δ ≫ inv s = inv s₁ ≫ φ := by
    rw [IsIso.comp_inv_eq, Category.assoc, w, IsIso.inv_hom_id_assoc]
  Functor.isoWhiskerLeft (sheafPullback (inv s))
      (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback Δ)) ≪≫
    Functor.isoWhiskerRight (eqToIso (sheafPullback_square w')) (toSheafColours Y₁)

/-- Sheaves whose maps are seen on a part. -/
theorem isUniversalArrowTo_transportColours (w : φ ≫ s = s₁ ≫ Δ) {N : qcohHo.obj (Opposite.op Q)}
    (hN : ∀ B, Function.Bijective ((sheafPullback φ).map : (N ⟶ B) → _)) :
    (colourPullback Δ).IsUniversalArrowTo
      (𝟙 ((colourPullback Δ).obj ((transportColours s).obj N))) := by
  have h := (Functor.IsUniversalArrowTo.precomp_iff ((transportColoursPull w).hom.app N) _).2
    ((Functor.IsUniversalArrowTo.map_equivalence_iff (transportColoursPull w).symm
      (𝟙 ((sheafPullback φ).obj N))).2 fun B => by simpa using hN B)
  simpa using h

/-- Isomorphisms on a part. -/
theorem isIso_map_transportColours (w : φ ≫ s = s₁ ≫ Δ) {M N : qcohHo.obj (Opposite.op Q)}
    {t : M ⟶ N} (h : IsIso ((sheafPullback φ).map t)) :
    IsIso ((colourPullback Δ).map ((transportColours s).map t)) :=
  (NatIso.isIso_map_iff (transportColoursPull w) t).2
    (inferInstanceAs (IsIso ((transportColours s₁).map ((sheafPullback φ).map t))))

/-- Maps that vanish on a part. -/
theorem map_eq_zero_of_transportColours (f : Q₁ ⟶ Q) {M N : qcohHo.obj (Opposite.op Q)} {t : M ⟶ N}
    (h : (colourPullback (f ≫ s)).map ((transportColours s).map t) = 0) :
    (hoPullback f).map t = 0 := by
  let _ : Preadditive (qcohHo.obj (Opposite.op Q₁)) := preadditive_hoSheaves Q₁
  let e := transportColoursPull (s₁ := 𝟙 Q₁) (Category.id_comp (f ≫ s)).symm
  have h' : e.hom.app M ≫ (transportColours (𝟙 Q₁)).map ((sheafPullback f).map t) = 0 :=
    (e.hom.naturality t).symm.trans ((congrArg (· ≫ _) h).trans Limits.zero_comp)
  exact (transportColours (𝟙 Q₁)).map_injective ((cancel_epi (e.hom.app M)).1 (h'.trans
    ((congrArg (_ ≫ ·) (Functor.map_zero _ _ _)).trans Limits.comp_zero).symm))

variable (s)

/-- The unit on an isomorphic prestack. -/
theorem nonempty_unit_iso_transportColours :
    Nonempty (𝟙_ _ ≅ (transportColours s).obj (unitSheaf Q)) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨u⟩ := CoarseFunctor.nonempty_toColours_unitObject_iso
    (isCoCartesianFamily_moduleFamilyProj k) Y
  exact ⟨u.symm ≪≫ (toSheafColours _).mapIso (eqToIso (hoPullback_obj_unitSheaf _).symm)⟩

/-- Constant sheaves on an isomorphic prestack. -/
theorem nonempty_transportColours_iso (L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})) :
    Nonempty ((transportColours s).obj ((hoPullback (toPoint Q)).obj L) ≅
      (constantColour Y).obj ((toSheafColours _).obj L)) :=
  ⟨(toSheafColours _).mapIso (eqToIso (hoPullback_obj_base (toPoint_ext _ _) L))⟩

end Transport

/-- Vanishing of inverse images of classes. -/
theorem pointClassPullback_eq_zero_iff {A B : Prestack k} (f : A ⟶ B)
    {L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})}
    {e : unitSheaf B ⟶ (hoPullback (toPoint B)).obj L} :
    pointClassPullback f e = 0 ↔ (hoPullback f).map e = 0 := by
  refine (eqToHom_comp_iff _ _ _).trans ((comp_eqToHom_iff _ _ _).trans ?_)
  rw [Limits.comp_zero, Limits.zero_comp]

variable {X : Over (Spec (CommRingCat.of k))}

omit [CharZero k] in
variable (X) in
/-- Pairs of points are pairs. -/
theorem isPullback_pairs : IsPullback (Hom.points (tuplesDiagonal X fun _ : Labels.{u} 0 =>
    (⟨0⟩ : Labels.{u} 1))) (Hom.points (tuplesDiagonal X fun _ : Labels.{u} 0 =>
      (⟨1⟩ : Labels.{u} 1))) (tuplesDeRham X _).proj (tuplesDeRham X _).proj :=
  CoarseFunctor.isPullback_tuplesDiagonal_of_bijective X
    ((Fintype.bijective_iff_surjective_and_card _).2 ⟨fun ⟨i⟩ => Fin.cases ⟨.inl ⟨0⟩, rfl⟩
      (fun j => ⟨.inr ⟨0⟩, by rw [Subsingleton.elim j 0]; rfl⟩) i, by simp⟩)

/-- **The class of the diagonal is not zero.** -/
theorem IsDiagonalClass.ne_zero [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
    {T : sheafColours (tuplesDeRham X (Labels.{u} 1))} {H ℓ : sheafColours (point k)}
    {τ : 𝟙_ _ ⟶ T} {χ : T ⟶ (constantColour _).obj ℓ}
    {h : 𝟙_ _ ⟶ (constantColour (tuplesDeRham X (Labels.{u} 0))).obj H} {c : ℓ ⟶ H}
    (hτ : IsDiagonalClass τ χ h c) {n : ℤ}
    (i : Nonempty (ℓ ≅ (toColours _).obj ((hoObj (structureSheaf (point k)) :
      StableHomotopy (isStableCategory_qcoh (point k)))⟦n⟧))) : τ ≠ 0 := by
  rintro rfl
  obtain ⟨i⟩ := i
  obtain ⟨x, hx, hx'⟩ := hτ.exists_integral
  have hA := isUniversallyLeftAdjointable_toPoint_tuplesDeRham X
    isUniversallyLeftAdjointable_projectiveLine (Labels.{u} 0)
  have := additive_colourPullback (tuplesDiagonal X fun _ : Labels.{u} 0 => (⟨1⟩ : Labels.{u} 1))
  obtain rfl : x = 0 := (existsUnique_integral_of_isPullback hA (isPullback_pairs X)
    hτ.isUniversalArrowTo 0).unique (hx'.trans Limits.zero_comp) (by simp)
  obtain ⟨ζ⟩ := nonempty_tuplePoint X (Labels.{u} 0)
  have := additive_colourPullback ζ
  have h₁ : Limits.IsZero ((constantColour (tuplesDeRham X (Labels.{u} 0))).obj ℓ) :=
    (Limits.IsZero.iff_id_eq_zero _).2 (hx.symm.trans Limits.comp_zero)
  have h₂ : Limits.IsZero ℓ := colourPullback_obj_eq_self (toPoint_ext (ζ ≫ toPoint _) (𝟙 _)) ℓ ▸
    (colourPullback ζ).map_isZero h₁
  have : (toColours (point k)).IsEquivalence := isEquivalence_underlyingToColours (sheafTensor _)
  have h₃ := Limits.IsZero.of_full_of_faithful_of_isZero (toColours (point k)) _ (h₂.of_iso i.symm)
  have h₄ := Limits.IsZero.of_full_of_faithful_of_isZero (shiftFunctor _ n) _ h₃
  exact id_unit_ne_zero_point k (h₄.eq_of_src _ _)

/-- **The class of the diagonal**, from a line that is trivial off the diagonal and whose class does
not vanish on the pairs with some given second point. -/
theorem exists_isDiagonalClass_of_line [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
    {ℓ : sheafColours (point k)}
    (i : Nonempty (ℓ ≅ (toColours _).obj ((hoObj (structureSheaf (point k)) :
      StableHomotopy (isStableCategory_qcoh (point k)))⟦(2 : ℤ)⟧)))
    (M : StackLine (pointsStack X (Labels.{u} 1)))
    (h₁ : Nonempty ((M.pullback (restrictPointsι _ (locusPoints (offDiagonal X))
      locusPoints_of_hom)).Iso (StackLine.trivial _)))
    {L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})} (iL : L ≅ (unitSheaf (point k))⟦(2 : ℤ)⟧)
    {c : unitSheaf (linePrestack k).deRham ⟶ (hoPullback (toPoint (linePrestack k).deRham)).obj L}
    (h₂ : ∃ z, (M.pullback (withSecond z)).lineClass c ≠ 0) :
    ∃ (T : sheafColours (tuplesDeRham X (Labels.{u} 1))) (τ : 𝟙_ _ ⟶ T) (χ : _)
      (H : sheafColours (point k)) (h : _) (c : ℓ ⟶ H), IsDiagonalClass τ χ h c := by
  have := IsSmoothProjectiveCurve.connectedSpace X.hom
  have := isIso_stackTuples X (Labels.{u} 0)
  have := isIso_stackTuples X (Labels.{u} 1)
  obtain ⟨i⟩ := i
  obtain ⟨z, h₂⟩ := h₂
  -- the class comes from the diagonal
  obtain ⟨N, τ, t, hD, hN, ht⟩ := exists_factor_of_map_eq_zero cutOut_offDiagonal
    coversLocus_diagonal (fun a b _ => bijective_doublePoints_map a b) (f := M.lineClass c)
      ((pointClassPullback_eq_zero_iff _).1 (by
        rw [← StackLine.lineClass_pullback, StackLine.lineClass_eq_of_iso c h₁.some,
          StackLine.lineClass_trivial c iL]))
  have w := pointsStackMap_stackTuples X fun _ : Labels.{u} 1 => (⟨0⟩ : Labels.{u} 0)
  let T := transportColours (stackTuples X (Labels.{u} 1))
  obtain ⟨u⟩ := nonempty_unit_iso_transportColours (stackTuples X (Labels.{u} 1))
  obtain ⟨v⟩ := nonempty_transportColours_iso (stackTuples X (Labels.{u} 1)) L
  let j : (constantColour _).obj ((toSheafColours _).obj L) ≅ (constantColour _).obj ℓ :=
    (constantColour (tuplesDeRham X (Labels.{u} 1))).mapIso ((toSheafColours _).mapIso iL ≪≫ i.symm)
  -- it is an integral
  obtain ⟨ζ, hζ⟩ := exists_withSecond_comp_eq z
  obtain ⟨H, h, c', hh, x, hc, hx⟩ := exists_split_integral (isDeterminedAt_tuplesDeRham ζ) i
    (isUniversallyLeftAdjointable_toPoint_tuplesDeRham X isUniversallyLeftAdjointable_projectiveLine
      (Labels.{u} 0)) (isPullback_pairs X) hζ
    (D := u.hom ≫ T.map (M.lineClass c) ≫ v.hom ≫ j.hom) fun h => h₂ (by
      rw [StackLine.lineClass_pullback, pointClassPullback_eq_zero_iff]
      refine map_eq_zero_of_transportColours (s := stackTuples X (Labels.{u} 1)) _ ?_
      rw [Functor.map_comp, Functor.map_comp] at h
      exact (cancel_mono _).1 (((cancel_epi _).1 (h.trans Limits.comp_zero.symm)).trans
        Limits.zero_comp.symm))
  refine ⟨_, u.hom ≫ T.map τ, T.map t ≫ v.hom ≫ j.hom, H, h, c',
    isUniversalArrowTo_transportColours w hN, ?_, hh, x, hc, hx.trans ?_⟩
  · have := isIso_map_transportColours w ht
    rw [Functor.map_comp]
    infer_instance
  · rw [show T.map (M.lineClass c) = T.map τ ≫ T.map t from hD ▸ T.map_comp τ t]
    simp

end SatakeTheory.MainEquivalence

end
