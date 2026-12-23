import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.DualisableDetection
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.ColocalArrows
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.SquareClasses
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Dualisable sheaves detect isomorphisms on the spread prestack

Let `B` be a perfect stack and let `p` be the projection of the spread prestack `B_{X^J}` to the
tuples of points.  An arrow of sheaves on `B_{X^J}` is invertible if its tensor products with the
values of dualisable sheaves on `B` at the entries are colocal for `p^*`.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.CoarseFunctor.nonempty_exactPairing_spreadClass`: families of dual sheaves.
* `SatakeTheory.CoarseFunctor.isIso_of_isColocal_spread`: isomorphisms.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory SSet InfinityCat
  InfinityCat.Operators DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  LanglandsSpectral.RankOne LanglandsStatement AlgebraicGeometry SatakeTheory.Tori
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- Arrows that are colocal for a composite, read before a left adjoint. -/
theorem isColocal_comp_iff {C D D' : Type*} [Category* C] [Category* D] [Category* D'] {Φ : C ⥤ D}
    {T : D ⥤ D'} {R : D' ⥤ D} (adj : T ⊣ R) {V V' : D'} {v : V ⟶ V'} :
    IsColocal (Φ ⋙ T) v ↔ IsColocal Φ (R.map v) :=
  forall_congr' fun b => by
    rw [← Function.Bijective.of_comp_iff _ (adj.homEquiv (Φ.obj b) V).symm.bijective,
      ← (adj.homEquiv (Φ.obj b) V').bijective.of_comp_iff']
    exact Iff.of_eq (congrArg _ (funext fun d => by simp [Adjunction.homEquiv_naturality_right]))

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) {B : Prestack k}
  {J : Type u} [Fintype J]

/-- **Families of dual sheaves** give dual sheaves on the spread prestack. -/
theorem nonempty_exactPairing_spreadClass {x x' : J → sheafColours B}
    (hx : ∀ j, Nonempty (ExactPairing (x j) (x' j)))
    {Z Z' : sheafColours (spreadPrestack X B J)}
    (hZ : toSkeleton Z = spreadClass X fun j => toSkeleton (x j))
    (hZ' : toSkeleton Z' = spreadClass X fun j => toSkeleton (x' j)) :
    Nonempty (ExactPairing Z Z') := by
  classical
  suffices key : ∀ (s : Finset J) (Z Z' : sheafColours (spreadPrestack X B J)),
      toSkeleton Z = ∏ j ∈ s, pullbackClass (entryValue X B j) (toSkeleton (x j)) →
      toSkeleton Z' = ∏ j ∈ s, pullbackClass (entryValue X B j) (toSkeleton (x' j)) →
        Nonempty (ExactPairing Z Z') from key _ Z Z' hZ hZ'
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro Z Z' h h'
    obtain ⟨e⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 h
    obtain ⟨e'⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 h'
    exact ⟨@exactPairingCongr _ _ _ _ _ _ _ exactPairingUnit e e'⟩
  | insert j s hj ih =>
    intro Z Z' h h'
    obtain ⟨y, hy⟩ := exists_toSkeleton_eq fun _ : Unit =>
      ∏ j ∈ s, pullbackClass (entryValue X B j) (toSkeleton (x j))
    obtain ⟨y', hy'⟩ := exists_toSkeleton_eq fun _ : Unit =>
      ∏ j ∈ s, pullbackClass (entryValue X B j) (toSkeleton (x' j))
    let E := LanglandsSpectral.colourPullback (entryValue X B j)
    obtain ⟨e⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (h.trans (show _ = toSkeleton
        (y () ⊗ E.obj (x j)) by
      rw [Skeleton.toSkeleton_tensorObj, toSkeleton_colourPullback, hy, Finset.prod_insert hj,
        mul_comm (pullbackClass _ _)]))
    obtain ⟨e'⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (h'.trans (show _ = toSkeleton
        (E.obj (x' j) ⊗ y' ()) by
      rw [Skeleton.toSkeleton_tensorObj, toSkeleton_colourPullback, hy', Finset.prod_insert hj]))
    obtain ⟨_⟩ := hx j
    obtain ⟨_⟩ := ih _ _ (hy ()) (hy' ())
    let _ := Functor.Monoidal.mapExactPairing E (x j) (x' j)
    exact ⟨@exactPairingCongr _ _ _ _ _ _ _ ExactPairing.tensor e e'⟩

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftRightColours commShiftPullback

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- **Dualisable sheaves detect isomorphisms** on the spread prestack: an arrow is invertible if its
tensor products with them are colocal for the pullbacks of crystals. -/
theorem isIso_of_isColocal_spread [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
    (hB : IsPerfectArtinStack B) (hB' : IsDerivedStack B.obj)
    {V V' : ColoursQCoh hm (spreadPrestack X B J)} {v : V ⟶ V'}
    (h : ∀ x : J → ColoursQCoh hm B, (∀ j, ∃ A, Nonempty (ExactPairing (x j) A)) →
      ∀ O : ColoursQCoh hm (spreadPrestack X B J),
        toSkeleton O = spreadClass X (fun j => toSkeleton (x j)) →
          IsColocal (sheafPullback (spreadProj X B J) ⋙ hoToColours hm _) (v ▷ O)) : IsIso v := by
  obtain ⟨L, x, l₀, h₀, hx, hdet⟩ := exists_dualisable_family hB
  choose x' hx' using hx
  obtain ⟨O, hO⟩ : ∃ O : (J → L) → ColoursQCoh hm (spreadPrestack X B J), ∀ l, toSkeleton (O l) =
    spreadClass X fun i => toSkeleton (x (l i)) := exists_toSkeleton_eq _
  obtain ⟨O', hO'⟩ : ∃ O : (J → L) → ColoursQCoh hm (spreadPrestack X B J), ∀ l, toSkeleton (O l) =
    spreadClass X fun i => toSkeleton (x' (l i)) := exists_toSkeleton_eq _
  let p := pullbackColourMap hm (spreadProj X B J)
  let s := hoToColoursSquare hm (spreadProj X B J)
  -- the crystals, twisted by dualisable sheaves
  let G (i : (J → L) × ColoursQCoh hm (tuplesDeRham X J)) :=
    (p ⋙ MonoidalCategory.tensorRight (O i.1)).obj i.2
  have h₁ (i) (n : ℤ) : ∃ j, Nonempty (G j ≅ (G i)⟦n⟧) := by
    let a := (p.commShiftIso n).app i.2
    let b := ((MonoidalCategory.tensorRight (O i.1)).commShiftIso n).app (p.obj i.2)
    exact ⟨⟨i.1, i.2⟦n⟧⟩, ⟨(MonoidalCategory.tensorRight (O i.1)).mapIso a ≪≫ b⟩⟩
  have h₂ (Z) (hZ : ∀ i (φ : G i ⟶ Z), φ = 0) : IsZero Z := by
    let K := hoToColours hm (spreadPrestack X B J)
    have : K.IsEquivalence := isEquivalence_underlyingToColours _
    refine (isZero_obj_of_isEquivalence K (isZero_of_spreadFunctor X hB hB' (fun l => ⟨x' l, hx' l⟩)
      hdet h₀ (Z := K.objPreimage Z) fun l N => ⟨fun f g => K.map_injective ?_⟩)).of_iso
        (K.objObjPreimageIso Z).symm
    obtain ⟨i⟩ := nonempty_toSheafColours_comp_tensorRight_iso (O l)
    rw [hO] at i
    let e : (p ⋙ MonoidalCategory.tensorRight (O l)).obj ((hoToColours hm _).obj N) ≅
        K.obj ((spreadFunctor X fun i => toSkeleton (x (l i))).obj N) :=
      whiskerRightIso (s.app N).symm (O l) ≪≫ i.app _
    exact (cancel_epi e.hom).1 ((cancel_mono (K.objObjPreimageIso Z).hom).1
      ((hZ (l, _) _).trans (hZ (l, _) _).symm))
  have h₃ (i) : Function.Bijective fun γ : G i ⟶ V => γ ≫ v := by
    obtain ⟨_⟩ := nonempty_exactPairing_spreadClass X (fun j => hx' (i.1 j)) (hO i.1) (hO' i.1)
    have : (hoToColours hm (tuplesDeRham X J)).IsEquivalence := isEquivalence_underlyingToColours _
    have h := h _ (fun j => (hx' (i.1 j)).elim fun _ =>
      ⟨x (i.1 j), ⟨BraidedCategory.exactPairing_swap _ _⟩⟩) (O' i.1) (hO' i.1)
    exact (isColocal_comp_iff (tensorRightAdjunction (O i.1) (O' i.1))).2 ((isColocal_map_iff
      (E := hoToColours hm _) (E' := 𝟭 _) (Functor.rightUnitor _ ≪≫ s)).2 h) i.2
  exact Triangulated.isIso_of_bijective_of_detects G h₁ h₂ v h₃

end SatakeTheory.CoarseFunctor

end
