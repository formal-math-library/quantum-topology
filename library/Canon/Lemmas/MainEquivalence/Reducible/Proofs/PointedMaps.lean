import Canon.Lemmas.MainEquivalence.Reducible.Proofs.FullTuples
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.SystemColours

/-!
# Maps that are invertible at a point

The crystal of a word has a universal map to a crystal on all tuples of points.  So the maps from
the exterior products of a sheaf with this crystal only see the tuples that begin with the fixed
point `x`.

## Main results

* `SatakeTheory.MainEquivalence.PointedSpaces.Splitting.bijective_comp_of_isIso`: maps that are
  invertible at these tuples.
* `SatakeTheory.MainEquivalence.isIso_atPoint_map`: maps that are invertible at `x`.
-/

universe u

open CategoryTheory Function MonoidalCategory AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral SatakeTheory.CoarseFunctor
open MainEquivalence (LabelWord)
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.MainEquivalence

namespace PointedSpaces.Splitting

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {S : PointedSpaces X} {G : Prestack k} (s : S.Splitting G) {x : point k ⟶ schemeDeRham X}
  [∀ n, (colourPullback (prependPoint x n)).IsRightAdjoint] {𝒱 : Type*} (E : sheafColours G)
  {a : LabelWord x 𝒱}

/-- Maps from exterior products with universal crystals only see the tuples that begin with `x`. -/
theorem bijective_comp_of_isIso (hx : IsUniversallyLeftAdjointable (prependPoint x a.length))
    (hx' : SSet.leftFibrations (Hom.points (prependPoint x a.length)))
    {M N : sheafColours (S.space (a.length + 1))} (f : M ⟶ N)
    (hf : IsIso ((colourPullback (s.atPoint x a.length)).map f)) :
    Bijective fun r : s.fullProduct E a ⟶ M => r ≫ f := by
  let F := colourPullback (prod.map (𝟙 G) (𝟙 (pointTuples X a.length)))
  refine (Bijective.of_comp_iff' (s.bijective_restrictTo E hx hx' (M := N)) _).1 ?_
  exact (congrArg Bijective (funext fun r => (s.restrictTo_comp E r f).symm)).mp
    ((F.mapIso (@asIso _ _ _ _ _ hf)).homToEquiv.bijective.comp (s.bijective_restrictTo E hx hx'))

/-- The same for crystals beside sheaves. -/
theorem bijective_beside_comp_of_isIso (hx : IsUniversallyLeftAdjointable (prependPoint x a.length))
    (hx' : SSet.leftFibrations (Hom.points (prependPoint x a.length)))
    {M N : sheafColours (S.space (a.length + 1))} (f : M ⟶ N)
    (hf : IsIso ((colourPullback (s.atPoint x a.length)).map f)) :
    Bijective fun r : (colourPullback (S.tuple (a.length + 1))).obj (fullCrystal a) ⊗
      (S.pullSheaves (Fin.elim0 : Fin 0 → Fin (a.length + 1))).obj
        ((colourPullback (s.base 0)).obj E) ⟶ M => r ≫ f := by
  let i := β_ ((colourPullback (s.base (a.length + 1))).obj E)
    ((colourPullback (S.tuple (a.length + 1))).obj (fullCrystal a)) ≪≫ whiskerLeftIso _ (eqToIso
      (Functor.congr_obj (colourPullback_of_comp (s.relabel_base Fin.elim0)) E).symm)
  refine (Bijective.of_comp_iff' i.homFromEquiv.symm.bijective _).1 ?_
  exact (congrArg Bijective (funext fun r => (Category.assoc _ _ _))).mp
    ((s.bijective_comp_of_isIso E hx hx' f hf).comp i.homFromEquiv.symm.bijective)

end PointedSpaces.Splitting

section

variable {𝒮 𝒮' 𝒬 𝒬' : Type*} [Category* 𝒮] [Category* 𝒮'] [Category* 𝒬] [Category* 𝒬']
  [MonoidalCategory 𝒬] [MonoidalCategory 𝒬'] {R : 𝒮 ⥤ 𝒬} {F : 𝒬 ⥤ 𝒬'} [F.Monoidal] {s : 𝒮 ⥤ 𝒮'}
  {p : 𝒮' ⥤ 𝒬'}

private theorem isIso_map_whiskerLeft (h : R ⋙ F = s ⋙ p) {D D' : 𝒮} {f : D ⟶ D'}
    (hf : IsIso (s.map f)) (V : 𝒬) : IsIso (F.map (V ◁ R.map f)) := by
  have e : IsIso (F.map (R.map f)) := by
    have : IsIso ((s ⋙ p).map f) := inferInstanceAs (IsIso (p.map (s.map f)))
    rwa [← h] at this
  rw [Functor.Monoidal.map_whiskerLeft]
  infer_instance

end

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {B : Prestack k}
  {x : point k ⟶ schemeDeRham X}

/-- A map of sheaves that is invertible at `x` gives an invertible map at the tuples that begin with
`x`. -/
theorem isIso_atPoint_map {z : point k ⟶ tuplesDeRham X (Labels.{u} 0)}
    (hz : ∀ j, z ≫ Tori.entryPoint X j = x)
    {s : localSystems X B ⟶ localSystemsWithTuples X B (Labels.{u} 0)}
    (hs : s ≫ forgetTuple X B _ = 𝟙 _) (hs' : s ≫ prod.snd _ _ = toPoint _ ≫ z) {n : ℕ}
    {D D' : sheafColours (localSystemsWithTuples X B (Labels.{u} 0))} {f : D ⟶ D'}
    (hf : IsIso ((colourPullback s).map f))
    (V : sheafColours (localSystemsWithTuples X B (Labels.{u} n))) :
    IsIso ((colourPullback ((splitSystems X B).atPoint x n)).map
      (V ◁ ((systemSpaces X B).pullSheaves fun _ : Fin 1 => (0 : Fin (n + 1))).map f)) :=
  isIso_map_whiskerLeft ((colourPullback_of_comp (atPoint_comp_relabel hz hs hs' n)).trans
    (colourPullback_of_comp rfl).symm) hf V

end SatakeTheory.MainEquivalence

end
