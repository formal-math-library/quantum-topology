import Canon.LanglandsStatement.SatakeFunctor.PuncturedDiscRing
import Canon.Lemmas.IntegralTransform.KernelMap.Basic
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PullbackColours
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.GluedShifts

/-!
# Maps from exterior products of crystals are local

Let `C` be a crystal on a scheme `Z`.  The exterior products of `C` with the crystals on a
separated quasi-compact scheme `T` have no maps to a crystal on `T × Z` if those with the crystals
on affine opens of `T` have none to its restrictions: crystals on two opens glue, and intersections
of affine opens are affine.

## Main definitions

* `SatakeTheory.MainEquivalence.exteriorColours`: exterior products of crystals on two schemes.
* `SatakeTheory.MainEquivalence.IsExteriorOrthogonal`: no exterior product with `C` has maps to a
  crystal along a map.

## Main results

* `SatakeTheory.MainEquivalence.subsingleton_hom_of_cover`: maps of crystals on covered schemes.
* `SatakeTheory.MainEquivalence.subsingleton_hom_of_affineOpens`: maps from exterior products.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry MonoidalCategory
  CartesianMonoidalCategory InfinityCat InfinityCat.Operators LanglandsSpectral
  LanglandsSpectral.RankOne
open DerivedGeometry.Prestack (schemeDeRham isStableCategory_qcoh pullbackColourMap)
open IntegralTransform.PushPull (isPullback_fst_whiskerRight)
open LanglandsStatement (testScheme)
open SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

/-- Products with an object keep pullbacks. -/
theorem isPullback_whiskerRight {𝒞 : Type*} [Category* 𝒞] [CartesianMonoidalCategory 𝒞]
    {P X Y S : 𝒞} {a : P ⟶ X} {b : P ⟶ Y} {i : X ⟶ S} {j : Y ⟶ S} (sq : IsPullback a b i j)
    (Z : 𝒞) : IsPullback (a ▷ Z) (b ▷ Z) (i ▷ Z) (j ▷ Z) :=
  .of_right (by simpa using (isPullback_fst_whiskerRight b Z).paste_horiz sq)
    (by rw [← comp_whiskerRight, sq.w, comp_whiskerRight]) (isPullback_fst_whiskerRight i Z)

variable {k : Type u} [Field k] [CharZero k]

section Prestacks

variable {X Y Z : Prestack k} {f : X ⟶ Y}

/-- Inverse images along a composite. -/
def colourPullbackIso {g : Y ⟶ Z} {h : X ⟶ Z} (w : f ≫ g = h) :
    colourPullback g ⋙ colourPullback f ≅ colourPullback h :=
  have := quasicategory_dgAlgebra k
  (pullbackColourMapOfEq (isCoCartesianFamily_moduleFamilyProj k) w).symm

/-- The sheaf of an inverse image. -/
def colourHoPullIso {M : StableHomotopy (isStableCategory_qcoh Y)} {A : sheafColours Y}
    {B : sheafColours X} (e : (toSheafColours Y).obj M ≅ A) (e' : (colourPullback f).obj A ≅ B) :
    (toSheafColours X).obj ((hoPull f).obj M) ≅ B :=
  have := quasicategory_dgAlgebra k
  (toColoursPull (isCoCartesianFamily_moduleFamilyProj k) f).app M ≪≫
    (colourPullback f).mapIso e ≪≫ e'

end Prestacks

section Cover

attribute [local instance] commShiftHoPull isTriangulated_hoPull

variable {W U₀ U₁ U₀₁ : Over (Spec (CommRingCat.of k))} {i : U₀ ⟶ W} {j : U₁ ⟶ W} {a : U₀₁ ⟶ U₀}
  {b : U₀₁ ⟶ U₁} [IsOpenImmersion i.left] [IsOpenImmersion j.left]

/-- **Maps of crystals vanish if they do on two open subschemes that cover** and maps from the
shifted crystal do on the intersection. -/
theorem subsingleton_hom_of_cover (sq : IsPullback a b i j)
    (hcov : ∀ x, x ∈ Set.range i.left ∨ x ∈ Set.range j.left)
    {M N : StableHomotopy (isStableCategory_qcoh (LanglandsStatement.schemeDeRham W))}
    (h₀ : Subsingleton ((hoPull (schemeDeRhamMap i)).obj M ⟶ (hoPull (schemeDeRhamMap i)).obj N))
    (h₁ : Subsingleton ((hoPull (schemeDeRhamMap j)).obj M ⟶ (hoPull (schemeDeRhamMap j)).obj N))
    (h₂ : Subsingleton ((hoPull (schemeDeRhamMap a)).obj
      ((hoPull (schemeDeRhamMap i)).obj (M⟦(1 : ℤ)⟧)) ⟶
        (hoPull (schemeDeRhamMap b)).obj ((hoPull (schemeDeRhamMap j)).obj N))) :
    Subsingleton (M ⟶ N) := by
  obtain ⟨P, -⟩ := exists_commutesWithShift sq hcov
  have h (f : M ⟶ N) : f = 0 := P.eq_zero_of_map_eq_zero f (h₀.elim _ _) (h₁.elim _ _)
    (Function.surjective_to_subsingleton _)
  exact ⟨fun f g => (h f).trans (h g).symm⟩

end Cover

variable {T V W Z : Over (Spec (CommRingCat.of k))}

/-- The exterior product of crystals on two schemes. -/
abbrev exteriorColours (N : sheafColours ((schemeDeRham k).obj T))
    (C : sheafColours ((schemeDeRham k).obj Z)) : sheafColours ((schemeDeRham k).obj (T ⊗ Z)) :=
  (colourPullback ((schemeDeRham k).map (snd T Z))).obj C ⊗
    (colourPullback ((schemeDeRham k).map (fst T Z))).obj N

/-- Inverse images of exterior products. -/
def exteriorPullbackIso (g : V ⟶ T) (N : sheafColours ((schemeDeRham k).obj T))
    (C : sheafColours ((schemeDeRham k).obj Z)) :
    (colourPullback ((schemeDeRham k).map (g ▷ Z))).obj (exteriorColours N C) ≅
      exteriorColours ((colourPullback ((schemeDeRham k).map g)).obj N) C :=
  (Functor.Monoidal.μIso _ _ _).symm ≪≫
    ((colourPullbackIso (by rw [← Functor.map_comp, whiskerRight_snd])).app C ⊗ᵢ
      ((colourPullbackIso (by
        rw [← Functor.map_comp, whiskerRight_fst, Functor.map_comp])).app N ≪≫
          (colourPullbackIso rfl).symm.app N))

section Shift

attribute [local instance] hasShiftColours commShiftLeftColours commShiftPullback

/-- Exterior products with a shifted crystal. -/
theorem exists_exterior_shift {N : sheafColours ((schemeDeRham k).obj T)}
    {C : sheafColours ((schemeDeRham k).obj Z)}
    {M : StableHomotopy (isStableCategory_qcoh ((schemeDeRham k).obj (T ⊗ Z)))}
    (e : (toSheafColours _).obj M ≅ exteriorColours N C) :
    ∃ N', Nonempty ((toSheafColours _).obj
      ((shiftFunctor (StableHomotopy (isStableCategory_qcoh _)) (1 : ℤ)).obj M) ≅
        exteriorColours N' C) := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  let F := pullbackColourMap hm ((schemeDeRham k).map (fst T Z)) ⋙
    tensorLeft ((pullbackColourMap hm ((schemeDeRham k).map (snd T Z))).obj C)
  let S := (chosenColours hm ((schemeDeRham k).obj (T ⊗ Z))).commShift
  exact ⟨(shiftFunctor (ColoursQCoh hm _) (1 : ℤ)).obj N, ⟨(S.commShiftIso 1).app M ≪≫
    (shiftFunctor (ColoursQCoh hm _) (1 : ℤ)).mapIso e ≪≫ ((F.commShiftIso (1 : ℤ)).app N).symm⟩⟩

end Shift

variable (C : sheafColours ((schemeDeRham k).obj Z))
  (G : sheafColours ((schemeDeRham k).obj (T ⊗ Z)))

/-- The exterior products with `C` have no maps to `G` along `b`. -/
def IsExteriorOrthogonal (b : V ⟶ T) : Prop :=
  ∀ N, Subsingleton (exteriorColours N C ⟶ (colourPullback ((schemeDeRham k).map (b ▷ Z))).obj G)

variable {C G}

namespace IsExteriorOrthogonal

/-- Maps of sheaves that correspond to an exterior product and to an inverse image. -/
theorem subsingleton {b : V ⟶ T} (h : IsExteriorOrthogonal C G b)
    {M N : StableHomotopy (isStableCategory_qcoh ((schemeDeRham k).obj (V ⊗ Z)))}
    {A : sheafColours ((schemeDeRham k).obj V)} (e : (toSheafColours _).obj M ≅ exteriorColours A C)
    (e' : (toSheafColours _).obj N ≅ (colourPullback ((schemeDeRham k).map (b ▷ Z))).obj G) :
    Subsingleton (M ⟶ N) := by
  have : (toSheafColours ((schemeDeRham k).obj (V ⊗ Z))).IsEquivalence :=
    isEquivalence_underlyingToColours (sheafTensor _)
  exact (Functor.FullyFaithful.ofFullyFaithful (toSheafColours _)).homEquiv.subsingleton_congr.2
    ((e.homCongr e').subsingleton_congr.2 (h A))

/-- **Orthogonality is local**: it holds if it does on two open subschemes that cover and on their
intersection. -/
theorem of_cover {U₀ U₁ U₀₁ : Over (Spec (CommRingCat.of k))} {i : U₀ ⟶ W} {j : U₁ ⟶ W}
    {a : U₀₁ ⟶ U₀} {b : U₀₁ ⟶ U₁} [IsOpenImmersion i.left] [IsOpenImmersion j.left]
    (sq : IsPullback a b i j) (hcov : ∀ x, x ∈ Set.range i.left ∨ x ∈ Set.range j.left) {f : W ⟶ T}
    (h₀ : IsExteriorOrthogonal C G (i ≫ f)) (h₁ : IsExteriorOrthogonal C G (j ≫ f))
    (h₂ : IsExteriorOrthogonal C G (a ≫ i ≫ f)) : IsExteriorOrthogonal C G f := by
  intro N
  have : (toSheafColours ((schemeDeRham k).obj (W ⊗ Z))).IsEquivalence :=
    isEquivalence_underlyingToColours (sheafTensor _)
  have hopen {U : Over (Spec (CommRingCat.of k))} (i : U ⟶ W) [IsOpenImmersion i.left] :
      IsOpenImmersion (i ▷ Z).left ∧ ∀ x, (fst W Z).left x ∈ Set.range i.left →
        x ∈ Set.range (i ▷ Z).left := by
    have sq := (isPullback_fst_whiskerRight i Z).map (Over.forget _)
    refine ⟨MorphismProperty.of_isPullback sq ‹_›, fun x ⟨y, hy⟩ => ?_⟩
    obtain ⟨z, -, hz⟩ := Scheme.exists_preimage_of_isPullback sq _ _ hy
    exact ⟨z, hz⟩
  have hi := (hopen i).1
  have hj := (hopen j).1
  let e := (toSheafColours ((schemeDeRham k).obj (W ⊗ Z))).objObjPreimageIso (exteriorColours N C)
  let e' := (toSheafColours ((schemeDeRham k).obj (W ⊗ Z))).objObjPreimageIso
    ((colourPullback ((schemeDeRham k).map (f ▷ Z))).obj G)
  obtain ⟨N', ⟨e₁⟩⟩ := exists_exterior_shift e
  have h₃ {V V' : Over (Spec (CommRingCat.of k))} {g : V ⟶ V'} {f : V' ⟶ T} {h : V ⟶ T}
      (w : g ≫ f = h) : (schemeDeRham k).map (g ▷ Z) ≫ (schemeDeRham k).map (f ▷ Z) =
        (schemeDeRham k).map (h ▷ Z) := by
    rw [← Functor.map_comp, ← comp_whiskerRight, w]
  refine (e.homCongr e').symm.subsingleton_congr.2
    ((Functor.FullyFaithful.ofFullyFaithful (toSheafColours _)).homEquiv.subsingleton_congr.1
      (subsingleton_hom_of_cover (isPullback_whiskerRight sq Z)
        (fun x => (hcov ((fst W Z).left x)).imp ((hopen i).2 x) ((hopen j).2 x)) ?_ ?_ ?_))
  · exact h₀.subsingleton (colourHoPullIso e (exteriorPullbackIso i N C))
      (colourHoPullIso e' ((colourPullbackIso (h₃ rfl)).app G))
  · exact h₁.subsingleton (colourHoPullIso e (exteriorPullbackIso j N C))
      (colourHoPullIso e' ((colourPullbackIso (h₃ rfl)).app G))
  · exact h₂.subsingleton
      (colourHoPullIso (colourHoPullIso e₁ (exteriorPullbackIso i N' C))
        (exteriorPullbackIso a _ C))
      (colourHoPullIso (colourHoPullIso e' ((colourPullbackIso (h₃ rfl)).app G))
        ((colourPullbackIso (h₃ (by rw [← sq.w_assoc]))).app G))

/-- Orthogonality along an isomorphism. -/
theorem subsingleton_of_isIso {f : V ⟶ T} [IsIso f] (h : IsExteriorOrthogonal C G f)
    (N : sheafColours ((schemeDeRham k).obj T)) : Subsingleton (exteriorColours N C ⟶ G) := by
  let F := colourPullback ((schemeDeRham k).map (f ▷ Z))
  obtain ⟨i, -⟩ := exists_colourPullback_id (φ := (schemeDeRham k).map (inv f ▷ Z))
    (ψ := (schemeDeRham k).map (f ▷ Z)) (by
      rw [← Functor.map_comp, ← comp_whiskerRight, IsIso.inv_hom_id, id_whiskerRight,
        CategoryTheory.Functor.map_id])
  have : F.Faithful := Functor.Faithful.of_comp_iso i
  refine ⟨fun g g' => F.map_injective ((cancel_epi (exteriorPullbackIso f N C).inv).1 ?_)⟩
  exact (h _).elim _ _

end IsExteriorOrthogonal

/-- **Maps from exterior products vanish if they do over affine opens** of a factor. -/
theorem subsingleton_hom_of_affineOpens [IsSeparated T.hom] [QuasiCompact T.hom]
    (h : ∀ (R : CommAlgCat.{u} k) (b : testScheme R ⟶ T) [IsOpenImmersion b.left]
      (N : sheafColours ((schemeDeRham k).obj (testScheme R))),
      Subsingleton (exteriorColours N C ⟶ (colourPullback ((schemeDeRham k).map (b ▷ Z))).obj G))
    (N : sheafColours ((schemeDeRham k).obj T)) : Subsingleton (exteriorColours N C ⟶ G) := by
  have : T.left.IsSeparated := ⟨by
    rw [← terminal.comp_from T.hom]
    infer_instance⟩
  have : CompactSpace T.left := QuasiCompact.compactSpace_of_compactSpace T.hom
  let B (U : T.left.Opens) : Over (Spec (CommRingCat.of k)) := Over.mk (U.ι ≫ T.hom)
  let b (U : T.left.Opens) : B U ⟶ T := Over.homMk U.ι
  let l {U V : T.left.Opens} (h : U ≤ V) : B U ⟶ B V :=
    Over.homMk (T.left.homOfLE h) (by simp [B])
  have hlb {U V : T.left.Opens} (h : U ≤ V) : l h ≫ b V = b U :=
    Over.OverMorphism.ext (T.left.homOfLE_ι h)
  have hl {U V : T.left.Opens} (h : U ≤ V) : IsOpenImmersion (l h).left :=
    inferInstanceAs (IsOpenImmersion (T.left.homOfLE h))
  have h₁ {U : T.left.Opens} (hU : IsAffineOpen U) : IsExteriorOrthogonal C G (b U) := by
    obtain ⟨⟨R⟩, ⟨e⟩⟩ := essImage_algSpec.2 (show IsAffine (B U).left from hU)
    have he : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
    have h₀ : IsExteriorOrthogonal C G (e.hom ≫ b U) :=
      have : IsOpenImmersion (e.hom ≫ b U).left :=
        inferInstanceAs (IsOpenImmersion (e.hom.left ≫ U.ι))
      h R (e.hom ≫ b U)
    exact .of_cover (IsKernelPair.id_of_mono e.hom) (fun x => .inl (e.hom.left.surjective x)) h₀ h₀
      (by rwa [Category.id_comp])
  have h₂ {U V : T.left.Opens} (hU : IsExteriorOrthogonal C G (b U))
      (hV : IsExteriorOrthogonal C G (b V)) (hUV : IsExteriorOrthogonal C G (b (U ⊓ V))) :
      IsExteriorOrthogonal C G (b (U ⊔ V)) := by
    refine .of_cover (i := l le_sup_left) (j := l le_sup_right) (a := l inf_le_left)
      (b := l inf_le_right) (.of_map (Over.forget _) ?_
        (isPullback_opens_inf_le le_sup_left le_sup_right)) (fun x => ?_) ?_ ?_ ?_
    · exact Over.OverMorphism.ext (by simp [l])
    · exact x.2.imp (fun h => ⟨⟨x.1, h⟩, Subtype.ext (T.left.homOfLE_apply le_sup_left _)⟩)
        fun h => ⟨⟨x.1, h⟩, Subtype.ext (T.left.homOfLE_apply le_sup_right _)⟩
    · rwa [hlb]
    · rwa [hlb]
    · rwa [hlb, hlb]
  have h₃ (S : T.left.Opens) (hS : IsCompact S.1) : ∀ V : T.left.Opens,
      (∀ U : T.left.affineOpens, IsAffineOpen (U.1 ⊓ V)) → IsExteriorOrthogonal C G (b (S ⊓ V)) :=
    compact_open_induction_on S hS (fun V _ => by
      rw [bot_inf_eq]
      exact h₁ (isAffineOpen_bot _)) fun S _ U hS V hV => by
        rw [inf_sup_right]
        refine h₂ (hS V hV) (h₁ (hV U)) ?_
        rw [← inf_inf_distrib_right, inf_assoc]
        exact hS _ fun U' => by
          rw [← inf_assoc]
          exact hV ⟨_, U'.2.inf U.2⟩
  have h₄ := h₃ ⊤ isCompact_univ ⊤ fun U => by
    rw [inf_top_eq]
    exact U.2
  rw [inf_top_eq] at h₄
  have : IsIso (b ⊤) :=
    have : IsIso ((Over.forget _).map (b ⊤)) := inferInstanceAs (IsIso T.left.topIso.hom)
    isIso_of_reflects_iso _ (Over.forget _)
  exact h₄.subsingleton_of_isIso N

end SatakeTheory.MainEquivalence

end
