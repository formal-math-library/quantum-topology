import Canon.Lemmas.MainEquivalence.Deformations.Proofs.PullbackSquares
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.PartSquares
import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.UnitImages
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ChartCouniversal

/-!
# Restriction of functions, for structure sheaves

The functions on a prestack over `Y` are the sheaf on `Y` with the couniversal arrow from its
pullback to the structure sheaf.  Along affine maps they change base.  Restriction of functions is a
universal arrow for all such sheaves if it is one for the right adjoints of the monoidal pullbacks.

## Main results

* `SatakeTheory.MainEquivalence.IsDirectImage.pullImage_of_isAffineMorphism`: direct images along
  affine maps change base.
* `MainEquivalence.bijective_map_comp_pullFunctions`: so do functions.
* `MainEquivalence.exists_isUniversalArrowTo_unitSheaf`: restriction of functions.
-/

universe u

open CategoryTheory MonoidalCategory Opposite DerivedGeometry DerivedGeometry.Prestack
open LanglandsSpectral hiding unitSheaf
open SatakeTheory SatakeTheory.Tori SatakeTheory.MainEquivalence
open SatakeTheory.CoarseFunctor (couniversal_iff_of_equivalences keepsCounits_of_isIso_exchangeMap)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {P B Y Z : Prestack k} {a : Y ⟶ P} {p : P ⟶ B}
  {b : Y ⟶ Z} {f : Z ⟶ B} (w : a ≫ p = b ≫ f)

/-- **Direct images along affine maps change base.** -/
theorem IsDirectImage.pullImage_of_isAffineMorphism (hp : SSet.leftFibrations (Hom.points p))
    (ha : IsAffineMorphism (Hom.points p))
    (hsq : IsPullback (Hom.points a) (Hom.points b) (Hom.points p) (Hom.points f))
    {M : sheafColours B} {R : sheafColours P} {e : (colourPullback p).obj M ⟶ R}
    (he : IsDirectImage p e) : IsDirectImage b (MainEquivalence.pullImage w e) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨Γ, adj, -⟩ := exists_iso_tensorRight_of_affine hm p hp ha
  obtain ⟨Γ', adj', -⟩ := exists_iso_tensorRight_of_affine hm b
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) hsq hp)
    (ha.of_isPullback_over hp B.property (by rw [Hom.points_proj f]; exact Z.property) hsq)
  have h := keepsCounits_of_isIso_exchangeMap (θ := (pullbackSquare hm w).symm) adj adj'
    (isIso_exchangeMap_pullbackSquare hm hp ha hsq adj adj' R) e he
  obtain ⟨_, h'⟩ := pullbackSquare_hom_app hm w M
  rw [Iso.symm_inv, h'] at h
  exact h

end SatakeTheory.MainEquivalence

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- The image of an arrow in a strict square, and its image under another functor. -/
theorem map_acrossSquare {𝓨 𝓨' 𝓨₁ 𝓨₁' 𝓣 : Type*} [Category* 𝓨] [Category* 𝓨'] [Category* 𝓨₁]
    [Category* 𝓨₁'] [Category* 𝓣] {F : 𝓨 ⥤ 𝓨'} {F₁ : 𝓨₁ ⥤ 𝓨₁'} {T : 𝓨 ⥤ 𝓨₁} {T' : 𝓨' ⥤ 𝓨₁'}
    (e : F ⋙ T' = T ⋙ F₁) {C : 𝓨₁' ⥤ 𝓣} {U : 𝓨' ⥤ 𝓣} (hU : U = T' ⋙ C) {A : 𝓨₁ ⥤ 𝓣}
    (hA : A = F₁ ⋙ C) (e' : F ⋙ U = T ⋙ A) {c : 𝓨} {V : 𝓨'} (w : F.obj c ⟶ V) {V₁ : 𝓨₁'}
    (v : T'.obj V = V₁) {V₂ : 𝓣} (v' : C.obj V₁ = V₂) (v₂ : U.obj V = V₂)
    (h : A.obj (T.obj c) = C.obj (F₁.obj (T.obj c))) :
    eqToHom h ≫ C.map (acrossSquare e v w) ≫ eqToHom v' = acrossSquare e' v₂ w := by
  subst hU hA
  simp [acrossSquare, eqToHom_map]

section

variable {U V : Prestack k} (φ : U ⟶ V)

/-- Monoidal pullbacks and pullbacks agree on sheaves. -/
theorem colourPullback_toSheafColours_obj (M : qcohHo.obj (op V)) :
    (colourPullback φ).obj ((toSheafColours V).obj M) =
      (toSheafColours U).obj ((sheafPullback φ).obj M) :=
  rfl

/-- Monoidal pullbacks and pullbacks agree on maps of sheaves. -/
theorem colourPullback_toSheafColours_map {M N : qcohHo.obj (op V)} (f : M ⟶ N) :
    (colourPullback φ).map ((toSheafColours V).map f) =
      eqToHom (colourPullback_toSheafColours_obj φ M) ≫
        (toSheafColours U).map ((sheafPullback φ).map f) ≫
          eqToHom (colourPullback_toSheafColours_obj φ N).symm := by
  rw [colourPullback_map_toSheafColours]
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Couniversal arrows are direct images of monoidal homotopy categories. -/
theorem isDirectImage_toSheafColours_iff {M : qcohHo.obj (op V)} {N : qcohHo.obj (op U)}
    (a : (sheafPullback φ).obj M ⟶ N) :
    IsDirectImage φ (eqToHom (colourPullback_toSheafColours_obj φ M) ≫ (toSheafColours U).map a) ↔
      ∀ L, Function.Bijective fun f : L ⟶ M => (sheafPullback φ).map f ≫ a :=
  have := InfinityCat.Operators.isEquivalence_underlyingToColours (sheafTensor U)
  have := InfinityCat.Operators.isEquivalence_underlyingToColours (sheafTensor V)
  couniversal_iff_of_equivalences (InfinityCat.Operators.underlyingToColoursIso
    (isSymmetricMonoidalFunctor_pullback φ)) a

end

section

variable {Y Y' Z Z' : Prestack k} {f : Y' ⟶ Y} {a : Z' ⟶ Z} {u : Z' ⟶ Y'} {v : Z ⟶ Y}
  {b : qcohHo.obj (op Y)} {β : (sheafPullback f).obj b ⟶ unitSheaf Y'}

/-- The restriction of a pullback of an arrow to the structure sheaf. -/
theorem map_pullFunctions {T : Prestack k} {c : T ⟶ Z'} {u' : T ⟶ Y'} {a' : T ⟶ Z} (hu : c ≫ u = u')
    (ha : c ≫ a = a') (w : u ≫ f = a ≫ v) (w' : u' ≫ f = a' ≫ v)
    (h : (sheafPullback a').obj ((sheafPullback v).obj b) =
      (sheafPullback c).obj ((sheafPullback a).obj ((sheafPullback v).obj b))) :
    eqToHom h ≫ (sheafPullback c).map (pullFunctions w β) ≫ eqToHom (sheafPullback_unitSheaf c) =
      pullFunctions w' β := by
  have h₀ {A' A B' B : Prestack k} {a : A' ⟶ A} {b : B' ⟶ B} {r' : B' ⟶ A'} {r : B ⟶ A}
      (e : r' ≫ a = b ≫ r) {c : qcohHo.obj (op A)} (w : (sheafPullback a).obj c ⟶ unitSheaf A') :
      pullFunctions e w = acrossSquare (sheafPullback_square e) (sheafPullback_unitSheaf r') w := by
    rw [pullFunctions, acrossSquare]
  rw [h₀, h₀]
  have h₁ : sheafPullback u' = sheafPullback u ⋙ sheafPullback c := by
    rw [← hu]
    exact sheafPullback_comp c u
  have h₂ : sheafPullback a' = sheafPullback a ⋙ sheafPullback c := by
    rw [← ha]
    exact sheafPullback_comp c a
  exact map_acrossSquare (sheafPullback_square w) h₁ h₂ (sheafPullback_square w') β _ _ _ h

/-- The pullback of an arrow to the structure sheaf, in monoidal homotopy categories. -/
theorem pullImage_toSheafColours (w : u ≫ f = a ≫ v)
    (e : (colourPullback u).obj ((toSheafColours Y').obj (unitSheaf Y')) =
      (toSheafColours Z').obj (unitSheaf Z')) :
    (colourPullback a).map (eqToHom (colourPullback_toSheafColours_obj v b).symm) ≫
      pullImage w (eqToHom (colourPullback_toSheafColours_obj f b) ≫
        (toSheafColours Y').map β) ≫ eqToHom e =
      eqToHom (colourPullback_toSheafColours_obj a _) ≫
        (toSheafColours Z').map (pullFunctions w β) := by
  have h₁ : (colourPullback u).map (eqToHom (colourPullback_toSheafColours_obj f b) ≫
      (toSheafColours Y').map β) = eqToHom ((congrArg (colourPullback u).obj
        (colourPullback_toSheafColours_obj f b)).trans (colourPullback_toSheafColours_obj u _)) ≫
          (toSheafColours Z').map ((sheafPullback u).map β) ≫
            eqToHom (colourPullback_toSheafColours_obj u _).symm := by
    rw [Functor.map_comp, eqToHom_map, colourPullback_toSheafColours_map, eqToHom_trans_assoc]
  have h₂ : (toSheafColours Z').map (pullFunctions w β) = eqToHom (congrArg
      (toSheafColours Z').obj (Functor.congr_obj (sheafPullback_square w) b).symm) ≫
        (toSheafColours Z').map ((sheafPullback u).map β) ≫
          eqToHom (congrArg (toSheafColours Z').obj (sheafPullback_unitSheaf u)) := by
    rw [pullFunctions, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  rw [h₂, pullImage, h₁, eqToHom_map]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- **Functions along an affine map** change base. -/
theorem bijective_map_comp_pullFunctions (hf : SSet.leftFibrations (Hom.points f))
    (ha : IsAffineMorphism (Hom.points f)) (w : u ≫ f = a ≫ v)
    (sq : IsPullback (Hom.points u) (Hom.points a) (Hom.points f) (Hom.points v))
    (hβ : ∀ N, Function.Bijective fun x : N ⟶ b => (sheafPullback f).map x ≫ β) (N) :
    Function.Bijective fun x : N ⟶ (sheafPullback v).obj b =>
      (sheafPullback a).map x ≫ pullFunctions w β := by
  have h := ((isDirectImage_toSheafColours_iff f β).2 hβ).pullImage_of_isAffineMorphism w hf ha sq
  have e : (colourPullback u).obj ((toSheafColours Y').obj (unitSheaf Y')) =
      (toSheafColours Z').obj (unitSheaf Z') :=
    (colourPullback_toSheafColours_obj u _).trans (congrArg _ (sheafPullback_unitSheaf u))
  refine (isDirectImage_toSheafColours_iff a _).1 (fun N => ?_) N
  refine Eq.mp (congrArg Function.Bijective (funext fun x => ?_))
    ((eqToIso e).homToEquiv.bijective.comp
      ((h N).comp (eqToIso (colourPullback_toSheafColours_obj v b).symm).homToEquiv.bijective))
  rw [← pullImage_toSheafColours w e]
  simp

end

section

variable {S S' Y Y' Z : Prestack k} {p : S' ⟶ S} {p' : Y' ⟶ Y} {π : Y ⟶ S} {g : Y' ⟶ S'}
  (w : p' ≫ π = g ≫ p) {r : Z ⟶ S'} {c : Y' ⟶ Z} (hc : c ≫ r = g)

/-- **Restriction of functions as a universal arrow**, for structure sheaves. -/
theorem exists_isUniversalArrowTo_unitSheaf [(colourPullback p').Full]
    [(colourPullback p').Faithful] {R} (adj : colourPullback r ⊣ R) {Q}
    (adjq : colourPullback π ⊣ Q) {e : R.obj (𝟙_ _) ⟶ (colourPullback p).obj (Q.obj (𝟙_ _))}
    (he : (colourPullback p).IsUniversalArrowTo e)
    (H : (colourPullback g).map e ≫ pullImage w (adjq.counit.app (𝟙_ _)) ≫
        Functor.OplaxMonoidal.η (colourPullback p') =
      restrictImage hc (adj.counit.app (𝟙_ _)) ≫ Functor.OplaxMonoidal.η (colourPullback c))
    {B : qcohHo.obj (op S')} {β : (sheafPullback r).obj B ⟶ unitSheaf Z}
    (hβ : ∀ N, Function.Bijective fun x : N ⟶ B => (sheafPullback r).map x ≫ β)
    {C : qcohHo.obj (op S)} {α : (sheafPullback π).obj C ⟶ unitSheaf Y}
    (hα : ∀ N, Function.Bijective fun x : N ⟶ C => (sheafPullback π).map x ≫ α) :
    ∃ (h : _) (η : B ⟶ (sheafPullback p).obj C), (sheafPullback p).IsUniversalArrowTo η ∧
      (sheafPullback g).map η ≫ pullFunctions w α =
        eqToHom h ≫ (sheafPullback c).map β ≫ eqToHom (sheafPullback_unitSheaf c) := by
  obtain ⟨t⟩ : Nonempty ((toSheafColours Z).obj (unitSheaf Z) ≅ 𝟙_ _) :=
    CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (sheafClass_structureSheaf Z)
  have hT (Y : Prestack k) : (toSheafColours Y).IsEquivalence :=
    InfinityCat.Operators.isEquivalence_underlyingToColours _
  have := hT S'
  have := hT Y'
  have hκ {U V : Prestack k} (φ : U ⟶ V) (M : qcohHo.obj (op V)) :=
    colourPullback_toSheafColours_obj φ M
  have h : (colourPullback p').obj ((toSheafColours Y).obj (unitSheaf Y)) =
      (colourPullback c).obj ((toSheafColours Z).obj (unitSheaf Z)) :=
    (hκ p' _).trans ((congrArg (toSheafColours Y').obj ((sheafPullback_unitSheaf p').trans
      (sheafPullback_unitSheaf c).symm)).trans (hκ c _).symm)
  obtain ⟨e₁, he₁, H₁⟩ := exists_isUniversalArrowTo_directImages w hc
    (isDirectImage_counit adj _) (isDirectImage_counit adjq _) he
    ((Functor.Monoidal.εIso (colourPullback p')).symm ≪≫
      Functor.Monoidal.εIso (colourPullback c))
    (by simpa using congrArg (· ≫ Functor.LaxMonoidal.ε (colourPullback c)) H)
    ((isDirectImage_toSheafColours_iff r β).2 hβ) ((isDirectImage_toSheafColours_iff π α).2 hα)
    t.symm (eqToIso h)
  obtain ⟨η, hη⟩ := (toSheafColours S').map_surjective (e₁ ≫ eqToHom (hκ p C))
  have hη' : e₁ = (toSheafColours S').map η ≫ eqToHom (hκ p C).symm := by simp [hη]
  have h₀ : (sheafPullback g).obj B = (sheafPullback c).obj ((sheafPullback r).obj B) := by
    subst hc
    exact Functor.congr_obj (sheafPullback_comp c r) B
  refine ⟨h₀, η, (isUniversalArrowTo_colourPullback_iff p η).1 ((congrArg _ hη').mp he₁),
    (toSheafColours Y').map_injective ?_⟩
  simp only [hη', colourPullback_toSheafColours_map, pullImage, restrictImage, Functor.map_comp,
    eqToHom_map, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToIso.hom] at H₁
  rw [← cancel_epi (eqToHom (hκ g B)), ← cancel_mono (eqToHom ((congrArg (toSheafColours Y').obj
    (sheafPullback_unitSheaf c).symm).trans (hκ c _).symm))]
  simp only [Functor.map_comp, eqToHom_map, pullFunctions, Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc]
  exact H₁

/-- **Restriction of functions as a universal arrow**, for the base change of an affine map. -/
theorem exists_isUniversalArrowTo_pullFunctions [(colourPullback p').Full]
    [(colourPullback p').Faithful] {R} (adj : colourPullback r ⊣ R) {Q}
    (adjq : colourPullback π ⊣ Q) {e : R.obj (𝟙_ _) ⟶ (colourPullback p).obj (Q.obj (𝟙_ _))}
    (he : (colourPullback p).IsUniversalArrowTo e)
    (H : (colourPullback g).map e ≫ pullImage w (adjq.counit.app (𝟙_ _)) ≫
        Functor.OplaxMonoidal.η (colourPullback p') =
      restrictImage hc (adj.counit.app (𝟙_ _)) ≫ Functor.OplaxMonoidal.η (colourPullback c))
    {V V' : Prestack k} {f : V' ⟶ V} (hf : SSet.leftFibrations (Hom.points f))
    (ha : IsAffineMorphism (Hom.points f)) {u : Z ⟶ V'} {v : S' ⟶ V}
    (sq : IsPullback (Hom.points u) (Hom.points r) (Hom.points f) (Hom.points v)) {u' : Y' ⟶ V'}
    (hu : c ≫ u = u') (w' : u' ≫ f = g ≫ v) {b : qcohHo.obj (op V)}
    {β : (sheafPullback f).obj b ⟶ unitSheaf V'}
    (hβ : ∀ N, Function.Bijective fun x : N ⟶ b => (sheafPullback f).map x ≫ β)
    {C : qcohHo.obj (op S)} {α : (sheafPullback π).obj C ⟶ unitSheaf Y}
    (hα : ∀ N, Function.Bijective fun x : N ⟶ C => (sheafPullback π).map x ≫ α) :
    ∃ η : (sheafPullback v).obj b ⟶ (sheafPullback p).obj C,
      (sheafPullback p).IsUniversalArrowTo η ∧
        (sheafPullback g).map η ≫ pullFunctions w α = pullFunctions w' β := by
  have hw : u ≫ f = r ≫ v := prestackHom_ext sq.w
  obtain ⟨h, η, hη, h'⟩ := exists_isUniversalArrowTo_unitSheaf w hc adj adjq he H
    (bijective_map_comp_pullFunctions hf ha hw sq hβ) hα
  exact ⟨η, hη, h'.trans (map_pullFunctions hu hc hw w' h)⟩

end

end MainEquivalence

end
