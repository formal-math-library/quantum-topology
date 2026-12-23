import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.AffinePowers
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ProductForms

/-!
# Maps from exterior products over a power of a curve

Let `S` be an affine prestack.  On a product of affine opens of a power of a scheme the maps from an
exterior product of forms are finite sums of products of forms with sections of a sheaf on `S`.

## Main results

* `SatakeTheory.CoarseFunctor.exists_sum_exteriorForm_powerOpen`: the maps.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Simplicial SSet DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.Tori
  Functor.LaxMonoidal Functor.OplaxMonoidal
open LanglandsTheory.CrystalPoint (openDeRham schemePrestack)

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] preadditiveColours

section Forms

variable {I : Type*} {𝒜 : I → Type*} [∀ i, Category* (𝒜 i)] {D : Type*} [Category* D]
  [MonoidalCategory D] {F : ∀ i, 𝒜 i ⥤ D} {C C' : ∀ i, 𝒜 i}

/-- Products of forms are natural in the factors. -/
private theorem map_exteriorForm (e : C ⟶ C') (s : ∀ i, (F i).obj (C' i) ⟶ 𝟙_ D) (l : List I) :
    (exteriorProduct F l).map e ≫ exteriorForm s l =
      exteriorForm (fun i => (F i).map (e i) ≫ s i) l := by
  induction l with
  | nil => exact Category.comp_id _
  | cons i l ih =>
    change ((F i).map (e i) ⊗ₘ (exteriorProduct F l).map e) ≫
      (s i ⊗ₘ exteriorForm s l) ≫ (λ_ _).hom = _
    rw [tensorHom_comp_tensorHom_assoc, ih]
    rfl

/-- Sums of products of forms after isomorphisms of the factors. -/
private theorem eq_sum_exteriorForm [Preadditive D] (e : ∀ i, C i ≅ C' i) {l : List I} {A : D}
    {ψ : (exteriorProduct F l).obj C' ⟶ A} {m : ℕ} {s : Fin m → ∀ i, (F i).obj (C i) ⟶ 𝟙_ D}
    {r : Fin m → (𝟙_ D ⟶ A)} (h : (exteriorProduct F l).map (fun i => (e i).hom) ≫ ψ =
      ∑ j, exteriorForm (s j) l ≫ r j) :
    ψ = ∑ j, exteriorForm (fun i => (F i).map (e i).inv ≫ s j i) l ≫ r j := by
  have h₁ : (exteriorProduct F l).map (fun i => (e i).inv) ≫
      (exteriorProduct F l).map (fun i => (e i).hom) = 𝟙 _ :=
    ((exteriorProduct F l).map_comp _ _).symm.trans ((congrArg _ (funext fun i =>
      (e i).inv_hom_id)).trans ((exteriorProduct F l).map_id C'))
  rw [← Category.id_comp ψ, ← h₁, Category.assoc, h, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Category.assoc, map_exteriorForm]

end Forms

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {B S : Prestack k} {w : (dgPoints S : SSet.{u + 1}) _⦋0⦌} (hw : IsStronglyInitial w) {b : ℕ}
  {U : Fin (b + 1) → X.left.Opens} {O O' : ColoursQCoh hm B} [ExactPairing O O']
  (hO : toSkeleton O ∈ connectiveClasses B) (hO' : toSkeleton O' ∈ connectiveClasses B)
  {t : ∀ a, prod S (schemePrestack (openOver (U a))).deRham ⟶ B}
  {P : ColoursQCoh hm (schemePrestack X).deRham}
  (hP : ∀ a, ∃ (Y : Prestack k) (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    (d : Y ⟶ (schemePrestack (openOver (U a))).deRham)
    (u : 𝟙_ _ ⟶ (pullbackColourMap hm d).obj ((pullbackColourMap hm (openDeRham (U a))).obj P)),
    IsStronglyInitial y ∧ IsUniversallyLeftAdjointable d ∧ leftFibrations (Hom.points d) ∧
      (pullbackColourMap hm d).IsUniversalArrowTo u)
  {q : ∀ a, (schemePrestack (openOver (powerOpen U))).deRham ⟶
    (schemePrestack (openOver (U a))).deRham}
  (hq : ∀ a, q a ≫ openDeRham (U a) = powerChart U ≫ tupleEntry a) {N : ColoursQCoh hm S}
  (hN : toSkeleton N ∈ connectiveClasses S)

include hw hO hO' hP hq hN

/-- **Maps from exterior products over a power** are finite sums of products of forms. -/
theorem exists_sum_exteriorForm_powerOpen
    (ψ : (exteriorProduct (fun a => pullbackColourMap hm (prod.map (𝟙 S) (q a)))
      (List.finRange (b + 1))).obj (fun a => (pullbackColourMap hm (t a)).obj O ⊗
        (pullbackColourMap hm (prod.snd S _ ≫ openDeRham (U a))).obj P) ⟶
          (pullbackColourMap hm (prod.fst S _)).obj N) :
    ∃ (m : ℕ) (φ : Fin m → ∀ a, (pullbackColourMap hm (t a)).obj O ⊗
        (pullbackColourMap hm (prod.snd S _ ≫ openDeRham (U a))).obj P ⟶ 𝟙_ _)
      (x : Fin m → (𝟙_ _ ⟶ N)), ψ = ∑ j, exteriorForm (fun a =>
        (pullbackColourMap hm (prod.map (𝟙 S) (q a))).map (φ j a) ≫ η _) (List.finRange (b + 1)) ≫
          ε (pullbackColourMap hm (prod.fst S _)) ≫
            (pullbackColourMap hm (prod.fst S _)).map (x j) := by
  obtain ⟨p, hp, ⟨hZ⟩⟩ := exists_isLimit_powerOpen U
  obtain rfl : q = fun a => (schemeDeRham k).map (p a) := funext fun a => by
    have := LanglandsTheory.CrystalPoint.mono_schemePoints_openι (U a)
    have : Mono (Hom.points (openDeRham (U a))) :=
      mono_points_functorDeRham ((Scheme.schemePoints (CommRingCat.of k)).map (openι (U a)))
    have : Mono (openDeRham (U a)) :=
      (ObjectProperty.ι _ ⋙ Over.forget _).mono_of_mono_map this
    refine (cancel_mono (openDeRham (U a))).1 ((hq a).trans ?_)
    refine Eq.symm (((schemeDeRham k).map_comp _ _).symm.trans ((congrArg _ (hp a)).trans
      (((schemeDeRham k).map_comp _ _).trans ?_)))
    exact (congrArg (openDeRham (powerOpen U) ≫ ·)
      (Iso.inv_hom_id_assoc (tuplesPowerIso X _) _)).symm.trans (Category.assoc _ _ _).symm
  choose Y y d u hy hd hd' hu using hP
  let i a : (pullbackColourMap hm (t a)).obj O ⊗
      (pullbackColourMap hm (prod.snd S _)).obj ((pullbackColourMap hm (openDeRham (U a))).obj P) ≅
        (pullbackColourMap hm (t a)).obj O ⊗
          (pullbackColourMap hm (prod.snd S _ ≫ openDeRham (U a))).obj P :=
    whiskerLeftIso _ ((pullbackColourMapComp hm (prod.snd S _) (openDeRham (U a))).app P)
  let E (K : ColoursQCoh hm B) a :
      ColoursQCoh hm (prod S ((schemeDeRham k).obj (openOver (U a)))) :=
    (pullbackColourMap hm (t a)).obj K
  let _ a : ExactPairing (E O a) (E O' a) :=
    Functor.Monoidal.mapExactPairing (pullbackColourMap hm (t a)) O O'
  have hE {K : ColoursQCoh hm B} (hK : toSkeleton K ∈ connectiveClasses _) a :
      toSkeleton ((pullbackColourMap hm (t a)).obj K) ∈ connectiveClasses _ :=
    toSkeleton_pullbackColourMap hm (t a) K ▸ pullbackClass_mem_connectiveClasses (t a) hK
  obtain ⟨m, g, x, h⟩ := exists_sum_exteriorForm (E := E O) (E' := E O') hw hd hd' hy hu (hE hO)
    (hE hO') hN hZ (List.nodup_finRange _) List.mem_finRange
      ((exteriorProduct _ _).map (fun a => (i a).hom) ≫ ψ)
  exact ⟨m, fun j a => (i a).inv ≫ g j a, x, (eq_sum_exteriorForm i h).trans
    (Finset.sum_congr rfl fun j _ => congrArg (exteriorForm · _ ≫ _)
      (funext fun a => (Functor.map_comp_assoc _ _ _ _).symm))⟩

end SatakeTheory.CoarseFunctor

end
