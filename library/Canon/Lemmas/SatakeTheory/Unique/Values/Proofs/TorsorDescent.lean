import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.ConnectedPullback
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.ContractedElements
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.ChartMaps
import Canon.Lemmas.SatakeTheory.Unique.Values.ConnectedPowers

/-!
# Descent of maps of crystals along torsors

Let the points of a connected algebra that contracts to a smooth one act simply transitively on the
elements of a functor on the points of a prestack in groupoids, and let elements exist smooth
locally.  Then maps from a crystal to another one are the maps of their pullbacks to the elements,
if these pullbacks are connective and coconnective.

## Main results

* `SatakeTheory.isHomotopyEquivalence_dmodPullback_elementsProj`: the points with a point of an
  algebra;
* `SatakeTheory.bijective_hoPullback_of_torsor`: the descent.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat Limits AlgebraicGeometry
open DerivedGeometry DerivedGeometry.ClassicalPrestack DerivedGeometry.Prestack
open LanglandsSpectral (coyonedaIsoSchemePoints)
open LanglandsTheory (dmodPullback_comp_eq)

noncomputable section

namespace SatakeTheory

/-- A morphism has one image under two functors with a common retraction that agree on its ends, if
one of them is full there. -/
theorem arrowMk_map_eq_of_retract {A B : Type*} [Category* A] [Category* B] {G H : A ⥤ B}
    {D : B ⥤ A} (hG : G ⋙ D = 𝟭 A) (hH : H ⋙ D = 𝟭 A) {x y : A} (hx : G.obj x = H.obj x)
    (hy : G.obj y = H.obj y) (h : Function.Surjective (G.map : (x ⟶ y) → _)) (φ : x ⟶ y) :
    Arrow.mk (G.map φ) = Arrow.mk (H.map φ) := by
  obtain ⟨ψ, hψ⟩ := h (eqToHom hx ≫ H.map φ ≫ eqToHom hy.symm)
  have e : Arrow.mk (G.map ψ) = Arrow.mk (H.map φ) := by
    rw [hψ]
    exact Arrow.mk_eq_mk_iff _ _ |>.2 ⟨hx, hy, rfl⟩
  have e' : Arrow.mk ((G ⋙ D).map ψ) = Arrow.mk ((H ⋙ D).map φ) := congrArg D.mapArrow.obj e
  rw [hG, hH] at e'
  obtain rfl : ψ = φ := Arrow.mk_injective _ _ e'
  exact e

/-- A functor is surjective on morphisms if its composite with a faithful one is. -/
theorem surjective_map_of_comp {A B C : Type*} [Category* A] [Category* B] [Category* C]
    {T : A ⥤ C} {G : A ⥤ B} {H : B ⥤ C} [H.Faithful] (e : T = G ⋙ H) {x y : A}
    (h : Function.Surjective (T.map : (x ⟶ y) → _)) :
    Function.Surjective (G.map : (x ⟶ y) → _) := fun ψ => by
  subst e
  obtain ⟨φ, hφ⟩ := h (H.map ψ)
  exact ⟨φ, H.map_injective hφ⟩

section Translates

variable {k : Type u} [CommRing k] {P : ClassicalPrestack k} {F G : P.obj ⥤ Type u} {m : ℕ}
  (τ : ∀ b : P.obj, F.obj b → G.obj b → Fin m → F.obj b)
  (hτ : ∀ {b c : P.obj} (f : b ⟶ c) (s : F.obj b) (g : G.obj b) (j : Fin m),
    F.map f (τ b s g j) = τ c (F.map f s) (G.map f g) j)

/-- An element together with a tuple of translates. -/
def translates : (elementsPrestack (elementsPrestack P F) (CategoryOfElements.π F ⋙ G)
    ).toBasedCategory ⥤ᵇ (elementsPrestack P (families F (Fin (m + 1)))).toBasedCategory where
  obj x := ⟨x.1.1, Fin.cons x.1.2 (τ x.1.1 x.1.2 x.2)⟩
  map {x y} f := ⟨f.1.1, funext fun i => Fin.cases f.1.2 (fun j =>
    (hτ f.1.1 x.1.2 x.2 j).trans (congrArg₂ (τ y.1.1 · · j) f.1.2 f.2)) i⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  w := rfl

/-- Families are elements with translates, if the tuples of translates are parametrised. -/
theorem isEquivalence_translates (h : ∀ b s, Function.Bijective (τ b s)) :
    (translates τ hτ).toFunctor.IsEquivalence where
  faithful := ⟨fun {x y} f g e => by
    have e' : f.1.1 = g.1.1 := congrArg (CategoryOfElements.π (families F (Fin (m + 1)))).map e
    exact CategoryOfElements.ext _ _ _ (CategoryOfElements.ext _ _ _ e')⟩
  full := ⟨fun {x y} f => by
    have h₀ : F.map f.1 x.1.2 = y.1.2 := congrFun f.2 0
    refine ⟨⟨⟨f.1, h₀⟩, (h y.1.1 y.1.2).1 (funext fun j => ?_)⟩, rfl⟩
    refine Eq.trans ?_ (congrFun f.2 j.succ)
    refine Eq.trans ?_ (hτ f.1 x.1.2 x.2 j).symm
    exact congrArg (τ y.1.1 · (G.map f.1 x.2) j) h₀.symm⟩
  essSurj := ⟨fun y => by
    obtain ⟨g, hg⟩ := (h y.1 (y.2 0)).2 fun j => y.2 j.succ
    refine ⟨⟨⟨y.1, y.2 0⟩, g⟩, ⟨eqToIso (congrArg (Sigma.mk y.1) ?_)⟩⟩
    exact funext fun i => Fin.cases rfl (fun j => congrFun hg j) i⟩

/-- **Families of elements of a torsor** under the points of an algebra are the elements with a
point of a power of the algebra. -/
theorem exists_translates {B C : CommAlgCat.{u} k} {Φ : CommAlgCat.{u} k ⥤ Type u}
    (i : Φ ⟶ coyoneda.obj (op C)) [IsIso i] {c : Fin m → (B ⟶ C)}
    (hc : ∀ R : CommAlgCat.{u} k, Function.Bijective fun (γ : C ⟶ R) j => c j ≫ γ)
    {act : ∀ b : P.obj, F.obj b → (B ⟶ P.p.obj b) → F.obj b}
    (hact : ∀ b s, Function.Bijective (act b s))
    (hnat : ∀ {b c : P.obj} (m : b ⟶ c) (s : F.obj b) (γ : B ⟶ P.p.obj b),
      F.map m (act b s γ) = act c (F.map m s) (γ ≫ P.p.map m)) :
    ∃ Θ : (elementsPrestack (elementsPrestack P F) ((elementsPrestack P F).p ⋙ Φ)
        ).toBasedCategory ⥤ᵇ (elementsPrestack P (families F (Fin (m + 1)))).toBasedCategory,
      Θ.toFunctor.IsEquivalence ∧ Θ.comp (member F 0) = elementsProj _ _ := by
  let τ (b : P.obj) (s : F.obj b) (x : (P.p ⋙ Φ).obj b) (j : Fin m) : F.obj b :=
    act b s (c j ≫ i.app _ x)
  have hτ {b b' : P.obj} (f : b ⟶ b') (s : F.obj b) (x : (P.p ⋙ Φ).obj b) (j : Fin m) :
      F.map f (τ b s x j) = τ b' (F.map f s) ((P.p ⋙ Φ).map f x) j := by
    refine (hnat f s _).trans (congrArg (act b' (F.map f s)) ?_)
    rw [Category.assoc]
    exact congrArg (c j ≫ ·) (NatTrans.naturality_apply i (P.p.map f) x).symm
  refine ⟨translates τ hτ, isEquivalence_translates τ hτ fun b s => ?_, rfl⟩
  have h := (hc (P.p.obj b)).comp ((isIso_iff_bijective (i.app (P.p.obj b))).1 inferInstance)
  exact (Function.Bijective.piMap fun _ => hact b s).comp h

end Translates

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

/-- **Maps of crystals are those of their pullbacks to the points with a point of an algebra**, if
the algebra is connected and contracts to a smooth one. -/
theorem isHomotopyEquivalence_dmodPullback_elementsProj (E : ClassicalPrestack k)
    (C : CommAlgCat.{u} k) (hC : ContractsToSmooth k C) (hC' : ConnectedSpace (PrimeSpectrum C))
    {𝒩 : Set ((QCoh E.deRham : SSet.{u + 1}) _⦋0⦌)}
    (hsum : ∀ (J : Type u) (N : J → (QCoh E.deRham : SSet.{u + 1}) _⦋0⦌)
      (N' : (QCoh E.deRham : SSet.{u + 1}) _⦋0⦌), (∀ j, N j ∈ 𝒩) →
        (∃ c : ∀ j, hoObj (N j) ⟶ hoObj N',
          Nonempty (Limits.IsColimit (Limits.Cofan.mk (hoObj N') c))) → N' ∈ 𝒩)
    (hloop : ∀ N N', N ∈ 𝒩 → InfinityCat.IsSuspension _ N' N → N' ∈ 𝒩)
    {M N : (QCoh E.deRham : SSet.{u + 1}) _⦋0⦌} (hM : M ∈ leftOrthogonal _ 𝒩) (hN : N ∈ 𝒩) :
    InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap (ClassicalPrestack.dmodPullback
      (elementsProj E (E.p ⋙ (Scheme.schemePoints (CommRingCat.of k)).obj (specOver C)))) M N) := by
  have := fun X : Prestack k => quasicategory_qcoh X
  let Φ : CommAlgCat.{u} k ⥤ Type u := (Scheme.schemePoints (CommRingCat.of k)).obj (specOver C)
  let l := prod.lift (ClassicalPrestack.deRhamMap (elementsProj E (E.p ⋙ Φ)))
    (ClassicalPrestack.deRhamMap (elementsPoint E Φ))
  have : IsIso l := isIso_lift_elementsPrestack E Φ
  have hl : IsIso (underlyingPullback l) := by
    refine ⟨underlyingPullback (inv l), ?_, ?_⟩
    · rw [← underlyingPullback_comp, IsIso.inv_hom_id, underlyingPullback_id]
    · rw [← underlyingPullback_comp, IsIso.hom_inv_id, underlyingPullback_id]
  have e : ClassicalPrestack.dmodPullback (elementsProj E (E.p ⋙ Φ)) =
      underlyingPullback (prod.fst E.deRham (ofFunctor Φ).deRham) ≫ underlyingPullback l :=
    (congrArg underlyingPullback (Prestack.prod.lift_fst _ _).symm).trans
      (underlyingPullback_comp _ _)
  exact e ▸ isHomotopyEquivalence_mapSpaceMap_comp
    (isHomotopyEquivalence_underlyingPullback_prodFst E.deRham C hC hC' hsum hloop hM hN)
    (isFullyFaithful_iff.1 (isEquivalence_of_isIso _).isFullyFaithful _ _)

/-- **Maps of crystals descend along torsors.**  Let elements of `F` exist smooth locally, and let
the points of `B`, connected and contracting to a smooth algebra, act simply transitively on them.
Then maps from `M` to `N` are the maps of their pullbacks to the elements. -/
theorem bijective_hoPullback_of_torsor {P : ClassicalPrestack k} (F : P.obj ⥤ Type u)
    (hF : ∀ x : P.obj, IsReduced (P.p.obj x) → ∀ p : PrimeSpectrum (P.p.obj x),
      ∃ (y : P.obj) (m : x ⟶ y), Nonempty (F.obj y) ∧ (P.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (P.p.map m).hom.toRingHom))
    (B : CommAlgCat.{u} k) (hB : ContractsToSmooth k B) [ConnectedSpace (PrimeSpectrum B)]
    (act : ∀ b : P.obj, F.obj b → (B ⟶ P.p.obj b) → F.obj b)
    (hact : ∀ b s, Function.Bijective (act b s))
    (hnat : ∀ {b c : P.obj} (m : b ⟶ c) (s : F.obj b) (γ : B ⟶ P.p.obj b),
      F.map m (act b s γ) = act c (F.map m s) (γ ≫ P.p.map m))
    {𝒩 : Set ((QCoh (elementsPrestack P F).deRham : SSet.{u + 1}) _⦋0⦌)}
    (hsum : ∀ (J : Type u) (N : J → (QCoh (elementsPrestack P F).deRham : SSet.{u + 1}) _⦋0⦌)
      (N' : (QCoh (elementsPrestack P F).deRham : SSet.{u + 1}) _⦋0⦌), (∀ j, N j ∈ 𝒩) →
        (∃ c : ∀ j, hoObj (N j) ⟶ hoObj N',
          Nonempty (Limits.IsColimit (Limits.Cofan.mk (hoObj N') c))) → N' ∈ 𝒩)
    (hloop : ∀ N N', N ∈ 𝒩 → InfinityCat.IsSuspension _ N' N → N' ∈ 𝒩)
    {M N : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌}
    (hM : (ClassicalPrestack.dmodPullback (elementsProj P F)).app _ M ∈ leftOrthogonal _ 𝒩)
    (hN : (ClassicalPrestack.dmodPullback (elementsProj P F)).app _ N ∈ 𝒩) :
    Function.Bijective ((hoPullback (elementsProj P F)).map : (hoObj M ⟶ hoObj N) → _) := by
  have := fun X : Prestack k => quasicategory_qcoh X
  have := fun (X : Prestack k) (x y : (QCoh X : SSet.{u + 1}) _⦋0⦌) =>
    underObjects.kanComplex_mapSpace x y
  let E := elementsPrestack P F
  let M' := (ClassicalPrestack.dmodPullback (elementsProj P F)).app _ M
  let N' := (ClassicalPrestack.dmodPullback (elementsProj P F)).app _ N
  -- maps upstairs are discrete
  have hd : SpheresBound ((QCoh E.deRham : SSet.{u + 1}).mapSpace M' N') := by
    obtain ⟨w, hw⟩ := exists_isSuspension_to (isStableCategory_qcoh E.deRham) N'
    exact exists_filler_mapSpace_of_orthogonal (isStableCategory_qcoh E.deRham)
      (𝒦 := {w | ∃ y ∈ 𝒩, InfinityCat.IsSuspension _ w y})
      (fun y ⟨z, hz, hy⟩ w hw => ⟨y, hloop _ _ hz hy, hw⟩) (fun y ⟨z, hz, hy⟩ => hM z hz y hy)
        ⟨N', hN, hw⟩ hw
  -- families of elements are elements with points of a connected algebra
  have key (m : ℕ) : ∃ (Q : ClassicalPrestack k)
      (Θ : Q.toBasedCategory ⥤ᵇ (elementsPrestack P (families F (Fin (m + 1)))).toBasedCategory),
      InfinityCat.IsEquivalence (ClassicalPrestack.dmodPullback Θ) ∧
        InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap
          (ClassicalPrestack.dmodPullback (Θ.comp (member F 0))) M' N') := by
    obtain ⟨C, c, hC, hC', hc⟩ := exists_connectedPower hB m
    obtain ⟨Θ, _, h⟩ := exists_translates (coyonedaIsoSchemePoints C).inv hc hact hnat
    exact ⟨_, Θ, isEquivalence_dmodPullback_of_isEquivalence _, h ▸
      isHomotopyEquivalence_dmodPullback_elementsProj E C hC hC' hsum hloop hM hN⟩
  have ht {m : ℕ} (i : Fin (m + 1)) :
      ClassicalPrestack.dmodPullback (elementsProj P (families F (Fin (m + 1)))) =
        ClassicalPrestack.dmodPullback (elementsProj P F) ≫
          ClassicalPrestack.dmodPullback (member F i) :=
    dmodPullback_comp_eq (member F i) (elementsProj P F)
  obtain ⟨-, h₁, h₂⟩ := exists_descended_map F hF (M := M) (N := N) fun m => by
    obtain ⟨Q, Θ, hΘ, h⟩ := key m
    rw [dmodPullback_comp_eq] at h
    obtain ⟨g, -, ⟨H⟩⟩ := h
    obtain ⟨g', ⟨H'⟩, -⟩ := isFullyFaithful_iff.1 hΘ.isFullyFaithful
      ((ClassicalPrestack.dmodPullback (member F 0)).app _ M')
      ((ClassicalPrestack.dmodPullback (member F 0)).app _ N')
    rw [ht 0]
    exact SpheresBound.of_homotopy H' (SpheresBound.of_homotopy H hd)
  refine ⟨h₁, fun φ => h₂ φ ?_⟩
  -- the two pullbacks of a map to pairs agree, as they do so on the diagonal
  let δ : F ⟶ families F (Fin 2) := { app b := TypeCat.ofHom fun s _ => s }
  have hδ (i : Fin 2) : hoPullback (member F i) ⋙ hoPullback (elementsTrans δ) = 𝟭 _ := by
    have h : ClassicalPrestack.dmodPullback (member F i) ≫
        ClassicalPrestack.dmodPullback (elementsTrans δ) = 𝟙 _ :=
      (dmodPullback_comp_eq (elementsTrans δ) (member F i)).symm.trans
        ((congrArg underlyingPullback (deRhamMap_id E)).trans (underlyingPullback_id _))
    exact congrArg Cat.Hom.toFunctor ((hoFunctor.map_comp _ _).symm.trans
      ((congrArg hoFunctor.map h).trans (hoFunctor.map_id _)))
  have hs : Function.Surjective ((hoPullback (member F (0 : Fin 2))).map :
      (hoObj M' ⟶ hoObj N') → _) := by
    obtain ⟨Q, Θ, hΘ, h⟩ := key 1
    have := isEquivalence_hoFunctor_map hΘ
    refine surjective_map_of_comp (T := hoPullback (Θ.comp (member F 0))) (H := hoPullback Θ) ?_
      (MappingClass.bijective_map_of_isHomotopyEquivalence _ h).2
    rw [hoPullback, dmodPullback_comp_eq, Functor.map_comp]
    rfl
  have hm (A : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌) :
      (hoPullback (member F (0 : Fin 2))).obj ((hoPullback (elementsProj P F)).obj (hoObj A)) =
        (hoPullback (member F 1)).obj ((hoPullback (elementsProj P F)).obj (hoObj A)) :=
    congrArg (fun t : (QCoh P.deRham : SSet.{u + 1}) ⟶ QCoh _ => hoObj (t.app (op ⦋0⦌) A))
      ((ht 0).symm.trans (ht 1))
  exact arrowMk_map_eq_of_retract (hδ 0) (hδ 1) (hm M) (hm N) hs φ

end SatakeTheory
