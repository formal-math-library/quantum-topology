import Canon.Lemmas.StatementNotions.WebsterWilliamson.Simplicial.EquivariantDescent
import Canon.Lemmas.WebsterWilliamson.GeneratedComplexes

/-!
# Constructible `ℓ`-adic sheaves on a quotient stack and equivariant sheaves

Let an algebraic group `G` act on a variety `X`. The constructible `ℓ`-adic sheaves on the quotient
stack `[X / G]` are the equivariant constructible `ℓ`-adic sheaves on `X`: the sheaves on the
simplicial scheme `(G ^ n × X)_n` that are compatible with all inverse images.

## Main results

* `WebsterWilliamson.SimplicialEtale.isEquivalence_restrictSystem`: the restriction to the
  simplicial scheme is an equivalence of categories.
-/

open CategoryTheory Limits Opposite Abelian

noncomputable section

namespace WebsterWilliamson.SimplicialEtale

open QuotientStack

variable {k : Type} [Field k] {S : QuotientStack k} [S.IsAlgebraic] {R : Type} [CommRing R] {ℓ : ℕ}

section

variable {K : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S k) (ModuleCat.{0} R)}
  {Q : ℕᵒᵖ ⥤ Sheaf (topology S.simplicialScheme) (ModuleCat.{0} R)}

/-- If a projective system on a quotient stack and one on its simplicial scheme have the same
inverse image on the Čech nerve, then they are both constructible `ℓ`-adic sheaves or both not. -/
theorem isConstructible_iff
    (i : K ⋙ CechSite.pullbackSheaf S.atlasLifts _ _ ≅ Q ⋙ cechPullback S R) :
    Weil.IsConstructible ℓ K ↔ IsConstructible _ ℓ Q := by
  let a := CechSite.pullbackSheaf S.atlasLifts (lisseEtaleTopology S k) (ModuleCat.{0} R)
  let L := cechPullback S R
  have e (m : ℕ) : Arrow.mk (a.map (K.map (homOfLE m.le_succ).op)) ≅
      Arrow.mk (L.map (Q.map (homOfLE m.le_succ).op)) :=
    Arrow.isoMk (i.app _) (i.app _) (i.hom.naturality _).symm
  exact forall_congr' fun m ↦ and_assoc.symm.trans (and_congr (isConstructibleSheaf_iff (i.app _))
    ((quotientMaps_map_iff a).symm.trans
      (((quotientMaps _).arrow_mk_iso_iff (e m)).trans (quotientMaps_map_iff L))))

/-- A constructible `ℓ`-adic sheaf on a quotient stack has, on the Čech nerve, the same inverse
image as its restriction to the simplicial scheme. -/
theorem nonempty_cechPullback_iso (hK : Weil.IsConstructible ℓ K) :
    Nonempty ((K ⋙ CechSite.pullbackSheaf S.atlasLifts _ _ ⋙ cechRestriction S R) ⋙
      cechPullback S R ≅ K ⋙ CechSite.pullbackSheaf S.atlasLifts _ _) :=
  ⟨NatIso.ofComponents (fun m ↦ @asIso _ _ _ _ _ (isIso_counit_app_of_isCartesian
    ((LisseEtale.isSchemeSite S k).isCartesian_iff.2 (hK m.unop).2.1)))
      fun _ ↦ (cechAdjunction S R).counit.naturality _⟩

/-- The restriction of a constructible `ℓ`-adic sheaf on a quotient stack to the simplicial scheme
is a constructible `ℓ`-adic sheaf. -/
theorem isConstructible_restriction (hK : Weil.IsConstructible ℓ K) :
    IsConstructible _ ℓ (K ⋙ CechSite.pullbackSheaf S.atlasLifts _ _ ⋙ cechRestriction S R) :=
  (isConstructible_iff (nonempty_cechPullback_iso hK).some.symm).1 hK

end

variable (S R ℓ)

/-- On the Čech nerve, the constructible `ℓ`-adic sheaves on a quotient stack and those on its
simplicial scheme have the same inverse images. -/
theorem map_isConstructible_eq :
    (Weil.IsConstructible ℓ).map ((Functor.whiskeringRight ℕᵒᵖ _ _).obj
        (CechSite.pullbackSheaf S.atlasLifts (lisseEtaleTopology S k) (ModuleCat.{0} R))) =
      (IsConstructible S.simplicialScheme ℓ).map
        ((Functor.whiskeringRight ℕᵒᵖ _ _).obj (cechPullback S R)) := by
  refine funext fun V ↦ propext ⟨?_, ?_⟩
  · rintro ⟨K, hK, ⟨e⟩⟩
    exact ⟨_, isConstructible_restriction hK, ⟨(nonempty_cechPullback_iso hK).some ≪≫ e⟩⟩
  · rintro ⟨Q, hQ, ⟨e⟩⟩
    let a := CechSite.pullbackSheaf S.atlasLifts (lisseEtaleTopology S k) (ModuleCat.{0} R)
    have h (m : ℕᵒᵖ) : a.essImage ((Q ⋙ cechPullback S R).obj m) :=
      essImage_pullbackSheaf ((isSchemeSite _).isCartesian_iff.2 (hQ m.unop).1.2)
    let i := Functor.essImage.liftFunctorCompIso (Q ⋙ cechPullback S R) a h
    exact ⟨_, (isConstructible_iff i).2 hQ, ⟨i ≪≫ e⟩⟩

instance : (lisseFunctor S).IsContinuous (topology S.simplicialScheme) (lisseEtaleTopology S k) :=
  Functor.isContinuous_comp (cechFunctor S) (CechSite.proj S.atlasLifts) _ (cechTopology S) _

/-- **Constructible `ℓ`-adic sheaves on a quotient stack are equivariant sheaves.** Let an algebraic
group `G` act on a variety `X`. The restriction to the simplicial scheme `(G ^ n × X)_n` is an
equivalence from the constructible `ℓ`-adic sheaves on the quotient stack `[X / G]` to the
constructible `ℓ`-adic sheaves on the simplicial scheme, which are the equivariant ones on `X`. -/
theorem exists_equivalence_equivariant :
    ∃ e : (Weil.IsConstructible (S := S) (F := k) (R := R) ℓ).FullSubcategory ≌
        (IsConstructible (R := R) S.simplicialScheme ℓ).FullSubcategory,
      Nonempty (e.functor ⋙ ObjectProperty.ι _ ≅ ObjectProperty.ι _ ⋙
        (Functor.whiskeringRight ℕᵒᵖ _ _).obj ((lisseFunctor S).sheafPushforwardContinuous
          (ModuleCat.{0} R) (topology S.simplicialScheme) (lisseEtaleTopology S k))) := by
  let a := CechSite.pullbackSheaf S.atlasLifts (lisseEtaleTopology S k) (ModuleCat.{0} R)
  let w := Functor.whiskeringRight ℕᵒᵖ (Sheaf (lisseEtaleTopology S k) (ModuleCat.{0} R))
    (Sheaf (topology S.simplicialScheme) (ModuleCat.{0} R))
  let T := (IsConstructible S.simplicialScheme ℓ).lift ((Weil.IsConstructible ℓ).ι ⋙
    w.obj (a ⋙ cechRestriction S R)) fun K ↦ isConstructible_restriction K.property
  have : T.IsEquivalence := ObjectProperty.isEquivalence_lift_of_map_eq_map
    (G := (Functor.whiskeringRight ℕᵒᵖ _ _).obj a)
    (L := (Functor.whiskeringRight ℕᵒᵖ _ _).obj (cechPullback S R))
    (R := (Functor.whiskeringRight ℕᵒᵖ _ _).obj (cechRestriction S R))
    ((Functor.whiskeringRight ℕᵒᵖ _ _).mapIso (asIso (cechAdjunction S R).unit).symm) (Iso.refl _)
    (map_isConstructible_eq S R ℓ) _
  exact ⟨T.asEquivalence, ⟨Iso.refl _⟩⟩

end WebsterWilliamson.SimplicialEtale
