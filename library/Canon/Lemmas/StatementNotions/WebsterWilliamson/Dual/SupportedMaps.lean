import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Family
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Open
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Smooth.StratumSupport

/-!
# Duals of sheaves with support in a closed substack

Let `U` and `V` be open substacks of the stack of a closed braid, such that the points of `V`
outside `U` are the zeros of `m` smooth coordinates. By purity, for the sheaves `G` that vanish on
`U` the sheaf `Ext^(2 * m)(G, Λ)` on `V` is the sheaf of the maps from `G` to a constant sheaf of
rank one.

## Main results

* `WebsterWilliamson.nonempty_sheafMaps_restriction_iso`: the maps from complexes that vanish on
  `U`.
* `WebsterWilliamson.braidStack.nonempty_sheafMaps_constant_iso`
-/

open CategoryTheory DerivedCategory Limits Opposite StatementNotions.EtaleCohomology
  StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

/-- The sheaves of the maps between sheaves do not change in the derived category. -/
theorem nonempty_single_sheafMaps_iso {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C]
    {J : GrothendieckTopology C} {R : Type} [CommRing R]
    [HasDerivedCategory (Sheaf J (ModuleCat.{0} R))]
    [LocallySmall.{0} (Plus (Sheaf J (ModuleCat.{0} R)))]
    {T : SingleFunctors (Sheaf J (ModuleCat.{0} R)) (Plus (Sheaf J (ModuleCat.{0} R))) ℤ}
    (hT : T = Plus.singleFunctors _) (L : Sheaf J (ModuleCat.{0} R)) :
    Nonempty ((T.functor 0).op ⋙ (sheafMaps J R).obj ((T.functor 0).obj L) ≅
      (mapsSheaf J R (extendedRestriction J R)).obj L) := by
  have key {F : C ⥤ Plus (Sheaf J (ModuleCat.{0} R)) ⥤ Plus (Sheaf J (ModuleCat.{0} R))}
      (h : F = derivedFamily (extendedRestriction J R)) :
      Nonempty ((T.functor 0).op ⋙ (mapsSheaf J R F).obj ((T.functor 0).obj L) ≅
        (mapsSheaf J R (extendedRestriction J R)).obj L) := by
    subst h hT
    exact ⟨mapsSheafSingle J _ L⟩
  exact key rfl

open Charts QuotientStack

section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {U V : OpenPart S}

/-- Let the sections of a complex `L` with support in the complement of `U` be isomorphic to a
complex `B` on `V`. Then for the complexes that vanish on `U`, the sheaves of the maps to `L` and to
`B` are isomorphic on `V`. -/
theorem nonempty_sheafMaps_restriction_iso {L B : Plus (WeilSheaf S F R)}
    (e : (extension F R V false).obj ((closedPart F R U true).obj L) ≅
      (extension F R V false).obj B) {D : Type*} [Category* D] (H : D ⥤ Plus (WeilSheaf S F R))
    (hH : ∀ X, IsZero ((extension F R U true).obj (H.obj X))) :
    Nonempty (H.op ⋙ (sheafMaps _ R).obj L ⋙ restriction F R V ≅
      H.op ⋙ (sheafMaps _ R).obj B ⋙ restriction F R V) := by
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F R U true
  obtain ⟨_, _⟩ := exists_isTriangulated_extension F R V false
  have hτ := isLocalisation_directImage (extensionByZeroAdjunction F R U)
    (restrictionAdjunction F R U)
  have hσ := isLocalisation_extension (extensionByZeroAdjunction F R V)
    (restrictionAdjunction F R V)
  let t : (closedPart F R U true).obj L ⟶ L :=
    (derivedMap (kernel.ι (restrictionAdjunction F R U).unit) ≫ (rightDerivedIdIso _).hom).app L
  let s (M) : (extension F R V false).obj M ⟶ M :=
    (derivedMap (extensionByZeroAdjunction F R V).counit ≫ (rightDerivedIdIso _).hom).app M
  have h₁ (X : Dᵒᵖ) : IsIso ((Functor.whiskerLeft H.op ((sheafMaps _ R).map t)).app X) :=
    isIso_sheafMaps_target (hH X.unop) t
      (IsLocalisation.isIso_map_left (A := closedPart F R U true) hτ L)
  have := NatIso.isIso_of_isIso_app (Functor.whiskerLeft H.op ((sheafMaps _ R).map t))
  let i₁ : H.op ⋙ (sheafMaps _ R).obj ((closedPart F R U true).obj L) ≅
      H.op ⋙ (sheafMaps _ R).obj L :=
    asIso (Functor.whiskerLeft H.op ((sheafMaps _ R).map t))
  let i₂ (M : Plus (WeilSheaf S F R)) : (sheafMaps _ R).obj ((extension F R V false).obj M) ⋙
      restriction F R V ≅ (sheafMaps _ R).obj M ⋙ restriction F R V :=
    have (K : (Plus (WeilSheaf S F R))ᵒᵖ) : IsIso ((Functor.whiskerRight
        ((sheafMaps _ R).map (s M)) (restriction F R V)).app K) :=
      isIso_of_bijective_app fun X ↦ bijective_sheafMaps_target_open X.property (s M)
        (IsLocalisation.isIso_map_left (A := extension F R V false) hσ M) K.unop
    have := NatIso.isIso_of_isIso_app (Functor.whiskerRight ((sheafMaps _ R).map (s M))
      (restriction F R V))
    asIso (Functor.whiskerRight ((sheafMaps _ R).map (s M)) (restriction F R V))
  exact ⟨Functor.isoWhiskerRight i₁.symm (restriction F R V) ≪≫ Functor.isoWhiskerLeft H.op
    ((i₂ _).symm ≪≫ Functor.isoWhiskerRight ((sheafMaps _ R).mapIso e) _ ≪≫ i₂ B)⟩

theorem nonempty_comp_sheafMaps_restriction_iso {L B : Plus (WeilSheaf S F R)}
    (e : (extension F R V false).obj ((closedPart F R U true).obj L) ≅
      (extension F R V false).obj B) {D D' : Type*} [Category* D] [Category* D'] (H : D ⥤ D')
    {G : D' ⥤ Plus (WeilSheaf S F R)}
    (hH : ∀ X, IsZero ((extension F R U true).obj (G.obj (H.obj X)))) {N : D'ᵒᵖ ⥤ WeilSheaf S F R}
    (i : Nonempty (G.op ⋙ (sheafMaps _ R).obj B ≅ N)) :
    Nonempty (H.op ⋙ G.op ⋙ (sheafMaps _ R).obj L ⋙ restriction F R V ≅
      H.op ⋙ N ⋙ restriction F R V) :=
  ⟨(nonempty_sheafMaps_restriction_iso e (H ⋙ G) hH).some ≪≫
    Functor.isoWhiskerLeft H.op (Functor.isoWhiskerRight i.some (restriction F R V))⟩

theorem isZero_extension_true_single {G : WeilSheaf S F R}
    (hG : IsZero ((restriction F R U).obj G)) :
    IsZero ((extension F R U true).obj ((Plus.singleFunctor _ 0).obj G)) :=
  (isZero_extension_true_iff _).2 fun n ↦ by
    obtain h | rfl | h := lt_trichotomy n 0
    · exact (restriction F R U).map_isZero (Plus.isZero_homology_of_isGE _ 0 n h)
    · exact hG.of_iso ((restriction F R U).mapIso ((singleFunctorCompHomologyFunctorIso _ 0).app G))
    · exact (restriction F R U).map_isZero (Plus.isZero_homology_of_isLE _ 0 n h)

/-- Let the sections of a complex `L` with support in the complement of `U` be a sheaf `B` on `V`.
Then for the sheaves that vanish on `U`, the sheaves of the maps to `L` and to `B` are isomorphic on
`V`. -/
theorem nonempty_single_sheafMaps_restriction_iso {L : Plus (WeilSheaf S F R)} {B : WeilSheaf S F R}
    (e : (extension F R V false).obj ((closedPart F R U true).obj L) ≅
      (extension F R V false).obj ((Plus.singleFunctor _ 0).obj B)) {D : Type*} [Category* D]
    (H : D ⥤ WeilSheaf S F R) (hH : ∀ X, IsZero ((restriction F R U).obj (H.obj X))) :
    Nonempty (H.op ⋙ (Plus.singleFunctor (WeilSheaf S F R) 0).op ⋙ (sheafMaps _ R).obj L ⋙
      restriction F R V ≅
        H.op ⋙ (mapsSheaf _ R (extendedRestriction _ R)).obj B ⋙ restriction F R V) :=
  nonempty_comp_sheafMaps_restriction_iso e H (fun X ↦ isZero_extension_true_single (hH X))
    (nonempty_single_sheafMaps_iso (T := Plus.singleFunctors (WeilSheaf S F R)) rfl B)

end

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime]
  [NeZero (ℓ : k)] {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
  [Module.Projective ℤ_[ℓ] O] [HasFrobeniusForm ℤ_[ℓ] O]

namespace braidStack

variable {U V : OpenPart (braidStack w k)} {J : Finset (Fin w.length)} {r : ℕ}
  {c : Fin r → SemiInvariant (braidStack w k)}
  (hU : ∀ (A : Type) [CommRing A] [Algebra k A] (x : (braidStack w k).Points A), x ∈ V.1 A →
    (x ∈ U.1 A ↔ Ideal.span ((fun a ↦ entry a x) '' J ∪ Set.range fun i ↦ (c i).value x) = ⊤))
  (hc : ∀ p : Chart (braidStack w k) F, p.point ∈ V.1 p.ring → ∀ i, IsSmoothCoordinate F
    (Ideal.Quotient.mk (p.locusIdeal (letter w k '' J ∪ c '' Set.Iio i)) ((c i).value p.point)))
  {q : Oˣ} (hq : (q : O) = Nat.card k)

include hU hc hq

/-- **Purity**: the sections of the constant sheaf with support in the complement of `U` are a
constant sheaf on `V`. -/
theorem nonempty_extension_closedPart_constant_iso (d : ℤ) :
    Nonempty ((extension F O V false).obj ((closedPart F O U true).obj
        (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ O) 1 ∅))⟦d⟧)) ≅
      (extension F O V false).obj (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F
        (adicQuotients ℓ O) (scalarAut _ (q ^ (J.card + r)))
          (letter w k '' J ∪ Set.range c)))⟦d - 2 * (J.card + r : ℕ)⟧)) := by
  obtain ⟨E, hE, ⟨e⟩⟩ := exists_extension_false_iso F V O
  set l := (List.ofFn c).reverse ++ J.toList.map (letter w k) with hl
  have hlZ : {b | b ∈ l} = letter w k '' J ∪ Set.range c := by
    ext b
    simp [hl, or_comm]
  have hlU (p : Chart (braidStack w k) F) (hp : p.point ∈ V.1 p.ring) :
      p.point ∈ U.1 p.ring ↔ p.locusIdeal {b | b ∈ l} = ⊤ := by
    rw [hlZ, hU _ _ hp, Chart.locusIdeal, Set.image_union, Set.image_image, ← Set.range_comp]
    rfl
  obtain ⟨e₁⟩ := nonempty_openRestriction_closedPart_iso hlU
    (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ O) 1 ∅))⟦d⟧)
  obtain ⟨e₂⟩ := nonempty_foldr_closedPart_true_iso (k := k) (F := F) (ℓ := ℓ)
    (∅ : Finset (Fin w.length)) 1 d hq J.nodup_toList
  obtain ⟨e₃⟩ := nonempty_foldr_mapIso (fun c ↦ closedPart F O c.openPart true)
    (List.ofFn c).reverse e₂
  obtain ⟨e₄⟩ := nonempty_openRestriction_foldr_iso (ℓ := ℓ) hq (V := V) hc
    (q ^ J.card * 1) (d - 2 * J.card)
  rw [List.foldr_append, List.foldr_map] at e₁
  rw [J.toList_toFinset, Finset.empty_union, Finset.sdiff_empty, Finset.coe_empty,
    Set.image_empty, map_one] at e₃
  have h : q ^ r * (q ^ J.card * 1) = q ^ (J.card + r) := by rw [mul_one, ← pow_add, add_comm]
  rw [h, sub_sub, ← mul_add, ← Nat.cast_add] at e₄
  exact ⟨e.app _ ≪≫ E.mapIso (e₁ ≪≫ (openRestriction F O V).mapDerivedPlus.mapIso e₃ ≪≫ e₄) ≪≫
    (e.app _).symm⟩

/-- For the sheaves `G` that vanish on `U`, the sheaf `Ext` of `G` by the constant sheaf in twice
the codimension is on `V` the sheaf of the maps from `G` to a constant sheaf. -/
theorem nonempty_sheafMaps_constant_iso {D : Type*} [Category* D]
    (H : D ⥤ WeilSheaf (braidStack w k) F O)
    (hH : ∀ X, IsZero ((restriction F O U).obj (H.obj X))) :
    Nonempty (H.op ⋙ (Plus.singleFunctor (WeilSheaf (braidStack w k) F O) 0).op ⋙
        (sheafMaps _ O).obj (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F
          (adicQuotients ℓ O) 1 ∅))⟦(2 * (J.card + r : ℕ) : ℤ)⟧) ⋙ restriction F O V ≅
      H.op ⋙ (mapsSheaf _ O (extendedRestriction _ O)).obj (locallyConstantSheaf F
        (adicQuotients ℓ O) (scalarAut _ (q ^ (J.card + r))) (letter w k '' J ∪ Set.range c)) ⋙
          restriction F O V) := by
  obtain ⟨e⟩ := nonempty_extension_closedPart_constant_iso (F := F) (ℓ := ℓ) hU hc hq
    (2 * (J.card + r : ℕ))
  exact nonempty_single_sheafMaps_restriction_iso (e ≪≫ (extension F O V false).mapIso
    ((shiftFunctorZero' _ _ (sub_self _)).app _)) H hH

end braidStack

end WebsterWilliamson
