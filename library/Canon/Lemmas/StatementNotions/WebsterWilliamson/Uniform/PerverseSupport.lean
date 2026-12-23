import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedVanishing
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SupportStalks
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Smooth.StratumSupport
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Smooth.SupportSystem
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.LargeComplexes
import Canon.StatementNotions.WebsterWilliamson.PerverseSystem

/-!
# The degrees of the sections of a perverse complex with support

Let `V` be an open substack of the stack of a closed braid whose points outside an open substack `U`
lie in a stratum. On `V` the sections with support outside `U` of a perverse complex only depend on
its sections with support in the stratum. So their stalks vanish in the degrees below minus the
dimension of the stratum.

## Main results

* `WebsterWilliamson.nonempty_support_closedPart_iso`,
  `WebsterWilliamson.nonempty_support_extension_iso`: the sections with support, on `V`.
* `WebsterWilliamson.Weil.isZero_largeSupport_of_isPerverse`: the degrees.
-/

open CategoryTheory DerivedCategory Limits Pretriangulated StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack

section Support

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {U V W : OpenPart S}

/-- A complex without sections with support outside an open substack has no sections with support
outside a larger one. -/
theorem isZero_closedPart_of_le (h : W.1 ≤ U.1) {X : Plus (WeilSheaf S F R)}
    (hX : IsZero ((closedPart F R W true).obj X)) : IsZero ((closedPart F R U true).obj X) := by
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F R U true
  obtain ⟨τ, η, hW⟩ := exists_isLocalisation_closedPart (F := F) (R := R) W
  obtain ⟨τ', η', hU⟩ := exists_isLocalisation_closedPart (F := F) (R := R) U
  have h₁ : IsZero ((extension F R W true).obj ((closedPart F R U true).obj X)) :=
    (isZero_extension_true_iff _).2 fun n ↦ (isZero_restriction_iff_subsingleton _).2 fun p hp ↦
      (isZero_restriction_iff_subsingleton _).1 ((isZero_extension_true_iff _).1 (hU.2.2 X) n) p
        (h _ _ _ hp)
  have h₂ : τ'.app X = 0 := hW.hom_eq_zero h₁ hX _
  have := hU.isIso_map_left X
  exact IsZero.of_epi_eq_zero ((closedPart F R U true).map (τ'.app X))
    (by rw [h₂, Functor.map_zero])

variable (U) (X : Plus (WeilSheaf S F R))

/-- On an open substack `V`, the sections of a complex with support outside `U` are those of its
sections with support outside `W`, if `U` contains the points of `W` in `V`. -/
theorem nonempty_support_closedPart_iso (h : ∀ (A : Type) [CommRing A] [Algebra k A]
      (x : S.Points A), x ∈ V.1 A → x ∈ W.1 A → x ∈ U.1 A) :
    Nonempty ((closedPart F R U true ⋙ (openRestriction F R V).mapDerivedPlus).obj
        ((closedPart F R W true).obj X) ≅
      (closedPart F R U true ⋙ (openRestriction F R V).mapDerivedPlus).obj X) := by
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F R U true
  obtain ⟨τ, η, hW⟩ := exists_isLocalisation_closedPart (F := F) (R := R) W
  obtain ⟨δ, hδ⟩ := hW.1 X
  obtain ⟨e⟩ := nonempty_closedPart_openRestriction_iso F R V U
  obtain ⟨e'⟩ := nonempty_closedPart_openRestriction_iso F R V W
  have h₁ : IsZero ((closedPart F R (V.restrict U) true).obj
      ((openRestriction F R V).mapDerivedPlus.obj ((extension F R W true).obj X))) :=
    isZero_closedPart_of_le (W := V.restrict W) (fun A _ _ x hx ↦ h A x.1 x.2 hx)
      (((openRestriction F R V).mapDerivedPlus.map_isZero (hW.2.1 X)).of_iso (e'.app _).symm)
  have h₂ := (Triangle.isZero₃_iff_isIso₁ _ ((closedPart F R U true ⋙
    (openRestriction F R V).mapDerivedPlus).map_distinguished _ hδ)).1 (h₁.of_iso (e.app _))
  exact ⟨@asIso _ _ _ _ _ h₂⟩

/-- On an open substack `V`, the sections of a complex with support outside `U` only depend on its
restriction to an open substack that contains `V`. -/
theorem nonempty_support_extension_iso (h : V.1 ≤ W.1) :
    Nonempty ((closedPart F R U true ⋙ (openRestriction F R V).mapDerivedPlus).obj
        ((extension F R W false).obj X) ≅
      (closedPart F R U true ⋙ (openRestriction F R V).mapDerivedPlus).obj X) := by
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F R U true
  let adj := extensionByZeroAdjunction F R W
  let adj' := restrictionAdjunction F R W
  have hW := isLocalisation_extension adj adj'
  obtain ⟨δ, hδ⟩ := hW.1 X
  obtain ⟨e⟩ := nonempty_closedPart_openRestriction_iso F R V U
  have h₁ : IsZero ((openRestriction F R V).mapDerivedPlus.obj ((closedPart F R W false).obj X)) :=
    (isZero_iff_homology _).2 fun n ↦
      ((openSheaves F R V).map_isZero ((isZero_restriction_iff_subsingleton _).2 fun p hp ↦
        (isZero_restriction_iff_subsingleton _).1 ((isZero_extension_iff adj adj' _).1 (hW.2.1 X) n)
          p (h _ _ _ hp))).of_iso (((openRestriction F R V).mapDerivedPlusHomologyIso n).app _)
  have h₂ := (Triangle.isZero₃_iff_isIso₁ _ ((closedPart F R U true ⋙
    (openRestriction F R V).mapDerivedPlus).map_distinguished _ hδ)).1
      (((closedPart F R (V.restrict U) true).map_isZero h₁).of_iso (e.app _))
  exact ⟨@asIso _ _ _ _ _ h₂⟩

end Support

section Retract

/-- A functor kills the direct summands of an object that it kills. -/
theorem isZero_of_retract {A B C D Z : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] [Category* Z] [HasZeroMorphisms Z] {L : A ⥤ B} {I : A ⥤ C} {T : B ⥤ D}
    {L' : C ⥤ D} {G : C ⥤ C} {G' : D ⥤ D} {H : C ⥤ Z} {H' : D ⥤ Z} (e₁ : L ⋙ T ≅ I ⋙ L')
    (e₂ : L' ⋙ G' ≅ G ⋙ L') (e₃ : L' ⋙ H' ≅ H) {X : B} {Y : A} (r : Retract X (L.obj Y))
    (h : IsZero (H.obj (G.obj (I.obj Y)))) : IsZero ((G' ⋙ H').obj (T.obj X)) :=
  .of_mono (r.map (T ⋙ G' ⋙ H')).i (h.of_iso
    ((G' ⋙ H').mapIso (e₁.app Y) ≪≫ H'.mapIso (e₂.app _) ≪≫ e₃.app _))

open Weil

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- The stalks of the sections with support of a complex vanish if those of a lattice do. -/
theorem Weil.isZero_largeSupport {X : RationalComplex S F E}
    {L : (latticeComplex S F E).FullSubcategory} (s : Retract X ((ofLattice S F E).obj L))
    {U : OpenPart S} {P : (lisseEtaleTopology S F).Point} {r : ℕ} (f : frobeniusPoint^[r] P ≅ P)
    {j : ℤ} (h : IsZero ((Plus.homologyFunctor _ j ⋙ systemStalk f ⋙ productRep _).obj
      ((supportPart F (IntegerRing E) U).rightDerivedFunctorPlus.obj L.obj))) :
    IsZero ((largeSupport E U ⋙ largeCohomology f j).obj ((toLarge S F E).obj X)) := by
  let T := ScalarExtension.of (IntegerRing E) (AlgebraicClosure ℚ_[ℓ])
    (Plus (WeilSystem S F (IntegerRing E))) ⋙ Idempotents.toKaroubi _
  have e₁ : ofLattice S F E ⋙ toLarge S F E ≅ (latticeComplex S F E).ι ⋙ T :=
    toLargeIso S F E
  have e₂ : T ⋙ largeSupport E U ≅
      (supportPart F (IntegerRing E) U).rightDerivedFunctorPlus ⋙ T :=
    ScalarExtension.ofKaroubiIso _ _
  have e₃ : T ⋙ largeCohomology f j ≅ (Plus.homologyFunctor _ j ⋙ systemStalk f ⋙ productRep _) ⋙
      extendRep (IntegerRing E) (AlgebraicClosure ℚ_[ℓ]) _ := homologyStalkIso E f j
  exact isZero_of_retract e₁ e₂ e₃ s ((extendRep _ _ _).map_isZero h)

end Retract

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] {J : Finset (Fin w.length)} {U V : OpenPart (braidStack w k)}
  (hV : ∀ a ∉ J, V.1 ≤ (braidStack.openCell w k a).1)
  (hU : ∀ a ∈ J, ∀ (A : Type) [CommRing A] [Algebra k A] (x : (braidStack w k).Points A),
    x ∈ V.1 A → x ∈ (braidStack.openCell w k a).1 A → x ∈ U.1 A)

include hV hU

section

variable [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {m : ℤ}

/-- On an open part `V` of a stratum, the sections of a complex with support outside `U` have no
cohomology in degrees where its sections with support in the stratum have none. -/
theorem isGE_extension_closedPart {K : Plus (WeilSheaf (braidStack w k) F R)}
    (hK : (stratumPart J true K).IsGE m) :
    ((extension F R V false).obj ((closedPart F R U true).obj K)).IsGE m := by
  let Φ := closedPart F R U true ⋙ (openRestriction F R V).mapDerivedPlus
  have h₁ (l : List (Fin w.length)) (hl : ∀ a ∈ l, a ∈ J) : Nonempty (Φ.obj
      (l.foldr (fun a ↦ (closedPart F R (braidStack.letter w k a).openPart true).obj) K) ≅
        Φ.obj K) := by
    induction l with
    | nil => exact ⟨.refl _⟩
    | cons a l ih =>
      obtain ⟨e⟩ := ih fun b hb ↦ hl b (List.mem_cons_of_mem _ hb)
      obtain ⟨e'⟩ := nonempty_support_closedPart_iso U (F := F) (R := R) _
        (hU a (hl a List.mem_cons_self))
      exact ⟨e' ≪≫ e⟩
  have h₂ (l : List (Fin w.length)) (hl : ∀ a ∈ l, a ∉ J) (X) : Nonempty (Φ.obj
      (l.foldr (fun a ↦ (extension F R (braidStack.letter w k a).openPart false).obj) X) ≅
        Φ.obj X) := by
    induction l with
    | nil => exact ⟨.refl _⟩
    | cons a l ih =>
      obtain ⟨e⟩ := ih fun b hb ↦ hl b (List.mem_cons_of_mem _ hb)
      obtain ⟨e'⟩ := nonempty_support_extension_iso U (F := F) (R := R) _
        (hV a (hl a List.mem_cons_self))
      exact ⟨e' ≪≫ e⟩
  obtain ⟨e₁⟩ := h₁ ((List.finRange w.length).filter (· ∈ J)) (by simp)
  obtain ⟨e₂⟩ : Nonempty (Φ.obj (stratumPart J true K) ≅ _) :=
    h₂ ((List.finRange w.length).filter (· ∉ J)) (by simp) _
  obtain ⟨E, -, ⟨e⟩⟩ := exists_extension_false_iso F V R
  have h : ((extension F R V false).obj
      ((closedPart F R U true).obj (stratumPart J true K))).IsGE m :=
    isGE_rightDerivedFunctorPlus _ (isGE_rightDerivedFunctorPlus _ hK)
  exact (Plus.TStructure.t (C := WeilSheaf (braidStack w k) F R)).isGE_of_iso
    (e.app _ ≪≫ E.mapIso (e₂ ≪≫ e₁) ≪≫ (e.app _).symm) m

/-- On an open part of a stratum, the degrees of the sections with support of a complex of
projective systems. -/
theorem Weil.isGE_extension_closedPart {K : Plus (WeilSystem (braidStack w k) F R)}
    (hK : (stratumPart J true K).IsGE m) : ((closedPart F R U true ⋙ (closedImage F R U ⋙
      restriction F V R).mapDerivedPlus ⋙ extension F R V false).obj K).IsGE m := by
  let T := (toSystem (braidStack w k) F R).mapDerivedPlus
  let t := Plus.TStructure.t (C := WeilSystem (braidStack w k) F R)
  obtain ⟨e⟩ := nonempty_support_toSystem_iso F R U V
  obtain ⟨e'⟩ := nonempty_stratumPart_iso J true (T.objObjPreimageIso K)
  have h : ((Charts.closedPart F R U true ⋙ Charts.extension F R V false ⋙ T).obj
      (T.objPreimage K)).IsGE m := (isGE_mapDerivedPlus_iff (toSystem (braidStack w k) F R)).2
    (WebsterWilliamson.isGE_extension_closedPart hV hU
      ((isLE_isGE_stratumPart_toSystem_iff J true (T.objPreimage K)).2.1 (t.isGE_of_iso e'.symm m)))
  exact t.isGE_of_iso (e.app (T.objPreimage K) ≪≫ (closedPart F R U true ⋙ (closedImage F R U ⋙
    restriction F V R).mapDerivedPlus ⋙ extension F R V false).mapIso (T.objObjPreimageIso K)) m

end

/-- **The degrees of a perverse complex**: the stalks of its sections with support outside `U`, at
the points of an open part `V` of a stratum, vanish below minus the dimension of the stratum. -/
theorem Weil.isZero_largeSupport_of_isPerverse [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
    [NeZero (ℓ : k)] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
    [FiniteDimensional ℚ_[ℓ] E] {X : RationalComplex (braidStack w k) F E} {d j : ℤ}
    (hX : IsPerverse (X⟦d⟧)) {m : ℕ} (hm : stratumDim k J = m)
    {P : GeometricPoint (braidStack w k) F} (hP : P.point ∈ V.1 F) {r : ℕ}
    (f : frobeniusPoint^[r] P.toPoint ≅ P.toPoint) (hj : j < d - m) :
    IsZero ((largeSupport E U ⋙ largeCohomology f j).obj ((toLarge _ F E).obj X)) := by
  obtain ⟨_, ⟨L, hL, ⟨i⟩⟩, ⟨s⟩⟩ := hX
  let M := L⟦-d⟧
  let G := closedPart F (IntegerRing E) U true ⋙ (closedImage F (IntegerRing E) U ⋙
    restriction F V (IntegerRing E)).mapDerivedPlus ⋙ extension F (IntegerRing E) V false
  have h : IsZero ((Plus.homologyFunctor _ j).obj (G.obj M.obj)) := by
    obtain ⟨e⟩ := nonempty_homology_support_shift_iso U V L.obj (-d) j
    have : (G.obj L.obj).IsGE (-m) := Weil.isGE_extension_closedPart hV hU (hL.2 J m hm).2
    exact (Plus.isZero_homology_of_isGE _ (-m) (-d + j) (by lia)).of_iso
      ((Plus.homologyFunctor _ j).mapIso (G.mapIso (((latticeComplex _ F E).ι.commShiftIso
        (-d)).app L)) ≪≫ e)
  obtain ⟨e⟩ := nonempty_systemStalk_support_iso (U := U) M.obj j f hP
  exact isZero_largeSupport ((Retract.ofIso (shiftShiftNeg X d).symm).trans
    ((s.map (shiftFunctor _ (-d))).trans (.ofIso ((shiftFunctor _ (-d)).mapIso i.symm ≪≫
      ((ofLattice (braidStack w k) F E).commShiftIso (-d)).symm.app L)))) f
        (((systemStalk f ⋙ productRep _).map_isZero h).of_iso ((productRep _).mapIso e).symm)

end WebsterWilliamson
