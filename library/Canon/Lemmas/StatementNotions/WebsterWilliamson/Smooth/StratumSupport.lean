import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenUnions
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Smooth.OpenConstants
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Smooth.OpenPart
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Smooth.OpenSupport
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Smooth.SeveralFunctions
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Smooth.SeveralPurity

/-!
# Sections of constant sheaves with support in the complement of an open substack

Outside a proper open substack `U` of the quotient stack of a closed braid there is an open part of
a stratum where the complement of `U` has smooth coordinates. By purity the derived sections of the
constant sheaves on the closures of the strata with support in the complement of `U` are constant
there.

## Main results

* `WebsterWilliamson.nonempty_openRestriction_closedPart_iso`: the sections with support in a closed
  substack that is given by several functions on an open substack.
* `WebsterWilliamson.nonempty_openRestriction_foldr_iso`: purity on an open substack.
* `WebsterWilliamson.braidStack.nonempty_extension_closedPart_iso`,
  `WebsterWilliamson.braidStack.exists_extension_closedPart_iso`: the sections of the constant
  sheaves.
-/

open CategoryTheory DerivedCategory Limits StatementNotions.EtaleCohomology
open StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack

section Restriction

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {V : OpenPart S}

/-- The ideal of a closed substack, on the charts in an open substack. -/
theorem QuotientStack.Chart.locusIdeal_restrict (p : Chart (Weil.openSubstack V) F)
    (Z : Set (SemiInvariant S)) :
    p.locusIdeal (SemiInvariant.restrict V '' Z) = ((openCharts F V).obj p).obj.locusIdeal Z :=
  congrArg Ideal.span (Set.image_image ..)

section

variable {R : Type} [CommRing R]

variable (V) in
/-- The sections with support in the zeros of several functions commute with the restriction to an
open substack. -/
theorem nonempty_foldr_openRestriction_iso (l : List (SemiInvariant S))
    (X : Plus (WeilSheaf S F R)) :
    Nonempty ((openRestriction F R V).mapDerivedPlus.obj
        (l.foldr (fun c ↦ (closedPart F R c.openPart true).obj) X) ≅
      (l.map (SemiInvariant.restrict V)).foldr (fun c ↦ (closedPart F R c.openPart true).obj)
        ((openRestriction F R V).mapDerivedPlus.obj X)) := by
  induction l with
  | nil => exact ⟨.refl _⟩
  | cons c l ih =>
    obtain ⟨e⟩ := nonempty_closedPart_openRestriction_iso F R V c.openPart
    exact ⟨e.app _ ≪≫ (closedPart F R (V.restrict c.openPart) true).mapIso ih.some⟩

section

variable {U : OpenPart S} {l : List (SemiInvariant S)} (hl : ∀ p : Chart S F,
  p.point ∈ V.1 p.ring → (p.point ∈ U.1 p.ring ↔ p.locusIdeal {c | c ∈ l} = ⊤))

include hl

/-- If the complement of an open substack `U` is the common zeros of several functions on an open
substack `V`, then the sections with support in it are the sections with support in the zeros of one
function after the other there. -/
theorem nonempty_openRestriction_closedPart_iso (X : Plus (WeilSheaf S F R)) :
    Nonempty ((openRestriction F R V).mapDerivedPlus.obj ((closedPart F R U true).obj X) ≅
      (openRestriction F R V).mapDerivedPlus.obj
        (l.foldr (fun c ↦ (closedPart F R c.openPart true).obj) X)) := by
  have h (p : Chart (Weil.openSubstack V) F) : p.point ∈ (V.restrict U).1 p.ring ↔
      p.locusIdeal {c | c ∈ l.map (SemiInvariant.restrict V)} = ⊤ := by
    have : {c | c ∈ l.map (SemiInvariant.restrict V)} = SemiInvariant.restrict V '' {c | c ∈ l} :=
      Set.ext fun c ↦ List.mem_map
    rw [this, Chart.locusIdeal_restrict]
    exact hl ((openCharts F V).obj p).obj ((openCharts F V).obj p).property
  obtain ⟨e⟩ := nonempty_closedPart_openRestriction_iso F R V U
  obtain ⟨e₁⟩ := nonempty_foldr_openRestriction_iso V l X
  obtain ⟨e₂⟩ := nonempty_closedPart_iso_foldr h ((openRestriction F R V).mapDerivedPlus.obj X)
  exact ⟨e.app X ≪≫ e₂ ≪≫ e₁.symm⟩

/-- A complex without sections with support in the zeros of one of the functions has no sections
with support in their common zeros. -/
theorem isZero_openRestriction_closedPart {c : SemiInvariant S} (hc : c ∈ l)
    {X : Plus (WeilSheaf S F R)} (hX : IsZero ((closedPart F R c.openPart true).obj X)) :
    IsZero ((openRestriction F R V).mapDerivedPlus.obj ((closedPart F R U true).obj X)) := by
  have h : {b | b ∈ l ++ [c]} = {b | b ∈ l} := Set.ext fun b ↦ List.mem_append.trans
    (or_iff_left_of_imp fun h ↦ (List.mem_singleton.1 h).symm ▸ hc)
  obtain ⟨e⟩ := nonempty_openRestriction_closedPart_iso (U := U) (l := l ++ [c])
    (fun p hp ↦ h ▸ hl p hp) X
  rw [List.foldr_append] at e
  refine ((openRestriction F R V).mapDerivedPlus.map_isZero ?_).of_iso e
  exact isZero_obj_foldr (G := 𝟭 _) (fun c : SemiInvariant S ↦ closedPart F R c.openPart true) l hX
    fun b X ↦ (closedPart F R b.openPart true).map_isZero

end

variable (F V R) in
/-- The extension by zero of the restriction to an open substack only depends on the restriction. -/
theorem exists_extension_false_iso : ∃ E : Plus (WeilSheaf (Weil.openSubstack V) F R) ⥤
    Plus (WeilSheaf S F R), (∀ X, IsZero X → IsZero (E.obj X)) ∧
      Nonempty (extension F R V false ≅ (openRestriction F R V).mapDerivedPlus ⋙ E) := by
  have := preservesFiniteLimits_extension (extensionByZeroAdjunction F R V)
    (restrictionAdjunction F R V)
  have := (extensionByZeroAdjunction F R V).leftAdjoint_preservesColimits
  have := (restrictionAdjunction F R V).leftAdjoint_preservesColimits
  have := (extensionByZeroAdjunction F R V).rightAdjoint_preservesLimits
  have : (openSheaves F R V).Additive := { }
  have : (openSheaves F R V).asEquivalence.functor.Additive := this
  have := (openSheaves F R V).asEquivalence.inverse_additive
  let E := (openSheaves F R V).asEquivalence.inverse ⋙ extensionByZero F R V
  have : PreservesFiniteLimits E := comp_preservesFiniteLimits _ _
  have : PreservesFiniteColimits E := comp_preservesFiniteColimits _ _
  have : PreservesFiniteLimits (restriction F R V ⋙ extensionByZero F R V) :=
    comp_preservesFiniteLimits _ _
  have : PreservesFiniteColimits (restriction F R V ⋙ extensionByZero F R V) :=
    comp_preservesFiniteColimits _ _
  let e : openRestriction F R V ⋙ E ≅ restriction F R V ⋙ extensionByZero F R V :=
    Functor.isoWhiskerLeft (restriction F R V) (Functor.isoWhiskerRight
      (openSheaves F R V).asEquivalence.unitIso.symm (extensionByZero F R V))
  exact ⟨E.mapDerivedPlus, fun X hX ↦ E.mapDerivedPlus.map_isZero hX,
    ⟨rightDerivedExactIso _ ≪≫ NatIso.mapDerivedPlus e.symm ≪≫
      (openRestriction F R V).mapDerivedPlusComp E⟩⟩

/-- The restriction of a shifted sheaf to an open substack. -/
def openRestrictionSingleIso (X : WeilSheaf S F R) (d : ℤ) :
    (openRestriction F R V).mapDerivedPlus.obj (((Plus.singleFunctor _ 0).obj X)⟦d⟧) ≅
      ((Plus.singleFunctor _ 0).obj ((openRestriction F R V).obj X))⟦d⟧ :=
  ((openRestriction F R V).mapDerivedPlus.commShiftIso d).app _ ≪≫
    (shiftFunctor _ d).mapIso ((singlePlusIso (openRestriction F R V)).app X)

/-- The functions on a closed substack vanish on the open substacks outside. -/
theorem isZero_openRestriction_locallyConstantSheaf (M : ℕᵒᵖ ⥤ ModuleCat.{0} R) (θ : Aut M)
    {Z : Set (SemiInvariant S)} {c : SemiInvariant S} (hc : c ∈ Z) (hV : V.1 ≤ c.openPart.1) :
    IsZero ((openRestriction F R V).obj (locallyConstantSheaf F M θ Z)) :=
  (openSheaves F R V).map_isZero ((isZero_restriction_iff_subsingleton _).2 fun p hp ↦
    (isZero_restriction_iff_subsingleton _).1 (isZero_restriction M θ c hc) p (hV _ _ _ hp))

end

variable [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {O : Type} [CommRing O]
  [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O] [Module.Projective ℤ_[ℓ] O] [HasFrobeniusForm ℤ_[ℓ] O]

/-- **Purity** on an open substack, for several functions whose common zeros are smooth there. -/
theorem nonempty_openRestriction_foldr_iso {q : Oˣ} (hq : (q : O) = Nat.card k) {r : ℕ}
    {c : Fin r → SemiInvariant S} {Z : Set (SemiInvariant S)}
    (hc : ∀ p : Chart S F, p.point ∈ V.1 p.ring → ∀ i, IsSmoothCoordinate F
      (Ideal.Quotient.mk (p.locusIdeal (Z ∪ c '' Set.Iio i)) ((c i).value p.point))) (u : Oˣ)
    (d : ℤ) :
    Nonempty ((openRestriction F O V).mapDerivedPlus.obj
        ((List.ofFn c).reverse.foldr (fun c ↦ (closedPart F O c.openPart true).obj)
          (((Plus.singleFunctor _ 0).obj
            (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ u) Z))⟦d⟧)) ≅
      (openRestriction F O V).mapDerivedPlus.obj
        (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ O)
          (scalarAut _ (q ^ r * u)) (Z ∪ Set.range c)))⟦d - 2 * r⟧)) := by
  have h (p : Chart (Weil.openSubstack V) F) (i : Fin r) : IsSmoothCoordinate F (Ideal.Quotient.mk
      (p.locusIdeal (SemiInvariant.restrict V '' Z ∪ (fun i ↦ (c i).restrict V) '' Set.Iio i))
        (((c i).restrict V).value p.point)) := by
    rw [← Set.image_image (SemiInvariant.restrict V) c, ← Set.image_union,
      Chart.locusIdeal_restrict]
    exact hc ((openCharts F V).obj p).obj ((openCharts F V).obj p).property i
  obtain ⟨e₁⟩ := nonempty_foldr_openRestriction_iso V (List.ofFn c).reverse
    (((Plus.singleFunctor _ 0).obj
      (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ u) Z))⟦d⟧)
  obtain ⟨e₂⟩ := nonempty_openRestriction_locallyConstantSheaf_iso F V (adicQuotients ℓ O)
    (scalarAut _ u) Z
  obtain ⟨e₃⟩ := nonempty_foldr_mapIso (fun c ↦ closedPart F O c.openPart true)
    (List.ofFn fun i ↦ (c i).restrict V).reverse (openRestrictionSingleIso (V := V)
      (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ u) Z) d ≪≫
        (shiftFunctor _ d).mapIso ((Plus.singleFunctor _ 0).mapIso e₂))
  obtain ⟨e₄⟩ := nonempty_foldr_closedPart_locallyConstantSheaf_iso (F := F) (ℓ := ℓ) hq h u d
  obtain ⟨e₅⟩ := nonempty_openRestriction_locallyConstantSheaf_iso F V (adicQuotients ℓ O)
    (scalarAut _ (q ^ r * u)) (Z ∪ Set.range c)
  rw [List.map_reverse, List.map_ofFn] at e₁
  rw [Set.image_union, ← Set.range_comp] at e₅
  exact ⟨e₁ ≪≫ e₃ ≪≫ e₄ ≪≫ (openRestrictionSingleIso (V := V) _ _ ≪≫
    (shiftFunctor _ _).mapIso ((Plus.singleFunctor _ 0).mapIso e₅)).symm⟩

end Restriction

/-- An open substack contains a point if it contains all its values in fields. -/
theorem QuotientStack.OpenPart.mem_of_forall_field {k : Type} [CommRing k] {S : QuotientStack k}
    {U : OpenPart S} {A : Type} [CommRing A] [Algebra k A] {x : S.Points A}
    (h : ∀ (L : Type) [Field L] [Algebra k L] (f : A →ₐ[k] L), mapPoint f x ∈ U.1 L) :
    x ∈ U.1 A := by
  obtain ⟨I, hI⟩ := U.2 A x
  by_contra hx
  have h1 : I ≠ ⊤ := fun h ↦ hx (by
    have := (hI A (AlgHom.id k A)).2 (by rw [h, Ideal.map_top])
    rwa [mapPoint_id] at this)
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I h1
  let := Ideal.Quotient.field M
  refine bot_ne_top (α := Ideal (A ⧸ M)) (Eq.trans ?_ ((hI _ _).1 (h _ (Ideal.Quotient.mkₐ k M))))
  exact ((Ideal.map_eq_bot_iff_le_ker _).2 (hIM.trans_eq (Ideal.Quotient.mkₐ_ker k M).symm)).symm

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k]

/-- Outside an open substack of a closed braid there is an open part of one stratum, whose points
outside are the zeros of smooth coordinates. -/
theorem braidStack.exists_stratum_isSmoothCoordinate [Fintype k] (F : Type) [Field F] [Algebra k F]
    [Algebra.IsAlgebraic k F] {U : OpenPart (braidStack w k)} (hU : U.1 ≠ ⊤) :
    ∃ (J : Finset (Fin w.length)) (f : SemiInvariant (braidStack w k)) (r : ℕ)
      (c : Fin r → SemiInvariant (braidStack w k)),
      ¬ f.openPart.1 ≤ U.1 ∧ (∀ a ∉ J, f.openPart.1 ≤ (openCell w k a).1) ∧
      (∀ (A : Type) [CommRing A] [Algebra k A] (x : (braidStack w k).Points A), IsUnit (f.value x) →
        (x ∈ U.1 A ↔ Ideal.span ((fun a ↦ entry a x) '' J ∪ Set.range fun i ↦ (c i).value x) = ⊤)) ∧
      ∀ (p : Chart (braidStack w k) F), IsUnit (f.value p.point) → ∀ i, IsSmoothCoordinate F
        (Ideal.Quotient.mk (p.locusIdeal (letter w k '' J ∪ c '' Set.Iio i))
          ((c i).value p.point)) := by
  -- the smallest stratum with points outside
  obtain ⟨J, ⟨L, _, _, x, hx, hxJ⟩, hJ⟩ := exists_minimal_of_wellFoundedLT
    (fun J : Finset (Fin w.length) ↦ ∃ (L : Type) (_ : Field L) (_ : Algebra k L)
      (x : (braidStack w k).Points L), x ∉ U.1 L ∧ ∀ a ∉ J, entry a x ≠ 0) ⟨Finset.univ, by
        by_contra! h
        exact hU (eq_top_iff.2 fun A _ _ x _ ↦ OpenPart.mem_of_forall_field fun L _ _ f ↦ by
          by_contra hf
          obtain ⟨a, ha, -⟩ := h L inferInstance inferInstance _ hf
          exact ha (Finset.mem_univ a))⟩
  have key {L : Type} [Field L] [Algebra k L] {x : (braidStack w k).Points L} (hx : x ∉ U.1 L)
      (hxJ : ∀ a ∉ J, entry a x ≠ 0) (a) (ha : a ∈ J) : entry a x = 0 := by
    by_contra h
    refine Finset.notMem_erase a J (hJ ⟨L, inferInstance, inferInstance, x, hx, fun b hb ↦ ?_⟩
      (Finset.erase_subset a J) ha)
    rcases eq_or_ne b a with rfl | hba
    · exact h
    · exact hxJ b fun h ↦ hb (Finset.mem_erase.2 ⟨hba, h⟩)
  obtain ⟨U', hU', hU''⟩ := OpenPart.exists_union (insert U (openCell w k '' J))
  have h1 {L : Type} [Field L] [Algebra k L] {x : (braidStack w k).Points L} (hx : x ∉ U.1 L)
      (hxJ : ∀ a ∉ J, entry a x ≠ 0) : x ∉ U'.1 L := fun h ↦ by
    obtain ⟨V, rfl | ⟨a, ha, rfl⟩, hV⟩ := hU'' L x h
    · exact hx hV
    · exact IsUnit.ne_zero hV (key hx hxJ a ha)
  obtain ⟨f, r, c, hf, hfJ, hfU, hc⟩ := exists_isSmoothCoordinate F (U := U') (J := J) (J' := Jᶜ)
    (fun L _ _ y hy a ha ↦ by
      by_contra h
      exact hy (hU' _ (.inr ⟨a, ha, rfl⟩) L _ _ (isUnit_iff_ne_zero.2 h)))
    (h1 hx hxJ) fun a ha ↦ hxJ a (Finset.mem_compl.1 ha)
  refine ⟨J, f, r, c, fun h ↦ hf (h.trans (hU' U (.inl rfl))),
    fun a ha ↦ hfJ a (Finset.mem_compl.2 ha), fun A _ _ x hx ↦ (Iff.intro (fun h ↦
      hU' U (.inl rfl) A _ _ h) fun h ↦ ?_).trans (hfU A x hx), hc⟩
  refine OpenPart.mem_of_forall_field fun L _ _ g ↦ ?_
  by_contra hg
  refine h1 hg (fun a ha ↦ ?_) (OpenPart.map g h)
  have h2 : IsUnit (entry a (mapPoint g x)) :=
    OpenPart.map g (hfJ a (Finset.mem_compl.2 ha) A _ _ hx)
  exact h2.ne_zero

variable [Fintype k] {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] [IsAlgClosed F]
  {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O]
  [Module.Finite ℤ_[ℓ] O] [Module.Projective ℤ_[ℓ] O] [HasFrobeniusForm ℤ_[ℓ] O] {q : Oˣ}
  (hq : (q : O) = Nat.card k)

include hq

section

variable {U : OpenPart (braidStack w k)} {J : Finset (Fin w.length)}
  {f : SemiInvariant (braidStack w k)} {r : ℕ} {c : Fin r → SemiInvariant (braidStack w k)}
  (hfU : ∀ (A : Type) [CommRing A] [Algebra k A] (x : (braidStack w k).Points A),
    IsUnit (f.value x) → (x ∈ U.1 A ↔ Ideal.span ((fun a ↦ braidStack.entry a x) '' J ∪
      Set.range fun i ↦ (c i).value x) = ⊤))

include hfU

omit hq [Fintype k] [Algebra.IsAlgebraic k F] [IsAlgClosed F] in
/-- The functions that cut out the complement of an open substack, as a list. -/
theorem braidStack.mem_iff_locusIdeal_eq_top (p : Chart (braidStack w k) F)
    (hp : p.point ∈ f.openPart.1 p.ring) : p.point ∈ U.1 p.ring ↔ p.locusIdeal
      {b | b ∈ (List.ofFn c).reverse ++ J.toList.map (braidStack.letter w k)} = ⊤ := by
  have h : {b | b ∈ (List.ofFn c).reverse ++ J.toList.map (braidStack.letter w k)} =
      braidStack.letter w k '' J ∪ Set.range c := Set.ext fun b ↦ by simp [or_comm]
  rw [h, hfU _ _ hp, Chart.locusIdeal, Set.image_union, Set.image_image, ← Set.range_comp]
  rfl

/-- On an open part of a stratum where the complement of an open substack `U` has smooth
coordinates, the sections of the constant sheaves on the closures of the strata with support in the
complement are constant. -/
theorem braidStack.nonempty_extension_closedPart_iso
    (hfJ : ∀ a ∉ J, f.openPart.1 ≤ (braidStack.openCell w k a).1)
    (hc : ∀ p : Chart (braidStack w k) F, IsUnit (f.value p.point) → ∀ i, IsSmoothCoordinate F
      (Ideal.Quotient.mk (p.locusIdeal (braidStack.letter w k '' J ∪ c '' Set.Iio i))
        ((c i).value p.point))) (S : Finset (Fin w.length)) (u : Oˣ) (d : ℤ) :
    let K := (extension F O f.openPart false).obj ((closedPart F O U true).obj
      (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ u)
        (braidStack.letter w k '' S)))⟦d⟧))
    (¬ S ⊆ J → IsZero K) ∧ (S ⊆ J → Nonempty (K ≅ (extension F O f.openPart false).obj
      (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ O)
        (scalarAut _ (q ^ ((J \ S).card + r) * u))
          (braidStack.letter w k '' J ∪ Set.range c)))⟦d - 2 * ((J \ S).card + r : ℕ)⟧))) := by
  obtain ⟨E, hE, ⟨e⟩⟩ := exists_extension_false_iso F f.openPart O
  refine ⟨fun hS ↦ ?_, fun hS ↦ ?_⟩
  · obtain ⟨a, ha, haJ⟩ := Finset.not_subset.1 hS
    obtain ⟨e₁⟩ := nonempty_closedPart_openRestriction_iso F O f.openPart U
    exact (hE _ ((closedPart F O (f.openPart.restrict U) true).map_isZero
      (((shiftFunctor _ d).map_isZero ((Plus.singleFunctor _ 0).map_isZero
        (isZero_openRestriction_locallyConstantSheaf _ _ (Set.mem_image_of_mem _ ha)
          (hfJ a haJ)))).of_iso (openRestrictionSingleIso _ _)))).of_iso
            (e.app _ ≪≫ E.mapIso (e₁.app _))
  · obtain ⟨e₁⟩ := nonempty_openRestriction_closedPart_iso
      (braidStack.mem_iff_locusIdeal_eq_top hfU) (((Plus.singleFunctor _ 0).obj
        (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ u)
          (braidStack.letter w k '' S)))⟦d⟧)
    obtain ⟨e₂⟩ := nonempty_foldr_closedPart_true_iso (k := k) (F := F) (ℓ := ℓ) S u d hq
      J.nodup_toList
    obtain ⟨e₃⟩ := nonempty_foldr_mapIso (fun c ↦ closedPart F O c.openPart true)
      (List.ofFn c).reverse e₂
    rw [J.toList_toFinset, Finset.union_eq_right.2 hS] at e₃
    obtain ⟨e₄⟩ := nonempty_openRestriction_foldr_iso (ℓ := ℓ) hq (V := f.openPart) hc
      (q ^ (J \ S).card * u) (d - 2 * (J \ S).card)
    rw [List.foldr_append, List.foldr_map] at e₁
    have h : q ^ r * (q ^ (J \ S).card * u) = q ^ ((J \ S).card + r) * u := by
      rw [← mul_assoc, ← pow_add, add_comm]
    rw [h, sub_sub, ← mul_add, ← Nat.cast_add] at e₄
    exact ⟨e.app _ ≪≫ E.mapIso (e₁ ≪≫ (openRestriction F O f.openPart).mapDerivedPlus.mapIso e₃ ≪≫
      e₄) ≪≫ (e.app _).symm⟩

end

/-- In an open part the sections of the constant sheaves on the closures of the strata with support
in a closed part are constant. -/
theorem braidStack.exists_extension_closedPart_iso {U : OpenPart (braidStack w k)} (hU : U.1 ≠ ⊤) :
    ∃ (V : OpenPart (braidStack w k)) (J : Finset (Fin w.length)) (r : ℕ)
      (Z : Set (SemiInvariant (braidStack w k))), ¬ V.1 ≤ U.1 ∧ Z.Finite ∧
      (∀ K, ∀ a ∈ J, IsZero ((closedPart F O (braidStack.letter w k a).openPart true).obj K) →
        IsZero ((extension F O V false).obj ((closedPart F O U true).obj K))) ∧
      ∀ (S : Finset (Fin w.length)) (u : Oˣ) (d : ℤ),
        let K := (extension F O V false).obj ((closedPart F O U true).obj
          (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ u)
            (braidStack.letter w k '' S)))⟦d⟧))
        (¬ S ⊆ J → IsZero K) ∧ (S ⊆ J → Nonempty (K ≅ (extension F O V false).obj
          (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ O)
            (scalarAut _ (q ^ ((J \ S).card + r) * u)) Z))⟦d - 2 * ((J \ S).card + r : ℕ)⟧))) := by
  obtain ⟨J, f, r, c, hf, hfJ, hfU, hc⟩ := braidStack.exists_stratum_isSmoothCoordinate F hU
  obtain ⟨E, hE, ⟨e⟩⟩ := exists_extension_false_iso F f.openPart O
  exact ⟨f.openPart, J, r, letter w k '' J ∪ Set.range c, hf,
    (J.finite_toSet.image _).union (Set.finite_range c), fun K a ha hK ↦
      (hE _ (isZero_openRestriction_closedPart (mem_iff_locusIdeal_eq_top hfU)
        (List.mem_append_right _ (List.mem_map_of_mem (J.mem_toList.2 ha))) hK)).of_iso (e.app _),
    nonempty_extension_closedPart_iso hq hfU hfJ hc⟩

end WebsterWilliamson
