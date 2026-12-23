import Canon.Lemmas.InfinityCat.FullyFaithfulRepresentatives
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousEquivalence
import Canon.Lemmas.SatakeTheory.Existence.Proofs.CechParts

/-!
# Descent of invariant objects presented as sections

The criterion for invariant sections to descend, for sections over the fibre powers of a left
fibration that are presented as the objects of given quasicategories, as crystals on schemes are.

## Main results

* `SatakeTheory.isEquivalenceBetween_of_presentation`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat DerivedGeometry
open InfinityCat.MarkedPair (sectionsOver restriction)

noncomputable section

namespace SatakeTheory

/-- A functor is fully faithful if its composite with an equivalence is. -/
theorem isFullyFaithful_of_isEquivalence_comp {C D E : SSet.{u}} [Quasicategory C] [Quasicategory D]
    [Quasicategory E] {F : C ⟶ D} {H : D ⟶ E} (hF : IsEquivalence F)
    (h : InfinityCat.IsFullyFaithful (F ≫ H)) : InfinityCat.IsFullyFaithful H := by
  obtain ⟨G, η, ε, η₀, η₁, ε₀, ε₁, hη, hε, -⟩ := hF.exists_adjointInverse
  refine isFullyFaithful_of_representatives H (Set.range (F.app (op ⦋0⦌))) (fun y =>
    ⟨_, ⟨G.app _ y, rfl⟩, MapEdge.component ε ε₀ ε₁ y,
      isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hε y)⟩) ?_
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  exact MapSpace.isHomotopyEquivalence_of_isWeakEquivalence
    ((IsHomotopyEquivalence.isWeakEquivalence
      (isFullyFaithful_iff.1 hF.isFullyFaithful x y)).of_comp_left
      (mapSpaceMap_comp F H x y ▸ IsHomotopyEquivalence.isWeakEquivalence
        (isFullyFaithful_iff.1 h x y)))

/-- Equivalences between parts compose. -/
theorem isEquivalenceBetween_comp {X Y Z : SSet.{u}} {F : X ⟶ Y} {H : Y ⟶ Z} {S : Set (X _⦋0⦌)}
    {T : Set (Y _⦋0⦌)} {U : Set (Z _⦋0⦌)} (hF : IsEquivalenceBetween F S T)
    (hH : IsEquivalenceBetween H T U) : IsEquivalenceBetween (F ≫ H) S U := by
  obtain ⟨F', hF', eF⟩ := hF
  obtain ⟨H', hH', eH⟩ := hH
  exact ⟨F' ≫ H', by rw [Category.assoc, hH', reassoc_of% hF'], eF.comp eH⟩

theorem app_app_eq {X Y Y' Z : SSet.{u}} {F : X ⟶ Y} {H : Y ⟶ Z} {F' : X ⟶ Y'} {H' : Y' ⟶ Z}
    (h : F ≫ H = F' ≫ H') (x : X _⦋0⦌) : H.app _ (F.app _ x) = H'.app _ (F'.app _ x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h _) x

/-- Functors with equivalent values at an object have equivalent values at equivalent objects. -/
theorem exists_invertible_app {X Z : SSet.{u}} [Quasicategory Z] {F F' : X ⟶ Z} {x y : X _⦋0⦌}
    {e : Edge x y} (he : IsInvertibleEdge e)
    (h : ∃ e : Edge (F.app _ x) (F'.app _ x), IsInvertibleEdge e) :
    ∃ e : Edge (F.app _ y) (F'.app _ y), IsInvertibleEdge e := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := exists_isInvertibleEdge_symm (he.map F)
  obtain ⟨l, hl⟩ := exists_invertible_composite_edge hj hi
  exact exists_invertible_composite_edge hl (he.map F')

variable {U K X B : SSet.{u}} {q : X ⟶ B} [Quasicategory B] [Quasicategory K] {f : U ⟶ K}
  {v : K ⟶ B}

/-- **Invariant objects descend.**  The sections over `U` are the objects of `C`, those over the
`m`-th fibre power the objects of `D m`, restriction along the first member is `P m`, and along the
second member of pairs `P'`. -/
theorem isEquivalenceBetween_of_presentation (hf : leftFibrations f)
    (hsurj : ∀ z : K _⦋0⦌, ∃ u, f.app _ u = z) (hq : IsCoCartesianFibration q) {C : SSet.{u}}
    {S : C ⟶ sectionsOver q (f ≫ v)} (hS : IsEquivalence S) {T : sectionsOver q (f ≫ v) ⟶ C}
    (hTS : S ≫ T = 𝟙 C) {D : SimplexCategory → SSet.{u}}
    {Z : ∀ m, D m ⟶ sectionsOver q (fibrePowerObj.image f m ≫ v)} (hZ : ∀ m, IsEquivalence (Z m))
    {P : ∀ m, C ⟶ D m} {P' : C ⟶ D ⦋1⦌}
    (hP : ∀ m, P m ≫ Z m =
      S ≫ restriction q (fibreMember f m 0) (fibreMember_comp_comp f m 0 v))
    (hP' : P' ≫ Z ⦋1⦌ =
      S ≫ restriction q (fibreMember f ⦋1⦌ 1) (fibreMember_comp_comp f ⦋1⦌ 1 v))
    {Q : Set (C _⦋0⦌)} (hQ : ∀ {x y : C _⦋0⦌} (e : Edge x y), IsInvertibleEdge e → x ∈ Q → y ∈ Q)
    (hinv : ∀ M ∈ Q, ∃ e : Edge ((P ⦋1⦌).app _ M) (P'.app _ M), IsInvertibleEdge e)
    (hff : ∀ m, InfinityCat.IsFullyFaithful ((InfinityCat.fullSubcomplex _ Q).ι ≫ P m)) :
    IsEquivalenceBetween (restriction q f (rfl : f ≫ v = f ≫ v) ≫ T)
      {s | (restriction q f (rfl : f ≫ v = f ≫ v) ≫ T).app _ s ∈ Q} Q := by
  have := hS.1
  have := hS.2.1
  have hQ' : ∀ {x y : C _⦋0⦌} (e : Edge x y), IsInvertibleEdge e → y ∈ Q → x ∈ Q :=
    fun e he hy => by
      obtain ⟨e', he'⟩ := exists_isInvertibleEdge_symm he
      exact hQ e' he' hy
  have hT : IsEquivalence T := hS.of_comp_left (hTS ▸ isEquivalence_of_isIso _)
  have hTS' (x : C _⦋0⦌) : T.app _ (S.app _ x) = x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hTS _) x
  let QU : Set ((sectionsOver q (f ≫ v) : SSet.{u}) _⦋0⦌) := {M | T.app _ M ∈ Q}
  refine isEquivalenceBetween_comp (T := QU) (isEquivalenceBetween_restriction_of_invariant hf hsurj
    hq (fun e he hx => hQ (e.map T) (he.map T) hx) (fun M hM => ?_) fun m => ?_)
      (isEquivalenceBetween_preimage hT (fun _ => Iff.rfl) hQ')
  · obtain ⟨H, η, ε, η₀, η₁, ε₀, ε₁, -, hε, -⟩ := hS.exists_adjointInverse
    have he : IsInvertibleEdge (MapEdge.component ε ε₀ ε₁ M) :=
      isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hε M)
    obtain ⟨e, he'⟩ := hinv (H.app _ M) (Set.mem_of_eq_of_mem (hTS' _).symm
      (hQ' ((MapEdge.component ε ε₀ ε₁ M).map T) (he.map T) hM))
    have := (hZ ⦋1⦌).2.1
    exact exists_invertible_app he (exists_invertible_of_eq (app_app_eq (hP ⦋1⦌) _)
      (app_app_eq hP' _) ⟨e.map (Z ⦋1⦌), he'.map (Z ⦋1⦌)⟩)
  · obtain ⟨H, hH, eH⟩ := isEquivalenceBetween_preimage hS (S := Q) (T := QU)
      (fun x => Iff.of_eq (congrArg (· ∈ Q) (hTS' x).symm))
      fun e he hy => hQ' (e.map T) (he.map T) hy
    have hQC := eH.1
    have hQU := eH.2.1
    have := (hZ m).1
    have := (hZ m).2.1
    refine @isFullyFaithful_of_isEquivalence_comp _ _ _ hQC hQU _ _ _ eH ?_
    refine (congrArg InfinityCat.IsFullyFaithful ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hH).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (hP m).symm).trans (Category.assoc _ _ _).symm))))).mpr ?_
    exact isFullyFaithful_comp_of_quasicategory (hff m) (hZ m).isFullyFaithful

end SatakeTheory

end
